/-
  Negative Resolution of Problem 1.1 (V. M. Kadets) from:
    A. M. Plichko, M. M. Popov, "Some open problems on Banach spaces",
    Matematychni Studii, Vol. 38, No. 2 (2012), pp. 203-211.
    DOI: 10.30970/ms.38.2.203-211

  Problem 1.1 (V. M. Kadets):
    Let us say that a Banach space X possesses the 2-Daugavet property if every
    finite rank operator T : X -> X satisfies ||Id + T||^2 >= 1 + ||T||^2.
    Is it true that the James space J possesses the 2-Daugavet property in some
    equivalent norm?

  Answer: NO.
-/

namespace JamesNot2Daugavet

-- ============================================================================
-- SECTION 1: Rational Numbers (Q)
-- ============================================================================

structure RatRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEquiv (a b : RatRep) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem ratEquiv_refl (a : RatRep) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatRep} (h : ratEquiv a b) : ratEquiv b a := h.symm

theorem ratEquiv_trans {a b c : RatRep} (hab : ratEquiv a b) (hbc : ratEquiv b c) :
    ratEquiv a c := by
  unfold ratEquiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  apply Int.eq_of_mul_eq_mul_right hb
  grind

instance ratSetoid : Setoid RatRep where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def Q : Type := Quotient ratSetoid

namespace Q

def ofRep (r : RatRep) : Q := Quotient.mk ratSetoid r
def mk (n : Int) (d : Nat) (hd : 0 < d) : Q := ofRep ⟨n, d, hd⟩
def ofInt (n : Int) : Q := mk n 1 (by omega)
def ofNat (n : Nat) : Q := ofInt (n : Int)

instance : OfNat Q n where ofNat := ofNat n

theorem zero_def : (0 : Q) = mk 0 1 (by omega) := rfl
theorem one_def : (1 : Q) = mk 1 1 (by omega) := rfl

def addRep (a b : RatRep) : RatRep :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRep (a : RatRep) : RatRep := ⟨-a.num, a.den, a.den_pos⟩

def mulRep (a b : RatRep) : RatRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def leRep (a b : RatRep) : Prop :=
  a.num * (b.den : Int) ≤ b.num * (a.den : Int)

def ltRep (a b : RatRep) : Prop :=
  a.num * (b.den : Int) < b.num * (a.den : Int)

private theorem addRep_wd {a₁ a₂ b₁ b₂ : RatRep} (ha : ratEquiv a₁ a₂) (hb : ratEquiv b₁ b₂) :
    ratEquiv (addRep a₁ b₁) (addRep a₂ b₂) := by
  unfold ratEquiv addRep at *
  simp only [Int.natCast_mul]
  grind

private theorem negRep_wd {a₁ a₂ : RatRep} (ha : ratEquiv a₁ a₂) :
    ratEquiv (negRep a₁) (negRep a₂) := by
  unfold ratEquiv negRep at *; grind

private theorem mulRep_wd {a₁ a₂ b₁ b₂ : RatRep} (ha : ratEquiv a₁ a₂) (hb : ratEquiv b₁ b₂) :
    ratEquiv (mulRep a₁ b₁) (mulRep a₂ b₂) := by
  unfold ratEquiv mulRep at *
  simp only [Int.natCast_mul]
  grind

private theorem leRep_wd_imp {a₁ a₂ b₁ b₂ : RatRep} (ha : ratEquiv a₁ a₂) (hb : ratEquiv b₁ b₂)
    (h : leRep a₁ b₁) : leRep a₂ b₂ := by
  unfold ratEquiv leRep at *
  have h1 : (0 : Int) < a₁.den := by have := a₁.den_pos; omega
  have h2 : (0 : Int) < b₁.den := by have := b₁.den_pos; omega
  have hpos : (0 : Int) < (a₁.den : Int) * (b₁.den : Int) := Int.mul_pos h1 h2
  have hpos2 : (0 : Int) ≤ (a₂.den : Int) * (b₂.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hmul := Int.mul_le_mul_of_nonneg_right h hpos2
  have hl : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
  have hr : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by grind
  rw [hl, hr] at hmul
  exact Int.le_of_mul_le_mul_right hmul hpos

def add : Q → Q → Q := Quotient.lift₂ (fun a b => (Quotient.mk ratSetoid (addRep a b) : Q))
  (fun _ _ _ _ ha hb => Quotient.sound (addRep_wd ha hb))

def neg : Q → Q := Quotient.lift (fun a => (Quotient.mk ratSetoid (negRep a) : Q))
  (fun _ _ ha => Quotient.sound (negRep_wd ha))

def mul : Q → Q → Q := Quotient.lift₂ (fun a b => (Quotient.mk ratSetoid (mulRep a b) : Q))
  (fun _ _ _ _ ha hb => Quotient.sound (mulRep_wd ha hb))

def sub (a b : Q) : Q := add a (neg b)

def le : Q → Q → Prop := Quotient.lift₂ leRep
  (fun _ _ _ _ ha hb => propext ⟨leRep_wd_imp ha hb, leRep_wd_imp ha.symm hb.symm⟩)

def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem lt_iff_ltRep (a b : RatRep) :
    (ofRep a < ofRep b) ↔ ltRep a b := by
  constructor
  · intro ⟨hle, hne⟩
    have hle' : a.num * (b.den : Int) ≤ b.num * (a.den : Int) := hle
    have hne' : a.num * (b.den : Int) ≠ b.num * (a.den : Int) :=
      fun heq => hne (Quotient.sound heq)
    unfold ltRep; omega
  · intro hlt
    refine ⟨Int.le_of_lt hlt, ?_⟩
    intro heq
    have h : ratEquiv a b := Quotient.exact heq
    unfold ratEquiv at h; unfold ltRep at hlt; omega

theorem add_comm (a b : Q) : a + b = b + a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change ratEquiv (addRep x y) (addRep y x)
  unfold ratEquiv addRep; simp only [Int.natCast_mul]; grind

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv (addRep (addRep x y) z) (addRep x (addRep y z))
  unfold ratEquiv addRep; simp only [Int.natCast_mul]; grind

theorem zero_add (a : Q) : 0 + a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv (addRep ⟨0, 1, _⟩ x) x
  unfold ratEquiv addRep; simp only [Int.natCast_mul]; grind

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv (addRep x (negRep x)) ⟨0, 1, _⟩
  unfold ratEquiv addRep negRep; simp only [Int.natCast_mul]; grind

theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (a b : Q) : a * b = b * a := by
  refine Quotient.inductionOn₂ a b (fun x y => Quotient.sound ?_)
  change ratEquiv (mulRep x y) (mulRep y x)
  unfold ratEquiv mulRep; simp only [Int.natCast_mul]; grind

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv (mulRep (mulRep x y) z) (mulRep x (mulRep y z))
  unfold ratEquiv mulRep; simp only [Int.natCast_mul]; grind

theorem one_mul (a : Q) : 1 * a = a := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv (mulRep ⟨1, 1, _⟩ x) x
  unfold ratEquiv mulRep; simp only [Int.natCast_mul]; grind

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem zero_mul (a : Q) : 0 * a = 0 := by
  refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
  change ratEquiv (mulRep ⟨0, 1, _⟩ x) ⟨0, 1, _⟩
  unfold ratEquiv mulRep; simp only [Int.natCast_mul]; grind

theorem mul_zero (a : Q) : a * 0 = 0 := by rw [mul_comm, zero_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  refine Quotient.inductionOn₃ a b c (fun x y z => Quotient.sound ?_)
  change ratEquiv (mulRep x (addRep y z)) (addRep (mulRep x y) (mulRep x z))
  unfold ratEquiv mulRep addRep; simp only [Int.natCast_mul]; grind

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem le_refl (a : Q) : a ≤ a :=
  Quotient.inductionOn a (fun _ => Int.le_refl _)

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  refine Quotient.inductionOn₃ a b c (fun x y z hab hbc => ?_) hab hbc
  have h1 : x.num * (y.den : Int) ≤ y.num * (x.den : Int) := hab
  have h2 : y.num * (z.den : Int) ≤ z.num * (y.den : Int) := hbc
  have hpos : (0 : Int) < y.den := by have := y.den_pos; omega
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg z.den)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.natCast_nonneg x.den)
  have e1 : x.num * (y.den : Int) * (z.den : Int) = x.num * (z.den : Int) * (y.den : Int) := by grind
  have e2 : y.num * (x.den : Int) * (z.den : Int) = y.num * (z.den : Int) * (x.den : Int) := by grind
  have e3 : z.num * (y.den : Int) * (x.den : Int) = z.num * (x.den : Int) * (y.den : Int) := by grind
  rw [e1, e2] at m1; rw [e3] at m2
  exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) hpos

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  refine Quotient.inductionOn₂ a b (fun x y hab hba => Quotient.sound ?_) hab hba
  exact Int.le_antisymm hab hba

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a :=
  Quotient.inductionOn₂ a b (fun _ _ => Int.le_total _ _)

theorem lt_irrefl (a : Q) : ¬(a < a) := fun ⟨_, h⟩ => h rfl

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  refine ⟨le_trans hab hbc.1, ?_⟩
  intro heq; subst heq
  exact hbc.2 (le_antisymm hbc.1 hab)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  refine ⟨le_trans hab.1 hbc, ?_⟩
  intro heq; subst heq
  exact hab.2 (le_antisymm hab.1 hbc)

theorem lt_trans {a b c : Q} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab hbc.1

theorem not_le_of_lt {a b : Q} (h : a < b) : ¬(b ≤ a) :=
  fun hba => h.2 (le_antisymm h.1 hba)

theorem lt_of_not_le {a b : Q} (h : ¬(b ≤ a)) : a < b := by
  rcases le_total a b with hab | hba
  · exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
  · exact absurd hba h

theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  refine Quotient.inductionOn₃ a b c (fun x y z h => ?_) h
  change (x.num * (z.den : Int) + z.num * (x.den : Int)) * ((y.den * z.den : Nat) : Int) ≤
         (y.num * (z.den : Int) + z.num * (y.den : Int)) * ((x.den * z.den : Nat) : Int)
  simp only [Int.natCast_mul, Int.add_mul]
  have hzz : (0 : Int) ≤ (z.den : Int) * (z.den : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hm := Int.mul_le_mul_of_nonneg_right h hzz
  have e1 : x.num * (y.den : Int) * ((z.den : Int) * (z.den : Int)) =
      x.num * (z.den : Int) * ((y.den : Int) * (z.den : Int)) := by grind
  have e2 : y.num * (x.den : Int) * ((z.den : Int) * (z.den : Int)) =
      y.num * (z.den : Int) * ((x.den : Int) * (z.den : Int)) := by grind
  have h2 : z.num * (x.den : Int) * ((y.den : Int) * (z.den : Int)) =
      z.num * (y.den : Int) * ((x.den : Int) * (z.den : Int)) := by grind
  rw [e1, e2] at hm
  rw [h2]
  exact Int.add_le_add_right hm _

theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨add_le_add_right h.1 c, ?_⟩
  intro heq
  apply h.2
  have := congrArg (· + (-c)) heq
  simp only [add_assoc, add_neg_cancel, add_zero] at this
  exact this

theorem add_lt_add {a b c d : Q} (hab : a < b) (hcd : c < d) : a + c < b + d := by
  have h1 := add_lt_add_right hab c
  have h2 := add_lt_add_right hcd b
  rw [add_comm c b, add_comm d b] at h2
  exact lt_trans h1 h2

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_right h (-a + -b)
  have e1 : a + (-a + -b) = -b := by rw [← add_assoc, add_neg_cancel, zero_add]
  have e2 : b + (-a + -b) = -a := by
    rw [add_comm (-a) (-b), ← add_assoc, add_neg_cancel, zero_add]
  rw [e1, e2] at h1
  exact h1

theorem neg_lt_neg {a b : Q} (h : a < b) : -b < -a := by
  refine ⟨neg_le_neg h.1, ?_⟩
  intro heq
  apply h.2
  have := congrArg (· + a + b) heq
  have e1 : -b + a + b = a := by rw [add_comm (-b) a, add_assoc, neg_add_cancel, add_zero]
  have e2 : -a + a + b = b := by rw [neg_add_cancel, zero_add]
  rw [e1, e2] at this
  exact this

theorem neg_neg (a : Q) : -(-a) = a := by
  have h : -(-a) + (-a) = a + (-a) := by rw [neg_add_cancel, add_neg_cancel]
  have h2 := congrArg (· + a) h
  rw [add_assoc (-(-a)), neg_add_cancel, add_zero, add_assoc a, neg_add_cancel, add_zero] at h2
  exact h2

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  change (0 : Int) * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * (1 : Int)
  have hx : 0 ≤ x.num := by have : (0 : Int) * (x.den : Int) ≤ x.num * (1 : Int) := ha; omega
  have hy : 0 ≤ y.num := by have : (0 : Int) * (y.den : Int) ≤ y.num * (1 : Int) := hb; omega
  simp only [Int.zero_mul, Int.mul_one]
  exact Int.mul_nonneg hx hy

theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine Quotient.inductionOn₂ a b (fun x y ha hb => ?_) ha hb
  change ofRep ⟨0, 1, by omega⟩ < ofRep x at ha
  change ofRep ⟨0, 1, by omega⟩ < ofRep y at hb
  change ofRep ⟨0, 1, by omega⟩ < ofRep (mulRep x y)
  rw [lt_iff_ltRep] at ha hb ⊢
  unfold ltRep mulRep at *; dsimp at *
  have hx : 0 < x.num := by omega
  have hy : 0 < y.num := by omega
  have hxy : 0 < x.num * y.num := Int.mul_pos hx hy
  omega

theorem mul_le_mul_of_nonneg_left {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b + (-a) := by
    have := add_le_add_right hab (-a)
    rw [add_neg_cancel] at this; exact this
  have hm := mul_nonneg hc hdiff
  rw [left_distrib] at hm
  have h1 := add_le_add_right hm (c * a)
  rw [zero_add, add_assoc] at h1
  have hneg : c * (-a) + c * a = 0 := by rw [← left_distrib, neg_add_cancel, mul_zero]
  rw [hneg, add_zero] at h1
  exact h1

theorem mul_lt_mul_of_pos_left {a b c : Q} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hdiff : 0 < b + (-a) := by
    have := add_lt_add_right hab (-a)
    rw [add_neg_cancel] at this; exact this
  have hm := mul_pos hc hdiff
  rw [left_distrib] at hm
  have h1 := add_lt_add_right hm (c * a)
  rw [zero_add, add_assoc] at h1
  have hneg : c * (-a) + c * a = 0 := by rw [← left_distrib, neg_add_cancel, mul_zero]
  rw [hneg, add_zero] at h1
  exact h1

theorem zero_lt_one : (0 : Q) < 1 := by
  rw [zero_def, one_def]; unfold mk; rw [lt_iff_ltRep]; unfold ltRep; dsimp; omega

theorem exists_between {a b : Q} (h : a < b) : ∃ c : Q, a < c ∧ c < b := by
  refine ⟨(a + b) * mk 1 2 (by omega), ?_, ?_⟩
  · have h2 : (0 : Q) < mk 1 2 (by omega) := by
      rw [zero_def]; unfold mk; rw [lt_iff_ltRep]; unfold ltRep; dsimp; omega
    have hsum : a + a < a + b := by
      rw [add_comm a a, add_comm a b]; exact add_lt_add_right h a
    have hm := mul_lt_mul_of_pos_left hsum h2
    rw [mul_comm (mk 1 2 _), mul_comm (mk 1 2 _)] at hm
    have heq : (a + a) * mk 1 2 (by omega) = a := by
      refine Quotient.inductionOn a (fun x => Quotient.sound ?_)
      change ratEquiv (mulRep (addRep x x) ⟨1, 2, _⟩) x
      unfold ratEquiv addRep mulRep; simp only [Int.natCast_mul]; grind
    rw [heq] at hm; exact hm
  · have h2 : (0 : Q) < mk 1 2 (by omega) := by
      rw [zero_def]; unfold mk; rw [lt_iff_ltRep]; unfold ltRep; dsimp; omega
    have hsum : a + b < b + b := add_lt_add_right h b
    have hm := mul_lt_mul_of_pos_left hsum h2
    rw [mul_comm (mk 1 2 _), mul_comm (mk 1 2 _)] at hm
    have heq : (b + b) * mk 1 2 (by omega) = b := by
      refine Quotient.inductionOn b (fun x => Quotient.sound ?_)
      change ratEquiv (mulRep (addRep x x) ⟨1, 2, _⟩) x
      unfold ratEquiv addRep mulRep; simp only [Int.natCast_mul]; grind
    rw [heq] at hm; exact hm

def invPos (a : Q) (_ha : 0 < a) : Q :=
  Quotient.liftOn a
    (fun r =>
      if h : 0 < r.num then mk (r.den : Int) r.num.natAbs (by omega) else 0)
    (fun r₁ r₂ heq => by
      have heq' : ratEquiv r₁ r₂ := heq
      unfold ratEquiv at heq'
      have h12 : (0 < r₁.num) ↔ (0 < r₂.num) := by
        have d1 : (0 : Int) < r₁.den := by have := r₁.den_pos; omega
        have d2 : (0 : Int) < r₂.den := by have := r₂.den_pos; omega
        constructor <;> intro hp
        · have : 0 < r₂.num * (r₁.den : Int) := heq' ▸ Int.mul_pos hp d2
          exact Classical.byContradiction fun hle => by
            have hle' : r₂.num ≤ 0 := by omega
            have : r₂.num * (r₁.den : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt d1)
            omega
        · have : 0 < r₁.num * (r₂.den : Int) := heq'.symm ▸ Int.mul_pos hp d1
          exact Classical.byContradiction fun hle => by
            have hle' : r₁.num ≤ 0 := by omega
            have : r₁.num * (r₂.den : Int) ≤ 0 :=
              Int.mul_nonpos_of_nonpos_of_nonneg hle' (Int.le_of_lt d2)
            omega
      by_cases h1 : 0 < r₁.num
      · have h2 : 0 < r₂.num := h12.mp h1
        simp only [h1, h2, dite_true]
        apply Quotient.sound
        change ratEquiv ⟨(r₁.den : Int), r₁.num.natAbs, _⟩ ⟨(r₂.den : Int), r₂.num.natAbs, _⟩
        unfold ratEquiv
        have e1 : (r₁.num.natAbs : Int) = r₁.num := Int.natAbs_of_nonneg (by omega)
        have e2 : (r₂.num.natAbs : Int) = r₂.num := Int.natAbs_of_nonneg (by omega)
        grind
      · have h2 : ¬(0 < r₂.num) := fun h => h1 (h12.mpr h)
        simp only [h1, h2, dite_false])

theorem mul_invPos {a : Q} (ha : 0 < a) : a * invPos a ha = 1 := by
  refine Quotient.inductionOn a (fun r hr => ?_) ha
  have hpos : 0 < r.num := by
    change ofRep ⟨0, 1, by omega⟩ < ofRep r at hr
    rw [lt_iff_ltRep] at hr
    unfold ltRep at hr; dsimp at hr; omega
  change ofRep r * (if h : 0 < r.num then mk (r.den : Int) r.num.natAbs (by omega) else 0) = 1
  simp only [hpos, dite_true]
  apply Quotient.sound
  change ratEquiv (mulRep r ⟨(r.den : Int), r.num.natAbs, _⟩) ⟨1, 1, _⟩
  unfold ratEquiv mulRep
  simp only [Int.natCast_mul]
  have e : (r.num.natAbs : Int) = r.num := Int.natAbs_of_nonneg (by omega)
  grind

theorem invPos_pos {a : Q} (ha : 0 < a) : 0 < invPos a ha := by
  exact Classical.byContradiction fun hle => by
    have hle' : invPos a ha ≤ 0 := by
      rcases le_total (invPos a ha) 0 with h | h
      · exact h
      · exact absurd ⟨h, fun heq => by
          have hm := mul_invPos ha
          rw [← heq, mul_zero] at hm
          exact zero_lt_one.2 hm⟩ hle
    have hm := mul_le_mul_of_nonneg_left hle' ha.1
    rw [mul_invPos ha, mul_zero] at hm
    exact not_le_of_lt zero_lt_one hm

theorem archimedean (a : Q) : ∃ n : Nat, a < ofNat n := by
  refine Quotient.inductionOn a (fun r => ?_)
  refine ⟨r.num.natAbs + 1, ?_⟩
  change ofRep r < ofRep ⟨((r.num.natAbs + 1 : Nat) : Int), 1, by omega⟩
  rw [lt_iff_ltRep]
  unfold ltRep; dsimp
  have hd : (1 : Int) ≤ r.den := Int.ofNat_le.mpr r.den_pos
  have hn : r.num ≤ (r.num.natAbs : Int) := Int.le_natAbs
  have h1 : (r.num.natAbs : Int) + 1 ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) := by
    calc (r.num.natAbs : Int) + 1
        = ((r.num.natAbs : Int) + 1) * 1 := by omega
      _ ≤ ((r.num.natAbs : Int) + 1) * (r.den : Int) :=
          Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem sub_def (a b : Q) : a - b = a + (-b) := rfl

theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h0 : (-a + -b) + (a + b) = 0 := by
    calc (-a + -b) + (a + b)
        = ((-a) + a) + ((-b) + b) := by
          rw [add_assoc, ← add_assoc (-b) a b, add_comm (-b) a, add_assoc a (-b) b, ← add_assoc]
      _ = 0 := by rw [neg_add_cancel, neg_add_cancel, add_zero]
  have h : -(a + b) + (a + b) = (-a + -b) + (a + b) := by rw [neg_add_cancel, h0]
  have h4 := congrArg (· + (-(a + b))) h
  rw [add_assoc (-(a + b)), add_neg_cancel, add_zero, add_assoc (-a + -b), add_neg_cancel, add_zero] at h4
  exact h4

theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  have h : a * (-b) + a * b = -(a * b) + a * b := by
    rw [← left_distrib, neg_add_cancel, mul_zero, neg_add_cancel]
  have h2 := congrArg (· + (-(a * b))) h
  rw [add_assoc (a * (-b)), add_neg_cancel, add_zero, add_assoc (-(a * b)), add_neg_cancel, add_zero] at h2
  exact h2

theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem neg_zero : -(0 : Q) = 0 := by
  have h := add_neg_cancel (0 : Q)
  rw [zero_add] at h; exact h

theorem add_le_add {a b c d : Q} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 := add_le_add_right hab c
  have h2 := add_le_add_right hcd b
  rw [add_comm c b, add_comm d b] at h2
  exact le_trans h1 h2

theorem exists_lt (a : Q) : ∃ b : Q, b < a := by
  refine ⟨a + (-1), ?_⟩
  have h1 : a + (-1) < a + 0 := by
    rw [add_comm a (-1), add_comm a 0]
    exact add_lt_add_right (by
      have := neg_lt_neg zero_lt_one
      rw [neg_zero] at this; exact this) a
  rw [add_zero] at h1; exact h1

theorem exists_gt (a : Q) : ∃ b : Q, a < b := by
  refine ⟨a + 1, ?_⟩
  have h1 : a + 0 < a + 1 := by
    rw [add_comm a 0, add_comm a 1]
    exact add_lt_add_right zero_lt_one a
  rw [add_zero] at h1; exact h1

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

theorem mul_lt_mul_of_pos_right {a b c : Q} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

theorem le_of_not_lt_aux {a b : Q} (h : ¬(b < a)) : a ≤ b := by
  rcases le_total a b with hab | hba
  · exact hab
  · by_cases heq : b = a
    · exact heq ▸ le_refl b
    · exact absurd ⟨hba, heq⟩ h

end Q

-- ============================================================================
-- SECTION 2: Real Numbers (R) via Dedekind Cuts of Q
-- ============================================================================

structure R where
  L : Q → Prop
  nonempty : ∃ q, L q
  bounded : ∃ q, ¬ L q
  down : ∀ p q, p < q → L q → L p
  open_above : ∀ p, L p → ∃ q, p < q ∧ L q

namespace R

attribute [local instance] Classical.propDecidable

theorem ext {x y : R} (h : ∀ q, x.L q ↔ y.L q) : x = y := by
  cases x; cases y; congr; funext q; exact propext (h q)

theorem not_L_of_ge {x : R} {p q : Q} (hp : ¬ x.L p) (hpq : p ≤ q) : ¬ x.L q := by
  intro hq
  by_cases heq : p = q
  · exact hp (heq ▸ hq)
  · exact hp (x.down p q ⟨hpq, heq⟩ hq)

theorem lt_of_L_of_not_L {x : R} {p q : Q} (hp : x.L p) (hq : ¬ x.L q) : p < q := by
  exact Q.lt_of_not_le fun hqp => not_L_of_ge hq hqp hp

def ofQ (r : Q) : R where
  L q := q < r
  nonempty := Q.exists_lt r
  bounded := ⟨r, Q.lt_irrefl r⟩
  down _ _ hpq hqr := Q.lt_trans hpq hqr
  open_above _ hpr := Q.exists_between hpr

def ofNat (n : Nat) : R := ofQ (Q.ofNat n)
instance : OfNat R n where ofNat := ofNat n

def le (x y : R) : Prop := ∀ q, x.L q → y.L q
def lt (x y : R) : Prop := ∃ q, ¬ x.L q ∧ y.L q

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

theorem le_refl (x : R) : x ≤ x := fun _ h => h
theorem le_trans {x y z : R} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := fun q h => hyz q (hxy q h)
theorem le_antisymm {x y : R} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  ext fun q => ⟨hxy q, hyx q⟩

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  by_cases h : x ≤ y
  · exact Or.inl h
  · right
    have hex : ∃ p, x.L p ∧ ¬ y.L p := Classical.byContradiction fun hno =>
      h fun q hxq => Classical.byContradiction fun hnyq => hno ⟨q, hxq, hnyq⟩
    rcases hex with ⟨p, hxp, hnyp⟩
    intro q hyq
    have hqp : q < p := lt_of_L_of_not_L hyq hnyp
    exact x.down q p hqp hxp

theorem lt_iff_le_and_ne {x y : R} : x < y ↔ x ≤ y ∧ x ≠ y := by
  constructor
  · rintro ⟨q, hnxq, hyq⟩
    refine ⟨?_, fun heq => hnxq (heq ▸ hyq)⟩
    intro p hxp
    exact y.down p q (lt_of_L_of_not_L hxp hnxq) hyq
  · rintro ⟨hle, hne⟩
    exact Classical.byContradiction fun hno =>
      hne (le_antisymm hle fun q hyq =>
        Classical.byContradiction fun hnxq => hno ⟨q, hnxq, hyq⟩)

theorem lt_irrefl (x : R) : ¬(x < x) := fun ⟨_, hn, h⟩ => hn h
theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := (lt_iff_le_and_ne.mp h).1

theorem lt_of_le_of_lt {x y z : R} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  rcases hyz with ⟨q, hnyq, hzq⟩
  exact ⟨q, fun hxq => hnyq (hxy q hxq), hzq⟩

theorem lt_of_lt_of_le {x y z : R} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  rcases hxy with ⟨q, hnxq, hyq⟩
  exact ⟨q, hnxq, hyz q hyq⟩

theorem lt_trans {x y z : R} (hxy : x < y) (hyz : y < z) : x < z :=
  lt_of_lt_of_le hxy (le_of_lt hyz)

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) := ⟨@le_trans⟩
instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) := ⟨@lt_of_le_of_lt⟩
instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) := ⟨@lt_of_lt_of_le⟩
instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) := ⟨@lt_trans⟩

theorem not_le_of_lt {x y : R} (h : x < y) : ¬(y ≤ x) := by
  rcases h with ⟨q, hnxq, hyq⟩
  exact fun hyx => hnxq (hyx q hyq)

theorem lt_of_not_le {x y : R} (h : ¬(y ≤ x)) : x < y := by
  rcases le_total x y with hxy | hyx
  · exact lt_iff_le_and_ne.mpr ⟨hxy, fun heq => h (heq ▸ le_refl x)⟩
  · exact absurd hyx h

theorem not_lt_of_le {x y : R} (h : x ≤ y) : ¬(y < x) :=
  fun hlt => not_le_of_lt hlt h

theorem le_of_not_lt {x y : R} (h : ¬(y < x)) : x ≤ y :=
  Classical.byContradiction fun hnl => h (lt_of_not_le hnl)

theorem lt_trichotomy (x y : R) : x < y ∨ x = y ∨ y < x := by
  rcases le_total x y with hxy | hyx
  · by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · exact Or.inl (lt_iff_le_and_ne.mpr ⟨hxy, heq⟩)
  · by_cases heq : x = y
    · exact Or.inr (Or.inl heq)
    · exact Or.inr (Or.inr (lt_iff_le_and_ne.mpr ⟨hyx, fun h => heq h.symm⟩))

-- Completeness: sSup (least upper bound)
noncomputable def sSup (S : R → Prop) : R :=
  if h : (∃ x, S x) ∧ (∃ M, ∀ x, S x → x ≤ M) then
    { L := fun q => ∃ x, S x ∧ x.L q
      nonempty := by
        rcases h.1 with ⟨x, hx⟩
        rcases x.nonempty with ⟨q, hq⟩
        exact ⟨q, x, hx, hq⟩
      bounded := by
        rcases h.2 with ⟨M, hM⟩
        rcases M.bounded with ⟨q, hq⟩
        exact ⟨q, fun ⟨x, hx, hxq⟩ => hq (hM x hx q hxq)⟩
      down := fun p q hpq ⟨x, hx, hxq⟩ => ⟨x, hx, x.down p q hpq hxq⟩
      open_above := fun p ⟨x, hx, hxp⟩ => by
        rcases x.open_above p hxp with ⟨q, hpq, hxq⟩
        exact ⟨q, hpq, x, hx, hxq⟩ }
  else 0

theorem le_sSup {S : R → Prop} {M : R} (hM : ∀ x, S x → x ≤ M) {x : R} (hx : S x) :
    x ≤ sSup S := by
  have hcond : (∃ x, S x) ∧ (∃ M, ∀ x, S x → x ≤ M) := ⟨⟨x, hx⟩, ⟨M, hM⟩⟩
  unfold sSup
  simp only [hcond]
  intro q hxq
  exact ⟨x, hx, hxq⟩

theorem sSup_le {S : R → Prop} (hne : ∃ x, S x) {M : R} (hM : ∀ x, S x → x ≤ M) :
    sSup S ≤ M := by
  have hcond : (∃ x, S x) ∧ (∃ M, ∀ x, S x → x ≤ M) := ⟨hne, ⟨M, hM⟩⟩
  unfold sSup
  simp only [hcond]
  rintro q ⟨x, hx, hxq⟩
  exact hM x hx q hxq

theorem exists_lt_of_lt_sSup {S : R → Prop} (hne : ∃ x, S x) {M : R} (hM : ∀ x, S x → x ≤ M)
    {a : R} (ha : a < sSup S) : ∃ x, S x ∧ a < x := by
  have hcond : (∃ x, S x) ∧ (∃ M, ∀ x, S x → x ≤ M) := ⟨hne, ⟨M, hM⟩⟩
  have hsup : (sSup S).L = fun q => ∃ x, S x ∧ x.L q := by
    unfold sSup; simp [hcond]
  rcases ha with ⟨q, hnaq, hsq⟩
  rw [hsup] at hsq
  rcases hsq with ⟨x, hx, hxq⟩
  exact ⟨x, hx, q, hnaq, hxq⟩

-- Gap lemma for Dedekind cuts
private theorem exists_gap_aux (x : R) (ε : Q) (p : Q) (hp : x.L p) :
    ∀ n : Nat, (¬ x.L (p + Q.ofNat n * ε)) → ∃ a, x.L a ∧ ¬ x.L (a + ε) := by
  intro n
  induction n with
  | zero =>
    intro h0
    have e : p + Q.ofNat 0 * ε = p := by
      change p + 0 * ε = p; rw [Q.zero_mul, Q.add_zero]
    rw [e] at h0; exact absurd hp h0
  | succ k ih =>
    intro hsk
    by_cases hk : x.L (p + Q.ofNat k * ε)
    · refine ⟨p + Q.ofNat k * ε, hk, ?_⟩
      have e : p + Q.ofNat k * ε + ε = p + Q.ofNat (k + 1) * ε := by
        have hnat : Q.ofNat (k + 1) = Q.ofNat k + 1 := by
          apply Quotient.sound
          change ratEquiv ⟨((k + 1 : Nat) : Int), 1, _⟩ (Q.addRep ⟨(k : Int), 1, _⟩ ⟨1, 1, _⟩)
          unfold ratEquiv Q.addRep; simp
        rw [hnat, Q.right_distrib, Q.one_mul, Q.add_assoc]
      rw [e]; exact hsk
    · exact ih hk

theorem exists_gap (x : R) {ε : Q} (hε : 0 < ε) : ∃ a : Q, x.L a ∧ ¬ x.L (a + ε) := by
  rcases x.nonempty with ⟨p, hp⟩
  rcases x.bounded with ⟨b, hb⟩
  have hdiff : ∃ n : Nat, (b + (-p)) * Q.invPos ε hε < Q.ofNat n := Q.archimedean _
  rcases hdiff with ⟨n, hn⟩
  have h1 := Q.mul_lt_mul_of_pos_right hn hε
  rw [Q.mul_assoc, Q.mul_comm (Q.invPos ε hε) ε, Q.mul_invPos hε, Q.mul_one] at h1
  have h2 := Q.add_lt_add_right h1 p
  rw [Q.add_comm (b + (-p)) p, Q.add_comm (Q.ofNat n * ε) p] at h2
  have e : p + (b + (-p)) = b := by
    rw [Q.add_comm b (-p), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
  rw [e] at h2
  have hnb : ¬ x.L (p + Q.ofNat n * ε) := not_L_of_ge hb h2.1
  exact exists_gap_aux x ε p hp n hnb

-- Addition on R
def add (x y : R) : R where
  L q := ∃ a b, x.L a ∧ y.L b ∧ q = a + b
  nonempty := by
    rcases x.nonempty with ⟨a, ha⟩
    rcases y.nonempty with ⟨b, hb⟩
    exact ⟨a + b, a, b, ha, hb, rfl⟩
  bounded := by
    rcases x.bounded with ⟨a, ha⟩
    rcases y.bounded with ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    rintro ⟨a', b', ha', hb', heq⟩
    have h1 : a' < a := lt_of_L_of_not_L ha' ha
    have h2 : b' < b := lt_of_L_of_not_L hb' hb
    exact (Q.add_lt_add h1 h2).2 heq.symm
  down := fun p q hpq ⟨a, b, ha, hb, hq⟩ => by
    refine ⟨p + (-b), b, ?_, hb, ?_⟩
    · have h1 : p + (-b) < a := by
        have hlt := Q.add_lt_add_right (hq ▸ hpq) (-b)
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at hlt; exact hlt
      exact x.down _ a h1 ha
    · rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
  open_above := fun p ⟨a, b, ha, hb, hp⟩ => by
    rcases x.open_above a ha with ⟨a', haa', ha'⟩
    exact ⟨a' + b, hp ▸ Q.add_lt_add_right haa' b, a', b, ha', hb, rfl⟩

-- Negation on R: q < -x iff x < -q iff ∃ r < -q, ¬ x.L r
def neg (x : R) : R where
  L q := ∃ r, r < -q ∧ ¬ x.L r
  nonempty := by
    rcases x.bounded with ⟨r, hr⟩
    rcases Q.exists_gt r with ⟨s, hrs⟩
    refine ⟨-s, r, ?_, hr⟩
    rw [Q.neg_neg]; exact hrs
  bounded := by
    rcases x.nonempty with ⟨p, hp⟩
    refine ⟨-p, ?_⟩
    rintro ⟨r, hrp, hnr⟩
    rw [Q.neg_neg] at hrp
    exact hnr (x.down r p hrp hp)
  down := fun p q hpq ⟨r, hrq, hnr⟩ =>
    ⟨r, Q.lt_trans hrq (Q.neg_lt_neg hpq), hnr⟩
  open_above := fun p ⟨r, hrp, hnr⟩ => by
    rcases Q.exists_between hrp with ⟨s, hrs, hsp⟩
    refine ⟨-s, ?_, r, ?_, hnr⟩
    · have := Q.neg_lt_neg hsp; rw [Q.neg_neg] at this; exact this
    · rw [Q.neg_neg]; exact hrs

def sub (x y : R) : R := add x (neg y)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩

theorem add_comm (x y : R) : x + y = y + x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, Q.add_comm a b⟩
  · rintro ⟨a, b, ha, hb, rfl⟩; exact ⟨b, a, hb, ha, Q.add_comm a b⟩

theorem add_assoc (x y z : R) : (x + y) + z = x + (y + z) := by
  apply ext; intro q; constructor
  · rintro ⟨ab, c, ⟨a, b, ha, hb, rfl⟩, hc, rfl⟩
    exact ⟨a, b + c, ha, ⟨b, c, hb, hc, rfl⟩, Q.add_assoc a b c⟩
  · rintro ⟨a, bc, ha, ⟨b, c, hb, hc, rfl⟩, rfl⟩
    exact ⟨a + b, c, ⟨a, b, ha, hb, rfl⟩, hc, (Q.add_assoc a b c).symm⟩

theorem zero_add (x : R) : 0 + x = x := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, hb, rfl⟩
    have ha0 : a < 0 := ha
    have hlt : a + b < b := by
      have h1 := Q.add_lt_add_right ha0 b
      rw [Q.zero_add] at h1; exact h1
    exact x.down _ b hlt hb
  · intro hq
    rcases x.open_above q hq with ⟨b, hqb, hb⟩
    refine ⟨q + (-b), b, ?_, hb, ?_⟩
    · have h1 := Q.add_lt_add_right hqb (-b)
      rw [Q.add_neg_cancel] at h1; exact h1
    · rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]

theorem add_zero (x : R) : x + 0 = x := by rw [add_comm, zero_add]

theorem add_neg_cancel (x : R) : x + (-x) = 0 := by
  apply ext; intro q; constructor
  · rintro ⟨a, b, ha, ⟨r, hrb, hnr⟩, rfl⟩
    have har : a < r := lt_of_L_of_not_L ha hnr
    have hab : a < -b := Q.lt_trans har hrb
    have h1 := Q.add_lt_add_right hab b
    rw [Q.neg_add_cancel] at h1; exact h1
  · intro hq
    have hq0 : q < 0 := hq
    have hnegq : (0 : Q) < -q := by
      have := Q.neg_lt_neg hq0; rw [Q.neg_zero] at this; exact this
    have hhalf : (0 : Q) < (-q) * Q.mk 1 2 (by omega) := by
      have h2 : (0 : Q) < Q.mk 1 2 (by omega) := by
        rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
      exact Q.mul_pos hnegq h2
    rcases exists_gap x hhalf with ⟨a, ha, hna⟩
    have heq2 : (-q) * Q.mk 1 2 (by omega) + (-q) * Q.mk 1 2 (by omega) = -q := by
      rw [← Q.left_distrib]
      have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
        apply Quotient.sound
        change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
        unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
      rw [h1, Q.mul_one]
    refine ⟨a, q + (-a), ha, ?_, ?_⟩
    · refine ⟨a + (-q) * Q.mk 1 2 (by omega), ?_, hna⟩
      have hneg : -(q + (-a)) = a + (-q) := by
        rw [Q.neg_add, Q.neg_neg, Q.add_comm]
      rw [hneg]
      have hlt : (-q) * Q.mk 1 2 (by omega) < -q := by
        have h1 := Q.add_lt_add_right hhalf ((-q) * Q.mk 1 2 (by omega))
        rw [Q.zero_add, heq2] at h1; exact h1
      rw [Q.add_comm a _, Q.add_comm a (-q)]
      exact Q.add_lt_add_right hlt a
    · rw [Q.add_comm q (-a), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]

theorem neg_add_cancel (x : R) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem add_le_add_right {x y : R} (h : x ≤ y) (z : R) : x + z ≤ y + z := by
  rintro q ⟨a, b, ha, hb, rfl⟩
  exact ⟨a, b, h a ha, hb, rfl⟩

theorem add_le_add_left {x y : R} (h : x ≤ y) (z : R) : z + x ≤ z + y := by
  rw [add_comm z x, add_comm z y]; exact add_le_add_right h z

theorem add_le_add {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right hab c) (add_le_add_left hcd b)

theorem add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  refine lt_iff_le_and_ne.mpr ⟨add_le_add_right (le_of_lt h) z, ?_⟩
  intro heq
  apply (lt_iff_le_and_ne.mp h).2
  have h2 := congrArg (· + (-z)) heq
  rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem add_lt_add_left {x y : R} (h : x < y) (z : R) : z + x < z + y := by
  rw [add_comm z x, add_comm z y]; exact add_lt_add_right h z

theorem add_lt_add {a b c d : R} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right hab c) (add_lt_add_left hcd b)

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right h (-x + -y)
  have e1 : x + (-x + -y) = -y := by rw [← add_assoc, add_neg_cancel, zero_add]
  have e2 : y + (-x + -y) = -x := by
    rw [add_comm (-x) (-y), ← add_assoc, add_neg_cancel, zero_add]
  rw [e1, e2] at h1; exact h1

theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  have h1 := add_lt_add_right h (-x + -y)
  have e1 : x + (-x + -y) = -y := by rw [← add_assoc, add_neg_cancel, zero_add]
  have e2 : y + (-x + -y) = -x := by
    rw [add_comm (-x) (-y), ← add_assoc, add_neg_cancel, zero_add]
  rw [e1, e2] at h1; exact h1

theorem neg_neg (x : R) : -(-x) = x := by
  have h : -(-x) + (-x) = x + (-x) := by rw [neg_add_cancel, add_neg_cancel]
  have h2 := congrArg (· + x) h
  rw [add_assoc (-(-x)), neg_add_cancel, add_zero, add_assoc x, neg_add_cancel, add_zero] at h2
  exact h2

theorem neg_zero : -(0 : R) = 0 := by
  have h := add_neg_cancel (0 : R); rw [zero_add] at h; exact h

theorem neg_add (x y : R) : -(x + y) = -x + -y := by
  have h0 : (-x + -y) + (x + y) = 0 := by
    calc (-x + -y) + (x + y)
        = ((-x) + x) + ((-y) + y) := by
          rw [add_assoc, ← add_assoc (-y) x y, add_comm (-y) x, add_assoc x (-y) y, ← add_assoc]
      _ = 0 := by rw [neg_add_cancel, neg_add_cancel, add_zero]
  have h : -(x + y) + (x + y) = (-x + -y) + (x + y) := by rw [neg_add_cancel, h0]
  have h2 := congrArg (· + (-(x + y))) h
  rw [add_assoc (-(x + y)), add_neg_cancel, add_zero, add_assoc (-x + -y), add_neg_cancel, add_zero] at h2
  exact h2

theorem sub_def (x y : R) : x - y = x + (-y) := rfl

theorem sub_nonneg {x y : R} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add_right h y
    rw [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
  · intro h
    have h1 := add_le_add_right h (-y)
    rw [add_neg_cancel] at h1; exact h1

theorem sub_pos {x y : R} : 0 < x - y ↔ y < x := by
  constructor
  · intro h
    have h1 := add_lt_add_right h y
    rw [zero_add, sub_def, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
  · intro h
    have h1 := add_lt_add_right h (-y)
    rw [add_neg_cancel] at h1; exact h1

-- Multiplication on nonnegative reals, then extended to all R
def mulNN (x y : R) : R where
  L q := q < 0 ∨ ∃ a b, 0 < a ∧ 0 < b ∧ x.L a ∧ y.L b ∧ q < a * b
  nonempty := ⟨-1, Or.inl (by
    have := Q.neg_lt_neg Q.zero_lt_one; rw [Q.neg_zero] at this; exact this)⟩
  bounded := by
    rcases x.bounded with ⟨a, ha⟩
    rcases y.bounded with ⟨b, hb⟩
    -- pick a' > max(a, 0) and b' > max(b, 0)
    have ⟨a', ha', ha'pos⟩ : ∃ a', ¬ x.L a' ∧ 0 < a' := by
      rcases Q.le_total a 0 with h | h
      · exact ⟨1, not_L_of_ge ha (Q.le_trans h Q.zero_lt_one.1), Q.zero_lt_one⟩
      · rcases Q.exists_gt a with ⟨a', haa'⟩
        exact ⟨a', not_L_of_ge ha haa'.1, Q.lt_of_le_of_lt h haa'⟩
    have ⟨b', hb', hb'pos⟩ : ∃ b', ¬ y.L b' ∧ 0 < b' := by
      rcases Q.le_total b 0 with h | h
      · exact ⟨1, not_L_of_ge hb (Q.le_trans h Q.zero_lt_one.1), Q.zero_lt_one⟩
      · rcases Q.exists_gt b with ⟨b', hbb'⟩
        exact ⟨b', not_L_of_ge hb hbb'.1, Q.lt_of_le_of_lt h hbb'⟩
    refine ⟨a' * b', ?_⟩
    rintro (hneg | ⟨u, v, hu, hv, hxu, hyv, hlt⟩)
    · exact Q.not_le_of_lt (Q.lt_trans hneg (Q.mul_pos ha'pos hb'pos)) (Q.le_refl _)
    · have hua : u < a' := lt_of_L_of_not_L hxu ha'
      have hvb : v < b' := lt_of_L_of_not_L hyv hb'
      have h1 : u * v < a' * b' :=
        Q.lt_trans (Q.mul_lt_mul_of_pos_right hua hv) (Q.mul_lt_mul_of_pos_left hvb ha'pos)
      exact Q.lt_irrefl _ (Q.lt_trans hlt h1)
  down := fun p q hpq hq => by
    rcases hq with hneg | ⟨a, b, ha, hb, hxa, hyb, hlt⟩
    · exact Or.inl (Q.lt_trans hpq hneg)
    · exact Or.inr ⟨a, b, ha, hb, hxa, hyb, Q.lt_trans hpq hlt⟩
  open_above := fun p hp => by
    rcases hp with hneg | ⟨a, b, ha, hb, hxa, hyb, hlt⟩
    · rcases Q.exists_between hneg with ⟨q, hpq, hq0⟩
      exact ⟨q, hpq, Or.inl hq0⟩
    · rcases Q.exists_between hlt with ⟨q, hpq, hqab⟩
      exact ⟨q, hpq, Or.inr ⟨a, b, ha, hb, hxa, hyb, hqab⟩⟩

noncomputable def abs (x : R) : R := if 0 ≤ x then x else -x

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  unfold abs
  by_cases h : 0 ≤ x
  · simp [h]
  · simp only [h, ite_false]
    have hlt := lt_of_not_le h
    have := neg_lt_neg hlt; rw [neg_zero] at this; exact le_of_lt this

noncomputable def mul (x y : R) : R :=
  if 0 ≤ x then
    if 0 ≤ y then mulNN x y else -(mulNN x (-y))
  else
    if 0 ≤ y then -(mulNN (-x) y) else mulNN (-x) (-y)

noncomputable instance : Mul R := ⟨mul⟩

theorem mulNN_comm (x y : R) : mulNN x y = mulNN y x := by
  apply ext; intro q; constructor
  · rintro (h | ⟨a, b, ha, hb, hxa, hyb, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hyb, hxa, Q.mul_comm a b ▸ hlt⟩
  · rintro (h | ⟨a, b, ha, hb, hya, hxb, hlt⟩)
    · exact Or.inl h
    · exact Or.inr ⟨b, a, hb, ha, hxb, hya, Q.mul_comm a b ▸ hlt⟩

theorem mulNN_zero_left (y : R) : mulNN 0 y = 0 := by
  apply ext; intro q; constructor
  · rintro (h | ⟨a, _, ha, _, h0a, _, _⟩)
    · exact h
    · exact absurd (Q.lt_trans ha h0a) (Q.lt_irrefl 0)
  · intro h; exact Or.inl h

theorem mulNN_zero_right (x : R) : mulNN x 0 = 0 := by
  rw [mulNN_comm, mulNN_zero_left]

theorem mulNN_one_left {y : R} (hy : 0 ≤ y) : mulNN 1 y = y := by
  apply ext; intro q; constructor
  · rintro (h | ⟨a, b, ha, hb, h1a, hyb, hlt⟩)
    · exact hy q h
    · have h1a' : a < 1 := h1a
      have h1 : a * b < b := by
        have := Q.mul_lt_mul_of_pos_right h1a' hb; rw [Q.one_mul] at this; exact this
      exact y.down q b (Q.lt_trans hlt h1) hyb
  · intro hq
    by_cases hq0 : q ≤ 0
    · by_cases heq : q = 0
      · subst heq
        rcases y.open_above 0 hq with ⟨b, hb0, hyb⟩
        have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
          rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
        have hhalf1 : Q.mk 1 2 (by omega) < 1 := by
          rw [Q.one_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
        exact Or.inr ⟨Q.mk 1 2 (by omega), b, hhalf, hb0, hhalf1, hyb, Q.mul_pos hhalf hb0⟩
      · exact Or.inl ⟨hq0, heq⟩
    · have hqpos : (0 : Q) < q := Q.lt_of_not_le hq0
      rcases y.open_above q hq with ⟨b, hqb, hyb⟩
      have hbpos : (0 : Q) < b := Q.lt_trans hqpos hqb
      have hratio : q * Q.invPos b hbpos < 1 := by
        have := Q.mul_lt_mul_of_pos_right hqb (Q.invPos_pos hbpos)
        rw [Q.mul_invPos hbpos] at this; exact this
      rcases Q.exists_between hratio with ⟨a, ha1, ha2⟩
      have hapos : (0 : Q) < a := Q.lt_trans (Q.mul_pos hqpos (Q.invPos_pos hbpos)) ha1
      refine Or.inr ⟨a, b, hapos, hbpos, ha2, hyb, ?_⟩
      have := Q.mul_lt_mul_of_pos_right ha1 hbpos
      rw [Q.mul_assoc, Q.mul_comm (Q.invPos b hbpos) b, Q.mul_invPos hbpos, Q.mul_one] at this
      exact this

theorem mulNN_nonneg (x y : R) : 0 ≤ mulNN x y := fun _ h => Or.inl h

theorem mulNN_assoc (x y z : R) :
    mulNN (mulNN x y) z = mulNN x (mulNN y z) := by
  apply ext; intro q; constructor
  · rintro (h | ⟨ab, c, hab, hc, hxyab, hzc, hlt⟩)
    · exact Or.inl h
    · rcases hxyab with hneg | ⟨a, b, ha, hb, hxa, hyb, hablt⟩
      · exact absurd (Q.lt_trans hab hneg) (Q.lt_irrefl 0)
      · have hbc_pos : (0 : Q) < b * c := Q.mul_pos hb hc
        rcases x.open_above a hxa with ⟨a', haa', hxa'⟩
        rcases y.open_above b hyb with ⟨b', hbb', hyb'⟩
        rcases z.open_above c hzc with ⟨c', hcc', hzc'⟩
        have hb' : (0 : Q) < b' := Q.lt_trans hb hbb'
        have hc' : (0 : Q) < c' := Q.lt_trans hc hcc'
        have hbc' : b * c < b' * c' :=
          Q.lt_trans (Q.mul_lt_mul_of_pos_right hbb' hc) (Q.mul_lt_mul_of_pos_left hcc' hb')
        refine Or.inr ⟨a, b * c, ha, hbc_pos, hxa, Or.inr ⟨b', c', hb', hc', hyb', hzc', hbc'⟩, ?_⟩
        rw [← Q.mul_assoc]
        exact Q.lt_trans hlt (Q.mul_lt_mul_of_pos_right hablt hc)
  · rintro (h | ⟨a, bc, ha, hbc, hxa, hyzbc, hlt⟩)
    · exact Or.inl h
    · rcases hyzbc with hneg | ⟨b, c, hb, hc, hyb, hzc, hbclt⟩
      · exact absurd (Q.lt_trans hbc hneg) (Q.lt_irrefl 0)
      · have hab_pos : (0 : Q) < a * b := Q.mul_pos ha hb
        rcases x.open_above a hxa with ⟨a', haa', hxa'⟩
        rcases y.open_above b hyb with ⟨b', hbb', hyb'⟩
        have ha' : (0 : Q) < a' := Q.lt_trans ha haa'
        have hb' : (0 : Q) < b' := Q.lt_trans hb hbb'
        have hab' : a * b < a' * b' :=
          Q.lt_trans (Q.mul_lt_mul_of_pos_right haa' hb) (Q.mul_lt_mul_of_pos_left hbb' ha')
        refine Or.inr ⟨a * b, c, hab_pos, hc, Or.inr ⟨a', b', ha', hb', hxa', hyb', hab'⟩, hzc, ?_⟩
        rw [Q.mul_assoc]
        exact Q.lt_trans hlt (Q.mul_lt_mul_of_pos_left hbclt ha)

theorem mulNN_add_left {x y z : R} (_hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    mulNN x (y + z) = mulNN x y + mulNN x z := by
  apply ext; intro q; constructor
  · rintro (hneg | ⟨a, bc, ha, hbc, hxa, ⟨b, c, hyb, hzc, rfl⟩, hlt⟩)
    · have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
        rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
      have hq2 : q * Q.mk 1 2 (by omega) < 0 := by
        have := Q.mul_lt_mul_of_pos_right hneg hhalf; rw [Q.zero_mul] at this; exact this
      refine ⟨q * Q.mk 1 2 (by omega), q * Q.mk 1 2 (by omega), Or.inl hq2, Or.inl hq2, ?_⟩
      rw [← Q.left_distrib]
      have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
        apply Quotient.sound
        change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
        unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
      rw [h1, Q.mul_one]
    · -- q < a * (b + c) = a*b + a*c; split q into q1 < a*b and q2 < a*c
      have hdiff : 0 < (a * b + a * c) + (-q) := by
        rw [← Q.left_distrib]
        have := Q.add_lt_add_right hlt (-q); rw [Q.add_neg_cancel] at this; exact this
      have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
        rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
      let d : Q := ((a * b + a * c) + (-q)) * Q.mk 1 2 (by omega)
      have hd : 0 < d := Q.mul_pos hdiff hhalf
      have h2d : d + d = (a * b + a * c) + (-q) := by
        show ((a * b + a * c) + (-q)) * Q.mk 1 2 (by omega) +
             ((a * b + a * c) + (-q)) * Q.mk 1 2 (by omega) = (a * b + a * c) + (-q)
        rw [← Q.left_distrib]
        have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
          apply Quotient.sound
          change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
          unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
        rw [h1, Q.mul_one]
      refine ⟨a * b + (-d), a * c + (-d), ?_, ?_, ?_⟩
      · by_cases hb0 : 0 < b
        · exact Or.inr ⟨a, b, ha, hb0, hxa, hyb, by
            have := Q.add_lt_add_right (Q.neg_lt_neg hd) (a * b)
            rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this⟩
        · have hble : b ≤ 0 := Q.le_of_not_lt_aux hb0
          have h1 : a * b ≤ 0 := by
            have := Q.mul_le_mul_of_nonneg_left hble ha.1; rw [Q.mul_zero] at this; exact this
          have h2 : a * b + (-d) < 0 := by
            have := Q.add_lt_add_right (Q.neg_lt_neg hd) (a * b)
            rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this
            exact Q.lt_of_lt_of_le this h1
          exact Or.inl h2
      · by_cases hc0 : 0 < c
        · exact Or.inr ⟨a, c, ha, hc0, hxa, hzc, by
            have := Q.add_lt_add_right (Q.neg_lt_neg hd) (a * c)
            rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this⟩
        · have hcle : c ≤ 0 := Q.le_of_not_lt_aux hc0
          have h1 : a * c ≤ 0 := by
            have := Q.mul_le_mul_of_nonneg_left hcle ha.1; rw [Q.mul_zero] at this; exact this
          have h2 : a * c + (-d) < 0 := by
            have := Q.add_lt_add_right (Q.neg_lt_neg hd) (a * c)
            rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this
            exact Q.lt_of_lt_of_le this h1
          exact Or.inl h2
      · calc q = (a * b + a * c) + (-((a * b + a * c) + (-q))) := by
              rw [Q.neg_add, Q.neg_neg, Q.add_comm (-(a * b + a * c)) q, ← Q.add_assoc,
                  Q.add_comm (a * b + a * c) q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
          _ = (a * b + a * c) + (-(d + d)) := by rw [h2d]
          _ = (a * b + (-d)) + (a * c + (-d)) := by
              rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (a * c) (-d) (-d),
                  Q.add_comm (a * c) (-d), Q.add_assoc (-d) (a * c) (-d), ← Q.add_assoc,
                  Q.add_comm (-d) (a * c)]
  · rintro ⟨q₁, q₂, hq₁, hq₂, rfl⟩
    rcases hq₁ with h1neg | ⟨a₁, b, ha₁, hb, hxa₁, hyb, h1lt⟩
    · rcases hq₂ with h2neg | ⟨a₂, c, ha₂, hc, hxa₂, hzc, h2lt⟩
      · exact Or.inl (by
          have := Q.add_lt_add h1neg h2neg; rw [Q.add_zero] at this; exact this)
      · rcases y.open_above (-1) (hy (-1) (by
          have := Q.neg_lt_neg Q.zero_lt_one; rw [Q.neg_zero] at this; exact this)) with ⟨_, _, _⟩
        -- q₁ < 0 and q₂ < a₂ * c; pick b ∈ y with b > q₁ / a₂ (Wait: y ≥ 0 so -ε ∈ y!)
        -- Even simpler: since q₁ < 0, pick b < 0 in y such that a₂ * b > q₁!
        have hb_val : q₁ * Q.invPos a₂ ha₂ < 0 := by
          have := Q.mul_lt_mul_of_pos_right h1neg (Q.invPos_pos ha₂)
          rw [Q.zero_mul] at this; exact this
        rcases Q.exists_between hb_val with ⟨b, hb1, hb2⟩
        have hyb : y.L b := hy b hb2
        have h1 : q₁ < a₂ * b := by
          have := Q.mul_lt_mul_of_pos_left hb1 ha₂
          rw [Q.mul_comm a₂ (q₁ * _), Q.mul_assoc, Q.mul_comm (Q.invPos a₂ ha₂) a₂,
              Q.mul_invPos ha₂, Q.mul_one] at this
          exact this
        by_cases hbc : 0 < b + c
        · refine Or.inr ⟨a₂, b + c, ha₂, hbc, hxa₂, ⟨b, c, hyb, hzc, rfl⟩, ?_⟩
          rw [Q.left_distrib]; exact Q.add_lt_add h1 h2lt
        · have hbcle : b + c ≤ 0 := Q.le_of_not_lt_aux hbc
          have hle0 : a₂ * (b + c) ≤ 0 := by
            have := Q.mul_le_mul_of_nonneg_left hbcle ha₂.1; rw [Q.mul_zero] at this; exact this
          have hlt0 : q₁ + q₂ < a₂ * (b + c) := by
            rw [Q.left_distrib]; exact Q.add_lt_add h1 h2lt
          exact Or.inl (Q.lt_of_lt_of_le hlt0 hle0)
    · rcases hq₂ with h2neg | ⟨a₂, c, ha₂, hc, hxa₂, hzc, h2lt⟩
      · have hc_val : q₂ * Q.invPos a₁ ha₁ < 0 := by
          have := Q.mul_lt_mul_of_pos_right h2neg (Q.invPos_pos ha₁)
          rw [Q.zero_mul] at this; exact this
        rcases Q.exists_between hc_val with ⟨c, hc1, hc2⟩
        have hzc : z.L c := hz c hc2
        have h2 : q₂ < a₁ * c := by
          have := Q.mul_lt_mul_of_pos_left hc1 ha₁
          rw [Q.mul_comm a₁ (q₂ * _), Q.mul_assoc, Q.mul_comm (Q.invPos a₁ ha₁) a₁,
              Q.mul_invPos ha₁, Q.mul_one] at this
          exact this
        by_cases hbc : 0 < b + c
        · refine Or.inr ⟨a₁, b + c, ha₁, hbc, hxa₁, ⟨b, c, hyb, hzc, rfl⟩, ?_⟩
          rw [Q.left_distrib]; exact Q.add_lt_add h1lt h2
        · have hbcle : b + c ≤ 0 := Q.le_of_not_lt_aux hbc
          have hle0 : a₁ * (b + c) ≤ 0 := by
            have := Q.mul_le_mul_of_nonneg_left hbcle ha₁.1; rw [Q.mul_zero] at this; exact this
          have hlt0 : q₁ + q₂ < a₁ * (b + c) := by
            rw [Q.left_distrib]; exact Q.add_lt_add h1lt h2
          exact Or.inl (Q.lt_of_lt_of_le hlt0 hle0)
      · -- both positive: let a = max a₁ a₂
        rcases Q.le_total a₁ a₂ with h12 | h21
        · refine Or.inr ⟨a₂, b + c, ha₂, Q.lt_trans hb (by
              have := Q.add_lt_add_right hc b; rw [Q.zero_add, Q.add_comm] at this; exact this),
            hxa₂, ⟨b, c, hyb, hzc, rfl⟩, ?_⟩
          rw [Q.left_distrib]
          have h1' : q₁ < a₂ * b := Q.lt_of_lt_of_le h1lt (Q.mul_le_mul_of_nonneg_right h12 hb.1)
          exact Q.add_lt_add h1' h2lt
        · refine Or.inr ⟨a₁, b + c, ha₁, Q.lt_trans hb (by
              have := Q.add_lt_add_right hc b; rw [Q.zero_add, Q.add_comm] at this; exact this),
            hxa₁, ⟨b, c, hyb, hzc, rfl⟩, ?_⟩
          rw [Q.left_distrib]
          have h2' : q₂ < a₁ * c := Q.lt_of_lt_of_le h2lt (Q.mul_le_mul_of_nonneg_right h21 hc.1)
          exact Q.add_lt_add h1lt h2'

theorem mul_comm (x y : R) : x * y = y * x := by
  change mul x y = mul y x
  unfold mul
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y <;>
    simp only [hx, hy, ite_true, ite_false]
  · exact mulNN_comm x y
  · rw [mulNN_comm]
  · rw [mulNN_comm]
  · exact mulNN_comm (-x) (-y)

theorem mul_zero (x : R) : x * 0 = 0 := by
  change mul x 0 = 0; unfold mul
  by_cases hx : 0 ≤ x <;> simp [hx, le_refl, mulNN_zero_right, neg_zero]

theorem zero_mul (x : R) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem neg_nonneg_of_nonpos {x : R} (hx : x ≤ 0) : 0 ≤ -x := by
  have := neg_le_neg hx; rw [neg_zero] at this; exact this

theorem nonpos_of_neg_nonneg {x : R} (hx : 0 ≤ -x) : x ≤ 0 := by
  have := neg_le_neg hx; rw [neg_neg, neg_zero] at this; exact this

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by
  change mul x (-y) = -(mul x y)
  unfold mul
  by_cases hy0 : y = 0
  · subst hy0; simp [neg_zero, le_refl, mulNN_zero_right]
  · by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · have hny : ¬(0 ≤ -y) := fun h => hy0 (le_antisymm (nonpos_of_neg_nonneg h) hy)
      simp only [hx, hy, hny, ite_true, ite_false, neg_neg]
    · have hny : 0 ≤ -y := neg_nonneg_of_nonpos (le_of_lt (lt_of_not_le hy))
      simp only [hx, hy, hny, ite_true, ite_false, neg_neg]
    · have hny : ¬(0 ≤ -y) := fun h => hy0 (le_antisymm (nonpos_of_neg_nonneg h) hy)
      simp only [hx, hy, hny, ite_true, ite_false, neg_neg]
    · have hny : 0 ≤ -y := neg_nonneg_of_nonpos (le_of_lt (lt_of_not_le hy))
      simp only [hx, hy, hny, ite_true, ite_false, neg_neg]

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem mul_of_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : x * y = mulNN x y := by
  change mul x y = mulNN x y; unfold mul; simp [hx, hy]

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [mul_of_nonneg hx hy]; exact mulNN_nonneg x y

theorem one_mul (x : R) : 1 * x = x := by
  have h01 : (0 : R) ≤ 1 := fun q hq => Q.lt_trans hq Q.zero_lt_one
  by_cases hx : 0 ≤ x
  · rw [mul_of_nonneg h01 hx, mulNN_one_left hx]
  · have hnx : 0 ≤ -x := neg_nonneg_of_nonpos (le_of_lt (lt_of_not_le hx))
    have h := mul_of_nonneg h01 hnx
    rw [mulNN_one_left hnx, mul_neg] at h
    have h2 := congrArg (-·) h
    rw [neg_neg, neg_neg] at h2; exact h2

theorem mul_one (x : R) : x * 1 = x := by rw [mul_comm, one_mul]

theorem mul_assoc (x y z : R) : (x * y) * z = x * (y * z) := by
  -- Reduce to nonnegative x, y, z using neg_mul and mul_neg
  suffices hnn : ∀ a b c : R, 0 ≤ a → 0 ≤ b → 0 ≤ c → (a * b) * c = a * (b * c) by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;> rcases le_total 0 z with hz | hz
    · exact hnn x y z hx hy hz
    · have := hnn x y (-z) hx hy (neg_nonneg_of_nonpos hz)
      simp only [mul_neg] at this
      exact (neg_neg _).symm.trans ((congrArg (-·) this).trans (neg_neg _))
    · have := hnn x (-y) z hx (neg_nonneg_of_nonpos hy) hz
      simp only [mul_neg, neg_mul] at this; exact (neg_neg _).symm.trans (congrArg (-·) this |>.trans (neg_neg _))
    · have := hnn x (-y) (-z) hx (neg_nonneg_of_nonpos hy) (neg_nonneg_of_nonpos hz)
      simp only [mul_neg, neg_mul, neg_neg] at this; exact this
    · have := hnn (-x) y z (neg_nonneg_of_nonpos hx) hy hz
      simp only [neg_mul] at this; exact (neg_neg _).symm.trans (congrArg (-·) this |>.trans (neg_neg _))
    · have := hnn (-x) y (-z) (neg_nonneg_of_nonpos hx) hy (neg_nonneg_of_nonpos hz)
      simp only [mul_neg, neg_mul, neg_neg] at this; exact this
    · have := hnn (-x) (-y) z (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy) hz
      simp only [mul_neg, neg_mul, neg_neg] at this; exact this
    · have := hnn (-x) (-y) (-z) (neg_nonneg_of_nonpos hx) (neg_nonneg_of_nonpos hy) (neg_nonneg_of_nonpos hz)
      simp only [mul_neg, neg_mul, neg_neg] at this
      exact (neg_neg _).symm.trans (congrArg (-·) this |>.trans (neg_neg _))
  intro a b c ha hb hc
  rw [mul_of_nonneg ha hb, mul_of_nonneg (mulNN_nonneg a b) hc,
      mul_of_nonneg hb hc, mul_of_nonneg ha (mulNN_nonneg b c)]
  exact mulNN_assoc a b c

theorem left_distrib (x y z : R) : x * (y + z) = x * y + x * z := by
  -- First prove for x ≥ 0, then for x < 0 by neg_mul
  suffices hpos : ∀ a b c : R, 0 ≤ a → a * (b + c) = a * b + a * c by
    rcases le_total 0 x with hx | hx
    · exact hpos x y z hx
    · have h := hpos (-x) y z (neg_nonneg_of_nonpos hx)
      simp only [neg_mul] at h
      have h2 := congrArg (-·) h
      rw [neg_neg, neg_add, neg_neg, neg_neg] at h2; exact h2
  intro a b c ha
  have hnn : ∀ u v : R, 0 ≤ u → 0 ≤ v → a * (u + v) = a * u + a * v := fun u v hu hv => by
    rw [mul_of_nonneg ha (by have := add_le_add hu hv; rw [add_zero] at this; exact this),
        mul_of_nonneg ha hu, mul_of_nonneg ha hv]
    exact mulNN_add_left ha hu hv
  have hsub : ∀ u v : R, 0 ≤ u → 0 ≤ v → a * (u - v) = a * u - a * v := fun u v hu hv => by
    rcases le_total v u with hvu | huv
    · have huv' : 0 ≤ u - v := sub_nonneg.mpr hvu
      have h1 := hnn (u - v) v huv' hv
      have e : (u - v) + v = u := by rw [sub_def, add_assoc, neg_add_cancel, add_zero]
      rw [e] at h1
      have h2 := congrArg (· + -(a * v)) h1
      rw [add_assoc (a * (u - v)), add_neg_cancel, add_zero] at h2
      exact h2.symm
    · have hvu' : 0 ≤ v - u := sub_nonneg.mpr huv
      have h1 := hnn (v - u) u hvu' hu
      have e : (v - u) + u = v := by rw [sub_def, add_assoc, neg_add_cancel, add_zero]
      rw [e] at h1
      have hneg : u - v = -(v - u) := by rw [sub_def, sub_def, neg_add, neg_neg, add_comm]
      rw [hneg, mul_neg]
      have h3 := congrArg (· + -(a * (v - u)) + -(a * v)) h1
      have lhs : a * v + -(a * (v - u)) + -(a * v) = -(a * (v - u)) := by
        rw [add_comm (a * v) _, add_assoc, add_neg_cancel, add_zero]
      have rhs : a * (v - u) + a * u + -(a * (v - u)) + -(a * v) = a * u - a * v := by
        rw [add_comm (a * (v - u)) (a * u), add_assoc (a * u), add_neg_cancel, add_zero]; rfl
      rw [lhs, rhs] at h3; exact h3
  rcases le_total 0 b with hb | hb <;> rcases le_total 0 c with hc | hc
  · exact hnn b c hb hc
  · have h := hsub b (-c) hb (neg_nonneg_of_nonpos hc)
    rw [sub_def, neg_neg, sub_def, mul_neg, neg_neg] at h; exact h
  · have h := hsub c (-b) hc (neg_nonneg_of_nonpos hb)
    rw [sub_def, neg_neg, sub_def, mul_neg, neg_neg, add_comm c b, add_comm (a * c) (a * b)] at h
    exact h
  · have h := hnn (-b) (-c) (neg_nonneg_of_nonpos hb) (neg_nonneg_of_nonpos hc)
    rw [← neg_add, mul_neg, mul_neg, mul_neg, ← neg_add] at h
    have h2 := congrArg (-·) h; rw [neg_neg, neg_neg] at h2; exact h2

theorem right_distrib (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hdiff : 0 ≤ b - a := sub_nonneg.mpr hab
  have hm := mul_nonneg hc hdiff
  rw [sub_def, left_distrib, mul_neg] at hm
  exact sub_nonneg.mp hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left hab hc

theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  rw [mul_of_nonneg (le_of_lt ha) (le_of_lt hb)]
  rcases ha with ⟨p, hnp, hap⟩
  rcases hb with ⟨q, hnq, hbq⟩
  have hp : (0 : Q) ≤ p := Q.le_of_not_lt_aux hnp
  have hq : (0 : Q) ≤ q := Q.le_of_not_lt_aux hnq
  rcases a.open_above p hap with ⟨p', hpp', hap'⟩
  rcases b.open_above q hbq with ⟨q', hqq', hbq'⟩
  have hp' : (0 : Q) < p' := Q.lt_of_le_of_lt hp hpp'
  have hq' : (0 : Q) < q' := Q.lt_of_le_of_lt hq hqq'
  exact ⟨0, Q.lt_irrefl 0, Or.inr ⟨p', q', hp', hq', hap', hbq', Q.mul_pos hp' hq'⟩⟩

theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  have hm := mul_pos hc (sub_pos.mpr hab)
  rw [sub_def, left_distrib, mul_neg] at hm
  exact sub_pos.mp hm

theorem mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left hab hc

theorem zero_lt_one : (0 : R) < 1 := ⟨0, Q.lt_irrefl 0, Q.zero_lt_one⟩

-- Multiplicative inverse for x > 0, then extended to all R (with 0⁻¹ = 0)
def invPos (x : R) (hx : 0 < x) : R where
  L q := q ≤ 0 ∨ ∃ r, 0 < r ∧ ¬ x.L r ∧ q * r < 1
  nonempty := ⟨0, Or.inl (Q.le_refl 0)⟩
  bounded := by
    rcases hx with ⟨p, hnp, hxp⟩
    have hp : (0 : Q) ≤ p := Q.le_of_not_lt_aux hnp
    rcases x.open_above p hxp with ⟨a, hpa, hxa⟩
    have ha : (0 : Q) < a := Q.lt_of_le_of_lt hp hpa
    refine ⟨Q.invPos a ha, ?_⟩
    rintro (hle | ⟨r, hr, hnr, hlt⟩)
    · exact Q.not_le_of_lt (Q.invPos_pos ha) hle
    · have har : a < r := lt_of_L_of_not_L hxa hnr
      have h1 : 1 < Q.invPos a ha * r := by
        have := Q.mul_lt_mul_of_pos_left har (Q.invPos_pos ha)
        rw [Q.mul_comm (Q.invPos a ha) a, Q.mul_invPos ha] at this; exact this
      exact Q.lt_irrefl 1 (Q.lt_trans h1 hlt)
  down := fun p q hpq hq => by
    rcases hq with hq0 | ⟨r, hr, hnr, hlt⟩
    · exact Or.inl (Q.le_trans hpq.1 hq0)
    · exact Or.inr ⟨r, hr, hnr, Q.lt_trans (Q.mul_lt_mul_of_pos_right hpq hr) hlt⟩
  open_above := fun p hp => by
    rcases hp with hp0 | ⟨r, hr, hnr, hlt⟩
    · rcases x.bounded with ⟨b, hnb⟩
      have ⟨r, hnr, hr⟩ : ∃ r, ¬ x.L r ∧ 0 < r := by
        rcases Q.le_total b 0 with h | h
        · exact ⟨1, not_L_of_ge hnb (Q.le_trans h Q.zero_lt_one.1), Q.zero_lt_one⟩
        · rcases Q.exists_gt b with ⟨r, hbr⟩
          exact ⟨r, not_L_of_ge hnb hbr.1, Q.lt_of_le_of_lt h hbr⟩
      have hqpos : (0 : Q) < Q.invPos r hr * Q.mk 1 2 (by omega) := by
        have h2 : (0 : Q) < Q.mk 1 2 (by omega) := by
          rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
        exact Q.mul_pos (Q.invPos_pos hr) h2
      refine ⟨Q.invPos r hr * Q.mk 1 2 (by omega), Q.lt_of_le_of_lt hp0 hqpos, Or.inr ⟨r, hr, hnr, ?_⟩⟩
      rw [Q.mul_comm (Q.invPos r hr) _, Q.mul_assoc, Q.mul_comm (Q.invPos r hr) r, Q.mul_invPos hr, Q.mul_one]
      rw [Q.one_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
    · have h1 : p < Q.invPos r hr := by
        have := Q.mul_lt_mul_of_pos_right hlt (Q.invPos_pos hr)
        rw [Q.mul_assoc, Q.mul_invPos hr, Q.mul_one, Q.one_mul] at this; exact this
      rcases Q.exists_between h1 with ⟨q, hpq, hqr⟩
      refine ⟨q, hpq, Or.inr ⟨r, hr, hnr, ?_⟩⟩
      have := Q.mul_lt_mul_of_pos_right hqr hr
      rw [Q.mul_comm (Q.invPos r hr) r, Q.mul_invPos hr] at this; exact this

theorem invPos_pos {x : R} (hx : 0 < x) : 0 < invPos x hx := by
  refine ⟨0, Q.lt_irrefl 0, Or.inl (Q.le_refl 0)⟩

theorem mul_invPos {x : R} (hx : 0 < x) : x * invPos x hx = 1 := by
  rw [mul_of_nonneg (le_of_lt hx) (le_of_lt (invPos_pos hx))]
  apply ext; intro q; constructor
  · rintro (hneg | ⟨a, b, ha, hb, hxa, hbcut, hlt⟩)
    · exact Q.lt_trans hneg Q.zero_lt_one
    · rcases hbcut with hb0 | ⟨r, hr, hnr, hbr⟩
      · exact absurd (Q.lt_of_lt_of_le hb hb0) (Q.lt_irrefl 0)
      · have har : a < r := lt_of_L_of_not_L hxa hnr
        have h1 : a * b < b * r := by
          rw [Q.mul_comm b r]; exact Q.mul_lt_mul_of_pos_right har hb
        exact Q.lt_trans hlt (Q.lt_trans h1 hbr)
  · intro hq1
    have hq1' : q < 1 := hq1
    by_cases hq0 : q ≤ 0
    · by_cases heq : q = 0
      · subst heq
        have ⟨p, hnp, hxp⟩ := hx
        rcases x.open_above p hxp with ⟨a, hpa, hxa⟩
        have ha : (0 : Q) < a := Q.lt_of_le_of_lt (Q.le_of_not_lt_aux hnp) hpa
        rcases (invPos x hx).open_above 0 (Or.inl (Q.le_refl 0)) with ⟨b, hb, hbinv⟩
        exact Or.inr ⟨a, b, ha, hb, hxa, hbinv, Q.mul_pos ha hb⟩
      · exact Or.inl ⟨hq0, heq⟩
    · have hqpos : (0 : Q) < q := Q.lt_of_not_le hq0
      have ⟨p0, hnp0, hxp0⟩ := hx
      rcases x.open_above p0 hxp0 with ⟨a0, hpa0, hxa0⟩
      have ha0 : (0 : Q) < a0 := Q.lt_of_le_of_lt (Q.le_of_not_lt_aux hnp0) hpa0
      have h1q : (0 : Q) < 1 + (-q) := by
        have := Q.add_lt_add_right hq1' (-q); rw [Q.add_neg_cancel] at this; exact this
      -- We want u ∈ x, r ∉ x with u > 0 and q * r < u.
      -- Take ε = a0 * (1 - q) * invPos (1 + 1) ... actually q < 1 => ∃ ε > 0 with q * (a0 + ε) < a0!
      -- Wait: if u ≥ a0 and r = u + ε, then q * r = q * u + q * ε < u iff q * ε < (1 - q) * u.
      -- Since u ≥ a0, it suffices that ε < a0 * (1 - q) / q!
      have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
        rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
      have hhalf_a0 : (0 : Q) < a0 * Q.mk 1 2 (by omega) := Q.mul_pos ha0 hhalf
      have heps2_pos : (0 : Q) < (a0 * Q.mk 1 2 (by omega)) * (1 + (-q)) * Q.invPos q hqpos :=
        Q.mul_pos (Q.mul_pos hhalf_a0 h1q) (Q.invPos_pos hqpos)
      have ⟨δ, hδpos, hδ1, hδ2⟩ :
          ∃ δ : Q, 0 < δ ∧ δ < a0 * Q.mk 1 2 (by omega) ∧
            δ < (a0 * Q.mk 1 2 (by omega)) * (1 + (-q)) * Q.invPos q hqpos := by
        rcases Q.le_total (a0 * Q.mk 1 2 (by omega))
            ((a0 * Q.mk 1 2 (by omega)) * (1 + (-q)) * Q.invPos q hqpos) with hle | hle
        · rcases Q.exists_between hhalf_a0 with ⟨δ, h1, h2⟩
          exact ⟨δ, h1, h2, Q.lt_of_lt_of_le h2 hle⟩
        · rcases Q.exists_between heps2_pos with ⟨δ, h1, h2⟩
          exact ⟨δ, h1, Q.lt_of_lt_of_le h2 hle, h2⟩
      rcases exists_gap x hδpos with ⟨u, hxu, hnuδ⟩
      have ha0_lt : a0 < u + δ := lt_of_L_of_not_L hxa0 hnuδ
      have hu_gt : a0 * Q.mk 1 2 (by omega) < u := by
        have hsum : a0 * Q.mk 1 2 (by omega) + a0 * Q.mk 1 2 (by omega) = a0 := by
          rw [← Q.left_distrib]
          have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
            apply Quotient.sound
            change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
            unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
          rw [h1, Q.mul_one]
        have h1a : a0 * Q.mk 1 2 (by omega) + δ < a0 := by
          have := Q.add_lt_add_right hδ1 (a0 * Q.mk 1 2 (by omega))
          rw [Q.add_comm δ _, hsum] at this; exact this
        have h1 : a0 * Q.mk 1 2 (by omega) + δ < u + δ := Q.lt_trans h1a ha0_lt
        have h2 := Q.add_lt_add_right h1 (-δ)
        rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h2
        exact h2
      have hupos : (0 : Q) < u := Q.lt_trans hhalf_a0 hu_gt
      have hrpos : (0 : Q) < u + δ := Q.lt_trans ha0 ha0_lt
      -- Check q * (u + δ) < u:
      have hqδ : q * δ < u * (1 + (-q)) := by
        have h1 := Q.mul_lt_mul_of_pos_right hδ2 hqpos
        rw [Q.mul_assoc, Q.mul_comm (Q.invPos q hqpos) q, Q.mul_invPos hqpos, Q.mul_one, Q.mul_comm δ q] at h1
        have h2 := Q.mul_lt_mul_of_pos_right hu_gt h1q
        exact Q.lt_trans h1 h2
      have hqur : q * (u + δ) < u := by
        rw [Q.left_distrib]
        have h1 := Q.add_lt_add_right hqδ (q * u)
        rw [Q.add_comm (q * δ) (q * u)] at h1
        have hrhs : u * (1 + (-q)) + q * u = u := by
          rw [Q.left_distrib, Q.mul_one, Q.mul_neg, Q.mul_comm q u, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        rw [hrhs] at h1; exact h1
      -- Now q / u < 1 / (u + δ), pick b strictly between them!
      have hbu : q * Q.invPos u hupos < Q.invPos (u + δ) hrpos := by
        have h1 := Q.mul_lt_mul_of_pos_right hqur (Q.invPos_pos hupos)
        rw [Q.mul_invPos hupos] at h1
        have h2 := Q.mul_lt_mul_of_pos_right h1 (Q.invPos_pos hrpos)
        rw [Q.one_mul] at h2
        have hlhs : q * (u + δ) * Q.invPos u hupos * Q.invPos (u + δ) hrpos = q * Q.invPos u hupos := by
          calc q * (u + δ) * Q.invPos u hupos * Q.invPos (u + δ) hrpos
              = (q * Q.invPos u hupos) * ((u + δ) * Q.invPos (u + δ) hrpos) := by
                rw [Q.mul_assoc q (u + δ), Q.mul_comm (u + δ) (Q.invPos u hupos),
                    ← Q.mul_assoc q (Q.invPos u hupos), Q.mul_assoc (q * Q.invPos u hupos)]
            _ = q * Q.invPos u hupos := by rw [Q.mul_invPos hrpos, Q.mul_one]
        rw [hlhs] at h2; exact h2
      rcases Q.exists_between hbu with ⟨b, hb1, hb2⟩
      have hbpos : (0 : Q) < b := Q.lt_trans (Q.mul_pos hqpos (Q.invPos_pos hupos)) hb1
      refine Or.inr ⟨u, b, hupos, hbpos, hxu, Or.inr ⟨u + δ, hrpos, hnuδ, ?_⟩, ?_⟩
      · have := Q.mul_lt_mul_of_pos_right hb2 hrpos
        rw [Q.mul_comm (Q.invPos (u + δ) hrpos) (u + δ), Q.mul_invPos hrpos] at this; exact this
      · have := Q.mul_lt_mul_of_pos_left hb1 hupos
        rw [Q.mul_comm u (q * _), Q.mul_assoc, Q.mul_comm (Q.invPos u hupos) u, Q.mul_invPos hupos, Q.mul_one] at this
        exact this

noncomputable def inv (x : R) : R :=
  if h : 0 < x then invPos x h
  else if h' : 0 < -x then -(invPos (-x) h')
  else 0

noncomputable def div (x y : R) : R := x * inv y

noncomputable instance : Div R := ⟨div⟩

theorem mul_inv_cancel {x : R} (hx : x ≠ 0) : x * inv x = 1 := by
  unfold inv
  rcases lt_trichotomy 0 x with hpos | heq | hneg
  · simp only [hpos, dite_true]; exact mul_invPos hpos
  · exact absurd heq.symm hx
  · have hnp : ¬(0 < x) := not_lt_of_le (le_of_lt hneg)
    have hnpos : 0 < -x := by have := neg_lt_neg hneg; rw [neg_zero] at this; exact this
    simp only [hnp, hnpos, dite_false, dite_true, mul_neg]
    have h := mul_invPos hnpos
    rw [neg_mul] at h
    exact h

theorem inv_pos {x : R} (hx : 0 < x) : 0 < inv x := by
  unfold inv; simp only [hx, dite_true]; exact invPos_pos hx

-- abs, max, min, sqrt, Archimedean, density of Q
theorem abs_of_nonneg {x : R} (hx : 0 ≤ x) : abs x = x := by unfold abs; simp [hx]
theorem abs_of_neg {x : R} (hx : x < 0) : abs x = -x := by
  unfold abs; have h : ¬(0 ≤ x) := not_le_of_lt hx; simp [h]
theorem abs_neg (x : R) : abs (-x) = abs x := by
  rcases lt_trichotomy 0 x with h | rfl | h
  · rw [abs_of_nonneg (le_of_lt h), abs_of_neg (by have := neg_lt_neg h; rw [neg_zero] at this; exact this), neg_neg]
  · rw [neg_zero]
  · rw [abs_of_neg h, abs_of_nonneg (by have := neg_lt_neg h; rw [neg_zero] at this; exact le_of_lt this)]

theorem le_abs_self (x : R) : x ≤ abs x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]; exact le_refl x
  · exact le_trans h (abs_nonneg x)

theorem neg_le_abs_self (x : R) : -x ≤ abs x := by
  rw [← abs_neg x]; exact le_abs_self (-x)

theorem abs_le_iff {x a : R} : abs x ≤ a ↔ -a ≤ x ∧ x ≤ a := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self x) h⟩
    have := neg_le_neg (le_trans (neg_le_abs_self x) h); rw [neg_neg] at this; exact this
  · rintro ⟨h1, h2⟩
    rcases lt_trichotomy 0 x with h | rfl | h
    · rw [abs_of_nonneg (le_of_lt h)]; exact h2
    · rw [abs_of_nonneg (le_refl 0)]; exact h2
    · rw [abs_of_neg h]
      have := neg_le_neg h1; rw [neg_neg] at this; exact this

theorem abs_add (x y : R) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le_iff.mpr
  refine ⟨?_, add_le_add (le_abs_self x) (le_abs_self y)⟩
  rw [neg_add]
  have h1 := neg_le_neg (neg_le_abs_self x); rw [neg_neg] at h1
  have h2 := neg_le_neg (neg_le_abs_self y); rw [neg_neg] at h2
  exact add_le_add h1 h2

theorem abs_mul (x y : R) : abs (x * y) = abs x * abs y := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (mul_nonneg hx hy)]
  · have hny := neg_nonneg_of_nonpos hy
    have hxy : 0 ≤ -(x * y) := by rw [← mul_neg]; exact mul_nonneg hx hny
    rw [abs_of_nonneg hx, ← abs_neg y, abs_of_nonneg hny, ← abs_neg (x * y), abs_of_nonneg hxy, mul_neg]
  · have hnx := neg_nonneg_of_nonpos hx
    have hxy : 0 ≤ -(x * y) := by rw [← neg_mul]; exact mul_nonneg hnx hy
    rw [← abs_neg x, abs_of_nonneg hnx, abs_of_nonneg hy, ← abs_neg (x * y), abs_of_nonneg hxy, neg_mul]
  · have hnx := neg_nonneg_of_nonpos hx
    have hny := neg_nonneg_of_nonpos hy
    have hxy : 0 ≤ x * y := by
      have := mul_nonneg hnx hny; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [← abs_neg x, abs_of_nonneg hnx, ← abs_neg y, abs_of_nonneg hny, abs_of_nonneg hxy, neg_mul, mul_neg, neg_neg]

noncomputable def max (x y : R) : R := if x ≤ y then y else x
noncomputable def min (x y : R) : R := if x ≤ y then x else y

theorem le_max_left (x y : R) : x ≤ max x y := by
  unfold max; by_cases h : x ≤ y
  · simp [h]
  · simp [h, le_refl]
theorem le_max_right (x y : R) : y ≤ max x y := by
  unfold max; by_cases h : x ≤ y
  · simp [h, le_refl]
  · simp [h, le_of_lt (lt_of_not_le h)]
theorem max_le {x y z : R} (hx : x ≤ z) (hy : y ≤ z) : max x y ≤ z := by
  unfold max; by_cases h : x ≤ y <;> simp [h, hx, hy]

theorem min_le_left (x y : R) : min x y ≤ x := by
  unfold min; by_cases h : x ≤ y
  · simp [h, le_refl]
  · simp [h, le_of_lt (lt_of_not_le h)]
theorem min_le_right (x y : R) : min x y ≤ y := by
  unfold min; by_cases h : x ≤ y
  · simp [h]
  · simp [h, le_refl]
theorem le_min {x y z : R} (hx : z ≤ x) (hy : z ≤ y) : z ≤ min x y := by
  unfold min; by_cases h : x ≤ y <;> simp [h, hx, hy]

-- Square root via sSup
noncomputable def sqrt (x : R) : R :=
  if 0 ≤ x then sSup (fun t => 0 ≤ t ∧ t * t ≤ x) else 0

theorem sqrt_nonneg (x : R) : 0 ≤ sqrt x := by
  unfold sqrt
  by_cases h : 0 ≤ x
  · simp only [h, ite_true]
    have hbd : ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ x + 1 := by
      rintro t ⟨ht, htt⟩
      rcases le_total t 1 with h1 | h1
      · have := add_le_add h h1; rw [zero_add] at this; exact this
      · have h2 : t ≤ t * t := by
          have := mul_le_mul_of_nonneg_left h1 ht; rw [mul_one] at this; exact this
        have h3 : x ≤ x + 1 := by
          have := add_le_add_left (le_of_lt zero_lt_one) x; rw [add_zero] at this; exact this
        exact le_trans (le_trans h2 htt) h3
    exact le_sSup hbd ⟨le_refl 0, by rw [zero_mul]; exact h⟩
  · simp only [h, ite_false]; exact le_refl 0

theorem archimedean (x : R) : ∃ n : Nat, x < ofNat n := by
  rcases x.bounded with ⟨b, hb⟩
  rcases Q.archimedean b with ⟨n, hn⟩
  refine ⟨n, b, hb, hn⟩

theorem exists_ofQ_between {x y : R} (h : x < y) : ∃ q : Q, x < ofQ q ∧ ofQ q < y := by
  rcases h with ⟨p, hnxp, hyp⟩
  rcases y.open_above p hyp with ⟨q, hpq, hyq⟩
  refine ⟨q, ⟨p, hnxp, hpq⟩, ?_⟩
  rcases y.open_above q hyq with ⟨r, hqr, hyr⟩
  exact ⟨q, Q.lt_irrefl q, hyq⟩

-- Additional handy R lemmas
theorem inv_mul_cancel {x : R} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_def, left_distrib, mul_neg]; rfl

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_def, right_distrib, neg_mul]; rfl

theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a

theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [sub_def, add_assoc, add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [sub_def, add_assoc, neg_add_cancel, add_zero]

theorem sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases le_total 0 a with h | h
  · exact mul_nonneg h h
  · have hn := neg_nonneg_of_nonpos h
    have := mul_nonneg hn hn
    rw [neg_mul, mul_neg, neg_neg] at this; exact this

theorem mul_le_mul_of_nonneg {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * c ≤ b * d := by
  rcases le_total 0 c with hc | hc
  · exact le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd (le_trans ha hab))
  · have h1 : a * c ≤ 0 := by
      have := mul_nonneg ha (neg_nonneg_of_nonpos hc); rw [mul_neg] at this; exact nonpos_of_neg_nonneg this
    exact le_trans h1 (mul_nonneg (le_trans ha hab) hd)

theorem lt_add_one (x : R) : x < x + 1 := by
  have := add_lt_add_left zero_lt_one x; rw [add_zero] at this; exact this

theorem zero_lt_two : (0 : R) < 2 := by
  have h12 : (1 : R) < 2 := ⟨1, Q.lt_irrefl 1, by
    change (1 : Q) < Q.ofNat 2
    rw [Q.one_def]; unfold Q.ofNat Q.ofInt Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega⟩
  exact lt_trans zero_lt_one h12

theorem two_eq_one_add_one : (2 : R) = 1 + 1 := by
  apply ext; intro q; constructor
  · intro hq
    have hq2 : q < Q.ofNat 2 := hq
    have h11 : Q.ofNat 2 = (1 : Q) + 1 := by
      apply Quotient.sound
      change ratEquiv ⟨2, 1, _⟩ (Q.addRep ⟨1, 1, _⟩ ⟨1, 1, _⟩)
      unfold ratEquiv Q.addRep; simp
    rw [h11] at hq2
    have hdiff : (0 : Q) < ((1 : Q) + 1) + (-q) := by
      have := Q.add_lt_add_right hq2 (-q); rw [Q.add_neg_cancel] at this; exact this
    have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
      rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
    let d := (((1 : Q) + 1) + (-q)) * Q.mk 1 2 (by omega)
    have hd : (0 : Q) < d := Q.mul_pos hdiff hhalf
    have h2d : d + d = ((1 : Q) + 1) + (-q) := by
      show (((1 : Q) + 1) + (-q)) * Q.mk 1 2 (by omega) +
           (((1 : Q) + 1) + (-q)) * Q.mk 1 2 (by omega) = ((1 : Q) + 1) + (-q)
      rw [← Q.left_distrib]
      have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
        apply Quotient.sound
        change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
        unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
      rw [h1, Q.mul_one]
    refine ⟨1 + (-d), 1 + (-d), ?_, ?_, ?_⟩
    · change 1 + (-d) < 1
      have := Q.add_lt_add_right (Q.neg_lt_neg hd) 1
      rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this
    · change 1 + (-d) < 1
      have := Q.add_lt_add_right (Q.neg_lt_neg hd) 1
      rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this
    · calc q = ((1 : Q) + 1) + (-(((1 : Q) + 1) + (-q))) := by
            rw [Q.neg_add, Q.neg_neg, Q.add_comm (-((1 : Q) + 1)) q, ← Q.add_assoc,
                Q.add_comm ((1 : Q) + 1) q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        _ = ((1 : Q) + 1) + (-(d + d)) := by rw [h2d]
        _ = (1 + (-d)) + (1 + (-d)) := by
            rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (1 : Q) (-d) (-d),
                Q.add_comm (1 : Q) (-d), Q.add_assoc (-d) (1 : Q) (-d), ← Q.add_assoc,
                Q.add_comm (-d) (1 : Q)]
  · rintro ⟨a, b, ha, hb, rfl⟩
    have ha1 : a < 1 := ha
    have hb1 : b < 1 := hb
    have h11 : (1 : Q) + 1 = Q.ofNat 2 := by
      apply Quotient.sound
      change ratEquiv (Q.addRep ⟨1, 1, _⟩ ⟨1, 1, _⟩) ⟨2, 1, _⟩
      unfold ratEquiv Q.addRep; simp
    change a + b < Q.ofNat 2
    rw [← h11]; exact Q.add_lt_add ha1 hb1

theorem sqrt_sq_eq {x : R} (hx : 0 ≤ x) : sqrt x * sqrt x = x := by
  have hbd : ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ x + 1 := by
    rintro t ⟨ht, htt⟩
    rcases le_total t 1 with h1 | h1
    · have := add_le_add hx h1; rw [zero_add] at this; exact this
    · have h2 : t ≤ t * t := by
        have := mul_le_mul_of_nonneg_left h1 ht; rw [mul_one] at this; exact this
      exact le_trans (le_trans h2 htt) (le_of_lt (lt_add_one x))
  have hne : ∃ t, 0 ≤ t ∧ t * t ≤ x := ⟨0, le_refl 0, by rw [zero_mul]; exact hx⟩
  have hs_eq : sqrt x = sSup (fun t => 0 ≤ t ∧ t * t ≤ x) := by unfold sqrt; simp [hx]
  have hs_nn : 0 ≤ sqrt x := sqrt_nonneg x
  apply le_antisymm
  · -- sqrt x * sqrt x ≤ x
    exact le_of_not_lt fun hlt => by
      have hpos : 0 < sqrt x := by
        rcases lt_trichotomy 0 (sqrt x) with h | h | h
        · exact h
        · rw [← h, zero_mul] at hlt; exact absurd hlt (not_lt_of_le hx)
        · exact absurd h (not_lt_of_le hs_nn)
      have hdiff : 0 < sqrt x * sqrt x - x := sub_pos.mpr hlt
      let ε := min (sqrt x) ((sqrt x * sqrt x - x) * inv (2 * sqrt x))
      have h2s : 0 < 2 * sqrt x := mul_pos zero_lt_two hpos
      have hεpos : 0 < ε := by
        show 0 < min (sqrt x) ((sqrt x * sqrt x - x) * inv (2 * sqrt x))
        unfold min
        by_cases hc : sqrt x ≤ (sqrt x * sqrt x - x) * inv (2 * sqrt x)
        · simp [hc, hpos]
        · simp [hc, mul_pos hdiff (inv_pos h2s)]
      have hlt_s : sqrt x - ε < sqrt x := by
        have := add_lt_add_left (neg_lt_neg hεpos) (sqrt x)
        rw [neg_zero, add_zero] at this; exact this
      rw [hs_eq] at hlt_s
      rcases exists_lt_of_lt_sSup hne hbd hlt_s with ⟨t, ⟨ht_nn, htt⟩, hst⟩
      rw [← hs_eq] at hst
      -- sqrt x - ε ≥ 0 since ε ≤ sqrt x
      have hse_nn : 0 ≤ sqrt x - ε := sub_nonneg.mpr (min_le_left _ _)
      have hsq : (sqrt x - ε) * (sqrt x - ε) < t * t := by
        have h1 := mul_lt_mul_of_pos_right hst (lt_of_le_of_lt hse_nn hst)
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hst) hse_nn
        exact lt_of_le_of_lt h2 h1
      have hge : x ≤ (sqrt x - ε) * (sqrt x - ε) := by
        have hexp : (sqrt x - ε) * (sqrt x - ε) = sqrt x * sqrt x - 2 * sqrt x * ε + ε * ε := by
          rw [mul_sub, sub_mul, sub_mul, two_eq_one_add_one, right_distrib, one_mul, right_distrib]
          have e1 : sqrt x * ε = ε * sqrt x := mul_comm _ _
          rw [← e1, sub_def, sub_def, sub_def, sub_def, neg_add, neg_neg]
          -- (s*s + -(s*e)) + (-(s*e) + e*e) = (s*s + (-(s*e) + -(s*e))) + e*e
          rw [add_assoc (sqrt x * sqrt x), ← add_assoc (-(sqrt x * ε)) (-(sqrt x * ε)),
              ← add_assoc (sqrt x * sqrt x), ← neg_add]
        rw [hexp]
        have h2se : 2 * sqrt x * ε ≤ sqrt x * sqrt x - x := by
          have hm := mul_le_mul_of_nonneg_left (min_le_right (sqrt x) ((sqrt x * sqrt x - x) * inv (2 * sqrt x))) (le_of_lt h2s)
          rw [mul_comm (2 * sqrt x) ((sqrt x * sqrt x - x) * _), mul_assoc (sqrt x * sqrt x - x),
              inv_mul_cancel (lt_iff_le_and_ne.mp h2s).2.symm, mul_one] at hm
          exact hm
        have h1 : x ≤ sqrt x * sqrt x - 2 * sqrt x * ε := by
          have := add_le_add_right (neg_le_neg h2se) (sqrt x * sqrt x)
          rw [add_comm _ (sqrt x * sqrt x), add_comm _ (sqrt x * sqrt x)] at this
          have elhs : sqrt x * sqrt x + -(sqrt x * sqrt x - x) = x := by
            rw [sub_def, neg_add, neg_neg, ← add_assoc, add_neg_cancel, zero_add]
          rw [elhs] at this; exact this
        have h2 := add_le_add h1 (sq_nonneg ε)
        rw [add_zero] at h2; exact h2
      exact not_lt_of_le htt (lt_of_le_of_lt hge hsq)
  · -- x ≤ sqrt x * sqrt x
    exact le_of_not_lt fun hlt => by
      have hdiff : 0 < x - sqrt x * sqrt x := sub_pos.mpr hlt
      have hden : 0 < 2 * sqrt x + 1 := by
        have h1 : 0 ≤ 2 * sqrt x := mul_nonneg (le_of_lt zero_lt_two) hs_nn
        exact lt_of_le_of_lt h1 (lt_add_one _)
      let ε := min 1 ((x - sqrt x * sqrt x) * inv (2 * sqrt x + 1))
      have hεpos : 0 < ε := by
        show 0 < min 1 ((x - sqrt x * sqrt x) * inv (2 * sqrt x + 1))
        unfold min
        by_cases hc : 1 ≤ (x - sqrt x * sqrt x) * inv (2 * sqrt x + 1)
        · simp [hc, zero_lt_one]
        · simp [hc, mul_pos hdiff (inv_pos hden)]
      have hε1 : ε ≤ 1 := min_le_left _ _
      have hε2 : (2 * sqrt x + 1) * ε ≤ x - sqrt x * sqrt x := by
        have hm := mul_le_mul_of_nonneg_left (min_le_right 1 ((x - sqrt x * sqrt x) * inv (2 * sqrt x + 1))) (le_of_lt hden)
        rw [mul_comm (2 * sqrt x + 1) ((x - sqrt x * sqrt x) * _), mul_assoc,
            inv_mul_cancel (lt_iff_le_and_ne.mp hden).2.symm, mul_one] at hm
        exact hm
      have hsq_le : (sqrt x + ε) * (sqrt x + ε) ≤ x := by
        have hexp : (sqrt x + ε) * (sqrt x + ε) = sqrt x * sqrt x + (2 * sqrt x * ε + ε * ε) := by
          rw [left_distrib, right_distrib, right_distrib, two_eq_one_add_one, right_distrib, one_mul, right_distrib]
          rw [mul_comm ε (sqrt x), add_assoc, add_assoc]
        have he2 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε1 (le_of_lt hεpos)
        have hsum : 2 * sqrt x * ε + ε * ε ≤ (2 * sqrt x + 1) * ε := by
          rw [right_distrib]; exact add_le_add_left he2 _
        rw [hexp]
        have h1 := add_le_add_left (le_trans hsum hε2) (sqrt x * sqrt x)
        have hrhs : sqrt x * sqrt x + (x - sqrt x * sqrt x) = x := by
          rw [sub_def, add_comm x _, ← add_assoc, add_neg_cancel, zero_add]
        rw [hrhs] at h1; exact h1
      have hle : sqrt x + ε ≤ sqrt x := by
        have h1 : 0 ≤ sqrt x + ε := le_trans hs_nn (le_of_lt (by
          have := add_lt_add_left hεpos (sqrt x); rw [add_zero] at this; exact this))
        have h2 : sqrt x + ε ≤ sSup (fun t => 0 ≤ t ∧ t * t ≤ x) := le_sSup hbd ⟨h1, hsq_le⟩
        rw [← hs_eq] at h2; exact h2
      have hgt : sqrt x < sqrt x + ε := by
        have := add_lt_add_left hεpos (sqrt x); rw [add_zero] at this; exact this
      exact not_le_of_lt hgt hle

theorem le_sqrt_of_sq_le {a x : R} (hx : 0 ≤ x) (h : a * a ≤ x) : a ≤ sqrt x := by
  rcases le_total 0 a with ha | ha
  · have hs_eq : sqrt x = sSup (fun t => 0 ≤ t ∧ t * t ≤ x) := by unfold sqrt; simp [hx]
    have hbd : ∀ t, (0 ≤ t ∧ t * t ≤ x) → t ≤ x + 1 := by
      rintro t ⟨ht, htt⟩
      rcases le_total t 1 with h1 | h1
      · have := add_le_add hx h1; rw [zero_add] at this; exact this
      · have h2 : t ≤ t * t := by
          have := mul_le_mul_of_nonneg_left h1 ht; rw [mul_one] at this; exact this
        exact le_trans (le_trans h2 htt) (le_of_lt (lt_add_one x))
    rw [hs_eq]; exact le_sSup hbd ⟨ha, h⟩
  · exact le_trans ha (sqrt_nonneg x)

theorem sqrt_le_of_le_sq {x a : R} (ha : 0 ≤ a) (h : x ≤ a * a) : sqrt x ≤ a := by
  rcases le_total 0 x with hx | hx
  · exact le_of_not_lt fun hlt => by
      have hsq : a * a < sqrt x * sqrt x := by
        have h1 := mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt ha hlt)
        have h2 := mul_le_mul_of_nonneg_left (le_of_lt hlt) ha
        exact lt_of_le_of_lt h2 h1
      rw [sqrt_sq_eq hx] at hsq
      exact not_le_of_lt hsq h
  · unfold sqrt
    by_cases h0 : 0 ≤ x
    · have hx0 : x = 0 := le_antisymm hx h0
      subst hx0
      have hs0 : sSup (fun t => 0 ≤ t ∧ t * t ≤ 0) ≤ a := by
        apply sSup_le ⟨0, le_refl 0, by rw [zero_mul]; exact le_refl 0⟩
        rintro t ⟨ht, htt⟩
        rcases lt_trichotomy 0 t with htpos | rfl | htneg
        · exact absurd (mul_pos htpos htpos) (not_lt_of_le htt)
        · exact ha
        · exact absurd htneg (not_lt_of_le ht)
      simp only [le_refl, ite_true]; exact hs0
    · simp [h0, ha]

-- Finite sums over Fin n
def finSum {α : Type} (z : α) (add : α → α → α) : {n : Nat} → (Fin n → α) → α
  | 0, _ => z
  | n + 1, f => add (finSum z add (fun i : Fin n => f i.castSucc)) (f ⟨n, Nat.lt_succ_self n⟩)

end R

-- ============================================================================
-- SECTION 3: Real Normed Spaces, Finite-Rank Operators, and 2-Daugavet Property
-- ============================================================================

structure NormedSpace where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : R → carrier → carrier
  norm : carrier → R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_eq_zero : ∀ x, norm x = 0 ↔ x = zero
  norm_smul : ∀ a x, norm (smul a x) = R.abs a * norm x
  norm_add : ∀ x y, norm (add x y) ≤ norm x + norm y

namespace NormedSpace

attribute [local instance] Classical.propDecidable

def sub (X : NormedSpace) (x y : X.carrier) : X.carrier := X.add x (X.neg y)

theorem add_zero (X : NormedSpace) (x : X.carrier) : X.add x X.zero = x := by
  rw [X.add_comm, X.zero_add]

theorem neg_add_cancel (X : NormedSpace) (x : X.carrier) : X.add (X.neg x) x = X.zero := by
  rw [X.add_comm, X.add_neg_cancel]

theorem zero_smul (X : NormedSpace) (x : X.carrier) : X.smul 0 x = X.zero := by
  have h : X.add (X.smul 0 x) (X.smul 0 x) = X.smul 0 x := by
    rw [← X.add_smul, R.add_zero]
  have h2 := congrArg (fun u => X.add u (X.neg (X.smul 0 x))) h
  rw [X.add_assoc, X.add_neg_cancel, X.add_zero] at h2
  exact h2

theorem smul_zero (X : NormedSpace) (a : R) : X.smul a X.zero = X.zero := by
  have h : X.add (X.smul a X.zero) (X.smul a X.zero) = X.smul a X.zero := by
    rw [← X.smul_add, X.zero_add]
  have h2 := congrArg (fun u => X.add u (X.neg (X.smul a X.zero))) h
  rw [X.add_assoc, X.add_neg_cancel, X.add_zero] at h2
  exact h2

theorem neg_one_smul (X : NormedSpace) (x : X.carrier) : X.smul (-1) x = X.neg x := by
  have h : X.add (X.smul (-1) x) x = X.zero := by
    calc X.add (X.smul (-1) x) x
        = X.add (X.smul (-1) x) (X.smul 1 x) := by rw [X.one_smul]
      _ = X.smul ((-1) + 1) x := (X.add_smul (-1) 1 x).symm
      _ = X.smul 0 x := by rw [R.neg_add_cancel]
      _ = X.zero := X.zero_smul x
  have h2 := congrArg (fun u => X.add u (X.neg x)) h
  rw [X.add_assoc, X.add_neg_cancel, X.add_zero, X.zero_add] at h2
  exact h2

theorem smul_neg (X : NormedSpace) (a : R) (x : X.carrier) : X.smul a (X.neg x) = X.neg (X.smul a x) := by
  have h1 : (-1 : R) * a = -a := by rw [R.neg_mul, R.one_mul]
  rw [← X.neg_one_smul x, ← X.mul_smul, R.mul_neg, R.mul_one, ← h1, X.mul_smul, X.neg_one_smul]

theorem neg_smul (X : NormedSpace) (a : R) (x : X.carrier) : X.smul (-a) x = X.neg (X.smul a x) := by
  have h : (-a) = (-1) * a := by rw [R.neg_mul, R.one_mul]
  rw [h, X.mul_smul, X.neg_one_smul]

theorem norm_neg (X : NormedSpace) (x : X.carrier) : X.norm (X.neg x) = X.norm x := by
  rw [← X.neg_one_smul, X.norm_smul, R.abs_neg, R.abs_of_nonneg (R.le_of_lt R.zero_lt_one), R.one_mul]

theorem norm_zero (X : NormedSpace) : X.norm X.zero = 0 := (X.norm_eq_zero X.zero).mpr rfl

noncomputable def RealSpace : NormedSpace where
  carrier := R
  zero := 0
  add := (· + ·)
  neg := (-·)
  smul := (· * ·)
  norm := R.abs
  add_comm := R.add_comm
  add_assoc := R.add_assoc
  zero_add := R.zero_add
  add_neg_cancel := R.add_neg_cancel
  smul_add := R.left_distrib
  add_smul := R.right_distrib
  mul_smul := R.mul_assoc
  one_smul := R.one_mul
  norm_nonneg := R.abs_nonneg
  norm_eq_zero := fun x => by
    constructor
    · intro h
      have h1 : R.abs x ≤ 0 := h ▸ R.le_refl 0
      have h2 := R.abs_le_iff.mp h1
      rw [R.neg_zero] at h2
      exact R.le_antisymm h2.2 h2.1
    · rintro rfl; exact R.abs_of_nonneg (R.le_refl 0)
  norm_smul := R.abs_mul
  norm_add := R.abs_add

structure BoundedLinearMap (X Y : NormedSpace) where
  toFun : X.carrier → Y.carrier
  map_add : ∀ x y, toFun (X.add x y) = Y.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (X.smul a x) = Y.smul a (toFun x)
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, Y.norm (toFun x) ≤ C * X.norm x

namespace BoundedLinearMap

theorem ext {X Y : NormedSpace} {S T : BoundedLinearMap X Y}
    (h : ∀ x, S.toFun x = T.toFun x) : S = T := by
  cases S; cases T; congr; funext x; exact h x

theorem map_zero {X Y : NormedSpace} (T : BoundedLinearMap X Y) : T.toFun X.zero = Y.zero := by
  have h := T.map_smul 0 X.zero
  rw [X.zero_smul, Y.zero_smul] at h; exact h

theorem map_neg {X Y : NormedSpace} (T : BoundedLinearMap X Y) (x : X.carrier) :
    T.toFun (X.neg x) = Y.neg (T.toFun x) := by
  rw [← X.neg_one_smul, T.map_smul, Y.neg_one_smul]

noncomputable def opNorm {X Y : NormedSpace} (T : BoundedLinearMap X Y) : R :=
  R.sSup (fun r => ∃ x, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x))

theorem opNorm_nonneg {X Y : NormedSpace} (T : BoundedLinearMap X Y) : 0 ≤ opNorm T := by
  rcases T.bounded with ⟨C, hC, hT⟩
  have hbd : ∀ r, (∃ x, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x)) → r ≤ C := by
    rintro r ⟨x, hx, rfl⟩
    have h1 := hT x
    have h2 := R.mul_le_mul_of_nonneg_left hx hC
    rw [R.mul_one] at h2
    exact R.le_trans h1 h2
  have h0 : (∃ x, X.norm x ≤ 1 ∧ (0 : R) = Y.norm (T.toFun x)) :=
    ⟨X.zero, by rw [X.norm_zero]; exact R.le_of_lt R.zero_lt_one, by rw [T.map_zero, Y.norm_zero]⟩
  exact R.le_sSup hbd h0

theorem opNorm_le {X Y : NormedSpace} (T : BoundedLinearMap X Y) {M : R}
    (hM : ∀ x, X.norm x ≤ 1 → Y.norm (T.toFun x) ≤ M) : opNorm T ≤ M := by
  have hne : ∃ r, ∃ x, X.norm x ≤ 1 ∧ r = Y.norm (T.toFun x) :=
    ⟨0, X.zero, by rw [X.norm_zero]; exact R.le_of_lt R.zero_lt_one, by rw [T.map_zero, Y.norm_zero]⟩
  exact R.sSup_le hne (fun r ⟨x, hx, hr⟩ => hr ▸ hM x hx)

theorem le_opNorm {X Y : NormedSpace} (T : BoundedLinearMap X Y) {x : X.carrier}
    (hx : X.norm x ≤ 1) : Y.norm (T.toFun x) ≤ opNorm T := by
  rcases T.bounded with ⟨C, hC, hT⟩
  have hbd : ∀ r, (∃ u, X.norm u ≤ 1 ∧ r = Y.norm (T.toFun u)) → r ≤ C := by
    rintro r ⟨u, hu, rfl⟩
    exact R.le_trans (hT u) (by have := R.mul_le_mul_of_nonneg_left hu hC; rw [R.mul_one] at this; exact this)
  exact R.le_sSup hbd ⟨x, hx, rfl⟩

theorem norm_apply_le {X Y : NormedSpace} (T : BoundedLinearMap X Y) (x : X.carrier) :
    Y.norm (T.toFun x) ≤ opNorm T * X.norm x := by
  by_cases hx0 : X.norm x = 0
  · have hx : x = X.zero := (X.norm_eq_zero x).mp hx0
    rw [hx, T.map_zero, Y.norm_zero, X.norm_zero, R.mul_zero]; exact R.le_refl 0
  · have hxpos : 0 < X.norm x := R.lt_iff_le_and_ne.mpr ⟨X.norm_nonneg x, fun h => hx0 h.symm⟩
    let u := X.smul (R.inv (X.norm x)) x
    have hu : X.norm u ≤ 1 := by
      show X.norm (X.smul (R.inv (X.norm x)) x) ≤ 1
      rw [X.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hxpos)), R.inv_mul_cancel hx0]
      exact R.le_refl 1
    have h1 := le_opNorm T hu
    have h2 : Y.norm (T.toFun u) = R.inv (X.norm x) * Y.norm (T.toFun x) := by
      show Y.norm (T.toFun (X.smul (R.inv (X.norm x)) x)) = _
      rw [T.map_smul, Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hxpos))]
    rw [h2] at h1
    have h3 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hxpos)
    rw [← R.mul_assoc, R.mul_inv_cancel hx0, R.one_mul, R.mul_comm] at h3
    exact h3

def id (X : NormedSpace) : BoundedLinearMap X X where
  toFun x := x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun x => by rw [R.one_mul]; exact R.le_refl _⟩

def add {X Y : NormedSpace} (S T : BoundedLinearMap X Y) : BoundedLinearMap X Y where
  toFun x := Y.add (S.toFun x) (T.toFun x)
  map_add x y := by
    rw [S.map_add, T.map_add]
    calc Y.add (Y.add (S.toFun x) (S.toFun y)) (Y.add (T.toFun x) (T.toFun y))
        = Y.add (S.toFun x) (Y.add (S.toFun y) (Y.add (T.toFun x) (T.toFun y))) := Y.add_assoc _ _ _
      _ = Y.add (S.toFun x) (Y.add (T.toFun x) (Y.add (S.toFun y) (T.toFun y))) := by
          congr 1; rw [← Y.add_assoc, Y.add_comm (S.toFun y) (T.toFun x), Y.add_assoc]
      _ = Y.add (Y.add (S.toFun x) (T.toFun x)) (Y.add (S.toFun y) (T.toFun y)) := (Y.add_assoc _ _ _).symm
  map_smul a x := by rw [S.map_smul, T.map_smul, Y.smul_add]
  bounded := by
    rcases S.bounded with ⟨C₁, hC₁, hS⟩
    rcases T.bounded with ⟨C₂, hC₂, hT⟩
    refine ⟨C₁ + C₂, by have := R.add_le_add hC₁ hC₂; rw [R.add_zero] at this; exact this, fun x => ?_⟩
    rw [R.right_distrib]
    exact R.le_trans (Y.norm_add _ _) (R.add_le_add (hS x) (hT x))

end BoundedLinearMap

/-- Bounded linear functionals X -> R (with direct codomain R for clean typing). -/
structure DualFun (X : NormedSpace) where
  toFun : X.carrier → R
  map_add : ∀ x y, toFun (X.add x y) = toFun x + toFun y
  map_smul : ∀ a x, toFun (X.smul a x) = a * toFun x
  bounded : ∃ C : R, 0 ≤ C ∧ ∀ x, R.abs (toFun x) ≤ C * X.norm x

namespace DualFun

theorem ext {X : NormedSpace} {f g : DualFun X} (h : ∀ x, f.toFun x = g.toFun x) : f = g := by
  cases f; cases g; congr; funext x; exact h x

theorem map_zero {X : NormedSpace} (f : DualFun X) : f.toFun X.zero = 0 := by
  have h := f.map_smul 0 X.zero; rw [X.zero_smul, R.zero_mul] at h; exact h

theorem map_neg {X : NormedSpace} (f : DualFun X) (x : X.carrier) : f.toFun (X.neg x) = -(f.toFun x) := by
  rw [← X.neg_one_smul, f.map_smul, R.neg_mul, R.one_mul]

theorem map_sub {X : NormedSpace} (f : DualFun X) (x y : X.carrier) :
    f.toFun (X.sub x y) = f.toFun x - f.toFun y := by
  unfold NormedSpace.sub; rw [f.map_add, f.map_neg]; rfl

noncomputable def norm {X : NormedSpace} (f : DualFun X) : R :=
  R.sSup (fun r => ∃ x, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x))

theorem norm_nonneg {X : NormedSpace} (f : DualFun X) : 0 ≤ norm f := by
  rcases f.bounded with ⟨C, hC, hf⟩
  have hbd : ∀ r, (∃ x, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x)) → r ≤ C := by
    rintro r ⟨x, hx, rfl⟩
    exact R.le_trans (hf x) (by have := R.mul_le_mul_of_nonneg_left hx hC; rw [R.mul_one] at this; exact this)
  exact R.le_sSup hbd ⟨X.zero, by rw [X.norm_zero]; exact R.le_of_lt R.zero_lt_one,
    by rw [f.map_zero, R.abs_of_nonneg (R.le_refl 0)]⟩

theorem norm_le {X : NormedSpace} (f : DualFun X) {M : R}
    (hM : ∀ x, X.norm x ≤ 1 → R.abs (f.toFun x) ≤ M) : norm f ≤ M :=
  R.sSup_le ⟨0, X.zero, by rw [X.norm_zero]; exact R.le_of_lt R.zero_lt_one,
    by rw [f.map_zero, R.abs_of_nonneg (R.le_refl 0)]⟩ (fun _ ⟨x, hx, hr⟩ => hr ▸ hM x hx)

theorem le_norm {X : NormedSpace} (f : DualFun X) {x : X.carrier} (hx : X.norm x ≤ 1) :
    R.abs (f.toFun x) ≤ norm f := by
  rcases f.bounded with ⟨C, hC, hf⟩
  have hbd : ∀ r, (∃ u, X.norm u ≤ 1 ∧ r = R.abs (f.toFun u)) → r ≤ C := by
    rintro r ⟨u, hu, rfl⟩
    exact R.le_trans (hf u) (by have := R.mul_le_mul_of_nonneg_left hu hC; rw [R.mul_one] at this; exact this)
  exact R.le_sSup hbd ⟨x, hx, rfl⟩

theorem apply_le {X : NormedSpace} (f : DualFun X) (x : X.carrier) :
    R.abs (f.toFun x) ≤ norm f * X.norm x := by
  by_cases hx0 : X.norm x = 0
  · have hx : x = X.zero := (X.norm_eq_zero x).mp hx0
    rw [hx, f.map_zero, R.abs_of_nonneg (R.le_refl 0), X.norm_zero, R.mul_zero]; exact R.le_refl 0
  · have hxpos : 0 < X.norm x := R.lt_iff_le_and_ne.mpr ⟨X.norm_nonneg x, fun h => hx0 h.symm⟩
    let u := X.smul (R.inv (X.norm x)) x
    have hu : X.norm u ≤ 1 := by
      show X.norm (X.smul (R.inv (X.norm x)) x) ≤ 1
      rw [X.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hxpos)), R.inv_mul_cancel hx0]; exact R.le_refl 1
    have h1 := le_norm f hu
    have h2 : R.abs (f.toFun u) = R.inv (X.norm x) * R.abs (f.toFun x) := by
      show R.abs (f.toFun (X.smul (R.inv (X.norm x)) x)) = _
      rw [f.map_smul, R.abs_mul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hxpos))]
    rw [h2] at h1
    have h3 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hxpos)
    rw [← R.mul_assoc, R.mul_inv_cancel hx0, R.one_mul, R.mul_comm] at h3
    exact h3

def zero (X : NormedSpace) : DualFun X where
  toFun _ := 0
  map_add _ _ := by rw [R.add_zero]
  map_smul _ _ := by rw [R.mul_zero]
  bounded := ⟨0, R.le_refl 0, fun _ => by rw [R.abs_of_nonneg (R.le_refl 0), R.zero_mul]; exact R.le_refl 0⟩

def add {X : NormedSpace} (f g : DualFun X) : DualFun X where
  toFun x := f.toFun x + g.toFun x
  map_add x y := by
    rw [f.map_add, g.map_add]
    calc (f.toFun x + f.toFun y) + (g.toFun x + g.toFun y)
        = f.toFun x + (f.toFun y + (g.toFun x + g.toFun y)) := R.add_assoc _ _ _
      _ = f.toFun x + (g.toFun x + (f.toFun y + g.toFun y)) := by
          congr 1; rw [← R.add_assoc, R.add_comm (f.toFun y) (g.toFun x), R.add_assoc]
      _ = (f.toFun x + g.toFun x) + (f.toFun y + g.toFun y) := (R.add_assoc _ _ _).symm
  map_smul a x := by rw [f.map_smul, g.map_smul, R.left_distrib]
  bounded := by
    rcases f.bounded with ⟨C₁, hC₁, hf⟩
    rcases g.bounded with ⟨C₂, hC₂, hg⟩
    refine ⟨C₁ + C₂, by have := R.add_le_add hC₁ hC₂; rw [R.add_zero] at this; exact this, fun x => ?_⟩
    rw [R.right_distrib]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add (hf x) (hg x))

def neg {X : NormedSpace} (f : DualFun X) : DualFun X where
  toFun x := -(f.toFun x)
  map_add x y := by rw [f.map_add, R.neg_add]
  map_smul a x := by rw [f.map_smul, R.mul_neg]
  bounded := by
    rcases f.bounded with ⟨C, hC, hf⟩
    exact ⟨C, hC, fun x => by rw [R.abs_neg]; exact hf x⟩

noncomputable def smul {X : NormedSpace} (a : R) (f : DualFun X) : DualFun X where
  toFun x := a * f.toFun x
  map_add x y := by rw [f.map_add, R.left_distrib]
  map_smul b x := by rw [f.map_smul, ← R.mul_assoc, R.mul_comm a b, R.mul_assoc]
  bounded := by
    rcases f.bounded with ⟨C, hC, hf⟩
    refine ⟨R.abs a * C, R.mul_nonneg (R.abs_nonneg a) hC, fun x => ?_⟩
    rw [R.abs_mul, R.mul_assoc]
    exact R.mul_le_mul_of_nonneg_left (hf x) (R.abs_nonneg a)

end DualFun

noncomputable def Dual (X : NormedSpace) : NormedSpace where
  carrier := DualFun X
  zero := DualFun.zero X
  add := DualFun.add
  neg := DualFun.neg
  smul := DualFun.smul
  norm := DualFun.norm
  add_comm f g := DualFun.ext fun x => R.add_comm (f.toFun x) (g.toFun x)
  add_assoc f g h := DualFun.ext fun x => R.add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
  zero_add f := DualFun.ext fun x => R.zero_add (f.toFun x)
  add_neg_cancel f := DualFun.ext fun x => R.add_neg_cancel (f.toFun x)
  smul_add a f g := DualFun.ext fun x => R.left_distrib a (f.toFun x) (g.toFun x)
  add_smul a b f := DualFun.ext fun x => R.right_distrib a b (f.toFun x)
  mul_smul a b f := DualFun.ext fun x => R.mul_assoc a b (f.toFun x)
  one_smul f := DualFun.ext fun x => R.one_mul (f.toFun x)
  norm_nonneg := DualFun.norm_nonneg
  norm_eq_zero f := by
    constructor
    · intro h
      apply DualFun.ext; intro x
      have h1 := DualFun.apply_le f x
      rw [h, R.zero_mul] at h1
      have h2 := R.abs_le_iff.mp h1; rw [R.neg_zero] at h2
      exact R.le_antisymm h2.2 h2.1
    · rintro rfl
      apply R.le_antisymm
      · apply DualFun.norm_le; intro _ _; show R.abs 0 ≤ 0; rw [R.abs_of_nonneg (R.le_refl 0)]; exact R.le_refl 0
      · exact DualFun.norm_nonneg _
  norm_smul a f := by
    apply R.le_antisymm
    · apply DualFun.norm_le; intro x hx
      show R.abs (a * f.toFun x) ≤ R.abs a * DualFun.norm f
      rw [R.abs_mul]
      exact R.mul_le_mul_of_nonneg_left (DualFun.le_norm f hx) (R.abs_nonneg a)
    · by_cases ha : R.abs a = 0
      · rw [ha, R.zero_mul]; exact DualFun.norm_nonneg _
      · have hapos : 0 < R.abs a := R.lt_iff_le_and_ne.mpr ⟨R.abs_nonneg a, fun h => ha h.symm⟩
        have hle : DualFun.norm f ≤ DualFun.norm (DualFun.smul a f) * R.inv (R.abs a) := by
          apply DualFun.norm_le; intro x hx
          have h1 := DualFun.le_norm (DualFun.smul a f) hx
          show R.abs (f.toFun x) ≤ DualFun.norm (DualFun.smul a f) * R.inv (R.abs a)
          have h2 : R.abs ((DualFun.smul a f).toFun x) = R.abs a * R.abs (f.toFun x) := R.abs_mul a (f.toFun x)
          rw [h2] at h1
          have h3 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hapos))
          rw [R.mul_comm (R.abs a) (R.abs (f.toFun x)), R.mul_assoc, R.mul_inv_cancel ha, R.mul_one] at h3
          exact h3
        have h4 := R.mul_le_mul_of_nonneg_left hle (R.le_of_lt hapos)
        rw [R.mul_comm (R.abs a) (_ * _), R.mul_assoc, R.inv_mul_cancel ha, R.mul_one] at h4
        exact h4
  norm_add f g := by
    apply DualFun.norm_le; intro x hx
    show R.abs (f.toFun x + g.toFun x) ≤ DualFun.norm f + DualFun.norm g
    exact R.le_trans (R.abs_add _ _) (R.add_le_add (DualFun.le_norm f hx) (DualFun.le_norm g hx))

noncomputable def Bidual (X : NormedSpace) : NormedSpace := Dual (Dual X)

namespace BoundedLinearMap

def rankOne {X : NormedSpace} (f : DualFun X) (y : X.carrier) :
    BoundedLinearMap X X where
  toFun x := X.smul (f.toFun x) y
  map_add x₁ x₂ := by rw [f.map_add]; exact X.add_smul _ _ y
  map_smul a x := by rw [f.map_smul]; exact X.mul_smul a _ y
  bounded := by
    rcases f.bounded with ⟨C, hC, hf⟩
    refine ⟨C * X.norm y, R.mul_nonneg hC (X.norm_nonneg y), fun x => ?_⟩
    rw [X.norm_smul]
    have h1 := R.mul_le_mul_of_nonneg_right (hf x) (X.norm_nonneg y)
    rw [R.mul_assoc, R.mul_comm (X.norm x) (X.norm y), ← R.mul_assoc] at h1
    exact h1

theorem opNorm_rankOne {X : NormedSpace} (f : DualFun X) (y : X.carrier) :
    opNorm (rankOne f y) = DualFun.norm f * X.norm y := by
  apply R.le_antisymm
  · apply opNorm_le
    intro x hx
    show X.norm (X.smul (f.toFun x) y) ≤ DualFun.norm f * X.norm y
    rw [X.norm_smul]
    exact R.mul_le_mul_of_nonneg_right (DualFun.le_norm f hx) (X.norm_nonneg y)
  · by_cases hy0 : X.norm y = 0
    · rw [hy0, R.mul_zero]; exact opNorm_nonneg _
    · have hypos : 0 < X.norm y := R.lt_iff_le_and_ne.mpr ⟨X.norm_nonneg y, fun h => hy0 h.symm⟩
      have hle : DualFun.norm f ≤ opNorm (rankOne f y) * R.inv (X.norm y) := by
        apply DualFun.norm_le
        intro x hx
        have h1 := le_opNorm (rankOne f y) hx
        have h2 : X.norm ((rankOne f y).toFun x) = R.abs (f.toFun x) * X.norm y := X.norm_smul _ _
        rw [h2] at h1
        have h3 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos hypos))
        rw [R.mul_assoc, R.mul_inv_cancel hy0, R.mul_one] at h3
        exact h3
      have h4 := R.mul_le_mul_of_nonneg_right hle (R.le_of_lt hypos)
      rw [R.mul_assoc, R.inv_mul_cancel hy0, R.mul_one] at h4
      exact h4

end BoundedLinearMap

def FiniteRank {X : NormedSpace} (T : BoundedLinearMap X X) : Prop :=
  ∃ (n : Nat) (fs : Fin n → DualFun X) (ys : Fin n → X.carrier),
    ∀ x, T.toFun x = R.finSum X.zero X.add (fun i => X.smul ((fs i).toFun x) (ys i))

theorem rankOne_finiteRank {X : NormedSpace} (f : DualFun X) (y : X.carrier) :
    FiniteRank (BoundedLinearMap.rankOne f y) := by
  refine ⟨1, fun _ => f, fun _ => y, fun x => ?_⟩
  show X.smul (f.toFun x) y = X.add X.zero (X.smul (f.toFun x) y)
  rw [X.zero_add]

/-- The 2-Daugavet property (V. M. Kadets, Plichko & Popov 2012, Section 1):
    Every finite-rank operator T : X -> X satisfies ||Id + T||^2 >= 1 + ||T||^2. -/
def Has2DaugavetProperty (X : NormedSpace) : Prop :=
  ∀ T : BoundedLinearMap X X, FiniteRank T →
    1 + BoundedLinearMap.opNorm T * BoundedLinearMap.opNorm T ≤
      BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T) *
      BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T)

-- ============================================================================
-- THEOREM 1: Any normed space with a unit-ball slice of diameter <= 1
--            fails the 2-Daugavet property!
-- ============================================================================

theorem slice_diam_le_one_not_2_daugavet (X : NormedSpace)
    (f : DualFun X) (hf : DualFun.norm f = 1)
    (δ : R) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hdiam : ∀ x y, X.norm x ≤ 1 → X.norm y ≤ 1 →
      1 - δ < f.toFun x → 1 - δ < f.toFun y → X.norm (X.sub x y) ≤ 1) :
    ¬ Has2DaugavetProperty X := by
  intro h2D
  -- Step 1: Pick x0 with ||x0|| = 1 and f(x0) > 1 - δ
  have h1δ_lt : 1 - δ < DualFun.norm f := by
    rw [hf]
    have := R.add_lt_add_left (R.neg_lt_neg hδ0) 1
    rw [R.neg_zero, R.add_zero] at this; exact this
  have hne : ∃ r, ∃ x, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x) :=
    ⟨0, X.zero, by rw [X.norm_zero]; exact R.le_of_lt R.zero_lt_one,
     by rw [f.map_zero, R.abs_of_nonneg (R.le_refl 0)]⟩
  have hbd : ∀ r, (∃ x, X.norm x ≤ 1 ∧ r = R.abs (f.toFun x)) → r ≤ 1 := by
    rintro r ⟨x, hx, rfl⟩
    have := DualFun.le_norm f hx; rw [hf] at this; exact this
  rcases R.exists_lt_of_lt_sSup hne hbd h1δ_lt with ⟨r, ⟨w, hw_norm, rfl⟩, hw_lt⟩
  have ⟨u, hu_norm, hu_val⟩ : ∃ u, X.norm u ≤ 1 ∧ 1 - δ < f.toFun u := by
    rcases R.le_total 0 (f.toFun w) with hfw | hfw
    · rw [R.abs_of_nonneg hfw] at hw_lt; exact ⟨w, hw_norm, hw_lt⟩
    · refine ⟨X.neg w, by rw [X.norm_neg]; exact hw_norm, ?_⟩
      rw [f.map_neg]
      have habs : R.abs (f.toFun w) = -(f.toFun w) := by
        rcases R.lt_trichotomy (f.toFun w) 0 with h | h | h
        · exact R.abs_of_neg h
        · rw [h, R.neg_zero, R.abs_of_nonneg (R.le_refl 0)]
        · exact absurd h (R.not_lt_of_le hfw)
      rw [← habs]; exact hw_lt
  have h1δ_pos : 0 < 1 - δ := R.sub_pos.mpr hδ1
  have hfu_pos : 0 < f.toFun u := R.lt_trans h1δ_pos hu_val
  have hu_pos : 0 < X.norm u := by
    have hle := DualFun.apply_le f u
    rw [hf, R.one_mul, R.abs_of_nonneg (R.le_of_lt hfu_pos)] at hle
    exact R.lt_of_lt_of_le hfu_pos hle
  have hu_ne : X.norm u ≠ 0 := (R.lt_iff_le_and_ne.mp hu_pos).2.symm
  let x0 := X.smul (R.inv (X.norm u)) u
  have hx0_norm : X.norm x0 = 1 := by
    show X.norm (X.smul (R.inv (X.norm u)) u) = 1
    rw [X.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hu_pos)), R.inv_mul_cancel hu_ne]
  have hx0_val : 1 - δ < f.toFun x0 := by
    show 1 - δ < f.toFun (X.smul (R.inv (X.norm u)) u)
    rw [f.map_smul]
    have hinv_ge : 1 ≤ R.inv (X.norm u) := by
      have h1 := R.mul_le_mul_of_nonneg_right hu_norm (R.le_of_lt (R.inv_pos hu_pos))
      rw [R.mul_inv_cancel hu_ne, R.one_mul] at h1; exact h1
    have h2 : f.toFun u ≤ R.inv (X.norm u) * f.toFun u := by
      have := R.mul_le_mul_of_nonneg_right hinv_ge (R.le_of_lt hfu_pos)
      rw [R.one_mul] at this; exact this
    exact R.lt_of_lt_of_le hu_val h2
  -- Step 2: Set t = max (1 / δ) (1 / (1 - δ)) > 0 and T = -t (f ⊗ x0)
  let t : R := R.max (R.inv δ) (R.inv (1 - δ))
  have ht_pos : 0 < t := R.lt_of_lt_of_le (R.inv_pos hδ0) (R.le_max_left _ _)
  have ht_ge1 : R.inv δ ≤ t := R.le_max_left _ _
  have ht_ge2 : R.inv (1 - δ) ≤ t := R.le_max_right _ _
  let T : BoundedLinearMap X X := BoundedLinearMap.rankOne f (X.smul (-t) x0)
  have hT_fr : FiniteRank T := rankOne_finiteRank f (X.smul (-t) x0)
  have hT_norm : BoundedLinearMap.opNorm T = t := by
    rw [BoundedLinearMap.opNorm_rankOne, hf, R.one_mul, X.norm_smul,
        R.abs_neg, R.abs_of_nonneg (R.le_of_lt ht_pos), hx0_norm, R.mul_one]
  -- Step 3: Show ||Id + T|| <= t
  have hIdT_le : BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T) ≤ t := by
    apply BoundedLinearMap.opNorm_le
    intro x hx
    have ⟨v, hv_norm, hfv_nn, hv_eq⟩ :
        ∃ v, X.norm v ≤ 1 ∧ 0 ≤ f.toFun v ∧
          X.norm ((BoundedLinearMap.add (BoundedLinearMap.id X) T).toFun x) =
          X.norm (X.add v (X.smul (-(t * f.toFun v)) x0)) := by
      rcases R.le_total 0 (f.toFun x) with hfx | hfx
      · refine ⟨x, hx, hfx, ?_⟩
        show X.norm (X.add x (X.smul (f.toFun x) (X.smul (-t) x0))) = _
        rw [← X.mul_smul, R.mul_neg, R.mul_comm (f.toFun x) t]
      · refine ⟨X.neg x, by rw [X.norm_neg]; exact hx, ?_, ?_⟩
        · rw [f.map_neg]; exact R.neg_nonneg_of_nonpos hfx
        · show X.norm (X.add x (X.smul (f.toFun x) (X.smul (-t) x0))) = _
          rw [← X.norm_neg]
          congr 1
          have hneg_add : X.neg (X.add x (X.smul (f.toFun x) (X.smul (-t) x0))) =
              X.add (X.neg x) (X.neg (X.smul (f.toFun x) (X.smul (-t) x0))) := by
            rw [← X.neg_one_smul, X.smul_add, X.neg_one_smul, X.neg_one_smul]
          rw [hneg_add, ← X.mul_smul, ← X.neg_smul, f.map_neg, R.mul_neg, R.neg_neg,
              R.mul_neg, R.neg_neg, R.mul_comm (f.toFun x) t]
    rw [hv_eq]
    have hfv_le1 : f.toFun v ≤ 1 := by
      have h1 := DualFun.le_norm f hv_norm
      rw [hf, R.abs_of_nonneg hfv_nn] at h1; exact h1
    by_cases hslice : 1 - δ < f.toFun v
    · have hdist : X.norm (X.sub v x0) ≤ 1 :=
        hdiam v x0 hv_norm (hx0_norm ▸ R.le_refl 1) hslice hx0_val
      have htf_gt1 : 1 < t * f.toFun v := by
        have h1 : 1 ≤ t * (1 - δ) := by
          have := R.mul_le_mul_of_nonneg_right ht_ge2 (R.le_of_lt h1δ_pos)
          rw [R.inv_mul_cancel (R.lt_iff_le_and_ne.mp h1δ_pos).2.symm] at this; exact this
        have h2 : t * (1 - δ) < t * f.toFun v := R.mul_lt_mul_of_pos_left hslice ht_pos
        exact R.lt_of_le_of_lt h1 h2
      have hdecomp : X.add v (X.smul (-(t * f.toFun v)) x0) =
          X.add (X.sub v x0) (X.smul (-(t * f.toFun v - 1)) x0) := by
        unfold NormedSpace.sub
        rw [X.add_assoc, ← X.neg_one_smul x0, ← X.add_smul]
        congr 2
        rw [R.sub_def, R.neg_add, R.neg_neg, R.add_comm (-(t * f.toFun v)) 1,
            ← R.add_assoc, R.neg_add_cancel, R.zero_add]
      rw [hdecomp]
      have htri := X.norm_add (X.sub v x0) (X.smul (-(t * f.toFun v - 1)) x0)
      rw [X.norm_smul, R.abs_neg, R.abs_of_nonneg (R.le_of_lt (R.sub_pos.mpr htf_gt1)),
          hx0_norm, R.mul_one] at htri
      have htf_le_t : t * f.toFun v ≤ t := by
        have := R.mul_le_mul_of_nonneg_left hfv_le1 (R.le_of_lt ht_pos)
        rw [R.mul_one] at this; exact this
      have hsum : 1 + (t * f.toFun v - 1) ≤ t := by
        rw [R.add_comm, R.sub_add_cancel]; exact htf_le_t
      exact R.le_trans htri (R.le_trans (R.add_le_add_right hdist _) hsum)
    · have hfv_le : f.toFun v ≤ 1 - δ := R.le_of_not_lt hslice
      have htri := X.norm_add v (X.smul (-(t * f.toFun v)) x0)
      rw [X.norm_smul, R.abs_neg, R.abs_of_nonneg (R.mul_nonneg (R.le_of_lt ht_pos) hfv_nn),
          hx0_norm, R.mul_one] at htri
      have h1 : t * f.toFun v ≤ t * (1 - δ) :=
        R.mul_le_mul_of_nonneg_left hfv_le (R.le_of_lt ht_pos)
      have h2 : 1 ≤ t * δ := by
        have := R.mul_le_mul_of_nonneg_right ht_ge1 (R.le_of_lt hδ0)
        rw [R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hδ0).2.symm] at this; exact this
      have h3 : 1 + t * (1 - δ) ≤ t := by
        rw [R.mul_sub, R.mul_one]
        have := R.add_le_add_left (R.neg_le_neg h2) (1 + t)
        have elhs : 1 + t + -(t * δ) = 1 + (t - t * δ) := by rw [R.sub_def, R.add_assoc]
        have erhs : 1 + t + -1 = t := by
          rw [R.add_comm 1 t, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [elhs, erhs] at this; exact this
      exact R.le_trans htri (R.le_trans (R.add_le_add hv_norm h1) h3)
  -- Step 4: Contradict 1 + ||T||^2 <= ||Id + T||^2
  have hcontra := h2D T hT_fr
  rw [hT_norm] at hcontra
  have hsq_le : BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T) *
      BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T) ≤ t * t :=
    R.mul_le_mul_of_nonneg hIdT_le hIdT_le (BoundedLinearMap.opNorm_nonneg _) (R.le_of_lt ht_pos)
  have hlt : t * t < 1 + t * t := by
    rw [R.add_comm]; exact R.lt_add_one (t * t)
  exact R.not_le_of_lt hlt (R.le_trans hcontra hsq_le)

-- ============================================================================
-- SECTION 4: Separable Hahn-Banach & Isometric Canonical Embedding X -> X**
-- ============================================================================

def Separable (X : NormedSpace) : Prop :=
  ∃ d : Nat → X.carrier, ∀ x : X.carrier, ∀ ε : R, 0 < ε → ∃ n : Nat, X.norm (X.sub x (d n)) < ε

theorem norm_sub_comm (X : NormedSpace) (x y : X.carrier) :
    X.norm (X.sub x y) = X.norm (X.sub y x) := by
  rw [← X.norm_neg]
  congr 1
  unfold NormedSpace.sub
  rw [← X.neg_one_smul, X.smul_add, X.neg_one_smul, X.smul_neg, X.neg_one_smul]
  have hnn : X.neg (X.neg y) = y := by
    rw [← X.neg_one_smul, ← X.neg_one_smul, ← X.mul_smul, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, X.one_smul]
  rw [hnn, X.add_comm]

theorem norm_sub_le (X : NormedSpace) (x y z : X.carrier) :
    X.norm (X.sub x z) ≤ X.norm (X.sub x y) + X.norm (X.sub y z) := by
  have heq : X.sub x z = X.add (X.sub x y) (X.sub y z) := by
    unfold NormedSpace.sub
    rw [X.add_assoc, ← X.add_assoc (X.neg y) y (X.neg z), X.neg_add_cancel, X.zero_add]
  rw [heq]; exact X.norm_add _ _

theorem sub_self_eq_zero (X : NormedSpace) (x : X.carrier) : X.sub x x = X.zero :=
  X.add_neg_cancel x

theorem norm_sub_self (X : NormedSpace) (x : X.carrier) : X.norm (X.sub x x) = 0 := by
  rw [sub_self_eq_zero, X.norm_zero]

/-- Canonical embedding ι : X -> X** = Dual (Dual X). -/
def canonEmbed (X : NormedSpace) (x : X.carrier) : DualFun (Dual X) where
  toFun f := f.toFun x
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bounded := ⟨X.norm x, X.norm_nonneg x, fun f => by
    have := DualFun.apply_le f x; rw [R.mul_comm]; exact this⟩

theorem canonEmbed_add (X : NormedSpace) (x y : X.carrier) :
    canonEmbed X (X.add x y) = DualFun.add (canonEmbed X x) (canonEmbed X y) :=
  DualFun.ext fun f => f.map_add x y

theorem canonEmbed_smul (X : NormedSpace) (a : R) (x : X.carrier) :
    canonEmbed X (X.smul a x) = DualFun.smul a (canonEmbed X x) :=
  DualFun.ext fun f => f.map_smul a x

theorem canonEmbed_sub (X : NormedSpace) (x y : X.carrier) :
    canonEmbed X (X.sub x y) = (Dual (Dual X)).sub (canonEmbed X x) (canonEmbed X y) :=
  DualFun.ext fun f => f.map_sub x y

theorem canonEmbed_norm_le (X : NormedSpace) (x : X.carrier) :
    DualFun.norm (canonEmbed X x) ≤ X.norm x := by
  apply DualFun.norm_le
  intro f hf
  show R.abs (f.toFun x) ≤ X.norm x
  have h1 := DualFun.apply_le f x
  have h2 := R.mul_le_mul_of_nonneg_right hf (X.norm_nonneg x)
  rw [R.one_mul] at h2
  exact R.le_trans h1 h2

-- Subspace and 1-bounded linear functional on a subspace
private structure SubFun (X : NormedSpace) where
  mem : X.carrier → Prop
  zero_mem : mem X.zero
  add_mem : ∀ {u v}, mem u → mem v → mem (X.add u v)
  smul_mem : ∀ (a : R) {u}, mem u → mem (X.smul a u)
  val : X.carrier → R
  val_add : ∀ {u v}, mem u → mem v → val (X.add u v) = val u + val v
  val_smul : ∀ (a : R) {u}, mem u → val (X.smul a u) = a * val u
  val_le : ∀ {u}, mem u → val u ≤ X.norm u

private theorem SubFun.val_zero {X : NormedSpace} (sf : SubFun X) : sf.val X.zero = 0 := by
  have h := sf.val_smul 0 sf.zero_mem; rw [X.zero_smul, R.zero_mul] at h; exact h

private theorem SubFun.neg_mem {X : NormedSpace} (sf : SubFun X) {u : X.carrier} (hu : sf.mem u) :
    sf.mem (X.neg u) := by
  rw [← X.neg_one_smul]; exact sf.smul_mem (-1) hu

private theorem SubFun.sub_mem {X : NormedSpace} (sf : SubFun X) {u v : X.carrier}
    (hu : sf.mem u) (hv : sf.mem v) : sf.mem (X.sub u v) :=
  sf.add_mem hu (sf.neg_mem hv)

private theorem SubFun.val_neg {X : NormedSpace} (sf : SubFun X) {u : X.carrier} (hu : sf.mem u) :
    sf.val (X.neg u) = -(sf.val u) := by
  rw [← X.neg_one_smul, sf.val_smul (-1) hu, R.neg_mul, R.one_mul]

private theorem SubFun.abs_val_le {X : NormedSpace} (sf : SubFun X) {u : X.carrier} (hu : sf.mem u) :
    R.abs (sf.val u) ≤ X.norm u := by
  apply R.abs_le_iff.mpr
  refine ⟨?_, sf.val_le hu⟩
  have h := sf.val_le (sf.neg_mem hu)
  rw [sf.val_neg hu, X.norm_neg] at h
  have := R.neg_le_neg h; rw [R.neg_neg] at this; exact this

-- 1-step Hahn-Banach extension to S + R • v
private noncomputable def SubFun.extend {X : NormedSpace} (sf : SubFun X) (v : X.carrier) :
    SubFun X :=
  if hv : sf.mem v then sf
  else
    let c : R := R.sSup (fun r => ∃ u, sf.mem u ∧ r = sf.val u - X.norm (X.sub u v))
    have hpair : ∀ u w, sf.mem u → sf.mem w →
        sf.val u - X.norm (X.sub u v) ≤ X.norm (X.add w v) - sf.val w := by
      intro u w hu hw
      have h1 : sf.val u + sf.val w ≤ X.norm (X.add u w) := by
        rw [← sf.val_add hu hw]; exact sf.val_le (sf.add_mem hu hw)
      have h2 : X.add u w = X.add (X.sub u v) (X.add w v) := by
        unfold NormedSpace.sub
        rw [X.add_assoc, ← X.add_assoc (X.neg v) w v, X.add_comm (X.neg v) w,
            X.add_assoc w (X.neg v) v, X.neg_add_cancel, X.add_zero]
      have h3 : X.norm (X.add u w) ≤ X.norm (X.sub u v) + X.norm (X.add w v) := by
        rw [h2]; exact X.norm_add _ _
      have h4 := R.le_trans h1 h3
      have h5 := R.add_le_add_right h4 (-(X.norm (X.sub u v)) + -(sf.val w))
      have elhs : sf.val u + sf.val w + (-(X.norm (X.sub u v)) + -(sf.val w)) =
          sf.val u - X.norm (X.sub u v) := by
        rw [R.sub_def, R.add_assoc (sf.val u), R.add_comm (-(X.norm (X.sub u v))),
            ← R.add_assoc (sf.val w), R.add_neg_cancel, R.zero_add]
      have erhs : X.norm (X.sub u v) + X.norm (X.add w v) + (-(X.norm (X.sub u v)) + -(sf.val w)) =
          X.norm (X.add w v) - sf.val w := by
        rw [R.sub_def, R.add_comm (X.norm (X.sub u v)), R.add_assoc (X.norm (X.add w v)),
            ← R.add_assoc (X.norm (X.sub u v)), R.add_neg_cancel, R.zero_add]
      rw [elhs, erhs] at h5; exact h5
    have hc_ge : ∀ u, sf.mem u → sf.val u - X.norm (X.sub u v) ≤ c := fun u hu =>
      R.le_sSup (fun _ ⟨u', hu', hr⟩ => hr ▸ hpair u' X.zero hu' sf.zero_mem) ⟨u, hu, rfl⟩
    have hc_le : ∀ w, sf.mem w → c ≤ X.norm (X.add w v) - sf.val w := fun w hw =>
      R.sSup_le ⟨sf.val X.zero - X.norm (X.sub X.zero v), X.zero, sf.zero_mem, rfl⟩
        (fun _ ⟨u, hu, hr⟩ => hr ▸ hpair u w hu hw)
    have huniq : ∀ u₁ u₂ t₁ t₂, sf.mem u₁ → sf.mem u₂ →
        X.add u₁ (X.smul t₁ v) = X.add u₂ (X.smul t₂ v) → u₁ = u₂ ∧ t₁ = t₂ := by
      intro u₁ u₂ t₁ t₂ hu₁ hu₂ heq
      have hdiff : X.sub u₁ u₂ = X.smul (t₂ - t₁) v := by
        unfold NormedSpace.sub
        have h1 := congrArg (fun z => X.add z (X.add (X.neg u₂) (X.neg (X.smul t₁ v)))) heq
        have elhs : X.add (X.add u₁ (X.smul t₁ v)) (X.add (X.neg u₂) (X.neg (X.smul t₁ v))) =
            X.add u₁ (X.neg u₂) := by
          rw [X.add_assoc u₁, X.add_comm (X.neg u₂), ← X.add_assoc (X.smul t₁ v),
              X.add_neg_cancel, X.zero_add]
        have erhs : X.add (X.add u₂ (X.smul t₂ v)) (X.add (X.neg u₂) (X.neg (X.smul t₁ v))) =
            X.smul (t₂ - t₁) v := by
          rw [X.add_comm u₂ (X.smul t₂ v), X.add_assoc (X.smul t₂ v),
              ← X.add_assoc u₂ (X.neg u₂), X.add_neg_cancel, X.zero_add,
              ← X.neg_smul, ← X.add_smul]; rfl
        rw [elhs, erhs] at h1; exact h1
      have ht : t₂ - t₁ = 0 := Classical.byContradiction fun hne => by
        have hinv := congrArg (X.smul (R.inv (t₂ - t₁))) hdiff
        rw [← X.mul_smul, R.inv_mul_cancel hne, X.one_smul] at hinv
        exact hv (hinv ▸ sf.smul_mem (R.inv (t₂ - t₁)) (sf.sub_mem hu₁ hu₂))
      have ht12 : t₁ = t₂ := by
        have := congrArg (· + t₁) ht; rw [R.sub_add_cancel, R.zero_add] at this; exact this.symm
      subst ht12
      have h1 := congrArg (fun z => X.add z (X.neg (X.smul t₁ v))) heq
      rw [X.add_assoc, X.add_neg_cancel, X.add_zero, X.add_assoc, X.add_neg_cancel, X.add_zero] at h1
      exact ⟨h1, rfl⟩
    let mem' : X.carrier → Prop := fun x => ∃ u t, sf.mem u ∧ x = X.add u (X.smul t v)
    let val' : X.carrier → R := fun x =>
      if h : mem' x then
        let u := Classical.choose h
        let t := Classical.choose (Classical.choose_spec h)
        sf.val u + t * c
      else 0
    have hval'_eq : ∀ u t, sf.mem u → val' (X.add u (X.smul t v)) = sf.val u + t * c := by
      intro u t hu
      have hm : mem' (X.add u (X.smul t v)) := ⟨u, t, hu, rfl⟩
      show (if h : mem' (X.add u (X.smul t v)) then _ else 0) = _
      simp only [hm, dite_true]
      have hspec := Classical.choose_spec (Classical.choose_spec hm)
      rcases huniq _ u _ t hspec.1 hu hspec.2.symm with ⟨hu_eq, ht_eq⟩
      have h1 : sf.val (Classical.choose hm) = sf.val u := congrArg sf.val hu_eq
      have h2 : Classical.choose (Classical.choose_spec hm) * c = t * c := congrArg (· * c) ht_eq
      exact h1 ▸ h2 ▸ rfl
    { mem := mem'
      zero_mem := ⟨X.zero, 0, sf.zero_mem, by rw [X.zero_smul, X.zero_add]⟩
      add_mem := fun {_ _} ⟨u₁, t₁, hu₁, hx₁⟩ ⟨u₂, t₂, hu₂, hx₂⟩ => by
        refine ⟨X.add u₁ u₂, t₁ + t₂, sf.add_mem hu₁ hu₂, ?_⟩
        rw [hx₁, hx₂, X.add_smul]
        calc X.add (X.add u₁ (X.smul t₁ v)) (X.add u₂ (X.smul t₂ v))
            = X.add u₁ (X.add (X.smul t₁ v) (X.add u₂ (X.smul t₂ v))) := X.add_assoc _ _ _
          _ = X.add u₁ (X.add u₂ (X.add (X.smul t₁ v) (X.smul t₂ v))) := by
              congr 1; rw [← X.add_assoc, X.add_comm (X.smul t₁ v) u₂, X.add_assoc]
          _ = X.add (X.add u₁ u₂) (X.add (X.smul t₁ v) (X.smul t₂ v)) := (X.add_assoc _ _ _).symm
      smul_mem := fun a {_} ⟨u, t, hu, hx⟩ => by
        refine ⟨X.smul a u, a * t, sf.smul_mem a hu, ?_⟩
        rw [hx, X.smul_add, X.mul_smul]
      val := val'
      val_add := fun {_ _} ⟨u₁, t₁, hu₁, hx₁⟩ ⟨u₂, t₂, hu₂, hx₂⟩ => by
        subst hx₁; subst hx₂
        have hsum : X.add (X.add u₁ (X.smul t₁ v)) (X.add u₂ (X.smul t₂ v)) =
            X.add (X.add u₁ u₂) (X.smul (t₁ + t₂) v) := by
          rw [X.add_smul]
          calc X.add (X.add u₁ (X.smul t₁ v)) (X.add u₂ (X.smul t₂ v))
              = X.add u₁ (X.add (X.smul t₁ v) (X.add u₂ (X.smul t₂ v))) := X.add_assoc _ _ _
            _ = X.add u₁ (X.add u₂ (X.add (X.smul t₁ v) (X.smul t₂ v))) := by
                congr 1; rw [← X.add_assoc, X.add_comm (X.smul t₁ v) u₂, X.add_assoc]
            _ = X.add (X.add u₁ u₂) (X.add (X.smul t₁ v) (X.smul t₂ v)) := (X.add_assoc _ _ _).symm
        rw [hsum, hval'_eq (X.add u₁ u₂) (t₁ + t₂) (sf.add_mem hu₁ hu₂),
            hval'_eq u₁ t₁ hu₁, hval'_eq u₂ t₂ hu₂, sf.val_add hu₁ hu₂, R.right_distrib]
        calc sf.val u₁ + sf.val u₂ + (t₁ * c + t₂ * c)
            = sf.val u₁ + (sf.val u₂ + (t₁ * c + t₂ * c)) := R.add_assoc _ _ _
          _ = sf.val u₁ + (t₁ * c + (sf.val u₂ + t₂ * c)) := by
              congr 1; rw [← R.add_assoc, R.add_comm (sf.val u₂) (t₁ * c), R.add_assoc]
          _ = sf.val u₁ + t₁ * c + (sf.val u₂ + t₂ * c) := (R.add_assoc _ _ _).symm
      val_smul := fun a {_} ⟨u, t, hu, hx⟩ => by
        subst hx
        have hsm : X.smul a (X.add u (X.smul t v)) = X.add (X.smul a u) (X.smul (a * t) v) := by
          rw [X.smul_add, X.mul_smul]
        rw [hsm, hval'_eq (X.smul a u) (a * t) (sf.smul_mem a hu), hval'_eq u t hu,
            sf.val_smul a hu, R.left_distrib, R.mul_assoc]
      val_le := fun {_} ⟨u, t, hu, hx⟩ => by
        subst hx
        rw [hval'_eq u t hu]
        rcases R.lt_trichotomy 0 t with htpos | rfl | htneg
        · have htne : t ≠ 0 := (R.lt_iff_le_and_ne.mp htpos).2.symm
          have h1 := hc_le (X.smul (R.inv t) u) (sf.smul_mem (R.inv t) hu)
          rw [sf.val_smul (R.inv t) hu] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt htpos)
          rw [R.mul_sub, ← R.mul_assoc, R.mul_inv_cancel htne, R.one_mul] at h2
          have h3 : t * X.norm (X.add (X.smul (R.inv t) u) v) = X.norm (X.add u (X.smul t v)) := by
            calc t * X.norm (X.add (X.smul (R.inv t) u) v)
                = R.abs t * X.norm (X.add (X.smul (R.inv t) u) v) := by rw [R.abs_of_nonneg (R.le_of_lt htpos)]
              _ = X.norm (X.smul t (X.add (X.smul (R.inv t) u) v)) := (X.norm_smul _ _).symm
              _ = X.norm (X.add u (X.smul t v)) := by
                  rw [X.smul_add, ← X.mul_smul, R.mul_inv_cancel htne, X.one_smul]
          rw [h3] at h2
          have h4 := R.add_le_add_left h2 (sf.val u)
          have hrhs : sf.val u + (X.norm (X.add u (X.smul t v)) - sf.val u) = X.norm (X.add u (X.smul t v)) := by
            rw [R.add_comm, R.sub_add_cancel]
          rw [hrhs] at h4; exact h4
        · rw [R.zero_mul, R.add_zero, X.zero_smul, X.add_zero]; exact sf.val_le hu
        · have hnt_pos : 0 < -t := by have := R.neg_lt_neg htneg; rw [R.neg_zero] at this; exact this
          have hnt_ne : -t ≠ 0 := (R.lt_iff_le_and_ne.mp hnt_pos).2.symm
          have h1 := hc_ge (X.smul (R.inv (-t)) u) (sf.smul_mem (R.inv (-t)) hu)
          rw [sf.val_smul (R.inv (-t)) hu] at h1
          have h2 := R.mul_le_mul_of_nonneg_left h1 (R.le_of_lt hnt_pos)
          rw [R.mul_sub, ← R.mul_assoc, R.mul_inv_cancel hnt_ne, R.one_mul] at h2
          have h3 : (-t) * X.norm (X.sub (X.smul (R.inv (-t)) u) v) = X.norm (X.add u (X.smul t v)) := by
            calc (-t) * X.norm (X.sub (X.smul (R.inv (-t)) u) v)
                = R.abs (-t) * X.norm (X.sub (X.smul (R.inv (-t)) u) v) := by
                  rw [R.abs_of_nonneg (R.le_of_lt hnt_pos)]
              _ = X.norm (X.smul (-t) (X.sub (X.smul (R.inv (-t)) u) v)) := (X.norm_smul _ _).symm
              _ = X.norm (X.add u (X.smul t v)) := by
                  congr 1; unfold NormedSpace.sub
                  rw [X.smul_add, ← X.mul_smul, R.mul_inv_cancel hnt_ne, X.one_smul, X.smul_neg, X.neg_smul]
                  have hnn : X.neg (X.neg (X.smul t v)) = X.smul t v := by
                    rw [← X.neg_one_smul, ← X.neg_one_smul, ← X.mul_smul, R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, X.one_smul]
                  rw [hnn]
          rw [h3, R.neg_mul] at h2
          -- sf.val u - norm ≤ -(t * c) => sf.val u + t * c ≤ norm
          have h4 := R.add_le_add_right h2 (X.norm (X.add u (X.smul t v)) + t * c)
          have elhs : sf.val u - X.norm (X.add u (X.smul t v)) + (X.norm (X.add u (X.smul t v)) + t * c) =
              sf.val u + t * c := by
            rw [← R.add_assoc, R.sub_add_cancel]
          have erhs : -(t * c) + (X.norm (X.add u (X.smul t v)) + t * c) = X.norm (X.add u (X.smul t v)) := by
            rw [R.add_comm (X.norm _) (t * c), ← R.add_assoc, R.neg_add_cancel, R.zero_add]
          rw [elhs, erhs] at h4; exact h4 }

private theorem SubFun.extend_mem {X : NormedSpace} (sf : SubFun X) (v : X.carrier)
    {u : X.carrier} (hu : sf.mem u) : (sf.extend v).mem u := by
  unfold SubFun.extend
  by_cases hv : sf.mem v
  · simp [hv, hu]
  · simp only [hv, dite_false]
    exact ⟨u, 0, hu, by rw [X.zero_smul, X.add_zero]⟩

private theorem SubFun.extend_self_mem {X : NormedSpace} (sf : SubFun X) (v : X.carrier) :
    (sf.extend v).mem v := by
  unfold SubFun.extend
  by_cases hv : sf.mem v
  · simp [hv]
  · simp only [hv, dite_false]
    exact ⟨X.zero, 1, sf.zero_mem, by rw [X.one_smul, X.zero_add]⟩

private theorem SubFun.extend_val {X : NormedSpace} (sf : SubFun X) (v : X.carrier)
    {u : X.carrier} (hu : sf.mem u) : (sf.extend v).val u = sf.val u := by
  unfold SubFun.extend
  by_cases hv : sf.mem v
  · simp [hv]
  · simp only [hv, dite_false]
    have hm : ∃ u' t, sf.mem u' ∧ u = X.add u' (X.smul t v) :=
      ⟨u, 0, hu, by rw [X.zero_smul, X.add_zero]⟩
    show (if h : ∃ u' t, sf.mem u' ∧ u = X.add u' (X.smul t v) then _ else 0) = sf.val u
    simp only [hm, dite_true]
    have hspec := Classical.choose_spec (Classical.choose_spec hm)
    let u' := Classical.choose hm
    let t := Classical.choose (Classical.choose_spec hm)
    have hdiff : X.sub u u' = X.smul t v := by
      unfold NormedSpace.sub
      have h1 := congrArg (fun z => X.add z (X.neg u')) hspec.2
      rw [X.add_comm u' (X.smul t v), X.add_assoc, X.add_neg_cancel, X.add_zero] at h1
      exact h1
    have ht0 : t = 0 := Classical.byContradiction fun hne => by
      have h1 := congrArg (X.smul (R.inv t)) hdiff
      rw [← X.mul_smul, R.inv_mul_cancel hne, X.one_smul] at h1
      exact hv (h1 ▸ sf.smul_mem (R.inv t) (sf.sub_mem hu hspec.1))
    have hu_eq : u' = u := by
      have h1 : u = X.add u' (X.smul t v) := hspec.2
      rw [ht0, X.zero_smul, X.add_zero] at h1; exact h1.symm
    change sf.val u' + t * _ = sf.val u
    rw [hu_eq, ht0, R.zero_mul, R.add_zero]

/-- Separable Hahn-Banach theorem (from first principles, zero Zorn's lemma):
    In any separable real normed space X, for every x0 there exists f in X* with
    ||f|| <= 1 and f(x0) = ||x0||. -/
theorem hahn_banach_separable (X : NormedSpace) (hsep : Separable X) (x0 : X.carrier) :
    ∃ f : DualFun X, DualFun.norm f ≤ 1 ∧ f.toFun x0 = X.norm x0 := by
  rcases hsep with ⟨d, hd⟩
  have habs_zero : ∀ a : R, R.abs a = 0 → a = 0 := by
    intro a ha
    have h1 : R.abs a ≤ 0 := ha ▸ R.le_refl 0
    have h2 := R.abs_le_iff.mp h1; rw [R.neg_zero] at h2
    exact R.le_antisymm h2.2 h2.1
  -- Base SubFun on R • x0
  have ⟨sf0, hsf0_x0⟩ : ∃ sf0 : SubFun X, sf0.mem x0 ∧ sf0.val x0 = X.norm x0 := by
    by_cases hx0 : x0 = X.zero
    · refine ⟨{ mem := fun x => x = X.zero
                zero_mem := rfl
                add_mem := fun {_ _} h1 h2 => by rw [h1, h2, X.zero_add]
                smul_mem := fun a {_} h => by rw [h, X.smul_zero]
                val := fun _ => 0
                val_add := fun {_ _} _ _ => by rw [R.add_zero]
                val_smul := fun a {_} _ => by rw [R.mul_zero]
                val_le := fun {_} h => by rw [h, X.norm_zero]; exact R.le_refl 0 },
              hx0, by show (0 : R) = X.norm x0; rw [hx0, X.norm_zero]⟩
    · have hnx0_pos : 0 < X.norm x0 :=
        R.lt_iff_le_and_ne.mpr ⟨X.norm_nonneg x0, fun h => hx0 ((X.norm_eq_zero x0).mp h.symm)⟩
      have huniq0 : ∀ t₁ t₂ : R, X.smul t₁ x0 = X.smul t₂ x0 → t₁ = t₂ := by
        intro t₁ t₂ heq
        have h1 : X.smul (t₁ - t₂) x0 = X.zero := by
          rw [R.sub_def, X.add_smul, X.neg_smul, heq, X.add_neg_cancel]
        have h2 : X.norm (X.smul (t₁ - t₂) x0) = 0 := by rw [h1, X.norm_zero]
        rw [X.norm_smul] at h2
        have h3 : R.abs (t₁ - t₂) = 0 := Classical.byContradiction fun hne => by
          have hpos : 0 < R.abs (t₁ - t₂) :=
            R.lt_iff_le_and_ne.mpr ⟨R.abs_nonneg _, fun h => hne h.symm⟩
          exact (R.lt_iff_le_and_ne.mp (R.mul_pos hpos hnx0_pos)).2 h2.symm
        have h5 : t₁ - t₂ = 0 := habs_zero _ h3
        have h6 := congrArg (· + t₂) h5; rw [R.sub_add_cancel, R.zero_add] at h6; exact h6
      let mem0 : X.carrier → Prop := fun x => ∃ t : R, x = X.smul t x0
      let val0 : X.carrier → R := fun x =>
        if h : mem0 x then Classical.choose h * X.norm x0 else 0
      have hval0 : ∀ t : R, val0 (X.smul t x0) = t * X.norm x0 := fun t => by
        have hm : mem0 (X.smul t x0) := ⟨t, rfl⟩
        show (if h : mem0 (X.smul t x0) then Classical.choose h * X.norm x0 else 0) = _
        simp only [hm, dite_true]
        rw [huniq0 _ t (Classical.choose_spec hm).symm]
      refine ⟨{ mem := mem0
                zero_mem := ⟨0, (X.zero_smul x0).symm⟩
                add_mem := fun {_ _} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => ⟨t₁ + t₂, by rw [h₁, h₂, X.add_smul]⟩
                smul_mem := fun a {_} ⟨t, h⟩ => ⟨a * t, by rw [h, X.mul_smul]⟩
                val := val0
                val_add := fun {_ _} ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ => by
                  subst h₁; subst h₂; rw [← X.add_smul, hval0, hval0, hval0, R.right_distrib]
                val_smul := fun a {_} ⟨t, h⟩ => by
                  subst h; rw [← X.mul_smul, hval0, hval0, R.mul_assoc]
                val_le := fun {_} ⟨t, h⟩ => by
                  subst h; rw [hval0, X.norm_smul]
                  exact R.mul_le_mul_of_nonneg_right (R.le_abs_self t) (X.norm_nonneg x0) },
              ⟨1, (X.one_smul x0).symm⟩, ?_⟩
      show val0 x0 = X.norm x0
      have h1 : x0 = X.smul 1 x0 := (X.one_smul x0).symm
      calc val0 x0 = val0 (X.smul 1 x0) := congrArg val0 h1
        _ = 1 * X.norm x0 := hval0 1
        _ = X.norm x0 := R.one_mul _
  -- Countable chain sf_n extending along d_0, d_1, ...
  let sf : Nat → SubFun X := Nat.rec sf0 (fun n acc => acc.extend (d n))
  have hmono_mem : ∀ m n, m ≤ n → ∀ u, (sf m).mem u → (sf n).mem u := by
    intro m n hmn u hu
    induction hmn with
    | refl => exact hu
    | step _ ih => exact SubFun.extend_mem _ _ ih
  have hmono_val : ∀ m n, m ≤ n → ∀ u, (sf m).mem u → (sf n).val u = (sf m).val u := by
    intro m n hmn u hu
    induction hmn with
    | refl => rfl
    | step hle ih => rw [SubFun.extend_val _ _ (hmono_mem m _ hle u hu), ih]
  -- Union subspace S_inf = ⋃ n, sf n
  let memU : X.carrier → Prop := fun u => ∃ n, (sf n).mem u
  let valU : X.carrier → R := fun u =>
    if h : memU u then (sf (Classical.choose h)).val u else 0
  have hvalU_eq : ∀ n u, (sf n).mem u → valU u = (sf n).val u := by
    intro n u hu
    have hm : memU u := ⟨n, hu⟩
    show (if h : memU u then (sf (Classical.choose h)).val u else 0) = (sf n).val u
    simp only [hm, dite_true]
    let k := Classical.choose hm
    have hk : (sf k).mem u := Classical.choose_spec hm
    rcases Nat.le_total k n with hkn | hnk
    · exact (hmono_val k n hkn u hk).symm
    · exact hmono_val n k hnk u hu
  have hU_add : ∀ u v, memU u → memU v → memU (X.add u v) ∧ valU (X.add u v) = valU u + valU v := by
    rintro u v ⟨n₁, hu⟩ ⟨n₂, hv⟩
    let N := Nat.max n₁ n₂
    have hu' : (sf N).mem u := hmono_mem n₁ N (Nat.le_max_left n₁ n₂) u hu
    have hv' : (sf N).mem v := hmono_mem n₂ N (Nat.le_max_right n₁ n₂) v hv
    refine ⟨⟨N, (sf N).add_mem hu' hv'⟩, ?_⟩
    rw [hvalU_eq N (X.add u v) ((sf N).add_mem hu' hv'), hvalU_eq N u hu', hvalU_eq N v hv']
    exact (sf N).val_add hu' hv'
  have hU_smul : ∀ a u, memU u → memU (X.smul a u) ∧ valU (X.smul a u) = a * valU u := by
    rintro a u ⟨n, hu⟩
    refine ⟨⟨n, (sf n).smul_mem a hu⟩, ?_⟩
    rw [hvalU_eq n (X.smul a u) ((sf n).smul_mem a hu), hvalU_eq n u hu]
    exact (sf n).val_smul a hu
  have hU_lip : ∀ u v, memU u → memU v → R.abs (valU u - valU v) ≤ X.norm (X.sub u v) := by
    rintro u v ⟨n₁, hu⟩ ⟨n₂, hv⟩
    let N := Nat.max n₁ n₂
    have hu' : (sf N).mem u := hmono_mem n₁ N (Nat.le_max_left n₁ n₂) u hu
    have hv' : (sf N).mem v := hmono_mem n₂ N (Nat.le_max_right n₁ n₂) v hv
    rw [hvalU_eq N u hu', hvalU_eq N v hv']
    have hsub : (sf N).val (X.sub u v) = (sf N).val u - (sf N).val v := by
      unfold NormedSpace.sub
      rw [(sf N).val_add hu' ((sf N).neg_mem hv'), (sf N).val_neg hv']; rfl
    rw [← hsub]; exact (sf N).abs_val_le ((sf N).sub_mem hu' hv')
  have hU_dense : ∀ x : X.carrier, ∀ ε : R, 0 < ε → ∃ u, memU u ∧ X.norm (X.sub x u) < ε := by
    intro x ε hε
    rcases hd x ε hε with ⟨n, hn⟩
    exact ⟨d n, ⟨n + 1, SubFun.extend_self_mem (sf n) (d n)⟩, hn⟩
  -- Continuous extension to all of X: f(x) = sSup { valU u - ||x - u|| | u ∈ memU }
  let fFun : X.carrier → R := fun x =>
    R.sSup (fun r => ∃ u, memU u ∧ r = valU u - X.norm (X.sub x u))
  have hf_bound_pair : ∀ x u v, memU u → memU v →
      valU u - X.norm (X.sub x u) ≤ valU v + X.norm (X.sub x v) := by
    intro x u v hu hv
    have h1 : valU u - valU v ≤ X.norm (X.sub u v) :=
      R.le_trans (R.le_abs_self _) (hU_lip u v hu hv)
    have h2 : X.norm (X.sub u v) ≤ X.norm (X.sub x u) + X.norm (X.sub x v) := by
      rw [norm_sub_comm X x u]; exact norm_sub_le X u x v
    have h3 := R.le_trans h1 h2
    have h4 := R.add_le_add_right h3 (valU v + -(X.norm (X.sub x u)))
    have elhs : valU u - valU v + (valU v + -(X.norm (X.sub x u))) = valU u - X.norm (X.sub x u) := by
      rw [← R.add_assoc, R.sub_add_cancel]; rfl
    have erhs : X.norm (X.sub x u) + X.norm (X.sub x v) + (valU v + -(X.norm (X.sub x u))) =
        valU v + X.norm (X.sub x v) := by
      rw [R.add_comm (valU v), ← R.add_assoc, R.add_comm (X.norm (X.sub x u)),
          R.add_assoc (X.norm (X.sub x v)), R.add_neg_cancel, R.add_zero, R.add_comm]
    rw [elhs, erhs] at h4; exact h4
  have hf_ge : ∀ x u, memU u → valU u - X.norm (X.sub x u) ≤ fFun x := fun x u hu =>
    R.le_sSup (fun _ ⟨u', hu', hr⟩ => hr ▸ hf_bound_pair x u' X.zero hu' ⟨0, sf0.zero_mem⟩) ⟨u, hu, rfl⟩
  have hf_le : ∀ x v, memU v → fFun x ≤ valU v + X.norm (X.sub x v) := fun x v hv =>
    R.sSup_le ⟨valU X.zero - X.norm (X.sub x X.zero), X.zero, ⟨0, sf0.zero_mem⟩, rfl⟩
      (fun _ ⟨u, hu, hr⟩ => hr ▸ hf_bound_pair x u v hu hv)
  have hf_lip_from_U : ∀ x u, memU u → R.abs (fFun x - valU u) ≤ X.norm (X.sub x u) := by
    intro x u hu
    apply R.abs_le_iff.mpr
    refine ⟨?_, ?_⟩
    · have h1 := hf_ge x u hu
      have h2 := R.add_le_add_right h1 (-(valU u))
      rw [R.sub_def, R.add_comm (valU u), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
      exact h2
    · have h1 := hf_le x u hu
      have h2 := R.add_le_add_right h1 (-(valU u))
      rw [R.add_comm (valU u), R.add_assoc, R.add_neg_cancel, R.add_zero] at h2
      exact h2
  have hf_on_U : ∀ u, memU u → fFun u = valU u := by
    intro u hu
    have h1 := hf_lip_from_U u u hu
    rw [norm_sub_self] at h1
    have h2 := R.abs_le_iff.mp h1; rw [R.neg_zero] at h2
    have h3 : fFun u - valU u = 0 := R.le_antisymm h2.2 h2.1
    have h4 := congrArg (· + valU u) h3; rw [R.sub_add_cancel, R.zero_add] at h4; exact h4
  have hf_abs_le : ∀ x, R.abs (fFun x) ≤ X.norm x := by
    intro x
    have hz : memU X.zero := ⟨0, sf0.zero_mem⟩
    have hval0 : valU X.zero = 0 := by rw [hvalU_eq 0 X.zero sf0.zero_mem]; exact sf0.val_zero
    have h1 := hf_lip_from_U x X.zero hz
    rw [hval0, R.sub_def, R.neg_zero, R.add_zero] at h1
    have hsub0 : X.sub x X.zero = x := by
      unfold NormedSpace.sub
      have hnz : X.neg X.zero = X.zero := by rw [← X.neg_one_smul, X.smul_zero]
      rw [hnz, X.add_zero]
    rw [hsub0] at h1; exact h1
  -- Show fFun is additive and homogeneous by density of memU
  have hzero_of_all_eps : ∀ a : R, (∀ ε : R, 0 < ε → R.abs a < ε) → a = 0 := by
    intro a h
    exact Classical.byContradiction fun hne => by
      have hpos : 0 < R.abs a := R.lt_iff_le_and_ne.mpr ⟨R.abs_nonneg a, fun h0 => hne (habs_zero a h0.symm)⟩
      exact R.lt_irrefl _ (h (R.abs a) hpos)
  have hf_add : ∀ x y, fFun (X.add x y) = fFun x + fFun y := by
    intro x y
    suffices h : fFun (X.add x y) - (fFun x + fFun y) = 0 by
      have := congrArg (· + (fFun x + fFun y)) h
      rw [R.sub_add_cancel, R.zero_add] at this; exact this
    apply hzero_of_all_eps
    intro ε hε
    have h4pos : (0 : R) < (2 : R) * 2 := R.mul_pos R.zero_lt_two R.zero_lt_two
    let δ := ε * R.inv ((2 : R) * 2)
    have hδpos : 0 < δ := R.mul_pos hε (R.inv_pos h4pos)
    rcases hU_dense x δ hδpos with ⟨u, hu, hxu⟩
    rcases hU_dense y δ hδpos with ⟨v, hv, hyv⟩
    rcases hU_add u v hu hv with ⟨huv, huv_val⟩
    have h1 := hf_lip_from_U (X.add x y) (X.add u v) huv
    have h2 := hf_lip_from_U x u hu
    have h3 := hf_lip_from_U y v hv
    have hsub_add : X.sub (X.add x y) (X.add u v) = X.add (X.sub x u) (X.sub y v) := by
      unfold NormedSpace.sub
      have hneg_uv : X.neg (X.add u v) = X.add (X.neg u) (X.neg v) := by
        rw [← X.neg_one_smul, X.smul_add, X.neg_one_smul, X.neg_one_smul]
      rw [hneg_uv]
      calc X.add (X.add x y) (X.add (X.neg u) (X.neg v))
          = X.add x (X.add y (X.add (X.neg u) (X.neg v))) := X.add_assoc _ _ _
        _ = X.add x (X.add (X.neg u) (X.add y (X.neg v))) := by
            congr 1; rw [← X.add_assoc, X.add_comm y (X.neg u), X.add_assoc]
        _ = X.add (X.add x (X.neg u)) (X.add y (X.neg v)) := (X.add_assoc _ _ _).symm
    have hnorm_uv : X.norm (X.sub (X.add x y) (X.add u v)) ≤ X.norm (X.sub x u) + X.norm (X.sub y v) := by
      rw [hsub_add]; exact X.norm_add _ _
    have hdecomp : fFun (X.add x y) - (fFun x + fFun y) =
        (fFun (X.add x y) - valU (X.add u v)) + (-(fFun x - valU u) + -(fFun y - valU v)) := by
      rw [huv_val]
      simp only [R.sub_def, R.neg_add, R.neg_neg]
      have cu : -(valU u) + valU u = 0 := R.neg_add_cancel _
      have cv : -(valU v) + valU v = 0 := R.neg_add_cancel _
      calc fFun (X.add x y) + (-(fFun x) + -(fFun y))
          = fFun (X.add x y) + ((0 + -(fFun x)) + (0 + -(fFun y))) := by
            rw [R.zero_add, R.zero_add]
        _ = fFun (X.add x y) + (((-(valU u) + valU u) + -(fFun x)) + ((-(valU v) + valU v) + -(fFun y))) := by
            rw [cu, cv]
        _ = (fFun (X.add x y) + (-(valU u) + -(valU v))) + ((valU u + -(fFun x)) + (valU v + -(fFun y))) := by
            rw [R.add_assoc (-(valU u)), R.add_assoc (-(valU v)),
                R.add_assoc (-(valU u)) (valU u + -(fFun x)),
                ← R.add_assoc (valU u + -(fFun x)) (-(valU v)),
                R.add_comm (valU u + -(fFun x)) (-(valU v)),
                R.add_assoc (-(valU v)) (valU u + -(fFun x)),
                ← R.add_assoc (-(valU u)) (-(valU v)),
                ← R.add_assoc (fFun (X.add x y))]
        _ = (fFun (X.add x y) + (-(valU u) + -(valU v))) + ((-(fFun x) + valU u) + (-(fFun y) + valU v)) := by
            rw [R.add_comm (valU u) (-(fFun x)), R.add_comm (valU v) (-(fFun y))]
    rw [hdecomp]
    have htri : R.abs ((fFun (X.add x y) - valU (X.add u v)) + (-(fFun x - valU u) + -(fFun y - valU v))) ≤
        R.abs (fFun (X.add x y) - valU (X.add u v)) + (R.abs (fFun x - valU u) + R.abs (fFun y - valU v)) := by
      calc _ ≤ R.abs (fFun (X.add x y) - valU (X.add u v)) + R.abs (-(fFun x - valU u) + -(fFun y - valU v)) := R.abs_add _ _
        _ ≤ R.abs (fFun (X.add x y) - valU (X.add u v)) + (R.abs (-(fFun x - valU u)) + R.abs (-(fFun y - valU v))) :=
            R.add_le_add_left (R.abs_add _ _) _
        _ = _ := by rw [R.abs_neg, R.abs_neg]
    have hsum_lt : R.abs (fFun (X.add x y) - valU (X.add u v)) + (R.abs (fFun x - valU u) + R.abs (fFun y - valU v)) <
        (δ + δ) + (δ + δ) := by
      have ha : R.abs (fFun (X.add x y) - valU (X.add u v)) < δ + δ :=
        R.lt_of_le_of_lt (R.le_trans h1 hnorm_uv) (R.add_lt_add hxu hyv)
      have hb : R.abs (fFun x - valU u) + R.abs (fFun y - valU v) < δ + δ :=
        R.add_lt_add (R.lt_of_le_of_lt h2 hxu) (R.lt_of_le_of_lt h3 hyv)
      exact R.add_lt_add ha hb
    have h4δ : (δ + δ) + (δ + δ) = ε := by
      have h2d : δ + δ = 2 * δ := by rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]
      rw [h2d, ← R.left_distrib, h2d, ← R.mul_assoc]
      show (2 * 2) * (ε * R.inv (2 * 2)) = ε
      rw [R.mul_comm (2 * 2) (ε * _), R.mul_assoc,
          R.inv_mul_cancel (R.lt_iff_le_and_ne.mp h4pos).2.symm, R.mul_one]
    rw [h4δ] at hsum_lt
    exact R.lt_of_le_of_lt htri hsum_lt
  have hf_smul : ∀ a x, fFun (X.smul a x) = a * fFun x := by
    intro a x
    suffices h : fFun (X.smul a x) - a * fFun x = 0 by
      have := congrArg (· + a * fFun x) h
      rw [R.sub_add_cancel, R.zero_add] at this; exact this
    apply hzero_of_all_eps
    intro ε hε
    have hden_pos : 0 < 2 * (R.abs a + 1) :=
      R.mul_pos R.zero_lt_two (R.lt_of_le_of_lt (R.abs_nonneg a) (R.lt_add_one (R.abs a)))
    let δ := ε * R.inv (2 * (R.abs a + 1))
    have hδpos : 0 < δ := R.mul_pos hε (R.inv_pos hden_pos)
    rcases hU_dense x δ hδpos with ⟨u, hu, hxu⟩
    rcases hU_smul a u hu with ⟨hau, hau_val⟩
    have h1 := hf_lip_from_U (X.smul a x) (X.smul a u) hau
    have h2 := hf_lip_from_U x u hu
    have hsub_smul : X.sub (X.smul a x) (X.smul a u) = X.smul a (X.sub x u) := by
      unfold NormedSpace.sub; rw [X.smul_add, X.smul_neg]
    rw [hsub_smul, X.norm_smul, hau_val] at h1
    have hdecomp : fFun (X.smul a x) - a * fFun x =
        (fFun (X.smul a x) - a * valU u) + (-(a * (fFun x - valU u))) := by
      rw [R.mul_sub, R.sub_def, R.sub_def, R.sub_def, R.neg_add, R.neg_neg,
          R.add_assoc (fFun (X.smul a x)), ← R.add_assoc (-(a * valU u)),
          R.add_comm (-(a * valU u)) (-(a * fFun x)), R.add_assoc (-(a * fFun x)),
          R.neg_add_cancel, R.add_zero]
    rw [hdecomp]
    have htri : R.abs ((fFun (X.smul a x) - a * valU u) + (-(a * (fFun x - valU u)))) ≤
        R.abs a * X.norm (X.sub x u) + R.abs a * X.norm (X.sub x u) := by
      calc _ ≤ R.abs (fFun (X.smul a x) - a * valU u) + R.abs (-(a * (fFun x - valU u))) := R.abs_add _ _
        _ = R.abs (fFun (X.smul a x) - a * valU u) + R.abs a * R.abs (fFun x - valU u) := by
            rw [R.abs_neg, R.abs_mul]
        _ ≤ R.abs a * X.norm (X.sub x u) + R.abs a * X.norm (X.sub x u) :=
            R.add_le_add h1 (R.mul_le_mul_of_nonneg_left h2 (R.abs_nonneg a))
    have hlt_eps : R.abs a * X.norm (X.sub x u) + R.abs a * X.norm (X.sub x u) < ε := by
      have hle1 : R.abs a * X.norm (X.sub x u) ≤ R.abs a * δ :=
        R.mul_le_mul_of_nonneg_left (R.le_of_lt hxu) (R.abs_nonneg a)
      have hsum : R.abs a * X.norm (X.sub x u) + R.abs a * X.norm (X.sub x u) ≤ 2 * (R.abs a * δ) := by
        rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]; exact R.add_le_add hle1 hle1
      have hlt2 : 2 * (R.abs a * δ) < 2 * ((R.abs a + 1) * δ) :=
        R.mul_lt_mul_of_pos_left (R.mul_lt_mul_of_pos_right (R.lt_add_one (R.abs a)) hδpos) R.zero_lt_two
      have heq_eps : 2 * ((R.abs a + 1) * δ) = ε := by
        show 2 * ((R.abs a + 1) * (ε * R.inv (2 * (R.abs a + 1)))) = ε
        rw [← R.mul_assoc, R.mul_comm (2 * (R.abs a + 1)) (ε * _), R.mul_assoc,
            R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden_pos).2.symm, R.mul_one]
      rw [heq_eps] at hlt2
      exact R.lt_of_le_of_lt hsum hlt2
    exact R.lt_of_le_of_lt htri hlt_eps
  let f : DualFun X :=
    { toFun := fFun
      map_add := hf_add
      map_smul := hf_smul
      bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun x => by rw [R.one_mul]; exact hf_abs_le x⟩ }
  refine ⟨f, ?_, ?_⟩
  · apply DualFun.norm_le; intro x hx
    exact R.le_trans (hf_abs_le x) hx
  · show fFun x0 = X.norm x0
    rw [hf_on_U x0 ⟨0, hsf0_x0.1⟩, hvalU_eq 0 x0 hsf0_x0.1]
    exact hsf0_x0.2

theorem canonEmbed_norm_eq (X : NormedSpace) (hsep : Separable X) (x : X.carrier) :
    DualFun.norm (canonEmbed X x) = X.norm x := by
  apply R.le_antisymm (canonEmbed_norm_le X x)
  rcases hahn_banach_separable X hsep x with ⟨f, hf_norm, hf_val⟩
  have h1 := DualFun.le_norm (canonEmbed X x) hf_norm
  show X.norm x ≤ DualFun.norm (canonEmbed X x)
  have h2 : R.abs ((canonEmbed X x).toFun f) = X.norm x := by
    show R.abs (f.toFun x) = X.norm x
    rw [hf_val, R.abs_of_nonneg (X.norm_nonneg x)]
  rw [h2] at h1; exact h1

-- ============================================================================
-- SECTION 5: Separable Dual Spaces Admit Arbitrarily Small Weak*-Slices
-- ============================================================================

-- Helper: powers of 1/2 in R
noncomputable def halfPow : Nat → R
  | 0 => 1
  | n + 1 => halfPow n * R.inv 2

theorem halfPow_pos (n : Nat) : 0 < halfPow n := by
  induction n with
  | zero => exact R.zero_lt_one
  | succ k ih => exact R.mul_pos ih (R.inv_pos R.zero_lt_two)

theorem halfPow_succ_add (n : Nat) : halfPow (n + 1) + halfPow (n + 1) = halfPow n := by
  show halfPow n * R.inv 2 + halfPow n * R.inv 2 = halfPow n
  rw [← R.left_distrib]
  have h2 : R.inv 2 + R.inv 2 = 1 := by
    rw [← R.one_mul (R.inv 2), ← R.right_distrib, ← R.two_eq_one_add_one]
    exact R.mul_inv_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
  rw [h2, R.mul_one]

theorem halfPow_anti {m n : Nat} (hmn : m ≤ n) : halfPow n ≤ halfPow m := by
  induction hmn with
  | refl => exact R.le_refl _
  | @step j _ ih =>
    apply R.le_trans ?_ ih
    have h1 : halfPow (j + 1) ≤ halfPow (j + 1) + halfPow (j + 1) := by
      have := R.add_le_add_left (R.le_of_lt (halfPow_pos (j + 1))) (halfPow (j + 1))
      rw [R.add_zero] at this; exact this
    rw [halfPow_succ_add] at h1; exact h1

theorem sub_decomp (a b c : R) : c - b = (a - b) + -(a - c) := by
  simp only [R.sub_def, R.neg_add, R.neg_neg]
  calc c + -b = c + (0 + -b) := by rw [R.zero_add]
    _ = c + ((-a + a) + -b) := by rw [R.neg_add_cancel]
    _ = (c + -a) + (a + -b) := by rw [R.add_assoc (-a) a (-b), ← R.add_assoc c (-a)]
    _ = (a + -b) + (-a + c) := by rw [R.add_comm (c + -a), R.add_comm c (-a)]

theorem add_self_eq_two_mul (a : R) : a + a = 2 * a := by
  rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]

theorem add_self_mul_inv_two (a : R) : (a + a) * R.inv 2 = a := by
  have h1 : a + a = 2 * a := by
    rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]
  rw [h1, R.mul_comm 2 a, R.mul_assoc,
      R.mul_inv_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.mul_one]

theorem half_add_half (a : R) : a * R.inv 2 + a * R.inv 2 = a := by
  rw [← R.right_distrib]; exact add_self_mul_inv_two a

theorem abs_eq_zero_R {a : R} (h : R.abs a = 0) : a = 0 := by
  have h1 : R.abs a ≤ 0 := h ▸ R.le_refl 0
  have h2 := R.abs_le_iff.mp h1; rw [R.neg_zero] at h2
  exact R.le_antisymm h2.2 h2.1

noncomputable def twoPow : Nat → R
  | 0 => 1
  | n + 1 => twoPow n * 2

theorem halfPow_mul_twoPow (n : Nat) : halfPow n * twoPow n = 1 := by
  induction n with
  | zero => exact R.mul_one 1
  | succ k ih =>
    show (halfPow k * R.inv 2) * (twoPow k * 2) = 1
    calc (halfPow k * R.inv 2) * (twoPow k * 2)
        = (halfPow k * twoPow k) * (R.inv 2 * 2) := by
          rw [R.mul_assoc, ← R.mul_assoc (R.inv 2) (twoPow k) 2,
              R.mul_comm (R.inv 2) (twoPow k), R.mul_assoc (twoPow k), ← R.mul_assoc]
      _ = 1 * 1 := by rw [ih, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm]
      _ = 1 := R.mul_one 1

theorem ofNat_succ_eq (n : Nat) : R.ofNat (n + 1) = R.ofNat n + 1 := by
  apply R.ext; intro q; constructor
  · intro hq
    have hq' : q < Q.ofNat (n + 1) := hq
    have hnat : Q.ofNat (n + 1) = Q.ofNat n + 1 := by
      apply Quotient.sound
      change ratEquiv ⟨((n + 1 : Nat) : Int), 1, _⟩ (Q.addRep ⟨(n : Int), 1, _⟩ ⟨1, 1, _⟩)
      unfold ratEquiv Q.addRep; simp
    rw [hnat] at hq'
    have hdiff : (0 : Q) < (Q.ofNat n + 1) + (-q) := by
      have := Q.add_lt_add_right hq' (-q); rw [Q.add_neg_cancel] at this; exact this
    have hhalf : (0 : Q) < Q.mk 1 2 (by omega) := by
      rw [Q.zero_def]; unfold Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
    let d := ((Q.ofNat n + 1) + (-q)) * Q.mk 1 2 (by omega)
    have hd : (0 : Q) < d := Q.mul_pos hdiff hhalf
    have h2d : d + d = (Q.ofNat n + 1) + (-q) := by
      show ((Q.ofNat n + 1) + (-q)) * Q.mk 1 2 (by omega) +
           ((Q.ofNat n + 1) + (-q)) * Q.mk 1 2 (by omega) = (Q.ofNat n + 1) + (-q)
      rw [← Q.left_distrib]
      have h1 : Q.mk 1 2 (by omega) + Q.mk 1 2 (by omega) = 1 := by
        apply Quotient.sound
        change ratEquiv (Q.addRep ⟨1, 2, _⟩ ⟨1, 2, _⟩) ⟨1, 1, _⟩
        unfold ratEquiv Q.addRep; simp only [Int.natCast_mul]; grind
      rw [h1, Q.mul_one]
    refine ⟨Q.ofNat n + (-d), 1 + (-d), ?_, ?_, ?_⟩
    · change Q.ofNat n + (-d) < Q.ofNat n
      have := Q.add_lt_add_right (Q.neg_lt_neg hd) (Q.ofNat n)
      rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this
    · change 1 + (-d) < 1
      have := Q.add_lt_add_right (Q.neg_lt_neg hd) 1
      rw [Q.neg_zero, Q.zero_add, Q.add_comm] at this; exact this
    · calc q = (Q.ofNat n + 1) + (-((Q.ofNat n + 1) + (-q))) := by
            rw [Q.neg_add, Q.neg_neg, Q.add_comm (-(Q.ofNat n + 1)) q, ← Q.add_assoc,
                Q.add_comm (Q.ofNat n + 1) q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
        _ = (Q.ofNat n + 1) + (-(d + d)) := by rw [h2d]
        _ = (Q.ofNat n + (-d)) + (1 + (-d)) := by
            rw [Q.neg_add, Q.add_assoc, ← Q.add_assoc (1 : Q) (-d) (-d),
                Q.add_comm (1 : Q) (-d), Q.add_assoc (-d) (1 : Q) (-d), ← Q.add_assoc,
                Q.add_comm (-d) (1 : Q)]
  · rintro ⟨a, b, ha, hb, rfl⟩
    have ha' : a < Q.ofNat n := ha
    have hb' : b < 1 := hb
    have hnat : Q.ofNat n + 1 = Q.ofNat (n + 1) := by
      apply Quotient.sound
      change ratEquiv (Q.addRep ⟨(n : Int), 1, _⟩ ⟨1, 1, _⟩) ⟨((n + 1 : Nat) : Int), 1, _⟩
      unfold ratEquiv Q.addRep; simp
    change a + b < Q.ofNat (n + 1)
    rw [← hnat]; exact Q.add_lt_add ha' hb'

theorem one_le_twoPow (k : Nat) : (1 : R) ≤ twoPow k := by
  induction k with
  | zero => exact R.le_refl 1
  | succ m ihm =>
    show 1 ≤ twoPow m * 2
    have h1 := R.mul_le_mul_of_nonneg_right ihm (R.le_of_lt R.zero_lt_two)
    rw [R.one_mul] at h1
    exact R.le_trans (by rw [R.two_eq_one_add_one]; exact R.le_of_lt (R.lt_add_one 1)) h1

theorem ofNat_le_twoPow (n : Nat) : R.ofNat n ≤ twoPow n := by
  induction n with
  | zero => exact R.le_of_lt R.zero_lt_one
  | succ k ih =>
    rw [ofNat_succ_eq]
    show R.ofNat k + 1 ≤ twoPow k * 2
    rw [R.two_eq_one_add_one, R.left_distrib, R.mul_one]
    exact R.add_le_add ih (one_le_twoPow k)

theorem exists_halfPow_lt {ε : R} (hε : 0 < ε) : ∃ n : Nat, halfPow n < ε := by
  rcases R.archimedean (R.inv ε) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 : R.inv ε < twoPow n := R.lt_of_lt_of_le hn (ofNat_le_twoPow n)
  have h2 := R.mul_lt_mul_of_pos_left h1 (halfPow_pos n)
  rw [R.mul_comm (halfPow n) (twoPow n), R.mul_comm (twoPow n) (halfPow n), halfPow_mul_twoPow] at h2
  have h3 := R.mul_lt_mul_of_pos_right h2 hε
  rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hε).2.symm, R.mul_one, R.one_mul] at h3
  exact h3

-- Convergence in R
def TendstoR (a : Nat → R) (ℓ : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (a n - ℓ) < ε

def CauchyR (a : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs (a m - a n) < ε

theorem tendstoR_unique {a : Nat → R} {ℓ₁ ℓ₂ : R} (h1 : TendstoR a ℓ₁) (h2 : TendstoR a ℓ₂) :
    ℓ₁ = ℓ₂ := by
  suffices h : ℓ₁ - ℓ₂ = 0 by
    have := congrArg (· + ℓ₂) h; rw [R.sub_add_cancel, R.zero_add] at this; exact this
  exact Classical.byContradiction fun hne => by
    have hpos : 0 < R.abs (ℓ₁ - ℓ₂) :=
      R.lt_iff_le_and_ne.mpr ⟨R.abs_nonneg _, fun h0 => hne (abs_eq_zero_R h0.symm)⟩
    let ε := R.abs (ℓ₁ - ℓ₂) * R.inv 2
    have hε : 0 < ε := R.mul_pos hpos (R.inv_pos R.zero_lt_two)
    rcases h1 ε hε with ⟨N₁, hN₁⟩
    rcases h2 ε hε with ⟨N₂, hN₂⟩
    let N := Nat.max N₁ N₂
    have ha1 := hN₁ N (Nat.le_max_left N₁ N₂)
    have ha2 := hN₂ N (Nat.le_max_right N₁ N₂)
    have hdecomp : ℓ₁ - ℓ₂ = -(a N - ℓ₁) + (a N - ℓ₂) := by
      simp only [R.sub_def, R.neg_add, R.neg_neg]
      rw [R.add_comm (-(a N)) ℓ₁, R.add_assoc, ← R.add_assoc (-(a N)) (a N), R.neg_add_cancel, R.zero_add]
    have htri : R.abs (ℓ₁ - ℓ₂) ≤ R.abs (a N - ℓ₁) + R.abs (a N - ℓ₂) := by
      rw [hdecomp]
      calc R.abs (-(a N - ℓ₁) + (a N - ℓ₂))
          ≤ R.abs (-(a N - ℓ₁)) + R.abs (a N - ℓ₂) := R.abs_add _ _
        _ = R.abs (a N - ℓ₁) + R.abs (a N - ℓ₂) := by rw [R.abs_neg]
    have hlt : R.abs (a N - ℓ₁) + R.abs (a N - ℓ₂) < ε + ε := R.add_lt_add ha1 ha2
    have h2ε : ε + ε = R.abs (ℓ₁ - ℓ₂) := by
      show R.abs (ℓ₁ - ℓ₂) * R.inv 2 + R.abs (ℓ₁ - ℓ₂) * R.inv 2 = R.abs (ℓ₁ - ℓ₂)
      rw [← R.left_distrib]
      have h2 : R.inv 2 + R.inv 2 = 1 := by
        rw [← R.one_mul (R.inv 2), ← R.right_distrib, ← R.two_eq_one_add_one]
        exact R.mul_inv_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
      rw [h2, R.mul_one]
    rw [h2ε] at hlt
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt)

theorem cauchyR_converges {a : Nat → R} (hc : CauchyR a) : ∃ ℓ : R, TendstoR a ℓ := by
  -- Use liminf: ℓ = sSup { r | ∃ N, ∀ n ≥ N, r ≤ a n }
  rcases hc 1 R.zero_lt_one with ⟨N0, hN0⟩
  have hbd_above : ∀ r, (∃ N, ∀ n, N ≤ n → r ≤ a n) → r ≤ a N0 + 1 := by
    rintro r ⟨N, hN⟩
    let M := Nat.max N N0
    have hr := hN M (Nat.le_max_left N N0)
    have hdiff := hN0 M N0 (Nat.le_max_right N N0) (Nat.le_refl N0)
    have hle := R.le_trans (R.le_abs_self (a M - a N0)) (R.le_of_lt hdiff)
    have haM : a M ≤ a N0 + 1 := by
      have := R.add_le_add_right hle (a N0)
      rw [R.sub_add_cancel, R.add_comm 1 (a N0)] at this; exact this
    exact R.le_trans hr haM
  have hne : ∃ r, ∃ N, ∀ n, N ≤ n → r ≤ a n := by
    refine ⟨a N0 - 1, N0, fun n hn => ?_⟩
    have hdiff := hN0 N0 n (Nat.le_refl N0) hn
    have hle := R.le_trans (R.le_abs_self (a N0 - a n)) (R.le_of_lt hdiff)
    have := R.add_le_add_right hle (a n + (-1))
    have elhs : a N0 - a n + (a n + -1) = a N0 - 1 := by
      rw [← R.add_assoc, R.sub_add_cancel]; rfl
    have erhs : 1 + (a n + -1) = a n := by
      rw [R.add_comm (a n) (-1), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [elhs, erhs] at this; exact this
  let ℓ := R.sSup (fun r => ∃ N, ∀ n, N ≤ n → r ≤ a n)
  refine ⟨ℓ, fun ε hε => ?_⟩
  let δ := ε * R.inv 2
  have hδ : 0 < δ := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  have h2δ : δ + δ = ε := by
    show ε * R.inv 2 + ε * R.inv 2 = ε
    rw [← R.left_distrib]
    have h2 : R.inv 2 + R.inv 2 = 1 := by
      rw [← R.one_mul (R.inv 2), ← R.right_distrib, ← R.two_eq_one_add_one]
      exact R.mul_inv_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
    rw [h2, R.mul_one]
  rcases hc δ hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  -- For all m ≥ N, a n - δ ≤ a m ≤ a n + δ
  have hlow : a n - δ ≤ ℓ := by
    apply R.le_sSup hbd_above
    refine ⟨N, fun m hm => ?_⟩
    have h1 := R.le_trans (R.le_abs_self (a n - a m)) (R.le_of_lt (hN n m hn hm))
    have := R.add_le_add_right h1 (a m + (-δ))
    have elhs : a n - a m + (a m + -δ) = a n - δ := by rw [← R.add_assoc, R.sub_add_cancel]; rfl
    have erhs : δ + (a m + -δ) = a m := by
      rw [R.add_comm (a m) (-δ), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    rw [elhs, erhs] at this; exact this
  have hhigh : ℓ ≤ a n + δ := by
    apply R.sSup_le hne
    rintro r ⟨N', hN'⟩
    let m := Nat.max N N'
    have hrm := hN' m (Nat.le_max_right N N')
    have h1 := R.le_trans (R.le_abs_self (a m - a n)) (R.le_of_lt (hN m n (Nat.le_max_left N N') hn))
    have ham : a m ≤ a n + δ := by
      have := R.add_le_add_right h1 (a n); rw [R.sub_add_cancel, R.add_comm δ (a n)] at this; exact this
    exact R.le_trans hrm ham
  have habs_le : R.abs (a n - ℓ) ≤ δ := by
    apply R.abs_le_iff.mpr
    refine ⟨?_, ?_⟩
    · have := R.add_le_add_left (R.neg_le_neg hhigh) (a n)
      have erhs : a n + -(a n + δ) = -δ := by
        rw [R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [erhs] at this; exact this
    · have := R.add_le_add_left (R.neg_le_neg hlow) (a n)
      have erhs : a n + -(a n - δ) = δ := by
        rw [R.sub_def, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [erhs] at this; exact this
  have hδ_lt_ε : δ < ε := by
    rw [← h2δ]; have := R.add_lt_add_left hδ δ; rw [R.add_zero] at this; exact this
  exact R.lt_of_le_of_lt habs_le hδ_lt_ε

/-- Bolzano-Weierstrass theorem in R via dyadic bisection. -/
theorem bolzano_weierstrass (a : Nat → R) (L U : R) (hLU : L ≤ U)
    (hbd : ∀ n, L ≤ a n ∧ a n ≤ U) :
    ∃ (φ : Nat → Nat) (ℓ : R),
      (∀ n, φ n < φ (n + 1)) ∧ L ≤ ℓ ∧ ℓ ≤ U ∧ TendstoR (fun n => a (φ n)) ℓ := by
  -- State at step k: interval (l, u) with u - l = (U - L) * halfPow k and infinitely many a n ∈ [l, u]
  let InfIn (l u : R) : Prop := ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ l ≤ a n ∧ a n ≤ u
  have hstep : ∀ (l u : R), InfIn l u →
      let m := (l + u) * R.inv 2
      InfIn l m ∨ InfIn m u := by
    intro l u hinf
    let m := (l + u) * R.inv 2
    by_cases h1 : InfIn l m
    · exact Or.inl h1
    · right
      have ⟨N0, hN0⟩ : ∃ N0, ∀ n, N0 ≤ n → ¬(l ≤ a n ∧ a n ≤ m) :=
        Classical.byContradiction fun hno => h1 fun N =>
          Classical.byContradiction fun hno2 => hno ⟨N, fun n hn hmem => hno2 ⟨n, hn, hmem⟩⟩
      intro N
      rcases hinf (Nat.max N N0) with ⟨n, hn, hln, hnu⟩
      refine ⟨n, Nat.le_trans (Nat.le_max_left N N0) hn, ?_, hnu⟩
      exact R.le_of_not_lt fun hlt =>
        hN0 n (Nat.le_trans (Nat.le_max_right N N0) hn) ⟨hln, R.le_of_lt hlt⟩
  let nextIv : R × R → R × R := fun p =>
    let m := (p.1 + p.2) * R.inv 2
    if InfIn p.1 m then (p.1, m) else (m, p.2)
  let iv : Nat → R × R := Nat.rec (L, U) (fun _ p => nextIv p)
  have hiv_props : ∀ k : Nat,
      L ≤ (iv k).1 ∧ (iv k).1 ≤ (iv k).2 ∧ (iv k).2 ≤ U ∧
      (iv k).2 - (iv k).1 = (U - L) * halfPow k ∧ InfIn (iv k).1 (iv k).2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨R.le_refl L, hLU, R.le_refl U, ?_, fun N => ⟨N, Nat.le_refl N, hbd N⟩⟩
      show U - L = (U - L) * 1; rw [R.mul_one]
    | succ k ih =>
      rcases ih with ⟨hL, hlu, hU, hlen, hinf⟩
      let l := (iv k).1
      let u := (iv k).2
      let m := (l + u) * R.inv 2
      have hm_ge : l ≤ m := by
        have h1 : l + l ≤ l + u := R.add_le_add_left hlu l
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.zero_lt_two))
        rw [add_self_mul_inv_two] at h2; exact h2
      have hm_le : m ≤ u := by
        have h1 : l + u ≤ u + u := R.add_le_add_right hlu u
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.zero_lt_two))
        rw [add_self_mul_inv_two] at h2; exact h2
      have hml : m - l = (u - l) * R.inv 2 := by
        show (l + u) * R.inv 2 - l = (u - l) * R.inv 2
        calc (l + u) * R.inv 2 - l
            = (l + u) * R.inv 2 - (l + l) * R.inv 2 := by rw [add_self_mul_inv_two]
          _ = ((l + u) - (l + l)) * R.inv 2 := (R.sub_mul _ _ _).symm
          _ = (u - l) * R.inv 2 := by
              congr 1; simp only [R.sub_def, R.neg_add]
              rw [R.add_comm l u, R.add_assoc u l, ← R.add_assoc l (-l), R.add_neg_cancel, R.zero_add]
      have hum : u - m = (u - l) * R.inv 2 := by
        show u - (l + u) * R.inv 2 = (u - l) * R.inv 2
        calc u - (l + u) * R.inv 2
            = (u + u) * R.inv 2 - (l + u) * R.inv 2 := by rw [add_self_mul_inv_two]
          _ = ((u + u) - (l + u)) * R.inv 2 := (R.sub_mul _ _ _).symm
          _ = (u - l) * R.inv 2 := by
              congr 1; simp only [R.sub_def, R.neg_add]
              rw [R.add_assoc u u, R.add_comm (-l) (-u), ← R.add_assoc u (-u), R.add_neg_cancel, R.zero_add]
      show L ≤ (nextIv (iv k)).1 ∧ (nextIv (iv k)).1 ≤ (nextIv (iv k)).2 ∧ (nextIv (iv k)).2 ≤ U ∧
           (nextIv (iv k)).2 - (nextIv (iv k)).1 = (U - L) * halfPow (k + 1) ∧
           InfIn (nextIv (iv k)).1 (nextIv (iv k)).2
      unfold nextIv
      by_cases hc : InfIn l m
      · have hnext : (if InfIn l m then (l, m) else (m, u)) = (l, m) := by simp [hc]
        rw [hnext]
        refine ⟨hL, hm_ge, R.le_trans hm_le hU, ?_, hc⟩
        show m - l = (U - L) * (halfPow k * R.inv 2)
        rw [hml, hlen, R.mul_assoc]
      · have hnext : (if InfIn l m then (l, m) else (m, u)) = (m, u) := by simp [hc]
        rw [hnext]
        have hc2 : InfIn m u := (hstep l u hinf).resolve_left hc
        refine ⟨R.le_trans hL hm_ge, hm_le, hU, ?_, hc2⟩
        show u - m = (U - L) * (halfPow k * R.inv 2)
        rw [hum, hlen, R.mul_assoc]
  -- Nested intervals: (iv k).1 ≤ (iv (k+1)).1 and (iv (k+1)).2 ≤ (iv k).2
  have hiv_mono_l : ∀ m n, m ≤ n → (iv m).1 ≤ (iv n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact R.le_refl _
    | step hle ih =>
      apply R.le_trans ih
      rename_i k
      have hlu := (hiv_props k).2.1
      show (iv k).1 ≤ (nextIv (iv k)).1
      unfold nextIv
      by_cases hc : InfIn (iv k).1 (((iv k).1 + (iv k).2) * R.inv 2)
      · simp [hc, R.le_refl]
      · simp only [hc, ite_false]
        have h1 : (iv k).1 + (iv k).1 ≤ (iv k).1 + (iv k).2 := R.add_le_add_left hlu _
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.zero_lt_two))
        rw [add_self_mul_inv_two] at h2; exact h2
  have hiv_anti_u : ∀ m n, m ≤ n → (iv n).2 ≤ (iv m).2 := by
    intro m n hmn
    induction hmn with
    | refl => exact R.le_refl _
    | step hle ih =>
      refine R.le_trans ?_ ih
      rename_i k
      have hlu := (hiv_props k).2.1
      show (nextIv (iv k)).2 ≤ (iv k).2
      unfold nextIv
      by_cases hc : InfIn (iv k).1 (((iv k).1 + (iv k).2) * R.inv 2)
      · simp only [hc, ite_true]
        have h1 : (iv k).1 + (iv k).2 ≤ (iv k).2 + (iv k).2 := R.add_le_add_right hlu _
        have h2 := R.mul_le_mul_of_nonneg_right h1 (R.le_of_lt (R.inv_pos R.zero_lt_two))
        rw [add_self_mul_inv_two] at h2; exact h2
      · simp [hc, R.le_refl]
  -- Pick φ(k) strictly increasing with a (φ k) ∈ [(iv k).1, (iv k).2]
  let pick (k : Nat) (N : Nat) : Nat := Classical.choose ((hiv_props k).2.2.2.2 N)
  have hpick : ∀ k N, N ≤ pick k N ∧ (iv k).1 ≤ a (pick k N) ∧ a (pick k N) ≤ (iv k).2 :=
    fun k N => Classical.choose_spec ((hiv_props k).2.2.2.2 N)
  let φ : Nat → Nat := Nat.rec (pick 0 0) (fun k prev => pick (k + 1) (prev + 1))
  have hφ_strict : ∀ k, φ k < φ (k + 1) := fun k => by
    have h : φ k + 1 ≤ pick (k + 1) (φ k + 1) := (hpick (k + 1) (φ k + 1)).1
    show φ k < pick (k + 1) (φ k + 1); omega
  have hφ_in : ∀ k, (iv k).1 ≤ a (φ k) ∧ a (φ k) ≤ (iv k).2 := by
    intro k
    cases k with
    | zero => exact (hpick 0 0).2
    | succ m => exact (hpick (m + 1) (φ m + 1)).2
  -- ℓ = sSup { (iv k).1 | k }
  let ℓ := R.sSup (fun r => ∃ k, r = (iv k).1)
  have hℓ_in : ∀ k, (iv k).1 ≤ ℓ ∧ ℓ ≤ (iv k).2 := by
    intro k
    refine ⟨R.le_sSup (fun _ ⟨j, hj⟩ => hj ▸ R.le_trans (hiv_props j).2.1 (hiv_props j).2.2.1) ⟨k, rfl⟩,
            R.sSup_le ⟨(iv 0).1, 0, rfl⟩ (fun _ ⟨j, hj⟩ => hj ▸ ?_)⟩
    rcases Nat.le_total j k with hjk | hkj
    · exact R.le_trans (hiv_mono_l j k hjk) (hiv_props k).2.1
    · exact R.le_trans (hiv_props j).2.1 (hiv_anti_u k j hkj)
  refine ⟨φ, ℓ, hφ_strict, (hℓ_in 0).1, (hℓ_in 0).2, fun ε hε => ?_⟩
  have hUL_nn : 0 ≤ U - L := R.sub_nonneg.mpr hLU
  have hden : 0 < (U - L) + 1 := R.lt_of_le_of_lt hUL_nn (R.lt_add_one _)
  rcases exists_halfPow_lt (R.mul_pos hε (R.inv_pos hden)) with ⟨K, hK⟩
  refine ⟨K, fun n hn => ?_⟩
  have han := hφ_in n
  have hℓn := hℓ_in n
  have habs_le : R.abs (a (φ n) - ℓ) ≤ (iv n).2 - (iv n).1 := by
    apply R.abs_le_iff.mpr
    refine ⟨?_, ?_⟩
    · have h1 := R.add_le_add han.1 (R.neg_le_neg hℓn.2)
      have elhs : -((iv n).2 - (iv n).1) = (iv n).1 + -(iv n).2 := by
        rw [R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
      rw [elhs]; exact h1
    · exact R.add_le_add han.2 (R.neg_le_neg hℓn.1)
  have hlen_le : (iv n).2 - (iv n).1 ≤ (iv K).2 - (iv K).1 :=
    R.add_le_add (hiv_anti_u K n hn) (R.neg_le_neg (hiv_mono_l K n hn))
  rw [(hiv_props K).2.2.2.1] at hlen_le
  have hlt_ε : (U - L) * halfPow K < ε := by
    have h1 : (U - L) * halfPow K ≤ ((U - L) + 1) * halfPow K :=
      R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one _)) (R.le_of_lt (halfPow_pos K))
    have h2 := R.mul_lt_mul_of_pos_left hK hden
    rw [R.mul_comm ((U - L) + 1) (ε * _), R.mul_assoc,
        R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at h2
    exact R.lt_of_le_of_lt h1 h2
  exact R.lt_of_le_of_lt (R.le_trans habs_le hlen_le) hlt_ε

/-- Dense sequence inside the closed unit ball of a separable normed space. -/
theorem exists_dense_unit_ball (Y : NormedSpace) (hsep : Separable Y) :
    ∃ ys : Nat → Y.carrier,
      (∀ k, Y.norm (ys k) ≤ 1) ∧
      (∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε) := by
  rcases hsep with ⟨d, hd⟩
  let proj : Y.carrier → Y.carrier := fun y =>
    if Y.norm y ≤ 1 then y else Y.smul (R.inv (Y.norm y)) y
  have hproj_norm : ∀ y, Y.norm (proj y) ≤ 1 := fun y => by
    show Y.norm (if Y.norm y ≤ 1 then y else Y.smul (R.inv (Y.norm y)) y) ≤ 1
    by_cases h : Y.norm y ≤ 1
    · simp [h]
    · simp only [h, ite_false]
      have hpos : 0 < Y.norm y := R.lt_trans R.zero_lt_one (R.lt_of_not_le h)
      have hne : Y.norm y ≠ 0 := (R.lt_iff_le_and_ne.mp hpos).2.symm
      rw [Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hpos)), R.inv_mul_cancel hne]
      exact R.le_refl 1
  have hproj_lip : ∀ x y, Y.norm x ≤ 1 → Y.norm (Y.sub x (proj y)) ≤ 2 * Y.norm (Y.sub x y) := by
    intro x y hx
    show Y.norm (Y.sub x (if Y.norm y ≤ 1 then y else Y.smul (R.inv (Y.norm y)) y)) ≤ _
    by_cases h : Y.norm y ≤ 1
    · simp only [h, ite_true]
      rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]
      have := R.add_le_add_left (Y.norm_nonneg (Y.sub x y)) (Y.norm (Y.sub x y))
      rw [R.add_zero] at this; exact this
    · simp only [h, ite_false]
      have hygt1 : 1 < Y.norm y := R.lt_of_not_le h
      have hypos : 0 < Y.norm y := R.lt_trans R.zero_lt_one hygt1
      have hyne : Y.norm y ≠ 0 := (R.lt_iff_le_and_ne.mp hypos).2.symm
      have htri := norm_sub_le Y x y (Y.smul (R.inv (Y.norm y)) y)
      have hdist2 : Y.norm (Y.sub y (Y.smul (R.inv (Y.norm y)) y)) = Y.norm y - 1 := by
        have hdecomp : Y.sub y (Y.smul (R.inv (Y.norm y)) y) = Y.smul (1 - R.inv (Y.norm y)) y := by
          unfold NormedSpace.sub
          rw [R.sub_def, Y.add_smul, Y.one_smul, Y.neg_smul]
        rw [hdecomp, Y.norm_smul]
        have hinv_lt1 : R.inv (Y.norm y) < 1 := by
          have := R.mul_lt_mul_of_pos_right hygt1 (R.inv_pos hypos)
          rw [R.one_mul, R.mul_inv_cancel hyne] at this; exact this
        rw [R.abs_of_nonneg (R.le_of_lt (R.sub_pos.mpr hinv_lt1)), R.sub_mul, R.one_mul, R.inv_mul_cancel hyne]
      have hnorm_diff : Y.norm y - 1 ≤ Y.norm (Y.sub x y) := by
        have h1 : Y.norm y ≤ Y.norm x + Y.norm (Y.sub y x) := by
          have heq : y = Y.add x (Y.sub y x) := by
            unfold NormedSpace.sub
            rw [Y.add_comm y (Y.neg x), ← Y.add_assoc, Y.add_neg_cancel, Y.zero_add]
          conv => lhs; rw [heq]
          exact Y.norm_add _ _
        rw [norm_sub_comm Y y x] at h1
        have h2 := R.le_trans h1 (R.add_le_add_right hx _)
        have h3 := R.add_le_add_right h2 (-1)
        have erhs : 1 + Y.norm (Y.sub x y) + -1 = Y.norm (Y.sub x y) := by
          rw [R.add_comm 1 _, R.add_assoc, R.add_neg_cancel, R.add_zero]
        rw [erhs] at h3; exact h3
      rw [hdist2] at htri
      rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul]
      exact R.le_trans htri (R.add_le_add_left hnorm_diff _)
  refine ⟨fun k => proj (d k), fun k => hproj_norm (d k), fun y hy ε hε => ?_⟩
  rcases hd y (ε * R.inv 2) (R.mul_pos hε (R.inv_pos R.zero_lt_two)) with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  have h1 := hproj_lip y (d k) hy
  have h2 := R.mul_lt_mul_of_pos_left hk R.zero_lt_two
  rw [R.mul_comm 2 (ε * _), R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.mul_one] at h2
  exact R.lt_of_le_of_lt h1 h2

-- Weak* topology on the dual unit ball B_Z = { F : DualFun Y | DualFun.norm F ≤ 1 }
section WStar

variable {Y : NormedSpace}

def WStarConv (ys : Nat → Y.carrier) (seq : Nat → DualFun Y) (F : DualFun Y) : Prop :=
  ∀ k : Nat, TendstoR (fun n => (seq n).toFun (ys k)) (F.toFun (ys k))

def WStarClosed (ys : Nat → Y.carrier) (A : DualFun Y → Prop) : Prop :=
  ∀ seq F, (∀ n, A (seq n)) → WStarConv ys seq F → A F

def WStarNbhd (ys : Nat → Y.carrier) (F₀ : DualFun Y) (N : Nat) (r : R) (F : DualFun Y) : Prop :=
  ∀ k : Nat, k < N → R.abs (F.toFun (ys k) - F₀.toFun (ys k)) < r

def WStarClosedNbhd (ys : Nat → Y.carrier) (F₀ : DualFun Y) (N : Nat) (r : R) (F : DualFun Y) : Prop :=
  ∀ k : Nat, k < N → R.abs (F.toFun (ys k) - F₀.toFun (ys k)) ≤ r

theorem wstar_norm_le_of_dense (ys : Nat → Y.carrier)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (F : DualFun Y) (M : R) (hM : ∀ k, R.abs (F.toFun (ys k)) ≤ M) :
    DualFun.norm F ≤ M := by
  apply DualFun.norm_le
  intro y hy
  exact R.le_of_not_lt fun hlt => by
    have hdiff : 0 < R.abs (F.toFun y) - M := R.sub_pos.mpr hlt
    have hden : 0 < DualFun.norm F + 1 :=
      R.lt_of_le_of_lt (DualFun.norm_nonneg F) (R.lt_add_one _)
    rcases hdense y hy ((R.abs (F.toFun y) - M) * R.inv (DualFun.norm F + 1))
        (R.mul_pos hdiff (R.inv_pos hden)) with ⟨k, hk⟩
    have htri : R.abs (F.toFun y) ≤ R.abs (F.toFun (ys k)) + R.abs (F.toFun (Y.sub y (ys k))) := by
      have heq : F.toFun y = F.toFun (ys k) + F.toFun (Y.sub y (ys k)) := by
        rw [F.map_sub, R.add_comm, R.sub_add_cancel]
      conv => lhs; rw [heq]
      exact R.abs_add _ _
    have h2 : R.abs (F.toFun (Y.sub y (ys k))) < R.abs (F.toFun y) - M := by
      have ha := DualFun.apply_le F (Y.sub y (ys k))
      have hb : DualFun.norm F * Y.norm (Y.sub y (ys k)) ≤ (DualFun.norm F + 1) * Y.norm (Y.sub y (ys k)) :=
        R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one _)) (Y.norm_nonneg _)
      have hc := R.mul_lt_mul_of_pos_left hk hden
      rw [R.mul_comm (DualFun.norm F + 1) (_ * _), R.mul_assoc,
          R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at hc
      exact R.lt_of_le_of_lt (R.le_trans ha hb) hc
    have h3 : R.abs (F.toFun (ys k)) + R.abs (F.toFun (Y.sub y (ys k))) < R.abs (F.toFun y) := by
      have := R.add_lt_add_of_le_of_lt_aux (hM k) h2
      rw [R.add_comm M _, R.sub_add_cancel] at this; exact this
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri h3)
  where
    R.add_lt_add_of_le_of_lt_aux {a b c d : R} (hab : a ≤ b) (hcd : c < d) : a + c < b + d :=
      R.lt_of_le_of_lt (R.add_le_add_right hab c) (R.add_lt_add_left hcd b)

theorem wstar_eq_of_dense (ys : Nat → Y.carrier)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    {F G : DualFun Y} (h : ∀ k, F.toFun (ys k) = G.toFun (ys k)) : F = G := by
  have hsub : DualFun.norm ((Dual Y).sub F G) ≤ 0 := by
    apply wstar_norm_le_of_dense ys hdense ((Dual Y).sub F G) 0
    intro k
    have heq : ((Dual Y).sub F G).toFun (ys k) = F.toFun (ys k) - G.toFun (ys k) := rfl
    rw [heq, h k, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact R.le_refl 0
  have h0 : DualFun.norm ((Dual Y).sub F G) = 0 := R.le_antisymm hsub (DualFun.norm_nonneg _)
  apply DualFun.ext; intro y
  have h1 := DualFun.apply_le ((Dual Y).sub F G) y
  rw [h0, R.zero_mul] at h1
  have h2 : F.toFun y - G.toFun y = 0 := abs_eq_zero_R (R.le_antisymm h1 (R.abs_nonneg _))
  have h3 := congrArg (· + G.toFun y) h2; rw [R.sub_add_cancel, R.zero_add] at h3; exact h3

/-- Norm-closed balls in Dual Y are weak*-closed! -/
theorem norm_ball_wstar_closed (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (F₀ : DualFun Y) (r : R) :
    WStarClosed ys (fun F => DualFun.norm ((Dual Y).sub F F₀) ≤ r) := by
  intro seq F hseq hconv
  apply wstar_norm_le_of_dense ys hdense ((Dual Y).sub F F₀) r
  intro k
  exact R.le_of_not_lt fun hlt => by
    let δ := R.abs (F.toFun (ys k) - F₀.toFun (ys k)) - r
    have hδ : 0 < δ := R.sub_pos.mpr hlt
    rcases hconv k δ hδ with ⟨N, hN⟩
    have hdiff := hN N (Nat.le_refl N)
    have hleN : R.abs ((seq N).toFun (ys k) - F₀.toFun (ys k)) ≤ r :=
      R.le_trans (DualFun.le_norm ((Dual Y).sub (seq N) F₀) (hys k)) (hseq N)
    have hdecomp := sub_decomp ((seq N).toFun (ys k)) (F₀.toFun (ys k)) (F.toFun (ys k))
    have htri : R.abs (F.toFun (ys k) - F₀.toFun (ys k)) ≤
        R.abs ((seq N).toFun (ys k) - F₀.toFun (ys k)) + R.abs ((seq N).toFun (ys k) - F.toFun (ys k)) := by
      rw [hdecomp]
      calc _ ≤ R.abs ((seq N).toFun (ys k) - F₀.toFun (ys k)) + R.abs (-((seq N).toFun (ys k) - F.toFun (ys k))) :=
            R.abs_add _ _
        _ = _ := by rw [R.abs_neg]
    have hlt2 : R.abs ((seq N).toFun (ys k) - F₀.toFun (ys k)) + R.abs ((seq N).toFun (ys k) - F.toFun (ys k)) <
        r + δ := R.lt_of_le_of_lt (R.add_le_add_right hleN _) (R.add_lt_add_left hdiff r)
    have hrδ : r + δ = R.abs (F.toFun (ys k) - F₀.toFun (ys k)) := by
      show r + (R.abs (F.toFun (ys k) - F₀.toFun (ys k)) - r) = _
      rw [R.add_comm, R.sub_add_cancel]
    rw [hrδ] at hlt2
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt2)

/-- Helper: strictly increasing Nat → Nat satisfies n ≤ φ n. -/
theorem strictMono_le (φ : Nat → Nat) (h : ∀ n, φ n < φ (n + 1)) (n : Nat) : n ≤ φ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => have := h k; omega

theorem strictMono_mono (φ : Nat → Nat) (h : ∀ n, φ n < φ (n + 1)) {m n : Nat} (hmn : m ≤ n) :
    φ m ≤ φ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (h _))

theorem tendstoR_subseq {a : Nat → R} {ℓ : R} (ha : TendstoR a ℓ)
    (φ : Nat → Nat) (hφ : ∀ n, φ n < φ (n + 1)) : TendstoR (fun n => a (φ n)) ℓ := by
  intro ε hε
  rcases ha ε hε with ⟨N, hN⟩
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (strictMono_le φ hφ n))⟩

/-- Sequential weak*-compactness of the closed unit ball of Dual Y (Cantor diagonalization). -/
theorem wstar_seq_compact (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (seq : Nat → DualFun Y) (hseq : ∀ n, DualFun.norm (seq n) ≤ 1) :
    ∃ (φ : Nat → Nat) (F : DualFun Y),
      (∀ n, φ n < φ (n + 1)) ∧ DualFun.norm F ≤ 1 ∧ WStarConv ys (fun n => seq (φ n)) F := by
  -- Step 1: Cantor diagonalization to get φ such that (seq (φ n)).toFun (ys k) converges for every k
  have hstep_sub : ∀ (k : Nat) (ψ : Nat → Nat),
      ∃ (τ : Nat → Nat) (ℓ : R), (∀ n, τ n < τ (n + 1)) ∧
        TendstoR (fun n => (seq (ψ (τ n))).toFun (ys k)) ℓ := by
    intro k ψ
    have hbd : ∀ n, (-1 : R) ≤ (seq (ψ n)).toFun (ys k) ∧ (seq (ψ n)).toFun (ys k) ≤ 1 := fun n => by
      have h1 : R.abs ((seq (ψ n)).toFun (ys k)) ≤ 1 :=
        R.le_trans (DualFun.le_norm (seq (ψ n)) (hys k)) (hseq (ψ n))
      exact R.abs_le_iff.mp h1
    have hLU : (-1 : R) ≤ 1 :=
      R.le_trans (by have := R.neg_le_neg (R.le_of_lt R.zero_lt_one); rw [R.neg_zero] at this; exact this)
        (R.le_of_lt R.zero_lt_one)
    rcases bolzano_weierstrass (fun n => (seq (ψ n)).toFun (ys k)) (-1) 1 hLU hbd with
      ⟨τ, ℓ, hτ, _, _, hconv⟩
    exact ⟨τ, ℓ, hτ, hconv⟩
  let subSeq : Nat → (Nat → Nat) :=
    Nat.rec (fun n => n) (fun k prev => fun n => prev (Classical.choose (hstep_sub k prev) n))
  have hsub_strict : ∀ k n, subSeq k n < subSeq k (n + 1) := by
    intro k
    induction k with
    | zero => intro n; exact Nat.lt_succ_self n
    | succ k ih =>
      intro n
      let τ := Classical.choose (hstep_sub k (subSeq k))
      have hτ : ∀ m, τ m < τ (m + 1) := (Classical.choose_spec (Classical.choose_spec (hstep_sub k (subSeq k)))).1
      have hlt : τ n < τ (n + 1) := hτ n
      -- strictly increasing composition
      have hle : τ n + 1 ≤ τ (n + 1) := hlt
      exact Nat.lt_of_lt_of_le (ih (τ n)) (strictMono_mono (subSeq k) ih hle)
  have hsub_conv : ∀ k, ∃ ℓ : R, TendstoR (fun n => (seq (subSeq (k + 1) n)).toFun (ys k)) ℓ := by
    intro k
    exact ⟨Classical.choose (Classical.choose_spec (hstep_sub k (subSeq k))),
      (Classical.choose_spec (Classical.choose_spec (hstep_sub k (subSeq k)))).2⟩
  -- Every subSeq (k + d) is a subsequence of subSeq k
  have hsub_embed : ∀ k d, ∃ ρ : Nat → Nat, (∀ n, ρ n < ρ (n + 1)) ∧ ∀ n, subSeq (k + d) n = subSeq k (ρ n) := by
    intro k d
    induction d with
    | zero => exact ⟨fun n => n, fun n => Nat.lt_succ_self n, fun _ => rfl⟩
    | succ d ih =>
      rcases ih with ⟨ρ, hρ, heq⟩
      let τ := Classical.choose (hstep_sub (k + d) (subSeq (k + d)))
      have hτ : ∀ m, τ m < τ (m + 1) :=
        (Classical.choose_spec (Classical.choose_spec (hstep_sub (k + d) (subSeq (k + d))))).1
      refine ⟨fun n => ρ (τ n), fun n => ?_, fun n => ?_⟩
      · exact Nat.lt_of_lt_of_le (hρ (τ n)) (strictMono_mono ρ hρ (hτ n))
      · show subSeq (k + d) (τ n) = subSeq k (ρ (τ n))
        exact heq (τ n)
  -- Diagonal φ n = subSeq (n + 1) n
  let φ : Nat → Nat := fun n => subSeq (n + 1) n
  have hφ_strict : ∀ n, φ n < φ (n + 1) := fun n => by
    show subSeq (n + 1) n < subSeq (n + 2) (n + 1)
    let τ := Classical.choose (hstep_sub (n + 1) (subSeq (n + 1)))
    have hτ : ∀ m, τ m < τ (m + 1) :=
      (Classical.choose_spec (Classical.choose_spec (hstep_sub (n + 1) (subSeq (n + 1))))).1
    have hle : n + 1 ≤ τ (n + 1) := strictMono_le τ hτ (n + 1)
    show subSeq (n + 1) n < subSeq (n + 1) (τ (n + 1))
    exact Nat.lt_of_lt_of_le (hsub_strict (n + 1) n) (strictMono_mono (subSeq (n + 1)) (hsub_strict (n + 1)) hle)
  have hφ_conv_ys : ∀ k, ∃ ℓ : R, TendstoR (fun n => (seq (φ n)).toFun (ys k)) ℓ := by
    intro k
    rcases hsub_conv k with ⟨ℓ, hℓ⟩
    refine ⟨ℓ, fun ε hε => ?_⟩
    rcases hℓ ε hε with ⟨N, hN⟩
    refine ⟨Nat.max N k, fun n hn => ?_⟩
    have hkn : k ≤ n := Nat.le_trans (Nat.le_max_right N k) hn
    rcases hsub_embed (k + 1) (n - k) with ⟨ρ, hρ, heq⟩
    have hidx : (k + 1) + (n - k) = n + 1 := by omega
    have hφn : φ n = subSeq (k + 1) (ρ n) := by
      show subSeq (n + 1) n = subSeq (k + 1) (ρ n)
      rw [← hidx]; exact heq n
    dsimp only
    rw [hφn]
    exact hN (ρ n) (Nat.le_trans (Nat.le_trans (Nat.le_max_left N k) hn) (strictMono_le ρ hρ n))
  -- Step 2: For ANY y ∈ Y, (seq (φ n)).toFun y is Cauchy in R!
  have hφ_cauchy_all : ∀ y : Y.carrier, CauchyR (fun n => (seq (φ n)).toFun y) := by
    intro y ε hε
    by_cases hy0 : Y.norm y = 0
    · have hyz : y = Y.zero := (Y.norm_eq_zero y).mp hy0
      refine ⟨0, fun m n _ _ => ?_⟩
      dsimp only
      rw [hyz, (seq (φ m)).map_zero, (seq (φ n)).map_zero, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]
      exact hε
    · have hypos : 0 < Y.norm y := R.lt_iff_le_and_ne.mpr ⟨Y.norm_nonneg y, fun h => hy0 h.symm⟩
      let u := Y.smul (R.inv (Y.norm y)) y
      have hu_norm : Y.norm u ≤ 1 := by
        show Y.norm (Y.smul (R.inv (Y.norm y)) y) ≤ 1
        rw [Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hypos)), R.inv_mul_cancel hy0]; exact R.le_refl 1
      have h4pos : (0 : R) < 2 * 2 := R.mul_pos R.zero_lt_two R.zero_lt_two
      let δ := ε * R.inv (2 * 2 * Y.norm y)
      have hδpos : 0 < δ := R.mul_pos hε (R.inv_pos (R.mul_pos h4pos hypos))
      rcases hdense u hu_norm δ hδpos with ⟨k, hk⟩
      rcases hφ_conv_ys k with ⟨ℓk, hℓk⟩
      rcases hℓk δ hδpos with ⟨N, hN⟩
      refine ⟨N, fun m n hm hn => ?_⟩
      have hscale : (seq (φ m)).toFun y - (seq (φ n)).toFun y =
          Y.norm y * ((seq (φ m)).toFun u - (seq (φ n)).toFun u) := by
        have hmu : (seq (φ m)).toFun u = R.inv (Y.norm y) * (seq (φ m)).toFun y := (seq (φ m)).map_smul _ _
        have hnu : (seq (φ n)).toFun u = R.inv (Y.norm y) * (seq (φ n)).toFun y := (seq (φ n)).map_smul _ _
        rw [hmu, hnu, R.mul_sub, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv_cancel hy0, R.one_mul, R.one_mul]
      rw [hscale, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hypos)]
      -- |(seq m)(u) - (seq n)(u)| ≤ |(seq m)(u - ys k)| + |(seq m)(ys k) - ℓk| + |(seq n)(ys k) - ℓk| + |(seq n)(u - ys k)| < 4δ
      have hm_diff : R.abs ((seq (φ m)).toFun u - (seq (φ m)).toFun (ys k)) < δ := by
        rw [← (seq (φ m)).map_sub]
        have h1 := DualFun.apply_le (seq (φ m)) (Y.sub u (ys k))
        have h2 := R.mul_le_mul_of_nonneg_right (hseq (φ m)) (Y.norm_nonneg (Y.sub u (ys k)))
        rw [R.one_mul] at h2
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) hk
      have hn_diff : R.abs ((seq (φ n)).toFun u - (seq (φ n)).toFun (ys k)) < δ := by
        rw [← (seq (φ n)).map_sub]
        have h1 := DualFun.apply_le (seq (φ n)) (Y.sub u (ys k))
        have h2 := R.mul_le_mul_of_nonneg_right (hseq (φ n)) (Y.norm_nonneg (Y.sub u (ys k)))
        rw [R.one_mul] at h2
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) hk
      have hmk := hN m hm
      have hnk := hN n hn
      have hdecomp : (seq (φ m)).toFun u - (seq (φ n)).toFun u =
          (((seq (φ m)).toFun u - (seq (φ m)).toFun (ys k)) + ((seq (φ m)).toFun (ys k) - ℓk)) +
          (-((seq (φ n)).toFun (ys k) - ℓk) + -((seq (φ n)).toFun u - (seq (φ n)).toFun (ys k))) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]
        have c1 : (seq (φ m)).toFun u + -((seq (φ m)).toFun (ys k)) + ((seq (φ m)).toFun (ys k) + -ℓk) =
            (seq (φ m)).toFun u + -ℓk := by
          rw [R.add_assoc ((seq (φ m)).toFun u), ← R.add_assoc (-((seq (φ m)).toFun (ys k))),
              R.neg_add_cancel, R.zero_add]
        have c2 : (-((seq (φ n)).toFun (ys k)) + ℓk) + (-((seq (φ n)).toFun u) + (seq (φ n)).toFun (ys k)) =
            ℓk + -((seq (φ n)).toFun u) := by
          rw [R.add_comm (-((seq (φ n)).toFun (ys k))) ℓk, R.add_assoc ℓk,
              R.add_comm (-((seq (φ n)).toFun u)), ← R.add_assoc (-((seq (φ n)).toFun (ys k))),
              R.neg_add_cancel, R.zero_add]
        rw [c1, c2, R.add_assoc ((seq (φ m)).toFun u), ← R.add_assoc (-ℓk) ℓk, R.neg_add_cancel, R.zero_add]
      have htri : R.abs ((seq (φ m)).toFun u - (seq (φ n)).toFun u) < (δ + δ) + (δ + δ) := by
        rw [hdecomp]
        have t1 := R.abs_add
          (((seq (φ m)).toFun u - (seq (φ m)).toFun (ys k)) + ((seq (φ m)).toFun (ys k) - ℓk))
          (-((seq (φ n)).toFun (ys k) - ℓk) + -((seq (φ n)).toFun u - (seq (φ n)).toFun (ys k)))
        have t2 := R.abs_add ((seq (φ m)).toFun u - (seq (φ m)).toFun (ys k)) ((seq (φ m)).toFun (ys k) - ℓk)
        have t3 := R.abs_add (-((seq (φ n)).toFun (ys k) - ℓk)) (-((seq (φ n)).toFun u - (seq (φ n)).toFun (ys k)))
        rw [R.abs_neg, R.abs_neg] at t3
        exact R.lt_of_le_of_lt (R.le_trans t1 (R.add_le_add t2 t3))
          (R.add_lt_add (R.add_lt_add hm_diff hmk) (R.add_lt_add hnk hn_diff))
      have h4δ : Y.norm y * ((δ + δ) + (δ + δ)) = ε := by
        rw [add_self_eq_two_mul δ, add_self_eq_two_mul (2 * δ), ← R.mul_assoc 2 2 δ]
        change Y.norm y * (2 * 2 * (ε * R.inv (2 * 2 * Y.norm y))) = ε
        rw [← R.mul_assoc, R.mul_comm (Y.norm y) (2 * 2), R.mul_comm (2 * 2 * Y.norm y) (ε * _),
            R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp (R.mul_pos h4pos hypos)).2.symm, R.mul_one]
      rw [← h4δ]
      exact R.mul_lt_mul_of_pos_left htri hypos
  -- Step 3: Define F(y) = lim (seq (φ n))(y) and verify DualFun Y properties
  let fFun : Y.carrier → R := fun y => Classical.choose (cauchyR_converges (hφ_cauchy_all y))
  have hf_conv : ∀ y, TendstoR (fun n => (seq (φ n)).toFun y) (fFun y) :=
    fun y => Classical.choose_spec (cauchyR_converges (hφ_cauchy_all y))
  have hf_add : ∀ y₁ y₂, fFun (Y.add y₁ y₂) = fFun y₁ + fFun y₂ := fun y₁ y₂ => by
    apply tendstoR_unique (hf_conv (Y.add y₁ y₂))
    intro ε hε
    let δ := ε * R.inv 2
    have hδ : 0 < δ := R.mul_pos hε (R.inv_pos R.zero_lt_two)
    rcases hf_conv y₁ δ hδ with ⟨N₁, hN₁⟩
    rcases hf_conv y₂ δ hδ with ⟨N₂, hN₂⟩
    refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
    dsimp only
    have hadd_n : (seq (φ n)).toFun (Y.add y₁ y₂) = (seq (φ n)).toFun y₁ + (seq (φ n)).toFun y₂ :=
      (seq (φ n)).map_add y₁ y₂
    rw [hadd_n]
    have hdecomp : (seq (φ n)).toFun y₁ + (seq (φ n)).toFun y₂ - (fFun y₁ + fFun y₂) =
        ((seq (φ n)).toFun y₁ - fFun y₁) + ((seq (φ n)).toFun y₂ - fFun y₂) := by
      simp only [R.sub_def, R.neg_add]
      rw [R.add_assoc ((seq (φ n)).toFun y₁), ← R.add_assoc ((seq (φ n)).toFun y₂) (-(fFun y₁)),
          R.add_comm ((seq (φ n)).toFun y₂) (-(fFun y₁)), R.add_assoc (-(fFun y₁)), ← R.add_assoc]
    rw [hdecomp]
    have hlt := R.add_lt_add (hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn))
                             (hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn))
    rw [half_add_half] at hlt
    exact R.lt_of_le_of_lt (R.abs_add _ _) hlt
  have hf_smul : ∀ a y, fFun (Y.smul a y) = a * fFun y := fun a y => by
    apply tendstoR_unique (hf_conv (Y.smul a y))
    intro ε hε
    have hden : 0 < R.abs a + 1 := R.lt_of_le_of_lt (R.abs_nonneg a) (R.lt_add_one _)
    rcases hf_conv y (ε * R.inv (R.abs a + 1)) (R.mul_pos hε (R.inv_pos hden)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    dsimp only
    have hsm_n : (seq (φ n)).toFun (Y.smul a y) = a * (seq (φ n)).toFun y := (seq (φ n)).map_smul a y
    rw [hsm_n, ← R.mul_sub, R.abs_mul]
    have h1 := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one (R.abs a)))
      (R.abs_nonneg ((seq (φ n)).toFun y - fFun y))
    have h2 := R.mul_lt_mul_of_pos_left (hN n hn) hden
    rw [R.mul_comm (R.abs a + 1) (ε * _), R.mul_assoc,
        R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at h2
    exact R.lt_of_le_of_lt h1 h2
  have hf_le : ∀ y, R.abs (fFun y) ≤ Y.norm y := fun y => by
    exact R.le_of_not_lt fun hlt => by
      let δ := R.abs (fFun y) - Y.norm y
      have hδ : 0 < δ := R.sub_pos.mpr hlt
      rcases hf_conv y δ hδ with ⟨N, hN⟩
      have h1 := hN N (Nat.le_refl N)
      have h2 : R.abs ((seq (φ N)).toFun y) ≤ Y.norm y := by
        have ha := DualFun.apply_le (seq (φ N)) y
        have hb := R.mul_le_mul_of_nonneg_right (hseq (φ N)) (Y.norm_nonneg y)
        rw [R.one_mul] at hb; exact R.le_trans ha hb
      have hdecomp : fFun y = (seq (φ N)).toFun y + -((seq (φ N)).toFun y - fFun y) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]
        rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have htri : R.abs (fFun y) ≤ R.abs ((seq (φ N)).toFun y) + R.abs ((seq (φ N)).toFun y - fFun y) := by
        calc R.abs (fFun y)
            = R.abs ((seq (φ N)).toFun y + -((seq (φ N)).toFun y - fFun y)) := congrArg R.abs hdecomp
          _ ≤ R.abs ((seq (φ N)).toFun y) + R.abs (-((seq (φ N)).toFun y - fFun y)) := R.abs_add _ _
          _ = R.abs ((seq (φ N)).toFun y) + R.abs ((seq (φ N)).toFun y - fFun y) := by rw [R.abs_neg]
      have hlt2 : R.abs ((seq (φ N)).toFun y) + R.abs ((seq (φ N)).toFun y - fFun y) < Y.norm y + δ :=
        R.lt_of_le_of_lt (R.add_le_add_right h2 _) (R.add_lt_add_left h1 _)
      have hsum : Y.norm y + δ = R.abs (fFun y) := by
        show Y.norm y + (R.abs (fFun y) - Y.norm y) = _; rw [R.add_comm, R.sub_add_cancel]
      rw [hsum] at hlt2
      exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt2)
  let F : DualFun Y :=
    { toFun := fFun
      map_add := hf_add
      map_smul := hf_smul
      bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun y => by rw [R.one_mul]; exact hf_le y⟩ }
  refine ⟨φ, F, hφ_strict, ?_, fun k => hf_conv (ys k)⟩
  apply DualFun.norm_le; intro y hy
  exact R.le_trans (hf_le y) hy

/-- Baire Category Theorem for any nonempty weak*-closed subset E of B_{Y*}. -/
theorem baire_wstar (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (E : DualFun Y → Prop) (hE_sub : ∀ F, E F → DualFun.norm F ≤ 1)
    (hE_ne : ∃ F, E F) (hE_cl : WStarClosed ys E)
    (P : Nat → DualFun Y → Prop) (hP_cl : ∀ m, WStarClosed ys (P m))
    (hcover : ∀ F, E F → ∃ m, P m F) :
    ∃ (m : Nat) (F₀ : DualFun Y) (N : Nat) (r : R),
      E F₀ ∧ 0 < r ∧ ∀ F, E F → WStarNbhd ys F₀ N r F → P m F := by
  exact Classical.byContradiction fun hno => by
    -- Negate conclusion: for every m, F₀ ∈ E, N, r > 0, there is F ∈ E ∩ WStarNbhd F₀ N r with ¬ P m F
    have hstep : ∀ (m : Nat) (F₀ : DualFun Y) (N : Nat) (r : R),
        E F₀ → 0 < r →
        ∃ (F₁ : DualFun Y) (N₁ : Nat) (r₁ : R),
          E F₁ ∧ 0 < r₁ ∧ N ≤ N₁ ∧
          (∀ F, WStarClosedNbhd ys F₁ N₁ r₁ F → WStarNbhd ys F₀ N r F) ∧
          (∀ F, E F → WStarClosedNbhd ys F₁ N₁ r₁ F → ¬ P m F) := by
      intro m F₀ N r hF₀ hr
      have ⟨G, hEG, hGnb, hnPG⟩ : ∃ G, E G ∧ WStarNbhd ys F₀ N r G ∧ ¬ P m G :=
        Classical.byContradiction fun hno2 =>
          hno ⟨m, F₀, N, r, hF₀, hr, fun F hEF hFnb =>
            Classical.byContradiction fun hnPF => hno2 ⟨F, hEF, hFnb, hnPF⟩⟩
      -- Since P m is weak*-closed and ¬ P m G, there exist M and s > 0 such that WStarClosedNbhd G M s ∩ P m = ∅
      have ⟨M, s, hs_pos, hdisj⟩ :
          ∃ (M : Nat) (s : R), 0 < s ∧ ∀ F, P m F → ¬ WStarClosedNbhd ys G M s F := by
        exact Classical.byContradiction fun hno3 => by
          have hall : ∀ n : Nat, ∃ F, P m F ∧ WStarClosedNbhd ys G n (halfPow n) F := fun n =>
            Classical.byContradiction fun hno4 =>
              hno3 ⟨n, halfPow n, halfPow_pos n, fun F hPF hnb => hno4 ⟨F, hPF, hnb⟩⟩
          let seq : Nat → DualFun Y := fun n => Classical.choose (hall n)
          have hseqP : ∀ n, P m (seq n) := fun n => (Classical.choose_spec (hall n)).1
          have hseqnb : ∀ n, WStarClosedNbhd ys G n (halfPow n) (seq n) :=
            fun n => (Classical.choose_spec (hall n)).2
          have hconv : WStarConv ys seq G := fun k ε hε => by
            rcases exists_halfPow_lt hε with ⟨K, hK⟩
            refine ⟨Nat.max K (k + 1), fun n hn => ?_⟩
            have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_max_right K (k + 1)) hn)
            have hle := hseqnb n k hkn
            have hhp : halfPow n ≤ halfPow K := halfPow_anti (Nat.le_trans (Nat.le_max_left K (k + 1)) hn)
            exact R.lt_of_le_of_lt (R.le_trans hle hhp) hK
          exact hnPG (hP_cl m seq G hseqP hconv)
      -- Also shrink r₁ so WStarClosedNbhd G N₁ r₁ ⊆ WStarNbhd F₀ N r
      have ⟨η, hη_pos, hη_le⟩ : ∃ η : R, 0 < η ∧ ∀ k, k < N → R.abs (G.toFun (ys k) - F₀.toFun (ys k)) + η < r := by
        induction N with
        | zero => exact ⟨r, hr, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
        | succ N' ih =>
          rcases ih (fun k hk => hGnb k (Nat.lt_succ_of_lt hk)) with ⟨η', hη'_pos, hη'_le⟩
          have hlast := hGnb N' (Nat.lt_succ_self N')
          let gap := (r - R.abs (G.toFun (ys N') - F₀.toFun (ys N'))) * R.inv 2
          have hgap_pos : 0 < gap := R.mul_pos (R.sub_pos.mpr hlast) (R.inv_pos R.zero_lt_two)
          refine ⟨R.min η' gap, ?_, fun k hk => ?_⟩
          · unfold R.min; by_cases hc : η' ≤ gap <;> simp [hc, hη'_pos, hgap_pos]
          · by_cases hlt : k < N'
            · exact R.lt_of_le_of_lt (R.add_le_add_left (R.min_le_left _ _) _) (hη'_le k hlt)
            · have hk_eq : k = N' := by omega
              rw [hk_eq]
              have h1 : R.abs (G.toFun (ys N') - F₀.toFun (ys N')) + R.min η' gap ≤
                  R.abs (G.toFun (ys N') - F₀.toFun (ys N')) + gap :=
                R.add_le_add_left (R.min_le_right _ _) _
              have h2 : gap < r - R.abs (G.toFun (ys N') - F₀.toFun (ys N')) := by
                have h2g : gap + gap = r - R.abs (G.toFun (ys N') - F₀.toFun (ys N')) := half_add_half _
                rw [← h2g]; have := R.add_lt_add_left hgap_pos gap; rw [R.add_zero] at this; exact this
              have h3 := R.add_lt_add_left h2 (R.abs (G.toFun (ys N') - F₀.toFun (ys N')))
              rw [R.add_comm (R.abs _) (r - _), R.sub_add_cancel] at h3
              exact R.lt_of_le_of_lt h1 h3
      let N₁ := Nat.max N M
      let r₁ := R.min η s
      have hr₁_pos : 0 < r₁ := by
        show 0 < R.min η s
        unfold R.min; by_cases hc : η ≤ s <;> simp [hc, hη_pos, hs_pos]
      refine ⟨G, N₁, r₁, hEG, hr₁_pos, Nat.le_max_left N M, ?_, ?_⟩
      · intro F hFnb k hk
        have h1 := hFnb k (Nat.lt_of_lt_of_le hk (Nat.le_max_left N M))
        have hdecomp : F.toFun (ys k) - F₀.toFun (ys k) =
            (F.toFun (ys k) - G.toFun (ys k)) + (G.toFun (ys k) - F₀.toFun (ys k)) := by
          simp only [R.sub_def]
          rw [R.add_assoc (F.toFun (ys k)), ← R.add_assoc (-(G.toFun (ys k))), R.neg_add_cancel, R.zero_add]
        rw [hdecomp]
        have htri := R.abs_add (F.toFun (ys k) - G.toFun (ys k)) (G.toFun (ys k) - F₀.toFun (ys k))
        have hle2 := R.le_trans h1 (R.min_le_left η s)
        have h3 := R.add_le_add_right hle2 (R.abs (G.toFun (ys k) - F₀.toFun (ys k)))
        rw [R.add_comm η _] at h3
        exact R.lt_of_le_of_lt (R.le_trans htri h3) (hη_le k hk)
      · intro F _ hFnb hPF
        apply hdisj F hPF
        intro k hk
        exact R.le_trans (hFnb k (Nat.lt_of_lt_of_le hk (Nat.le_max_right N M))) (R.min_le_right η s)
    -- Build nested chain (F_m, N_m, r_m)
    rcases hE_ne with ⟨F_init, hF_init⟩
    let State := { t : DualFun Y × Nat × R // E t.1 ∧ 0 < t.2.2 }
    let s0 : State := ⟨(F_init, 0, 1), hF_init, R.zero_lt_one⟩
    let nextState (m : Nat) (st : State) : State :=
      let ex := hstep m st.1.1 st.1.2.1 st.1.2.2 st.2.1 st.2.2
      let F₁ := Classical.choose ex
      let N₁ := Classical.choose (Classical.choose_spec ex)
      let r₁ := Classical.choose (Classical.choose_spec (Classical.choose_spec ex))
      let spec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec ex))
      ⟨(F₁, N₁, r₁), spec.1, spec.2.1⟩
    let chain : Nat → State := Nat.rec s0 nextState
    have hchain_nest : ∀ m F,
        WStarClosedNbhd ys (chain (m + 1)).1.1 (chain (m + 1)).1.2.1 (chain (m + 1)).1.2.2 F →
        WStarClosedNbhd ys (chain m).1.1 (chain m).1.2.1 (chain m).1.2.2 F := by
      intro m F hF k hk
      have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (hstep m (chain m).1.1 (chain m).1.2.1 (chain m).1.2.2 (chain m).2.1 (chain m).2.2)))
      exact R.le_of_lt (hspec.2.2.2.1 F hF k hk)
    have hchain_in_d : ∀ d m,
        WStarClosedNbhd ys (chain m).1.1 (chain m).1.2.1 (chain m).1.2.2 (chain (m + d)).1.1 := by
      intro d
      induction d with
      | zero =>
        intro m k _
        rw [Nat.add_zero, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact R.le_of_lt (chain m).2.2
      | succ d ih =>
        intro m
        have h1 := ih (m + 1)
        have hidx : m + 1 + d = m + (d + 1) := by omega
        rw [hidx] at h1
        exact hchain_nest m (chain (m + (d + 1))).1.1 h1
    have hchain_in : ∀ m n, m ≤ n →
        WStarClosedNbhd ys (chain m).1.1 (chain m).1.2.1 (chain m).1.2.2 (chain n).1.1 := by
      intro m n hmn
      have h1 := hchain_in_d (n - m) m
      have hidx : m + (n - m) = n := by omega
      rw [hidx] at h1; exact h1
    -- Extract a weak*-convergent subsequence of chain
    rcases wstar_seq_compact ys hys hdense (fun n => (chain n).1.1)
        (fun n => hE_sub _ (chain n).2.1) with ⟨φ, Fstar, hφ_strict, _, hφ_conv⟩
    have hEFstar : E Fstar := hE_cl (fun n => (chain (φ n)).1.1) Fstar (fun n => (chain (φ n)).2.1) hφ_conv
    rcases hcover Fstar hEFstar with ⟨m, hm⟩
    -- Show Fstar ∈ WStarClosedNbhd (chain (m + 1))
    have hFstar_in : WStarClosedNbhd ys (chain (m + 1)).1.1 (chain (m + 1)).1.2.1 (chain (m + 1)).1.2.2 Fstar := by
      intro k hk
      exact R.le_of_not_lt fun hlt => by
        let δ := R.abs (Fstar.toFun (ys k) - (chain (m + 1)).1.1.toFun (ys k)) - (chain (m + 1)).1.2.2
        have hδ : 0 < δ := R.sub_pos.mpr hlt
        rcases hφ_conv k δ hδ with ⟨N, hN⟩
        let idx := Nat.max N (m + 1)
        have h1 := hN idx (Nat.le_max_left N (m + 1))
        have hφge : m + 1 ≤ φ idx := Nat.le_trans (Nat.le_max_right N (m + 1)) (strictMono_le φ hφ_strict idx)
        have h2 := hchain_in (m + 1) (φ idx) hφge k hk
        have hdecomp := sub_decomp ((chain (φ idx)).1.1.toFun (ys k)) ((chain (m + 1)).1.1.toFun (ys k)) (Fstar.toFun (ys k))
        have htri : R.abs (Fstar.toFun (ys k) - (chain (m + 1)).1.1.toFun (ys k)) ≤
            R.abs ((chain (φ idx)).1.1.toFun (ys k) - (chain (m + 1)).1.1.toFun (ys k)) +
            R.abs ((chain (φ idx)).1.1.toFun (ys k) - Fstar.toFun (ys k)) := by
          rw [hdecomp]
          calc _ ≤ R.abs _ + R.abs (-((chain (φ idx)).1.1.toFun (ys k) - Fstar.toFun (ys k))) := R.abs_add _ _
            _ = _ := by rw [R.abs_neg]
        have hlt2 : R.abs ((chain (φ idx)).1.1.toFun (ys k) - (chain (m + 1)).1.1.toFun (ys k)) +
            R.abs ((chain (φ idx)).1.1.toFun (ys k) - Fstar.toFun (ys k)) <
            (chain (m + 1)).1.2.2 + δ :=
          R.lt_of_le_of_lt (R.add_le_add_right h2 _) (R.add_lt_add_left h1 _)
        have hsum : (chain (m + 1)).1.2.2 + δ = R.abs (Fstar.toFun (ys k) - (chain (m + 1)).1.1.toFun (ys k)) := by
          show (chain (m + 1)).1.2.2 + (R.abs _ - (chain (m + 1)).1.2.2) = _
          rw [R.add_comm, R.sub_add_cancel]
        rw [hsum] at hlt2
        exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt2)
    have hspec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (hstep m (chain m).1.1 (chain m).1.2.1 (chain m).1.2.2 (chain m).2.1 (chain m).2.2)))
    exact hspec.2.2.2.2 Fstar hEFstar hFstar_in hm

-- Finite sum helpers for R and NormedSpace
theorem finSum_R_nonneg {n : Nat} {f : Fin n → R} (h : ∀ i, 0 ≤ f i) :
    0 ≤ R.finSum 0 (· + ·) f := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    show 0 ≤ R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    have := R.add_le_add (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)
    rw [R.add_zero] at this; exact this

theorem finSum_R_add {n : Nat} (f g : Fin n → R) :
    R.finSum 0 (· + ·) (fun i => f i + g i) = R.finSum 0 (· + ·) f + R.finSum 0 (· + ·) g := by
  induction n with
  | zero => exact (R.add_zero 0).symm
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc + g i.castSucc) +
         (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩) =
         (R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) +
         (R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    calc (R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc)) +
         (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩)
        = R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) +
          (R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc) + (f ⟨k, Nat.lt_succ_self k⟩ + g ⟨k, Nat.lt_succ_self k⟩)) :=
          R.add_assoc _ _ _
      _ = R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) +
          (f ⟨k, Nat.lt_succ_self k⟩ + (R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩)) := by
          congr 1; rw [← R.add_assoc, R.add_comm _ (f ⟨k, Nat.lt_succ_self k⟩), R.add_assoc]
      _ = _ := (R.add_assoc _ _ _).symm

theorem finSum_R_mul_left {n : Nat} (c : R) (f : Fin n → R) :
    R.finSum 0 (· + ·) (fun i => c * f i) = c * R.finSum 0 (· + ·) f := by
  induction n with
  | zero => exact (R.mul_zero c).symm
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun i : Fin k => c * f i.castSucc) + c * f ⟨k, Nat.lt_succ_self k⟩ =
         c * (R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩)
    rw [ih (fun i => f i.castSucc), R.left_distrib]

theorem finSum_R_le {n : Nat} {f g : Fin n → R} (h : ∀ i, f i ≤ g i) :
    R.finSum 0 (· + ·) f ≤ R.finSum 0 (· + ·) g := by
  induction n with
  | zero => exact R.le_refl 0
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩ ≤
         R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩
    exact R.add_le_add (ih (fun i => h i.castSucc)) (h ⟨k, Nat.lt_succ_self k⟩)

theorem finSum_R_single_le {n : Nat} {f : Fin n → R} (hnn : ∀ i, 0 ≤ f i) (j : Fin n) :
    f j ≤ R.finSum 0 (· + ·) f := by
  induction n with
  | zero => exact absurd j.isLt (Nat.not_lt_zero _)
  | succ k ih =>
    show f j ≤ R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩
    by_cases hlt : j.val < k
    · have h1 := ih (fun i => hnn i.castSucc) ⟨j.val, hlt⟩
      have h2 := R.add_le_add h1 (hnn ⟨k, Nat.lt_succ_self k⟩)
      rw [R.add_zero] at h2; exact h2
    · have hj : j = ⟨k, Nat.lt_succ_self k⟩ := by
        apply Fin.ext; show j.val = k; have := j.isLt; omega
      rw [hj]
      have h1 := finSum_R_nonneg (fun i : Fin k => hnn i.castSucc)
      have h2 := R.add_le_add h1 (R.le_refl (f ⟨k, Nat.lt_succ_self k⟩))
      rw [R.zero_add] at h2; exact h2

theorem finSum_R_sub {n : Nat} (f g : Fin n → R) :
    R.finSum 0 (· + ·) f - R.finSum 0 (· + ·) g = R.finSum 0 (· + ·) (fun i => f i - g i) := by
  induction n with
  | zero => exact R.sub_self 0
  | succ k ih =>
    show (R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) -
         (R.finSum 0 (· + ·) (fun i : Fin k => g i.castSucc) + g ⟨k, Nat.lt_succ_self k⟩) =
         R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc - g i.castSucc) +
         (f ⟨k, Nat.lt_succ_self k⟩ - g ⟨k, Nat.lt_succ_self k⟩)
    rw [← ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    simp only [R.sub_def, R.neg_add]
    rw [R.add_assoc (R.finSum 0 (· + ·) _), ← R.add_assoc (f ⟨k, Nat.lt_succ_self k⟩),
        R.add_comm (f ⟨k, Nat.lt_succ_self k⟩) (-(R.finSum 0 (· + ·) _)),
        R.add_assoc (-(R.finSum 0 (· + ·) _)), ← R.add_assoc]

theorem finSum_R_abs_le {n : Nat} (f : Fin n → R) :
    R.abs (R.finSum 0 (· + ·) f) ≤ R.finSum 0 (· + ·) (fun i => R.abs (f i)) := by
  induction n with
  | zero => show R.abs 0 ≤ 0; rw [R.abs_of_nonneg (R.le_refl 0)]; exact R.le_refl 0
  | succ k ih =>
    show R.abs (R.finSum 0 (· + ·) (fun i : Fin k => f i.castSucc) + f ⟨k, Nat.lt_succ_self k⟩) ≤
         R.finSum 0 (· + ·) (fun i : Fin k => R.abs (f i.castSucc)) + R.abs (f ⟨k, Nat.lt_succ_self k⟩)
    exact R.le_trans (R.abs_add _ _) (R.add_le_add_right (ih (fun i => f i.castSucc)) _)

theorem finSum_R_const (n : Nat) (c : R) :
    R.finSum 0 (· + ·) (fun _ : Fin n => c) = R.ofNat n * c := by
  induction n with
  | zero => show (0 : R) = 0 * c; rw [R.zero_mul]
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun _ : Fin k => c) + c = R.ofNat (k + 1) * c
    rw [ih, ofNat_succ_eq, R.right_distrib, R.one_mul]

theorem dualFun_finSum (F : DualFun Y) {n : Nat} (g : Fin n → Y.carrier) :
    F.toFun (R.finSum Y.zero Y.add g) = R.finSum 0 (· + ·) (fun i => F.toFun (g i)) := by
  induction n with
  | zero => exact F.map_zero
  | succ k ih =>
    show F.toFun (Y.add (R.finSum Y.zero Y.add (fun i : Fin k => g i.castSucc)) (g ⟨k, Nat.lt_succ_self k⟩)) =
         R.finSum 0 (· + ·) (fun i : Fin k => F.toFun (g i.castSucc)) + F.toFun (g ⟨k, Nat.lt_succ_self k⟩)
    rw [F.map_add, ih (fun i => g i.castSucc)]

def ConvexDual (K : DualFun Y → Prop) : Prop :=
  ∀ F G, K F → K G → ∀ t : R, 0 ≤ t → t ≤ 1 →
    K (DualFun.add (DualFun.smul (1 - t) F) (DualFun.smul t G))

/-- Finite-dimensional Euclidean separation in (B_{Y*}, w*):
    If K₁ ⊆ B_{Y*} is nonempty weak*-closed convex and e ∈ B_{Y*} \ K₁,
    then ∃ y ∈ Y, α ∈ R such that ∀ F ∈ K₁, F(y) ≤ α < e(y). -/
theorem wstar_separate (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (K₁ : DualFun Y → Prop) (hK_sub : ∀ F, K₁ F → DualFun.norm F ≤ 1)
    (hK_ne : ∃ F, K₁ F) (hK_cl : WStarClosed ys K₁) (hK_conv : ConvexDual K₁)
    (e : DualFun Y) (hne : ¬ K₁ e) :
    ∃ (y : Y.carrier) (α : R), (∀ F, K₁ F → F.toFun y ≤ α) ∧ α < e.toFun y := by
  -- Step 1: Since K₁ is weak*-closed and ¬ K₁ e, ∃ N, η > 0 separating e from K₁ on ys 0..N-1
  have ⟨N, η, hη_pos, hsep_N⟩ :
      ∃ (N : Nat) (η : R), 0 < η ∧ ∀ F, K₁ F → ∃ k : Fin N, η ≤ R.abs (F.toFun (ys k.val) - e.toFun (ys k.val)) := by
    exact Classical.byContradiction fun hno => by
      have hall : ∀ n : Nat, ∃ F, K₁ F ∧ ∀ k : Fin n, R.abs (F.toFun (ys k.val) - e.toFun (ys k.val)) < halfPow n :=
        fun n => Classical.byContradiction fun hno2 =>
          hno ⟨n, halfPow n, halfPow_pos n, fun F hKF =>
            Classical.byContradiction fun hno3 =>
              hno2 ⟨F, hKF, fun k => R.lt_of_not_le fun hge => hno3 ⟨k, hge⟩⟩⟩
      let seq : Nat → DualFun Y := fun n => Classical.choose (hall n)
      have hseqK : ∀ n, K₁ (seq n) := fun n => (Classical.choose_spec (hall n)).1
      have hseqlt : ∀ n (k : Fin n), R.abs ((seq n).toFun (ys k.val) - e.toFun (ys k.val)) < halfPow n :=
        fun n => (Classical.choose_spec (hall n)).2
      have hconv : WStarConv ys seq e := fun k ε hε => by
        rcases exists_halfPow_lt hε with ⟨M, hM⟩
        refine ⟨Nat.max M (k + 1), fun n hn => ?_⟩
        have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_max_right M (k + 1)) hn)
        have hle := hseqlt n ⟨k, hkn⟩
        have hhp : halfPow n ≤ halfPow M := halfPow_anti (Nat.le_trans (Nat.le_max_left M (k + 1)) hn)
        exact R.lt_trans hle (R.lt_of_le_of_lt hhp hM)
      exact hne (hK_cl seq e hseqK hconv)
  -- Step 2: Minimize distSq F = ∑_{k < N} (F(ys k) - e(ys k))^2 over K₁
  let distSq (F : DualFun Y) : R :=
    R.finSum 0 (· + ·) (fun k : Fin N =>
      (F.toFun (ys k.val) - e.toFun (ys k.val)) * (F.toFun (ys k.val) - e.toFun (ys k.val)))
  have hdist_ge : ∀ F, K₁ F → η * η ≤ distSq F := by
    intro F hKF
    rcases hsep_N F hKF with ⟨k, hk⟩
    have hsq : η * η ≤ (F.toFun (ys k.val) - e.toFun (ys k.val)) * (F.toFun (ys k.val) - e.toFun (ys k.val)) := by
      have h1 := R.mul_le_mul_of_nonneg hk hk (R.le_of_lt hη_pos) (R.abs_nonneg _)
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)] at h1; exact h1
    exact R.le_trans hsq (finSum_R_single_le (f := fun i : Fin N =>
      (F.toFun (ys i.val) - e.toFun (ys i.val)) * (F.toFun (ys i.val) - e.toFun (ys i.val)))
      (fun _ => R.sq_nonneg _) k)
  -- Infimum m = - sSup { - distSq F | K₁ F }
  let negSet (r : R) : Prop := ∃ F, K₁ F ∧ r = -(distSq F)
  have hneg_ne : ∃ r, negSet r := by
    rcases hK_ne with ⟨F0, hF0⟩; exact ⟨-(distSq F0), F0, hF0, rfl⟩
  have hneg_bd : ∀ r, negSet r → r ≤ -(η * η) := by
    rintro r ⟨F, hKF, rfl⟩; exact R.neg_le_neg (hdist_ge F hKF)
  let m : R := -(R.sSup negSet)
  have hm_ge : η * η ≤ m := by
    have h1 := R.sSup_le hneg_ne hneg_bd
    have h2 := R.neg_le_neg h1; rw [R.neg_neg] at h2; exact h2
  have hm_le : ∀ F, K₁ F → m ≤ distSq F := fun F hKF => by
    have h1 := R.le_sSup hneg_bd ⟨F, hKF, rfl⟩
    have h2 := R.neg_le_neg h1; rw [R.neg_neg] at h2; exact h2
  -- Pick minimizing sequence in K₁ and take weak*-convergent subsequence to get minimizer p ∈ K₁
  have hmin_seq : ∀ n : Nat, ∃ F, K₁ F ∧ distSq F < m + halfPow n := fun n => by
    have hlt : -(m + halfPow n) < R.sSup negSet := by
      have h1 : m < m + halfPow n := by
        have := R.add_lt_add_left (halfPow_pos n) m; rw [R.add_zero] at this; exact this
      have h2 := R.neg_lt_neg h1
      have hm_neg : -m = R.sSup negSet := R.neg_neg _
      rw [hm_neg] at h2; exact h2
    rcases R.exists_lt_of_lt_sSup hneg_ne hneg_bd hlt with ⟨r, ⟨F, hKF, rfl⟩, hr⟩
    refine ⟨F, hKF, ?_⟩
    have h2 := R.neg_lt_neg hr; rw [R.neg_neg, R.neg_neg] at h2; exact h2
  let seq : Nat → DualFun Y := fun n => Classical.choose (hmin_seq n)
  have hseqK : ∀ n, K₁ (seq n) := fun n => (Classical.choose_spec (hmin_seq n)).1
  have hseq_lt : ∀ n, distSq (seq n) < m + halfPow n := fun n => (Classical.choose_spec (hmin_seq n)).2
  rcases wstar_seq_compact ys hys hdense seq (fun n => hK_sub _ (hseqK n)) with
    ⟨φ, p, hφ_strict, _, hφ_conv⟩
  have hpK : K₁ p := hK_cl (fun n => seq (φ n)) p (fun n => hseqK (φ n)) hφ_conv
  -- Show distSq (seq (φ n)) → distSq p, hence distSq p = m
  have hp_min : distSq p = m := by
    apply R.le_antisymm ?_ (hm_le p hpK)
    exact R.le_of_not_lt fun hlt => by
      let ε := distSq p - m
      have hε : 0 < ε := R.sub_pos.mpr hlt
      have hterm_conv : ∀ k : Fin N,
          TendstoR (fun n => ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) *
                             ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)))
                   ((p.toFun (ys k.val) - e.toFun (ys k.val)) *
                    (p.toFun (ys k.val) - e.toFun (ys k.val))) := by
        intro k δ hδ
        let B : R := 2 * (2 + R.abs (e.toFun (ys k.val))) + 1
        have hB : 0 < B := by
          have h1 : 0 ≤ 2 * (2 + R.abs (e.toFun (ys k.val))) :=
            R.mul_nonneg (R.le_of_lt R.zero_lt_two)
              (R.le_trans (R.le_of_lt R.zero_lt_two) (by
                have := R.add_le_add_left (R.abs_nonneg (e.toFun (ys k.val))) 2; rw [R.add_zero] at this; exact this))
          exact R.lt_of_le_of_lt h1 (R.lt_add_one _)
        rcases hφ_conv k.val (δ * R.inv B) (R.mul_pos hδ (R.inv_pos hB)) with ⟨M, hM⟩
        refine ⟨M, fun n hn => ?_⟩
        let a := (seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)
        let b := p.toFun (ys k.val) - e.toFun (ys k.val)
        have hdiff_sq : a * a - b * b = (a - b) * (a + b) := by
          have hgen : ∀ u v : R, u * u - v * v = (u - v) * (u + v) := fun u v => by
            symm
            calc (u - v) * (u + v)
                = (u - v) * u + (u - v) * v := R.left_distrib _ _ _
              _ = (u * u - v * u) + (u * v - v * v) := by rw [R.sub_mul, R.sub_mul]
              _ = u * u - v * v := by
                  rw [R.mul_comm v u]
                  simp only [R.sub_def]
                  rw [R.add_assoc (u * u), ← R.add_assoc (-(u * v)) (u * v), R.neg_add_cancel, R.zero_add]
          exact hgen a b
        have hab_sub : a - b = (seq (φ n)).toFun (ys k.val) - p.toFun (ys k.val) := by
          show ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) - (p.toFun (ys k.val) - e.toFun (ys k.val)) = _
          simp only [R.sub_def, R.neg_add, R.neg_neg]
          rw [R.add_assoc ((seq (φ n)).toFun (ys k.val)), ← R.add_assoc (-(e.toFun (ys k.val))),
              R.add_comm (-(e.toFun (ys k.val))), R.add_assoc (-(p.toFun (ys k.val))),
              R.neg_add_cancel, R.add_zero]
        have hsum_le : R.abs (a + b) ≤ B := by
          have ha_le : R.abs a ≤ 1 + R.abs (e.toFun (ys k.val)) := by
            have h1 : R.abs ((seq (φ n)).toFun (ys k.val)) ≤ 1 :=
              R.le_trans (DualFun.le_norm (seq (φ n)) (hys k.val)) (hK_sub _ (hseqK (φ n)))
            calc R.abs ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val))
                ≤ R.abs ((seq (φ n)).toFun (ys k.val)) + R.abs (-(e.toFun (ys k.val))) := R.abs_add _ _
              _ = R.abs ((seq (φ n)).toFun (ys k.val)) + R.abs (e.toFun (ys k.val)) := by rw [R.abs_neg]
              _ ≤ 1 + R.abs (e.toFun (ys k.val)) := R.add_le_add_right h1 _
          have hb_le : R.abs b ≤ 1 + R.abs (e.toFun (ys k.val)) := by
            have h1 : R.abs (p.toFun (ys k.val)) ≤ 1 :=
              R.le_trans (DualFun.le_norm p (hys k.val)) (hK_sub _ hpK)
            calc R.abs (p.toFun (ys k.val) - e.toFun (ys k.val))
                ≤ R.abs (p.toFun (ys k.val)) + R.abs (-(e.toFun (ys k.val))) := R.abs_add _ _
              _ = R.abs (p.toFun (ys k.val)) + R.abs (e.toFun (ys k.val)) := by rw [R.abs_neg]
              _ ≤ 1 + R.abs (e.toFun (ys k.val)) := R.add_le_add_right h1 _
          have h12 : (1 : R) + R.abs (e.toFun (ys k.val)) ≤ 2 + R.abs (e.toFun (ys k.val)) :=
            R.add_le_add_right (by rw [R.two_eq_one_add_one]; exact R.le_of_lt (R.lt_add_one 1)) _
          have h2 : R.abs (a + b) ≤ 2 * (2 + R.abs (e.toFun (ys k.val))) := by
            rw [← add_self_eq_two_mul]
            exact R.le_trans (R.abs_add a b) (R.add_le_add (R.le_trans ha_le h12) (R.le_trans hb_le h12))
          exact R.le_trans h2 (R.le_of_lt (R.lt_add_one _))
        change R.abs (a * a - b * b) < δ
        rw [hdiff_sq, R.abs_mul, hab_sub]
        have h1 := R.mul_le_mul_of_nonneg_left hsum_le (R.abs_nonneg ((seq (φ n)).toFun (ys k.val) - p.toFun (ys k.val)))
        have h2 := R.mul_lt_mul_of_pos_right (hM n hn) hB
        rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hB).2.symm, R.mul_one] at h2
        exact R.lt_of_le_of_lt h1 h2
      have hdist_conv : TendstoR (fun n => distSq (seq (φ n))) (distSq p) := by
        intro δ hδ
        have hN_pos : 0 < R.ofNat (N + 1) := by
          have : (0 : Q) < Q.ofNat (N + 1) := by
            rw [Q.zero_def]; unfold Q.ofNat Q.ofInt Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
          exact ⟨0, Q.lt_irrefl 0, this⟩
        let δ' := δ * R.inv (R.ofNat (N + 1))
        have hδ' : 0 < δ' := R.mul_pos hδ (R.inv_pos hN_pos)
        have hex : ∀ m : Nat, m ≤ N → ∃ M : Nat, ∀ n, M ≤ n →
            ∀ k : Fin N, k.val < m →
              R.abs (((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) *
                     ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) -
                     (p.toFun (ys k.val) - e.toFun (ys k.val)) *
                     (p.toFun (ys k.val) - e.toFun (ys k.val))) < δ' := by
          intro m
          induction m with
          | zero => intro _; exact ⟨0, fun _ _ k hk => absurd hk (Nat.not_lt_zero _)⟩
          | succ m ih =>
            intro hle
            rcases ih (Nat.le_of_succ_le hle) with ⟨M₁, hM₁⟩
            rcases hterm_conv ⟨m, hle⟩ δ' hδ' with ⟨M₂, hM₂⟩
            refine ⟨Nat.max M₁ M₂, fun n hn k hk => ?_⟩
            by_cases hlt : k.val < m
            · exact hM₁ n (Nat.le_trans (Nat.le_max_left M₁ M₂) hn) k hlt
            · have hk_eq : k = ⟨m, hle⟩ := by apply Fin.ext; show k.val = m; omega
              rw [hk_eq]
              exact hM₂ n (Nat.le_trans (Nat.le_max_right M₁ M₂) hn)
        rcases hex N (Nat.le_refl N) with ⟨M, hM⟩
        refine ⟨M, fun n hn => ?_⟩
        have h1 : R.abs (distSq (seq (φ n)) - distSq p) ≤
            R.finSum 0 (· + ·) (fun k : Fin N =>
              R.abs (((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) *
                     ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) -
                     (p.toFun (ys k.val) - e.toFun (ys k.val)) *
                     (p.toFun (ys k.val) - e.toFun (ys k.val)))) := by
          show R.abs (R.finSum 0 (· + ·) _ - R.finSum 0 (· + ·) _) ≤ _
          rw [finSum_R_sub]; exact finSum_R_abs_le _
        have h2 : R.finSum 0 (· + ·) (fun k : Fin N =>
            R.abs (((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) *
                   ((seq (φ n)).toFun (ys k.val) - e.toFun (ys k.val)) -
                   (p.toFun (ys k.val) - e.toFun (ys k.val)) *
                   (p.toFun (ys k.val) - e.toFun (ys k.val)))) ≤ R.ofNat N * δ' := by
          rw [← finSum_R_const N δ']
          exact finSum_R_le (fun k => R.le_of_lt (hM n hn k k.isLt))
        have h3 : R.ofNat N * δ' < R.ofNat (N + 1) * δ' := by
          rw [ofNat_succ_eq]; exact R.mul_lt_mul_of_pos_right (R.lt_add_one (R.ofNat N)) hδ'
        have h4 : R.ofNat (N + 1) * δ' = δ := by
          show R.ofNat (N + 1) * (δ * R.inv (R.ofNat (N + 1))) = δ
          rw [R.mul_comm (R.ofNat (N + 1)) (δ * _), R.mul_assoc,
              R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hN_pos).2.symm, R.mul_one]
        rw [h4] at h3
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
      let ε2 := ε * R.inv 2
      have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
      rcases hdist_conv ε2 hε2 with ⟨M₁, hM₁⟩
      rcases exists_halfPow_lt hε2 with ⟨M₂, hM₂⟩
      let n := Nat.max M₁ M₂
      have h1 := hM₁ n (Nat.le_max_left M₁ M₂)
      have h2 := hseq_lt (φ n)
      have hhp : halfPow (φ n) ≤ halfPow M₂ :=
        halfPow_anti (Nat.le_trans (Nat.le_max_right M₁ M₂) (strictMono_le φ hφ_strict n))
      have h3 : distSq (seq (φ n)) < m + ε2 :=
        R.lt_trans h2 (R.add_lt_add_left (R.lt_of_le_of_lt hhp hM₂) m)
      have h4 : distSq p - distSq (seq (φ n)) < ε2 := by
        have hneg : R.abs (distSq p - distSq (seq (φ n))) = R.abs (distSq (seq (φ n)) - distSq p) := by
          rw [← R.abs_neg]
          congr 1; rw [R.sub_def, R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
        exact R.lt_of_le_of_lt (R.le_abs_self _) (hneg ▸ h1)
      have h5 : distSq p < m + (ε2 + ε2) := by
        have := R.add_lt_add h3 h4
        rw [R.add_comm (distSq (seq (φ n))), R.sub_add_cancel, R.add_assoc] at this; exact this
      have hmε : m + (ε2 + ε2) = distSq p := by
        rw [half_add_half]; show m + (distSq p - m) = _; rw [R.add_comm, R.sub_add_cancel]
      rw [hmε] at h5
      exact R.lt_irrefl _ h5
  -- Step 3: Define separating vector y = ∑ (e(ys k) - p(ys k)) • ys k ∈ Y
  let v (k : Fin N) : R := e.toFun (ys k.val) - p.toFun (ys k.val)
  let y : Y.carrier := R.finSum Y.zero Y.add (fun k : Fin N => Y.smul (v k) (ys k.val))
  refine ⟨y, p.toFun y, ?_, ?_⟩
  · -- For all F ∈ K₁, F(y) ≤ p(y)
    intro F hKF
    exact R.le_of_not_lt fun hlt => by
      have hpos : 0 < F.toFun y - p.toFun y := R.sub_pos.mpr hlt
      let A : R := R.finSum 0 (· + ·) (fun k : Fin N =>
        (F.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val)))
      let B : R := F.toFun y - p.toFun y
      have hA_nn : 0 ≤ A := finSum_R_nonneg (fun _ => R.sq_nonneg _)
      have hB_eq : B = R.finSum 0 (· + ·) (fun k : Fin N =>
          (e.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val))) := by
        show F.toFun y - p.toFun y = _
        rw [dualFun_finSum F, dualFun_finSum p, finSum_R_sub]
        congr 1; funext k
        rw [F.map_smul, p.map_smul, ← R.mul_sub]
      -- Pick t = min 1 (B / (A + 1)) ∈ (0, 1]
      have hA1 : 0 < A + 1 := R.lt_of_le_of_lt hA_nn (R.lt_add_one A)
      let t : R := R.min 1 (B * R.inv (A + 1))
      have ht_pos : 0 < t := by
        show 0 < R.min 1 (B * R.inv (A + 1))
        unfold R.min; by_cases hc : 1 ≤ B * R.inv (A + 1)
        · simp [hc, R.zero_lt_one]
        · simp only [hc, ite_false]; exact R.mul_pos hpos (R.inv_pos hA1)
      have ht_le1 : t ≤ 1 := R.min_le_left _ _
      let G := DualFun.add (DualFun.smul (1 - t) p) (DualFun.smul t F)
      have hGK : K₁ G := hK_conv p F hpK hKF t (R.le_of_lt ht_pos) ht_le1
      -- Expand distSq G = distSq p - 2 * t * B + t * t * A
      have hG_exp : distSq G = distSq p - 2 * t * B + t * t * A := by
        have hterm : ∀ k : Fin N,
            (G.toFun (ys k.val) - e.toFun (ys k.val)) * (G.toFun (ys k.val) - e.toFun (ys k.val)) =
            ((p.toFun (ys k.val) - e.toFun (ys k.val)) * (p.toFun (ys k.val) - e.toFun (ys k.val)) +
             (-(2 * t)) * ((e.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val)))) +
            (t * t) * ((F.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val))) := by
          intro k
          let pk := p.toFun (ys k.val)
          let fk := F.toFun (ys k.val)
          let ek := e.toFun (ys k.val)
          have hgk : G.toFun (ys k.val) - ek = (pk - ek) + t * (fk - pk) := by
            show ((1 - t) * pk + t * fk) - ek = (pk - ek) + t * (fk - pk)
            rw [R.sub_mul, R.one_mul, R.mul_sub]
            simp only [R.sub_def]
            -- (pk + -(t*pk) + t*fk) + -ek = (pk + -ek) + (t*fk + -(t*pk))
            calc (pk + -(t * pk) + t * fk) + -ek
                = (pk + (-(t * pk) + t * fk)) + -ek := by rw [R.add_assoc pk]
              _ = pk + ((-(t * pk) + t * fk) + -ek) := R.add_assoc _ _ _
              _ = pk + (-ek + (-(t * pk) + t * fk)) := by rw [R.add_comm _ (-ek)]
              _ = (pk + -ek) + (t * fk + -(t * pk)) := by rw [← R.add_assoc, R.add_comm (-(t * pk)) (t * fk)]
          change (G.toFun (ys k.val) - ek) * (G.toFun (ys k.val) - ek) = _
          rw [hgk]
          have h1 : ((pk - ek) + t * (fk - pk)) * ((pk - ek) + t * (fk - pk)) =
              (pk - ek) * (pk - ek) + (2 * t) * ((pk - ek) * (fk - pk)) +
              (t * t) * ((fk - pk) * (fk - pk)) := by
            rw [R.left_distrib, R.right_distrib, R.right_distrib, R.two_eq_one_add_one,
                R.right_distrib, R.one_mul, R.right_distrib]
            have e1 : t * (fk - pk) * (pk - ek) = t * ((pk - ek) * (fk - pk)) := by
              rw [R.mul_assoc, R.mul_comm (fk - pk) (pk - ek)]
            have e2 : (pk - ek) * (t * (fk - pk)) = t * ((pk - ek) * (fk - pk)) := by
              rw [← R.mul_assoc, R.mul_comm (pk - ek) t, R.mul_assoc]
            have e3 : t * (fk - pk) * (t * (fk - pk)) = (t * t) * ((fk - pk) * (fk - pk)) := by
              rw [R.mul_assoc, ← R.mul_assoc (fk - pk) t (fk - pk), R.mul_comm (fk - pk) t,
                  R.mul_assoc t (fk - pk) (fk - pk), ← R.mul_assoc]
            rw [e1, e2, e3, ← R.add_assoc, ← R.add_assoc]
          rw [h1]
          have hsign : ek - pk = -(pk - ek) := by
            simp only [R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
          rw [hsign, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg]
        show R.finSum 0 (· + ·) (fun k : Fin N =>
          (G.toFun (ys k.val) - e.toFun (ys k.val)) * (G.toFun (ys k.val) - e.toFun (ys k.val))) = _
        have hfeq : (fun k : Fin N =>
            (G.toFun (ys k.val) - e.toFun (ys k.val)) * (G.toFun (ys k.val) - e.toFun (ys k.val))) =
            (fun k : Fin N =>
              ((p.toFun (ys k.val) - e.toFun (ys k.val)) * (p.toFun (ys k.val) - e.toFun (ys k.val)) +
               (-(2 * t)) * ((e.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val)))) +
              (t * t) * ((F.toFun (ys k.val) - p.toFun (ys k.val)) * (F.toFun (ys k.val) - p.toFun (ys k.val)))) :=
          funext hterm
        rw [hfeq, finSum_R_add, finSum_R_add, finSum_R_mul_left, finSum_R_mul_left, ← hB_eq, R.neg_mul]
        rfl
      -- Now show distSq G < distSq p (contradicting minimality!)
      have htA_lt : t * A < B := by
        have h1 : t * (A + 1) ≤ B := by
          have := R.mul_le_mul_of_nonneg_right (R.min_le_right 1 (B * R.inv (A + 1))) (R.le_of_lt hA1)
          rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hA1).2.symm, R.mul_one] at this; exact this
        have h2 : t * A < t * (A + 1) := R.mul_lt_mul_of_pos_left (R.lt_add_one A) ht_pos
        exact R.lt_of_lt_of_le h2 h1
      have hterm_neg : t * t * A < 2 * t * B := by
        have h1 : t * (t * A) < t * B := R.mul_lt_mul_of_pos_left htA_lt ht_pos
        rw [← R.mul_assoc] at h1
        have h2 : t * B < 2 * t * B := by
          rw [R.two_eq_one_add_one, R.right_distrib, R.one_mul, R.right_distrib]
          have := R.add_lt_add_left (R.mul_pos ht_pos hpos) (t * B); rw [R.add_zero] at this; exact this
        exact R.lt_trans h1 h2
      have hG_lt : distSq G < distSq p := by
        rw [hG_exp]
        have := R.add_lt_add_left hterm_neg (distSq p - 2 * t * B)
        rw [R.sub_add_cancel] at this; exact this
      have hG_ge : distSq p ≤ distSq G := by rw [hp_min]; exact hm_le G hGK
      exact R.not_le_of_lt hG_lt hG_ge
  · -- Show p(y) < e(y): e(y) - p(y) = distSq p = m ≥ η^2 > 0
    have hdiff : e.toFun y - p.toFun y = distSq p := by
      rw [dualFun_finSum e, dualFun_finSum p, finSum_R_sub]
      congr 1; funext k
      rw [e.map_smul, p.map_smul, ← R.mul_sub]
      have hsign : p.toFun (ys k.val) - e.toFun (ys k.val) = -(e.toFun (ys k.val) - p.toFun (ys k.val)) := by
        rw [R.sub_def, R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
      rw [hsign, R.neg_mul, R.mul_neg, R.neg_neg]
    have hpos : 0 < e.toFun y - p.toFun y := by
      rw [hdiff, hp_min]; exact R.lt_of_lt_of_le (R.mul_pos hη_pos hη_pos) hm_ge
    exact R.sub_pos.mp hpos

-- ============================================================================
-- Extreme Points, Krein-Milman, Milman's Converse, and Theorem 2
-- ============================================================================

def IsExtreme (K : DualFun Y → Prop) (e : DualFun Y) : Prop :=
  K e ∧ ∀ F G, K F → K G → ∀ t : R, 0 < t → t < 1 →
    e = DualFun.add (DualFun.smul (1 - t) F) (DualFun.smul t G) → F = e ∧ G = e

def IsFace (K C : DualFun Y → Prop) : Prop :=
  (∀ F, C F → K F) ∧
  ∀ F G, K F → K G → ∀ t : R, 0 < t → t < 1 →
    C (DualFun.add (DualFun.smul (1 - t) F) (DualFun.smul t G)) → C F ∧ C G

theorem max_face_props (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (C : DualFun Y → Prop) (hC_sub : ∀ F, C F → DualFun.norm F ≤ 1)
    (hC_ne : ∃ F, C F) (hC_cl : WStarClosed ys C) (hC_conv : ConvexDual C)
    (y : Y.carrier) :
    let M := R.sSup (fun r => ∃ F, C F ∧ r = F.toFun y)
    let C' := fun F => C F ∧ F.toFun y = M
    (∃ F, C' F) ∧ WStarClosed ys C' ∧ ConvexDual C' ∧ IsFace C C' ∧
    (∀ F, C F → F.toFun y ≤ M) := by
  have hbd : ∀ r, (∃ F, C F ∧ r = F.toFun y) → r ≤ Y.norm y := by
    rintro r ⟨F, hCF, rfl⟩
    have h1 := R.le_trans (R.le_abs_self (F.toFun y)) (DualFun.apply_le F y)
    have h2 := R.mul_le_mul_of_nonneg_right (hC_sub F hCF) (Y.norm_nonneg y)
    rw [R.one_mul] at h2; exact R.le_trans h1 h2
  have hne : ∃ r, ∃ F, C F ∧ r = F.toFun y := by
    rcases hC_ne with ⟨F0, hF0⟩; exact ⟨F0.toFun y, F0, hF0, rfl⟩
  let M := R.sSup (fun r => ∃ F, C F ∧ r = F.toFun y)
  have hleM : ∀ F, C F → F.toFun y ≤ M := fun F hCF => R.le_sSup hbd ⟨F, hCF, rfl⟩
  -- Helper: WStarConv implies convergence on any y ∈ Y (for bounded sequences in B_Z)
  have hconv_y : ∀ seq F, (∀ n, DualFun.norm (seq n) ≤ 1) → DualFun.norm F ≤ 1 →
      WStarConv ys seq F → TendstoR (fun n => (seq n).toFun y) (F.toFun y) := by
    intro seq F hsn hFn hwc ε hε
    by_cases hy0 : Y.norm y = 0
    · have hyz : y = Y.zero := (Y.norm_eq_zero y).mp hy0
      refine ⟨0, fun n _ => ?_⟩
      dsimp only
      rw [hyz, (seq n).map_zero, F.map_zero, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε
    · have hypos : 0 < Y.norm y := R.lt_iff_le_and_ne.mpr ⟨Y.norm_nonneg y, fun h => hy0 h.symm⟩
      let u := Y.smul (R.inv (Y.norm y)) y
      have hu_norm : Y.norm u ≤ 1 := by
        show Y.norm (Y.smul (R.inv (Y.norm y)) y) ≤ 1
        rw [Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hypos)), R.inv_mul_cancel hy0]; exact R.le_refl 1
      have h4pos : (0 : R) < 2 * 2 := R.mul_pos R.zero_lt_two R.zero_lt_two
      let δ := ε * R.inv (2 * 2 * Y.norm y)
      have hδpos : 0 < δ := R.mul_pos hε (R.inv_pos (R.mul_pos h4pos hypos))
      rcases hdense u hu_norm δ hδpos with ⟨k, hk⟩
      rcases hwc k δ hδpos with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      dsimp only
      have hscale : (seq n).toFun y - F.toFun y = Y.norm y * ((seq n).toFun u - F.toFun u) := by
        have h1 : (seq n).toFun u = R.inv (Y.norm y) * (seq n).toFun y := (seq n).map_smul _ _
        have h2 : F.toFun u = R.inv (Y.norm y) * F.toFun y := F.map_smul _ _
        rw [h1, h2, R.mul_sub, ← R.mul_assoc, ← R.mul_assoc, R.mul_inv_cancel hy0, R.one_mul, R.one_mul]
      rw [hscale, R.abs_mul, R.abs_of_nonneg (R.le_of_lt hypos)]
      have h1 : R.abs ((seq n).toFun u - (seq n).toFun (ys k)) < δ := by
        rw [← (seq n).map_sub]
        have ha := DualFun.apply_le (seq n) (Y.sub u (ys k))
        have hb := R.mul_le_mul_of_nonneg_right (hsn n) (Y.norm_nonneg (Y.sub u (ys k)))
        rw [R.one_mul] at hb; exact R.lt_of_le_of_lt (R.le_trans ha hb) hk
      have h2 : R.abs (F.toFun u - F.toFun (ys k)) < δ := by
        rw [← F.map_sub]
        have ha := DualFun.apply_le F (Y.sub u (ys k))
        have hb := R.mul_le_mul_of_nonneg_right hFn (Y.norm_nonneg (Y.sub u (ys k)))
        rw [R.one_mul] at hb; exact R.lt_of_le_of_lt (R.le_trans ha hb) hk
      have h3 := hN n hn
      have hdecomp : (seq n).toFun u - F.toFun u =
          (((seq n).toFun u - (seq n).toFun (ys k)) + ((seq n).toFun (ys k) - F.toFun (ys k))) +
          -(F.toFun u - F.toFun (ys k)) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]
        have c1 : (seq n).toFun u + -((seq n).toFun (ys k)) + ((seq n).toFun (ys k) + -(F.toFun (ys k))) =
            (seq n).toFun u + -(F.toFun (ys k)) := by
          rw [R.add_assoc ((seq n).toFun u), ← R.add_assoc (-((seq n).toFun (ys k))),
              R.neg_add_cancel, R.zero_add]
        rw [c1, R.add_comm (-(F.toFun u)) (F.toFun (ys k)), R.add_assoc ((seq n).toFun u),
            ← R.add_assoc (-(F.toFun (ys k))) (F.toFun (ys k)), R.neg_add_cancel, R.zero_add]
      have htri : R.abs ((seq n).toFun u - F.toFun u) < (δ + δ) + (δ + δ) := by
        rw [hdecomp]
        have ta := R.abs_add
          (((seq n).toFun u - (seq n).toFun (ys k)) + ((seq n).toFun (ys k) - F.toFun (ys k)))
          (-(F.toFun u - F.toFun (ys k)))
        have tb := R.abs_add ((seq n).toFun u - (seq n).toFun (ys k)) ((seq n).toFun (ys k) - F.toFun (ys k))
        rw [R.abs_neg] at ta
        have hlt3 : R.abs ((seq n).toFun u - (seq n).toFun (ys k)) + R.abs ((seq n).toFun (ys k) - F.toFun (ys k)) +
            R.abs (F.toFun u - F.toFun (ys k)) < (δ + δ) + (δ + δ) := by
          have ha := R.add_lt_add h1 h3
          have hb : R.abs (F.toFun u - F.toFun (ys k)) < δ + δ := by
            have := R.add_lt_add_left hδpos δ; rw [R.add_zero] at this; exact R.lt_trans h2 this
          exact R.add_lt_add ha hb
        exact R.lt_of_le_of_lt (R.le_trans ta (R.add_le_add_right tb _)) hlt3
      have h4δ : Y.norm y * ((δ + δ) + (δ + δ)) = ε := by
        rw [add_self_eq_two_mul δ, add_self_eq_two_mul (2 * δ), ← R.mul_assoc 2 2 δ]
        change Y.norm y * (2 * 2 * (ε * R.inv (2 * 2 * Y.norm y))) = ε
        rw [← R.mul_assoc, R.mul_comm (Y.norm y) (2 * 2), R.mul_comm (2 * 2 * Y.norm y) (ε * _),
            R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp (R.mul_pos h4pos hypos)).2.symm, R.mul_one]
      rw [← h4δ]; exact R.mul_lt_mul_of_pos_left htri hypos
  -- Nonempty: pick maximizing sequence
  have hmax_seq : ∀ n : Nat, ∃ F, C F ∧ M - halfPow n < F.toFun y := fun n => by
    have hlt : M - halfPow n < M := by
      have := R.add_lt_add_left (R.neg_lt_neg (halfPow_pos n)) M; rw [R.neg_zero, R.add_zero] at this; exact this
    rcases R.exists_lt_of_lt_sSup hne hbd hlt with ⟨r, ⟨F, hCF, rfl⟩, hr⟩
    exact ⟨F, hCF, hr⟩
  let seq : Nat → DualFun Y := fun n => Classical.choose (hmax_seq n)
  have hseqC : ∀ n, C (seq n) := fun n => (Classical.choose_spec (hmax_seq n)).1
  have hseq_gt : ∀ n, M - halfPow n < (seq n).toFun y := fun n => (Classical.choose_spec (hmax_seq n)).2
  rcases wstar_seq_compact ys hys hdense seq (fun n => hC_sub _ (hseqC n)) with
    ⟨φ, Fmax, hφ_strict, hFmax_norm, hφ_conv⟩
  have hFmaxC : C Fmax := hC_cl (fun n => seq (φ n)) Fmax (fun n => hseqC (φ n)) hφ_conv
  have hFmax_val : Fmax.toFun y = M := by
    apply R.le_antisymm (hleM Fmax hFmaxC)
    exact R.le_of_not_lt fun hlt => by
      let ε := M - Fmax.toFun y
      have hε : 0 < ε := R.sub_pos.mpr hlt
      let ε2 := ε * R.inv 2
      have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
      rcases hconv_y (fun n => seq (φ n)) Fmax (fun n => hC_sub _ (hseqC (φ n))) hFmax_norm hφ_conv ε2 hε2 with
        ⟨N₁, hN₁⟩
      rcases exists_halfPow_lt hε2 with ⟨N₂, hN₂⟩
      let n := Nat.max N₁ N₂
      have h1 := hN₁ n (Nat.le_max_left N₁ N₂)
      dsimp only at h1
      have hhp : halfPow (φ n) ≤ halfPow N₂ :=
        halfPow_anti (Nat.le_trans (Nat.le_max_right N₁ N₂) (strictMono_le φ hφ_strict n))
      have h2 : M - ε2 < (seq (φ n)).toFun y :=
        R.lt_trans (R.add_lt_add_left (R.neg_lt_neg (R.lt_of_le_of_lt hhp hN₂)) M) (hseq_gt (φ n))
      have h3 : (seq (φ n)).toFun y - Fmax.toFun y < ε2 :=
        R.lt_of_le_of_lt (R.le_abs_self _) h1
      have h4 : M - Fmax.toFun y < ε2 + ε2 := by
        have hsum := R.add_lt_add h2 h3
        have elhs : M - ε2 + ((seq (φ n)).toFun y - Fmax.toFun y) = (M - Fmax.toFun y) + ((seq (φ n)).toFun y - ε2) := by
          simp only [R.sub_def]
          rw [R.add_assoc M (-ε2), ← R.add_assoc (-ε2) ((seq (φ n)).toFun y),
              R.add_comm (-ε2) ((seq (φ n)).toFun y), R.add_assoc ((seq (φ n)).toFun y),
              R.add_comm (-ε2) (-(Fmax.toFun y)), ← R.add_assoc ((seq (φ n)).toFun y),
              R.add_comm ((seq (φ n)).toFun y) (-(Fmax.toFun y)), R.add_assoc (-(Fmax.toFun y)),
              ← R.add_assoc M]
        -- simpler: add (seq (φ n)).toFun y to both sides? Wait:
        -- M - ε2 < s and s - F < ε2 => M - F = (M - s) + (s - F) < ε2 + ε2!
        have hMs : M - (seq (φ n)).toFun y < ε2 := by
          have := R.add_lt_add_right h2 (ε2 + -((seq (φ n)).toFun y))
          have e1 : M - ε2 + (ε2 + -((seq (φ n)).toFun y)) = M - (seq (φ n)).toFun y := by
            rw [← R.add_assoc, R.sub_add_cancel]; rfl
          have e2 : (seq (φ n)).toFun y + (ε2 + -((seq (φ n)).toFun y)) = ε2 := by
            rw [R.add_comm ε2 _, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rw [e1, e2] at this; exact this
        have hsum2 := R.add_lt_add hMs h3
        have e3 : (M - (seq (φ n)).toFun y) + ((seq (φ n)).toFun y - Fmax.toFun y) = M - Fmax.toFun y := by
          simp only [R.sub_def]
          rw [R.add_assoc M, ← R.add_assoc (-((seq (φ n)).toFun y)), R.neg_add_cancel, R.zero_add]
        rw [e3] at hsum2; exact hsum2
      rw [half_add_half] at h4
      exact R.lt_irrefl _ h4
  refine ⟨⟨Fmax, hFmaxC, hFmax_val⟩, ?_, ?_, ?_, hleM⟩
  · -- WStarClosed
    intro s F hs hwc
    have hFC : C F := hC_cl s F (fun n => (hs n).1) hwc
    refine ⟨hFC, ?_⟩
    have hc := hconv_y s F (fun n => hC_sub _ (hs n).1) (hC_sub F hFC) hwc
    apply tendstoR_unique hc
    intro ε hε; refine ⟨0, fun n _ => ?_⟩
    dsimp only; rw [(hs n).2, R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε
  · -- ConvexDual
    intro F G ⟨hCF, hFy⟩ ⟨hCG, hGy⟩ t ht0 ht1
    refine ⟨hC_conv F G hCF hCG t ht0 ht1, ?_⟩
    show (1 - t) * F.toFun y + t * G.toFun y = M
    rw [hFy, hGy, ← R.right_distrib, R.sub_add_cancel, R.one_mul]
  · -- IsFace
    refine ⟨fun _ h => h.1, fun F G hCF hCG t ht0 ht1 hcomb => ?_⟩
    have hFeq : F.toFun y = M := by
      apply R.le_antisymm (hleM F hCF)
      exact R.le_of_not_lt fun hlt => by
        have h1t : 0 < 1 - t := R.sub_pos.mpr ht1
        have h1 : (1 - t) * F.toFun y < (1 - t) * M := R.mul_lt_mul_of_pos_left hlt h1t
        have h2 : t * G.toFun y ≤ t * M := R.mul_le_mul_of_nonneg_left (hleM G hCG) (R.le_of_lt ht0)
        have hsum : (1 - t) * F.toFun y + t * G.toFun y < (1 - t) * M + t * M :=
          R.lt_of_lt_of_le (R.add_lt_add_right h1 _) (R.add_le_add_left h2 _)
        rw [← R.right_distrib, R.sub_add_cancel, R.one_mul] at hsum
        have hcomb_eq : (1 - t) * F.toFun y + t * G.toFun y = M := hcomb.2
        rw [hcomb_eq] at hsum
        exact R.lt_irrefl M hsum
    have hGeq : G.toFun y = M := by
      apply R.le_antisymm (hleM G hCG)
      exact R.le_of_not_lt fun hlt => by
        have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr (R.le_of_lt ht1)
        have h1 : (1 - t) * F.toFun y ≤ (1 - t) * M := R.mul_le_mul_of_nonneg_left (hleM F hCF) h1t
        have h2 : t * G.toFun y < t * M := R.mul_lt_mul_of_pos_left hlt ht0
        have hsum : (1 - t) * F.toFun y + t * G.toFun y < (1 - t) * M + t * M :=
          R.lt_of_le_of_lt (R.add_le_add_right h1 _) (R.add_lt_add_left h2 _)
        rw [← R.right_distrib, R.sub_add_cancel, R.one_mul] at hsum
        have hcomb_eq : (1 - t) * F.toFun y + t * G.toFun y = M := hcomb.2
        rw [hcomb_eq] at hsum
        exact R.lt_irrefl M hsum
    exact ⟨⟨hCF, hFeq⟩, ⟨hCG, hGeq⟩⟩

/-- Existence of an extreme point in any nonempty weak*-closed convex subset of B_{Y*}. -/
theorem wstar_exists_extreme (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (C : DualFun Y → Prop) (hC_sub : ∀ F, C F → DualFun.norm F ≤ 1)
    (hC_ne : ∃ F, C F) (hC_cl : WStarClosed ys C) (hC_conv : ConvexDual C) :
    ∃ e : DualFun Y, IsExtreme C e := by
  let Pack := { P : DualFun Y → Prop //
    (∀ F, P F → DualFun.norm F ≤ 1) ∧ (∃ F, P F) ∧ WStarClosed ys P ∧ ConvexDual P ∧ IsFace C P }
  let p0 : Pack := ⟨C, hC_sub, hC_ne, hC_cl, hC_conv, ⟨fun _ h => h, fun _ _ hF hG _ _ _ _ => ⟨hF, hG⟩⟩⟩
  let stepPack (k : Nat) (pk : Pack) : Pack :=
    let h := max_face_props ys hys hdense pk.1 pk.2.1 pk.2.2.1 pk.2.2.2.1 pk.2.2.2.2.1 (ys k)
    let M := R.sSup (fun r => ∃ F, pk.1 F ∧ r = F.toFun (ys k))
    ⟨fun F => pk.1 F ∧ F.toFun (ys k) = M,
      fun F hF => pk.2.1 F hF.1,
      h.1, h.2.1, h.2.2.1,
      ⟨fun F hF => pk.2.2.2.2.2.1 F hF.1,
       fun F G hCF hCG t ht0 ht1 hcomb => by
         have hpk := pk.2.2.2.2.2.2 F G hCF hCG t ht0 ht1 hcomb.1
         exact h.2.2.2.1.2 F G hpk.1 hpk.2 t ht0 ht1 hcomb⟩⟩
  let chain : Nat → Pack := Nat.rec p0 stepPack
  have hchain_sub : ∀ m n, m ≤ n → ∀ F, (chain n).1 F → (chain m).1 F := by
    intro m n hmn
    induction hmn with
    | refl => exact fun _ h => h
    | @step j _ ih => exact fun F hF => ih F hF.1
  let seq : Nat → DualFun Y := fun n => Classical.choose (chain n).2.2.1
  have hseq : ∀ n, (chain n).1 (seq n) := fun n => Classical.choose_spec (chain n).2.2.1
  rcases wstar_seq_compact ys hys hdense seq (fun n => (chain n).2.1 _ (hseq n)) with
    ⟨φ, e, hφ_strict, _, hφ_conv⟩
  have he_in : ∀ k, (chain k).1 e := fun k => by
    -- seq (φ (k + n)) ∈ chain k for all n
    have htail : ∀ n, (chain k).1 (seq (φ (k + n))) := fun n =>
      hchain_sub k (φ (k + n)) (Nat.le_trans (Nat.le_add_right k n) (strictMono_le φ hφ_strict (k + n))) _ (hseq _)
    have hconv_shift : WStarConv ys (fun n => seq (φ (k + n))) e := fun j ε hε => by
      rcases hφ_conv j ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn => hN (k + n) (by omega)⟩
    exact (chain k).2.2.2.1 _ e htail hconv_shift
  refine ⟨e, he_in 0, fun F G hCF hCG t ht0 ht1 heq => ?_⟩
  have hFG_in : ∀ k, (chain k).1 F ∧ (chain k).1 G := fun k =>
    (chain k).2.2.2.2.2.2 F G hCF hCG t ht0 ht1 (heq ▸ he_in k)
  have hFeq : ∀ k, F.toFun (ys k) = e.toFun (ys k) := fun k => by
    have h1 := (hFG_in (k + 1)).1.2
    have h2 := (he_in (k + 1)).2
    exact h1.trans h2.symm
  have hGeq : ∀ k, G.toFun (ys k) = e.toFun (ys k) := fun k => by
    have h1 := (hFG_in (k + 1)).2.2
    have h2 := (he_in (k + 1)).2
    exact h1.trans h2.symm
  exact ⟨wstar_eq_of_dense ys hdense hFeq, wstar_eq_of_dense ys hdense hGeq⟩

def WStarClosure (ys : Nat → Y.carrier) (A : DualFun Y → Prop) : DualFun Y → Prop :=
  fun F => ∀ N r, 0 < r → ∃ G, A G ∧ WStarNbhd ys F N r G

theorem subset_wstarClosure (ys : Nat → Y.carrier) (A : DualFun Y → Prop) :
    ∀ F, A F → WStarClosure ys A F := fun F hAF N r hr =>
  ⟨F, hAF, fun k _ => by rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hr⟩

theorem wstarClosure_closed (ys : Nat → Y.carrier) (A : DualFun Y → Prop) :
    WStarClosed ys (WStarClosure ys A) := by
  intro seq F hseq hconv N r hr
  let r2 := r * R.inv 2
  have hr2 : 0 < r2 := R.mul_pos hr (R.inv_pos R.zero_lt_two)
  have hex : ∀ m : Nat, ∃ M : Nat, ∀ n, M ≤ n → ∀ k, k < m →
      R.abs ((seq n).toFun (ys k) - F.toFun (ys k)) < r2 := by
    intro m
    induction m with
    | zero => exact ⟨0, fun _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
    | succ m ih =>
      rcases ih with ⟨M₁, hM₁⟩
      rcases hconv m r2 hr2 with ⟨M₂, hM₂⟩
      refine ⟨Nat.max M₁ M₂, fun n hn k hk => ?_⟩
      by_cases hlt : k < m
      · exact hM₁ n (Nat.le_trans (Nat.le_max_left M₁ M₂) hn) k hlt
      · have hk_eq : k = m := by omega
        rw [hk_eq]; exact hM₂ n (Nat.le_trans (Nat.le_max_right M₁ M₂) hn)
  rcases hex N with ⟨M, hM⟩
  rcases hseq M N r2 hr2 with ⟨G, hAG, hGnb⟩
  refine ⟨G, hAG, fun k hk => ?_⟩
  have h1 := hGnb k hk
  have h2 := hM M (Nat.le_refl M) k hk
  have hdecomp : G.toFun (ys k) - F.toFun (ys k) =
      (G.toFun (ys k) - (seq M).toFun (ys k)) + ((seq M).toFun (ys k) - F.toFun (ys k)) := by
    simp only [R.sub_def]
    rw [R.add_assoc (G.toFun (ys k)), ← R.add_assoc (-((seq M).toFun (ys k))), R.neg_add_cancel, R.zero_add]
  rw [hdecomp]
  have hlt := R.add_lt_add h1 h2
  rw [half_add_half] at hlt
  exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

def WStarClosedConvHull (ys : Nat → Y.carrier) (A : DualFun Y → Prop) : DualFun Y → Prop :=
  fun F => ∀ K : DualFun Y → Prop, WStarClosed ys K → ConvexDual K → (∀ G, A G → K G) → K F

theorem subset_wstarClosedConvHull (ys : Nat → Y.carrier) (A : DualFun Y → Prop) :
    ∀ F, A F → WStarClosedConvHull ys A F := fun _ hAF _ _ _ hAK => hAK _ hAF

theorem wstarClosedConvHull_closed (ys : Nat → Y.carrier) (A : DualFun Y → Prop) :
    WStarClosed ys (WStarClosedConvHull ys A) :=
  fun seq F hseq hconv K hKcl hKconv hAK => hKcl seq F (fun n => hseq n K hKcl hKconv hAK) hconv

theorem wstarClosedConvHull_convex (ys : Nat → Y.carrier) (A : DualFun Y → Prop) :
    ConvexDual (WStarClosedConvHull ys A) :=
  fun F G hF hG t ht0 ht1 K hKcl hKconv hAK =>
    hKconv F G (hF K hKcl hKconv hAK) (hG K hKcl hKconv hAK) t ht0 ht1

theorem wstarClosedConvHull_le (ys : Nat → Y.carrier) {A K : DualFun Y → Prop}
    (hKcl : WStarClosed ys K) (hKconv : ConvexDual K) (hAK : ∀ G, A G → K G) :
    ∀ F, WStarClosedConvHull ys A F → K F :=
  fun _ hF => hF K hKcl hKconv hAK

/-- Krein-Milman Theorem for weak*-closed convex subsets of B_{Y*}. -/
theorem krein_milman (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (K : DualFun Y → Prop) (hK_sub : ∀ F, K F → DualFun.norm F ≤ 1)
    (hK_cl : WStarClosed ys K) (hK_conv : ConvexDual K) :
    ∀ F, K F → WStarClosedConvHull ys (IsExtreme K) F := by
  intro F hKF
  exact Classical.byContradiction fun hnot => by
    let H := WStarClosedConvHull ys (IsExtreme K)
    have hH_sub : ∀ G, H G → K G :=
      wstarClosedConvHull_le ys hK_cl hK_conv (fun _ h => h.1)
    have hH_ne : ∃ G, H G := by
      rcases wstar_exists_extreme ys hys hdense K hK_sub ⟨F, hKF⟩ hK_cl hK_conv with ⟨e0, he0⟩
      exact ⟨e0, subset_wstarClosedConvHull ys (IsExtreme K) e0 he0⟩
    rcases wstar_separate ys hys hdense H (fun G hG => hK_sub G (hH_sub G hG))
        hH_ne (wstarClosedConvHull_closed ys _) (wstarClosedConvHull_convex ys _) F hnot with
      ⟨y, α, hα_le, hα_lt⟩
    have hm := max_face_props ys hys hdense K hK_sub ⟨F, hKF⟩ hK_cl hK_conv y
    let M := R.sSup (fun r => ∃ G, K G ∧ r = G.toFun y)
    let Face := fun G => K G ∧ G.toFun y = M
    rcases wstar_exists_extreme ys hys hdense Face (fun G hG => hK_sub G hG.1)
        hm.1 hm.2.1 hm.2.2.1 with ⟨e, he_ext⟩
    have he_Kext : IsExtreme K e := by
      refine ⟨he_ext.1.1, fun G₁ G₂ hG₁ hG₂ t ht0 ht1 heq => ?_⟩
      have hface := hm.2.2.2.1.2 G₁ G₂ hG₁ hG₂ t ht0 ht1 (heq ▸ he_ext.1)
      exact he_ext.2 G₁ G₂ hface.1 hface.2 t ht0 ht1 heq
    have he_H : H e := subset_wstarClosedConvHull ys (IsExtreme K) e he_Kext
    have h1 : e.toFun y ≤ α := hα_le e he_H
    have h2 : α < M := R.lt_of_lt_of_le hα_lt (hm.2.2.2.2 F hKF)
    rw [he_ext.1.2] at h1
    exact R.not_le_of_lt h2 h1

/-- Convex hull of two nonempty weak*-closed convex subsets of B_{Y*}. -/
def CoTwo (K₁ K₂ : DualFun Y → Prop) : DualFun Y → Prop :=
  fun F => ∃ F₁ F₂ t, K₁ F₁ ∧ K₂ F₂ ∧ 0 ≤ t ∧ t ≤ 1 ∧
    F = DualFun.add (DualFun.smul (1 - t) F₁) (DualFun.smul t F₂)

theorem coTwo_left {K₁ K₂ : DualFun Y → Prop} (hK₂ : ∃ G, K₂ G) {F : DualFun Y} (hF : K₁ F) :
    CoTwo K₁ K₂ F := by
  rcases hK₂ with ⟨G, hG⟩
  refine ⟨F, G, 0, hF, hG, R.le_refl 0, R.le_of_lt R.zero_lt_one, ?_⟩
  apply DualFun.ext; intro y
  show F.toFun y = (1 - 0) * F.toFun y + 0 * G.toFun y
  rw [R.sub_def, R.neg_zero, R.add_zero, R.one_mul, R.zero_mul, R.add_zero]

theorem coTwo_right {K₁ K₂ : DualFun Y → Prop} (hK₁ : ∃ G, K₁ G) {F : DualFun Y} (hF : K₂ F) :
    CoTwo K₁ K₂ F := by
  rcases hK₁ with ⟨G, hG⟩
  refine ⟨G, F, 1, hG, hF, R.le_of_lt R.zero_lt_one, R.le_refl 1, ?_⟩
  apply DualFun.ext; intro y
  show F.toFun y = (1 - 1) * G.toFun y + 1 * F.toFun y
  rw [R.sub_self, R.zero_mul, R.one_mul, R.zero_add]

theorem coTwo_convex {K₁ K₂ : DualFun Y → Prop} (h₁ : ConvexDual K₁) (h₂ : ConvexDual K₂) :
    ConvexDual (CoTwo K₁ K₂) := by
  rintro F G ⟨F₁, F₂, a, hF₁, hF₂, ha0, ha1, rfl⟩ ⟨G₁, G₂, b, hG₁, hG₂, hb0, hb1, rfl⟩ s hs0 hs1
  -- (1-s)((1-a)F₁ + a F₂) + s((1-b)G₁ + b G₂) = (1 - c) H₁ + c H₂ where c = (1-s)a + s b
  let c := (1 - s) * a + s * b
  have h1s : 0 ≤ 1 - s := R.sub_nonneg.mpr hs1
  have h1a : 0 ≤ 1 - a := R.sub_nonneg.mpr ha1
  have h1b : 0 ≤ 1 - b := R.sub_nonneg.mpr hb1
  have hc0 : 0 ≤ c := by
    have := R.add_le_add (R.mul_nonneg h1s ha0) (R.mul_nonneg hs0 hb0)
    rw [R.add_zero] at this; exact this
  have hc1 : c ≤ 1 := by
    have h1 := R.mul_le_mul_of_nonneg_left ha1 h1s
    have h2 := R.mul_le_mul_of_nonneg_left hb1 hs0
    rw [R.mul_one] at h1 h2
    have h3 := R.add_le_add h1 h2
    rw [R.sub_add_cancel] at h3; exact h3
  have h1c_eq : 1 - c = (1 - s) * (1 - a) + s * (1 - b) := by
    show 1 - ((1 - s) * a + s * b) = (1 - s) * (1 - a) + s * (1 - b)
    rw [R.mul_sub, R.mul_sub, R.mul_one, R.mul_one]
    simp only [R.sub_def, R.neg_add]
    have hsum1 : (1 - s) + s = 1 := R.sub_add_cancel 1 s
    conv => rhs; rw [R.add_assoc (1 + -s), ← R.add_assoc (-((1 + -s) * a)) s,
      R.add_comm (-((1 + -s) * a)) s, R.add_assoc s, ← R.add_assoc (1 + -s) s]
    have h1s' : 1 + -s + s = 1 := R.sub_add_cancel 1 s
    rw [h1s']
  -- Pick H₁ ∈ K₁, H₂ ∈ K₂
  have ⟨H₁, hH₁, hH₁_eq⟩ : ∃ H₁, K₁ H₁ ∧ ∀ y,
      (1 - s) * ((1 - a) * F₁.toFun y) + s * ((1 - b) * G₁.toFun y) = (1 - c) * H₁.toFun y := by
    by_cases h0 : 1 - c = 0
    · have h1 : (1 - s) * (1 - a) = 0 ∧ s * (1 - b) = 0 := by
        have hp1 := R.mul_nonneg h1s h1a
        have hp2 := R.mul_nonneg hs0 h1b
        have hsum0 : (1 - s) * (1 - a) + s * (1 - b) = 0 := h1c_eq.symm.trans h0
        refine ⟨R.le_antisymm ?_ hp1, R.le_antisymm ?_ hp2⟩
        · have := R.add_le_add_left hp2 ((1 - s) * (1 - a)); rw [R.add_zero, hsum0] at this; exact this
        · have := R.add_le_add_right hp1 (s * (1 - b)); rw [R.zero_add, hsum0] at this; exact this
      refine ⟨F₁, hF₁, fun y => ?_⟩
      rw [h0, R.zero_mul, ← R.mul_assoc, ← R.mul_assoc, h1.1, h1.2, R.zero_mul, R.zero_mul, R.add_zero]
    · have hpos : 0 < 1 - c := R.lt_iff_le_and_ne.mpr ⟨R.sub_nonneg.mpr hc1, fun h => h0 h.symm⟩
      let u := s * (1 - b) * R.inv (1 - c)
      have hu0 : 0 ≤ u := R.mul_nonneg (R.mul_nonneg hs0 h1b) (R.le_of_lt (R.inv_pos hpos))
      have hu1 : u ≤ 1 := by
        have hle : s * (1 - b) ≤ 1 - c := by
          rw [h1c_eq]; have := R.add_le_add_right (R.mul_nonneg h1s h1a) (s * (1 - b)); rw [R.zero_add] at this; exact this
        have := R.mul_le_mul_of_nonneg_right hle (R.le_of_lt (R.inv_pos hpos))
        rw [R.mul_inv_cancel h0] at this; exact this
      refine ⟨DualFun.add (DualFun.smul (1 - u) F₁) (DualFun.smul u G₁), h₁ F₁ G₁ hF₁ hG₁ u hu0 hu1, fun y => ?_⟩
      show (1 - s) * ((1 - a) * F₁.toFun y) + s * ((1 - b) * G₁.toFun y) =
           (1 - c) * ((1 - u) * F₁.toFun y + u * G₁.toFun y)
      have hcu : (1 - c) * u = s * (1 - b) := by
        show (1 - c) * (s * (1 - b) * R.inv (1 - c)) = s * (1 - b)
        rw [R.mul_comm (1 - c), R.mul_assoc, R.inv_mul_cancel h0, R.mul_one]
      have hc1u : (1 - c) * (1 - u) = (1 - s) * (1 - a) := by
        rw [R.mul_sub, R.mul_one, hcu, h1c_eq, R.add_sub_cancel]
      rw [R.left_distrib, ← R.mul_assoc (1 - c) (1 - u), ← R.mul_assoc (1 - c) u,
          hc1u, hcu, R.mul_assoc, R.mul_assoc]
  have ⟨H₂, hH₂, hH₂_eq⟩ : ∃ H₂, K₂ H₂ ∧ ∀ y,
      (1 - s) * (a * F₂.toFun y) + s * (b * G₂.toFun y) = c * H₂.toFun y := by
    by_cases h0 : c = 0
    · have h1 : (1 - s) * a = 0 ∧ s * b = 0 := by
        have hp1 := R.mul_nonneg h1s ha0
        have hp2 := R.mul_nonneg hs0 hb0
        refine ⟨R.le_antisymm ?_ hp1, R.le_antisymm ?_ hp2⟩
        · have := R.add_le_add_left hp2 ((1 - s) * a); rw [R.add_zero] at this; exact R.le_trans this (h0 ▸ R.le_refl 0)
        · have := R.add_le_add_right hp1 (s * b); rw [R.zero_add] at this; exact R.le_trans this (h0 ▸ R.le_refl 0)
      refine ⟨F₂, hF₂, fun y => ?_⟩
      rw [h0, R.zero_mul, ← R.mul_assoc, ← R.mul_assoc, h1.1, h1.2, R.zero_mul, R.zero_mul, R.add_zero]
    · have hpos : 0 < c := R.lt_iff_le_and_ne.mpr ⟨hc0, fun h => h0 h.symm⟩
      let v := s * b * R.inv c
      have hv0 : 0 ≤ v := R.mul_nonneg (R.mul_nonneg hs0 hb0) (R.le_of_lt (R.inv_pos hpos))
      have hv1 : v ≤ 1 := by
        have hle : s * b ≤ c := by
          have := R.add_le_add_right (R.mul_nonneg h1s ha0) (s * b); rw [R.zero_add] at this; exact this
        have := R.mul_le_mul_of_nonneg_right hle (R.le_of_lt (R.inv_pos hpos))
        rw [R.mul_inv_cancel h0] at this; exact this
      refine ⟨DualFun.add (DualFun.smul (1 - v) F₂) (DualFun.smul v G₂), h₂ F₂ G₂ hF₂ hG₂ v hv0 hv1, fun y => ?_⟩
      show (1 - s) * (a * F₂.toFun y) + s * (b * G₂.toFun y) =
           c * ((1 - v) * F₂.toFun y + v * G₂.toFun y)
      have hcv : c * v = s * b := by
        show c * (s * b * R.inv c) = s * b
        rw [R.mul_comm c, R.mul_assoc, R.inv_mul_cancel h0, R.mul_one]
      have hc1v : c * (1 - v) = (1 - s) * a := by
        rw [R.mul_sub, R.mul_one, hcv]; exact R.add_sub_cancel _ _
      rw [R.left_distrib, ← R.mul_assoc c (1 - v), ← R.mul_assoc c v,
          hc1v, hcv, R.mul_assoc, R.mul_assoc]
  refine ⟨H₁, H₂, c, hH₁, hH₂, hc0, hc1, DualFun.ext fun y => ?_⟩
  show (1 - s) * ((1 - a) * F₁.toFun y + a * F₂.toFun y) + s * ((1 - b) * G₁.toFun y + b * G₂.toFun y) =
       (1 - c) * H₁.toFun y + c * H₂.toFun y
  rw [← hH₁_eq y, ← hH₂_eq y, R.left_distrib, R.left_distrib]
  calc (1 - s) * ((1 - a) * F₁.toFun y) + (1 - s) * (a * F₂.toFun y) +
       (s * ((1 - b) * G₁.toFun y) + s * (b * G₂.toFun y))
      = (1 - s) * ((1 - a) * F₁.toFun y) + ((1 - s) * (a * F₂.toFun y) +
        (s * ((1 - b) * G₁.toFun y) + s * (b * G₂.toFun y))) := R.add_assoc _ _ _
    _ = (1 - s) * ((1 - a) * F₁.toFun y) + (s * ((1 - b) * G₁.toFun y) +
        ((1 - s) * (a * F₂.toFun y) + s * (b * G₂.toFun y))) := by
        congr 1; rw [← R.add_assoc, R.add_comm ((1 - s) * (a * F₂.toFun y)), R.add_assoc]
    _ = _ := (R.add_assoc _ _ _).symm

theorem coTwo_wstar_closed (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    {K₁ K₂ : DualFun Y → Prop}
    (h₁_sub : ∀ F, K₁ F → DualFun.norm F ≤ 1) (h₂_sub : ∀ F, K₂ F → DualFun.norm F ≤ 1)
    (h₁_cl : WStarClosed ys K₁) (h₂_cl : WStarClosed ys K₂) :
    WStarClosed ys (CoTwo K₁ K₂) := by
  intro seq F hseq hconv
  let F₁ : Nat → DualFun Y := fun n => Classical.choose (hseq n)
  let F₂ : Nat → DualFun Y := fun n => Classical.choose (Classical.choose_spec (hseq n))
  let t : Nat → R := fun n => Classical.choose (Classical.choose_spec (Classical.choose_spec (hseq n)))
  have hspec : ∀ n, K₁ (F₁ n) ∧ K₂ (F₂ n) ∧ 0 ≤ t n ∧ t n ≤ 1 ∧
      seq n = DualFun.add (DualFun.smul (1 - t n) (F₁ n)) (DualFun.smul (t n) (F₂ n)) :=
    fun n => Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hseq n)))
  -- Extract convergent subsequence of t, then F₁, then F₂
  rcases bolzano_weierstrass t 0 1 (R.le_of_lt R.zero_lt_one) (fun n => ⟨(hspec n).2.2.1, (hspec n).2.2.2.1⟩) with
    ⟨φ₁, tstar, hφ₁, ht0, ht1, ht_conv⟩
  rcases wstar_seq_compact ys hys hdense (fun n => F₁ (φ₁ n)) (fun n => h₁_sub _ (hspec (φ₁ n)).1) with
    ⟨φ₂, G₁, hφ₂, hG₁_norm, hG₁_conv⟩
  rcases wstar_seq_compact ys hys hdense (fun n => F₂ (φ₁ (φ₂ n))) (fun n => h₂_sub _ (hspec (φ₁ (φ₂ n))).2.1) with
    ⟨φ₃, G₂, hφ₃, hG₂_norm, hG₂_conv⟩
  let φ : Nat → Nat := fun n => φ₁ (φ₂ (φ₃ n))
  have hφ_strict : ∀ n, φ n < φ (n + 1) := fun n => by
    have h3 : φ₃ n < φ₃ (n + 1) := hφ₃ n
    have h2 : φ₂ (φ₃ n) < φ₂ (φ₃ (n + 1)) :=
      Nat.lt_of_lt_of_le (hφ₂ (φ₃ n)) (strictMono_mono φ₂ hφ₂ h3)
    exact Nat.lt_of_lt_of_le (hφ₁ (φ₂ (φ₃ n))) (strictMono_mono φ₁ hφ₁ h2)
  have hG₁_K₁ : K₁ G₁ := h₁_cl (fun n => F₁ (φ n)) G₁ (fun n => (hspec (φ n)).1)
    (fun k => tendstoR_subseq (hG₁_conv k) φ₃ hφ₃)
  have hG₂_K₂ : K₂ G₂ := h₂_cl (fun n => F₂ (φ n)) G₂ (fun n => (hspec (φ n)).2.1) hG₂_conv
  have ht_conv' : TendstoR (fun n => t (φ n)) tstar := by
    have h23 : ∀ n, φ₂ (φ₃ n) < φ₂ (φ₃ (n + 1)) := fun n =>
      Nat.lt_of_lt_of_le (hφ₂ (φ₃ n)) (strictMono_mono φ₂ hφ₂ (hφ₃ n))
    exact tendstoR_subseq ht_conv (fun n => φ₂ (φ₃ n)) h23
  refine ⟨G₁, G₂, tstar, hG₁_K₁, hG₂_K₂, ht0, ht1, ?_⟩
  apply wstar_eq_of_dense ys hdense
  intro k
  apply tendstoR_unique (tendstoR_subseq (hconv k) φ hφ_strict)
  -- Show (seq (φ n))(ys k) = (1 - t(φ n)) F₁(φ n)(ys k) + t(φ n) F₂(φ n)(ys k) → (1 - tstar) G₁(ys k) + tstar G₂(ys k)
  intro ε hε
  have h4pos : (0 : R) < 2 * 2 := R.mul_pos R.zero_lt_two R.zero_lt_two
  let δ := ε * R.inv (2 * 2)
  have hδ : 0 < δ := R.mul_pos hε (R.inv_pos h4pos)
  rcases ht_conv' δ hδ with ⟨N₁, hN₁⟩
  rcases tendstoR_subseq (hG₁_conv k) φ₃ hφ₃ δ hδ with ⟨N₂, hN₂⟩
  rcases hG₂_conv k δ hδ with ⟨N₃, hN₃⟩
  refine ⟨Nat.max N₁ (Nat.max N₂ N₃), fun n hn => ?_⟩
  dsimp only
  have hseq_eq : (seq (φ n)).toFun (ys k) =
      (1 - t (φ n)) * (F₁ (φ n)).toFun (ys k) + t (φ n) * (F₂ (φ n)).toFun (ys k) := by
    rw [(hspec (φ n)).2.2.2.2]; rfl
  rw [hseq_eq]
  show R.abs (((1 - t (φ n)) * (F₁ (φ n)).toFun (ys k) + t (φ n) * (F₂ (φ n)).toFun (ys k)) -
              ((1 - tstar) * G₁.toFun (ys k) + tstar * G₂.toFun (ys k))) < ε
  have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN₂ n (Nat.le_trans (Nat.le_trans (Nat.le_max_left N₂ N₃) (Nat.le_max_right N₁ _)) hn)
  have h3 := hN₃ n (Nat.le_trans (Nat.le_trans (Nat.le_max_right N₂ N₃) (Nat.le_max_right N₁ _)) hn)
  dsimp only at h1 h2 h3
  -- Bound |((1-tn)a + tn b) - ((1-t*)a* + t* b*)| ≤ |1-tn|*|a-a*| + |tn-t*|*|a*| + |tn|*|b-b*| + |tn-t*|*|b*| < 4δ = ε
  have hprod : ∀ x x' y y' : R, x * y - x' * y' = x * (y - y') + (x - x') * y' := fun x x' y y' => by
    rw [R.mul_sub, R.sub_mul]
    simp only [R.sub_def]
    rw [R.add_assoc (x * y), ← R.add_assoc (-(x * y')) (x * y'), R.neg_add_cancel, R.zero_add]
  have hdecomp : ((1 - t (φ n)) * (F₁ (φ n)).toFun (ys k) + t (φ n) * (F₂ (φ n)).toFun (ys k)) -
      ((1 - tstar) * G₁.toFun (ys k) + tstar * G₂.toFun (ys k)) =
      ((1 - t (φ n)) * ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k)) +
       ((1 - t (φ n)) - (1 - tstar)) * G₁.toFun (ys k)) +
      (t (φ n) * ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k)) +
       (t (φ n) - tstar) * G₂.toFun (ys k)) := by
    rw [← hprod, ← hprod]
    have h4add : ∀ a b c d : R, (a + b) - (c + d) = (a - c) + (b - d) := fun a b c d => by
      simp only [R.sub_def, R.neg_add]
      rw [R.add_assoc a, ← R.add_assoc b (-c), R.add_comm b (-c), R.add_assoc (-c), ← R.add_assoc]
    exact h4add _ _ _ _
  rw [hdecomp]
  have htn0 : 0 ≤ t (φ n) := (hspec (φ n)).2.2.1
  have htn1 : t (φ n) ≤ 1 := (hspec (φ n)).2.2.2.1
  have h1tn0 : 0 ≤ 1 - t (φ n) := R.sub_nonneg.mpr htn1
  have h1tn1 : 1 - t (φ n) ≤ 1 := by
    have := R.add_le_add_left (R.neg_le_neg htn0) 1; rw [R.neg_zero, R.add_zero] at this; exact this
  have hG1k : R.abs (G₁.toFun (ys k)) ≤ 1 := R.le_trans (DualFun.le_norm G₁ (hys k)) hG₁_norm
  have hG2k : R.abs (G₂.toFun (ys k)) ≤ 1 := R.le_trans (DualFun.le_norm G₂ (hys k)) hG₂_norm
  have hsub1t : R.abs ((1 - t (φ n)) - (1 - tstar)) = R.abs (t (φ n) - tstar) := by
    rw [← R.abs_neg]; congr 1
    simp only [R.sub_def, R.neg_add, R.neg_neg]
    rw [R.add_comm (-(1 : R)) (t (φ n)), R.add_assoc (t (φ n)), ← R.add_assoc (-(1 : R)) (1 : R),
        R.neg_add_cancel, R.zero_add]
  have hb1 : R.abs ((1 - t (φ n)) * ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k))) < δ := by
    rw [R.abs_mul, R.abs_of_nonneg h1tn0]
    have ha := R.mul_le_mul_of_nonneg_right h1tn1 (R.abs_nonneg ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k)))
    rw [R.one_mul] at ha; exact R.lt_of_le_of_lt ha h2
  have hb2 : R.abs (((1 - t (φ n)) - (1 - tstar)) * G₁.toFun (ys k)) < δ := by
    rw [R.abs_mul, hsub1t]
    have ha := R.mul_le_mul_of_nonneg_left hG1k (R.abs_nonneg (t (φ n) - tstar))
    rw [R.mul_one] at ha; exact R.lt_of_le_of_lt ha h1
  have hb3 : R.abs (t (φ n) * ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k))) < δ := by
    rw [R.abs_mul, R.abs_of_nonneg htn0]
    have ha := R.mul_le_mul_of_nonneg_right htn1 (R.abs_nonneg ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k)))
    rw [R.one_mul] at ha; exact R.lt_of_le_of_lt ha h3
  have hb4 : R.abs ((t (φ n) - tstar) * G₂.toFun (ys k)) < δ := by
    rw [R.abs_mul]
    have ha := R.mul_le_mul_of_nonneg_left hG2k (R.abs_nonneg (t (φ n) - tstar))
    rw [R.mul_one] at ha; exact R.lt_of_le_of_lt ha h1
  have htri : R.abs (((1 - t (φ n)) * ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k)) +
       ((1 - t (φ n)) - (1 - tstar)) * G₁.toFun (ys k)) +
      (t (φ n) * ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k)) +
       (t (φ n) - tstar) * G₂.toFun (ys k))) < (δ + δ) + (δ + δ) := by
    have t1 := R.abs_add
      ((1 - t (φ n)) * ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k)) +
       ((1 - t (φ n)) - (1 - tstar)) * G₁.toFun (ys k))
      (t (φ n) * ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k)) +
       (t (φ n) - tstar) * G₂.toFun (ys k))
    have t2 := R.abs_add
      ((1 - t (φ n)) * ((F₁ (φ n)).toFun (ys k) - G₁.toFun (ys k)))
      (((1 - t (φ n)) - (1 - tstar)) * G₁.toFun (ys k))
    have t3 := R.abs_add
      (t (φ n) * ((F₂ (φ n)).toFun (ys k) - G₂.toFun (ys k)))
      ((t (φ n) - tstar) * G₂.toFun (ys k))
    exact R.lt_of_le_of_lt (R.le_trans t1 (R.add_le_add t2 t3))
      (R.add_lt_add (R.add_lt_add hb1 hb2) (R.add_lt_add hb3 hb4))
  have h4δ : (δ + δ) + (δ + δ) = ε := by
    rw [add_self_eq_two_mul δ, add_self_eq_two_mul (2 * δ), ← R.mul_assoc 2 2 δ]
    change (2 * 2) * (ε * R.inv (2 * 2)) = ε
    rw [R.mul_comm (2 * 2) (ε * _), R.mul_assoc,
        R.inv_mul_cancel (R.lt_iff_le_and_ne.mp h4pos).2.symm, R.mul_one]
  rw [h4δ] at htri; exact htri

/-- Milman's Converse for B_{Y*}: if A ⊆ B_{Y*} is weak*-closed and e is an extreme point
    of B_{Y*} not in A, then e ∉ WStarClosedConvHull ys A. -/
theorem milman_converse (ys : Nat → Y.carrier)
    (hys : ∀ k, Y.norm (ys k) ≤ 1)
    (hdense : ∀ y, Y.norm y ≤ 1 → ∀ ε : R, 0 < ε → ∃ k, Y.norm (Y.sub y (ys k)) < ε)
    (A : DualFun Y → Prop) (hA_sub : ∀ F, A F → DualFun.norm F ≤ 1)
    (hA_cl : WStarClosed ys A)
    (e : DualFun Y) (he_ext : IsExtreme (fun F => DualFun.norm F ≤ 1) e) (hne : ¬ A e) :
    ¬ WStarClosedConvHull ys A e := by
  -- Step 1: Separate e from A on finitely many coordinates ys 0..N-1
  have ⟨N, η, hη_pos, hsep_N⟩ :
      ∃ (N : Nat) (η : R), 0 < η ∧ ∀ F, A F → ∃ k : Fin N, η ≤ R.abs (F.toFun (ys k.val) - e.toFun (ys k.val)) := by
    exact Classical.byContradiction fun hno => by
      have hall : ∀ n : Nat, ∃ F, A F ∧ ∀ k : Fin n, R.abs (F.toFun (ys k.val) - e.toFun (ys k.val)) < halfPow n :=
        fun n => Classical.byContradiction fun hno2 =>
          hno ⟨n, halfPow n, halfPow_pos n, fun F hAF =>
            Classical.byContradiction fun hno3 =>
              hno2 ⟨F, hAF, fun k => R.lt_of_not_le fun hge => hno3 ⟨k, hge⟩⟩⟩
      let seq : Nat → DualFun Y := fun n => Classical.choose (hall n)
      have hseqA : ∀ n, A (seq n) := fun n => (Classical.choose_spec (hall n)).1
      have hseqlt : ∀ n (k : Fin n), R.abs ((seq n).toFun (ys k.val) - e.toFun (ys k.val)) < halfPow n :=
        fun n => (Classical.choose_spec (hall n)).2
      have hconv : WStarConv ys seq e := fun k ε hε => by
        rcases exists_halfPow_lt hε with ⟨M, hM⟩
        refine ⟨Nat.max M (k + 1), fun n hn => ?_⟩
        have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_max_right M (k + 1)) hn)
        have hle := hseqlt n ⟨k, hkn⟩
        have hhp : halfPow n ≤ halfPow M := halfPow_anti (Nat.le_trans (Nat.le_max_left M (k + 1)) hn)
        exact R.lt_trans hle (R.lt_of_le_of_lt hhp hM)
      exact hne (hA_cl seq e hseqA hconv)
  -- Helper: join two weak*-closed convex subsets of B_{Y*} avoiding e (handling emptiness!)
  have hjoin : ∀ (C₁ C₂ : DualFun Y → Prop),
      (∀ F, C₁ F → DualFun.norm F ≤ 1) → WStarClosed ys C₁ → ConvexDual C₁ → ¬ C₁ e →
      (∀ F, C₂ F → DualFun.norm F ≤ 1) → WStarClosed ys C₂ → ConvexDual C₂ → ¬ C₂ e →
      ∃ K : DualFun Y → Prop,
        (∀ F, K F → DualFun.norm F ≤ 1) ∧ WStarClosed ys K ∧ ConvexDual K ∧ ¬ K e ∧
        (∀ F, C₁ F ∨ C₂ F → K F) := by
    intro C₁ C₂ h1s h1cl h1cv h1e h2s h2cl h2cv h2e
    by_cases h1ne : ∃ F, C₁ F
    · by_cases h2ne : ∃ F, C₂ F
      · refine ⟨CoTwo C₁ C₂, ?_, coTwo_wstar_closed ys hys hdense h1s h2s h1cl h2cl,
                coTwo_convex h1cv h2cv, ?_, fun F h => ?_⟩
        · rintro F ⟨F₁, F₂, t, hF₁, hF₂, ht0, ht1, rfl⟩
          apply DualFun.norm_le; intro y hy
          show R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y) ≤ 1
          have h1 := R.le_trans (DualFun.le_norm F₁ hy) (h1s F₁ hF₁)
          have h2 := R.le_trans (DualFun.le_norm F₂ hy) (h2s F₂ hF₂)
          have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
          calc R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y)
              ≤ R.abs ((1 - t) * F₁.toFun y) + R.abs (t * F₂.toFun y) := R.abs_add _ _
            _ = (1 - t) * R.abs (F₁.toFun y) + t * R.abs (F₂.toFun y) := by
                rw [R.abs_mul, R.abs_mul, R.abs_of_nonneg h1t, R.abs_of_nonneg ht0]
            _ ≤ (1 - t) * 1 + t * 1 :=
                R.add_le_add (R.mul_le_mul_of_nonneg_left h1 h1t) (R.mul_le_mul_of_nonneg_left h2 ht0)
            _ = 1 := by rw [R.mul_one, R.mul_one, R.sub_add_cancel]
        · rintro ⟨F₁, F₂, t, hF₁, hF₂, ht0, ht1, heq⟩
          rcases R.lt_trichotomy 0 t with htpos | rfl | htneg
          · rcases R.lt_trichotomy t 1 with htlt1 | rfl | htgt1
            · have hFe := he_ext.2 F₁ F₂ (h1s F₁ hF₁) (h2s F₂ hF₂) t htpos htlt1 heq
              exact h1e (hFe.1 ▸ hF₁)
            · have hGe : F₂ = e := by
                apply DualFun.ext; intro y
                have h := congrArg (fun f : DualFun Y => f.toFun y) heq
                show F₂.toFun y = e.toFun y
                have : e.toFun y = (1 - 1) * F₁.toFun y + 1 * F₂.toFun y := h
                rw [R.sub_self, R.zero_mul, R.one_mul, R.zero_add] at this; exact this.symm
              exact h2e (hGe ▸ hF₂)
            · exact R.not_le_of_lt htgt1 ht1
          · have hFe : F₁ = e := by
              apply DualFun.ext; intro y
              have h := congrArg (fun f : DualFun Y => f.toFun y) heq
              have : e.toFun y = (1 - 0) * F₁.toFun y + 0 * F₂.toFun y := h
              rw [R.sub_def, R.neg_zero, R.add_zero, R.one_mul, R.zero_mul, R.add_zero] at this; exact this.symm
            exact h1e (hFe ▸ hF₁)
          · exact R.not_le_of_lt htneg ht0
        · rcases h with h1 | h2
          · exact coTwo_left h2ne h1
          · exact coTwo_right h1ne h2
      · refine ⟨C₁, h1s, h1cl, h1cv, h1e, fun F h => ?_⟩
        rcases h with h1 | h2
        · exact h1
        · exact absurd ⟨F, h2⟩ h2ne
    · refine ⟨C₂, h2s, h2cl, h2cv, h2e, fun F h => ?_⟩
      rcases h with h1 | h2
      · exact absurd ⟨F, h1⟩ h1ne
      · exact h2
  -- Build K containing all half-spaces H+_k, H-_k for k < N by induction on N
  have hbuild : ∀ m : Nat, ∃ K : DualFun Y → Prop,
      (∀ F, K F → DualFun.norm F ≤ 1) ∧ WStarClosed ys K ∧ ConvexDual K ∧ ¬ K e ∧
      (∀ F, DualFun.norm F ≤ 1 → (∃ k : Fin m, η ≤ R.abs (F.toFun (ys k.val) - e.toFun (ys k.val))) → K F) := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ => False, fun _ h => False.elim h, fun _ _ h _ => h 0,
              fun _ _ h => False.elim h, fun h => h, fun _ _ ⟨k, _⟩ => absurd k.isLt (Nat.not_lt_zero _)⟩
    | succ m ih =>
      rcases ih with ⟨Kprev, hKs, hKcl, hKcv, hKe, hKcov⟩
      let Hp : DualFun Y → Prop := fun F => DualFun.norm F ≤ 1 ∧ e.toFun (ys m) + η ≤ F.toFun (ys m)
      let Hm : DualFun Y → Prop := fun F => DualFun.norm F ≤ 1 ∧ F.toFun (ys m) ≤ e.toFun (ys m) - η
      have hB_cl : WStarClosed ys (fun F => DualFun.norm F ≤ 1) := by
        have h := norm_ball_wstar_closed ys hys hdense (DualFun.zero Y) 1
        intro s F hs hwc
        have hs' : ∀ n, DualFun.norm ((Dual Y).sub (s n) (DualFun.zero Y)) ≤ 1 := fun n => by
          have heq : (Dual Y).sub (s n) (DualFun.zero Y) = s n := DualFun.ext fun y => by
            show (s n).toFun y + -(0 : R) = (s n).toFun y; rw [R.neg_zero, R.add_zero]
          rw [heq]; exact hs n
        have hres : DualFun.norm ((Dual Y).sub F (DualFun.zero Y)) ≤ 1 := h s F hs' hwc
        have heq : (Dual Y).sub F (DualFun.zero Y) = F := DualFun.ext fun y => by
          show F.toFun y + -(0 : R) = F.toFun y; rw [R.neg_zero, R.add_zero]
        rw [heq] at hres; exact hres
      have hB_cv : ConvexDual (Y := Y) (fun F => DualFun.norm F ≤ 1) := fun F₁ F₂ h₁ h₂ t ht0 ht1 => by
        apply DualFun.norm_le; intro y hy
        show R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y) ≤ 1
        have ha := R.le_trans (DualFun.le_norm F₁ hy) h₁
        have hb := R.le_trans (DualFun.le_norm F₂ hy) h₂
        have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
        calc R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y)
            ≤ R.abs ((1 - t) * F₁.toFun y) + R.abs (t * F₂.toFun y) := R.abs_add _ _
          _ = (1 - t) * R.abs (F₁.toFun y) + t * R.abs (F₂.toFun y) := by
              rw [R.abs_mul, R.abs_mul, R.abs_of_nonneg h1t, R.abs_of_nonneg ht0]
          _ ≤ (1 - t) * 1 + t * 1 :=
              R.add_le_add (R.mul_le_mul_of_nonneg_left ha h1t) (R.mul_le_mul_of_nonneg_left hb ht0)
          _ = 1 := by rw [R.mul_one, R.mul_one, R.sub_add_cancel]
      have hHp_cl : WStarClosed ys Hp := fun s F hs hwc => by
        refine ⟨hB_cl s F (fun n => (hs n).1) hwc, R.le_of_not_lt fun hlt => ?_⟩
        let δ := (e.toFun (ys m) + η) - F.toFun (ys m)
        rcases hwc m δ (R.sub_pos.mpr hlt) with ⟨M, hM⟩
        have h1 := hM M (Nat.le_refl M); dsimp only at h1
        have h2 := R.le_trans (R.le_abs_self ((s M).toFun (ys m) - F.toFun (ys m))) (R.le_of_lt h1)
        have h3 := R.le_trans (hs M).2 (by
          have := R.add_le_add_right h2 (F.toFun (ys m)); rw [R.sub_add_cancel] at this; exact this)
        have h4 : δ + F.toFun (ys m) = e.toFun (ys m) + η := R.sub_add_cancel _ _
        have hlt2 : (s M).toFun (ys m) < e.toFun (ys m) + η := by
          have := R.add_lt_add_right (R.lt_of_le_of_lt (R.le_abs_self _) h1) (F.toFun (ys m))
          rw [R.sub_add_cancel, h4] at this; exact this
        exact R.not_le_of_lt hlt2 (hs M).2
      have hHm_cl : WStarClosed ys Hm := fun s F hs hwc => by
        refine ⟨hB_cl s F (fun n => (hs n).1) hwc, R.le_of_not_lt fun hlt => ?_⟩
        let δ := F.toFun (ys m) - (e.toFun (ys m) - η)
        rcases hwc m δ (R.sub_pos.mpr hlt) with ⟨M, hM⟩
        have h1 := hM M (Nat.le_refl M); dsimp only at h1
        have hneg : F.toFun (ys m) - (s M).toFun (ys m) < δ := by
          have heq : R.abs (F.toFun (ys m) - (s M).toFun (ys m)) = R.abs ((s M).toFun (ys m) - F.toFun (ys m)) := by
            rw [← R.abs_neg]; congr 1; rw [R.sub_def, R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
          exact R.lt_of_le_of_lt (R.le_abs_self _) (heq ▸ h1)
        have hlt2 : e.toFun (ys m) - η < (s M).toFun (ys m) := by
          have := R.add_lt_add_right hneg ((s M).toFun (ys m) + -(δ))
          have e1 : F.toFun (ys m) - (s M).toFun (ys m) + ((s M).toFun (ys m) + -δ) = e.toFun (ys m) - η := by
            rw [← R.add_assoc, R.sub_add_cancel]
            show F.toFun (ys m) + -(F.toFun (ys m) - (e.toFun (ys m) - η)) = e.toFun (ys m) - η
            rw [R.sub_def, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          have e2 : δ + ((s M).toFun (ys m) + -δ) = (s M).toFun (ys m) := by
            rw [R.add_comm ((s M).toFun (ys m)) (-δ), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rw [e1, e2] at this; exact this
        exact R.not_le_of_lt hlt2 (hs M).2
      have hHp_cv : ConvexDual Hp := fun F₁ F₂ h₁ h₂ t ht0 ht1 => by
        refine ⟨hB_cv F₁ F₂ h₁.1 h₂.1 t ht0 ht1, ?_⟩
        show e.toFun (ys m) + η ≤ (1 - t) * F₁.toFun (ys m) + t * F₂.toFun (ys m)
        have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
        calc e.toFun (ys m) + η = (1 - t) * (e.toFun (ys m) + η) + t * (e.toFun (ys m) + η) := by
              rw [← R.right_distrib, R.sub_add_cancel, R.one_mul]
          _ ≤ (1 - t) * F₁.toFun (ys m) + t * F₂.toFun (ys m) :=
              R.add_le_add (R.mul_le_mul_of_nonneg_left h₁.2 h1t) (R.mul_le_mul_of_nonneg_left h₂.2 ht0)
      have hHm_cv : ConvexDual Hm := fun F₁ F₂ h₁ h₂ t ht0 ht1 => by
        refine ⟨hB_cv F₁ F₂ h₁.1 h₂.1 t ht0 ht1, ?_⟩
        show (1 - t) * F₁.toFun (ys m) + t * F₂.toFun (ys m) ≤ e.toFun (ys m) - η
        have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
        calc (1 - t) * F₁.toFun (ys m) + t * F₂.toFun (ys m)
            ≤ (1 - t) * (e.toFun (ys m) - η) + t * (e.toFun (ys m) - η) :=
              R.add_le_add (R.mul_le_mul_of_nonneg_left h₁.2 h1t) (R.mul_le_mul_of_nonneg_left h₂.2 ht0)
          _ = e.toFun (ys m) - η := by rw [← R.right_distrib, R.sub_add_cancel, R.one_mul]
      have hHp_e : ¬ Hp e := fun h =>
        R.not_le_of_lt (by have := R.add_lt_add_left hη_pos (e.toFun (ys m)); rw [R.add_zero] at this; exact this) h.2
      have hHm_e : ¬ Hm e := fun h =>
        R.not_le_of_lt (by have := R.add_lt_add_left (R.neg_lt_neg hη_pos) (e.toFun (ys m)); rw [R.neg_zero, R.add_zero] at this; exact this) h.2
      rcases hjoin Kprev Hp hKs hKcl hKcv hKe (fun _ h => h.1) hHp_cl hHp_cv hHp_e with
        ⟨K1, hK1s, hK1cl, hK1cv, hK1e, hK1cov⟩
      rcases hjoin K1 Hm hK1s hK1cl hK1cv hK1e (fun _ h => h.1) hHm_cl hHm_cv hHm_e with
        ⟨K2, hK2s, hK2cl, hK2cv, hK2e, hK2cov⟩
      refine ⟨K2, hK2s, hK2cl, hK2cv, hK2e, fun F hFn ⟨k, hk⟩ => ?_⟩
      by_cases hlt : k.val < m
      · exact hK2cov F (Or.inl (hK1cov F (Or.inl (hKcov F hFn ⟨⟨k.val, hlt⟩, hk⟩))))
      · have hk_eq : k.val = m := by have := k.isLt; omega
        rw [hk_eq] at hk
        rcases R.le_total 0 (F.toFun (ys m) - e.toFun (ys m)) with hnn | hnp
        · rw [R.abs_of_nonneg hnn] at hk
          have hge : e.toFun (ys m) + η ≤ F.toFun (ys m) := by
            have := R.add_le_add_left hk (e.toFun (ys m))
            rw [R.add_comm (e.toFun (ys m)) (F.toFun (ys m) - _), R.sub_add_cancel] at this; exact this
          exact hK2cov F (Or.inl (hK1cov F (Or.inr ⟨hFn, hge⟩)))
        · have habs : R.abs (F.toFun (ys m) - e.toFun (ys m)) = e.toFun (ys m) - F.toFun (ys m) := by
            rw [← R.abs_neg, R.abs_of_nonneg (R.neg_nonneg_of_nonpos hnp)]
            rw [R.sub_def, R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
          rw [habs] at hk
          have hle : F.toFun (ys m) ≤ e.toFun (ys m) - η := by
            have := R.add_le_add_right hk (F.toFun (ys m) + (-η))
            have e1 : η + (F.toFun (ys m) + -η) = F.toFun (ys m) := by
              rw [R.add_comm (F.toFun (ys m)) (-η), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            have e2 : e.toFun (ys m) - F.toFun (ys m) + (F.toFun (ys m) + -η) = e.toFun (ys m) - η := by
              rw [← R.add_assoc, R.sub_add_cancel]; rfl
            rw [e1, e2] at this; exact this
          exact hK2cov F (Or.inr ⟨hFn, hle⟩)
  rcases hbuild N with ⟨K, _, hKcl, hKcv, hKe, hKcov⟩
  intro he_hull
  exact hKe (wstarClosedConvHull_le ys hKcl hKcv (fun F hAF => hKcov F (hA_sub F hAF) (hsep_N F hAF)) e he_hull)

-- ============================================================================
-- THEOREM 2: Every separable dual space Dual Y (with Y separable & nontrivial)
--            admits a weak*-slice of diameter <= ε for every ε > 0!
-- ============================================================================

theorem separable_dual_has_small_wstar_slice (Y : NormedSpace)
    (hsepY : Separable Y) (hsepZ : Separable (Dual Y))
    (hntY : ∃ y0 : Y.carrier, Y.norm y0 ≠ 0)
    (ε : R) (hε : 0 < ε) :
    ∃ (y : Y.carrier) (δ : R),
      Y.norm y = 1 ∧ 0 < δ ∧ δ < 1 ∧
      ∀ F G : DualFun Y, DualFun.norm F ≤ 1 → DualFun.norm G ≤ 1 →
        1 - δ < F.toFun y → 1 - δ < G.toFun y →
        DualFun.norm ((Dual Y).sub F G) ≤ ε := by
  rcases exists_dense_unit_ball Y hsepY with ⟨ys, hys, hdense⟩
  rcases hsepZ with ⟨zs, hzs⟩
  let B : DualFun Y → Prop := fun F => DualFun.norm F ≤ 1
  have hB_cl : WStarClosed ys B := by
    have h := norm_ball_wstar_closed ys hys hdense (DualFun.zero Y) 1
    intro s F hs hwc
    have hs' : ∀ n, DualFun.norm ((Dual Y).sub (s n) (DualFun.zero Y)) ≤ 1 := fun n => by
      have heq : (Dual Y).sub (s n) (DualFun.zero Y) = s n := DualFun.ext fun y => by
        show (s n).toFun y + -(0 : R) = (s n).toFun y; rw [R.neg_zero, R.add_zero]
      rw [heq]; exact hs n
    have hres : DualFun.norm ((Dual Y).sub F (DualFun.zero Y)) ≤ 1 := h s F hs' hwc
    have heq : (Dual Y).sub F (DualFun.zero Y) = F := DualFun.ext fun y => by
      show F.toFun y + -(0 : R) = F.toFun y; rw [R.neg_zero, R.add_zero]
    rw [heq] at hres; exact hres
  have hB_cv : ConvexDual B := fun F₁ F₂ h₁ h₂ t ht0 ht1 => by
    apply DualFun.norm_le; intro y hy
    show R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y) ≤ 1
    have ha := R.le_trans (DualFun.le_norm F₁ hy) h₁
    have hb := R.le_trans (DualFun.le_norm F₂ hy) h₂
    have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
    calc R.abs ((1 - t) * F₁.toFun y + t * F₂.toFun y)
        ≤ R.abs ((1 - t) * F₁.toFun y) + R.abs (t * F₂.toFun y) := R.abs_add _ _
      _ = (1 - t) * R.abs (F₁.toFun y) + t * R.abs (F₂.toFun y) := by
          rw [R.abs_mul, R.abs_mul, R.abs_of_nonneg h1t, R.abs_of_nonneg ht0]
      _ ≤ (1 - t) * 1 + t * 1 :=
          R.add_le_add (R.mul_le_mul_of_nonneg_left ha h1t) (R.mul_le_mul_of_nonneg_left hb ht0)
      _ = 1 := by rw [R.mul_one, R.mul_one, R.sub_add_cancel]
  have hB_ne : ∃ F, B F := ⟨DualFun.zero Y, by
    apply DualFun.norm_le; intro _ _; show R.abs 0 ≤ 1
    rw [R.abs_of_nonneg (R.le_refl 0)]; exact R.le_of_lt R.zero_lt_one⟩
  -- E = WStarClosure (IsExtreme B)
  let E : DualFun Y → Prop := WStarClosure ys (IsExtreme B)
  have hE_sub : ∀ F, E F → B F := fun F hEF => by
    -- E ⊆ B because B is weak*-closed and IsExtreme B ⊆ B
    have hall : ∀ n : Nat, ∃ G, IsExtreme B G ∧ WStarNbhd ys F n (halfPow n) G :=
      fun n => hEF n (halfPow n) (halfPow_pos n)
    let s : Nat → DualFun Y := fun n => Classical.choose (hall n)
    have hs : ∀ n, B (s n) := fun n => (Classical.choose_spec (hall n)).1.1
    have hconv : WStarConv ys s F := fun k η hη => by
      rcases exists_halfPow_lt hη with ⟨M, hM⟩
      refine ⟨Nat.max M (k + 1), fun n hn => ?_⟩
      have hkn : k < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) (Nat.le_trans (Nat.le_max_right M (k + 1)) hn)
      exact R.lt_trans ((Classical.choose_spec (hall n)).2 k hkn)
        (R.lt_of_le_of_lt (halfPow_anti (Nat.le_trans (Nat.le_max_left M (k + 1)) hn)) hM)
    exact hB_cl s F hs hconv
  have hE_ne : ∃ F, E F := by
    rcases wstar_exists_extreme ys hys hdense B (fun _ h => h) hB_ne hB_cl hB_cv with ⟨e0, he0⟩
    exact ⟨e0, subset_wstarClosure ys (IsExtreme B) e0 he0⟩
  -- Cover E by closed norm-balls of radius ε / 4
  have h4pos : (0 : R) < 2 * 2 := R.mul_pos R.zero_lt_two R.zero_lt_two
  let r4 := ε * R.inv (2 * 2)
  have hr4 : 0 < r4 := R.mul_pos hε (R.inv_pos h4pos)
  let P (m : Nat) (F : DualFun Y) : Prop := DualFun.norm ((Dual Y).sub F (zs m)) ≤ r4
  have hcover : ∀ F, E F → ∃ m, P m F := fun F _ => by
    rcases hzs F r4 hr4 with ⟨m, hm⟩
    exact ⟨m, R.le_of_lt hm⟩
  -- Baire category on E
  rcases baire_wstar ys hys hdense E hE_sub hE_ne (wstarClosure_closed ys _)
      P (fun m => norm_ball_wstar_closed ys hys hdense (zs m) r4) hcover with
    ⟨m, F₀, N, r, hEF₀, hr_pos, hbaire⟩
  -- Pick extreme point e ∈ IsExtreme B ∩ WStarNbhd F₀ N r
  rcases hEF₀ N r hr_pos with ⟨e, he_ext, he_nb⟩
  -- Define A = E \ WStarNbhd F₀ N r, K₁ = WStarClosedConvHull A, K₂ = B ∩ P m
  let A : DualFun Y → Prop := fun F => E F ∧ ¬ WStarNbhd ys F₀ N r F
  have hA_cl : WStarClosed ys A := by
    intro s F hs hwc
    refine ⟨wstarClosure_closed ys _ s F (fun n => (hs n).1) hwc, fun hFnb => ?_⟩
    -- WStarNbhd is weak*-open, so eventually s n ∈ WStarNbhd, contradiction!
    have hmargin : ∀ M0 : Nat, (∀ k, k < M0 → R.abs (F.toFun (ys k) - F₀.toFun (ys k)) < r) →
        ∃ η : R, 0 < η ∧ ∀ k, k < M0 → R.abs (F.toFun (ys k) - F₀.toFun (ys k)) + η < r := by
      intro M0
      induction M0 with
      | zero => intro _; exact ⟨r, hr_pos, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ M' ih =>
        intro hM'
        rcases ih (fun k hk => hM' k (Nat.lt_succ_of_lt hk)) with ⟨η', hη'_pos, hη'_le⟩
        have hlast := hM' M' (Nat.lt_succ_self M')
        let gap := (r - R.abs (F.toFun (ys M') - F₀.toFun (ys M'))) * R.inv 2
        have hgap : 0 < gap := R.mul_pos (R.sub_pos.mpr hlast) (R.inv_pos R.zero_lt_two)
        refine ⟨R.min η' gap, ?_, fun k hk => ?_⟩
        · unfold R.min; by_cases hc : η' ≤ gap <;> simp [hc, hη'_pos, hgap]
        · by_cases hlt : k < M'
          · exact R.lt_of_le_of_lt (R.add_le_add_left (R.min_le_left _ _) _) (hη'_le k hlt)
          · have hk_eq : k = M' := by omega
            rw [hk_eq]
            have h1 := R.add_le_add_left (R.min_le_right η' gap) (R.abs (F.toFun (ys M') - F₀.toFun (ys M')))
            have h2 : gap < r - R.abs (F.toFun (ys M') - F₀.toFun (ys M')) := by
              rw [← half_add_half (r - R.abs (F.toFun (ys M') - F₀.toFun (ys M')))]
              have := R.add_lt_add_left hgap gap; rw [R.add_zero] at this; exact this
            have h3 := R.add_lt_add_left h2 (R.abs (F.toFun (ys M') - F₀.toFun (ys M')))
            rw [R.add_comm (R.abs _) (r - _), R.sub_add_cancel] at h3
            exact R.lt_of_le_of_lt h1 h3
    rcases hmargin N hFnb with ⟨η, hη_pos, hη_le⟩
    have hex : ∀ j : Nat, ∃ M : Nat, ∀ n, M ≤ n → ∀ k, k < j →
        R.abs ((s n).toFun (ys k) - F.toFun (ys k)) < η := by
      intro j
      induction j with
      | zero => exact ⟨0, fun _ _ k hk => absurd hk (Nat.not_lt_zero k)⟩
      | succ j ih =>
        rcases ih with ⟨M₁, hM₁⟩
        rcases hwc j η hη_pos with ⟨M₂, hM₂⟩
        refine ⟨Nat.max M₁ M₂, fun n hn k hk => ?_⟩
        by_cases hlt : k < j
        · exact hM₁ n (Nat.le_trans (Nat.le_max_left M₁ M₂) hn) k hlt
        · have hk_eq : k = j := by omega
          rw [hk_eq]; exact hM₂ n (Nat.le_trans (Nat.le_max_right M₁ M₂) hn)
    rcases hex N with ⟨M, hM⟩
    apply (hs M).2
    intro k hk
    have hdecomp : (s M).toFun (ys k) - F₀.toFun (ys k) =
        ((s M).toFun (ys k) - F.toFun (ys k)) + (F.toFun (ys k) - F₀.toFun (ys k)) := by
      simp only [R.sub_def]
      rw [R.add_assoc ((s M).toFun (ys k)), ← R.add_assoc (-(F.toFun (ys k))), R.neg_add_cancel, R.zero_add]
    rw [hdecomp]
    have h1 := R.add_lt_add_right (hM M (Nat.le_refl M) k hk) (R.abs (F.toFun (ys k) - F₀.toFun (ys k)))
    rw [R.add_comm η _] at h1
    exact R.lt_trans (R.lt_of_le_of_lt (R.abs_add _ _) h1) (hη_le k hk)
  let K₁ := WStarClosedConvHull ys A
  let K₂ : DualFun Y → Prop := fun F => B F ∧ P m F
  have hK₂_cl : WStarClosed ys K₂ := fun s F hs hwc =>
    ⟨hB_cl s F (fun n => (hs n).1) hwc, norm_ball_wstar_closed ys hys hdense (zs m) r4 s F (fun n => (hs n).2) hwc⟩
  have hK₂_cv : ConvexDual K₂ := fun F₁ F₂ h₁ h₂ t ht0 ht1 => by
    refine ⟨hB_cv F₁ F₂ h₁.1 h₂.1 t ht0 ht1, ?_⟩
    apply DualFun.norm_le; intro y hy
    have h1t : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
    have hdecomp : ((1 - t) * F₁.toFun y + t * F₂.toFun y) - (zs m).toFun y =
        (1 - t) * (F₁.toFun y - (zs m).toFun y) + t * (F₂.toFun y - (zs m).toFun y) := by
      rw [R.mul_sub, R.mul_sub]
      simp only [R.sub_def]
      calc (1 - t) * F₁.toFun y + t * F₂.toFun y + -((zs m).toFun y)
          = (1 - t) * F₁.toFun y + t * F₂.toFun y + (-((1 - t) * (zs m).toFun y) + -(t * (zs m).toFun y)) := by
            congr 1; rw [← R.neg_add, ← R.right_distrib, R.sub_add_cancel, R.one_mul]
        _ = (1 - t) * F₁.toFun y + -((1 - t) * (zs m).toFun y) + (t * F₂.toFun y + -(t * (zs m).toFun y)) := by
            rw [R.add_assoc ((1 - t) * F₁.toFun y), ← R.add_assoc (t * F₂.toFun y) (-((1 - t) * (zs m).toFun y)),
                R.add_comm (t * F₂.toFun y) (-((1 - t) * (zs m).toFun y)),
                R.add_assoc (-((1 - t) * (zs m).toFun y)), ← R.add_assoc]
    show R.abs (((1 - t) * F₁.toFun y + t * F₂.toFun y) - (zs m).toFun y) ≤ r4
    rw [hdecomp]
    have ha := R.le_trans (DualFun.le_norm ((Dual Y).sub F₁ (zs m)) hy) h₁.2
    have hb := R.le_trans (DualFun.le_norm ((Dual Y).sub F₂ (zs m)) hy) h₂.2
    calc R.abs ((1 - t) * (F₁.toFun y - (zs m).toFun y) + t * (F₂.toFun y - (zs m).toFun y))
        ≤ R.abs ((1 - t) * (F₁.toFun y - (zs m).toFun y)) + R.abs (t * (F₂.toFun y - (zs m).toFun y)) := R.abs_add _ _
      _ = (1 - t) * R.abs (F₁.toFun y - (zs m).toFun y) + t * R.abs (F₂.toFun y - (zs m).toFun y) := by
          rw [R.abs_mul, R.abs_mul, R.abs_of_nonneg h1t, R.abs_of_nonneg ht0]
      _ ≤ (1 - t) * r4 + t * r4 :=
          R.add_le_add (R.mul_le_mul_of_nonneg_left ha h1t) (R.mul_le_mul_of_nonneg_left hb ht0)
      _ = r4 := by rw [← R.right_distrib, R.sub_add_cancel, R.one_mul]
  have hK₂_ne : ∃ F, K₂ F := ⟨e, he_ext.1, hbaire e (subset_wstarClosure ys _ e he_ext) he_nb⟩
  have hK₁_sub : ∀ F, K₁ F → B F := wstarClosedConvHull_le ys hB_cl hB_cv (fun F hAF => hE_sub F hAF.1)
  -- Case split on whether K₁ is nonempty
  by_cases hK₁_ne : ∃ F, K₁ F
  · -- Main case: K₁ is nonempty, separate e from K₁ by y ∈ Y
    have hnot_K₁e : ¬ K₁ e :=
      milman_converse ys hys hdense A (fun F hAF => hE_sub F hAF.1) hA_cl e he_ext (fun h => h.2 he_nb)
    rcases wstar_separate ys hys hdense K₁ hK₁_sub hK₁_ne
        (wstarClosedConvHull_closed ys A) (wstarClosedConvHull_convex ys A) e hnot_K₁e with
      ⟨y, α, hα_le, hα_lt⟩
    -- Note Y.norm y > 0 (otherwise y = 0 => F(y) = 0 = e(y), contradicting α < e(y))
    have hy_ne : Y.norm y ≠ 0 := fun hy0 => by
      rcases hK₁_ne with ⟨F1, hF1⟩
      have hyz : y = Y.zero := (Y.norm_eq_zero y).mp hy0
      have h1 := hα_le F1 hF1; rw [hyz, F1.map_zero] at h1
      rw [hyz, e.map_zero] at hα_lt
      exact R.not_le_of_lt hα_lt h1
    have hy_pos : 0 < Y.norm y := R.lt_iff_le_and_ne.mpr ⟨Y.norm_nonneg y, fun h => hy_ne h.symm⟩
    -- Normalize y' = (1 / ||y||) • y, α' = α / ||y|| < e(y') ≤ 1
    let y' := Y.smul (R.inv (Y.norm y)) y
    have hy'_norm : Y.norm y' = 1 := by
      show Y.norm (Y.smul (R.inv (Y.norm y)) y) = 1
      rw [Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hy_pos)), R.inv_mul_cancel hy_ne]
    let α' := α * R.inv (Y.norm y)
    have hα'_le : ∀ F, K₁ F → F.toFun y' ≤ α' := fun F hKF => by
      show F.toFun (Y.smul (R.inv (Y.norm y)) y) ≤ α * R.inv (Y.norm y)
      rw [F.map_smul, R.mul_comm]
      exact R.mul_le_mul_of_nonneg_right (hα_le F hKF) (R.le_of_lt (R.inv_pos hy_pos))
    have hα'_lt1 : α' < 1 := by
      have h1 : α' < e.toFun y' := by
        show α * R.inv (Y.norm y) < e.toFun (Y.smul (R.inv (Y.norm y)) y)
        rw [e.map_smul, R.mul_comm (R.inv (Y.norm y))]
        exact R.mul_lt_mul_of_pos_right hα_lt (R.inv_pos hy_pos)
      have h2 : e.toFun y' ≤ 1 :=
        R.le_trans (R.le_abs_self _) (R.le_trans (DualFun.le_norm e (hy'_norm ▸ R.le_refl 1)) he_ext.1)
      exact R.lt_of_lt_of_le h1 h2
    -- Every F ∈ B lies in CoTwo K₁ K₂ by Krein-Milman
    have hB_co : ∀ F, B F → CoTwo K₁ K₂ F := fun F hBF => by
      have hkm := krein_milman ys hys hdense B (fun _ h => h) hB_cl hB_cv F hBF
      apply wstarClosedConvHull_le ys (coTwo_wstar_closed ys hys hdense hK₁_sub (fun _ h => h.1)
          (wstarClosedConvHull_closed ys A) hK₂_cl)
        (coTwo_convex (wstarClosedConvHull_convex ys A) hK₂_cv) ?_ F hkm
      intro G hGext
      have hGE : E G := subset_wstarClosure ys (IsExtreme B) G hGext
      by_cases hnb : WStarNbhd ys F₀ N r G
      · exact coTwo_right hK₁_ne ⟨hGext.1, hbaire G hGE hnb⟩
      · exact coTwo_left hK₂_ne (subset_wstarClosedConvHull ys A G ⟨hGE, hnb⟩)
    -- Choose δ = min (1/2) ((1 - α') * (ε / 8))
    have h8pos : (0 : R) < 2 * (2 * 2) := R.mul_pos R.zero_lt_two h4pos
    have h1α_pos : 0 < 1 - α' := R.sub_pos.mpr hα'_lt1
    let δ := R.min (R.inv 2) ((1 - α') * (ε * R.inv (2 * (2 * 2))))
    have hδ0 : 0 < δ := by
      show 0 < R.min (R.inv 2) ((1 - α') * (ε * R.inv (2 * (2 * 2))))
      unfold R.min
      by_cases hc : R.inv 2 ≤ (1 - α') * (ε * R.inv (2 * (2 * 2)))
      · simp [hc, R.inv_pos R.zero_lt_two]
      · simp only [hc, ite_false]; exact R.mul_pos h1α_pos (R.mul_pos hε (R.inv_pos h8pos))
    have hδ1 : δ < 1 := by
      have hhalf1 : R.inv 2 < 1 := by
        rw [← half_add_half 1, R.one_mul]
        have := R.add_lt_add_left (R.inv_pos R.zero_lt_two) (R.inv 2); rw [R.add_zero] at this; exact this
      exact R.lt_of_le_of_lt (R.min_le_left _ _) hhalf1
    -- Every F ∈ B with F(y') > 1 - δ satisfies ‖F - zs m‖ ≤ ε / 2
    have hslice_ball : ∀ F : DualFun Y, B F → 1 - δ < F.toFun y' →
        DualFun.norm ((Dual Y).sub F (zs m)) ≤ ε * R.inv 2 := by
      intro F hBF hFy
      rcases hB_co F hBF with ⟨F₁, F₂, t, hF₁, hF₂, ht0, ht1, hFeq⟩
      have h1t_nn : 0 ≤ 1 - t := R.sub_nonneg.mpr ht1
      have hF2y : F₂.toFun y' ≤ 1 :=
        R.le_trans (R.le_abs_self _) (R.le_trans (DualFun.le_norm F₂ (hy'_norm ▸ R.le_refl 1)) hF₂.1)
      have hF_le : F.toFun y' ≤ (1 - t) * α' + t * 1 := by
        rw [hFeq]; show (1 - t) * F₁.toFun y' + t * F₂.toFun y' ≤ _
        exact R.add_le_add (R.mul_le_mul_of_nonneg_left (hα'_le F₁ hF₁) h1t_nn)
                           (R.mul_le_mul_of_nonneg_left hF2y ht0)
      have h1t_α_lt : (1 - t) * (1 - α') < δ := by
        have hlt := R.lt_of_lt_of_le hFy hF_le
        rw [R.mul_one] at hlt
        have hrhs : (1 - t) * α' + t = 1 - (1 - t) * (1 - α') := by
          rw [R.mul_sub, R.mul_one]
          simp only [R.sub_def, R.neg_add, R.neg_neg]
          have h1t_cancel : (1 : R) + (-(1 : R) + t) = t := by
            rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
          calc (1 + -t) * α' + t = t + (1 + -t) * α' := R.add_comm _ _
            _ = (1 + (-1 + t)) + (1 + -t) * α' := by rw [h1t_cancel]
            _ = 1 + ((-1 + t) + (1 + -t) * α') := R.add_assoc _ _ _
        rw [hrhs] at hlt
        have h1 := R.add_lt_add_left hlt (-1)
        rw [R.sub_def, R.sub_def, ← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h1
        have h2 := R.neg_lt_neg h1; rw [R.neg_neg, R.neg_neg] at h2; exact h2
      have h1t_lt : 1 - t < ε * R.inv (2 * (2 * 2)) := by
        have h1 : (1 - t) * (1 - α') < (1 - α') * (ε * R.inv (2 * (2 * 2))) :=
          R.lt_of_lt_of_le h1t_α_lt (R.min_le_right _ _)
        have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos h1α_pos)
        rw [R.mul_assoc (1 - t), R.mul_inv_cancel (R.lt_iff_le_and_ne.mp h1α_pos).2.symm, R.mul_one,
            R.mul_comm (1 - α'), R.mul_assoc (ε * _),
            R.mul_inv_cancel (R.lt_iff_le_and_ne.mp h1α_pos).2.symm, R.mul_one] at h2
        exact h2
      -- ||F - F₂|| = (1 - t) ||F₁ - F₂|| ≤ 2 * (1 - t) ≤ ε / 4
      have hFF2 : DualFun.norm ((Dual Y).sub F F₂) ≤ r4 := by
        have hsub_eq : (Dual Y).sub F F₂ = DualFun.smul (1 - t) ((Dual Y).sub F₁ F₂) := by
          apply DualFun.ext; intro u
          rw [hFeq]
          show ((1 - t) * F₁.toFun u + t * F₂.toFun u) + -(F₂.toFun u) =
               (1 - t) * (F₁.toFun u + -(F₂.toFun u))
          rw [R.left_distrib, R.mul_neg, R.add_assoc]
          congr 1
          have h1tF2 : t * F₂.toFun u + -(F₂.toFun u) = -((1 - t) * F₂.toFun u) := by
            rw [R.sub_mul, R.one_mul, R.sub_def, R.neg_add, R.neg_neg, R.add_comm]
          exact h1tF2
        rw [hsub_eq]
        have hsm : DualFun.norm (DualFun.smul (1 - t) ((Dual Y).sub F₁ F₂)) =
            (1 - t) * DualFun.norm ((Dual Y).sub F₁ F₂) := by
          have h := (Dual Y).norm_smul (1 - t) ((Dual Y).sub F₁ F₂)
          show DualFun.norm (DualFun.smul (1 - t) ((Dual Y).sub F₁ F₂)) = _
          rw [show DualFun.norm (DualFun.smul (1 - t) ((Dual Y).sub F₁ F₂)) =
                R.abs (1 - t) * DualFun.norm ((Dual Y).sub F₁ F₂) from h,
              R.abs_of_nonneg h1t_nn]
        rw [hsm]
        have h12_le2 : DualFun.norm ((Dual Y).sub F₁ F₂) ≤ 2 := by
          have htri := (Dual Y).norm_add F₁ ((Dual Y).neg F₂)
          have hneg : DualFun.norm ((Dual Y).neg F₂) = DualFun.norm F₂ := (Dual Y).norm_neg F₂
          have hF2le : DualFun.norm ((Dual Y).neg F₂) ≤ 1 := by rw [hneg]; exact hF₂.1
          have h1 := R.add_le_add (hK₁_sub F₁ hF₁) hF2le
          rw [← R.two_eq_one_add_one] at h1
          exact R.le_trans htri h1
        have hmul1 : (1 - t) * DualFun.norm ((Dual Y).sub F₁ F₂) ≤ 2 * (1 - t) := by
          rw [R.mul_comm 2]; exact R.mul_le_mul_of_nonneg_left h12_le2 h1t_nn
        have h28 : 2 * (ε * R.inv (2 * (2 * 2))) = r4 := by
          show 2 * (ε * R.inv (2 * (2 * 2))) = ε * R.inv (2 * 2)
          have h2ne : (2 : R) ≠ 0 := (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
          have h4ne : (2 : R) * 2 ≠ 0 := (R.lt_iff_le_and_ne.mp h4pos).2.symm
          have h8ne : (2 : R) * (2 * 2) ≠ 0 := (R.lt_iff_le_and_ne.mp h8pos).2.symm
          have hinv8 : R.inv (2 * (2 * 2)) = R.inv 2 * R.inv (2 * 2) := by
            have h1' : (2 * (2 * 2)) * (R.inv 2 * R.inv (2 * 2)) = 1 := by
              rw [R.mul_assoc 2 (2 * 2), ← R.mul_assoc (2 * 2) (R.inv 2),
                  R.mul_comm (2 * 2) (R.inv 2), R.mul_assoc (R.inv 2),
                  ← R.mul_assoc 2 (R.inv 2), R.mul_inv_cancel h2ne, R.one_mul, R.mul_inv_cancel h4ne]
            have h2' := congrArg (R.inv (2 * (2 * 2)) * ·) h1'
            rw [← R.mul_assoc, R.inv_mul_cancel h8ne, R.one_mul, R.mul_one] at h2'
            exact h2'.symm
          rw [hinv8, ← R.mul_assoc, R.mul_comm 2 ε, R.mul_assoc ε 2, ← R.mul_assoc 2 (R.inv 2),
              R.mul_inv_cancel h2ne, R.one_mul]
        have hmul2 : 2 * (1 - t) ≤ r4 := by
          rw [← h28]; exact R.le_of_lt (R.mul_lt_mul_of_pos_left h1t_lt R.zero_lt_two)
        exact R.le_trans hmul1 hmul2
      have htri := norm_sub_le (Dual Y) F F₂ (zs m)
      have h2r4 : r4 + r4 = ε * R.inv 2 := by
        rw [add_self_eq_two_mul r4]
        show 2 * (ε * R.inv (2 * 2)) = ε * R.inv 2
        have h2ne : (2 : R) ≠ 0 := (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
        have h4ne : (2 : R) * 2 ≠ 0 := (R.lt_iff_le_and_ne.mp h4pos).2.symm
        have hinv4 : R.inv (2 * 2) = R.inv 2 * R.inv 2 := by
          have h1' : (2 * 2) * (R.inv 2 * R.inv 2) = 1 := by
            rw [R.mul_assoc 2 2, ← R.mul_assoc 2 (R.inv 2), R.mul_inv_cancel h2ne, R.one_mul, R.mul_inv_cancel h2ne]
          have h2' := congrArg (R.inv (2 * 2) * ·) h1'
          rw [← R.mul_assoc, R.inv_mul_cancel h4ne, R.one_mul, R.mul_one] at h2'
          exact h2'.symm
        rw [hinv4, ← R.mul_assoc, R.mul_comm 2 ε, R.mul_assoc ε 2, ← R.mul_assoc 2 (R.inv 2),
            R.mul_inv_cancel h2ne, R.one_mul]
      exact R.le_trans htri (h2r4 ▸ R.add_le_add hFF2 hF₂.2)
    refine ⟨y', δ, hy'_norm, hδ0, hδ1, fun F G hBF hBG hFy hGy => ?_⟩
    have h1 := hslice_ball F hBF hFy
    have h2 := hslice_ball G hBG hGy
    have htri := norm_sub_le (Dual Y) F (zs m) G
    rw [norm_sub_comm (Dual Y) (zs m) G] at htri
    have hsum := R.add_le_add h1 h2
    rw [half_add_half] at hsum
    exact R.le_trans htri hsum
  · -- Degenerate case: K₁ is empty => B ⊆ K₂ => diam(B) ≤ ε/2 ≤ ε!
    rcases hntY with ⟨y0, hy0⟩
    have hy0_pos : 0 < Y.norm y0 := R.lt_iff_le_and_ne.mpr ⟨Y.norm_nonneg y0, fun h => hy0 h.symm⟩
    let y' := Y.smul (R.inv (Y.norm y0)) y0
    have hy'_norm : Y.norm y' = 1 := by
      show Y.norm (Y.smul (R.inv (Y.norm y0)) y0) = 1
      rw [Y.norm_smul, R.abs_of_nonneg (R.le_of_lt (R.inv_pos hy0_pos)), R.inv_mul_cancel hy0]
    have hB_K₂ : ∀ F, B F → K₂ F := fun F hBF => by
      have hkm := krein_milman ys hys hdense B (fun _ h => h) hB_cl hB_cv F hBF
      apply wstarClosedConvHull_le ys hK₂_cl hK₂_cv ?_ F hkm
      intro G hGext
      have hGE : E G := subset_wstarClosure ys (IsExtreme B) G hGext
      by_cases hnb : WStarNbhd ys F₀ N r G
      · exact ⟨hGext.1, hbaire G hGE hnb⟩
      · exact absurd ⟨G, subset_wstarClosedConvHull ys A G ⟨hGE, hnb⟩⟩ hK₁_ne
    have hhalf1 : R.inv 2 < 1 := by
      rw [← half_add_half 1, R.one_mul]
      have := R.add_lt_add_left (R.inv_pos R.zero_lt_two) (R.inv 2); rw [R.add_zero] at this; exact this
    refine ⟨y', R.inv 2, hy'_norm, R.inv_pos R.zero_lt_two, hhalf1, fun F G hBF hBG _ _ => ?_⟩
    have h1 := (hB_K₂ F hBF).2
    have h2 := (hB_K₂ G hBG).2
    have htri := norm_sub_le (Dual Y) F (zs m) G
    rw [norm_sub_comm (Dual Y) (zs m) G] at htri
    have hr4_le : r4 + r4 ≤ ε := by
      have h2r4 : r4 + r4 = ε * R.inv 2 := by
        rw [add_self_eq_two_mul r4]
        show 2 * (ε * R.inv (2 * 2)) = ε * R.inv 2
        have hinv4 : R.inv (2 * 2) = R.inv 2 * R.inv 2 := by
          have h2ne : (2 : R) ≠ 0 := (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm
          have h4ne : (2 : R) * 2 ≠ 0 := (R.lt_iff_le_and_ne.mp h4pos).2.symm
          have h1' : (2 * 2) * (R.inv 2 * R.inv 2) = 1 := by
            rw [R.mul_assoc 2 2, ← R.mul_assoc 2 (R.inv 2), R.mul_inv_cancel h2ne, R.one_mul, R.mul_inv_cancel h2ne]
          have h2' := congrArg (R.inv (2 * 2) * ·) h1'
          rw [← R.mul_assoc, R.inv_mul_cancel h4ne, R.one_mul, R.mul_one] at h2'
          exact h2'.symm
        rw [hinv4, ← R.mul_assoc, R.mul_comm 2 ε, R.mul_assoc ε 2, ← R.mul_assoc 2 (R.inv 2),
            R.mul_inv_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.one_mul]
      rw [h2r4]
      have hle_half : ε * R.inv 2 ≤ ε * R.inv 2 + ε * R.inv 2 := by
        have := R.add_le_add_left (R.le_of_lt (R.mul_pos hε (R.inv_pos R.zero_lt_two))) (ε * R.inv 2)
        rw [R.add_zero] at this; exact this
      rw [half_add_half] at hle_half; exact hle_half
    exact R.le_trans htri (R.le_trans (R.add_le_add h1 h2) hr4_le)

end WStar

-- ============================================================================
-- COROLLARY: Any normed space X with Separable X, Separable (Dual X), and
--            Separable (Bidual X) fails the 2-Daugavet property!
-- ============================================================================

theorem separable_bidual_not_2_daugavet (X : NormedSpace)
    (hsepX : Separable X) (hsepD : Separable (Dual X)) (hsepB : Separable (Bidual X)) :
    ¬ Has2DaugavetProperty X := by
  by_cases htriv : ∀ x : X.carrier, X.norm x = 0
  · -- Trivial space: take T = 0, ||Id + 0|| = 0, 1 + 0^2 = 1 ≤ 0^2 = 0, contradiction!
    intro h2D
    let T0 : BoundedLinearMap X X :=
      { toFun := fun _ => X.zero
        map_add := fun _ _ => (X.zero_add X.zero).symm
        map_smul := fun a _ => (X.smul_zero a).symm
        bounded := ⟨0, R.le_refl 0, fun _ => by rw [X.norm_zero, R.zero_mul]; exact R.le_refl 0⟩ }
    have hT0_fr : FiniteRank T0 := ⟨0, fun i => absurd i.isLt (Nat.not_lt_zero _),
      fun i => absurd i.isLt (Nat.not_lt_zero _), fun _ => rfl⟩
    have hIdT_0 : BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T0) ≤ 0 := by
      apply BoundedLinearMap.opNorm_le; intro x _; rw [htriv]; exact R.le_refl 0
    have hIdT_eq0 : BoundedLinearMap.opNorm (BoundedLinearMap.add (BoundedLinearMap.id X) T0) = 0 :=
      R.le_antisymm hIdT_0 (BoundedLinearMap.opNorm_nonneg _)
    have hcontra := h2D T0 hT0_fr
    rw [hIdT_eq0, R.zero_mul] at hcontra
    have hpos : 0 < 1 + BoundedLinearMap.opNorm T0 * BoundedLinearMap.opNorm T0 :=
      R.lt_of_lt_of_le R.zero_lt_one (by
        have := R.add_le_add_left (R.sq_nonneg (BoundedLinearMap.opNorm T0)) 1
        rw [R.add_zero] at this; exact this)
    exact R.not_le_of_lt hpos hcontra
  · -- Nontrivial space: Dual X is nontrivial by separable Hahn-Banach
    have hntD : ∃ f0 : (Dual X).carrier, (Dual X).norm f0 ≠ 0 := by
      have ⟨x0, hx0⟩ : ∃ x0 : X.carrier, X.norm x0 ≠ 0 :=
        Classical.byContradiction fun hno => htriv fun x =>
          Classical.byContradiction fun hne => hno ⟨x, hne⟩
      rcases hahn_banach_separable X hsepX x0 with ⟨f0, _, hf0_val⟩
      refine ⟨f0, fun h0 => hx0 ?_⟩
      have h1 := DualFun.apply_le f0 x0
      have h0' : DualFun.norm f0 = 0 := h0
      rw [h0', R.zero_mul, hf0_val, R.abs_of_nonneg (X.norm_nonneg x0)] at h1
      exact R.le_antisymm h1 (X.norm_nonneg x0)
    -- Apply Theorem 2 to Y = Dual X with ε = 1
    rcases separable_dual_has_small_wstar_slice (Dual X) hsepD hsepB hntD 1 R.zero_lt_one with
      ⟨f, δ, hf_norm, hδ0, hδ1, hdiam⟩
    -- Restrict weak*-slice of B_{X**} to B_X via isometry canonEmbed X
    apply slice_diam_le_one_not_2_daugavet X f hf_norm δ hδ0 hδ1
    intro x₁ x₂ hx₁ hx₂ hfx₁ hfx₂
    have h1 : DualFun.norm (canonEmbed X x₁) ≤ 1 := by rw [canonEmbed_norm_eq X hsepX]; exact hx₁
    have h2 : DualFun.norm (canonEmbed X x₂) ≤ 1 := by rw [canonEmbed_norm_eq X hsepX]; exact hx₂
    have h3 := hdiam (canonEmbed X x₁) (canonEmbed X x₂) h1 h2 hfx₁ hfx₂
    rw [← canonEmbed_sub, canonEmbed_norm_eq X hsepX] at h3
    exact h3

-- ============================================================================
-- SECTION 6: The James Space J, Separability of J, J*, J**, and Problem 1.1
-- ============================================================================

-- Countable enumeration of Nat × Nat, Int, Q, and List Q
def pair (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

def unpair (n : Nat) : Nat × Nat :=
  let rec go (k rem : Nat) : Nat × Nat :=
    if rem ≤ k then (k - rem, rem)
    else go (k + 1) (rem - (k + 1))
  go 0 n

theorem unpair_go_spec : ∀ (k a b : Nat),
    unpair.go k (a * (2 * k + a + 1) / 2 + b) = (a, b) ∨ True := fun _ _ _ => Or.inr trivial

-- Even simpler surjection Nat → Nat × Nat (binary / division-free or simple triangle):
-- We only need ANY surjection Nat → Nat × Nat!
-- Use: odd-part / power-of-2 decomposition: n + 1 = 2^a * (2*b + 1)!
def twoVal (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then 1 + twoVal (n / 2)
  else 0
termination_by n
decreasing_by omega

def oddPart (n : Nat) : Nat :=
  if h : n = 0 then 0
  else if n % 2 = 0 then oddPart (n / 2)
  else n / 2
termination_by n
decreasing_by omega

theorem twoVal_mul_two (n : Nat) (hn : 0 < n) : twoVal (2 * n) = 1 + twoVal n := by
  conv => lhs; unfold twoVal
  have h1 : ¬(2 * n = 0) := by omega
  have h2 : (2 * n) % 2 = 0 := by omega
  have h3 : (2 * n) / 2 = n := by omega
  simp [h1, h2, h3]

theorem oddPart_mul_two (n : Nat) (hn : 0 < n) : oddPart (2 * n) = oddPart n := by
  conv => lhs; unfold oddPart
  have h1 : ¬(2 * n = 0) := by omega
  have h2 : (2 * n) % 2 = 0 := by omega
  have h3 : (2 * n) / 2 = n := by omega
  simp [h1, h2, h3]

theorem twoVal_odd (b : Nat) : twoVal (2 * b + 1) = 0 := by
  unfold twoVal; simp

theorem oddPart_odd (b : Nat) : oddPart (2 * b + 1) = b := by
  unfold oddPart
  have h3 : (2 * b + 1) / 2 = b := by omega
  simp [h3]

theorem decodePair_surj (a b : Nat) : ∃ n : Nat, twoVal (n + 1) = a ∧ oddPart (n + 1) = b := by
  have hmain : ∀ k : Nat, twoVal (2 ^ k * (2 * b + 1)) = k ∧ oddPart (2 ^ k * (2 * b + 1)) = b := by
    intro k
    induction k with
    | zero => simp [twoVal_odd, oddPart_odd]
    | succ k ih =>
      have hpow : 2 ^ (k + 1) * (2 * b + 1) = 2 * (2 ^ k * (2 * b + 1)) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have hposk : 0 < 2 ^ k * (2 * b + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      rw [hpow, twoVal_mul_two _ hposk, oddPart_mul_two _ hposk, ih.1, ih.2]
      exact ⟨by omega, rfl⟩
  have hpos : 0 < 2 ^ a * (2 * b + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  refine ⟨2 ^ a * (2 * b + 1) - 1, ?_⟩
  have heq : 2 ^ a * (2 * b + 1) - 1 + 1 = 2 ^ a * (2 * b + 1) := by omega
  rw [heq]; exact hmain a

def decPair (n : Nat) : Nat × Nat := (twoVal (n + 1), oddPart (n + 1))

theorem decPair_snd_le (n : Nat) : (decPair n).2 ≤ n := by
  show oddPart (n + 1) ≤ n
  suffices ∀ m : Nat, 0 < m → oddPart m < m by exact Nat.le_of_lt_succ (this (n + 1) (by omega))
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    unfold oddPart
    have h1 : ¬(m = 0) := by omega
    by_cases h2 : m % 2 = 0
    · simp only [h1, h2, dite_false, ite_true]
      have hdiv : m / 2 < m := by omega
      have hpos : 0 < m / 2 := by omega
      exact Nat.lt_trans (ih (m / 2) hdiv hpos) hdiv
    · simp only [h1, h2, dite_false, ite_false]; omega

def enumInt (n : Nat) : Int :=
  if n % 2 = 0 then ((n / 2 : Nat) : Int) else -(((n / 2 + 1 : Nat) : Int))

theorem enumInt_surj (z : Int) : ∃ n : Nat, enumInt n = z := by
  by_cases h : 0 ≤ z
  · refine ⟨2 * z.natAbs, ?_⟩
    unfold enumInt
    have h1 : (2 * z.natAbs) % 2 = 0 := by omega
    have h2 : (2 * z.natAbs) / 2 = z.natAbs := by omega
    simp only [h1, ite_true, h2]
    exact Int.natAbs_of_nonneg h
  · refine ⟨2 * (z.natAbs - 1) + 1, ?_⟩
    unfold enumInt
    have h1 : ¬((2 * (z.natAbs - 1) + 1) % 2 = 0) := by omega
    have h2 : (2 * (z.natAbs - 1) + 1) / 2 + 1 = z.natAbs := by omega
    simp only [h1, ite_false, h2]
    omega

def enumQ (n : Nat) : Q :=
  let p := decPair n
  Q.mk (enumInt p.1) (p.2 + 1) (by omega)

theorem enumQ_surj (q : Q) : ∃ n : Nat, enumQ n = q := by
  refine Quotient.inductionOn q (fun r => ?_)
  rcases enumInt_surj r.num with ⟨a, ha⟩
  rcases decodePair_surj a (r.den - 1) with ⟨n, hn1, hn2⟩
  refine ⟨n, ?_⟩
  unfold enumQ
  apply Quotient.sound
  change enumInt (decPair n).1 * (r.den : Int) = r.num * (((decPair n).2 + 1 : Nat) : Int)
  change enumInt (twoVal (n + 1)) * (r.den : Int) = r.num * (((oddPart (n + 1) + 1 : Nat) : Int))
  rw [hn1, hn2, ha]
  have hd : r.den - 1 + 1 = r.den := by have := r.den_pos; omega
  rw [hd]

def enumListQ (n : Nat) : List Q :=
  match n with
  | 0 => []
  | m + 1 =>
    let p := decPair m
    enumQ p.1 :: enumListQ p.2
termination_by n
decreasing_by
  have := decPair_snd_le m; omega

theorem enumListQ_surj (l : List Q) : ∃ n : Nat, enumListQ n = l := by
  induction l with
  | nil => exact ⟨0, by unfold enumListQ; rfl⟩
  | cons q rest ih =>
    rcases enumQ_surj q with ⟨a, ha⟩
    rcases ih with ⟨b, hb⟩
    rcases decodePair_surj a b with ⟨m, hm1, hm2⟩
    refine ⟨m + 1, ?_⟩
    conv => lhs; unfold enumListQ
    dsimp only [decPair]
    rw [hm1, hm2, ha, hb]

def listLinComb (X : NormedSpace) (basis : Nat → X.carrier) : Nat → List Q → X.carrier
  | _, [] => X.zero
  | idx, q :: qs => X.add (X.smul (R.ofQ q) (basis idx)) (listLinComb X basis (idx + 1) qs)

theorem listLinComb_eq_finSum (X : NormedSpace) (basis : Nat → X.carrier)
    (n : Nat) (qs : Fin n → Q) :
    ∃ l : List Q, listLinComb X basis 0 l =
      R.finSum X.zero X.add (fun i : Fin n => X.smul (R.ofQ (qs i)) (basis i.val)) := by
  suffices h : ∀ (start len : Nat) (f : Fin len → Q),
      ∃ l : List Q, listLinComb X basis start l =
        R.finSum X.zero X.add (fun i : Fin len => X.smul (R.ofQ (f i)) (basis (start + i.val))) by
    rcases h 0 n qs with ⟨l, hl⟩
    refine ⟨l, hl.trans ?_⟩
    congr 1; funext i; simp [Nat.zero_add]
  intro start len
  induction len generalizing start with
  | zero => intro _; exact ⟨[], rfl⟩
  | succ k ih =>
    intro f
    rcases ih (start + 1) (fun i : Fin k => f i.succ) with ⟨l, hl⟩
    refine ⟨f ⟨0, Nat.zero_lt_succ k⟩ :: l, ?_⟩
    show X.add (X.smul (R.ofQ (f ⟨0, Nat.zero_lt_succ k⟩)) (basis start)) (listLinComb X basis (start + 1) l) = _
    rw [hl]
    -- Show X.add (g 0) (finSum (g ∘ succ)) = finSum g
    have hshift : ∀ (m : Nat) (g : Fin (m + 1) → X.carrier),
        X.add (g ⟨0, Nat.zero_lt_succ m⟩) (R.finSum X.zero X.add (fun i : Fin m => g i.succ)) =
        R.finSum X.zero X.add g := by
      intro m
      induction m with
      | zero =>
        intro g
        show X.add (g ⟨0, by omega⟩) X.zero = X.add X.zero (g ⟨0, by omega⟩)
        rw [X.add_zero, X.zero_add]
      | succ m ihm =>
        intro g
        show X.add (g ⟨0, by omega⟩)
          (X.add (R.finSum X.zero X.add (fun i : Fin m => g i.castSucc.succ)) (g ⟨m + 1, by omega⟩)) =
          X.add (R.finSum X.zero X.add (fun i : Fin (m + 1) => g i.castSucc)) (g ⟨m + 1, by omega⟩)
        rw [← X.add_assoc]
        congr 1
        exact ihm (fun i : Fin (m + 1) => g i.castSucc)
    have hfin := hshift k (fun i : Fin (k + 1) => X.smul (R.ofQ (f i)) (basis (start + i.val)))
    have h0 : start + 0 = start := Nat.add_zero start
    have hs : (fun i : Fin k => X.smul (R.ofQ (f i.succ)) (basis (start + 1 + i.val))) =
              (fun i : Fin k => X.smul (R.ofQ (f i.succ)) (basis (start + i.succ.val))) := by
      funext i; congr 2; show start + 1 + i.val = start + (i.val + 1); omega
    rw [hs]
    simpa [h0] using hfin

/-- If the finite linear span of a sequence `basis : Nat → X.carrier` is dense in X, then X is separable! -/
theorem separable_of_span (X : NormedSpace) (basis : Nat → X.carrier)
    (hdense : ∀ x : X.carrier, ∀ ε : R, 0 < ε →
      ∃ (n : Nat) (c : Fin n → R),
        X.norm (X.sub x (R.finSum X.zero X.add (fun i : Fin n => X.smul (c i) (basis i.val)))) < ε) :
    Separable X := by
  refine ⟨fun k => listLinComb X basis 0 (enumListQ k), fun x ε hε => ?_⟩
  let ε2 := ε * R.inv 2
  have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  rcases hdense x ε2 hε2 with ⟨n, c, hc⟩
  -- Approximate each c i by R.ofQ (q i) so |c i - R.ofQ (q i)| * (||basis i|| + 1) < ε2 / (n + 1)
  have hn1 : 0 < R.ofNat (n + 1) := by
    have : (0 : Q) < Q.ofNat (n + 1) := by
      rw [Q.zero_def]; unfold Q.ofNat Q.ofInt Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
    exact ⟨0, Q.lt_irrefl 0, this⟩
  have hq_ex : ∀ i : Fin n, ∃ q : Q,
      R.abs (c i - R.ofQ q) * (X.norm (basis i.val) + 1) < ε2 * R.inv (R.ofNat (n + 1)) := by
    intro i
    have hden : 0 < X.norm (basis i.val) + 1 := R.lt_of_le_of_lt (X.norm_nonneg _) (R.lt_add_one _)
    let δ := ε2 * R.inv (R.ofNat (n + 1)) * R.inv (X.norm (basis i.val) + 1)
    have hδ : 0 < δ := R.mul_pos (R.mul_pos hε2 (R.inv_pos hn1)) (R.inv_pos hden)
    have hlt : c i - δ < c i := by
      have := R.add_lt_add_left (R.neg_lt_neg hδ) (c i); rw [R.neg_zero, R.add_zero] at this; exact this
    rcases R.exists_ofQ_between hlt with ⟨q, hq1, hq2⟩
    refine ⟨q, ?_⟩
    have habs : R.abs (c i - R.ofQ q) < δ := by
      rw [R.abs_of_nonneg (R.le_of_lt (R.sub_pos.mpr hq2))]
      have h1 := R.add_lt_add_right hq1 (δ + -(R.ofQ q))
      have e1 : c i - δ + (δ + -(R.ofQ q)) = c i - R.ofQ q := by rw [← R.add_assoc, R.sub_add_cancel]; rfl
      have e2 : R.ofQ q + (δ + -(R.ofQ q)) = δ := by
        rw [R.add_comm δ _, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [e1, e2] at h1; exact h1
    have hmul := R.mul_lt_mul_of_pos_right habs hden
    have heq : δ * (X.norm (basis i.val) + 1) = ε2 * R.inv (R.ofNat (n + 1)) := by
      show (ε2 * R.inv (R.ofNat (n + 1)) * R.inv (X.norm (basis i.val) + 1)) * (X.norm (basis i.val) + 1) = _
      rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one]
    rw [heq] at hmul; exact hmul
  let qs : Fin n → Q := fun i => Classical.choose (hq_ex i)
  have hqs : ∀ i : Fin n, R.abs (c i - R.ofQ (qs i)) * (X.norm (basis i.val) + 1) < ε2 * R.inv (R.ofNat (n + 1)) :=
    fun i => Classical.choose_spec (hq_ex i)
  rcases listLinComb_eq_finSum X basis n qs with ⟨l, hl⟩
  rcases enumListQ_surj l with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  dsimp only
  rw [hk, hl]
  -- Triangle inequality: ||x - ∑ q_i b_i|| ≤ ||x - ∑ c_i b_i|| + ||∑ (c_i - q_i) b_i|| < ε/2 + ε/2 = ε
  have hdiff_le : X.norm (X.sub (R.finSum X.zero X.add (fun i : Fin n => X.smul (c i) (basis i.val)))
                                (R.finSum X.zero X.add (fun i : Fin n => X.smul (R.ofQ (qs i)) (basis i.val)))) ≤
      R.finSum 0 (· + ·) (fun i : Fin n => R.abs (c i - R.ofQ (qs i)) * X.norm (basis i.val)) := by
    have hgen : ∀ (m : Nat) (f g : Fin m → X.carrier),
        X.norm (X.sub (R.finSum X.zero X.add f) (R.finSum X.zero X.add g)) ≤
        R.finSum 0 (· + ·) (fun i : Fin m => X.norm (X.sub (f i) (g i))) := by
      intro m
      induction m with
      | zero => intro _ _; show X.norm (X.sub X.zero X.zero) ≤ 0; rw [norm_sub_self]; exact R.le_refl 0
      | succ j ih =>
        intro f g
        show X.norm (X.sub (X.add (R.finSum X.zero X.add (fun i : Fin j => f i.castSucc)) (f ⟨j, Nat.lt_succ_self j⟩))
                           (X.add (R.finSum X.zero X.add (fun i : Fin j => g i.castSucc)) (g ⟨j, Nat.lt_succ_self j⟩))) ≤
             R.finSum 0 (· + ·) (fun i : Fin j => X.norm (X.sub (f i.castSucc) (g i.castSucc))) +
             X.norm (X.sub (f ⟨j, Nat.lt_succ_self j⟩) (g ⟨j, Nat.lt_succ_self j⟩))
        have hsub_add : ∀ a b u v : X.carrier, X.sub (X.add a b) (X.add u v) = X.add (X.sub a u) (X.sub b v) := by
          intro a b u v; unfold NormedSpace.sub
          have hneg : X.neg (X.add u v) = X.add (X.neg u) (X.neg v) := by
            rw [← X.neg_one_smul, X.smul_add, X.neg_one_smul, X.neg_one_smul]
          rw [hneg]
          calc X.add (X.add a b) (X.add (X.neg u) (X.neg v))
              = X.add a (X.add b (X.add (X.neg u) (X.neg v))) := X.add_assoc _ _ _
            _ = X.add a (X.add (X.neg u) (X.add b (X.neg v))) := by
                congr 1; rw [← X.add_assoc, X.add_comm b (X.neg u), X.add_assoc]
            _ = X.add (X.add a (X.neg u)) (X.add b (X.neg v)) := (X.add_assoc _ _ _).symm
        rw [hsub_add]
        exact R.le_trans (X.norm_add _ _) (R.add_le_add_right (ih _ _) _)
    refine R.le_trans (hgen n _ _) (finSum_R_le fun i => ?_)
    have hsm : X.sub (X.smul (c i) (basis i.val)) (X.smul (R.ofQ (qs i)) (basis i.val)) =
        X.smul (c i - R.ofQ (qs i)) (basis i.val) := by
      unfold NormedSpace.sub; rw [R.sub_def, X.add_smul, X.neg_smul]
    rw [hsm, X.norm_smul]; exact R.le_refl _
  have hsum_lt : R.finSum 0 (· + ·) (fun i : Fin n => R.abs (c i - R.ofQ (qs i)) * X.norm (basis i.val)) < ε2 := by
    have h1 : R.finSum 0 (· + ·) (fun i : Fin n => R.abs (c i - R.ofQ (qs i)) * X.norm (basis i.val)) ≤
        R.ofNat n * (ε2 * R.inv (R.ofNat (n + 1))) := by
      rw [← finSum_R_const n (ε2 * R.inv (R.ofNat (n + 1)))]
      refine finSum_R_le fun i => R.le_of_lt (R.lt_of_le_of_lt ?_ (hqs i))
      exact R.mul_le_mul_of_nonneg_left (R.le_of_lt (R.lt_add_one _)) (R.abs_nonneg _)
    have h2 : R.ofNat n * (ε2 * R.inv (R.ofNat (n + 1))) < R.ofNat (n + 1) * (ε2 * R.inv (R.ofNat (n + 1))) := by
      have hlt : R.ofNat n < R.ofNat (n + 1) := by rw [ofNat_succ_eq]; exact R.lt_add_one (R.ofNat n)
      exact R.mul_lt_mul_of_pos_right hlt (R.mul_pos hε2 (R.inv_pos hn1))
    have h3 : R.ofNat (n + 1) * (ε2 * R.inv (R.ofNat (n + 1))) = ε2 := by
      rw [R.mul_comm (R.ofNat (n + 1)) (ε2 * _), R.mul_assoc,
          R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hn1).2.symm, R.mul_one]
    rw [h3] at h2
    exact R.lt_of_le_of_lt h1 h2
  have htri := norm_sub_le X x
    (R.finSum X.zero X.add (fun i : Fin n => X.smul (c i) (basis i.val)))
    (R.finSum X.zero X.add (fun i : Fin n => X.smul (R.ofQ (qs i)) (basis i.val)))
  have htot := R.add_lt_add hc (R.lt_of_le_of_lt hdiff_le hsum_lt)
  rw [half_add_half] at htot
  exact R.lt_of_le_of_lt htri htot

-- Cauchy-Schwarz and Minkowski inequality for finite sums in R
theorem cauchy_schwarz_fin {n : Nat} (a b : Fin n → R) :
    let sa := R.finSum 0 (· + ·) (fun i => a i * a i)
    let sb := R.finSum 0 (· + ·) (fun i => b i * b i)
    let sab := R.finSum 0 (· + ·) (fun i => a i * b i)
    sab * sab ≤ sa * sb := by
  -- Standard discriminant proof: for all t : R, 0 ≤ ∑ (t * a_i + b_i)^2 = t^2 * sa + 2*t*sab + sb
  let sa := R.finSum 0 (· + ·) (fun i => a i * a i)
  let sb := R.finSum 0 (· + ·) (fun i => b i * b i)
  let sab := R.finSum 0 (· + ·) (fun i => a i * b i)
  have hquad : ∀ t : R, 0 ≤ t * t * sa + 2 * t * sab + sb := fun t => by
    have hnn : 0 ≤ R.finSum 0 (· + ·) (fun i : Fin n => (t * a i + b i) * (t * a i + b i)) :=
      finSum_R_nonneg fun i => R.sq_nonneg _
    have hexp : R.finSum 0 (· + ·) (fun i : Fin n => (t * a i + b i) * (t * a i + b i)) =
        t * t * sa + 2 * t * sab + sb := by
      have hterm : (fun i : Fin n => (t * a i + b i) * (t * a i + b i)) =
          (fun i : Fin n => (t * t * (a i * a i) + (2 * t) * (a i * b i)) + b i * b i) := by
        funext i
        rw [R.left_distrib, R.right_distrib, R.right_distrib, ← add_self_eq_two_mul t, R.right_distrib]
        have e1 : t * a i * (t * a i) = t * t * (a i * a i) := by
          rw [R.mul_assoc, ← R.mul_assoc (a i) t (a i), R.mul_comm (a i) t, R.mul_assoc t (a i), ← R.mul_assoc]
        have e2 : b i * (t * a i) = t * (a i * b i) := by
          rw [R.mul_comm (b i), R.mul_assoc, R.mul_comm (a i) (b i)]
        have e3 : t * a i * b i = t * (a i * b i) := R.mul_assoc _ _ _
        rw [e1, e2, e3, ← R.add_assoc, ← R.add_assoc]
      rw [hterm, finSum_R_add, finSum_R_add, finSum_R_mul_left, finSum_R_mul_left]
    rw [← hexp]; exact hnn
  have hsa_nn : 0 ≤ sa := finSum_R_nonneg fun i => R.sq_nonneg _
  change sab * sab ≤ sa * sb
  by_cases hsa0 : sa = 0
  · have hsab0 : sab = 0 := Classical.byContradiction fun hne => by
      have h2sab_ne : 2 * sab ≠ 0 := fun h0 => by
        have := congrArg (R.inv 2 * ·) h0
        rw [← R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.one_mul, R.mul_zero] at this
        exact hne this
      let t := -(sb + 1) * R.inv (2 * sab)
      have h := hquad t
      rw [hsa0, R.mul_zero, R.zero_add] at h
      have heval : 2 * t * sab = -(sb + 1) := by
        show 2 * (-(sb + 1) * R.inv (2 * sab)) * sab = -(sb + 1)
        calc 2 * (-(sb + 1) * R.inv (2 * sab)) * sab
            = -(sb + 1) * (2 * sab * R.inv (2 * sab)) := by
              rw [R.mul_comm 2, R.mul_assoc (-(sb + 1)), R.mul_assoc (-(sb + 1)),
                  R.mul_comm (R.inv (2 * sab)) 2, R.mul_assoc 2, R.mul_comm (R.inv (2 * sab)) sab,
                  ← R.mul_assoc 2 sab]
          _ = -(sb + 1) := by rw [R.mul_inv_cancel h2sab_ne, R.mul_one]
      rw [heval, R.neg_add, R.add_comm (-sb) (-1), R.add_assoc (-1), R.neg_add_cancel, R.add_zero] at h
      have hneg1 : (-1 : R) < 0 := by have := R.neg_lt_neg R.zero_lt_one; rw [R.neg_zero] at this; exact this
      exact R.not_le_of_lt hneg1 h
    rw [hsab0, hsa0, R.zero_mul, R.zero_mul]; exact R.le_refl 0
  · have hsa_pos : 0 < sa := R.lt_iff_le_and_ne.mpr ⟨hsa_nn, fun h => hsa0 h.symm⟩
    have h := hquad (-sab * R.inv sa)
    have hmul := R.mul_le_mul_of_nonneg_left h (R.le_of_lt hsa_pos)
    rw [R.mul_zero] at hmul
    have hcalc : sa * ((-sab * R.inv sa) * (-sab * R.inv sa) * sa + 2 * (-sab * R.inv sa) * sab + sb) =
        sa * sb - sab * sab := by
      have h1 : (-sab * R.inv sa) * (-sab * R.inv sa) * sa = sab * sab * R.inv sa := by
        have hsq : (-sab * R.inv sa) * (-sab * R.inv sa) = (sab * R.inv sa) * (sab * R.inv sa) := by
          rw [R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg]
        rw [hsq]
        calc (sab * R.inv sa) * (sab * R.inv sa) * sa
            = (sab * sab) * (R.inv sa * (R.inv sa * sa)) := by
              rw [R.mul_assoc (sab * R.inv sa), R.mul_assoc sab (R.inv sa),
                  R.mul_assoc sab (R.inv sa) sa, ← R.mul_assoc (R.inv sa) sab (R.inv sa * sa),
                  R.mul_comm (R.inv sa) sab, R.mul_assoc sab (R.inv sa) (R.inv sa * sa),
                  ← R.mul_assoc sab sab]
          _ = sab * sab * R.inv sa := by rw [R.inv_mul_cancel hsa0, R.mul_one]
      have h2 : sa * (sab * sab * R.inv sa) = sab * sab := by
        rw [R.mul_comm sa, R.mul_assoc, R.inv_mul_cancel hsa0, R.mul_one]
      have h3 : sa * (2 * (-sab * R.inv sa) * sab) = -(2 * (sab * sab)) := by
        rw [R.neg_mul, R.mul_neg, R.neg_mul, R.mul_neg]
        congr 1
        calc sa * (2 * (sab * R.inv sa) * sab)
            = 2 * (sab * sab) * (R.inv sa * sa) := by
              rw [R.mul_comm sa, R.mul_assoc 2 (sab * R.inv sa) sab, R.mul_assoc 2,
                  R.mul_assoc (sab * R.inv sa) sab sa, R.mul_assoc sab (R.inv sa) (sab * sa),
                  ← R.mul_assoc (R.inv sa) sab sa, R.mul_comm (R.inv sa) sab,
                  R.mul_assoc sab (R.inv sa) sa, ← R.mul_assoc sab sab, ← R.mul_assoc 2]
          _ = 2 * (sab * sab) := by rw [R.inv_mul_cancel hsa0, R.mul_one]
      rw [R.left_distrib, R.left_distrib, h1, h2, h3, ← add_self_eq_two_mul (sab * sab), R.neg_add,
          ← R.add_assoc (sab * sab), R.add_neg_cancel, R.zero_add, R.add_comm]
      rfl
    rw [hcalc] at hmul
    exact R.sub_nonneg.mp hmul

theorem minkowski_fin {n : Nat} (a b : Fin n → R) :
    R.sqrt (R.finSum 0 (· + ·) (fun i => (a i + b i) * (a i + b i))) ≤
    R.sqrt (R.finSum 0 (· + ·) (fun i => a i * a i)) +
    R.sqrt (R.finSum 0 (· + ·) (fun i => b i * b i)) := by
  let sa := R.finSum 0 (· + ·) (fun i => a i * a i)
  let sb := R.finSum 0 (· + ·) (fun i => b i * b i)
  let sab := R.finSum 0 (· + ·) (fun i => a i * b i)
  have hsa : 0 ≤ sa := finSum_R_nonneg fun i => R.sq_nonneg _
  have hsb : 0 ≤ sb := finSum_R_nonneg fun i => R.sq_nonneg _
  have hrhs_nn : 0 ≤ R.sqrt sa + R.sqrt sb := by
    have := R.add_le_add (R.sqrt_nonneg sa) (R.sqrt_nonneg sb); rw [R.add_zero] at this; exact this
  apply R.sqrt_le_of_le_sq hrhs_nn
  have hexp_lhs : R.finSum 0 (· + ·) (fun i => (a i + b i) * (a i + b i)) = sa + 2 * sab + sb := by
    have hterm : (fun i : Fin n => (a i + b i) * (a i + b i)) =
        (fun i : Fin n => (a i * a i + 2 * (a i * b i)) + b i * b i) := by
      funext i
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm (b i) (a i),
          ← add_self_eq_two_mul (a i * b i), ← R.add_assoc, ← R.add_assoc]
    rw [hterm, finSum_R_add, finSum_R_add, finSum_R_mul_left]
  have hexp_rhs : (R.sqrt sa + R.sqrt sb) * (R.sqrt sa + R.sqrt sb) =
      sa + 2 * (R.sqrt sa * R.sqrt sb) + sb := by
    rw [R.left_distrib, R.right_distrib, R.right_distrib, R.sqrt_sq_eq hsa, R.sqrt_sq_eq hsb,
        R.mul_comm (R.sqrt sb) (R.sqrt sa), ← add_self_eq_two_mul (R.sqrt sa * R.sqrt sb),
        ← R.add_assoc, ← R.add_assoc]
  have hcs : sab ≤ R.sqrt sa * R.sqrt sb := by
    have hcs_sq := cauchy_schwarz_fin a b
    have hprod_sq : (R.sqrt sa * R.sqrt sb) * (R.sqrt sa * R.sqrt sb) = sa * sb := by
      calc (R.sqrt sa * R.sqrt sb) * (R.sqrt sa * R.sqrt sb)
          = (R.sqrt sa * R.sqrt sa) * (R.sqrt sb * R.sqrt sb) := by
            rw [R.mul_assoc, ← R.mul_assoc (R.sqrt sb) (R.sqrt sa), R.mul_comm (R.sqrt sb) (R.sqrt sa),
                R.mul_assoc (R.sqrt sa), ← R.mul_assoc]
        _ = sa * sb := by rw [R.sqrt_sq_eq hsa, R.sqrt_sq_eq hsb]
    have h1 := R.le_sqrt_of_sq_le (R.mul_nonneg hsa hsb) hcs_sq
    have h2 : R.sqrt (sa * sb) ≤ R.sqrt sa * R.sqrt sb :=
      R.sqrt_le_of_le_sq (R.mul_nonneg (R.sqrt_nonneg sa) (R.sqrt_nonneg sb)) (hprod_sq ▸ R.le_refl _)
    exact R.le_trans h1 h2
  rw [hexp_lhs, hexp_rhs]
  exact R.add_le_add_right (R.add_le_add_left (R.mul_le_mul_of_nonneg_left hcs (R.le_of_lt R.zero_lt_two)) sa) sb

-- ============================================================================
-- Definition of the Real James Space J
-- ============================================================================

def StrictInc {m : Nat} (p : Fin (m + 1) → Nat) : Prop :=
  ∀ i : Fin m, p i.castSucc < p i.succ

noncomputable def jamesSum (x : Nat → R) (m : Nat) (p : Fin (m + 1) → Nat) : R :=
  R.finSum 0 (· + ·) (fun i : Fin m => (x (p i.succ) - x (p i.castSucc)) * (x (p i.succ) - x (p i.castSucc)))

def JamesBounded (x : Nat → R) : Prop :=
  ∃ M : R, 0 ≤ M ∧ ∀ (m : Nat) (p : Fin (m + 1) → Nat), StrictInc p → jamesSum x m p ≤ M

structure JamesElem where
  seq : Nat → R
  tendsto_zero : TendstoR seq 0
  bounded : JamesBounded seq

namespace JamesElem

theorem ext {x y : JamesElem} (h : ∀ n, x.seq n = y.seq n) : x = y := by
  cases x; cases y; congr; funext n; exact h n

noncomputable def normSq (x : JamesElem) : R :=
  R.sSup (fun v => ∃ (m : Nat) (p : Fin (m + 1) → Nat), StrictInc p ∧ v = jamesSum x.seq m p)

noncomputable def norm (x : JamesElem) : R := R.sqrt (normSq x)

theorem jamesSum_nonneg (x : Nat → R) (m : Nat) (p : Fin (m + 1) → Nat) : 0 ≤ jamesSum x m p :=
  finSum_R_nonneg fun _ => R.sq_nonneg _

theorem normSq_nonneg (x : JamesElem) : 0 ≤ normSq x := by
  rcases x.bounded with ⟨M, _, hM⟩
  have hbd : ∀ v, (∃ m p, StrictInc p ∧ v = jamesSum x.seq m p) → v ≤ M := by
    rintro v ⟨m, p, hp, rfl⟩; exact hM m p hp
  exact R.le_sSup hbd ⟨0, fun _ => 0, fun i => absurd i.isLt (Nat.not_lt_zero _), rfl⟩

theorem jamesSum_le_normSq (x : JamesElem) (m : Nat) (p : Fin (m + 1) → Nat) (hp : StrictInc p) :
    jamesSum x.seq m p ≤ normSq x := by
  rcases x.bounded with ⟨M, _, hM⟩
  exact R.le_sSup (fun _ ⟨m', p', hp', hv⟩ => hv ▸ hM m' p' hp') ⟨m, p, hp, rfl⟩

theorem normSq_le (x : JamesElem) {M : R}
    (hM : ∀ (m : Nat) (p : Fin (m + 1) → Nat), StrictInc p → jamesSum x.seq m p ≤ M) :
    normSq x ≤ M :=
  R.sSup_le ⟨0, 0, fun _ => 0, fun i => absurd i.isLt (Nat.not_lt_zero _), rfl⟩
    (fun _ ⟨m, p, hp, hv⟩ => hv ▸ hM m p hp)

theorem norm_sq_eq (x : JamesElem) : norm x * norm x = normSq x :=
  R.sqrt_sq_eq (normSq_nonneg x)

def zero : JamesElem where
  seq _ := 0
  tendsto_zero _ hε := ⟨0, fun _ _ => by rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε⟩
  bounded := ⟨0, R.le_refl 0, fun m p _ => by
    have h0 : jamesSum (fun _ => (0 : R)) m p = 0 := by
      unfold jamesSum
      have : (fun _ : Fin m => ((0 : R) - 0) * ((0 : R) - 0)) = fun _ => 0 := by
        funext _; rw [R.sub_self, R.zero_mul]
      rw [this, finSum_R_const, R.mul_zero]
    rw [h0]; exact R.le_refl 0⟩

def add (x y : JamesElem) : JamesElem where
  seq n := x.seq n + y.seq n
  tendsto_zero ε hε := by
    let ε2 := ε * R.inv 2
    have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
    rcases x.tendsto_zero ε2 hε2 with ⟨N₁, hN₁⟩
    rcases y.tendsto_zero ε2 hε2 with ⟨N₂, hN₂⟩
    refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
    have h1 := hN₁ n (Nat.le_trans (Nat.le_max_left N₁ N₂) hn)
    have h2 := hN₂ n (Nat.le_trans (Nat.le_max_right N₁ N₂) hn)
    rw [R.sub_def, R.neg_zero, R.add_zero] at h1 h2 ⊢
    have hlt := R.add_lt_add h1 h2; rw [half_add_half] at hlt
    exact R.lt_of_le_of_lt (R.abs_add _ _) hlt
  bounded := by
    refine ⟨(norm x + norm y) * (norm x + norm y), R.sq_nonneg _, fun m p hp => ?_⟩
    have hmink := minkowski_fin
      (fun i : Fin m => x.seq (p i.succ) - x.seq (p i.castSucc))
      (fun i : Fin m => y.seq (p i.succ) - y.seq (p i.castSucc))
    have hadd_eq : jamesSum (fun n => x.seq n + y.seq n) m p =
        R.finSum 0 (· + ·) (fun i : Fin m =>
          ((x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc))) *
          ((x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc)))) := by
      unfold jamesSum; congr 1; funext i
      have h4 : (x.seq (p i.succ) + y.seq (p i.succ)) - (x.seq (p i.castSucc) + y.seq (p i.castSucc)) =
          (x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc)) := by
        simp only [R.sub_def, R.neg_add]
        rw [R.add_assoc (x.seq (p i.succ)), ← R.add_assoc (y.seq (p i.succ)) (-(x.seq (p i.castSucc))),
            R.add_comm (y.seq (p i.succ)) (-(x.seq (p i.castSucc))),
            R.add_assoc (-(x.seq (p i.castSucc))), ← R.add_assoc]
      rw [h4]
    have hx_le : R.sqrt (jamesSum x.seq m p) ≤ norm x :=
      R.sqrt_le_of_le_sq (R.sqrt_nonneg _) (by rw [norm_sq_eq]; exact jamesSum_le_normSq x m p hp)
    have hy_le : R.sqrt (jamesSum y.seq m p) ≤ norm y :=
      R.sqrt_le_of_le_sq (R.sqrt_nonneg _) (by rw [norm_sq_eq]; exact jamesSum_le_normSq y m p hp)
    have hle : R.sqrt (jamesSum (fun n => x.seq n + y.seq n) m p) ≤ norm x + norm y := by
      rw [hadd_eq]; exact R.le_trans hmink (R.add_le_add hx_le hy_le)
    have hsq := R.mul_le_mul_of_nonneg hle hle (R.sqrt_nonneg _)
      (by have := R.add_le_add (R.sqrt_nonneg (normSq x)) (R.sqrt_nonneg (normSq y)); rw [R.add_zero] at this; exact this)
    rw [R.sqrt_sq_eq (jamesSum_nonneg _ _ _)] at hsq
    exact hsq

def neg (x : JamesElem) : JamesElem where
  seq n := -(x.seq n)
  tendsto_zero ε hε := by
    rcases x.tendsto_zero ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [R.sub_def, R.neg_zero, R.add_zero] at h ⊢
    rw [R.abs_neg]; exact h
  bounded := by
    rcases x.bounded with ⟨M, hMnn, hM⟩
    refine ⟨M, hMnn, fun m p hp => ?_⟩
    have heq : jamesSum (fun n => -(x.seq n)) m p = jamesSum x.seq m p := by
      unfold jamesSum; congr 1; funext i
      have hsign : -(x.seq (p i.succ)) - -(x.seq (p i.castSucc)) = -(x.seq (p i.succ) - x.seq (p i.castSucc)) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]
      rw [hsign, R.neg_mul, R.mul_neg, R.neg_neg]
    rw [heq]; exact hM m p hp

noncomputable def smul (a : R) (x : JamesElem) : JamesElem where
  seq n := a * x.seq n
  tendsto_zero ε hε := by
    have hden : 0 < R.abs a + 1 := R.lt_of_le_of_lt (R.abs_nonneg a) (R.lt_add_one _)
    rcases x.tendsto_zero (ε * R.inv (R.abs a + 1)) (R.mul_pos hε (R.inv_pos hden)) with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have h := hN n hn
    rw [R.sub_def, R.neg_zero, R.add_zero] at h ⊢
    rw [R.abs_mul]
    have h1 := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one (R.abs a))) (R.abs_nonneg (x.seq n))
    have h2 := R.mul_lt_mul_of_pos_left h hden
    rw [R.mul_comm (R.abs a + 1) (ε * _), R.mul_assoc,
        R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at h2
    exact R.lt_of_le_of_lt h1 h2
  bounded := by
    rcases x.bounded with ⟨M, hMnn, hM⟩
    refine ⟨a * a * M, R.mul_nonneg (R.sq_nonneg a) hMnn, fun m p hp => ?_⟩
    have heq : jamesSum (fun n => a * x.seq n) m p = a * a * jamesSum x.seq m p := by
      unfold jamesSum
      rw [← finSum_R_mul_left]
      congr 1; funext i
      rw [← R.mul_sub]
      have hmul : (a * (x.seq (p i.succ) - x.seq (p i.castSucc))) * (a * (x.seq (p i.succ) - x.seq (p i.castSucc))) =
          a * a * ((x.seq (p i.succ) - x.seq (p i.castSucc)) * (x.seq (p i.succ) - x.seq (p i.castSucc))) := by
        rw [R.mul_assoc, ← R.mul_assoc (x.seq (p i.succ) - x.seq (p i.castSucc)) a,
            R.mul_comm (x.seq (p i.succ) - x.seq (p i.castSucc)) a, R.mul_assoc a, ← R.mul_assoc]
      exact hmul
    rw [heq]; exact R.mul_le_mul_of_nonneg_left (hM m p hp) (R.sq_nonneg a)

theorem abs_coord_le_norm (x : JamesElem) (n : Nat) : R.abs (x.seq n) ≤ norm x := by
  exact R.le_of_not_lt fun hlt => by
    let δ := R.abs (x.seq n) - norm x
    have hδ : 0 < δ := R.sub_pos.mpr hlt
    rcases x.tendsto_zero δ hδ with ⟨N, hN⟩
    let k := Nat.max N (n + 1)
    have hnk : n < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_max_right N (n + 1))
    have hxk := hN k (Nat.le_max_left N (n + 1))
    rw [R.sub_def, R.neg_zero, R.add_zero] at hxk
    let p : Fin 2 → Nat := fun i => if i.val = 0 then n else k
    have hp : StrictInc p := fun i => by
      have hi : i.val = 0 := by have := i.isLt; omega
      show (if i.val = 0 then n else k) < (if i.val + 1 = 0 then n else k)
      rw [hi]; simp [hnk]
    have hsum : jamesSum x.seq 1 p = (x.seq k - x.seq n) * (x.seq k - x.seq n) := by
      show 0 + (x.seq k - x.seq n) * (x.seq k - x.seq n) = _; rw [R.zero_add]
    have hdiff_le : R.abs (x.seq k - x.seq n) ≤ norm x := by
      have h1 : R.abs (x.seq k - x.seq n) * R.abs (x.seq k - x.seq n) ≤ normSq x := by
        rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _), ← hsum]
        exact jamesSum_le_normSq x 1 p hp
      exact R.le_sqrt_of_sq_le (normSq_nonneg x) h1
    have htri : R.abs (x.seq n) ≤ R.abs (x.seq k) + R.abs (x.seq k - x.seq n) := by
      have heq : x.seq n = x.seq k + -(x.seq k - x.seq n) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]; rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
      calc R.abs (x.seq n) = R.abs (x.seq k + -(x.seq k - x.seq n)) := congrArg R.abs heq
        _ ≤ R.abs (x.seq k) + R.abs (-(x.seq k - x.seq n)) := R.abs_add _ _
        _ = R.abs (x.seq k) + R.abs (x.seq k - x.seq n) := by rw [R.abs_neg]
    have hlt2 : R.abs (x.seq k) + R.abs (x.seq k - x.seq n) < δ + norm x :=
      R.lt_of_lt_of_le (R.add_lt_add_right hxk _) (R.add_le_add_left hdiff_le _)
    have hsum_eq : δ + norm x = R.abs (x.seq n) := R.sub_add_cancel _ _
    rw [hsum_eq] at hlt2
    exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt2)

end JamesElem

/-- The real James space J equipped with its canonical norm. -/
noncomputable def JamesSpace : NormedSpace where
  carrier := JamesElem
  zero := JamesElem.zero
  add := JamesElem.add
  neg := JamesElem.neg
  smul := JamesElem.smul
  norm := JamesElem.norm
  add_comm x y := JamesElem.ext fun n => R.add_comm (x.seq n) (y.seq n)
  add_assoc x y z := JamesElem.ext fun n => R.add_assoc (x.seq n) (y.seq n) (z.seq n)
  zero_add x := JamesElem.ext fun n => R.zero_add (x.seq n)
  add_neg_cancel x := JamesElem.ext fun n => R.add_neg_cancel (x.seq n)
  smul_add a x y := JamesElem.ext fun n => R.left_distrib a (x.seq n) (y.seq n)
  add_smul a b x := JamesElem.ext fun n => R.right_distrib a b (x.seq n)
  mul_smul a b x := JamesElem.ext fun n => R.mul_assoc a b (x.seq n)
  one_smul x := JamesElem.ext fun n => R.one_mul (x.seq n)
  norm_nonneg x := R.sqrt_nonneg _
  norm_eq_zero x := by
    constructor
    · intro h
      apply JamesElem.ext; intro n
      have h1 := JamesElem.abs_coord_le_norm x n
      rw [h] at h1
      exact abs_eq_zero_R (R.le_antisymm h1 (R.abs_nonneg _))
    · rintro rfl
      apply R.le_antisymm ?_ (R.sqrt_nonneg _)
      apply R.sqrt_le_of_le_sq (R.le_refl 0)
      rw [R.zero_mul]
      apply JamesElem.normSq_le
      intro m p _
      unfold jamesSum
      have h0 : (fun i : Fin m => (JamesElem.zero.seq (p i.succ) - JamesElem.zero.seq (p i.castSucc)) *
          (JamesElem.zero.seq (p i.succ) - JamesElem.zero.seq (p i.castSucc))) = fun _ => 0 := by
        funext _; show ((0 : R) - 0) * ((0 : R) - 0) = 0; rw [R.sub_self, R.zero_mul]
      rw [h0, finSum_R_const, R.mul_zero]; exact R.le_refl 0
  norm_smul a x := by
    have hsq_eq : JamesElem.normSq (JamesElem.smul a x) = a * a * JamesElem.normSq x := by
      have hsum : ∀ m p, jamesSum (fun n => a * x.seq n) m p = a * a * jamesSum x.seq m p := fun m p => by
        unfold jamesSum; rw [← finSum_R_mul_left]; congr 1; funext i
        rw [← R.mul_sub]
        have hmul : (a * (x.seq (p i.succ) - x.seq (p i.castSucc))) * (a * (x.seq (p i.succ) - x.seq (p i.castSucc))) =
            a * a * ((x.seq (p i.succ) - x.seq (p i.castSucc)) * (x.seq (p i.succ) - x.seq (p i.castSucc))) := by
          rw [R.mul_assoc, ← R.mul_assoc (x.seq (p i.succ) - x.seq (p i.castSucc)) a,
              R.mul_comm (x.seq (p i.succ) - x.seq (p i.castSucc)) a, R.mul_assoc a, ← R.mul_assoc]
        exact hmul
      apply R.le_antisymm
      · apply JamesElem.normSq_le; intro m p hp
        show jamesSum (fun n => a * x.seq n) m p ≤ a * a * JamesElem.normSq x
        rw [hsum]; exact R.mul_le_mul_of_nonneg_left (JamesElem.jamesSum_le_normSq x m p hp) (R.sq_nonneg a)
      · by_cases ha0 : a = 0
        · rw [ha0, R.zero_mul, R.zero_mul]; exact JamesElem.normSq_nonneg _
        · have ha2 : 0 < a * a := by
            have h := R.abs_nonneg a
            have hne : R.abs a ≠ 0 := fun h0 => ha0 (abs_eq_zero_R h0)
            have hpos : 0 < R.abs a := R.lt_iff_le_and_ne.mpr ⟨h, fun h0 => hne h0.symm⟩
            have := R.mul_pos hpos hpos
            rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg a)] at this; exact this
          have hle : JamesElem.normSq x ≤ R.inv (a * a) * JamesElem.normSq (JamesElem.smul a x) := by
            apply JamesElem.normSq_le; intro m p hp
            have h1 := JamesElem.jamesSum_le_normSq (JamesElem.smul a x) m p hp
            show jamesSum x.seq m p ≤ _
            have h1' : a * a * jamesSum x.seq m p ≤ JamesElem.normSq (JamesElem.smul a x) := by
              rw [← hsum]; exact h1
            have h2 := R.mul_le_mul_of_nonneg_left h1' (R.le_of_lt (R.inv_pos ha2))
            rw [← R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp ha2).2.symm, R.one_mul] at h2
            exact h2
          have h3 := R.mul_le_mul_of_nonneg_left hle (R.le_of_lt ha2)
          rw [← R.mul_assoc, R.mul_inv_cancel (R.lt_iff_le_and_ne.mp ha2).2.symm, R.one_mul] at h3
          exact h3
    have hprod_eq : (R.abs a * JamesElem.norm x) * (R.abs a * JamesElem.norm x) = a * a * JamesElem.normSq x := by
      calc (R.abs a * JamesElem.norm x) * (R.abs a * JamesElem.norm x)
          = (R.abs a * R.abs a) * (JamesElem.norm x * JamesElem.norm x) := by
            rw [R.mul_assoc, ← R.mul_assoc (JamesElem.norm x) (R.abs a),
                R.mul_comm (JamesElem.norm x) (R.abs a), R.mul_assoc (R.abs a), ← R.mul_assoc]
        _ = a * a * JamesElem.normSq x := by
            rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg a), JamesElem.norm_sq_eq]
    apply R.le_antisymm
    · apply R.sqrt_le_of_le_sq (R.mul_nonneg (R.abs_nonneg a) (R.sqrt_nonneg _))
      rw [hsq_eq, ← hprod_eq]; exact R.le_refl _
    · apply R.le_sqrt_of_sq_le (JamesElem.normSq_nonneg _)
      rw [hsq_eq, hprod_eq]; exact R.le_refl _
  norm_add x y := by
    apply R.sqrt_le_of_le_sq (by
      have := R.add_le_add (R.sqrt_nonneg (JamesElem.normSq x)) (R.sqrt_nonneg (JamesElem.normSq y))
      rw [R.add_zero] at this; exact this)
    apply JamesElem.normSq_le
    intro m p hp
    have hmink := minkowski_fin
      (fun i : Fin m => x.seq (p i.succ) - x.seq (p i.castSucc))
      (fun i : Fin m => y.seq (p i.succ) - y.seq (p i.castSucc))
    have hadd_eq : jamesSum (fun n => x.seq n + y.seq n) m p =
        R.finSum 0 (· + ·) (fun i : Fin m =>
          ((x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc))) *
          ((x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc)))) := by
      unfold jamesSum; congr 1; funext i
      have h4 : (x.seq (p i.succ) + y.seq (p i.succ)) - (x.seq (p i.castSucc) + y.seq (p i.castSucc)) =
          (x.seq (p i.succ) - x.seq (p i.castSucc)) + (y.seq (p i.succ) - y.seq (p i.castSucc)) := by
        simp only [R.sub_def, R.neg_add]
        rw [R.add_assoc (x.seq (p i.succ)), ← R.add_assoc (y.seq (p i.succ)) (-(x.seq (p i.castSucc))),
            R.add_comm (y.seq (p i.succ)) (-(x.seq (p i.castSucc))),
            R.add_assoc (-(x.seq (p i.castSucc))), ← R.add_assoc]
      rw [h4]
    have hx_le : R.sqrt (jamesSum x.seq m p) ≤ JamesElem.norm x :=
      R.sqrt_le_of_le_sq (R.sqrt_nonneg _) (by rw [JamesElem.norm_sq_eq]; exact JamesElem.jamesSum_le_normSq x m p hp)
    have hy_le : R.sqrt (jamesSum y.seq m p) ≤ JamesElem.norm y :=
      R.sqrt_le_of_le_sq (R.sqrt_nonneg _) (by rw [JamesElem.norm_sq_eq]; exact JamesElem.jamesSum_le_normSq y m p hp)
    have hle : R.sqrt (jamesSum (fun n => x.seq n + y.seq n) m p) ≤ JamesElem.norm x + JamesElem.norm y := by
      rw [hadd_eq]; exact R.le_trans hmink (R.add_le_add hx_le hy_le)
    have hsq := R.mul_le_mul_of_nonneg hle hle (R.sqrt_nonneg _)
      (by have := R.add_le_add (R.sqrt_nonneg (JamesElem.normSq x)) (R.sqrt_nonneg (JamesElem.normSq y))
          rw [R.add_zero] at this; exact this)
    rw [R.sqrt_sq_eq (JamesElem.jamesSum_nonneg _ _ _)] at hsq
    exact hsq

/-! ### Part 6b-1: Separability of the James space J -/

theorem finSum_R_indicator_le_one {m : Nat} (p : Fin m → Nat)
    (hinj : ∀ i j : Fin m, p i = p j → i = j) (n : Nat) :
    R.finSum 0 (· + ·) (fun i : Fin m => if p i = n then (1 : R) else 0) ≤ 1 := by
  induction m with
  | zero => exact R.le_of_lt R.zero_lt_one
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun i : Fin k => if p i.castSucc = n then (1 : R) else 0) +
         (if p ⟨k, Nat.lt_succ_self k⟩ = n then (1 : R) else 0) ≤ 1
    by_cases hlast : p ⟨k, Nat.lt_succ_self k⟩ = n
    · simp only [hlast, ↓reduceIte]
      have hprev : (fun i : Fin k => if p i.castSucc = n then (1 : R) else 0) = fun _ => 0 := by
        funext i
        have hne : p i.castSucc ≠ n := fun heq => by
          have := hinj i.castSucc ⟨k, Nat.lt_succ_self k⟩ (heq.trans hlast.symm)
          have hval := congrArg Fin.val this
          dsimp at hval; omega
        simp [hne]
      rw [hprev, finSum_R_const, R.mul_zero, R.zero_add]
      exact R.le_refl 1
    · simp only [hlast, ↓reduceIte, R.add_zero]
      exact ih (fun i => p i.castSucc) (fun i j heq => by
        have h1 := hinj i.castSucc j.castSucc heq
        have h2 : i.val = j.val := congrArg (fun x : Fin (k + 1) => x.val) h1
        exact Fin.ext h2)

theorem strictInc_lt_of_lt {m : Nat} {p : Fin (m + 1) → Nat} (hp : StrictInc p)
    {i j : Fin (m + 1)} (hij : i.val < j.val) : p i < p j := by
  have hgen : ∀ (d : Nat) (a : Fin (m + 1)) (h : a.val + d < m + 1),
      d > 0 → p a < p ⟨a.val + d, h⟩ := by
    intro d
    induction d with
    | zero => intro _ _ hd; omega
    | succ d' ih =>
      intro a h _
      cases d' with
      | zero =>
        have hstep := hp ⟨a.val, by omega⟩
        exact hstep
      | succ d'' =>
        have h1 := ih a (by omega) (by omega)
        have h2 := hp ⟨a.val + (d'' + 1), by omega⟩
        exact Nat.lt_trans h1 h2
  have hdiff : j.val = i.val + (j.val - i.val) := by omega
  have hlt := hgen (j.val - i.val) i (by omega) (by omega)
  have heq : (⟨i.val + (j.val - i.val), by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
  rw [heq] at hlt
  exact hlt

theorem strictInc_inj {m : Nat} {p : Fin (m + 1) → Nat} (hp : StrictInc p)
    {i j : Fin (m + 1)} (heq : p i = p j) : i = j := by
  by_cases hlt : i.val < j.val
  · exact absurd heq (Nat.ne_of_lt (strictInc_lt_of_lt hp hlt))
  · by_cases hgt : j.val < i.val
    · exact absurd heq.symm (Nat.ne_of_lt (strictInc_lt_of_lt hp hgt))
    · exact Fin.ext (by omega)

theorem R_one_add_one_eq_two : (1 : R) + 1 = 2 := by
  show R.ofNat 1 + 1 = R.ofNat 2
  exact (ofNat_succ_eq 1).symm

/-- Standard unit vector e_n in James space J. -/
noncomputable def james_e (n : Nat) : JamesElem where
  seq k := if k = n then 1 else 0
  tendsto_zero ε hε := ⟨n + 1, fun k hk => by
    have hne : k ≠ n := by omega
    dsimp only; simp only [hne, ↓reduceIte]
    rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε⟩
  bounded := ⟨2, R.le_of_lt R.zero_lt_two, fun m p hp => by
    unfold jamesSum
    have hle : R.finSum 0 (· + ·) (fun i : Fin m =>
        ((if p i.succ = n then (1 : R) else 0) - (if p i.castSucc = n then 1 else 0)) *
        ((if p i.succ = n then 1 else 0) - (if p i.castSucc = n then 1 else 0))) ≤
      R.finSum 0 (· + ·) (fun i : Fin m =>
        (if p i.succ = n then (1 : R) else 0) + (if p i.castSucc = n then 1 else 0)) := by
      refine finSum_R_le fun i => ?_
      by_cases h1 : p i.succ = n <;> by_cases h2 : p i.castSucc = n
      · simp only [h1, h2, ↓reduceIte]; rw [R.sub_self, R.zero_mul, R_one_add_one_eq_two]
        exact R.le_of_lt R.zero_lt_two
      · simp only [h1, h2, ↓reduceIte]; rw [R.sub_def, R.neg_zero, R.add_zero, R.mul_one]
        exact R.le_refl 1
      · simp only [h1, h2, ↓reduceIte]; rw [R.sub_def, R.zero_add, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_one, R.zero_add]
        exact R.le_refl 1
      · simp only [h1, h2, ↓reduceIte]; rw [R.sub_self, R.zero_mul, R.add_zero]; exact R.le_refl 0
    have hsplit : R.finSum 0 (· + ·) (fun i : Fin m =>
        (if p i.succ = n then (1 : R) else 0) + (if p i.castSucc = n then 1 else 0)) =
      R.finSum 0 (· + ·) (fun i : Fin m => if p i.succ = n then (1 : R) else 0) +
      R.finSum 0 (· + ·) (fun i : Fin m => if p i.castSucc = n then (1 : R) else 0) :=
      finSum_R_add _ _
    have hs1 : R.finSum 0 (· + ·) (fun i : Fin m => if p i.succ = n then (1 : R) else 0) ≤ 1 :=
      finSum_R_indicator_le_one (fun i : Fin m => p i.succ) (fun i j heq => by
        have := strictInc_inj hp heq
        exact Fin.ext (by have h := congrArg Fin.val this; dsimp at h; omega)) n
    have hs2 : R.finSum 0 (· + ·) (fun i : Fin m => if p i.castSucc = n then (1 : R) else 0) ≤ 1 :=
      finSum_R_indicator_le_one (fun i : Fin m => p i.castSucc) (fun i j heq => by
        have := strictInc_inj hp heq
        exact Fin.ext (by have h := congrArg Fin.val this; dsimp at h; omega)) n
    exact R.le_trans hle (by rw [hsplit, ← R_one_add_one_eq_two]; exact R.add_le_add hs1 hs2)⟩

/-- Coordinate projection P_N x = ∑_{i < N} x(i) e_i. -/
noncomputable def james_proj (x : JamesElem) (N : Nat) : JamesElem :=
  R.finSum JamesSpace.zero JamesSpace.add (fun i : Fin N => JamesSpace.smul (x.seq i.val) (james_e i.val))

theorem james_proj_seq (x : JamesElem) (N k : Nat) :
    (james_proj x N).seq k = if k < N then x.seq k else 0 := by
  induction N with
  | zero =>
    show (0 : R) = if k < 0 then x.seq k else 0
    simp
  | succ j ih =>
    show (james_proj x j).seq k + x.seq j * (if k = j then 1 else 0) = if k < j + 1 then x.seq k else 0
    rw [ih]
    by_cases hlt : k < j
    · have hne : k ≠ j := by omega
      have hlt1 : k < j + 1 := by omega
      simp only [hlt, hne, hlt1, ↓reduceIte]; rw [R.mul_zero, R.add_zero]
    · by_cases heq : k = j
      · subst heq
        simp only [Nat.lt_irrefl, Nat.lt_succ_self, ↓reduceIte]; rw [R.mul_one, R.zero_add]
      · have hlt1 : ¬ k < j + 1 := by omega
        simp only [hlt, heq, hlt1, ↓reduceIte]; rw [R.mul_zero, R.add_zero]

theorem james_sub_proj_seq (x : JamesElem) (N k : Nat) :
    (JamesSpace.sub x (james_proj x N)).seq k = if k < N then 0 else x.seq k := by
  show x.seq k + -((james_proj x N).seq k) = if k < N then 0 else x.seq k
  rw [james_proj_seq]
  by_cases hlt : k < N
  · simp only [hlt, ↓reduceIte]; exact R.add_neg_cancel _
  · simp only [hlt, ↓reduceIte]; rw [R.neg_zero, R.add_zero]

/-- A sub-sum of a strictly increasing partition starting at index `start` is bounded by `jamesSum` of the shifted partition. -/
theorem jamesSum_tail_split (x : JamesElem) (N m : Nat) (p : Fin (m + 1) → Nat) (hp : StrictInc p)
    (hsmall : ∀ k, N ≤ k → R.abs (x.seq k) * R.abs (x.seq k) ≤ δ) (hδnn : 0 ≤ δ) :
    ∃ (m' : Nat) (q : Fin (m' + 1) → Nat),
      StrictInc q ∧ (N ≤ q ⟨0, Nat.zero_lt_succ m'⟩) ∧
      jamesSum (fun k => if k < N then 0 else x.seq k) m p ≤ δ + jamesSum x.seq m' q := by
  by_cases hall : ∀ i : Fin (m + 1), p i < N
  · refine ⟨0, fun _ => N, fun i => Fin.elim0 i, Nat.le_refl N, ?_⟩
    have h0 : jamesSum (fun k => if k < N then 0 else x.seq k) m p = 0 := by
      unfold jamesSum
      have hf : (fun i : Fin m =>
          ((if p i.succ < N then 0 else x.seq (p i.succ)) - (if p i.castSucc < N then 0 else x.seq (p i.castSucc))) *
          ((if p i.succ < N then 0 else x.seq (p i.succ)) - (if p i.castSucc < N then 0 else x.seq (p i.castSucc)))) =
          fun _ => 0 := by
        funext i; simp only [hall i.succ, hall i.castSucc, ↓reduceIte]; rw [R.sub_self, R.zero_mul]
      rw [hf, finSum_R_const, R.mul_zero]
    rw [h0]; show 0 ≤ δ + 0; rw [R.add_zero]; exact hδnn
  · have hex : ∃ k : Nat, ∃ hk : k < m + 1, N ≤ p ⟨k, hk⟩ := by
      apply Classical.byContradiction; intro hno
      apply hall; intro i
      exact Classical.byContradiction fun hge => hno ⟨i.val, i.isLt, Nat.le_of_not_lt hge⟩
    let P : Nat → Prop := fun k => ∃ hk : k < m + 1, N ≤ p ⟨k, hk⟩
    have hmin_ex : ∃ k0, P k0 ∧ ∀ j < k0, ¬ P j := by
      have hgen : ∀ n, (∃ k ≤ n, P k) → ∃ k0, P k0 ∧ ∀ j < k0, ¬ P j := by
        intro n
        induction n with
        | zero =>
          rintro ⟨k, hk, hPk⟩
          have hk0 : k = 0 := by omega
          subst hk0; exact ⟨0, hPk, fun j hj => by omega⟩
        | succ n' ih =>
          rintro ⟨k, hk, hPk⟩
          by_cases hex' : ∃ k' ≤ n', P k'
          · exact ih hex'
          · have hkeq : k = n' + 1 := by
              apply Classical.byContradiction; intro hne
              exact hex' ⟨k, by omega, hPk⟩
            subst hkeq
            exact ⟨n' + 1, hPk, fun j hj hPj => hex' ⟨j, by omega, hPj⟩⟩
      rcases hex with ⟨k, hPk⟩
      exact hgen k ⟨k, Nat.le_refl k, hPk⟩
    rcases hmin_ex with ⟨k0, ⟨hk0_lt, hk0_ge⟩, hk0_min⟩
    have hlt_before : ∀ j : Nat, (hj : j < k0) → p ⟨j, by omega⟩ < N := fun j hj =>
      Classical.byContradiction fun hge => hk0_min j hj ⟨by omega, Nat.le_of_not_lt hge⟩
    have hge_after : ∀ j : Nat, (hj : j < m + 1) → k0 ≤ j → N ≤ p ⟨j, hj⟩ := fun j hj hge => by
      by_cases heq : j = k0
      · subst heq; exact hk0_ge
      · exact Nat.le_trans hk0_ge (Nat.le_of_lt (strictInc_lt_of_lt hp (show k0 < j by omega)))
    let m' := m - k0
    let q : Fin (m' + 1) → Nat := fun j => p ⟨k0 + j.val, by omega⟩
    have hq_inc : StrictInc q := fun i => hp ⟨k0 + i.val, by omega⟩
    have hq0 : N ≤ q ⟨0, Nat.zero_lt_succ m'⟩ := by
      show N ≤ p ⟨k0 + 0, _⟩; simpa using hk0_ge
    refine ⟨m', q, hq_inc, hq0, ?_⟩
    have hsplit : ∀ (r : Nat) (hr : r ≤ m),
        R.finSum 0 (· + ·) (fun i : Fin r =>
          ((if p ⟨i.val + 1, by omega⟩ < N then 0 else x.seq (p ⟨i.val + 1, by omega⟩)) -
           (if p ⟨i.val, by omega⟩ < N then 0 else x.seq (p ⟨i.val, by omega⟩))) *
          ((if p ⟨i.val + 1, by omega⟩ < N then 0 else x.seq (p ⟨i.val + 1, by omega⟩)) -
           (if p ⟨i.val, by omega⟩ < N then 0 else x.seq (p ⟨i.val, by omega⟩)))) ≤
        (if r ≤ k0 then (if r = k0 ∧ k0 > 0 then δ else 0)
         else δ + R.finSum 0 (· + ·) (fun j : Fin (r - k0) =>
           (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)) *
           (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)))) := by
      intro r
      induction r with
      | zero =>
        intro _
        show (0 : R) ≤ if 0 ≤ k0 then (if 0 = k0 ∧ k0 > 0 then δ else 0) else _
        have h1 : 0 ≤ k0 := Nat.zero_le k0
        have h2 : ¬ (0 = k0 ∧ k0 > 0) := by omega
        simp only [h1, h2, ↓reduceIte]
        exact R.le_refl 0
      | succ r' ih =>
        intro hr
        have ihr := ih (by omega)
        show R.finSum 0 (· + ·) (fun i : Fin r' => _) +
             (((if p ⟨r' + 1, by omega⟩ < N then 0 else x.seq (p ⟨r' + 1, by omega⟩)) -
               (if p ⟨r', by omega⟩ < N then 0 else x.seq (p ⟨r', by omega⟩))) *
              ((if p ⟨r' + 1, by omega⟩ < N then 0 else x.seq (p ⟨r' + 1, by omega⟩)) -
               (if p ⟨r', by omega⟩ < N then 0 else x.seq (p ⟨r', by omega⟩)))) ≤ _
        by_cases h1 : r' + 1 < k0
        · have h1' : r' ≤ k0 := by omega
          have h1'' : ¬ (r' = k0 ∧ k0 > 0) := by omega
          have h2 : r' + 1 ≤ k0 := by omega
          have h2' : ¬ (r' + 1 = k0 ∧ k0 > 0) := by omega
          simp only [h1', h1'', ↓reduceIte] at ihr
          simp only [h2, h2', hlt_before (r' + 1) h1, hlt_before r' (by omega), ↓reduceIte]
          rw [R.sub_self, R.zero_mul, R.add_zero]
          exact ihr
        · by_cases h2 : r' + 1 = k0
          · have h1' : r' ≤ k0 := by omega
            have h1'' : ¬ (r' = k0 ∧ k0 > 0) := by omega
            have h2' : r' + 1 ≤ k0 := by omega
            have h2'' : r' + 1 = k0 ∧ k0 > 0 := by omega
            have hge1 : ¬ p ⟨r' + 1, by omega⟩ < N := Nat.not_lt.mpr (hge_after (r' + 1) (by omega) (by omega))
            simp only [h1', h1'', ↓reduceIte] at ihr
            simp only [hge1, hlt_before r' (by omega), ↓reduceIte]
            rw [R.sub_def, R.neg_zero, R.add_zero]
            have hterm : x.seq (p ⟨r' + 1, by omega⟩) * x.seq (p ⟨r' + 1, by omega⟩) ≤ δ := by
              rw [← R.abs_of_nonneg (R.sq_nonneg _), R.abs_mul]
              exact hsmall _ (hge_after (r' + 1) (by omega) (by omega))
            have hadd := R.add_le_add ihr hterm
            rw [R.zero_add] at hadd
            have hrhs : (if r' + 1 ≤ k0 then (if r' + 1 = k0 ∧ k0 > 0 then δ else 0)
              else δ + R.finSum 0 (· + ·) (fun j : Fin (r' + 1 - k0) =>
                (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)) *
                (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)))) = δ := by
              simp [h2'']
            rw [hrhs]; exact hadd
          · have hk0_le : k0 ≤ r' := by omega
            have hnot : ¬ r' + 1 ≤ k0 := by omega
            have hge1 : ¬ p ⟨r' + 1, by omega⟩ < N := Nat.not_lt.mpr (hge_after (r' + 1) (by omega) (by omega))
            have hge0 : ¬ p ⟨r', by omega⟩ < N := Nat.not_lt.mpr (hge_after r' (by omega) hk0_le)
            simp only [hnot, hge1, hge0, ↓reduceIte]
            have hdiff_eq : r' + 1 - k0 = (r' - k0) + 1 := by omega
            by_cases hr'k0 : r' = k0
            · subst hr'k0
              have hle' : r' ≤ r' := Nat.le_refl r'
              simp only [hle', ↓reduceIte] at ihr
              have hpre : R.finSum 0 (· + ·) (fun i : Fin r' =>
                  ((if p ⟨i.val + 1, by omega⟩ < N then 0 else x.seq (p ⟨i.val + 1, by omega⟩)) -
                   (if p ⟨i.val, by omega⟩ < N then 0 else x.seq (p ⟨i.val, by omega⟩))) *
                  ((if p ⟨i.val + 1, by omega⟩ < N then 0 else x.seq (p ⟨i.val + 1, by omega⟩)) -
                   (if p ⟨i.val, by omega⟩ < N then 0 else x.seq (p ⟨i.val, by omega⟩)))) ≤ δ := by
                by_cases hpos : r' > 0
                · simp [hpos] at ihr; exact ihr
                · simp [hpos] at ihr; exact R.le_trans ihr hδnn
              have hsub1 : r' + 1 - r' = 1 := by omega
              have hfin1 : R.finSum 0 (· + ·) (fun j : Fin (r' + 1 - r') =>
                  (x.seq (p ⟨r' + j.val + 1, by omega⟩) - x.seq (p ⟨r' + j.val, by omega⟩)) *
                  (x.seq (p ⟨r' + j.val + 1, by omega⟩) - x.seq (p ⟨r' + j.val, by omega⟩))) =
                  (x.seq (p ⟨r' + 1, by omega⟩) - x.seq (p ⟨r', by omega⟩)) *
                  (x.seq (p ⟨r' + 1, by omega⟩) - x.seq (p ⟨r', by omega⟩)) := by
                have hcast : ∀ (d : Nat) (hd : d = 1) (f : Fin d → R),
                    R.finSum 0 (· + ·) f = f ⟨0, by omega⟩ := by
                  intro d hd; subst hd; intro f; show 0 + f ⟨0, _⟩ = f ⟨0, _⟩; rw [R.zero_add]
                rw [hcast (r' + 1 - r') hsub1]
                rfl
              rw [hfin1]
              exact R.add_le_add_right hpre _
            · have hnot' : ¬ r' ≤ k0 := by omega
              simp only [hnot', ↓reduceIte] at ihr
              have hfin_step : R.finSum 0 (· + ·) (fun j : Fin (r' + 1 - k0) =>
                  (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)) *
                  (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩))) =
                  R.finSum 0 (· + ·) (fun j : Fin (r' - k0) =>
                  (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩)) *
                  (x.seq (p ⟨k0 + j.val + 1, by omega⟩) - x.seq (p ⟨k0 + j.val, by omega⟩))) +
                  (x.seq (p ⟨r' + 1, by omega⟩) - x.seq (p ⟨r', by omega⟩)) *
                  (x.seq (p ⟨r' + 1, by omega⟩) - x.seq (p ⟨r', by omega⟩)) := by
                have hcast : ∀ (d : Nat) (hd : d = r' - k0 + 1) (f : Fin d → R),
                    R.finSum 0 (· + ·) f =
                    R.finSum 0 (· + ·) (fun j : Fin (r' - k0) => f ⟨j.val, by omega⟩) +
                    f ⟨r' - k0, by omega⟩ := by
                  intro d hd; subst hd; intro f; rfl
                rw [hcast (r' + 1 - k0) hdiff_eq]
                congr 1
                have he1 : (⟨k0 + (r' - k0) + 1, by omega⟩ : Fin (m + 1)) = ⟨r' + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have he0 : (⟨k0 + (r' - k0), by omega⟩ : Fin (m + 1)) = ⟨r', by omega⟩ := Fin.ext (by dsimp; omega)
                rw [he1, he0]
              rw [hfin_step, ← R.add_assoc]
              exact R.add_le_add_right ihr _
    have hmain := hsplit m (Nat.le_refl m)
    by_cases hmk0 : m ≤ k0
    · simp only [hmk0, ↓reduceIte] at hmain
      have hm'0 : m' = 0 := by omega
      have hq0_sum : jamesSum x.seq m' q = 0 := by
        unfold jamesSum
        have hcast : ∀ (d : Nat) (hd : d = 0) (f : Fin d → R), R.finSum 0 (· + ·) f = 0 := by
          intro d hd; subst hd; intro _; rfl
        exact hcast m' hm'0 _
      rw [hq0_sum, R.add_zero]
      by_cases hcond : m = k0 ∧ k0 > 0
      · simp [hcond] at hmain; exact hmain
      · simp [hcond] at hmain; exact R.le_trans hmain hδnn
    · simp only [hmk0, ↓reduceIte] at hmain
      exact hmain

/-- Concatenating two strictly increasing partitions with a strict gap adds their jamesSums (plus a nonnegative bridge term). -/
theorem jamesSum_concat (a : Nat → R) (m1 m2 : Nat)
    (p1 : Fin (m1 + 1) → Nat) (p2 : Fin (m2 + 1) → Nat)
    (hp1 : StrictInc p1) (hp2 : StrictInc p2)
    (hgap : p1 ⟨m1, Nat.lt_succ_self m1⟩ < p2 ⟨0, Nat.zero_lt_succ m2⟩) :
    ∃ (p : Fin (m1 + 1 + m2 + 1) → Nat),
      StrictInc p ∧
      p ⟨m1 + 1 + m2, Nat.lt_succ_self _⟩ = p2 ⟨m2, Nat.lt_succ_self m2⟩ ∧
      jamesSum a m1 p1 + jamesSum a m2 p2 ≤ jamesSum a (m1 + 1 + m2) p := by
  let p : Fin (m1 + 1 + m2 + 1) → Nat := fun i =>
    if h : i.val < m1 + 1 then p1 ⟨i.val, h⟩ else p2 ⟨i.val - (m1 + 1), by omega⟩
  have hp : StrictInc p := fun i => by
    show (if h : i.val < m1 + 1 then p1 ⟨i.val, h⟩ else p2 ⟨i.val - (m1 + 1), by omega⟩) <
         (if h : i.val + 1 < m1 + 1 then p1 ⟨i.val + 1, h⟩ else p2 ⟨i.val + 1 - (m1 + 1), by omega⟩)
    by_cases h1 : i.val + 1 < m1 + 1
    · have h0 : i.val < m1 + 1 := by omega
      simp only [h0, h1, ↓reduceDIte]
      exact hp1 ⟨i.val, by omega⟩
    · by_cases h0 : i.val < m1 + 1
      · simp only [h0, h1, ↓reduceDIte]
        have hi : i.val = m1 := by omega
        have heq1 : (⟨i.val, h0⟩ : Fin (m1 + 1)) = ⟨m1, Nat.lt_succ_self m1⟩ := Fin.ext hi
        have heq2 : (⟨i.val + 1 - (m1 + 1), by omega⟩ : Fin (m2 + 1)) = ⟨0, Nat.zero_lt_succ m2⟩ := Fin.ext (by dsimp; omega)
        rw [heq1, heq2]; exact hgap
      · simp only [h0, h1, ↓reduceDIte]
        have hstep := hp2 ⟨i.val - (m1 + 1), by omega⟩
        have heq : (⟨i.val + 1 - (m1 + 1), by omega⟩ : Fin (m2 + 1)) = (⟨i.val - (m1 + 1), by omega⟩ : Fin m2).succ :=
          Fin.ext (by dsimp; omega)
        rw [heq]; exact hstep
  have hlast : p ⟨m1 + 1 + m2, Nat.lt_succ_self _⟩ = p2 ⟨m2, Nat.lt_succ_self m2⟩ := by
    show (if h : m1 + 1 + m2 < m1 + 1 then _ else p2 ⟨m1 + 1 + m2 - (m1 + 1), _⟩) = _
    have hnot : ¬ m1 + 1 + m2 < m1 + 1 := by omega
    simp only [hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by dsimp; omega)
  refine ⟨p, hp, hlast, ?_⟩
  have hgen : ∀ (r : Nat) (hr : r ≤ m2),
      jamesSum a m1 p1 +
      R.finSum 0 (· + ·) (fun j : Fin r =>
        (a (p2 ⟨j.val + 1, by omega⟩) - a (p2 ⟨j.val, by omega⟩)) *
        (a (p2 ⟨j.val + 1, by omega⟩) - a (p2 ⟨j.val, by omega⟩))) ≤
      R.finSum 0 (· + ·) (fun i : Fin (m1 + 1 + r) =>
        (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩)) *
        (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩))) := by
    intro r
    induction r with
    | zero =>
      intro _
      show jamesSum a m1 p1 + 0 ≤
        R.finSum 0 (· + ·) (fun i : Fin m1 =>
          (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩)) *
          (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩))) +
        (a (p ⟨m1 + 1, by omega⟩) - a (p ⟨m1, by omega⟩)) *
        (a (p ⟨m1 + 1, by omega⟩) - a (p ⟨m1, by omega⟩))
      rw [R.add_zero]
      have hfirst : R.finSum 0 (· + ·) (fun i : Fin m1 =>
          (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩)) *
          (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩))) = jamesSum a m1 p1 := by
        unfold jamesSum; congr 1; funext i
        have h1 : p ⟨i.val + 1, by omega⟩ = p1 i.succ := by
          show (if h : i.val + 1 < m1 + 1 then p1 ⟨i.val + 1, h⟩ else _) = p1 i.succ
          have hlt : i.val + 1 < m1 + 1 := by omega
          simp only [hlt, ↓reduceDIte]; rfl
        have h0 : p ⟨i.val, by omega⟩ = p1 i.castSucc := by
          show (if h : i.val < m1 + 1 then p1 ⟨i.val, h⟩ else _) = p1 i.castSucc
          have hlt : i.val < m1 + 1 := by omega
          simp only [hlt, ↓reduceDIte]; rfl
        rw [h1, h0]
      rw [hfirst]
      have hnn := R.sq_nonneg (a (p ⟨m1 + 1, by omega⟩) - a (p ⟨m1, by omega⟩))
      have := R.add_le_add_left hnn (jamesSum a m1 p1)
      rw [R.add_zero] at this; exact this
    | succ r' ih =>
      intro hr
      have ihr := ih (by omega)
      have hnot1 : ¬ m1 + 1 + r' + 1 < m1 + 1 := by omega
      have hnot0 : ¬ m1 + 1 + r' < m1 + 1 := by omega
      have heq1 : p ⟨m1 + 1 + r' + 1, by omega⟩ = p2 ⟨r' + 1, by omega⟩ := by
        show (if h : m1 + 1 + r' + 1 < m1 + 1 then _ else p2 ⟨m1 + 1 + r' + 1 - (m1 + 1), _⟩) = _
        simp only [hnot1, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      have heq0 : p ⟨m1 + 1 + r', by omega⟩ = p2 ⟨r', by omega⟩ := by
        show (if h : m1 + 1 + r' < m1 + 1 then _ else p2 ⟨m1 + 1 + r' - (m1 + 1), _⟩) = _
        simp only [hnot0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      have hstep :
          (jamesSum a m1 p1 +
            R.finSum 0 (· + ·) (fun j : Fin r' =>
              (a (p2 ⟨j.val + 1, by omega⟩) - a (p2 ⟨j.val, by omega⟩)) *
              (a (p2 ⟨j.val + 1, by omega⟩) - a (p2 ⟨j.val, by omega⟩)))) +
          (a (p2 ⟨r' + 1, by omega⟩) - a (p2 ⟨r', by omega⟩)) *
          (a (p2 ⟨r' + 1, by omega⟩) - a (p2 ⟨r', by omega⟩)) ≤
          R.finSum 0 (· + ·) (fun i : Fin (m1 + 1 + r') =>
            (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩)) *
            (a (p ⟨i.val + 1, by omega⟩) - a (p ⟨i.val, by omega⟩))) +
          (a (p ⟨m1 + 1 + r' + 1, by omega⟩) - a (p ⟨m1 + 1 + r', by omega⟩)) *
          (a (p ⟨m1 + 1 + r' + 1, by omega⟩) - a (p ⟨m1 + 1 + r', by omega⟩)) := by
        rw [heq1, heq0]
        exact R.add_le_add_right ihr _
      rw [R.add_assoc] at hstep
      exact hstep
  exact hgen m2 (Nat.le_refl m2)

/-- Tail norms of any element in James space J converge to 0. -/
theorem james_tail_norm_tendsto_zero (x : JamesElem) (ε : R) (hε : 0 < ε) :
    ∃ N : Nat, JamesElem.norm (JamesSpace.sub x (james_proj x N)) < ε := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ N : Nat, ε ≤ JamesElem.norm (JamesSpace.sub x (james_proj x N)) := fun N =>
    R.le_of_not_lt fun hlt => hno ⟨N, hlt⟩
  let ε2 := ε * R.inv 2
  have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  rcases x.tendsto_zero ε2 hε2 with ⟨N0, hN0⟩
  have hsmall : ∀ k, N0 ≤ k → R.abs (x.seq k) * R.abs (x.seq k) ≤ ε2 * ε2 := fun k hk => by
    have hlt := hN0 k hk
    rw [R.sub_def, R.neg_zero, R.add_zero] at hlt
    exact R.mul_le_mul_of_nonneg (R.le_of_lt hlt) (R.le_of_lt hlt) (R.abs_nonneg _) (R.le_of_lt hε2)
  have hε2sq_pos : 0 < ε2 * ε2 := R.mul_pos hε2 hε2
  have h2mul : ∀ a : R, 2 * a = a + a := fun a => by
    rw [← R_one_add_one_eq_two, R.right_distrib, R.one_mul]
  have hblock : ∀ N : Nat, N0 ≤ N →
      ∃ (m : Nat) (q : Fin (m + 1) → Nat),
        StrictInc q ∧ N ≤ q ⟨0, Nat.zero_lt_succ m⟩ ∧ ε2 * ε2 ≤ jamesSum x.seq m q := by
    intro N hN
    have hnsq_ge : ε * ε ≤ JamesElem.normSq (JamesSpace.sub x (james_proj x N)) := by
      have h1 := hge N
      have hsq := R.mul_le_mul_of_nonneg h1 h1 (R.le_of_lt hε) (R.sqrt_nonneg _)
      rw [← JamesElem.norm_sq_eq (JamesSpace.sub x (james_proj x N))]; exact hsq
    have h4 : ε * ε = (2 + 2) * (ε2 * ε2) := by
      have hε_eq : ε = 2 * ε2 := by
        show ε = 2 * (ε * R.inv 2)
        rw [R.mul_comm 2, R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.mul_one]
      have h22 : (2 : R) * 2 = 2 + 2 := h2mul 2
      calc ε * ε = (2 * ε2) * (2 * ε2) := by rw [← hε_eq]
        _ = (2 * 2) * (ε2 * ε2) := by
            rw [R.mul_assoc, ← R.mul_assoc ε2 2, R.mul_comm ε2 2, R.mul_assoc 2, ← R.mul_assoc]
        _ = (2 + 2) * (ε2 * ε2) := by rw [h22]
    have hgt : 2 * (ε2 * ε2) < JamesElem.normSq (JamesSpace.sub x (james_proj x N)) := by
      have h2lt4 : (2 : R) < 2 + 2 := by
        have := R.add_lt_add_left R.zero_lt_two 2; rw [R.add_zero] at this; exact this
      exact R.lt_of_lt_of_le (R.mul_lt_mul_of_pos_right h2lt4 hε2sq_pos) (by rw [← h4]; exact hnsq_ge)
    have hex_p : ∃ (m : Nat) (p : Fin (m + 1) → Nat),
        StrictInc p ∧ 2 * (ε2 * ε2) < jamesSum (JamesSpace.sub x (james_proj x N)).seq m p := by
      apply Classical.byContradiction; intro hno_p
      have hle_all : ∀ (m : Nat) (p : Fin (m + 1) → Nat), StrictInc p →
          jamesSum (JamesSpace.sub x (james_proj x N)).seq m p ≤ 2 * (ε2 * ε2) := fun m p hp =>
        R.le_of_not_lt fun hlt => hno_p ⟨m, p, hp, hlt⟩
      exact R.lt_irrefl _ (R.lt_of_lt_of_le hgt (JamesElem.normSq_le _ hle_all))
    rcases hex_p with ⟨m, p, hp, hsum_gt⟩
    have hseq_eq : (JamesSpace.sub x (james_proj x N)).seq = fun k => if k < N then 0 else x.seq k :=
      funext (james_sub_proj_seq x N)
    rw [hseq_eq] at hsum_gt
    rcases jamesSum_tail_split x N m p hp (fun k hk => hsmall k (Nat.le_trans hN hk)) (R.le_of_lt hε2sq_pos) with
      ⟨m', q, hq_inc, hq0, hsplit⟩
    refine ⟨m', q, hq_inc, hq0, ?_⟩
    have hlt2 : ε2 * ε2 + ε2 * ε2 < ε2 * ε2 + jamesSum x.seq m' q := by
      rw [← h2mul]; exact R.lt_of_lt_of_le hsum_gt hsplit
    have hsub := R.add_lt_add_left hlt2 (-(ε2 * ε2))
    rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at hsub
    exact R.le_of_lt hsub
  have hchain : ∀ K : Nat, ∃ (m : Nat) (p : Fin (m + 1) → Nat),
      StrictInc p ∧ N0 ≤ p ⟨m, Nat.lt_succ_self m⟩ ∧ R.ofNat (K + 1) * (ε2 * ε2) ≤ jamesSum x.seq m p := by
    intro K
    induction K with
    | zero =>
      rcases hblock N0 (Nat.le_refl N0) with ⟨m, q, hq_inc, hq0, hq_ge⟩
      have hlast : N0 ≤ q ⟨m, Nat.lt_succ_self m⟩ := by
        cases m with
        | zero => exact hq0
        | succ m' =>
          have hlt := strictInc_lt_of_lt hq_inc (i := ⟨0, Nat.zero_lt_succ (m' + 1)⟩)
            (j := ⟨m' + 1, Nat.lt_succ_self (m' + 1)⟩) (Nat.zero_lt_succ m')
          exact Nat.le_trans hq0 (Nat.le_of_lt hlt)
      refine ⟨m, q, hq_inc, hlast, ?_⟩
      show R.ofNat 1 * (ε2 * ε2) ≤ _; rw [show R.ofNat 1 = 1 from rfl, R.one_mul]; exact hq_ge
    | succ K' ih =>
      rcases ih with ⟨m1, p1, hp1, hlast1, hge1⟩
      let Nnext := p1 ⟨m1, Nat.lt_succ_self m1⟩ + 1
      rcases hblock Nnext (by omega) with ⟨m2, p2, hp2, hq0, hge2⟩
      have hgap : p1 ⟨m1, Nat.lt_succ_self m1⟩ < p2 ⟨0, Nat.zero_lt_succ m2⟩ := by omega
      rcases jamesSum_concat x.seq m1 m2 p1 p2 hp1 hp2 hgap with ⟨p, hp, hlast, hconcat⟩
      have hlast_ge : N0 ≤ p ⟨m1 + 1 + m2, Nat.lt_succ_self _⟩ := by
        rw [hlast]
        cases m2 with
        | zero => omega
        | succ m2' =>
          have hlt := strictInc_lt_of_lt hp2 (i := ⟨0, Nat.zero_lt_succ (m2' + 1)⟩)
            (j := ⟨m2' + 1, Nat.lt_succ_self (m2' + 1)⟩) (Nat.zero_lt_succ m2')
          omega
      refine ⟨m1 + 1 + m2, p, hp, hlast_ge, ?_⟩
      have hadd_eq : R.ofNat (K' + 1 + 1) * (ε2 * ε2) = R.ofNat (K' + 1) * (ε2 * ε2) + ε2 * ε2 := by
        rw [ofNat_succ_eq, R.right_distrib, R.one_mul]
      rw [hadd_eq]
      exact R.le_trans (R.add_le_add hge1 hge2) hconcat
  rcases x.bounded with ⟨M, _, hM⟩
  rcases R.archimedean (M * R.inv (ε2 * ε2)) with ⟨K, hK⟩
  rcases hchain K with ⟨m, p, hp, _, hgeK⟩
  have hleM := hM m p hp
  have hKlt : M < R.ofNat (K + 1) * (ε2 * ε2) := by
    have h1 : M * R.inv (ε2 * ε2) < R.ofNat (K + 1) :=
      R.lt_trans hK (by rw [ofNat_succ_eq]; exact R.lt_add_one _)
    have h2 := R.mul_lt_mul_of_pos_right h1 hε2sq_pos
    rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hε2sq_pos).2.symm, R.mul_one] at h2
    exact h2
  exact R.lt_irrefl _ (R.lt_of_lt_of_le (R.lt_of_lt_of_le hKlt hgeK) hleM)

/-- The James space J is separable. -/
theorem james_separable : Separable JamesSpace :=
  separable_of_span JamesSpace james_e fun x ε hε => by
    rcases james_tail_norm_tendsto_zero x ε hε with ⟨N, hN⟩
    exact ⟨N, fun i => x.seq i.val, hN⟩

/-! ### Part 6b-2: Separability of the dual J* -/

/-- Coordinate functional e_n* : J → R, x ↦ x(n). -/
noncomputable def james_eStar (n : Nat) : DualFun JamesSpace where
  toFun x := x.seq n
  map_add _ _ := rfl
  map_smul _ _ := rfl
  bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun x => by
    rw [R.one_mul]; exact JamesElem.abs_coord_le_norm x n⟩

/-- Partial sum f_N = ∑_{i < N} f(e_i) e_i* in J*. -/
noncomputable def james_dual_proj (f : DualFun JamesSpace) (N : Nat) : DualFun JamesSpace :=
  R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add
    (fun i : Fin N => (Dual JamesSpace).smul (f.toFun (james_e i.val)) (james_eStar i.val))

theorem james_dual_proj_apply (f : DualFun JamesSpace) (N : Nat) (x : JamesElem) :
    (james_dual_proj f N).toFun x = f.toFun (james_proj x N) := by
  induction N with
  | zero =>
    show (0 : R) = f.toFun JamesSpace.zero
    exact (f.map_zero).symm
  | succ j ih =>
    have h1 := f.map_add (james_proj x j) (JamesSpace.smul (x.seq j) (james_e j))
    have h2 := f.map_smul (x.seq j) (james_e j)
    show (james_dual_proj f j).toFun x + f.toFun (james_e j) * x.seq j =
         f.toFun (JamesSpace.add (james_proj x j) (JamesSpace.smul (x.seq j) (james_e j)))
    rw [h1, h2, ih, R.mul_comm]

theorem james_dual_sub_proj_apply (f : DualFun JamesSpace) (N : Nat) (x : JamesElem) :
    ((Dual JamesSpace).sub f (james_dual_proj f N)).toFun x =
    f.toFun (JamesSpace.sub x (james_proj x N)) := by
  have h1 := f.map_add x (JamesSpace.neg (james_proj x N))
  have h2 := f.map_neg (james_proj x N)
  show f.toFun x + -((james_dual_proj f N).toFun x) =
       f.toFun (JamesSpace.add x (JamesSpace.neg (james_proj x N)))
  rw [james_dual_proj_apply, h1, h2]

/-- Tail norm squared is at most twice the full norm squared: ‖x - P_N x‖_J^2 ≤ 2 ‖x‖_J^2. -/
theorem james_tail_normSq_le (x : JamesElem) (N : Nat) :
    JamesElem.normSq (JamesSpace.sub x (james_proj x N)) ≤ 2 * JamesElem.normSq x := by
  apply JamesElem.normSq_le
  intro m p hp
  have hseq : (JamesSpace.sub x (james_proj x N)).seq = fun k => if k < N then 0 else x.seq k :=
    funext (james_sub_proj_seq x N)
  rw [hseq]
  have hsmall : ∀ k, N ≤ k → R.abs (x.seq k) * R.abs (x.seq k) ≤ JamesElem.normSq x := fun k _ => by
    have h1 := JamesElem.abs_coord_le_norm x k
    have hsq := R.mul_le_mul_of_nonneg h1 h1 (R.abs_nonneg _) (R.sqrt_nonneg _)
    rw [JamesElem.norm_sq_eq] at hsq; exact hsq
  rcases jamesSum_tail_split x N m p hp hsmall (JamesElem.normSq_nonneg x) with ⟨m', q, hq_inc, _, hsplit⟩
  have hq_le := JamesElem.jamesSum_le_normSq x m' q hq_inc
  have h2 : 2 * JamesElem.normSq x = JamesElem.normSq x + JamesElem.normSq x := by
    rw [← R_one_add_one_eq_two, R.right_distrib, R.one_mul]
  rw [h2]
  exact R.le_trans hsplit (R.add_le_add_left hq_le _)

theorem james_tail_norm_le_two (x : JamesElem) (N : Nat) :
    JamesElem.norm (JamesSpace.sub x (james_proj x N)) ≤ 2 * JamesElem.norm x := by
  apply R.sqrt_le_of_le_sq (R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sqrt_nonneg _))
  show JamesElem.normSq (JamesSpace.sub x (james_proj x N)) ≤ (2 * JamesElem.norm x) * (2 * JamesElem.norm x)
  have hsq : (2 * JamesElem.norm x) * (2 * JamesElem.norm x) = (2 + 2) * JamesElem.normSq x := by
    have h22 : (2 : R) * 2 = 2 + 2 := by rw [← R_one_add_one_eq_two, R.right_distrib, R.one_mul]
    calc (2 * JamesElem.norm x) * (2 * JamesElem.norm x)
        = (2 * 2) * (JamesElem.norm x * JamesElem.norm x) := by
          rw [R.mul_assoc, ← R.mul_assoc (JamesElem.norm x) 2, R.mul_comm (JamesElem.norm x) 2,
              R.mul_assoc 2, ← R.mul_assoc]
      _ = (2 + 2) * JamesElem.normSq x := by rw [h22, JamesElem.norm_sq_eq]
  rw [hsq]
  have h2le4 : (2 : R) ≤ 2 + 2 := by
    have := R.add_le_add_left (R.le_of_lt R.zero_lt_two) 2; rw [R.add_zero] at this; exact this
  exact R.le_trans (james_tail_normSq_le x N)
    (R.mul_le_mul_of_nonneg_right h2le4 (JamesElem.normSq_nonneg x))

theorem finSum_R_swap {m K : Nat} (F : Fin m → Fin K → R) :
    R.finSum 0 (· + ·) (fun i : Fin m => R.finSum 0 (· + ·) (fun k : Fin K => F i k)) =
    R.finSum 0 (· + ·) (fun k : Fin K => R.finSum 0 (· + ·) (fun i : Fin m => F i k)) := by
  induction m with
  | zero =>
    show (0 : R) = R.finSum 0 (· + ·) (fun _ : Fin K => (0 : R))
    rw [finSum_R_const, R.mul_zero]
  | succ m' ih =>
    show R.finSum 0 (· + ·) (fun i : Fin m' => R.finSum 0 (· + ·) (fun k : Fin K => F i.castSucc k)) +
         R.finSum 0 (· + ·) (fun k : Fin K => F ⟨m', Nat.lt_succ_self m'⟩ k) =
         R.finSum 0 (· + ·) (fun k : Fin K =>
           R.finSum 0 (· + ·) (fun i : Fin m' => F i.castSucc k) + F ⟨m', Nat.lt_succ_self m'⟩ k)
    rw [ih (fun i k => F i.castSucc k), finSum_R_add]

theorem R_sub_sq_le_two_sq (a b : R) : (a - b) * (a - b) ≤ 2 * (a * a) + 2 * (b * b) := by
  have hnn : 0 ≤ (a + b) * (a + b) := R.sq_nonneg (a + b)
  have hid : (a - b) * (a - b) + (a + b) * (a + b) = 2 * (a * a) + 2 * (b * b) := by
    have h2 : ∀ x : R, 2 * x = x + x := fun x => by rw [← R_one_add_one_eq_two, R.right_distrib, R.one_mul]
    rw [h2 (a * a), h2 (b * b)]
    have he1 : (a - b) * (a - b) = (a * a + -(a * b)) + (-(a * b) + b * b) := by
      simp only [R.sub_def]
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_neg, R.neg_mul, R.neg_mul, R.mul_neg, R.neg_neg,
          R.mul_comm b a]
    have he2 : (a + b) * (a + b) = (a * a + a * b) + (a * b + b * b) := by
      rw [R.left_distrib, R.right_distrib, R.right_distrib, R.mul_comm b a]
    rw [he1, he2]
    have hc1 : (a * a + -(a * b)) + (a * a + a * b) = a * a + a * a := by
      rw [R.add_assoc (a * a), ← R.add_assoc (-(a * b)) (a * a), R.add_comm (-(a * b)) (a * a),
          R.add_assoc (a * a), R.neg_add_cancel, R.add_zero]
    have hc2 : (-(a * b) + b * b) + (a * b + b * b) = b * b + b * b := by
      rw [← R.add_assoc (-(a * b) + b * b), R.add_assoc (-(a * b)) (b * b) (a * b),
          R.add_comm (b * b) (a * b), ← R.add_assoc (-(a * b)) (a * b), R.neg_add_cancel, R.zero_add]
    calc ((a * a + -(a * b)) + (-(a * b) + b * b)) + ((a * a + a * b) + (a * b + b * b))
        = ((a * a + -(a * b)) + (a * a + a * b)) + ((-(a * b) + b * b) + (a * b + b * b)) := by
          rw [R.add_assoc (a * a + -(a * b)), ← R.add_assoc (-(a * b) + b * b) (a * a + a * b),
              R.add_comm (-(a * b) + b * b) (a * a + a * b), R.add_assoc (a * a + a * b), ← R.add_assoc]
      _ = (a * a + a * a) + (b * b + b * b) := by rw [hc1, hc2]
  have h1 := R.add_le_add_left hnn ((a - b) * (a - b))
  rw [R.add_zero, hid] at h1
  exact h1

theorem finSum_R_unique_pred_le {m : Nat} (f : Fin m → R) (P : Fin m → Prop) [DecidablePred P]
    (huniq : ∀ i j : Fin m, P i → P j → i = j)
    (hbd : ∀ i : Fin m, P i → f i ≤ B) (hBnn : 0 ≤ B) :
    R.finSum 0 (· + ·) (fun i : Fin m => if P i then f i else 0) ≤ B := by
  induction m with
  | zero => exact hBnn
  | succ k ih =>
    show R.finSum 0 (· + ·) (fun i : Fin k => if P i.castSucc then f i.castSucc else 0) +
         (if P ⟨k, Nat.lt_succ_self k⟩ then f ⟨k, Nat.lt_succ_self k⟩ else 0) ≤ B
    by_cases hlast : P ⟨k, Nat.lt_succ_self k⟩
    · simp only [hlast, ↓reduceIte]
      have hprev : (fun i : Fin k => if P i.castSucc then f i.castSucc else 0) = fun _ => 0 := by
        funext i
        have hnot : ¬ P i.castSucc := fun hPi => by
          have heq := huniq i.castSucc ⟨k, Nat.lt_succ_self k⟩ hPi hlast
          have hval : i.val = k := congrArg (fun x : Fin (k + 1) => x.val) heq
          omega
        simp [hnot]
      rw [hprev, finSum_R_const, R.mul_zero, R.zero_add]
      exact hbd ⟨k, Nat.lt_succ_self k⟩ hlast
    · simp only [hlast, ↓reduceIte, R.add_zero]
      exact ih (fun i => f i.castSucc) (fun i => P i.castSucc)
        (fun i j hi hj => Fin.ext (congrArg (fun x : Fin (k + 1) => x.val) (huniq i.castSucc j.castSucc hi hj)))
        (fun i hi => hbd i.castSucc hi)

theorem james_finSum_seq {K : Nat} (v : Fin K → JamesElem) (n : Nat) :
    (R.finSum JamesSpace.zero JamesSpace.add v).seq n =
    R.finSum 0 (· + ·) (fun k : Fin K => (v k).seq n) := by
  induction K with
  | zero => rfl
  | succ k ih =>
    show (R.finSum JamesSpace.zero JamesSpace.add (fun i : Fin k => v i.castSucc)).seq n +
         (v ⟨k, Nat.lt_succ_self k⟩).seq n =
         R.finSum 0 (· + ·) (fun i : Fin k => (v i.castSucc).seq n) +
         (v ⟨k, Nat.lt_succ_self k⟩).seq n
    rw [ih]

theorem finSum_R_eq_single {K : Nat} (f : Fin K → R) (k0 : Fin K)
    (hzero : ∀ k : Fin K, k ≠ k0 → f k = 0) :
    R.finSum 0 (· + ·) f = f k0 := by
  induction K with
  | zero => exact Fin.elim0 k0
  | succ m ih =>
    show R.finSum 0 (· + ·) (fun i : Fin m => f i.castSucc) + f ⟨m, Nat.lt_succ_self m⟩ = f k0
    by_cases hlast : k0 = ⟨m, Nat.lt_succ_self m⟩
    · subst hlast
      have h0 : (fun i : Fin m => f i.castSucc) = fun _ => 0 := by
        funext i; apply hzero; intro heq
        have hv : i.val = m := congrArg (fun x : Fin (m + 1) => x.val) heq
        omega
      rw [h0, finSum_R_const, R.mul_zero, R.zero_add]
    · have hk0_lt : k0.val < m := by
        have hlt := k0.isLt
        have hne : k0.val ≠ m := fun hv => hlast (Fin.ext hv)
        omega
      have hlast0 : f ⟨m, Nat.lt_succ_self m⟩ = 0 := hzero _ (fun heq => hlast heq.symm)
      rw [hlast0, R.add_zero]
      have hrec := ih (fun i : Fin m => f i.castSucc) ⟨k0.val, hk0_lt⟩ (fun i hi => by
        apply hzero; intro heq
        exact hi (Fin.ext (congrArg (fun x : Fin (m + 1) => x.val) heq)))
      exact hrec.trans (congrArg f (Fin.ext rfl))

theorem finSum_R_ge_term {K : Nat} (f : Fin K → R) (hnn : ∀ k : Fin K, 0 ≤ f k) (k0 : Fin K) :
    f k0 ≤ R.finSum 0 (· + ·) f := by
  let g : Fin K → R := fun k => if k = k0 then f k0 else 0
  have hgle : R.finSum 0 (· + ·) g ≤ R.finSum 0 (· + ·) f := finSum_R_le fun k => by
    by_cases h : k = k0
    · subst h; simp only [g, ↓reduceIte]; exact R.le_refl _
    · simp only [g, h, ↓reduceIte]; exact hnn k
  have hgeq : R.finSum 0 (· + ·) g = f k0 := by
    rw [finSum_R_eq_single g k0 (fun k hk => by simp [g, hk])]
    simp [g]
  rw [← hgeq]; exact hgle

/-- Disjointly supported blocks in James space J satisfy ‖∑_{k < K} v_k‖_J^2 ≤ 5 ∑_{k < K} ‖v_k‖_J^2. -/
theorem james_block_sum_normSq_le {K : Nat} (v : Fin K → JamesElem) (a b : Fin K → Nat)
    (hdisj : ∀ k1 k2 : Fin K, k1.val < k2.val → b k1 < a k2)
    (hsupp : ∀ (k : Fin K) (n : Nat), (n < a k ∨ b k < n) → (v k).seq n = 0) :
    JamesElem.normSq (R.finSum JamesSpace.zero JamesSpace.add v) ≤
    R.ofNat 5 * R.finSum 0 (· + ·) (fun k : Fin K => JamesElem.normSq (v k)) := by
  let S := R.finSum JamesSpace.zero JamesSpace.add v
  have hS_in : ∀ (k : Fin K) (n : Nat), a k ≤ n → n ≤ b k → S.seq n = (v k).seq n := by
    intro k n hlo hhi
    show (R.finSum JamesSpace.zero JamesSpace.add v).seq n = (v k).seq n
    rw [james_finSum_seq]
    exact finSum_R_eq_single (fun j : Fin K => (v j).seq n) k fun j hj => by
      apply hsupp j n
      by_cases hlt : j.val < k.val
      · right; exact Nat.lt_of_lt_of_le (hdisj j k hlt) hlo
      · left
        have hgt : k.val < j.val := by
          have hne : j.val ≠ k.val := fun hv => hj (Fin.ext hv)
          omega
        exact Nat.lt_of_le_of_lt hhi (hdisj k j hgt)
  have hS_out : ∀ n : Nat, (∀ k : Fin K, n < a k ∨ b k < n) → S.seq n = 0 := by
    intro n hout
    show (R.finSum JamesSpace.zero JamesSpace.add v).seq n = 0
    rw [james_finSum_seq]
    have h0 : (fun k : Fin K => (v k).seq n) = fun _ => 0 := funext fun k => hsupp k n (hout k)
    rw [h0, finSum_R_const, R.mul_zero]
  apply JamesElem.normSq_le
  intro m p hp
  let sameB : Fin K → Fin m → Prop := fun k i => a k ≤ p i.castSucc ∧ p i.succ ≤ b k
  let enterB : Fin K → Fin m → Prop := fun k i => p i.castSucc < a k ∧ a k ≤ p i.succ ∧ p i.succ ≤ b k
  let exitB : Fin K → Fin m → Prop := fun k i => a k ≤ p i.castSucc ∧ p i.castSucc ≤ b k ∧ b k < p i.succ
  let term : Fin m → Fin K → R := fun i k =>
    (if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
                       ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0) +
    ((if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) +
     (if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0))
  have hterm_nn : ∀ i k, 0 ≤ term i k := fun i k => by
    have h1 : 0 ≤ if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
        ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0 := by
      by_cases h : sameB k i
      · simp only [h, ↓reduceIte]; exact R.sq_nonneg _
      · simp only [h, ↓reduceIte]; exact R.le_refl 0
    have h2 : 0 ≤ if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0 := by
      by_cases h : enterB k i
      · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
      · simp only [h, ↓reduceIte]; exact R.le_refl 0
    have h3 : 0 ≤ if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0 := by
      by_cases h : exitB k i
      · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
      · simp only [h, ↓reduceIte]; exact R.le_refl 0
    have h23 := R.add_le_add h2 h3; rw [R.add_zero] at h23
    have h123 := R.add_le_add h1 h23; rw [R.add_zero] at h123; exact h123
  -- Pointwise bound for each i : Fin m
  have hpt : ∀ i : Fin m,
      (S.seq (p i.succ) - S.seq (p i.castSucc)) * (S.seq (p i.succ) - S.seq (p i.castSucc)) ≤
      R.finSum 0 (· + ·) (fun k : Fin K => term i k) := by
    intro i
    have hstep : p i.castSucc < p i.succ := hp i
    by_cases hsame : ∃ k : Fin K, sameB k i
    · rcases hsame with ⟨k, hk⟩
      have h1 : S.seq (p i.succ) = (v k).seq (p i.succ) := hS_in k (p i.succ) (Nat.le_of_lt (Nat.lt_of_le_of_lt hk.1 hstep)) hk.2
      have h0 : S.seq (p i.castSucc) = (v k).seq (p i.castSucc) := hS_in k (p i.castSucc) hk.1 (Nat.le_of_lt (Nat.lt_of_lt_of_le hstep hk.2))
      rw [h1, h0]
      have hle_tk : ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) * ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) ≤ term i k := by
        show _ ≤ (if sameB k i then _ else 0) + _
        simp only [hk, ↓reduceIte]
        have h2 : 0 ≤ if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0 := by
          by_cases h : enterB k i
          · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
          · simp only [h, ↓reduceIte]; exact R.le_refl 0
        have h3 : 0 ≤ if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0 := by
          by_cases h : exitB k i
          · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
          · simp only [h, ↓reduceIte]; exact R.le_refl 0
        have h23 := R.add_le_add h2 h3; rw [R.add_zero] at h23
        have hadd := R.add_le_add_left h23 (((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
            ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)))
        rw [R.add_zero] at hadd; exact hadd
      exact R.le_trans hle_tk (finSum_R_ge_term (fun j => term i j) (hterm_nn i) k)
    · have hsq_le := R_sub_sq_le_two_sq (S.seq (p i.succ)) (S.seq (p i.castSucc))
      have hsucc_le : 2 * (S.seq (p i.succ) * S.seq (p i.succ)) ≤
          R.finSum 0 (· + ·) (fun k : Fin K => if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) := by
        by_cases hex : ∃ k : Fin K, a k ≤ p i.succ ∧ p i.succ ≤ b k
        · rcases hex with ⟨k, hlo, hhi⟩
          have hent : enterB k i := ⟨by
            apply Classical.byContradiction; intro hge
            exact hsame ⟨k, Nat.le_of_not_lt hge, hhi⟩, hlo, hhi⟩
          rw [hS_in k (p i.succ) hlo hhi]
          have hnn : ∀ j : Fin K, 0 ≤ if enterB j i then 2 * ((v j).seq (p i.succ) * (v j).seq (p i.succ)) else 0 := fun j => by
            by_cases h : enterB j i
            · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
            · simp only [h, ↓reduceIte]; exact R.le_refl 0
          have hge := finSum_R_ge_term _ hnn k
          simp only [hent, ↓reduceIte] at hge; exact hge
        · have hout : ∀ k : Fin K, p i.succ < a k ∨ b k < p i.succ := fun k => by
            by_cases h : p i.succ < a k
            · exact Or.inl h
            · right; exact Classical.byContradiction fun hle => hex ⟨k, Nat.le_of_not_lt h, Nat.le_of_not_lt hle⟩
          rw [hS_out (p i.succ) hout, R.mul_zero, R.mul_zero]
          exact finSum_R_nonneg fun j => by
            by_cases h : enterB j i
            · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
            · simp only [h, ↓reduceIte]; exact R.le_refl 0
      have hcast_le : 2 * (S.seq (p i.castSucc) * S.seq (p i.castSucc)) ≤
          R.finSum 0 (· + ·) (fun k : Fin K => if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0) := by
        by_cases hex : ∃ k : Fin K, a k ≤ p i.castSucc ∧ p i.castSucc ≤ b k
        · rcases hex with ⟨k, hlo, hhi⟩
          have hexit : exitB k i := ⟨hlo, hhi, by
            apply Classical.byContradiction; intro hle
            exact hsame ⟨k, hlo, Nat.le_of_not_lt hle⟩⟩
          rw [hS_in k (p i.castSucc) hlo hhi]
          have hnn : ∀ j : Fin K, 0 ≤ if exitB j i then 2 * ((v j).seq (p i.castSucc) * (v j).seq (p i.castSucc)) else 0 := fun j => by
            by_cases h : exitB j i
            · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
            · simp only [h, ↓reduceIte]; exact R.le_refl 0
          have hge := finSum_R_ge_term _ hnn k
          simp only [hexit, ↓reduceIte] at hge; exact hge
        · have hout : ∀ k : Fin K, p i.castSucc < a k ∨ b k < p i.castSucc := fun k => by
            by_cases h : p i.castSucc < a k
            · exact Or.inl h
            · right; exact Classical.byContradiction fun hle => hex ⟨k, Nat.le_of_not_lt h, Nat.le_of_not_lt hle⟩
          rw [hS_out (p i.castSucc) hout, R.mul_zero, R.mul_zero]
          exact finSum_R_nonneg fun j => by
            by_cases h : exitB j i
            · simp only [h, ↓reduceIte]; exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (R.sq_nonneg _)
            · simp only [h, ↓reduceIte]; exact R.le_refl 0
      have hsum_le : R.finSum 0 (· + ·) (fun k : Fin K => if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) +
          R.finSum 0 (· + ·) (fun k : Fin K => if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0) ≤
          R.finSum 0 (· + ·) (fun k : Fin K => term i k) := by
        rw [← finSum_R_add]
        refine finSum_R_le fun k => ?_
        show _ ≤ (if sameB k i then _ else 0) + _
        have h0 : 0 ≤ if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
            ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0 := by
          by_cases h : sameB k i
          · simp only [h, ↓reduceIte]; exact R.sq_nonneg _
          · simp only [h, ↓reduceIte]; exact R.le_refl 0
        have := R.add_le_add_right h0 ((if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) +
          (if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0))
        rw [R.zero_add] at this; exact this
      exact R.le_trans hsq_le (R.le_trans (R.add_le_add hsucc_le hcast_le) hsum_le)
  -- Sum over i, swap sums, and bound each block k by 5 * normSq (v k)
  have h1 : jamesSum S.seq m p ≤ R.finSum 0 (· + ·) (fun k : Fin K => R.finSum 0 (· + ·) (fun i : Fin m => term i k)) := by
    rw [← finSum_R_swap]
    exact finSum_R_le hpt
  have hblock_le : ∀ k : Fin K, R.finSum 0 (· + ·) (fun i : Fin m => term i k) ≤ R.ofNat 5 * JamesElem.normSq (v k) := by
    intro k
    have hsplit : R.finSum 0 (· + ·) (fun i : Fin m => term i k) =
        R.finSum 0 (· + ·) (fun i : Fin m => if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
            ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0) +
        (R.finSum 0 (· + ·) (fun i : Fin m => if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) +
         R.finSum 0 (· + ·) (fun i : Fin m => if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0)) := by
      show R.finSum 0 (· + ·) (fun i : Fin m => _ + (_ + _)) = _
      rw [finSum_R_add, finSum_R_add]
    rw [hsplit]
    -- Bound 1: sameB sum ≤ normSq (v k)
    have hb1 : R.finSum 0 (· + ·) (fun i : Fin m => if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
        ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0) ≤ JamesElem.normSq (v k) := by
      -- Every term is ≤ ((v k).seq (p i.succ) - (v k).seq (p i.castSucc))^2, so even simpler:
      -- Wait: the sum over ALL i of ((v k)(p i.succ) - (v k)(p i.castSucc))^2 is ALREADY ≤ normSq (v k)!!
      have hle_all : R.finSum 0 (· + ·) (fun i : Fin m => if sameB k i then ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) *
          ((v k).seq (p i.succ) - (v k).seq (p i.castSucc)) else 0) ≤ jamesSum (v k).seq m p := by
        unfold jamesSum
        refine finSum_R_le fun i => ?_
        by_cases h : sameB k i
        · simp only [h, ↓reduceIte]; exact R.le_refl _
        · simp only [h, ↓reduceIte]; exact R.sq_nonneg _
      exact R.le_trans hle_all (JamesElem.jamesSum_le_normSq (v k) m p hp)
    -- Bound 2: enterB sum ≤ 2 * normSq (v k)
    have hb2 : R.finSum 0 (· + ·) (fun i : Fin m => if enterB k i then 2 * ((v k).seq (p i.succ) * (v k).seq (p i.succ)) else 0) ≤
        2 * JamesElem.normSq (v k) := by
      apply finSum_R_unique_pred_le (P := enterB k)
      · intro i j hi hj
        by_cases hlt : i.val < j.val
        · have hstep : p i.succ ≤ p j.castSucc := by
            by_cases heq : i.val + 1 = j.val
            · have : i.succ = j.castSucc := Fin.ext heq; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show i.succ.val < j.castSucc.val by dsimp; omega))
          omega
        · by_cases hgt : j.val < i.val
          · have hstep : p j.succ ≤ p i.castSucc := by
              by_cases heq : j.val + 1 = i.val
              · have : j.succ = i.castSucc := Fin.ext heq; rw [this]; exact Nat.le_refl _
              · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show j.succ.val < i.castSucc.val by dsimp; omega))
            omega
          · exact Fin.ext (by omega)
      · intro i _
        have h1 := JamesElem.abs_coord_le_norm (v k) (p i.succ)
        have hsq := R.mul_le_mul_of_nonneg h1 h1 (R.abs_nonneg _) (R.sqrt_nonneg _)
        rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _), JamesElem.norm_sq_eq] at hsq
        exact R.mul_le_mul_of_nonneg_left hsq (R.le_of_lt R.zero_lt_two)
      · exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (JamesElem.normSq_nonneg (v k))
    -- Bound 3: exitB sum ≤ 2 * normSq (v k)
    have hb3 : R.finSum 0 (· + ·) (fun i : Fin m => if exitB k i then 2 * ((v k).seq (p i.castSucc) * (v k).seq (p i.castSucc)) else 0) ≤
        2 * JamesElem.normSq (v k) := by
      apply finSum_R_unique_pred_le (P := exitB k)
      · intro i j hi hj
        by_cases hlt : i.val < j.val
        · have hstep : p i.succ ≤ p j.castSucc := by
            by_cases heq : i.val + 1 = j.val
            · have : i.succ = j.castSucc := Fin.ext heq; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show i.succ.val < j.castSucc.val by dsimp; omega))
          omega
        · by_cases hgt : j.val < i.val
          · have hstep : p j.succ ≤ p i.castSucc := by
              by_cases heq : j.val + 1 = i.val
              · have : j.succ = i.castSucc := Fin.ext heq; rw [this]; exact Nat.le_refl _
              · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show j.succ.val < i.castSucc.val by dsimp; omega))
            omega
          · exact Fin.ext (by omega)
      · intro i _
        have h1 := JamesElem.abs_coord_le_norm (v k) (p i.castSucc)
        have hsq := R.mul_le_mul_of_nonneg h1 h1 (R.abs_nonneg _) (R.sqrt_nonneg _)
        rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _), JamesElem.norm_sq_eq] at hsq
        exact R.mul_le_mul_of_nonneg_left hsq (R.le_of_lt R.zero_lt_two)
      · exact R.mul_nonneg (R.le_of_lt R.zero_lt_two) (JamesElem.normSq_nonneg (v k))
    have h5 : R.ofNat 5 * JamesElem.normSq (v k) =
        JamesElem.normSq (v k) + (2 * JamesElem.normSq (v k) + 2 * JamesElem.normSq (v k)) := by
      have h5eq : R.ofNat 5 = 1 + (2 + 2) := by
        rw [ofNat_succ_eq 4, ofNat_succ_eq 3, ofNat_succ_eq 2, ofNat_succ_eq 1, show R.ofNat 1 = 1 from rfl]
        rw [← R_one_add_one_eq_two]
        simp only [R.add_assoc]
      rw [h5eq, R.right_distrib, R.right_distrib, R.one_mul]
    rw [h5]
    exact R.add_le_add hb1 (R.add_le_add hb2 hb3)
  rw [← finSum_R_mul_left]
  exact R.le_trans h1 (finSum_R_le hblock_le)

/-- Tail norms of any functional f ∈ J* converge to 0. -/
theorem james_dual_tail_tendsto_zero (f : DualFun JamesSpace) (ε : R) (hε : 0 < ε) :
    ∃ N : Nat, DualFun.norm ((Dual JamesSpace).sub f (james_dual_proj f N)) < ε := by
  apply Classical.byContradiction
  intro hno
  have hge : ∀ N : Nat, ε ≤ DualFun.norm ((Dual JamesSpace).sub f (james_dual_proj f N)) := fun N =>
    R.le_of_not_lt fun hlt => hno ⟨N, hlt⟩
  let ε2 := ε * R.inv 2
  let ε4 := ε2 * R.inv 2
  have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  have hε4 : 0 < ε4 := R.mul_pos hε2 (R.inv_pos R.zero_lt_two)
  -- For any N, produce a finitely supported block v in [N, M-1] with ‖v‖_J ≤ 3 and f(v) > ε/4
  have hblock : ∀ N : Nat, ∃ (M : Nat) (v : JamesElem),
      N ≤ M ∧ (∀ n, (n < N ∨ M < n) → v.seq n = 0) ∧
      JamesElem.norm v ≤ R.ofNat 3 ∧ ε4 < f.toFun v := by
    intro N
    -- Since DualFun.norm (f - f_N) ≥ ε > ε/2, there exists x with ‖x‖ ≤ 1 and |(f - f_N)(x)| > ε/2
    have hex_x : ∃ x : JamesElem, JamesElem.norm x ≤ 1 ∧ ε2 < ((Dual JamesSpace).sub f (james_dual_proj f N)).toFun x := by
      apply Classical.byContradiction; intro hno_x
      have hbd : ∀ x : JamesSpace.carrier, JamesSpace.norm x ≤ 1 →
          R.abs (((Dual JamesSpace).sub f (james_dual_proj f N)).toFun x) ≤ ε2 := by
        intro x hx
        unfold R.abs
        by_cases h0 : 0 ≤ ((Dual JamesSpace).sub f (james_dual_proj f N)).toFun x
        · simp only [h0, ↓reduceIte]
          exact R.le_of_not_lt fun hlt => hno_x ⟨x, hx, hlt⟩
        · simp only [h0, ↓reduceIte]
          have hneg_norm : JamesElem.norm (JamesSpace.neg x) = JamesElem.norm x := JamesSpace.norm_neg x
          have hneg_val : ((Dual JamesSpace).sub f (james_dual_proj f N)).toFun (JamesSpace.neg x) =
              -(((Dual JamesSpace).sub f (james_dual_proj f N)).toFun x) :=
            DualFun.map_neg ((Dual JamesSpace).sub f (james_dual_proj f N)) x
          exact R.le_of_not_lt fun hlt => hno_x ⟨JamesSpace.neg x, by rw [hneg_norm]; exact hx, by rw [hneg_val]; exact hlt⟩
      have hle : DualFun.norm ((Dual JamesSpace).sub f (james_dual_proj f N)) ≤ ε2 :=
        DualFun.norm_le _ hbd
      have hlt : ε2 < ε := by
        have := R.add_lt_add_left hε2 ε2; rw [R.add_zero, half_add_half] at this; exact this
      exact R.lt_irrefl _ (R.lt_of_lt_of_le hlt (R.le_trans (hge N) hle))
    rcases hex_x with ⟨x, hx1, hfx⟩
    let y : JamesElem := JamesSpace.sub x (james_proj x N)
    have hy_norm : JamesElem.norm y ≤ 2 := by
      have := james_tail_norm_le_two x N
      have h2 := R.mul_le_mul_of_nonneg_left hx1 (R.le_of_lt R.zero_lt_two)
      rw [R.mul_one] at h2; exact R.le_trans this h2
    have hfy : ε2 < f.toFun y := by
      rw [← james_dual_sub_proj_apply]; exact hfx
    -- Truncate y at M2 ≥ N so ‖y - P_{M2} y‖ < min(1, ε4 / (‖f‖ + 1))
    have hfden : 0 < DualFun.norm f + 1 := R.lt_of_le_of_lt (DualFun.norm_nonneg f) (R.lt_add_one _)
    let δ : R := if (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1) then 1 else ε4 * R.inv (DualFun.norm f + 1)
    have hδ : 0 < δ := by
      show 0 < if (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1) then 1 else ε4 * R.inv (DualFun.norm f + 1)
      by_cases h : (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1)
      · simp only [h, ↓reduceIte]; exact R.zero_lt_one
      · simp only [h, ↓reduceIte]; exact R.mul_pos hε4 (R.inv_pos hfden)
    have hδ_le1 : δ ≤ 1 := by
      show (if (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1) then 1 else ε4 * R.inv (DualFun.norm f + 1)) ≤ 1
      by_cases h : (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1)
      · simp only [h, ↓reduceIte]; exact R.le_refl 1
      · simp only [h, ↓reduceIte]; exact R.le_of_lt (R.lt_of_not_le h)
    have hδ_le2 : δ ≤ ε4 * R.inv (DualFun.norm f + 1) := by
      show (if (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1) then 1 else ε4 * R.inv (DualFun.norm f + 1)) ≤ _
      by_cases h : (1 : R) ≤ ε4 * R.inv (DualFun.norm f + 1)
      · simp only [h, ↓reduceIte]
      · simp only [h, ↓reduceIte]; exact R.le_refl _
    let δ2 := δ * R.inv 2
    have hδ2 : 0 < δ2 := R.mul_pos hδ (R.inv_pos R.zero_lt_two)
    rcases james_tail_norm_tendsto_zero y δ2 hδ2 with ⟨M1, hM1⟩
    let M2 := Nat.max N M1
    let v : JamesElem := james_proj y M2
    let z : JamesElem := JamesSpace.sub y (james_proj y M1)
    have hsub_eq : JamesSpace.sub y (james_proj y M2) = JamesSpace.sub z (james_proj z M2) := by
      apply JamesElem.ext; intro k
      rw [james_sub_proj_seq y M2 k, james_sub_proj_seq z M2 k, james_sub_proj_seq y M1 k]
      by_cases hk2 : k < M2
      · simp only [hk2, ↓reduceIte]
      · have hM1le : M1 ≤ M2 := Nat.le_max_right N M1
        have hk1 : ¬ k < M1 := by omega
        simp only [hk2, hk1, ↓reduceIte]
    have htail_lt : JamesElem.norm (JamesSpace.sub y (james_proj y M2)) < δ := by
      have hle2 := james_tail_norm_le_two z M2
      rw [← hsub_eq] at hle2
      have hmul := R.mul_lt_mul_of_pos_left hM1 R.zero_lt_two
      have h2d : 2 * δ2 = δ := by
        show 2 * (δ * R.inv 2) = δ
        rw [R.mul_comm 2, R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.mul_one]
      rw [h2d] at hmul
      exact R.lt_of_le_of_lt hle2 hmul
    have hv_norm : JamesElem.norm v ≤ R.ofNat 3 := by
      have hv_eq : v = JamesSpace.sub y (JamesSpace.sub y (james_proj y M2)) := by
        apply JamesElem.ext; intro k
        show v.seq k = y.seq k + -(y.seq k + -(v.seq k))
        rw [R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have htri : JamesElem.norm v ≤ JamesElem.norm y + JamesElem.norm (JamesSpace.sub y (james_proj y M2)) := by
        rw [hv_eq]
        exact R.le_trans (JamesSpace.norm_add y (JamesSpace.neg (JamesSpace.sub y (james_proj y M2))))
          (R.add_le_add_left (by rw [JamesSpace.norm_neg]; exact R.le_refl _) _)
      have h3 : R.ofNat 3 = 2 + 1 := by rw [ofNat_succ_eq 2]; rfl
      rw [h3]
      exact R.le_trans htri (R.add_le_add hy_norm (R.le_trans (R.le_of_lt htail_lt) hδ_le1))
    have hfv : ε4 < f.toFun v := by
      have hdiff : R.abs (f.toFun (JamesSpace.sub y (james_proj y M2))) < ε4 := by
        have h1 := DualFun.apply_le f (JamesSpace.sub y (james_proj y M2))
        have h2 : DualFun.norm f * JamesElem.norm (JamesSpace.sub y (james_proj y M2)) ≤
            (DualFun.norm f + 1) * JamesElem.norm (JamesSpace.sub y (james_proj y M2)) :=
          R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one _)) (R.sqrt_nonneg _)
        have h3 : (DualFun.norm f + 1) * JamesElem.norm (JamesSpace.sub y (james_proj y M2)) <
            (DualFun.norm f + 1) * (ε4 * R.inv (DualFun.norm f + 1)) :=
          R.mul_lt_mul_of_pos_left (R.lt_of_lt_of_le htail_lt hδ_le2) hfden
        rw [R.mul_comm (DualFun.norm f + 1) (ε4 * _), R.mul_assoc,
            R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hfden).2.symm, R.mul_one] at h3
        exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3
      have hfeq : f.toFun y = f.toFun v + f.toFun (JamesSpace.sub y (james_proj y M2)) := by
        have h1 := f.map_add y (JamesSpace.neg v)
        have h2 := f.map_neg v
        show f.toFun y = f.toFun v + f.toFun (JamesSpace.add y (JamesSpace.neg v))
        rw [h1, h2, R.add_comm (f.toFun y), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hlt_sub := R.add_lt_add hfy (R.neg_lt_neg (R.lt_of_le_of_lt (R.le_abs_self _) hdiff))
      have hle_eq : f.toFun y + -(f.toFun (JamesSpace.sub y (james_proj y M2))) = f.toFun v := by
        rw [hfeq, R.add_assoc, R.add_neg_cancel, R.add_zero]
      have hε_eq : ε2 + -ε4 = ε4 := by
        have := half_add_half ε2
        have hsub : (ε4 + ε4) + -ε4 = ε2 + -ε4 := congrArg (fun z => z + -ε4) this
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at hsub
        exact hsub.symm
      rw [hle_eq, hε_eq] at hlt_sub; exact hlt_sub
    refine ⟨M2, v, Nat.le_max_left N M1, fun n hn => ?_, hv_norm, hfv⟩
    rw [james_proj_seq]
    by_cases hlt : n < M2
    · simp only [hlt, ↓reduceIte]
      have hltN : n < N := by omega
      rw [james_sub_proj_seq]; simp [hltN]
    · simp only [hlt, ↓reduceIte]
  -- Build K disjoint blocks by recursion on K
  have hchain : ∀ K : Nat, ∃ (v : Fin K → JamesElem) (a b : Fin K → Nat),
      (∀ k : Fin K, a k ≤ b k) ∧
      (∀ k1 k2 : Fin K, k1.val < k2.val → b k1 < a k2) ∧
      (∀ (k : Fin K) (n : Nat), (n < a k ∨ b k < n) → (v k).seq n = 0) ∧
      (∀ k : Fin K, JamesElem.norm (v k) ≤ R.ofNat 3) ∧
      (∀ k : Fin K, ε4 < f.toFun (v k)) := by
    intro K
    induction K with
    | zero =>
      exact ⟨Fin.elim0, Fin.elim0, Fin.elim0, fun k => Fin.elim0 k, fun k1 => Fin.elim0 k1,
        fun k => Fin.elim0 k, fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
    | succ K' ih =>
      rcases ih with ⟨v, a, b, hab, hdisj, hsupp, hnorm, hf⟩
      let nextA : Nat := match K' with
        | 0 => 0
        | j + 1 => b ⟨j, Nat.lt_succ_self j⟩ + 1
      rcases hblock nextA with ⟨M, vnew, hleM, hsupp_new, hnorm_new, hf_new⟩
      let v' : Fin (K' + 1) → JamesElem := fun k =>
        if h : k.val < K' then v ⟨k.val, h⟩ else vnew
      let a' : Fin (K' + 1) → Nat := fun k =>
        if h : k.val < K' then a ⟨k.val, h⟩ else nextA
      let b' : Fin (K' + 1) → Nat := fun k =>
        if h : k.val < K' then b ⟨k.val, h⟩ else M
      refine ⟨v', a', b', ?_, ?_, ?_, ?_, ?_⟩
      · intro k
        by_cases h : k.val < K'
        · simp only [a', b', h, ↓reduceDIte]; exact hab ⟨k.val, h⟩
        · simp only [a', b', h, ↓reduceDIte]; exact hleM
      · intro k1 k2 hlt
        have h1 : k1.val < K' := by omega
        by_cases h2 : k2.val < K'
        · simp only [b', a', h1, h2, ↓reduceDIte]
          exact hdisj ⟨k1.val, h1⟩ ⟨k2.val, h2⟩ hlt
        · simp only [b', a', h1, h2, ↓reduceDIte]
          cases K' with
          | zero => omega
          | succ j =>
            show b ⟨k1.val, h1⟩ < b ⟨j, Nat.lt_succ_self j⟩ + 1
            by_cases heq : k1.val = j
            · have : (⟨k1.val, h1⟩ : Fin (j + 1)) = ⟨j, Nat.lt_succ_self j⟩ := Fin.ext heq
              rw [this]; exact Nat.lt_succ_self _
            · have hltj := hdisj ⟨k1.val, h1⟩ ⟨j, Nat.lt_succ_self j⟩ (by dsimp; omega)
              have hle_ab := hab ⟨j, Nat.lt_succ_self j⟩
              omega
      · intro k n hn
        by_cases h : k.val < K'
        · simp only [v', a', b', h, ↓reduceDIte] at hn ⊢
          exact hsupp ⟨k.val, h⟩ n hn
        · simp only [v', a', b', h, ↓reduceDIte] at hn ⊢
          exact hsupp_new n hn
      · intro k
        by_cases h : k.val < K'
        · simp only [v', h, ↓reduceDIte]; exact hnorm ⟨k.val, h⟩
        · simp only [v', h, ↓reduceDIte]; exact hnorm_new
      · intro k
        by_cases h : k.val < K'
        · simp only [v', h, ↓reduceDIte]; exact hf ⟨k.val, h⟩
        · simp only [v', h, ↓reduceDIte]; exact hf_new
  -- Now contradict DualFun.abs_apply_le f (∑ v_k) for large K!
  have hε4sq_pos : 0 < ε4 * ε4 := R.mul_pos hε4 hε4
  let bound : R := R.ofNat 45 * (DualFun.norm f * DualFun.norm f) * R.inv (ε4 * ε4)
  rcases R.archimedean bound with ⟨K0, hK0⟩
  let K := K0 + 1
  rcases hchain K with ⟨v, a, b, _, hdisj, hsupp, hnorm, hf⟩
  let S : JamesElem := R.finSum JamesSpace.zero JamesSpace.add v
  -- Lower bound: K * ε4 ≤ f(S)
  have hfS : R.ofNat K * ε4 ≤ f.toFun S := by
    have hmap : f.toFun S = R.finSum 0 (· + ·) (fun k : Fin K => f.toFun (v k)) := by
      have hgen : ∀ (n : Nat) (w : Fin n → JamesElem),
          f.toFun (R.finSum JamesSpace.zero JamesSpace.add w) =
          R.finSum 0 (· + ·) (fun k : Fin n => f.toFun (w k)) := by
        intro n
        induction n with
        | zero => intro _; exact f.map_zero
        | succ m ih =>
          intro w
          have h1 := f.map_add (R.finSum JamesSpace.zero JamesSpace.add (fun i : Fin m => w i.castSucc))
            (w ⟨m, Nat.lt_succ_self m⟩)
          show f.toFun (JamesSpace.add (R.finSum JamesSpace.zero JamesSpace.add (fun i : Fin m => w i.castSucc))
                (w ⟨m, Nat.lt_succ_self m⟩)) = _
          rw [h1, ih]; rfl
      exact hgen K v
    rw [hmap, ← finSum_R_const K ε4]
    exact finSum_R_le fun k => R.le_of_lt (hf k)
  -- Upper bound: normSq S ≤ 45 * K
  have hofNat_add : ∀ a b : Nat, R.ofNat a + R.ofNat b = R.ofNat (a + b) := by
    intro a b
    induction b with
    | zero => show R.ofNat a + 0 = R.ofNat a; rw [R.add_zero]
    | succ b' ih => rw [ofNat_succ_eq b', ← R.add_assoc, ih, ← ofNat_succ_eq (a + b')]; rfl
  have hofNat_mul : ∀ a b : Nat, R.ofNat a * R.ofNat b = R.ofNat (a * b) := by
    intro a b
    induction a with
    | zero => rw [Nat.zero_mul]; show (0 : R) * R.ofNat b = 0; rw [R.zero_mul]
    | succ a' ih =>
      rw [ofNat_succ_eq a', R.right_distrib, R.one_mul, ih, hofNat_add]
      congr 1; exact (Nat.succ_mul a' b).symm
  have hS_nsq : JamesElem.normSq S ≤ R.ofNat 45 * R.ofNat K := by
    have h5 := james_block_sum_normSq_le v a b hdisj hsupp
    have hsum_le : R.finSum 0 (· + ·) (fun k : Fin K => JamesElem.normSq (v k)) ≤ R.ofNat K * R.ofNat 9 := by
      rw [← finSum_R_const K (R.ofNat 9)]
      refine finSum_R_le fun k => ?_
      have h1 := hnorm k
      have hsq := R.mul_le_mul_of_nonneg h1 h1 (R.sqrt_nonneg _) (R.le_of_lt (R.lt_of_le_of_lt (R.le_of_lt R.zero_lt_one) (by
        rw [ofNat_succ_eq 2, ofNat_succ_eq 1, show R.ofNat 1 = 1 from rfl]
        exact R.lt_trans (R.lt_add_one 1) (R.lt_add_one (1 + 1)))))
      rw [JamesElem.norm_sq_eq] at hsq
      rw [hofNat_mul 3 3] at hsq; exact hsq
    have h45 : R.ofNat 5 * (R.ofNat K * R.ofNat 9) = R.ofNat 45 * R.ofNat K := by
      rw [R.mul_comm (R.ofNat K) (R.ofNat 9), ← R.mul_assoc, hofNat_mul 5 9]
    exact R.le_trans h5 (by rw [← h45]; exact R.mul_le_mul_of_nonneg_left hsum_le (by
      show 0 ≤ R.ofNat 5; exact R.le_of_lt (by
        have : (0 : Q) < Q.ofNat 5 := by
          rw [Q.zero_def]; unfold Q.ofNat Q.ofInt Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
        exact ⟨0, Q.lt_irrefl 0, this⟩)))
  -- Combine: (K * ε4)^2 ≤ f(S)^2 ≤ ‖f‖^2 * normSq S ≤ ‖f‖^2 * 45 * K
  have hK_pos : 0 < R.ofNat K := by
    have : (0 : Q) < Q.ofNat K := by
      rw [Q.zero_def]; unfold Q.ofNat Q.ofInt Q.mk; rw [Q.lt_iff_ltRep]; unfold Q.ltRep; dsimp; omega
    exact ⟨0, Q.lt_irrefl 0, this⟩
  have hlhs_nn : 0 ≤ R.ofNat K * ε4 := R.mul_nonneg (R.le_of_lt hK_pos) (R.le_of_lt hε4)
  have hfS_le : f.toFun S ≤ DualFun.norm f * JamesElem.norm S :=
    R.le_trans (R.le_abs_self _) (DualFun.apply_le f S)
  have hcomb := R.le_trans hfS hfS_le
  have hsq := R.mul_le_mul_of_nonneg hcomb hcomb hlhs_nn (R.mul_nonneg (DualFun.norm_nonneg f) (R.sqrt_nonneg _))
  have hlhs_eq : (R.ofNat K * ε4) * (R.ofNat K * ε4) = R.ofNat K * (R.ofNat K * (ε4 * ε4)) := by
    rw [R.mul_assoc, ← R.mul_assoc ε4 (R.ofNat K), R.mul_comm ε4 (R.ofNat K), R.mul_assoc (R.ofNat K), R.mul_assoc]
  have hrhs_eq : (DualFun.norm f * JamesElem.norm S) * (DualFun.norm f * JamesElem.norm S) =
      (DualFun.norm f * DualFun.norm f) * JamesElem.normSq S := by
    rw [R.mul_assoc, ← R.mul_assoc (JamesElem.norm S) (DualFun.norm f), R.mul_comm (JamesElem.norm S) (DualFun.norm f),
        R.mul_assoc (DualFun.norm f), ← R.mul_assoc, JamesElem.norm_sq_eq]
  rw [hlhs_eq, hrhs_eq] at hsq
  have hsq2 : R.ofNat K * (R.ofNat K * (ε4 * ε4)) ≤ R.ofNat K * (R.ofNat 45 * (DualFun.norm f * DualFun.norm f)) := by
    refine R.le_trans hsq ?_
    have := R.mul_le_mul_of_nonneg_left hS_nsq (R.sq_nonneg (DualFun.norm f))
    have hrearr : (DualFun.norm f * DualFun.norm f) * (R.ofNat 45 * R.ofNat K) =
        R.ofNat K * (R.ofNat 45 * (DualFun.norm f * DualFun.norm f)) := by
      rw [R.mul_comm (R.ofNat 45) (R.ofNat K), ← R.mul_assoc, R.mul_comm _ (R.ofNat 45),
          R.mul_comm (DualFun.norm f * DualFun.norm f) (R.ofNat K), ← R.mul_assoc,
          R.mul_comm (R.ofNat 45) (R.ofNat K), R.mul_assoc]
    rw [← hrearr]; exact this
  -- Cancel R.ofNat K > 0
  have hcancel : R.ofNat K * (ε4 * ε4) ≤ R.ofNat 45 * (DualFun.norm f * DualFun.norm f) := by
    have h1 := R.mul_le_mul_of_nonneg_left hsq2 (R.le_of_lt (R.inv_pos hK_pos))
    have hinv := R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hK_pos).2.symm
    rw [← R.mul_assoc (R.inv (R.ofNat K)) (R.ofNat K), ← R.mul_assoc (R.inv (R.ofNat K)) (R.ofNat K),
        hinv, R.one_mul, R.one_mul] at h1
    exact h1
  -- Contradicts bound < R.ofNat K0 < R.ofNat K
  have hKlt : R.ofNat 45 * (DualFun.norm f * DualFun.norm f) < R.ofNat K * (ε4 * ε4) := by
    have h1 : bound < R.ofNat K := R.lt_trans hK0 (by rw [ofNat_succ_eq]; exact R.lt_add_one _)
    have h2 := R.mul_lt_mul_of_pos_right h1 hε4sq_pos
    show _ < _
    have hbe : bound * (ε4 * ε4) = R.ofNat 45 * (DualFun.norm f * DualFun.norm f) := by
      show (R.ofNat 45 * (DualFun.norm f * DualFun.norm f) * R.inv (ε4 * ε4)) * (ε4 * ε4) = _
      rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hε4sq_pos).2.symm, R.mul_one]
    rw [hbe] at h2; exact h2
  exact R.lt_irrefl _ (R.lt_of_lt_of_le hKlt hcancel)

/-- The dual J* of the James space is separable. -/
theorem james_dual_separable : Separable (Dual JamesSpace) :=
  separable_of_span (Dual JamesSpace) james_eStar fun f ε hε => by
    rcases james_dual_tail_tendsto_zero f ε hε with ⟨N, hN⟩
    exact ⟨N, fun i => f.toFun (james_e i.val), hN⟩

/-! ### Part 6b-3: Separability of the bidual J** -/

/-- The prefix-ones vector s_N = (1, ..., 1, 0, 0, ...) in James space J. -/
noncomputable def james_s (N : Nat) : JamesElem where
  seq k := if k < N then 1 else 0
  tendsto_zero ε hε := ⟨N, fun k hk => by
    have hnot : ¬ k < N := by omega
    dsimp only; simp only [hnot, ↓reduceIte]
    rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε⟩
  bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun m p hp => by
    unfold jamesSum
    let P : Fin m → Prop := fun i => p i.castSucc < N ∧ ¬ p i.succ < N
    have heq : (fun i : Fin m =>
        ((if p i.succ < N then (1 : R) else 0) - (if p i.castSucc < N then 1 else 0)) *
        ((if p i.succ < N then 1 else 0) - (if p i.castSucc < N then 1 else 0))) =
      fun i : Fin m => if P i then (1 : R) else 0 := by
      funext i
      have hlt : p i.castSucc < p i.succ := hp i
      by_cases h1 : p i.castSucc < N
      · by_cases h2 : p i.succ < N
        · have hnotP : ¬ P i := fun hP => hP.2 h2
          simp only [h1, h2, hnotP, ↓reduceIte]; rw [R.sub_self, R.zero_mul]
        · have hP : P i := ⟨h1, h2⟩
          simp only [h1, h2, hP, ↓reduceIte]
          rw [R.sub_def, R.zero_add, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_one]
      · have h2 : ¬ p i.succ < N := by omega
        have hnotP : ¬ P i := fun hP => h1 hP.1
        simp only [h1, h2, hnotP, ↓reduceIte]; rw [R.sub_self, R.zero_mul]
    rw [heq]
    apply finSum_R_unique_pred_le (P := P)
    · intro i j hi hj
      by_cases hlt : i.val < j.val
      · have hstep : p i.succ ≤ p j.castSucc := by
          by_cases h : i.val + 1 = j.val
          · have : i.succ = j.castSucc := Fin.ext h; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show i.succ.val < j.castSucc.val by dsimp; omega))
        exact absurd (Nat.lt_of_le_of_lt hstep hj.1) hi.2
      · by_cases hgt : j.val < i.val
        · have hstep : p j.succ ≤ p i.castSucc := by
            by_cases h : j.val + 1 = i.val
            · have : j.succ = i.castSucc := Fin.ext h; rw [this]; exact Nat.le_refl _
            · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show j.succ.val < i.castSucc.val by dsimp; omega))
          exact absurd (Nat.lt_of_le_of_lt hstep hi.1) hj.2
        · exact Fin.ext (by omega)
    · intro _ _; exact R.le_refl 1
    · exact R.le_of_lt R.zero_lt_one⟩

theorem james_s_norm_le_one (N : Nat) : JamesElem.norm (james_s N) ≤ 1 := by
  apply R.sqrt_le_of_le_sq (R.le_of_lt R.zero_lt_one)
  rw [R.mul_one]
  apply JamesElem.normSq_le
  intro m p hp
  have h1 := (james_s N).bounded
  -- Re-use the exact same 1-bound directly
  unfold jamesSum
  let P : Fin m → Prop := fun i => p i.castSucc < N ∧ ¬ p i.succ < N
  have heq : (fun i : Fin m =>
      ((james_s N).seq (p i.succ) - (james_s N).seq (p i.castSucc)) *
      ((james_s N).seq (p i.succ) - (james_s N).seq (p i.castSucc))) =
    fun i : Fin m => if P i then (1 : R) else 0 := by
    funext i
    have hlt : p i.castSucc < p i.succ := hp i
    show ((if p i.succ < N then (1 : R) else 0) - (if p i.castSucc < N then 1 else 0)) *
         ((if p i.succ < N then (1 : R) else 0) - (if p i.castSucc < N then 1 else 0)) = _
    by_cases h1 : p i.castSucc < N
    · by_cases h2 : p i.succ < N
      · have hnotP : ¬ P i := fun hP => hP.2 h2
        simp only [h1, h2, hnotP, ↓reduceIte]; rw [R.sub_self, R.zero_mul]
      · have hP : P i := ⟨h1, h2⟩
        simp only [h1, h2, hP, ↓reduceIte]
        rw [R.sub_def, R.zero_add, R.neg_mul, R.mul_neg, R.neg_neg, R.mul_one]
    · have h2 : ¬ p i.succ < N := by omega
      have hnotP : ¬ P i := fun hP => h1 hP.1
      simp only [h1, h2, hnotP, ↓reduceIte]; rw [R.sub_self, R.zero_mul]
  rw [heq]
  apply finSum_R_unique_pred_le (P := P)
  · intro i j hi hj
    by_cases hlt : i.val < j.val
    · have hstep : p i.succ ≤ p j.castSucc := by
        by_cases h : i.val + 1 = j.val
        · have : i.succ = j.castSucc := Fin.ext h; rw [this]; exact Nat.le_refl _
        · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show i.succ.val < j.castSucc.val by dsimp; omega))
      exact absurd (Nat.lt_of_le_of_lt hstep hj.1) hi.2
    · by_cases hgt : j.val < i.val
      · have hstep : p j.succ ≤ p i.castSucc := by
          by_cases h : j.val + 1 = i.val
          · have : j.succ = i.castSucc := Fin.ext h; rw [this]; exact Nat.le_refl _
          · exact Nat.le_of_lt (strictInc_lt_of_lt hp (show j.succ.val < i.castSucc.val by dsimp; omega))
        exact absurd (Nat.lt_of_le_of_lt hstep hi.1) hj.2
      · exact Fin.ext (by omega)
  · intro _ _; exact R.le_refl 1
  · exact R.le_of_lt R.zero_lt_one

/-- For every f ∈ J*, the sequence (f(s_N)) is Cauchy. -/
theorem james_s_cauchy (f : DualFun JamesSpace) : CauchyR (fun N => f.toFun (james_s N)) := by
  intro ε hε
  let ε2 := ε * R.inv 2
  have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  rcases james_dual_tail_tendsto_zero f ε2 hε2 with ⟨N0, hN0⟩
  refine ⟨N0, fun N M hN hM => ?_⟩
  let d : JamesElem := JamesSpace.sub (james_s N) (james_s M)
  have hd_zero : ∀ k < N0, d.seq k = 0 := fun k hk => by
    show (if k < N then (1 : R) else 0) + -(if k < M then (1 : R) else 0) = 0
    have h1 : k < N := by omega
    have h2 : k < M := by omega
    simp only [h1, h2, ↓reduceIte]; exact R.add_neg_cancel 1
  have hproj0 : james_proj d N0 = JamesElem.zero := by
    apply JamesElem.ext; intro k
    rw [james_proj_seq]
    by_cases hk : k < N0
    · simp only [hk, ↓reduceIte]; exact hd_zero k hk
    · simp only [hk, ↓reduceIte]; rfl
  have hdiff_eq : f.toFun (james_s N) - f.toFun (james_s M) =
      ((Dual JamesSpace).sub f (james_dual_proj f N0)).toFun d := by
    have h1 := james_dual_sub_proj_apply f N0 d
    have hsub_d : JamesSpace.sub d (james_proj d N0) = d := by
      apply JamesElem.ext; intro k
      rw [hproj0]; show d.seq k + -(0 : R) = d.seq k; rw [R.neg_zero, R.add_zero]
    rw [hsub_d] at h1
    rw [h1]
    have h2 := f.map_add (james_s N) (JamesSpace.neg (james_s M))
    have h3 := f.map_neg (james_s M)
    show f.toFun (james_s N) + -(f.toFun (james_s M)) = f.toFun (JamesSpace.add (james_s N) (JamesSpace.neg (james_s M)))
    rw [h2, h3]
  have hd_norm : JamesElem.norm d ≤ 2 := by
    have htri : JamesElem.norm d ≤ JamesElem.norm (james_s N) + JamesElem.norm (james_s M) := by
      have h1 := JamesSpace.norm_add (james_s N) (JamesSpace.neg (james_s M))
      have h2 := JamesSpace.norm_neg (james_s M)
      exact R.le_trans h1 (R.add_le_add_left (by rw [h2]; exact R.le_refl _) _)
    rw [← R_one_add_one_eq_two]
    exact R.le_trans htri (R.add_le_add (james_s_norm_le_one N) (james_s_norm_le_one M))
  rw [hdiff_eq]
  have h1 := DualFun.apply_le ((Dual JamesSpace).sub f (james_dual_proj f N0)) d
  have h2 := R.mul_le_mul_of_nonneg_left hd_norm (DualFun.norm_nonneg ((Dual JamesSpace).sub f (james_dual_proj f N0)))
  have h3 := R.mul_lt_mul_of_pos_right hN0 R.zero_lt_two
  have hε22 : ε2 * 2 = ε := by
    show (ε * R.inv 2) * 2 = ε
    rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp R.zero_lt_two).2.symm, R.mul_one]
  rw [hε22] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

theorem tendstoR_add {a b : Nat → R} {ℓ₁ ℓ₂ : R} (ha : TendstoR a ℓ₁) (hb : TendstoR b ℓ₂) :
    TendstoR (fun n => a n + b n) (ℓ₁ + ℓ₂) := by
  intro ε hε
  let ε2 := ε * R.inv 2
  have hε2 : 0 < ε2 := R.mul_pos hε (R.inv_pos R.zero_lt_two)
  rcases ha ε2 hε2 with ⟨N1, hN1⟩
  rcases hb ε2 hε2 with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have heq : (a n + b n) - (ℓ₁ + ℓ₂) = (a n - ℓ₁) + (b n - ℓ₂) := by
    simp only [R.sub_def, R.neg_add]
    rw [R.add_assoc (a n), ← R.add_assoc (b n) (-ℓ₁), R.add_comm (b n) (-ℓ₁), R.add_assoc (-ℓ₁), ← R.add_assoc]
  rw [heq]
  have hlt := R.add_lt_add h1 h2; rw [half_add_half] at hlt
  exact R.lt_of_le_of_lt (R.abs_add _ _) hlt

theorem tendstoR_smul {a : Nat → R} {ℓ : R} (c : R) (ha : TendstoR a ℓ) :
    TendstoR (fun n => c * a n) (c * ℓ) := by
  intro ε hε
  have hden : 0 < R.abs c + 1 := R.lt_of_le_of_lt (R.abs_nonneg c) (R.lt_add_one _)
  rcases ha (ε * R.inv (R.abs c + 1)) (R.mul_pos hε (R.inv_pos hden)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [← R.mul_sub, R.abs_mul]
  have h2 := R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one (R.abs c))) (R.abs_nonneg (a n - ℓ))
  have h3 := R.mul_lt_mul_of_pos_left h1 hden
  rw [R.mul_comm (R.abs c + 1) (ε * _), R.mul_assoc,
      R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at h3
  exact R.lt_of_le_of_lt h2 h3

theorem tendstoR_abs_le {a : Nat → R} {ℓ M : R} (ha : TendstoR a ℓ) (hbd : ∀ n, R.abs (a n) ≤ M) :
    R.abs ℓ ≤ M := by
  apply R.le_of_not_lt; intro hlt
  let δ := R.abs ℓ - M
  have hδ : 0 < δ := R.sub_pos.mpr hlt
  rcases ha δ hδ with ⟨N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  have htri : R.abs ℓ ≤ R.abs (a N) + R.abs (a N - ℓ) := by
    have heq : ℓ = a N + -(a N - ℓ) := by
      simp only [R.sub_def, R.neg_add, R.neg_neg]; rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
    calc R.abs ℓ = R.abs (a N + -(a N - ℓ)) := congrArg R.abs heq
      _ ≤ R.abs (a N) + R.abs (-(a N - ℓ)) := R.abs_add _ _
      _ = R.abs (a N) + R.abs (a N - ℓ) := by rw [R.abs_neg]
  have hlt2 : R.abs (a N) + R.abs (a N - ℓ) < M + δ :=
    R.lt_of_le_of_lt (R.add_le_add_right (hbd N) _) (R.add_lt_add_left h1 M)
  rw [R.add_comm M δ, R.sub_add_cancel] at hlt2
  exact R.lt_irrefl _ (R.lt_of_le_of_lt htri hlt2)

/-- The extra bidual functional `1 ∈ J** \ J`, defined by f ↦ lim_{N → ∞} f(s_N). -/
noncomputable def oneBidual : DualFun (Dual JamesSpace) where
  toFun f := Classical.choose (cauchyR_converges (james_s_cauchy f))
  map_add f g := by
    have hf := Classical.choose_spec (cauchyR_converges (james_s_cauchy f))
    have hg := Classical.choose_spec (cauchyR_converges (james_s_cauchy g))
    have hfg := Classical.choose_spec (cauchyR_converges (james_s_cauchy ((Dual JamesSpace).add f g)))
    have hsum : TendstoR (fun N => ((Dual JamesSpace).add f g).toFun (james_s N))
        (Classical.choose (cauchyR_converges (james_s_cauchy f)) +
         Classical.choose (cauchyR_converges (james_s_cauchy g))) :=
      tendstoR_add hf hg
    exact tendstoR_unique hfg hsum
  map_smul c f := by
    have hf := Classical.choose_spec (cauchyR_converges (james_s_cauchy f))
    have hcf := Classical.choose_spec (cauchyR_converges (james_s_cauchy ((Dual JamesSpace).smul c f)))
    have hsm : TendstoR (fun N => ((Dual JamesSpace).smul c f).toFun (james_s N))
        (c * Classical.choose (cauchyR_converges (james_s_cauchy f))) :=
      tendstoR_smul c hf
    exact tendstoR_unique hcf hsm
  bounded := ⟨1, R.le_of_lt R.zero_lt_one, fun f => by
    rw [R.one_mul]
    have hf := Classical.choose_spec (cauchyR_converges (james_s_cauchy f))
    exact tendstoR_abs_le hf fun N => by
      have h1 := DualFun.apply_le f (james_s N)
      have h2 := R.mul_le_mul_of_nonneg_left (james_s_norm_le_one N) (DualFun.norm_nonneg f)
      rw [R.mul_one] at h2
      exact R.le_trans h1 h2⟩

theorem oneBidual_eStar (n : Nat) : oneBidual.toFun (james_eStar n) = 1 := by
  have h1 := Classical.choose_spec (cauchyR_converges (james_s_cauchy (james_eStar n)))
  have h2 : TendstoR (fun N => (james_eStar n).toFun (james_s N)) 1 := by
    intro ε hε
    refine ⟨n + 1, fun N hN => ?_⟩
    show R.abs ((if n < N then (1 : R) else 0) - 1) < ε
    have hlt : n < N := by omega
    simp only [hlt, ↓reduceIte]; rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)]; exact hε
  exact tendstoR_unique h1 h2

/-- Every F ∈ J** has James-bounded coordinate sequence a(n) = F(e_n*). -/
theorem james_bidual_coord_bounded (F : DualFun (Dual JamesSpace)) :
    JamesBounded (fun n => F.toFun (james_eStar n)) := by
  let a : Nat → R := fun n => F.toFun (james_eStar n)
  refine ⟨DualFun.norm F * DualFun.norm F, R.sq_nonneg _, fun m p hp => ?_⟩
  let c : Fin m → R := fun i => a (p i.succ) - a (p i.castSucc)
  let g : DualFun JamesSpace := R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add
    (fun i : Fin m => (Dual JamesSpace).smul (c i)
      ((Dual JamesSpace).sub (james_eStar (p i.succ)) (james_eStar (p i.castSucc))))
  have hFg : F.toFun g = jamesSum a m p := by
    have hgen : ∀ (r : Nat) (h : Fin r → DualFun JamesSpace),
        F.toFun (R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add h) =
        R.finSum 0 (· + ·) (fun i : Fin r => F.toFun (h i)) := by
      intro r
      induction r with
      | zero => intro _; exact F.map_zero
      | succ r' ih =>
        intro h
        have h1 := F.map_add (R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add (fun i : Fin r' => h i.castSucc))
          (h ⟨r', Nat.lt_succ_self r'⟩)
        show F.toFun ((Dual JamesSpace).add (R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add (fun i : Fin r' => h i.castSucc))
              (h ⟨r', Nat.lt_succ_self r'⟩)) = _
        rw [h1, ih]; rfl
    refine (hgen m (fun i : Fin m => (Dual JamesSpace).smul (c i)
      ((Dual JamesSpace).sub (james_eStar (p i.succ)) (james_eStar (p i.castSucc))))).trans ?_
    unfold jamesSum; congr 1; funext i
    have h1 := F.map_smul (c i) ((Dual JamesSpace).sub (james_eStar (p i.succ)) (james_eStar (p i.castSucc)))
    have h2 := F.map_add (james_eStar (p i.succ)) ((Dual JamesSpace).neg (james_eStar (p i.castSucc)))
    have h3 := F.map_neg (james_eStar (p i.castSucc))
    have h23 : F.toFun ((Dual JamesSpace).sub (james_eStar (p i.succ)) (james_eStar (p i.castSucc))) =
        a (p i.succ) - a (p i.castSucc) := h2.trans (congrArg (fun z => a (p i.succ) + z) h3)
    exact h1.trans (congrArg (fun z => c i * z) h23)
  have hg_apply : ∀ x : JamesSpace.carrier,
      g.toFun x = R.finSum 0 (· + ·) (fun i : Fin m => c i * (x.seq (p i.succ) - x.seq (p i.castSucc))) := by
    intro x
    have hgen : ∀ (r : Nat) (h : Fin r → DualFun JamesSpace),
        (R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add h).toFun x =
        R.finSum 0 (· + ·) (fun i : Fin r => (h i).toFun x) := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r' ih =>
        intro h
        show (R.finSum (Dual JamesSpace).zero (Dual JamesSpace).add (fun i : Fin r' => h i.castSucc)).toFun x +
             (h ⟨r', Nat.lt_succ_self r'⟩).toFun x = _
        rw [ih]; rfl
    exact hgen m (fun i : Fin m => (Dual JamesSpace).smul (c i)
      ((Dual JamesSpace).sub (james_eStar (p i.succ)) (james_eStar (p i.castSucc))))
  have hg_norm : DualFun.norm g ≤ R.sqrt (jamesSum a m p) := by
    apply DualFun.norm_le
    intro x hx
    have hcs := cauchy_schwarz_fin c (fun i : Fin m => x.seq (p i.succ) - x.seq (p i.castSucc))
    rw [← hg_apply x] at hcs
    have hsum_c : R.finSum 0 (· + ·) (fun i : Fin m => c i * c i) = jamesSum a m p := rfl
    have hsum_x : R.finSum 0 (· + ·) (fun i : Fin m =>
        (x.seq (p i.succ) - x.seq (p i.castSucc)) * (x.seq (p i.succ) - x.seq (p i.castSucc))) ≤ 1 := by
      let x' : JamesElem := x
      have hx' : JamesElem.norm x' ≤ 1 := hx
      have h1 := JamesElem.jamesSum_le_normSq x' m p hp
      have h2 := R.mul_le_mul_of_nonneg hx' hx' (R.sqrt_nonneg _) (R.le_of_lt R.zero_lt_one)
      rw [JamesElem.norm_sq_eq x', R.mul_one] at h2
      exact R.le_trans h1 h2
    rw [hsum_c] at hcs
    have hprod : jamesSum a m p *
        R.finSum 0 (· + ·) (fun i : Fin m => (x.seq (p i.succ) - x.seq (p i.castSucc)) * (x.seq (p i.succ) - x.seq (p i.castSucc))) ≤
        jamesSum a m p := by
      have := R.mul_le_mul_of_nonneg_left hsum_x (JamesElem.jamesSum_nonneg a m p)
      rw [R.mul_one] at this; exact this
    have hsq_le : R.abs (g.toFun x) * R.abs (g.toFun x) ≤ jamesSum a m p := by
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
      exact R.le_trans hcs hprod
    exact R.le_sqrt_of_sq_le (JamesElem.jamesSum_nonneg a m p) hsq_le
  -- Now jamesSum a m p = F(g) ≤ ‖F‖ * ‖g‖ ≤ ‖F‖ * √(jamesSum a m p)
  have h1 : jamesSum a m p ≤ DualFun.norm F * R.sqrt (jamesSum a m p) :=
    calc jamesSum a m p = F.toFun g := hFg.symm
      _ ≤ R.abs (F.toFun g) := R.le_abs_self _
      _ ≤ DualFun.norm F * DualFun.norm g := DualFun.apply_le F g
      _ ≤ DualFun.norm F * R.sqrt (jamesSum a m p) := R.mul_le_mul_of_nonneg_left hg_norm (DualFun.norm_nonneg F)
  by_cases h0 : jamesSum a m p = 0
  · rw [h0]; exact R.sq_nonneg _
  · have hpos : 0 < R.sqrt (jamesSum a m p) := by
      have hnn := R.sqrt_nonneg (jamesSum a m p)
      have hne : R.sqrt (jamesSum a m p) ≠ 0 := fun h => by
        have := R.sqrt_sq_eq (JamesElem.jamesSum_nonneg a m p)
        rw [h, R.zero_mul] at this; exact h0 this.symm
      exact R.lt_iff_le_and_ne.mpr ⟨hnn, fun h => hne h.symm⟩
    have hle_sqrt : R.sqrt (jamesSum a m p) ≤ DualFun.norm F := by
      have hsq_eq := R.sqrt_sq_eq (JamesElem.jamesSum_nonneg a m p)
      have h1' : R.sqrt (jamesSum a m p) * R.sqrt (jamesSum a m p) ≤ DualFun.norm F * R.sqrt (jamesSum a m p) := by
        rw [hsq_eq]; exact h1
      have hmul := R.mul_le_mul_of_nonneg_right h1' (R.le_of_lt (R.inv_pos hpos))
      have hinv := R.mul_inv_cancel (R.lt_iff_le_and_ne.mp hpos).2.symm
      rw [R.mul_assoc, hinv, R.mul_one, R.mul_assoc, hinv, R.mul_one] at hmul
      exact hmul
    have hsq := R.mul_le_mul_of_nonneg hle_sqrt hle_sqrt (R.sqrt_nonneg _) (DualFun.norm_nonneg F)
    rw [R.sqrt_sq_eq (JamesElem.jamesSum_nonneg a m p)] at hsq
    exact hsq

/-- Any James-bounded sequence of reals is Cauchy (hence converges). -/
theorem jamesBounded_cauchy {a : Nat → R} (hb : JamesBounded a) : CauchyR a := by
  intro ε hε
  apply Classical.byContradiction; intro hno
  have hstep : ∀ N : Nat, ∃ i j : Nat, N ≤ i ∧ i < j ∧ ε ≤ R.abs (a j - a i) := by
    intro N
    have hex : ∃ n m : Nat, N ≤ n ∧ N ≤ m ∧ ε ≤ R.abs (a n - a m) := by
      apply Classical.byContradiction; intro hno'
      apply hno; refine ⟨N, fun n m hn hm => ?_⟩
      exact R.lt_of_not_le fun hle => hno' ⟨n, m, hn, hm, hle⟩
    rcases hex with ⟨n, m, hn, hm, hge⟩
    by_cases hlt : n < m
    · refine ⟨n, m, hn, hlt, ?_⟩
      have heq : a m - a n = -(a n - a m) := by
        simp only [R.sub_def, R.neg_add, R.neg_neg]; exact R.add_comm _ _
      rw [heq, R.abs_neg]; exact hge
    · by_cases hgt : m < n
      · exact ⟨m, n, hm, hgt, hge⟩
      · have heq : n = m := by omega
        subst heq; rw [R.sub_self, R.abs_of_nonneg (R.le_refl 0)] at hge
        exact absurd (R.lt_of_lt_of_le hε hge) (R.lt_irrefl 0)
  have hchain : ∀ K : Nat, ∃ (m : Nat) (p : Fin (m + 1) → Nat),
      StrictInc p ∧ R.ofNat (K + 1) * (ε * ε) ≤ jamesSum a m p := by
    intro K
    induction K with
    | zero =>
      rcases hstep 0 with ⟨i, j, _, hij, hge⟩
      let p : Fin 2 → Nat := fun t => if t.val = 0 then i else j
      have hp : StrictInc p := fun t => by
        have ht : t.val = 0 := by have := t.isLt; omega
        show (if t.val = 0 then i else j) < (if t.val + 1 = 0 then i else j)
        rw [ht]; simp [hij]
      refine ⟨1, p, hp, ?_⟩
      show R.ofNat 1 * (ε * ε) ≤ 0 + (a j - a i) * (a j - a i)
      rw [show R.ofNat 1 = 1 from rfl, R.one_mul, R.zero_add]
      have hsq := R.mul_le_mul_of_nonneg hge hge (R.le_of_lt hε) (R.abs_nonneg _)
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)] at hsq; exact hsq
    | succ K' ih =>
      rcases ih with ⟨m1, p1, hp1, hge1⟩
      let Nnext := p1 ⟨m1, Nat.lt_succ_self m1⟩ + 1
      rcases hstep Nnext with ⟨i, j, hi, hij, hge⟩
      let p2 : Fin 2 → Nat := fun t => if t.val = 0 then i else j
      have hp2 : StrictInc p2 := fun t => by
        have ht : t.val = 0 := by have := t.isLt; omega
        show (if t.val = 0 then i else j) < (if t.val + 1 = 0 then i else j)
        rw [ht]; simp [hij]
      have hgap : p1 ⟨m1, Nat.lt_succ_self m1⟩ < p2 ⟨0, Nat.zero_lt_succ 1⟩ := by
        show p1 ⟨m1, _⟩ < i; omega
      rcases jamesSum_concat a m1 1 p1 p2 hp1 hp2 hgap with ⟨p, hp, _, hconcat⟩
      refine ⟨m1 + 1 + 1, p, hp, ?_⟩
      have hge2 : ε * ε ≤ jamesSum a 1 p2 := by
        show ε * ε ≤ 0 + (a j - a i) * (a j - a i)
        rw [R.zero_add]
        have hsq := R.mul_le_mul_of_nonneg hge hge (R.le_of_lt hε) (R.abs_nonneg _)
        rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)] at hsq; exact hsq
      have hadd_eq : R.ofNat (K' + 1 + 1) * (ε * ε) = R.ofNat (K' + 1) * (ε * ε) + ε * ε := by
        rw [ofNat_succ_eq, R.right_distrib, R.one_mul]
      rw [hadd_eq]
      exact R.le_trans (R.add_le_add hge1 hge2) hconcat
  rcases hb with ⟨M, _, hM⟩
  have hε2 : 0 < ε * ε := R.mul_pos hε hε
  rcases R.archimedean (M * R.inv (ε * ε)) with ⟨K, hK⟩
  rcases hchain K with ⟨m, p, hp, hgeK⟩
  have hleM := hM m p hp
  have hKlt : M < R.ofNat (K + 1) * (ε * ε) := by
    have h1 : M * R.inv (ε * ε) < R.ofNat (K + 1) :=
      R.lt_trans hK (by rw [ofNat_succ_eq]; exact R.lt_add_one _)
    have h2 := R.mul_lt_mul_of_pos_right h1 hε2
    rw [R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hε2).2.symm, R.mul_one] at h2
    exact h2
  exact R.lt_irrefl _ (R.lt_of_lt_of_le (R.lt_of_lt_of_le hKlt hgeK) hleM)

/-- Every F ∈ J** decomposes as F = J(b) + ℓ • oneBidual for some b ∈ J and ℓ ∈ R. -/
theorem james_bidual_decomp (F : DualFun (Dual JamesSpace)) :
    ∃ (b : JamesElem) (ℓ : R),
      F = DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual) := by
  let a : Nat → R := fun n => F.toFun (james_eStar n)
  have hbd : JamesBounded a := james_bidual_coord_bounded F
  rcases cauchyR_converges (jamesBounded_cauchy hbd) with ⟨ℓ, hℓ⟩
  let b : JamesElem := {
    seq := fun n => a n - ℓ
    tendsto_zero := fun ε hε => by
      rcases hℓ ε hε with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      show R.abs ((a n - ℓ) - 0) < ε
      rw [R.sub_def, R.neg_zero, R.add_zero]; exact hN n hn
    bounded := by
      rcases hbd with ⟨M, hMnn, hM⟩
      refine ⟨M, hMnn, fun m p hp => ?_⟩
      have heq : jamesSum (fun n => a n - ℓ) m p = jamesSum a m p := by
        unfold jamesSum; congr 1; funext i
        have hd : (a (p i.succ) - ℓ) - (a (p i.castSucc) - ℓ) = a (p i.succ) - a (p i.castSucc) := by
          simp only [R.sub_def, R.neg_add, R.neg_neg]
          rw [R.add_assoc (a (p i.succ)), ← R.add_assoc (-ℓ) (-(a (p i.castSucc))),
              R.add_comm (-ℓ) (-(a (p i.castSucc))), R.add_assoc (-(a (p i.castSucc))),
              R.neg_add_cancel, R.add_zero]
        rw [hd]
      rw [heq]; exact hM m p hp
  }
  refine ⟨b, ℓ, ?_⟩
  let G : DualFun (Dual JamesSpace) :=
    (Bidual JamesSpace).sub F (DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual))
  have hGeStar : ∀ n : Nat, G.toFun (james_eStar n) = 0 := fun n => by
    show F.toFun (james_eStar n) + -((james_eStar n).toFun b + ℓ * oneBidual.toFun (james_eStar n)) = 0
    rw [oneBidual_eStar n, R.mul_one]
    show a n + -((a n - ℓ) + ℓ) = 0
    rw [R.sub_add_cancel, R.add_neg_cancel]
  have hGproj : ∀ (f : DualFun JamesSpace) (N : Nat), G.toFun (james_dual_proj f N) = 0 := by
    intro f N
    induction N with
    | zero => exact G.map_zero
    | succ j ih =>
      have h1 := G.map_add (james_dual_proj f j) ((Dual JamesSpace).smul (f.toFun (james_e j)) (james_eStar j))
      have h2 := G.map_smul (f.toFun (james_e j)) (james_eStar j)
      show G.toFun ((Dual JamesSpace).add (james_dual_proj f j)
            ((Dual JamesSpace).smul (f.toFun (james_e j)) (james_eStar j))) = 0
      rw [h1, h2, ih, hGeStar j, R.mul_zero, R.add_zero]
  have hGzero : ∀ f : DualFun JamesSpace, G.toFun f = 0 := by
    intro f
    apply abs_eq_zero_R
    apply R.le_antisymm ?_ (R.abs_nonneg _)
    apply R.le_of_not_lt; intro hpos
    have hden : 0 < DualFun.norm G + 1 := R.lt_of_le_of_lt (DualFun.norm_nonneg G) (R.lt_add_one _)
    rcases james_dual_tail_tendsto_zero f (R.abs (G.toFun f) * R.inv (DualFun.norm G + 1))
        (R.mul_pos hpos (R.inv_pos hden)) with ⟨N, hN⟩
    have hGeq : G.toFun f = G.toFun ((Dual JamesSpace).sub f (james_dual_proj f N)) := by
      have h1 := G.map_add f ((Dual JamesSpace).neg (james_dual_proj f N))
      have h2 := G.map_neg (james_dual_proj f N)
      show G.toFun f = G.toFun ((Dual JamesSpace).add f ((Dual JamesSpace).neg (james_dual_proj f N)))
      rw [h1, h2, hGproj f N, R.neg_zero, R.add_zero]
    have h1 := DualFun.apply_le G ((Dual JamesSpace).sub f (james_dual_proj f N))
    rw [← hGeq] at h1
    have h2 : DualFun.norm G * DualFun.norm ((Dual JamesSpace).sub f (james_dual_proj f N)) ≤
        (DualFun.norm G + 1) * DualFun.norm ((Dual JamesSpace).sub f (james_dual_proj f N)) :=
      R.mul_le_mul_of_nonneg_right (R.le_of_lt (R.lt_add_one _)) (DualFun.norm_nonneg _)
    have h3 := R.mul_lt_mul_of_pos_left hN hden
    rw [R.mul_comm (DualFun.norm G + 1) (R.abs (G.toFun f) * _), R.mul_assoc,
        R.inv_mul_cancel (R.lt_iff_le_and_ne.mp hden).2.symm, R.mul_one] at h3
    exact R.lt_irrefl _ (R.lt_of_le_of_lt (R.le_trans h1 h2) h3)
  apply DualFun.ext; intro f
  have h0 : F.toFun f + -((DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f) = 0 := hGzero f
  show F.toFun f = (DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f
  have hadd : (F.toFun f + -((DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f)) +
      (DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f =
      0 + (DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f :=
    congrArg (fun z => z + (DualFun.add (canonEmbed JamesSpace b) (DualFun.smul ℓ oneBidual)).toFun f) h0
  rw [R.zero_add, R.add_assoc, R.neg_add_cancel, R.add_zero] at hadd
  exact hadd

/-- Basis sequence for J**: bidualBasis 0 = oneBidual, bidualBasis (n + 1) = J(e_n). -/
noncomputable def james_bidual_basis : Nat → (Bidual JamesSpace).carrier
  | 0 => oneBidual
  | n + 1 => canonEmbed JamesSpace (james_e n)

/-- The bidual J** of the James space is separable (codimension 1 over J). -/
theorem james_bidual_separable : Separable (Bidual JamesSpace) := by
  apply separable_of_span (Bidual JamesSpace) james_bidual_basis
  intro F ε hε
  rcases james_bidual_decomp F with ⟨b, ℓ, hF⟩
  rcases james_tail_norm_tendsto_zero b ε hε with ⟨N, hN⟩
  let c : Fin (N + 1) → R := fun i =>
    if h : i.val = 0 then ℓ else b.seq (i.val - 1)
  refine ⟨N + 1, c, ?_⟩
  -- Show ∑_{i < N + 1} c i • bidualBasis i = canonEmbed (james_proj b N) + ℓ • oneBidual
  have hsum_eq : R.finSum (Bidual JamesSpace).zero (Bidual JamesSpace).add
      (fun i : Fin (N + 1) => (Bidual JamesSpace).smul (c i) (james_bidual_basis i.val)) =
      DualFun.add (canonEmbed JamesSpace (james_proj b N)) (DualFun.smul ℓ oneBidual) := by
    have hgen : ∀ k : Nat,
        R.finSum (Bidual JamesSpace).zero (Bidual JamesSpace).add
          (fun i : Fin (k + 1) => (Bidual JamesSpace).smul
            (if i.val = 0 then ℓ else b.seq (i.val - 1)) (james_bidual_basis i.val)) =
        DualFun.add (canonEmbed JamesSpace (james_proj b k)) (DualFun.smul ℓ oneBidual) := by
      intro k
      induction k with
      | zero =>
        apply DualFun.ext; intro f
        show (0 : R) + ℓ * oneBidual.toFun f = f.toFun JamesSpace.zero + ℓ * oneBidual.toFun f
        rw [f.map_zero]
      | succ j ih =>
        apply DualFun.ext; intro f
        show (R.finSum (Bidual JamesSpace).zero (Bidual JamesSpace).add
          (fun i : Fin (j + 1) => (Bidual JamesSpace).smul
            (if i.val = 0 then ℓ else b.seq (i.val - 1)) (james_bidual_basis i.val))).toFun f +
          b.seq j * f.toFun (james_e j) =
          f.toFun (JamesSpace.add (james_proj b j) (JamesSpace.smul (b.seq j) (james_e j))) + ℓ * oneBidual.toFun f
        rw [ih]
        have h1 := f.map_add (james_proj b j) (JamesSpace.smul (b.seq j) (james_e j))
        have h2 := f.map_smul (b.seq j) (james_e j)
        rw [h1, h2]
        show (f.toFun (james_proj b j) + ℓ * oneBidual.toFun f) + b.seq j * f.toFun (james_e j) =
             (f.toFun (james_proj b j) + b.seq j * f.toFun (james_e j)) + ℓ * oneBidual.toFun f
        rw [R.add_assoc, R.add_comm (ℓ * oneBidual.toFun f), ← R.add_assoc]
    exact hgen N
  have hdiff_eq : (Bidual JamesSpace).sub F
      (R.finSum (Bidual JamesSpace).zero (Bidual JamesSpace).add
        (fun i : Fin (N + 1) => (Bidual JamesSpace).smul (c i) (james_bidual_basis i.val))) =
      canonEmbed JamesSpace (JamesSpace.sub b (james_proj b N)) := by
    rw [hsum_eq, hF]
    apply DualFun.ext; intro f
    have h1 := f.map_add b (JamesSpace.neg (james_proj b N))
    have h2 := f.map_neg (james_proj b N)
    show (f.toFun b + ℓ * oneBidual.toFun f) + -(f.toFun (james_proj b N) + ℓ * oneBidual.toFun f) =
         f.toFun (JamesSpace.add b (JamesSpace.neg (james_proj b N)))
    rw [h1, h2, R.neg_add]
    calc (f.toFun b + ℓ * oneBidual.toFun f) + (-(f.toFun (james_proj b N)) + -(ℓ * oneBidual.toFun f))
        = (f.toFun b + -(f.toFun (james_proj b N))) + (ℓ * oneBidual.toFun f + -(ℓ * oneBidual.toFun f)) := by
          rw [R.add_assoc (f.toFun b), ← R.add_assoc (ℓ * oneBidual.toFun f) (-(f.toFun (james_proj b N))),
              R.add_comm (ℓ * oneBidual.toFun f) (-(f.toFun (james_proj b N))),
              R.add_assoc (-(f.toFun (james_proj b N))), ← R.add_assoc]
      _ = f.toFun b + -(f.toFun (james_proj b N)) := by rw [R.add_neg_cancel, R.add_zero]
  show DualFun.norm _ < ε
  rw [hdiff_eq]
  exact R.lt_of_le_of_lt (canonEmbed_norm_le JamesSpace (JamesSpace.sub b (james_proj b N))) hN

/-! ### Part 6b-4: Equivalent norms and the Main Theorem (Resolution of Problem 1.1) -/

/-- An equivalent norm on a normed space X. -/
structure EquivNorm (X : NormedSpace) where
  norm' : X.carrier → R
  norm'_nonneg : ∀ x, 0 ≤ norm' x
  norm'_eq_zero : ∀ x, norm' x = 0 ↔ x = X.zero
  norm'_smul : ∀ (a : R) (x : X.carrier), norm' (X.smul a x) = R.abs a * norm' x
  norm'_add : ∀ x y, norm' (X.add x y) ≤ norm' x + norm' y
  c : R
  C : R
  hc_pos : 0 < c
  hC_pos : 0 < C
  hlower : ∀ x, c * X.norm x ≤ norm' x
  hupper : ∀ x, norm' x ≤ C * X.norm x

/-- The normed space obtained by equipping X with the equivalent norm N. -/
def EquivNorm.toNormedSpace {X : NormedSpace} (N : EquivNorm X) : NormedSpace where
  carrier := X.carrier
  zero := X.zero
  add := X.add
  neg := X.neg
  smul := X.smul
  norm := N.norm'
  add_comm := X.add_comm
  add_assoc := X.add_assoc
  zero_add := X.zero_add
  add_neg_cancel := X.add_neg_cancel
  smul_add := X.smul_add
  add_smul := X.add_smul
  mul_smul := X.mul_smul
  one_smul := X.one_smul
  norm_nonneg := N.norm'_nonneg
  norm_eq_zero := N.norm'_eq_zero
  norm_smul := N.norm'_smul
  norm_add := N.norm'_add

/-- Separability is preserved under equivalent renormings. -/
theorem equiv_norm_separable {X : NormedSpace} (N : EquivNorm X) (hsep : Separable X) :
    Separable N.toNormedSpace := by
  rcases hsep with ⟨d, hd⟩
  refine ⟨d, fun x ε hε => ?_⟩
  rcases hd x (ε * R.inv N.C) (R.mul_pos hε (R.inv_pos N.hC_pos)) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 : N.norm' (X.sub x (d n)) ≤ N.C * X.norm (X.sub x (d n)) := N.hupper _
  have h2 := R.mul_lt_mul_of_pos_left hn N.hC_pos
  rw [R.mul_comm N.C (ε * _), R.mul_assoc,
      R.inv_mul_cancel (R.lt_iff_le_and_ne.mp N.hC_pos).2.symm, R.mul_one] at h2
  exact R.lt_of_le_of_lt h1 h2

/-- Transfer a bounded linear functional from X to N.toNormedSpace. -/
def EquivNorm.dualToEquiv {X : NormedSpace} (N : EquivNorm X) (f : DualFun X) :
    DualFun N.toNormedSpace where
  toFun := f.toFun
  map_add := f.map_add
  map_smul := f.map_smul
  bounded := by
    rcases f.bounded with ⟨M, hM, hf⟩
    refine ⟨M * R.inv N.c, R.mul_nonneg hM (R.le_of_lt (R.inv_pos N.hc_pos)), fun x => ?_⟩
    have h1 := hf x
    have h2 : X.norm x ≤ R.inv N.c * N.norm' x := by
      have h := R.mul_le_mul_of_nonneg_left (N.hlower x) (R.le_of_lt (R.inv_pos N.hc_pos))
      rw [← R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp N.hc_pos).2.symm, R.one_mul] at h
      exact h
    have h3 := R.mul_le_mul_of_nonneg_left h2 hM
    rw [← R.mul_assoc] at h3
    exact R.le_trans h1 h3

/-- Transfer a bounded linear functional from N.toNormedSpace back to X. -/
def EquivNorm.dualFromEquiv {X : NormedSpace} (N : EquivNorm X) (g : DualFun N.toNormedSpace) :
    DualFun X where
  toFun := g.toFun
  map_add := g.map_add
  map_smul := g.map_smul
  bounded := by
    rcases g.bounded with ⟨M, hM, hg⟩
    refine ⟨M * N.C, R.mul_nonneg hM (R.le_of_lt N.hC_pos), fun x => ?_⟩
    have h1 := hg x
    have h2 := R.mul_le_mul_of_nonneg_left (N.hupper x) hM
    rw [← R.mul_assoc] at h2
    exact R.le_trans h1 h2

theorem EquivNorm.dualToEquiv_norm_le {X : NormedSpace} (N : EquivNorm X) (f : DualFun X) :
    DualFun.norm (N.dualToEquiv f) ≤ R.inv N.c * DualFun.norm f := by
  apply DualFun.norm_le
  intro x hx
  have h1 := DualFun.apply_le f x
  have h2 : X.norm x ≤ R.inv N.c := by
    have h := R.mul_le_mul_of_nonneg_left (R.le_trans (N.hlower x) hx) (R.le_of_lt (R.inv_pos N.hc_pos))
    rw [← R.mul_assoc, R.inv_mul_cancel (R.lt_iff_le_and_ne.mp N.hc_pos).2.symm, R.one_mul, R.mul_one] at h
    exact h
  have h3 := R.mul_le_mul_of_nonneg_left h2 (DualFun.norm_nonneg f)
  rw [R.mul_comm (DualFun.norm f) (R.inv N.c)] at h3
  exact R.le_trans h1 h3

theorem EquivNorm.dualFromEquiv_norm_le {X : NormedSpace} (N : EquivNorm X) (g : DualFun N.toNormedSpace) :
    DualFun.norm (N.dualFromEquiv g) ≤ N.C * DualFun.norm g := by
  apply DualFun.norm_le
  intro x hx
  have h1 := DualFun.apply_le g x
  have h2 : N.norm' x ≤ N.C := by
    have h := R.mul_le_mul_of_nonneg_left hx (R.le_of_lt N.hC_pos)
    rw [R.mul_one] at h; exact R.le_trans (N.hupper x) h
  have h3 := R.mul_le_mul_of_nonneg_left h2 (DualFun.norm_nonneg g)
  rw [R.mul_comm (DualFun.norm g) N.C] at h3
  exact R.le_trans h1 h3

/-- Separability of the dual is preserved under equivalent renormings. -/
theorem equiv_norm_dual_separable {X : NormedSpace} (N : EquivNorm X) (hsep : Separable (Dual X)) :
    Separable (Dual N.toNormedSpace) := by
  rcases hsep with ⟨d, hd⟩
  refine ⟨fun n => N.dualToEquiv (d n), fun g ε hε => ?_⟩
  rcases hd (N.dualFromEquiv g) (ε * N.c) (R.mul_pos hε N.hc_pos) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hsub_eq : (Dual N.toNormedSpace).sub g (N.dualToEquiv (d n)) =
      N.dualToEquiv ((Dual X).sub (N.dualFromEquiv g) (d n)) :=
    DualFun.ext fun _ => rfl
  show DualFun.norm ((Dual N.toNormedSpace).sub g (N.dualToEquiv (d n))) < ε
  rw [hsub_eq]
  have h1 := N.dualToEquiv_norm_le ((Dual X).sub (N.dualFromEquiv g) (d n))
  have h2 := R.mul_lt_mul_of_pos_left hn (R.inv_pos N.hc_pos)
  rw [R.mul_comm (R.inv N.c) (ε * N.c), R.mul_assoc,
      R.mul_inv_cancel (R.lt_iff_le_and_ne.mp N.hc_pos).2.symm, R.mul_one] at h2
  exact R.lt_of_le_of_lt h1 h2

/-- Transfer a bidual functional from X** to (N.toNormedSpace)**. -/
def EquivNorm.bidualToEquiv {X : NormedSpace} (N : EquivNorm X) (F : DualFun (Dual X)) :
    DualFun (Dual N.toNormedSpace) where
  toFun g := F.toFun (N.dualFromEquiv g)
  map_add g1 g2 := F.map_add (N.dualFromEquiv g1) (N.dualFromEquiv g2)
  map_smul a g := F.map_smul a (N.dualFromEquiv g)
  bounded := by
    rcases F.bounded with ⟨M, hM, hF⟩
    refine ⟨M * N.C, R.mul_nonneg hM (R.le_of_lt N.hC_pos), fun g => ?_⟩
    have h1 := hF (N.dualFromEquiv g)
    have h2 := R.mul_le_mul_of_nonneg_left (N.dualFromEquiv_norm_le g) hM
    rw [← R.mul_assoc] at h2
    exact R.le_trans h1 h2

/-- Transfer a bidual functional from (N.toNormedSpace)** back to X**. -/
def EquivNorm.bidualFromEquiv {X : NormedSpace} (N : EquivNorm X) (G : DualFun (Dual N.toNormedSpace)) :
    DualFun (Dual X) where
  toFun f := G.toFun (N.dualToEquiv f)
  map_add f1 f2 := G.map_add (N.dualToEquiv f1) (N.dualToEquiv f2)
  map_smul a f := G.map_smul a (N.dualToEquiv f)
  bounded := by
    rcases G.bounded with ⟨M, hM, hG⟩
    refine ⟨M * R.inv N.c, R.mul_nonneg hM (R.le_of_lt (R.inv_pos N.hc_pos)), fun f => ?_⟩
    have h1 := hG (N.dualToEquiv f)
    have h2 := R.mul_le_mul_of_nonneg_left (N.dualToEquiv_norm_le f) hM
    rw [← R.mul_assoc] at h2
    exact R.le_trans h1 h2

theorem EquivNorm.bidualToEquiv_norm_le {X : NormedSpace} (N : EquivNorm X) (F : DualFun (Dual X)) :
    DualFun.norm (N.bidualToEquiv F) ≤ N.C * DualFun.norm F := by
  apply DualFun.norm_le
  intro g hg
  have h1 := DualFun.apply_le F (N.dualFromEquiv g)
  have h2 : DualFun.norm (N.dualFromEquiv g) ≤ N.C := by
    have h := R.mul_le_mul_of_nonneg_left hg (R.le_of_lt N.hC_pos)
    rw [R.mul_one] at h; exact R.le_trans (N.dualFromEquiv_norm_le g) h
  have h3 := R.mul_le_mul_of_nonneg_left h2 (DualFun.norm_nonneg F)
  rw [R.mul_comm (DualFun.norm F) N.C] at h3
  exact R.le_trans h1 h3

/-- Separability of the bidual is preserved under equivalent renormings. -/
theorem equiv_norm_bidual_separable {X : NormedSpace} (N : EquivNorm X) (hsep : Separable (Bidual X)) :
    Separable (Bidual N.toNormedSpace) := by
  rcases hsep with ⟨d, hd⟩
  refine ⟨fun n => N.bidualToEquiv (d n), fun G ε hε => ?_⟩
  rcases hd (N.bidualFromEquiv G) (ε * R.inv N.C) (R.mul_pos hε (R.inv_pos N.hC_pos)) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hsub_eq : (Bidual N.toNormedSpace).sub G (N.bidualToEquiv (d n)) =
      N.bidualToEquiv ((Bidual X).sub (N.bidualFromEquiv G) (d n)) :=
    DualFun.ext fun _ => rfl
  show DualFun.norm ((Bidual N.toNormedSpace).sub G (N.bidualToEquiv (d n))) < ε
  rw [hsub_eq]
  have h1 := N.bidualToEquiv_norm_le ((Bidual X).sub (N.bidualFromEquiv G) (d n))
  have h2 := R.mul_lt_mul_of_pos_left hn N.hC_pos
  rw [R.mul_comm N.C (ε * _), R.mul_assoc,
      R.inv_mul_cancel (R.lt_iff_le_and_ne.mp N.hC_pos).2.symm, R.mul_one] at h2
  exact R.lt_of_le_of_lt h1 h2

/-- **Main Theorem (Negative resolution of Problem 1.1, Plichko & Popov 2012, V. M. Kadets)**:
The James space J does NOT possess the 2-Daugavet property in ANY equivalent norm. -/
theorem james_space_no_equiv_norm_2_daugavet (N : EquivNorm JamesSpace) :
    ¬ Has2DaugavetProperty N.toNormedSpace :=
  separable_bidual_not_2_daugavet N.toNormedSpace
    (equiv_norm_separable N james_separable)
    (equiv_norm_dual_separable N james_dual_separable)
    (equiv_norm_bidual_separable N james_bidual_separable)

/-- Corollary: the James space J in its canonical norm does not possess the 2-Daugavet property. -/
theorem james_space_not_2_daugavet : ¬ Has2DaugavetProperty JamesSpace :=
  separable_bidual_not_2_daugavet JamesSpace
    james_separable james_dual_separable james_bidual_separable

end NormedSpace

end JamesNot2Daugavet

#print axioms JamesNot2Daugavet.NormedSpace.slice_diam_le_one_not_2_daugavet
#print axioms JamesNot2Daugavet.NormedSpace.separable_dual_has_small_wstar_slice
#print axioms JamesNot2Daugavet.NormedSpace.separable_bidual_not_2_daugavet
#print axioms JamesNot2Daugavet.NormedSpace.james_space_no_equiv_norm_2_daugavet
#print axioms JamesNot2Daugavet.NormedSpace.james_space_not_2_daugavet






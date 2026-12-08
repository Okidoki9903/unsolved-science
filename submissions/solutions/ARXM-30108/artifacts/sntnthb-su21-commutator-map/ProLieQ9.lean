/-
  ARXM-30108 — Hofmann & Morris (2015), "Pro-Lie Groups: A Survey with Open Problems",
  arXiv:1506.06852v2, Question 9 (line 1509):
    "Is every element in an arbitrary real semisimple Lie algebra a bracket?"

  Resolution: NO.
  In the 8-dimensional real simple (hence semisimple) Lie algebra su(2, 1),
  the element Z0 = diag(i, i, -2i) (and in fact every Z in su(2, 1) for which
  -i * J * Z is strictly positive definite, forming a nonempty open cone)
  cannot be written as a single Lie bracket [X, Y] for any X, Y in su(2, 1).

  Standalone pure Lean 4.36.0 formalization (Init-only, zero external imports,
  zero custom axioms, zero incomplete proofs).
-/

namespace ProLieQ9

/-! ## Section 1: Complete Ordered Fields (Categorical Axiomatization of ℝ) -/

class CompleteOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  mul : R → R → R
  neg : R → R
  inv : R → R
  le : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  lub_exists : ∀ S : R → Prop,
    (∃ x, S x) →
    (∃ u, ∀ x, S x → le x u) →
    ∃ s, (∀ x, S x → le x s) ∧ (∀ u, (∀ x, S x → le x u) → le s u)

section OrderedFieldInstances

variable {R : Type} [CompleteOrderedField R]

instance : Add R := ⟨CompleteOrderedField.add⟩
instance : Mul R := ⟨CompleteOrderedField.mul⟩
instance : Neg R := ⟨CompleteOrderedField.neg⟩
instance : Sub R := ⟨fun a b => CompleteOrderedField.add a (CompleteOrderedField.neg b)⟩
instance : LE R := ⟨CompleteOrderedField.le⟩
instance : LT R := ⟨fun a b => CompleteOrderedField.le a b ∧ a ≠ b⟩

def natCastR : Nat → R
  | 0 => CompleteOrderedField.zero
  | n + 1 => CompleteOrderedField.add (natCastR n) CompleteOrderedField.one

instance : NatCast R := ⟨natCastR⟩
instance (n : Nat) : OfNat R n := ⟨natCastR n⟩

def intCastR : Int → R
  | Int.ofNat n => natCastR n
  | Int.negSucc n => CompleteOrderedField.neg (natCastR (n + 1))

instance : IntCast R := ⟨intCastR⟩

def powR (a : R) : Nat → R
  | 0 => CompleteOrderedField.one
  | n + 1 => CompleteOrderedField.mul (powR a n) a

instance : HPow R Nat R := ⟨powR⟩
instance : SMul Nat R := ⟨fun n a => CompleteOrderedField.mul (natCastR n) a⟩
instance : SMul Int R := ⟨fun i a => CompleteOrderedField.mul (intCastR i) a⟩

theorem r_zero_def : (0 : R) = CompleteOrderedField.zero := rfl
theorem r_one_def : (1 : R) = CompleteOrderedField.add CompleteOrderedField.zero CompleteOrderedField.one := rfl

theorem r_one_eq : (1 : R) = CompleteOrderedField.one := by
  exact CompleteOrderedField.zero_add CompleteOrderedField.one

theorem r_add_zero (a : R) : a + 0 = a := by
  show CompleteOrderedField.add a CompleteOrderedField.zero = a
  rw [CompleteOrderedField.add_comm, CompleteOrderedField.zero_add]

theorem r_zero_add (a : R) : 0 + a = a := CompleteOrderedField.zero_add a
theorem r_add_comm (a b : R) : a + b = b + a := CompleteOrderedField.add_comm a b
theorem r_add_assoc (a b c : R) : a + b + c = a + (b + c) := CompleteOrderedField.add_assoc a b c
theorem r_neg_add_cancel (a : R) : -a + a = 0 := CompleteOrderedField.add_left_neg a
theorem r_add_neg_cancel (a : R) : a + -a = 0 := by rw [r_add_comm, r_neg_add_cancel]
theorem r_mul_comm (a b : R) : a * b = b * a := CompleteOrderedField.mul_comm a b
theorem r_mul_assoc (a b c : R) : a * b * c = a * (b * c) := CompleteOrderedField.mul_assoc a b c

theorem r_one_mul (a : R) : 1 * a = a := by
  change CompleteOrderedField.mul (1 : R) a = a
  rw [r_one_eq]
  exact CompleteOrderedField.one_mul a

theorem r_mul_one (a : R) : a * 1 = a := by rw [r_mul_comm, r_one_mul]
theorem r_left_distrib (a b c : R) : a * (b + c) = a * b + a * c := CompleteOrderedField.left_distrib a b c

theorem r_right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [r_mul_comm, r_left_distrib, r_mul_comm c a, r_mul_comm c b]

theorem r_add_left_cancel {a b c : R} (h : c + a = c + b) : a = b := by
  have h1 := congrArg (fun x => -c + x) h
  rw [← r_add_assoc, ← r_add_assoc, r_neg_add_cancel, r_zero_add, r_zero_add] at h1
  exact h1

theorem r_neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  apply r_add_left_cancel (c := a)
  rw [r_add_neg_cancel, h]

theorem r_neg_zero : -(0 : R) = 0 := r_neg_eq_of_add_eq_zero (r_add_zero 0)
theorem r_neg_neg (a : R) : - -a = a := r_neg_eq_of_add_eq_zero (r_neg_add_cancel a)

theorem r_mul_zero (a : R) : a * 0 = 0 := by
  apply r_add_left_cancel (c := a * 0)
  rw [← r_left_distrib, r_add_zero, r_add_zero]

theorem r_zero_mul (a : R) : 0 * a = 0 := by rw [r_mul_comm, r_mul_zero]

theorem r_mul_neg (a b : R) : a * -b = -(a * b) := by
  symm
  apply r_neg_eq_of_add_eq_zero
  rw [← r_left_distrib, r_add_neg_cancel, r_mul_zero]

theorem r_neg_mul (a b : R) : -a * b = -(a * b) := by
  rw [r_mul_comm, r_mul_neg, r_mul_comm]

theorem r_neg_mul_neg (a b : R) : -a * -b = a * b := by
  rw [r_neg_mul, r_mul_neg, r_neg_neg]

theorem r_intCast_neg (i : Int) : intCastR (-i : Int) = -(intCastR i : R) := by
  cases i with
  | ofNat n =>
    cases n with
    | zero =>
      change (0 : R) = -(0 : R)
      exact r_neg_zero.symm
    | succ k =>
      rfl
  | negSucc n =>
    change natCastR (n + 1) = -(-(natCastR (n + 1) : R))
    exact (r_neg_neg _).symm

instance : Lean.Grind.CommRing R where
  add_zero := r_add_zero
  add_comm := r_add_comm
  add_assoc := r_add_assoc
  mul_assoc := r_mul_assoc
  mul_one := r_mul_one
  one_mul := r_one_mul
  left_distrib := r_left_distrib
  right_distrib := r_right_distrib
  zero_mul := r_zero_mul
  mul_zero := r_mul_zero
  pow_zero := fun _ => r_one_eq.symm
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun _ => by
    change CompleteOrderedField.add (natCastR _) CompleteOrderedField.one =
      CompleteOrderedField.add (natCastR _) (1 : R)
    rw [r_one_eq]
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := r_neg_add_cancel
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    change CompleteOrderedField.mul (intCastR (-i)) a =
      CompleteOrderedField.neg (CompleteOrderedField.mul (intCastR i) a)
    rw [r_intCast_neg]
    exact r_neg_mul _ _
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := r_intCast_neg
  mul_comm := r_mul_comm

-- Field & Order lemmas
theorem r_zero_ne_one : (0 : R) ≠ 1 := by
  rw [r_zero_def, r_one_eq]
  exact CompleteOrderedField.zero_ne_one

theorem r_mul_inv_cancel {a : R} (h : a ≠ 0) : a * CompleteOrderedField.inv a = 1 := by
  rw [r_one_eq]
  exact CompleteOrderedField.mul_inv_cancel a h

theorem r_inv_mul_cancel {a : R} (h : a ≠ 0) : CompleteOrderedField.inv a * a = 1 := by
  rw [r_mul_comm]
  exact r_mul_inv_cancel h

theorem r_mul_eq_zero_iff {a b : R} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have h1 := congrArg (fun x => CompleteOrderedField.inv a * x) h
      rw [← r_mul_assoc, r_inv_mul_cancel ha, r_one_mul, r_mul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl ha => rw [ha, r_zero_mul]
    | inr hb => rw [hb, r_mul_zero]

theorem r_mul_nonneg {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) ≤ b) : (0 : R) ≤ a * b :=
  CompleteOrderedField.mul_nonneg a b ha hb

theorem r_le_refl (a : R) : a ≤ a := CompleteOrderedField.le_refl a

theorem r_add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b :=
  CompleteOrderedField.add_le_add_left a b c h

theorem r_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [r_add_comm a c, r_add_comm b c]
  exact r_add_le_add_left h c

theorem r_add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  CompleteOrderedField.le_trans _ _ _ (r_add_le_add_right h1 c) (r_add_le_add_left h2 b)

theorem r_neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := r_add_le_add_left h (-a + -b)
  have hl : (-a + -b) + a = -b := by grind
  have hr : (-a + -b) + b = -a := by grind
  rw [hl, hr] at h1
  exact h1

theorem r_le_iff_sub_nonneg {a b : R} : a ≤ b ↔ (0 : R) ≤ b - a := by
  constructor
  · intro h
    have h1 := r_add_le_add_right h (-a)
    have h0 : a + -a = 0 := by grind
    rw [h0] at h1
    exact h1
  · intro h
    have h1 := r_add_le_add_right h a
    have hl : (0 : R) + a = a := by grind
    have hr : (b - a) + a = b := by grind
    rw [hl, hr] at h1
    exact h1

theorem r_lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨CompleteOrderedField.le_trans a b c h1 h2.1, ?_⟩
  intro heq
  rw [heq] at h1
  exact h2.2 (CompleteOrderedField.le_antisymm b c h2.1 h1)

theorem r_lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨CompleteOrderedField.le_trans a b c h1.1 h2, ?_⟩
  intro heq
  rw [← heq] at h2
  exact h1.2 (CompleteOrderedField.le_antisymm a b h1.1 h2)

theorem r_lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  r_lt_of_lt_of_le h1 h2.1

theorem r_not_le_of_lt {a b : R} (h : a < b) : ¬ (b ≤ a) := fun hba =>
  h.2 (CompleteOrderedField.le_antisymm a b h.1 hba)

theorem r_lt_of_not_le {a b : R} (h : ¬ (b ≤ a)) : a < b := by
  cases CompleteOrderedField.le_total a b with
  | inl hab =>
    refine ⟨hab, ?_⟩
    intro heq
    rw [heq] at h
    exact h (CompleteOrderedField.le_refl b)
  | inr hba => exact absurd hba h

theorem r_sq_nonneg (a : R) : (0 : R) ≤ a * a := by
  cases CompleteOrderedField.le_total (0 : R) a with
  | inl h => exact r_mul_nonneg h h
  | inr h =>
    have hn : (0 : R) ≤ -a := by
      have := r_neg_le_neg h; rw [r_neg_zero] at this; exact this
    have hsq : (0 : R) ≤ (-a) * (-a) := r_mul_nonneg hn hn
    rw [r_neg_mul_neg] at hsq
    exact hsq

theorem r_zero_lt_one : (0 : R) < (1 : R) := by
  have hle : (0 : R) ≤ 1 := by
    have h := r_sq_nonneg (1 : R)
    rw [r_one_mul] at h
    exact h
  exact ⟨hle, r_zero_ne_one⟩

theorem r_add_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h1 : (0 : R) + 0 ≤ a + b := r_add_le_add ha.1 hb.1
  rw [r_add_zero] at h1
  refine ⟨h1, ?_⟩
  intro h0
  have hle : a ≤ 0 := by
    have h2 := r_add_le_add_right hb.1 a
    have hl : (0 : R) + a = a := by grind
    have hr : b + a = 0 := by grind
    rw [hl, hr] at h2
    exact h2
  exact ha.2 (CompleteOrderedField.le_antisymm 0 a ha.1 hle)

theorem r_add_pos_of_nonneg_of_pos {a b : R} (ha : (0 : R) ≤ a) (hb : (0 : R) < b) : (0 : R) < a + b := by
  have h1 := r_add_le_add_left hb.1 a
  rw [r_add_zero] at h1
  apply r_lt_of_le_of_lt ha
  refine ⟨h1, ?_⟩
  intro heq
  exact hb.2 (by grind)

theorem r_add_pos_of_pos_of_nonneg {a b : R} (ha : (0 : R) < a) (hb : (0 : R) ≤ b) : (0 : R) < a + b := by
  rw [r_add_comm]
  exact r_add_pos_of_nonneg_of_pos hb ha

theorem r_mul_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < a * b := by
  refine ⟨CompleteOrderedField.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro h0
  cases r_mul_eq_zero_iff.mp h0.symm with
  | inl h => exact ha.2 h.symm
  | inr h => exact hb.2 h.symm

theorem r_mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : c * a ≤ c * b := by
  apply r_le_iff_sub_nonneg.mpr
  have hsub : (0 : R) ≤ b - a := r_le_iff_sub_nonneg.mp h
  have hm : (0 : R) ≤ c * (b - a) := r_mul_nonneg hc hsub
  have heq : c * (b - a) = c * b - c * a := by grind
  rw [heq] at hm
  exact hm

theorem r_mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : (0 : R) ≤ c) : a * c ≤ b * c := by
  rw [r_mul_comm a c, r_mul_comm b c]
  exact r_mul_le_mul_of_nonneg_left h hc

theorem r_inv_pos {a : R} (ha : (0 : R) < a) : (0 : R) < CompleteOrderedField.inv a := by
  apply r_lt_of_not_le
  intro hle
  have hneg : (0 : R) ≤ -(CompleteOrderedField.inv a) := by
    have := r_neg_le_neg hle; rw [r_neg_zero] at this; exact this
  have hm : (0 : R) ≤ a * -(CompleteOrderedField.inv a) := r_mul_nonneg ha.1 hneg
  rw [r_mul_neg, r_mul_inv_cancel (Ne.symm ha.2)] at hm
  have h10 : (1 : R) ≤ 0 := by
    have := r_neg_le_neg hm; rw [r_neg_neg, r_neg_zero] at this; exact this
  exact r_not_le_of_lt r_zero_lt_one h10

theorem r_sq_pos {a : R} (ha : a ≠ 0) : (0 : R) < a * a := by
  refine ⟨r_sq_nonneg a, ?_⟩
  intro h0
  cases r_mul_eq_zero_iff.mp h0.symm with
  | inl h => exact ha h
  | inr h => exact ha h

theorem r_two_pos : (0 : R) < (2 : R) := by
  have h : (2 : R) = (1 : R) + 1 := by grind
  rw [h]; exact r_add_pos r_zero_lt_one r_zero_lt_one

theorem r_three_pos : (0 : R) < (3 : R) := by
  have h : (3 : R) = (2 : R) + 1 := by grind
  rw [h]; exact r_add_pos r_two_pos r_zero_lt_one

open Classical in
noncomputable def rabs (a : R) : R := if (0 : R) ≤ a then a else -a

theorem rabs_nonneg (a : R) : (0 : R) ≤ rabs a := by
  unfold rabs
  by_cases h : (0 : R) ≤ a
  · simp [h]
  · simp [h]
    have := r_neg_le_neg (r_lt_of_not_le h).1
    rw [r_neg_zero] at this; exact this

theorem r_le_rabs (a : R) : a ≤ rabs a := by
  unfold rabs
  by_cases h : (0 : R) ≤ a
  · simp [h]; exact CompleteOrderedField.le_refl a
  · simp [h]
    have hlt := r_lt_of_not_le h
    have hneg : (0 : R) ≤ -a := by
      have := r_neg_le_neg hlt.1; rw [r_neg_zero] at this; exact this
    exact CompleteOrderedField.le_trans a 0 (-a) hlt.1 hneg

theorem r_neg_le_rabs (a : R) : -a ≤ rabs a := by
  unfold rabs
  by_cases h : (0 : R) ≤ a
  · simp [h]
    have hn := r_neg_le_neg h; rw [r_neg_zero] at hn
    exact CompleteOrderedField.le_trans (-a) 0 a hn h
  · simp [h]; exact CompleteOrderedField.le_refl (-a)

theorem rabs_add_le (a b : R) : rabs (a + b) ≤ rabs a + rabs b := by
  unfold rabs
  by_cases h : (0 : R) ≤ a + b
  · simp [h]; exact r_add_le_add (r_le_rabs a) (r_le_rabs b)
  · simp [h]
    have heq : -(a + b) = -a + -b := by grind
    rw [heq]
    exact r_add_le_add (r_neg_le_rabs a) (r_neg_le_rabs b)

theorem rabs_mul (a b : R) : rabs (a * b) = rabs a * rabs b := by
  unfold rabs
  by_cases ha : (0 : R) ≤ a <;> by_cases hb : (0 : R) ≤ b
  · have hab : (0 : R) ≤ a * b := r_mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hnb : (0 : R) ≤ -b := by
      have := r_neg_le_neg (r_lt_of_not_le hb).1; rw [r_neg_zero] at this; exact this
    by_cases ha0 : a = 0
    · simp [ha0, r_zero_mul, r_le_refl]
    · have hpos := r_mul_pos ⟨ha, Ne.symm ha0⟩
        ⟨hnb, fun h0 => hb (by
          have hb0 : b = 0 := by grind
          rw [hb0]
          exact r_le_refl 0)⟩
      rw [r_mul_neg] at hpos
      have hnab : ¬ ((0 : R) ≤ a * b) := fun h1 =>
        r_not_le_of_lt hpos (by have := r_neg_le_neg h1; rw [r_neg_zero] at this; exact this)
      simp [ha, hb, hnab, r_mul_neg]
  · have hna : (0 : R) ≤ -a := by
      have := r_neg_le_neg (r_lt_of_not_le ha).1; rw [r_neg_zero] at this; exact this
    by_cases hb0 : b = 0
    · simp [hb0, r_mul_zero, r_le_refl]
    · have hpos := r_mul_pos
        ⟨hna, fun h0 => ha (by
          have ha0 : a = 0 := by grind
          rw [ha0]
          exact r_le_refl 0)⟩
        ⟨hb, Ne.symm hb0⟩
      rw [r_neg_mul] at hpos
      have hnab : ¬ ((0 : R) ≤ a * b) := fun h1 =>
        r_not_le_of_lt hpos (by have := r_neg_le_neg h1; rw [r_neg_zero] at this; exact this)
      simp [ha, hb, hnab, r_neg_mul]
  · have hna : (0 : R) ≤ -a := by
      have := r_neg_le_neg (r_lt_of_not_le ha).1; rw [r_neg_zero] at this; exact this
    have hnb : (0 : R) ≤ -b := by
      have := r_neg_le_neg (r_lt_of_not_le hb).1; rw [r_neg_zero] at this; exact this
    have hab : (0 : R) ≤ (-a) * (-b) := r_mul_nonneg hna hnb
    rw [r_neg_mul_neg] at hab
    simp [ha, hb, hab, r_neg_mul_neg]

theorem r_le_of_rabs_le {a b : R} (h : rabs a ≤ b) : a ≤ b :=
  CompleteOrderedField.le_trans a (rabs a) b (r_le_rabs a) h

theorem r_neg_le_of_rabs_le {a b : R} (h : rabs a ≤ b) : -b ≤ a := by
  have h1 := CompleteOrderedField.le_trans (-a) (rabs a) b (r_neg_le_rabs a) h
  have h2 := r_neg_le_neg h1
  rw [r_neg_neg] at h2
  exact h2

open Classical in
noncomputable def rmin (a b : R) : R := if a ≤ b then a else b

theorem rmin_le_left (a b : R) : rmin a b ≤ a := by
  unfold rmin; by_cases h : a ≤ b
  · simp [h]; exact CompleteOrderedField.le_refl a
  · simp [h]; exact (r_lt_of_not_le h).1

theorem rmin_le_right (a b : R) : rmin a b ≤ b := by
  unfold rmin; by_cases h : a ≤ b
  · simp [h]
  · simp [h]; exact CompleteOrderedField.le_refl b

theorem rmin_pos {a b : R} (ha : (0 : R) < a) (hb : (0 : R) < b) : (0 : R) < rmin a b := by
  unfold rmin; by_cases h : a ≤ b
  · simp [h]; exact ha
  · simp [h]; exact hb

/-! ## Section 2: Every Monic Real Cubic Has a Real Root -/

def cubicPoly (a b c x : R) : R := x * x * x + a * (x * x) + b * x + c

theorem cubic_has_root (a b c : R) : ∃ s : R, cubicPoly a b c s = 0 := by
  let S : R → Prop := fun x => cubicPoly a b c x ≤ 0
  let M : R := 1 + rabs a + rabs b + rabs c
  have hM_ge1 : (1 : R) ≤ M := by
    have h1 : (0 : R) ≤ rabs a + rabs b + rabs c := by
      have ha := rabs_nonneg a; have hb := rabs_nonneg b; have hc := rabs_nonneg c
      have h12 := r_add_le_add ha hb; rw [r_add_zero] at h12
      have h123 := r_add_le_add h12 hc; rw [r_add_zero] at h123
      exact h123
    have h2 := r_add_le_add_left h1 1
    rw [r_add_zero] at h2
    have heq : (1 : R) + (rabs a + rabs b + rabs c) = M := by grind
    rw [heq] at h2
    exact h2
  have hM_pos : (0 : R) < M := r_lt_of_lt_of_le r_zero_lt_one hM_ge1
  have hM_sq_ge_M : M ≤ M * M := by
    have := r_mul_le_mul_of_nonneg_left hM_ge1 hM_pos.1
    rw [r_mul_one] at this; exact this
  have hM_sq_ge1 : (1 : R) ≤ M * M := CompleteOrderedField.le_trans 1 M (M * M) hM_ge1 hM_sq_ge_M
  -- S is nonempty: -M ∈ S
  have h_nonempty : ∃ x, S x := by
    refine ⟨-M, ?_⟩
    show cubicPoly a b c (-M) ≤ 0
    have h1 : a * ((-M) * (-M)) ≤ rabs a * (M * M) := by
      have heq : (-M) * (-M) = M * M := by grind
      rw [heq]
      exact r_mul_le_mul_of_nonneg_right (r_le_rabs a) (r_sq_nonneg M)
    have h2 : b * (-M) ≤ rabs b * (M * M) := by
      have h2a : -b * M ≤ rabs b * M := r_mul_le_mul_of_nonneg_right (r_neg_le_rabs b) hM_pos.1
      have h2b : rabs b * M ≤ rabs b * (M * M) := r_mul_le_mul_of_nonneg_left hM_sq_ge_M (rabs_nonneg b)
      have heq : b * (-M) = -b * M := by grind
      rw [heq]
      exact CompleteOrderedField.le_trans _ _ _ h2a h2b
    have h3 : c ≤ rabs c * (M * M) := by
      have h3a : rabs c * 1 ≤ rabs c * (M * M) := r_mul_le_mul_of_nonneg_left hM_sq_ge1 (rabs_nonneg c)
      rw [r_mul_one] at h3a
      exact CompleteOrderedField.le_trans _ _ _ (r_le_rabs c) h3a
    have hsum1 := r_add_le_add h1 h2
    have hsum2 := r_add_le_add hsum1 h3
    have hsum3 := r_add_le_add_left hsum2 ((-M) * (-M) * (-M))
    have hl : (-M) * (-M) * (-M) + (a * ((-M) * (-M)) + b * (-M) + c) = cubicPoly a b c (-M) := by
      unfold cubicPoly; grind
    have hr : (-M) * (-M) * (-M) + (rabs a * (M * M) + rabs b * (M * M) + rabs c * (M * M)) =
        -(M * M) := by
      dsimp only [M]; grind
    rw [hl, hr] at hsum3
    have hneg : -(M * M) ≤ (0 : R) := by
      have := r_neg_le_neg (r_sq_nonneg M); rw [r_neg_zero] at this; exact this
    exact CompleteOrderedField.le_trans _ _ _ hsum3 hneg
  -- S is bounded above by M
  have h_bdd : ∃ u, ∀ x, S x → x ≤ u := by
    refine ⟨M, fun x hx => ?_⟩
    by_cases hxm : x ≤ M
    · exact hxm
    · exfalso
      have hlt : M < x := r_lt_of_not_le hxm
      have hx_ge1 : (1 : R) ≤ x := CompleteOrderedField.le_trans 1 M x hM_ge1 hlt.1
      have hx_pos : (0 : R) < x := r_lt_of_lt_of_le r_zero_lt_one hx_ge1
      have hx_sq_ge_x : x ≤ x * x := by
        have := r_mul_le_mul_of_nonneg_left hx_ge1 hx_pos.1; rw [r_mul_one] at this; exact this
      have hx_sq_ge1 : (1 : R) ≤ x * x := CompleteOrderedField.le_trans 1 x (x * x) hx_ge1 hx_sq_ge_x
      have h1 : -(rabs a * (x * x)) ≤ a * (x * x) := by
        have := r_mul_le_mul_of_nonneg_right (r_neg_le_of_rabs_le (CompleteOrderedField.le_refl (rabs a))) (r_sq_nonneg x)
        have heq : (-rabs a) * (x * x) = -(rabs a * (x * x)) := by grind
        rw [heq] at this; exact this
      have h2 : -(rabs b * (x * x)) ≤ b * x := by
        have h2a : -(rabs b * (x * x)) ≤ -(rabs b * x) :=
          r_neg_le_neg (r_mul_le_mul_of_nonneg_left hx_sq_ge_x (rabs_nonneg b))
        have h2b : (-rabs b) * x ≤ b * x :=
          r_mul_le_mul_of_nonneg_right (r_neg_le_of_rabs_le (CompleteOrderedField.le_refl (rabs b))) hx_pos.1
        have heq : (-rabs b) * x = -(rabs b * x) := by grind
        rw [heq] at h2b
        exact CompleteOrderedField.le_trans _ _ _ h2a h2b
      have h3 : -(rabs c * (x * x)) ≤ c := by
        have h3a : -(rabs c * (x * x)) ≤ -rabs c := by
          have := r_mul_le_mul_of_nonneg_left hx_sq_ge1 (rabs_nonneg c)
          rw [r_mul_one] at this; exact r_neg_le_neg this
        exact CompleteOrderedField.le_trans _ _ _ h3a (r_neg_le_of_rabs_le (CompleteOrderedField.le_refl (rabs c)))
      have hsum1 := r_add_le_add h1 h2
      have hsum2 := r_add_le_add hsum1 h3
      have hsum3 := r_add_le_add_left hsum2 (x * x * x)
      have hr : x * x * x + (a * (x * x) + b * x + c) = cubicPoly a b c x := by
        unfold cubicPoly; grind
      have hl : x * x * x + (-(rabs a * (x * x)) + -(rabs b * (x * x)) + -(rabs c * (x * x))) =
          (x * x) * (x - (rabs a + rabs b + rabs c)) := by grind
      rw [hl, hr] at hsum3
      have hdiff : (0 : R) < x - (rabs a + rabs b + rabs c) := by
        have h1_lt : (1 : R) < x - (rabs a + rabs b + rabs c) := by
          have := r_add_le_add_right hlt.1 (-(rabs a + rabs b + rabs c))
          have heq : M + -(rabs a + rabs b + rabs c) = (1 : R) := by dsimp only [M]; grind
          rw [heq] at this
          refine ⟨this, ?_⟩
          intro heq2
          apply hlt.2
          dsimp only [M] at heq2 ⊢
          grind
        exact r_lt_trans r_zero_lt_one h1_lt
      have hpos : (0 : R) < (x * x) * (x - (rabs a + rabs b + rabs c)) :=
        r_mul_pos (r_mul_pos hx_pos hx_pos) hdiff
      have hp_pos : (0 : R) < cubicPoly a b c x := r_lt_of_lt_of_le hpos hsum3
      exact r_not_le_of_lt hp_pos hx
  -- Take supremum s of S
  obtain ⟨s, hs_ub, hs_lub⟩ := CompleteOrderedField.lub_exists S h_nonempty h_bdd
  refine ⟨s, ?_⟩
  -- Lipschitz bound around s for |h| ≤ 1: |p(s+h) - p(s)| ≤ |h| * L
  let c1 : R := 3 * (s * s) + 2 * a * s + b
  let c2 : R := 3 * s + a
  let L : R := 1 + rabs c1 + rabs c2 + 1
  have hL_pos : (0 : R) < L := by
    have hnn : (0 : R) ≤ rabs c1 + rabs c2 + 1 := by
      have h12 := r_add_le_add (rabs_nonneg c1) (rabs_nonneg c2); rw [r_add_zero] at h12
      have h123 := r_add_le_add h12 r_zero_lt_one.1; rw [r_add_zero] at h123
      exact h123
    have h1 : (1 : R) ≤ L := by
      have := r_add_le_add_left hnn 1; rw [r_add_zero] at this
      have heq : (1 : R) + (rabs c1 + rabs c2 + 1) = L := by grind
      rw [heq] at this; exact this
    exact r_lt_of_lt_of_le r_zero_lt_one h1
  have hLip : ∀ h : R, rabs h ≤ 1 → rabs (cubicPoly a b c (s + h) - cubicPoly a b c s) ≤ rabs h * L := by
    intro h hh1
    have hdiff : cubicPoly a b c (s + h) - cubicPoly a b c s = h * (c1 + c2 * h + h * h) := by
      unfold cubicPoly; dsimp only [c1, c2]; grind
    rw [hdiff, rabs_mul]
    apply r_mul_le_mul_of_nonneg_left _ (rabs_nonneg h)
    have h1 : rabs (c1 + c2 * h + h * h) ≤ rabs c1 + rabs (c2 * h) + rabs (h * h) :=
      CompleteOrderedField.le_trans _ _ _ (rabs_add_le (c1 + c2 * h) (h * h))
        (r_add_le_add_right (rabs_add_le c1 (c2 * h)) (rabs (h * h)))
    have h2 : rabs (c2 * h) ≤ rabs c2 := by
      rw [rabs_mul]
      have := r_mul_le_mul_of_nonneg_left hh1 (rabs_nonneg c2)
      rw [r_mul_one] at this; exact this
    have h3 : rabs (h * h) ≤ 1 := by
      rw [rabs_mul]
      have h3a := r_mul_le_mul_of_nonneg_left hh1 (rabs_nonneg h)
      rw [r_mul_one] at h3a
      exact CompleteOrderedField.le_trans _ _ _ h3a hh1
    have h4 := r_add_le_add (r_add_le_add (CompleteOrderedField.le_refl (rabs c1)) h2) h3
    have h5 : rabs c1 + rabs c2 + 1 ≤ L := by
      have := r_add_le_add_right r_zero_lt_one.1 (rabs c1 + rabs c2 + 1)
      have hl : (0 : R) + (rabs c1 + rabs c2 + 1) = rabs c1 + rabs c2 + 1 := by grind
      have hr : (1 : R) + (rabs c1 + rabs c2 + 1) = L := by grind
      rw [hl, hr] at this; exact this
    exact CompleteOrderedField.le_trans _ _ _ (CompleteOrderedField.le_trans _ _ _ h1 h4) h5
  -- Exclude p(s) < 0 and p(s) > 0
  by_cases hle0 : cubicPoly a b c s ≤ 0
  · by_cases heq0 : cubicPoly a b c s = 0
    · exact heq0
    · exfalso
      have hneg_p : (0 : R) < -(cubicPoly a b c s) := by
        have h1 := r_neg_le_neg hle0; rw [r_neg_zero] at h1
        refine ⟨h1, ?_⟩
        intro h0; exact heq0 (by grind)
      let eps : R := (-(cubicPoly a b c s)) * CompleteOrderedField.inv (2 * L)
      have h2L_pos : (0 : R) < 2 * L := r_mul_pos r_two_pos hL_pos
      have heps_pos : (0 : R) < eps := r_mul_pos hneg_p (r_inv_pos h2L_pos)
      let h : R := rmin 1 eps
      have hh_pos : (0 : R) < h := rmin_pos r_zero_lt_one heps_pos
      have hh_le1 : h ≤ 1 := rmin_le_left 1 eps
      have hh_le_eps : h ≤ eps := rmin_le_right 1 eps
      have hh_nn : (0 : R) ≤ h := hh_pos.1
      have hrabs_h : rabs h = h := by unfold rabs; simp [hh_nn]
      have hbound := hLip h (by rw [hrabs_h]; exact hh_le1)
      rw [hrabs_h] at hbound
      have hdiff_le := r_le_of_rabs_le hbound
      have hhL_le : h * L ≤ eps * L := r_mul_le_mul_of_nonneg_right hh_le_eps hL_pos.1
      have hepsL : eps * L ≤ -(cubicPoly a b c s) := by
        have h2inv : (2 * L) * CompleteOrderedField.inv (2 * L) = 1 :=
          r_mul_inv_cancel (Ne.symm h2L_pos.2)
        have h2epsL : 2 * (eps * L) = -(cubicPoly a b c s) := by
          dsimp only [eps]
          have : 2 * (-(cubicPoly a b c s) * CompleteOrderedField.inv (2 * L) * L) =
            -(cubicPoly a b c s) * ((2 * L) * CompleteOrderedField.inv (2 * L)) := by grind
          rw [this, h2inv, r_mul_one]
        have hepsL_nn : (0 : R) ≤ eps * L := CompleteOrderedField.mul_nonneg eps L heps_pos.1 hL_pos.1
        have h1 := r_add_le_add_left hepsL_nn (eps * L)
        have hl : eps * L + 0 = eps * L := by grind
        have hr : eps * L + eps * L = 2 * (eps * L) := by grind
        rw [hl, hr, h2epsL] at h1
        exact h1
      have hp_sh : cubicPoly a b c (s + h) ≤ 0 := by
        have h1 := CompleteOrderedField.le_trans _ _ _ hdiff_le (CompleteOrderedField.le_trans _ _ _ hhL_le hepsL)
        have h2 := r_add_le_add_right h1 (cubicPoly a b c s)
        have hl : (cubicPoly a b c (s + h) - cubicPoly a b c s) + cubicPoly a b c s =
          cubicPoly a b c (s + h) := by grind
        have hr : -(cubicPoly a b c s) + cubicPoly a b c s = 0 := by grind
        rw [hl, hr] at h2
        exact h2
      have hsh_le_s : s + h ≤ s := hs_ub (s + h) hp_sh
      have hh_le0 : h ≤ 0 := by
        have := r_add_le_add_left hsh_le_s (-s)
        have hl : -s + (s + h) = h := by grind
        have hr : -s + s = 0 := by grind
        rw [hl, hr] at this; exact this
      exact r_not_le_of_lt hh_pos hh_le0
  · exfalso
    have hp_pos : (0 : R) < cubicPoly a b c s := r_lt_of_not_le hle0
    let eps : R := cubicPoly a b c s * CompleteOrderedField.inv (2 * L)
    have h2L_pos : (0 : R) < 2 * L := r_mul_pos r_two_pos hL_pos
    have heps_pos : (0 : R) < eps := r_mul_pos hp_pos (r_inv_pos h2L_pos)
    let h : R := rmin 1 eps
    have hh_pos : (0 : R) < h := rmin_pos r_zero_lt_one heps_pos
    have hh_le1 : h ≤ 1 := rmin_le_left 1 eps
    have hh_le_eps : h ≤ eps := rmin_le_right 1 eps
    -- s - h is not an upper bound of S
    have h_not_ub : ¬ (∀ x, S x → x ≤ s - h) := by
      intro hub
      have hs_le : s ≤ s - h := hs_lub (s - h) hub
      have hh_le0 : h ≤ 0 := by
        have h1 := r_add_le_add_left hs_le (-s)
        have hl : -s + s = 0 := by grind
        have hr : -s + (s - h) = -h := by grind
        rw [hl, hr] at h1
        have h2 := r_neg_le_neg h1
        rw [r_neg_neg, r_neg_zero] at h2
        exact h2
      exact r_not_le_of_lt hh_pos hh_le0
    have hex : ∃ x, S x ∧ ¬ (x ≤ s - h) := by
      by_cases hex : ∃ x, S x ∧ ¬ (x ≤ s - h)
      · exact hex
      · exfalso; apply h_not_ub; intro x hx
        by_cases hle : x ≤ s - h
        · exact hle
        · exact absurd ⟨x, hx, hle⟩ hex
    obtain ⟨x, hxS, hx_gt⟩ := hex
    have hx_le_s : x ≤ s := hs_ub x hxS
    have hsh_lt_x : s - h < x := r_lt_of_not_le hx_gt
    let d : R := x - s
    have hd_nonpos : d ≤ 0 := by
      have := r_add_le_add_right hx_le_s (-s)
      have hr : s + -s = 0 := by grind
      rw [hr] at this; exact this
    have h_neg_d_le_h : -d ≤ h := by
      have h1 := r_add_le_add_right hsh_lt_x.1 (-s)
      have hl : (s - h) + -s = -h := by grind
      rw [hl] at h1
      have h2 := r_neg_le_neg h1
      rw [r_neg_neg] at h2
      exact h2
    have hrabs_d_le_h : rabs d ≤ h := by
      unfold rabs
      by_cases hd0 : (0 : R) ≤ d
      · simp [hd0]
        have hd_eq0 : d = 0 := CompleteOrderedField.le_antisymm d 0 hd_nonpos hd0
        rw [hd_eq0]; exact hh_pos.1
      · simp [hd0]; exact h_neg_d_le_h
    have hrabs_d_le1 : rabs d ≤ 1 := CompleteOrderedField.le_trans _ _ _ hrabs_d_le_h hh_le1
    have hbound := hLip d hrabs_d_le1
    have hsd : s + d = x := by dsimp only [d]; grind
    rw [hsd] at hbound
    have hneg_le := r_neg_le_of_rabs_le hbound
    have hdL_lt : rabs d * L < cubicPoly a b c s := by
      have h1 : rabs d * L ≤ eps * L :=
        r_mul_le_mul_of_nonneg_right (CompleteOrderedField.le_trans _ _ _ hrabs_d_le_h hh_le_eps) hL_pos.1
      have h2inv : (2 * L) * CompleteOrderedField.inv (2 * L) = 1 :=
        r_mul_inv_cancel (Ne.symm h2L_pos.2)
      have h2epsL : 2 * (eps * L) = cubicPoly a b c s := by
        dsimp only [eps]
        have : 2 * (cubicPoly a b c s * CompleteOrderedField.inv (2 * L) * L) =
          cubicPoly a b c s * ((2 * L) * CompleteOrderedField.inv (2 * L)) := by grind
        rw [this, h2inv, r_mul_one]
      have hepsL_pos : (0 : R) < eps * L := r_mul_pos heps_pos hL_pos
      have h2 : eps * L < 2 * (eps * L) := by
        have hle := r_add_le_add_left hepsL_pos.1 (eps * L)
        rw [r_add_zero] at hle
        have hr : eps * L + eps * L = 2 * (eps * L) := by grind
        rw [hr] at hle
        refine ⟨hle, ?_⟩
        intro heq
        apply hepsL_pos.2
        grind
      rw [h2epsL] at h2
      exact r_lt_of_le_of_lt h1 h2
    have hpx_pos : (0 : R) < cubicPoly a b c x := by
      have h1 : (0 : R) < cubicPoly a b c s - rabs d * L := by
        have hle := r_le_iff_sub_nonneg.mp hdL_lt.1
        refine ⟨hle, ?_⟩
        intro h0; exact hdL_lt.2 (by grind)
      have h2 := r_add_le_add_right hneg_le (cubicPoly a b c s)
      have hl : -(rabs d * L) + cubicPoly a b c s = cubicPoly a b c s - rabs d * L := by grind
      have hr : (cubicPoly a b c x - cubicPoly a b c s) + cubicPoly a b c s = cubicPoly a b c x := by grind
      rw [hl, hr] at h2
      exact r_lt_of_lt_of_le h1 h2
    exact r_not_le_of_lt hpx_pos hxS

end OrderedFieldInstances

/-! ## Section 3: Complex Numbers over R -/

structure Complex (R : Type) where
  re : R
  im : R

section ComplexRing

variable {R : Type} [CompleteOrderedField R]

def cAdd (z w : Complex R) : Complex R := ⟨z.re + w.re, z.im + w.im⟩
def cNeg (z : Complex R) : Complex R := ⟨-z.re, -z.im⟩
def cSub (z w : Complex R) : Complex R := ⟨z.re - w.re, z.im - w.im⟩
def cMul (z w : Complex R) : Complex R := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def cConj (z : Complex R) : Complex R := ⟨z.re, -z.im⟩
def cNormSq (z : Complex R) : R := z.re * z.re + z.im * z.im
def cOfR (r : R) : Complex R := ⟨r, 0⟩
def cI : Complex R := ⟨0, 1⟩

instance : Add (Complex R) := ⟨cAdd⟩
instance : Neg (Complex R) := ⟨cNeg⟩
instance : Sub (Complex R) := ⟨cSub⟩
instance : Mul (Complex R) := ⟨cMul⟩

def natCastC (n : Nat) : Complex R := ⟨natCastR n, 0⟩
def intCastC (i : Int) : Complex R := ⟨intCastR i, 0⟩
def powC (z : Complex R) : Nat → Complex R
  | 0 => ⟨1, 0⟩
  | n + 1 => cMul (powC z n) z

instance : NatCast (Complex R) := ⟨natCastC⟩
instance (n : Nat) : OfNat (Complex R) n := ⟨natCastC n⟩
instance : IntCast (Complex R) := ⟨intCastC⟩
instance : HPow (Complex R) Nat (Complex R) := ⟨powC⟩
instance : SMul Nat (Complex R) := ⟨fun n z => cMul (natCastC n) z⟩
instance : SMul Int (Complex R) := ⟨fun i z => cMul (intCastC i) z⟩

omit [CompleteOrderedField R] in
theorem complex_ext {z w : Complex R} (hre : z.re = w.re) (him : z.im = w.im) : z = w := by
  cases z; cases w; simp only [Complex.mk.injEq]; exact ⟨hre, him⟩

instance : Lean.Grind.CommRing (Complex R) where
  add_zero := fun z => complex_ext (by change z.re + 0 = z.re; grind) (by change z.im + 0 = z.im; grind)
  add_comm := fun z w => complex_ext (by change z.re + w.re = w.re + z.re; grind) (by change z.im + w.im = w.im + z.im; grind)
  add_assoc := fun a b c => complex_ext (by change a.re + b.re + c.re = a.re + (b.re + c.re); grind) (by change a.im + b.im + c.im = a.im + (b.im + c.im); grind)
  mul_assoc := fun a b c => complex_ext (by show (a.re * b.re - a.im * b.im) * c.re - (a.re * b.im + a.im * b.re) * c.im = a.re * (b.re * c.re - b.im * c.im) - a.im * (b.re * c.im + b.im * c.re); grind) (by show (a.re * b.re - a.im * b.im) * c.im + (a.re * b.im + a.im * b.re) * c.re = a.re * (b.re * c.im + b.im * c.re) + a.im * (b.re * c.re - b.im * c.im); grind)
  mul_one := fun z => complex_ext (by change z.re * 1 - z.im * 0 = z.re; grind) (by change z.re * 0 + z.im * 1 = z.im; grind)
  one_mul := fun z => complex_ext (by change 1 * z.re - 0 * z.im = z.re; grind) (by change 1 * z.im + 0 * z.re = z.im; grind)
  left_distrib := fun a b c => complex_ext (by show a.re * (b.re + c.re) - a.im * (b.im + c.im) = (a.re * b.re - a.im * b.im) + (a.re * c.re - a.im * c.im); grind) (by show a.re * (b.im + c.im) + a.im * (b.re + c.re) = (a.re * b.im + a.im * b.re) + (a.re * c.im + a.im * c.re); grind)
  right_distrib := fun a b c => complex_ext (by show (a.re + b.re) * c.re - (a.im + b.im) * c.im = (a.re * c.re - a.im * c.im) + (b.re * c.re - b.im * c.im); grind) (by show (a.re + b.re) * c.im + (a.im + b.im) * c.re = (a.re * c.im + a.im * c.re) + (b.re * c.im + b.im * c.re); grind)
  zero_mul := fun z => complex_ext (by change 0 * z.re - 0 * z.im = 0; grind) (by change 0 * z.im + 0 * z.re = 0; grind)
  mul_zero := fun z => complex_ext (by change z.re * 0 - z.im * 0 = 0; grind) (by change z.re * 0 + z.im * 0 = 0; grind)
  pow_zero := fun _ => rfl
  pow_succ := fun _ _ => rfl
  ofNat_succ := fun n => complex_ext
    (by
      change CompleteOrderedField.add (natCastR n) CompleteOrderedField.one =
        CompleteOrderedField.add (natCastR n) (1 : R)
      rw [r_one_eq])
    (by change (0 : R) = 0 + 0; grind)
  ofNat_eq_natCast := fun _ => rfl
  nsmul_eq_natCast_mul := fun _ _ => rfl
  neg_add_cancel := fun z => complex_ext (by change -z.re + z.re = 0; grind) (by change -z.im + z.im = 0; grind)
  sub_eq_add_neg := fun z w => complex_ext (by change z.re - w.re = z.re + -w.re; grind) (by change z.im - w.im = z.im + -w.im; grind)
  neg_zsmul := fun i z => complex_ext (by change intCastR (-i) * z.re - 0 * z.im = -(intCastR i * z.re - 0 * z.im); rw [r_intCast_neg]; grind) (by change intCastR (-i) * z.im + 0 * z.re = -(intCastR i * z.im + 0 * z.re); rw [r_intCast_neg]; grind)
  zsmul_natCast_eq_nsmul := fun _ _ => rfl
  intCast_ofNat := fun _ => rfl
  intCast_neg := fun i => complex_ext (by change intCastR (-i) = -intCastR i; exact r_intCast_neg i) (by change (0 : R) = -(0 : R); grind)
  mul_comm := fun z w => complex_ext (by change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im; grind) (by change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re; grind)

theorem cConj_add (z w : Complex R) : cConj (z + w) = cConj z + cConj w :=
  complex_ext rfl (by change -(z.im + w.im) = -z.im + -w.im; grind)

theorem cConj_sub (z w : Complex R) : cConj (z - w) = cConj z - cConj w :=
  complex_ext rfl (by change -(z.im - w.im) = -z.im - -w.im; grind)

theorem cConj_neg (z : Complex R) : cConj (-z) = -cConj z :=
  complex_ext rfl (by change -(-z.im) = -(-z.im); rfl)

theorem cConj_mul (z w : Complex R) : cConj (z * w) = cConj z * cConj w :=
  complex_ext
    (by change z.re * w.re - z.im * w.im = z.re * w.re - (-z.im) * (-w.im); grind)
    (by change -(z.re * w.im + z.im * w.re) = z.re * (-w.im) + (-z.im) * w.re; grind)

theorem cNormSq_nonneg (z : Complex R) : (0 : R) ≤ cNormSq z := by
  unfold cNormSq
  have h := r_add_le_add (r_sq_nonneg z.re) (r_sq_nonneg z.im)
  rw [r_add_zero] at h
  exact h

theorem cNormSq_pos {z : Complex R} (hz : z ≠ 0) : (0 : R) < cNormSq z := by
  unfold cNormSq
  by_cases hre : z.re = 0
  · by_cases him : z.im = 0
    · exfalso; exact hz (complex_ext hre him)
    · exact r_add_pos_of_nonneg_of_pos (r_sq_nonneg z.re) (r_sq_pos him)
  · exact r_add_pos_of_pos_of_nonneg (r_sq_pos hre) (r_sq_nonneg z.im)

theorem cMul_conj_self (z : Complex R) : cConj z * z = cOfR (cNormSq z) :=
  complex_ext
    (by change z.re * z.re - (-z.im) * z.im = z.re * z.re + z.im * z.im; grind)
    (by change z.re * z.im + (-z.im) * z.re = 0; grind)

theorem cOfR_add (a b : R) : cOfR (a + b) = cOfR a + cOfR b :=
  complex_ext rfl (by change (0 : R) = 0 + 0; grind)

theorem cOfR_mul (a b : R) : cOfR (a * b) = cOfR a * cOfR b :=
  complex_ext (by change a * b = a * b - 0 * 0; grind) (by change (0 : R) = a * 0 + 0 * b; grind)

theorem cOfR_neg (a : R) : cOfR (-a) = -cOfR a :=
  complex_ext rfl (by change (0 : R) = -(0 : R); grind)

theorem cOfR_zero : cOfR (0 : R) = (0 : Complex R) := rfl
theorem cOfR_one : cOfR (1 : R) = (1 : Complex R) := rfl

@[simp] theorem cAdd_re (z w : Complex R) : (z + w).re = z.re + w.re := rfl
@[simp] theorem cAdd_im (z w : Complex R) : (z + w).im = z.im + w.im := rfl
@[simp] theorem cSub_re (z w : Complex R) : (z - w).re = z.re - w.re := rfl
@[simp] theorem cSub_im (z w : Complex R) : (z - w).im = z.im - w.im := rfl
@[simp] theorem cNeg_re (z : Complex R) : (-z).re = -z.re := rfl
@[simp] theorem cNeg_im (z : Complex R) : (-z).im = -z.im := rfl
@[simp] theorem cMul_re (z w : Complex R) : (z * w).re = z.re * w.re - z.im * w.im := rfl
@[simp] theorem cMul_im (z w : Complex R) : (z * w).im = z.re * w.im + z.im * w.re := rfl
@[simp] theorem cConj_re (z : Complex R) : (cConj z).re = z.re := rfl
@[simp] theorem cConj_im (z : Complex R) : (cConj z).im = -z.im := rfl
@[simp] theorem cOfR_re (r : R) : (cOfR r).re = r := rfl
@[simp] theorem cOfR_im (r : R) : (cOfR r).im = 0 := rfl
@[simp] theorem cI_re : (cI : Complex R).re = 0 := rfl
@[simp] theorem cI_im : (cI : Complex R).im = 1 := rfl
@[simp] theorem cZero_re : (0 : Complex R).re = 0 := rfl
@[simp] theorem cZero_im : (0 : Complex R).im = 0 := rfl
@[simp] theorem cOne_re : (1 : Complex R).re = 1 := rfl
@[simp] theorem cOne_im : (1 : Complex R).im = 0 := rfl
@[simp] theorem cTwo_re : (2 : Complex R).re = 2 := rfl
@[simp] theorem cTwo_im : (2 : Complex R).im = 0 := rfl
@[simp] theorem cThree_re : (3 : Complex R).re = 3 := rfl
@[simp] theorem cThree_im : (3 : Complex R).im = 0 := rfl
@[simp] theorem cOfNat_re (n : Nat) : (OfNat.ofNat n : Complex R).re = OfNat.ofNat n := rfl
@[simp] theorem cOfNat_im (n : Nat) : (OfNat.ofNat n : Complex R).im = 0 := rfl

theorem cI_mul_cI : (cI : Complex R) * cI = -1 :=
  complex_ext (by simp; grind) (by simp; grind)

theorem cConj_cI : cConj (cI : Complex R) = -cI :=
  complex_ext (by change (0 : R) = -0; grind) rfl

theorem cConj_cOfR (r : R) : cConj (cOfR r) = cOfR r :=
  complex_ext rfl (by change -(0 : R) = 0; grind)

theorem cMul_eq_zero_iff {z w : Complex R} : z * w = 0 ↔ z = 0 ∨ w = 0 := by
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    · right
      have hnorm : cNormSq z ≠ 0 := Ne.symm (cNormSq_pos hz).2
      have h1 := congrArg (fun x => cConj z * x) h
      have h2 : cConj z * (z * w) = cOfR (cNormSq z) * w := by
        have : cConj z * (z * w) = (cConj z * z) * w := by grind
        rw [this, cMul_conj_self]
      have h3 : cConj z * (0 : Complex R) = 0 := by grind
      rw [h2, h3] at h1
      have hre : cNormSq z * w.re = 0 := by
        have := congrArg Complex.re h1
        change cNormSq z * w.re - 0 * w.im = 0 at this; grind
      have him : cNormSq z * w.im = 0 := by
        have := congrArg Complex.im h1
        change cNormSq z * w.im + 0 * w.re = 0 at this; grind
      exact complex_ext ((r_mul_eq_zero_iff.mp hre).resolve_left hnorm)
        ((r_mul_eq_zero_iff.mp him).resolve_left hnorm)
  · intro h
    cases h with
    | inl hz => rw [hz]; grind
    | inr hw => rw [hw]; grind

end ComplexRing

/-! ## Section 4: 3×3 Complex Matrices, Adjugate Kernel Lemma, and Trace Identities -/

structure Vec3 (R : Type) where
  v0 : Complex R
  v1 : Complex R
  v2 : Complex R

structure Mat3 (R : Type) where
  a00 : Complex R
  a01 : Complex R
  a02 : Complex R
  a10 : Complex R
  a11 : Complex R
  a12 : Complex R
  a20 : Complex R
  a21 : Complex R
  a22 : Complex R

section Mat3Theory

variable {R : Type} [CompleteOrderedField R]

omit [CompleteOrderedField R] in
theorem vec3_ext {u v : Vec3 R} (h0 : u.v0 = v.v0) (h1 : u.v1 = v.v1) (h2 : u.v2 = v.v2) : u = v := by
  cases u; cases v; simp only [Vec3.mk.injEq]; exact ⟨h0, h1, h2⟩

omit [CompleteOrderedField R] in
theorem mat3_ext {A B : Mat3 R}
    (h00 : A.a00 = B.a00) (h01 : A.a01 = B.a01) (h02 : A.a02 = B.a02)
    (h10 : A.a10 = B.a10) (h11 : A.a11 = B.a11) (h12 : A.a12 = B.a12)
    (h20 : A.a20 = B.a20) (h21 : A.a21 = B.a21) (h22 : A.a22 = B.a22) : A = B := by
  cases A; cases B; simp only [Mat3.mk.injEq]
  exact ⟨h00, h01, h02, h10, h11, h12, h20, h21, h22⟩

def vecZero : Vec3 R := ⟨0, 0, 0⟩

def mZero : Mat3 R := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0⟩
def mId : Mat3 R := ⟨1, 0, 0, 0, 1, 0, 0, 0, 1⟩
def mJ : Mat3 R := ⟨1, 0, 0, 0, 1, 0, 0, 0, -1⟩
def mZ0 : Mat3 R := ⟨cI, 0, 0, 0, cI, 0, 0, 0, -(2 : Complex R) * cI⟩

def mAdd (A B : Mat3 R) : Mat3 R :=
  ⟨A.a00 + B.a00, A.a01 + B.a01, A.a02 + B.a02,
   A.a10 + B.a10, A.a11 + B.a11, A.a12 + B.a12,
   A.a20 + B.a20, A.a21 + B.a21, A.a22 + B.a22⟩

def mSub (A B : Mat3 R) : Mat3 R :=
  ⟨A.a00 - B.a00, A.a01 - B.a01, A.a02 - B.a02,
   A.a10 - B.a10, A.a11 - B.a11, A.a12 - B.a12,
   A.a20 - B.a20, A.a21 - B.a21, A.a22 - B.a22⟩

def mSmul (c : Complex R) (A : Mat3 R) : Mat3 R :=
  ⟨c * A.a00, c * A.a01, c * A.a02,
   c * A.a10, c * A.a11, c * A.a12,
   c * A.a20, c * A.a21, c * A.a22⟩

def mRSmul (r : R) (A : Mat3 R) : Mat3 R := mSmul (cOfR r) A

def mMul (A B : Mat3 R) : Mat3 R :=
  ⟨A.a00 * B.a00 + A.a01 * B.a10 + A.a02 * B.a20,
   A.a00 * B.a01 + A.a01 * B.a11 + A.a02 * B.a21,
   A.a00 * B.a02 + A.a01 * B.a12 + A.a02 * B.a22,
   A.a10 * B.a00 + A.a11 * B.a10 + A.a12 * B.a20,
   A.a10 * B.a01 + A.a11 * B.a11 + A.a12 * B.a21,
   A.a10 * B.a02 + A.a11 * B.a12 + A.a12 * B.a22,
   A.a20 * B.a00 + A.a21 * B.a10 + A.a22 * B.a20,
   A.a20 * B.a01 + A.a21 * B.a11 + A.a22 * B.a21,
   A.a20 * B.a02 + A.a21 * B.a12 + A.a22 * B.a22⟩

def mComm (A B : Mat3 R) : Mat3 R := mSub (mMul A B) (mMul B A)

def mConjT (A : Mat3 R) : Mat3 R :=
  ⟨cConj A.a00, cConj A.a10, cConj A.a20,
   cConj A.a01, cConj A.a11, cConj A.a21,
   cConj A.a02, cConj A.a12, cConj A.a22⟩

def mTr (A : Mat3 R) : Complex R := A.a00 + A.a11 + A.a22

def mMulVec (A : Mat3 R) (v : Vec3 R) : Vec3 R :=
  ⟨A.a00 * v.v0 + A.a01 * v.v1 + A.a02 * v.v2,
   A.a10 * v.v0 + A.a11 * v.v1 + A.a12 * v.v2,
   A.a20 * v.v0 + A.a21 * v.v1 + A.a22 * v.v2⟩

def mDet (A : Mat3 R) : Complex R :=
  A.a00 * (A.a11 * A.a22 - A.a12 * A.a21)
  - A.a01 * (A.a10 * A.a22 - A.a12 * A.a20)
  + A.a02 * (A.a10 * A.a21 - A.a11 * A.a20)

def mAdj (A : Mat3 R) : Mat3 R :=
  ⟨A.a11 * A.a22 - A.a12 * A.a21, -(A.a01 * A.a22 - A.a02 * A.a21), A.a01 * A.a12 - A.a02 * A.a11,
   -(A.a10 * A.a22 - A.a12 * A.a20), A.a00 * A.a22 - A.a02 * A.a20, -(A.a00 * A.a12 - A.a02 * A.a10),
   A.a10 * A.a21 - A.a11 * A.a20, -(A.a00 * A.a21 - A.a01 * A.a20), A.a00 * A.a11 - A.a01 * A.a10⟩

def quadForm (H : Mat3 R) (w : Vec3 R) : Complex R :=
  let Hw := mMulVec H w
  cConj w.v0 * Hw.v0 + cConj w.v1 * Hw.v1 + cConj w.v2 * Hw.v2

theorem mMul_adj (A : Mat3 R) : mMul A (mAdj A) = mSmul (mDet A) mId := by
  apply mat3_ext <;> (unfold mMul mAdj mSmul mDet mId; dsimp only; grind)

theorem det_zero_exists_nonzero_kernel (M : Mat3 R) (hdet : mDet M = 0) :
    ∃ w : Vec3 R, w ≠ vecZero ∧ mMulVec M w = vecZero := by
  let B := mAdj M
  have hMB : mMul M B = mZero := by
    have h1 := mMul_adj M
    rw [hdet] at h1
    rw [h1]
    apply mat3_ext <;> (unfold mSmul mId mZero; dsimp only; grind)
  -- Check columns of B = mAdj M first
  by_cases hc0 : (⟨B.a00, B.a10, B.a20⟩ : Vec3 R) ≠ vecZero
  · refine ⟨⟨B.a00, B.a10, B.a20⟩, hc0, ?_⟩
    apply vec3_ext
    · exact congrArg Mat3.a00 hMB
    · exact congrArg Mat3.a10 hMB
    · exact congrArg Mat3.a20 hMB
  · by_cases hc1 : (⟨B.a01, B.a11, B.a21⟩ : Vec3 R) ≠ vecZero
    · refine ⟨⟨B.a01, B.a11, B.a21⟩, hc1, ?_⟩
      apply vec3_ext
      · exact congrArg Mat3.a01 hMB
      · exact congrArg Mat3.a11 hMB
      · exact congrArg Mat3.a21 hMB
    · by_cases hc2 : (⟨B.a02, B.a12, B.a22⟩ : Vec3 R) ≠ vecZero
      · refine ⟨⟨B.a02, B.a12, B.a22⟩, hc2, ?_⟩
        apply vec3_ext
        · exact congrArg Mat3.a02 hMB
        · exact congrArg Mat3.a12 hMB
        · exact congrArg Mat3.a22 hMB
      · -- All 2×2 minors of M vanish!
        have hB0 : (⟨B.a00, B.a10, B.a20⟩ : Vec3 R) = vecZero :=
          Classical.byContradiction hc0
        have hB1 : (⟨B.a01, B.a11, B.a21⟩ : Vec3 R) = vecZero :=
          Classical.byContradiction hc1
        have hB2 : (⟨B.a02, B.a12, B.a22⟩ : Vec3 R) = vecZero :=
          Classical.byContradiction hc2
        have m00 : M.a11 * M.a22 - M.a12 * M.a21 = 0 := congrArg Vec3.v0 hB0
        have m10 : -(M.a10 * M.a22 - M.a12 * M.a20) = 0 := congrArg Vec3.v1 hB0
        have m20 : M.a10 * M.a21 - M.a11 * M.a20 = 0 := congrArg Vec3.v2 hB0
        have m01 : -(M.a01 * M.a22 - M.a02 * M.a21) = 0 := congrArg Vec3.v0 hB1
        have m11 : M.a00 * M.a22 - M.a02 * M.a20 = 0 := congrArg Vec3.v1 hB1
        have m21 : -(M.a00 * M.a21 - M.a01 * M.a20) = 0 := congrArg Vec3.v2 hB1
        have m02 : M.a01 * M.a12 - M.a02 * M.a11 = 0 := congrArg Vec3.v0 hB2
        have m12 : -(M.a00 * M.a12 - M.a02 * M.a10) = 0 := congrArg Vec3.v1 hB2
        have m22 : M.a00 * M.a11 - M.a01 * M.a10 = 0 := congrArg Vec3.v2 hB2
        -- Case split on which entry of M is nonzero (if any)
        by_cases h00 : M.a00 ≠ 0
        · refine ⟨⟨-M.a01, M.a00, 0⟩, fun h => h00 (congrArg Vec3.v1 h), ?_⟩
          apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
        · have h00' : M.a00 = 0 := Classical.byContradiction h00
          by_cases h01 : M.a01 ≠ 0
          · refine ⟨⟨M.a01, -M.a00, 0⟩, fun h => h01 (congrArg Vec3.v0 h), ?_⟩
            apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
          · have h01' : M.a01 = 0 := Classical.byContradiction h01
            by_cases h02 : M.a02 ≠ 0
            · refine ⟨⟨M.a02, 0, -M.a00⟩, fun h => h02 (congrArg Vec3.v0 h), ?_⟩
              apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
            · have h02' : M.a02 = 0 := Classical.byContradiction h02
              by_cases h10 : M.a10 ≠ 0
              · refine ⟨⟨-M.a11, M.a10, 0⟩, fun h => h10 (congrArg Vec3.v1 h), ?_⟩
                apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
              · have h10' : M.a10 = 0 := Classical.byContradiction h10
                by_cases h11 : M.a11 ≠ 0
                · refine ⟨⟨M.a11, -M.a10, 0⟩, fun h => h11 (congrArg Vec3.v0 h), ?_⟩
                  apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
                · have h11' : M.a11 = 0 := Classical.byContradiction h11
                  by_cases h12 : M.a12 ≠ 0
                  · refine ⟨⟨M.a12, 0, -M.a10⟩, fun h => h12 (congrArg Vec3.v0 h), ?_⟩
                    apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
                  · have h12' : M.a12 = 0 := Classical.byContradiction h12
                    by_cases h20 : M.a20 ≠ 0
                    · refine ⟨⟨-M.a21, M.a20, 0⟩, fun h => h20 (congrArg Vec3.v1 h), ?_⟩
                      apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
                    · have h20' : M.a20 = 0 := Classical.byContradiction h20
                      by_cases h21 : M.a21 ≠ 0
                      · refine ⟨⟨M.a21, -M.a20, 0⟩, fun h => h21 (congrArg Vec3.v0 h), ?_⟩
                        apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)
                      · have h21' : M.a21 = 0 := Classical.byContradiction h21
                        -- Now M.a20 = M.a21 = 0, and rows 0, 1 are 0, so (1, 0, 0) is in ker(M)!
                        refine ⟨⟨1, 0, 0⟩, fun h => r_zero_ne_one (congrArg Complex.re (congrArg Vec3.v0 h)).symm, ?_⟩
                        apply vec3_ext <;> (unfold mMulVec vecZero; dsimp only; grind)

theorem mTr_comm_mul_eq_zero (X Y W : Mat3 R) (hXW : mComm X W = mZero) :
    mTr (mMul (mComm X Y) W) = 0 := by
  have h1 : mTr (mMul (mComm X Y) W) = mTr (mMul Y (mSub (mMul W X) (mMul X W))) := by
    simp only [mTr, mMul, mComm, mSub]
    grind
  rw [h1]
  have hWX : mSub (mMul W X) (mMul X W) = mZero := by
    apply mat3_ext
    · have := congrArg Mat3.a00 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a01 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a02 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a10 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a11 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a12 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a20 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a21 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
    · have := congrArg Mat3.a22 hXW; simp only [mComm, mSub, mZero] at this ⊢; grind
  rw [hWX]
  simp only [mTr, mMul, mZero]
  grind

/-! ## Section 5: The Real Simple (Semisimple) Lie Algebra su(2, 1) -/

def isSu21 (X : Mat3 R) : Prop :=
  mAdd (mMul (mConjT X) mJ) (mMul mJ X) = mZero ∧ mTr X = 0

theorem su21_zero : isSu21 (mZero : Mat3 R) := by
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (simp only [mAdd, mMul, mConjT, mJ, mZero]; apply complex_ext <;> (simp; grind))
  · simp only [mTr, mZero]; grind

theorem su21_add {X Y : Mat3 R} (hX : isSu21 X) (hY : isSu21 Y) : isSu21 (mAdd X Y) := by
  obtain ⟨hX1, hX2⟩ := hX; obtain ⟨hY1, hY2⟩ := hY
  have x00 := congrArg Mat3.a00 hX1; have x01 := congrArg Mat3.a01 hX1; have x02 := congrArg Mat3.a02 hX1
  have x10 := congrArg Mat3.a10 hX1; have x11 := congrArg Mat3.a11 hX1; have x12 := congrArg Mat3.a12 hX1
  have x20 := congrArg Mat3.a20 hX1; have x21 := congrArg Mat3.a21 hX1; have x22 := congrArg Mat3.a22 hX1
  have y00 := congrArg Mat3.a00 hY1; have y01 := congrArg Mat3.a01 hY1; have y02 := congrArg Mat3.a02 hY1
  have y10 := congrArg Mat3.a10 hY1; have y11 := congrArg Mat3.a11 hY1; have y12 := congrArg Mat3.a12 hY1
  have y20 := congrArg Mat3.a20 hY1; have y21 := congrArg Mat3.a21 hY1; have y22 := congrArg Mat3.a22 hY1
  simp only [mAdd, mMul, mConjT, mJ, mZero] at x00 x01 x02 x10 x11 x12 x20 x21 x22 y00 y01 y02 y10 y11 y12 y20 y21 y22
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (simp only [mAdd, mMul, mConjT, mJ, mZero, cConj_add]; grind)
  · simp only [mTr, mAdd] at hX2 hY2 ⊢; grind

theorem su21_rsmul (r : R) {X : Mat3 R} (hX : isSu21 X) : isSu21 (mRSmul r X) := by
  obtain ⟨hX1, hX2⟩ := hX
  have x00 := congrArg Mat3.a00 hX1; have x01 := congrArg Mat3.a01 hX1; have x02 := congrArg Mat3.a02 hX1
  have x10 := congrArg Mat3.a10 hX1; have x11 := congrArg Mat3.a11 hX1; have x12 := congrArg Mat3.a12 hX1
  have x20 := congrArg Mat3.a20 hX1; have x21 := congrArg Mat3.a21 hX1; have x22 := congrArg Mat3.a22 hX1
  simp only [mAdd, mMul, mConjT, mJ, mZero] at x00 x01 x02 x10 x11 x12 x20 x21 x22
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (simp only [mRSmul, mSmul, mAdd, mMul, mConjT, mJ, mZero, cConj_mul, cConj_cOfR]; grind)
  · simp only [mTr, mRSmul, mSmul] at hX2 ⊢; grind

-- Explicit 8-parameter coordinate representation of su(2, 1)
def su21OfCoords (a b c d u1 u2 v1 v2 : R) : Mat3 R :=
  ⟨⟨0, a⟩, ⟨b, c⟩, ⟨u1, u2⟩,
   ⟨-b, c⟩, ⟨0, d⟩, ⟨v1, v2⟩,
   ⟨u1, -u2⟩, ⟨v1, -v2⟩, ⟨0, -(a + d)⟩⟩

theorem su21OfCoords_mem (a b c d u1 u2 v1 v2 : R) :
    isSu21 (su21OfCoords a b c d u1 u2 v1 v2) := by
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (
      simp only [su21OfCoords, mAdd, mMul, mConjT, mJ, mZero]
      apply complex_ext <;> (simp; grind))
  · simp only [su21OfCoords, mTr]
    apply complex_ext <;> (simp; grind)

theorem su21_eq_ofCoords {X : Mat3 R} (hX : isSu21 X) :
    X = su21OfCoords X.a00.im X.a01.re X.a01.im X.a11.im X.a02.re X.a02.im X.a12.re X.a12.im := by
  obtain ⟨h1, h2⟩ := hX
  have e00 := congrArg Mat3.a00 h1; have e01 := congrArg Mat3.a01 h1; have e02 := congrArg Mat3.a02 h1
  have e11 := congrArg Mat3.a11 h1; have e12 := congrArg Mat3.a12 h1; have e22 := congrArg Mat3.a22 h1
  have r00 := congrArg Complex.re e00; have r11 := congrArg Complex.re e11; have r22 := congrArg Complex.re e22
  have r01 := congrArg Complex.re e01; have i01 := congrArg Complex.im e01
  have r02 := congrArg Complex.re e02; have i02 := congrArg Complex.im e02
  have r12 := congrArg Complex.re e12; have i12 := congrArg Complex.im e12
  have tr_im := congrArg Complex.im h2
  simp only [mAdd, mMul, mConjT, mJ, mZero, mTr, cAdd_re, cAdd_im, cMul_re, cMul_im, cNeg_re, cNeg_im,
    cConj_re, cConj_im, cZero_re, cZero_im, cOne_re, cOne_im] at r00 r11 r22 r01 i01 r02 i02 r12 i12 tr_im
  have h2ne0 : (2 : R) ≠ 0 := Ne.symm r_two_pos.2
  have ha00re : X.a00.re = 0 := by
    have : (2 : R) * X.a00.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h2ne0
  have ha11re : X.a11.re = 0 := by
    have : (2 : R) * X.a11.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h2ne0
  have ha22re : X.a22.re = 0 := by
    have : (2 : R) * X.a22.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h2ne0
  apply mat3_ext <;> (simp only [su21OfCoords]; try (apply complex_ext <;> (simp; try grind)))

theorem su21_comm {X Y : Mat3 R} (hX : isSu21 X) (hY : isSu21 Y) : isSu21 (mComm X Y) := by
  rw [su21_eq_ofCoords hX, su21_eq_ofCoords hY]
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (
      simp only [su21OfCoords, mComm, mSub, mAdd, mMul, mConjT, mJ, mZero]
      apply complex_ext <;> (simp; try grind))
  · simp only [su21OfCoords, mTr, mComm, mSub, mMul]
    apply complex_ext <;> (simp; try grind)

theorem mComm_self (X : Mat3 R) : mComm X X = mZero := by
  apply mat3_ext <;> (simp only [mComm, mSub, mMul, mZero]; grind)

theorem mComm_jacobi (X Y W : Mat3 R) :
    mAdd (mAdd (mComm X (mComm Y W)) (mComm Y (mComm W X))) (mComm W (mComm X Y)) = mZero := by
  apply mat3_ext <;> (simp only [mAdd, mComm, mSub, mMul, mZero]; grind)

theorem Z0_mem_su21 : isSu21 (mZ0 : Mat3 R) := by
  have h : (mZ0 : Mat3 R) = su21OfCoords 1 0 0 1 0 0 0 0 := by
    apply mat3_ext <;> (simp only [mZ0, su21OfCoords]; apply complex_ext <;> (simp; try grind))
  rw [h]
  exact su21OfCoords_mem 1 0 0 1 0 0 0 0

-- Standard 8-element real basis of su(2, 1) and Killing form
def e1 : Mat3 R := su21OfCoords 1 0 0 0 0 0 0 0
def e2 : Mat3 R := su21OfCoords 0 1 0 0 0 0 0 0
def e3 : Mat3 R := su21OfCoords 0 0 1 0 0 0 0 0
def e4 : Mat3 R := su21OfCoords 0 0 0 1 0 0 0 0
def e5 : Mat3 R := su21OfCoords 0 0 0 0 1 0 0 0
def e6 : Mat3 R := su21OfCoords 0 0 0 0 0 1 0 0
def e7 : Mat3 R := su21OfCoords 0 0 0 0 0 0 1 0
def e8 : Mat3 R := su21OfCoords 0 0 0 0 0 0 0 1

def killingForm (X Y : Mat3 R) : R :=
  (mComm X (mComm Y e1)).a00.im
  + (mComm X (mComm Y e2)).a01.re
  + (mComm X (mComm Y e3)).a01.im
  + (mComm X (mComm Y e4)).a11.im
  + (mComm X (mComm Y e5)).a02.re
  + (mComm X (mComm Y e6)).a02.im
  + (mComm X (mComm Y e7)).a12.re
  + (mComm X (mComm Y e8)).a12.im

theorem killingForm_eq_six_tr {X Y : Mat3 R} (hX : isSu21 X) (hY : isSu21 Y) :
    killingForm X Y = 6 * (mTr (mMul X Y)).re := by
  rw [su21_eq_ofCoords hX, su21_eq_ofCoords hY]
  simp only [killingForm, e1, e2, e3, e4, e5, e6, e7, e8, su21OfCoords, mComm, mSub, mMul, mTr,
    cAdd_re, cAdd_im, cSub_re, cSub_im, cMul_re, cMul_im]
  grind

theorem killingForm_nondegenerate {X : Mat3 R} (hX : isSu21 X)
    (hK : ∀ Y : Mat3 R, isSu21 Y → killingForm X Y = 0) : X = mZero := by
  have he1 : isSu21 (e1 : Mat3 R) := su21OfCoords_mem 1 0 0 0 0 0 0 0
  have he2 : isSu21 (e2 : Mat3 R) := su21OfCoords_mem 0 1 0 0 0 0 0 0
  have he3 : isSu21 (e3 : Mat3 R) := su21OfCoords_mem 0 0 1 0 0 0 0 0
  have he4 : isSu21 (e4 : Mat3 R) := su21OfCoords_mem 0 0 0 1 0 0 0 0
  have he5 : isSu21 (e5 : Mat3 R) := su21OfCoords_mem 0 0 0 0 1 0 0 0
  have he6 : isSu21 (e6 : Mat3 R) := su21OfCoords_mem 0 0 0 0 0 1 0 0
  have he7 : isSu21 (e7 : Mat3 R) := su21OfCoords_mem 0 0 0 0 0 0 1 0
  have he8 : isSu21 (e8 : Mat3 R) := su21OfCoords_mem 0 0 0 0 0 0 0 1
  have h1 := hK e1 he1; have h2 := hK e2 he2; have h3 := hK e3 he3; have h4 := hK e4 he4
  have h5 := hK e5 he5; have h6 := hK e6 he6; have h7 := hK e7 he7; have h8 := hK e8 he8
  rw [killingForm_eq_six_tr hX he1] at h1
  rw [killingForm_eq_six_tr hX he2] at h2
  rw [killingForm_eq_six_tr hX he3] at h3
  rw [killingForm_eq_six_tr hX he4] at h4
  rw [killingForm_eq_six_tr hX he5] at h5
  rw [killingForm_eq_six_tr hX he6] at h6
  rw [killingForm_eq_six_tr hX he7] at h7
  rw [killingForm_eq_six_tr hX he8] at h8
  rw [su21_eq_ofCoords hX] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  simp only [e1, e2, e3, e4, e5, e6, e7, e8, su21OfCoords, mMul, mTr, cAdd_re, cMul_re] at h1 h2 h3 h4 h5 h6 h7 h8
  have h6pos : (0 : R) < 6 := by
    have : (6 : R) = 3 + 3 := by grind
    rw [this]; exact r_add_pos r_three_pos r_three_pos
  have h12pos : (0 : R) < 12 := by
    have : (12 : R) = 6 + 6 := by grind
    rw [this]; exact r_add_pos h6pos h6pos
  have h18pos : (0 : R) < 18 := by
    have : (18 : R) = 12 + 6 := by grind
    rw [this]; exact r_add_pos h12pos h6pos
  have h12ne0 : (12 : R) ≠ 0 := Ne.symm h12pos.2
  have h18ne0 : (18 : R) ≠ 0 := Ne.symm h18pos.2
  have ha : X.a00.im = 0 := by
    have : (18 : R) * X.a00.im = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h18ne0
  have hd : X.a11.im = 0 := by
    have : (18 : R) * X.a11.im = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h18ne0
  have hb : X.a01.re = 0 := by
    have : (12 : R) * X.a01.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  have hc : X.a01.im = 0 := by
    have : (12 : R) * X.a01.im = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  have hu1 : X.a02.re = 0 := by
    have : (12 : R) * X.a02.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  have hu2 : X.a02.im = 0 := by
    have : (12 : R) * X.a02.im = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  have hv1 : X.a12.re = 0 := by
    have : (12 : R) * X.a12.re = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  have hv2 : X.a12.im = 0 := by
    have : (12 : R) * X.a12.im = 0 := by grind
    exact (r_mul_eq_zero_iff.mp this).resolve_left h12ne0
  apply mat3_ext <;> (simp only [su21OfCoords, mZero]; apply complex_ext <;> (simp; try grind))

/-! ## Section 6: Main Theorem Resolving Question 9 Negatively -/

-- For any X in su(2, 1), A = i * X satisfies det(s * I - A) = cOfR (cubicPoly 0 p1 p0 s)
theorem su21_charpoly_real_root {X : Mat3 R} (hX : isSu21 X) :
    ∃ (s : R) (w : Vec3 R), w ≠ vecZero ∧
      mMulVec X w = ⟨(-cI * cOfR s) * w.v0, (-cI * cOfR s) * w.v1, (-cI * cOfR s) * w.v2⟩ := by
  let A : Mat3 R := mSmul cI X
  let a : R := X.a00.im
  let b : R := X.a01.re
  let c : R := X.a01.im
  let d : R := X.a11.im
  let u1 : R := X.a02.re
  let u2 : R := X.a02.im
  let v1 : R := X.a12.re
  let v2 : R := X.a12.im
  let p1 : R := -(a * a + a * d + d * d) - (b * b + c * c) + (u1 * u1 + u2 * u2 + v1 * v1 + v2 * v2)
  let p0 : R := -(a * d * (a + d)) + (a + d) * (b * b + c * c)
                + d * (u1 * u1 + u2 * u2) + a * (v1 * v1 + v2 * v2)
                + 2 * (b * (u2 * v1 - u1 * v2) - c * (u1 * v1 + u2 * v2))
  have hchar : ∀ s : R, mDet (mSub (mSmul (cOfR s) mId) A) = cOfR (cubicPoly 0 p1 p0 s) := by
    intro s
    have hXeq := su21_eq_ofCoords hX
    dsimp only [A, p1, p0, a, b, c, d, u1, u2, v1, v2]
    rw [hXeq]
    simp only [su21OfCoords, mDet, mSub, mSmul, mId, cubicPoly]
    apply complex_ext <;> (simp; grind)
  obtain ⟨s, hs⟩ := cubic_has_root (0 : R) p1 p0
  have hdet0 : mDet (mSub (mSmul (cOfR s) mId) A) = 0 := by
    rw [hchar s, hs]; rfl
  obtain ⟨w, hw_ne, hw_ker⟩ := det_zero_exists_nonzero_kernel _ hdet0
  refine ⟨s, w, hw_ne, ?_⟩
  have e0 := congrArg Vec3.v0 hw_ker
  have e1' := congrArg Vec3.v1 hw_ker
  have e2' := congrArg Vec3.v2 hw_ker
  simp only [mMulVec, mSub, mSmul, mId, vecZero, A] at e0 e1' e2'
  have hi2 : (cI : Complex R) * cI = -1 := cI_mul_cI
  apply vec3_ext <;> (simp only [mMulVec]; grind)

-- Rank-1 centralizer construction: W = i * c * I - 3 * i * w * w^* * J
def witnessW (w : Vec3 R) : Mat3 R :=
  let c : R := cNormSq w.v0 + cNormSq w.v1 - cNormSq w.v2
  let P : Mat3 R :=
    ⟨w.v0 * cConj w.v0, w.v0 * cConj w.v1, -(w.v0 * cConj w.v2),
     w.v1 * cConj w.v0, w.v1 * cConj w.v1, -(w.v1 * cConj w.v2),
     w.v2 * cConj w.v0, w.v2 * cConj w.v1, -(w.v2 * cConj w.v2)⟩
  mSub (mSmul (cI * cOfR c) mId) (mSmul (3 * cI) P)

theorem witnessW_mem_su21 (w : Vec3 R) : isSu21 (witnessW w) := by
  refine ⟨?_, ?_⟩
  · apply mat3_ext <;> (
      simp only [witnessW, mSub, mSmul, mId, mAdd, mMul, mConjT, mJ, mZero, cNormSq]
      apply complex_ext <;> (simp; grind))
  · simp only [witnessW, mTr, mSub, mSmul, mId, cNormSq]
    apply complex_ext <;> (simp; grind)

theorem witnessW_comm_eq_zero {X : Mat3 R} (hX : isSu21 X) (s : R) (w : Vec3 R)
    (heig : mMulVec X w = ⟨(-cI * cOfR s) * w.v0, (-cI * cOfR s) * w.v1, (-cI * cOfR s) * w.v2⟩) :
    mComm X (witnessW w) = mZero := by
  have e0 := congrArg Vec3.v0 heig
  have e1' := congrArg Vec3.v1 heig
  have e2' := congrArg Vec3.v2 heig
  rw [su21_eq_ofCoords hX] at e0 e1' e2' ⊢
  simp only [mMulVec, su21OfCoords] at e0 e1' e2'
  have e0r := congrArg Complex.re e0; have e0i := congrArg Complex.im e0
  have e1r := congrArg Complex.re e1'; have e1i := congrArg Complex.im e1'
  have e2r := congrArg Complex.re e2'; have e2i := congrArg Complex.im e2'
  simp at e0r e0i e1r e1i e2r e2i
  apply mat3_ext <;> (
    simp only [witnessW, su21OfCoords, mComm, mSub, mSmul, mId, mMul, mZero, cNormSq]
    apply complex_ext <;> (simp; grind))

theorem mTr_mul_witnessW {Z : Mat3 R} (hZ : isSu21 Z) (w : Vec3 R) :
    mTr (mMul Z (witnessW w)) = 3 * quadForm (mSmul (-cI) (mMul mJ Z)) w := by
  have htr : Z.a00 + Z.a11 + Z.a22 = 0 := hZ.2
  have hi2 : (cI : Complex R) * cI = -1 := cI_mul_cI
  simp only [mTr, mMul, witnessW, quadForm, mMulVec, mSub, mSmul, mId, mJ]
  grind

/-- General Open-Cone Theorem: Any Z ∈ su(2, 1) for which -i * J * Z is strictly positive definite
    cannot be written as a single Lie bracket [X, Y] in su(2, 1). -/
theorem su21_posDef_not_bracket {Z : Mat3 R} (hZ : isSu21 Z)
    (hpos : ∀ w : Vec3 R, w ≠ vecZero → (0 : R) < (quadForm (mSmul (-cI) (mMul mJ Z)) w).re) :
    ¬ ∃ X Y : Mat3 R, isSu21 X ∧ isSu21 Y ∧ mComm X Y = Z := by
  rintro ⟨X, Y, hX, _, hXY⟩
  obtain ⟨s, w, hw_ne, heig⟩ := su21_charpoly_real_root hX
  have hcomm0 : mComm X (witnessW w) = mZero := witnessW_comm_eq_zero hX s w heig
  have htr0 : mTr (mMul Z (witnessW w)) = 0 := by
    rw [← hXY]
    exact mTr_comm_mul_eq_zero X Y (witnessW w) hcomm0
  rw [mTr_mul_witnessW hZ w] at htr0
  have hre0 : 3 * (quadForm (mSmul (-cI) (mMul mJ Z)) w).re = 0 := by
    have := congrArg Complex.re htr0
    simp at this
    grind
  have hq_pos : (0 : R) < (quadForm (mSmul (-cI) (mMul mJ Z)) w).re := hpos w hw_ne
  have h3q_pos : (0 : R) < 3 * (quadForm (mSmul (-cI) (mMul mJ Z)) w).re := r_mul_pos r_three_pos hq_pos
  exact h3q_pos.2 hre0.symm

/-- Main Resolution of Question 9 (Hofmann & Morris 2015, arXiv:1506.06852v2, line 1509):
    In the 8-dimensional real semisimple Lie algebra su(2, 1), Z0 = diag(i, i, -2i) is NOT
    a single Lie bracket [X, Y]. -/
theorem su21_Z0_not_bracket :
    isSu21 (mZ0 : Mat3 R) ∧
    (∀ X : Mat3 R, isSu21 X → (∀ Y : Mat3 R, isSu21 Y → killingForm X Y = 0) → X = mZero) ∧
    ¬ ∃ X Y : Mat3 R, isSu21 X ∧ isSu21 Y ∧ mComm X Y = mZ0 := by
  refine ⟨Z0_mem_su21, fun X hX hK => killingForm_nondegenerate hX hK, ?_⟩
  apply su21_posDef_not_bracket Z0_mem_su21
  intro w hw_ne
  have hval : (quadForm (mSmul (-cI) (mMul mJ (mZ0 : Mat3 R))) w).re =
      cNormSq w.v0 + cNormSq w.v1 + 2 * cNormSq w.v2 := by
    simp only [quadForm, mMulVec, mSmul, mMul, mJ, mZ0, cNormSq]
    simp
    grind
  rw [hval]
  have hnn0 := cNormSq_nonneg w.v0
  have hnn1 := cNormSq_nonneg w.v1
  have hnn2 : (0 : R) ≤ 2 * cNormSq w.v2 := r_mul_nonneg r_two_pos.1 (cNormSq_nonneg w.v2)
  by_cases h0 : w.v0 ≠ 0
  · exact r_add_pos_of_pos_of_nonneg (r_add_pos_of_pos_of_nonneg (cNormSq_pos h0) hnn1) hnn2
  · by_cases h1 : w.v1 ≠ 0
    · exact r_add_pos_of_pos_of_nonneg (r_add_pos_of_nonneg_of_pos hnn0 (cNormSq_pos h1)) hnn2
    · by_cases h2 : w.v2 ≠ 0
      · have h01 : (0 : R) ≤ cNormSq w.v0 + cNormSq w.v1 := by
          have := r_add_le_add hnn0 hnn1; rw [r_add_zero] at this; exact this
        exact r_add_pos_of_nonneg_of_pos h01 (r_mul_pos r_two_pos (cNormSq_pos h2))
      · exfalso
        exact hw_ne (vec3_ext (Classical.byContradiction h0)
          (Classical.byContradiction h1) (Classical.byContradiction h2))

end Mat3Theory

#print axioms cubic_has_root
#print axioms det_zero_exists_nonzero_kernel
#print axioms su21_comm
#print axioms mComm_jacobi
#print axioms killingForm_eq_six_tr
#print axioms killingForm_nondegenerate
#print axioms su21_posDef_not_bracket
#print axioms su21_Z0_not_bracket

end ProLieQ9


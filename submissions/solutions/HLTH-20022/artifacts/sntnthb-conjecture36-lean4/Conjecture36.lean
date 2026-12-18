/-!
# Global Attractivity of Periodic Solutions in Discrete-Time Contest Competition Models with Delay (HLTH-20022, Conjecture 3.6)

This file provides a complete, self-contained, zero-external-import Lean 4.36.0 formalization
settling **Conjecture 3.6** of:
  Ziyad AlSharawi and A. M. Amleh,
  *"Harvesting and stocking in discrete-time contest competition models with open problems and conjectures"*,
  Palestine Journal of Mathematics, Vol. 5 (Special Issue 1), 2016, pp. 238–249
  (Catalog ID `HLTH-20022`).

Zero external imports (Lean 4.36.0 core only), zero `sorry`, zero `axiom`, zero `native_decide`.
-/

namespace HLTH20022

/-! ## Section 1: Complete Ordered Field & Real Analysis Infrastructure -/

class CompleteOrderedField (R : Type) extends
    Zero R, One R, Add R, Neg R, Sub R, Mul R, Inv R, Div R, LE R, LT R where
  sSup : (R → Prop) → R
  add_assoc : ∀ a b c : R, (a + b) + c = a + (b + c)
  zero_add : ∀ a : R, 0 + a = a
  add_zero : ∀ a : R, a + 0 = a
  add_neg_cancel : ∀ a : R, a + (-a) = 0
  add_comm : ∀ a b : R, a + b = b + a
  mul_assoc : ∀ a b c : R, (a * b) * c = a * (b * c)
  one_mul : ∀ a : R, 1 * a = a
  mul_one : ∀ a : R, a * 1 = a
  mul_inv_cancel : ∀ a : R, a ≠ 0 → a * a⁻¹ = 1
  inv_zero : (0 : R)⁻¹ = 0
  mul_comm : ∀ a b : R, a * b = b * a
  left_distrib : ∀ a b c : R, a * (b + c) = a * b + a * c
  sub_eq_add_neg : ∀ a b : R, a - b = a + (-b)
  div_eq_mul_inv : ∀ a b : R, a / b = a * b⁻¹
  le_refl : ∀ a : R, a ≤ a
  le_trans : ∀ a b c : R, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : R, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : R, a ≤ b ∨ b ≤ a
  lt_iff_le_not_ge : ∀ a b : R, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  zero_lt_one : (0 : R) < 1
  add_le_add_left : ∀ a b : R, a ≤ b → ∀ c : R, c + a ≤ c + b
  mul_pos : ∀ a b : R, 0 < a → 0 < b → 0 < a * b
  le_sSup : ∀ S : R → Prop, (∃ M : R, ∀ x : R, S x → x ≤ M) → ∀ x : R, S x → x ≤ sSup S
  sSup_le : ∀ S : R → Prop, (∃ x : R, S x) → ∀ M : R, (∀ x : R, S x → x ≤ M) → sSup S ≤ M

section FieldLemmas

variable {R : Type} [CompleteOrderedField R]

open Classical

instance : Trans (· ≤ · : R → R → Prop) (· ≤ ·) (· ≤ ·) where
  trans := CompleteOrderedField.le_trans _ _ _

theorem mul_left_comm (a b c : R) : a * (b * c) = b * (a * c) := by
  rw [← CompleteOrderedField.mul_assoc, CompleteOrderedField.mul_comm a b,
      CompleteOrderedField.mul_assoc]

theorem mul_right_comm (a b c : R) : a * b * c = a * c * b := by
  rw [CompleteOrderedField.mul_assoc, CompleteOrderedField.mul_comm b c,
      ← CompleteOrderedField.mul_assoc]

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [CompleteOrderedField.mul_comm (a + b) c, CompleteOrderedField.left_distrib,
      CompleteOrderedField.mul_comm c a, CompleteOrderedField.mul_comm c b]

theorem neg_add_cancel (a : R) : -a + a = 0 := by
  rw [CompleteOrderedField.add_comm, CompleteOrderedField.add_neg_cancel]

theorem add_left_cancel {a b c : R} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun x => -a + x) h
  rw [← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add,
      ← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : R} (h : a + c = b + c) : a = b := by
  rw [CompleteOrderedField.add_comm a c, CompleteOrderedField.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← CompleteOrderedField.left_distrib, CompleteOrderedField.add_zero, CompleteOrderedField.add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 0 * a = 0 := by
  rw [CompleteOrderedField.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a + b = 0) : -a = b := by
  have h1 : -a + (a + b) = -a + 0 := congrArg (fun x => -a + x) h
  rw [← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add,
      CompleteOrderedField.add_zero] at h1
  exact h1.symm

theorem neg_zero : -(0 : R) = 0 :=
  neg_eq_of_add_eq_zero (CompleteOrderedField.add_zero 0)

theorem neg_neg (a : R) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [CompleteOrderedField.add_assoc, CompleteOrderedField.add_comm b (-a + -b),
      CompleteOrderedField.add_assoc, neg_add_cancel b, CompleteOrderedField.add_zero,
      CompleteOrderedField.add_neg_cancel]

theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← CompleteOrderedField.left_distrib, CompleteOrderedField.add_neg_cancel, mul_zero]

theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by
  rw [CompleteOrderedField.mul_comm, mul_neg, CompleteOrderedField.mul_comm]

theorem neg_mul_neg (a b : R) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : R) : a - a = 0 := by
  rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_neg_cancel]

theorem sub_zero (a : R) : a - 0 = a := by
  rw [CompleteOrderedField.sub_eq_add_neg, neg_zero, CompleteOrderedField.add_zero]

theorem zero_sub (a : R) : 0 - a = -a := by
  rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.zero_add]

theorem add_sub_cancel (a b : R) : a + b - b = a := by
  rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
      CompleteOrderedField.add_neg_cancel, CompleteOrderedField.add_zero]

theorem sub_add_cancel (a b : R) : a - b + b = a := by
  rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
      neg_add_cancel, CompleteOrderedField.add_zero]

theorem neg_sub (a b : R) : -(a - b) = b - a := by
  rw [CompleteOrderedField.sub_eq_add_neg, neg_add, neg_neg,
      CompleteOrderedField.add_comm, ← CompleteOrderedField.sub_eq_add_neg]

theorem mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.left_distrib,
      mul_neg, ← CompleteOrderedField.sub_eq_add_neg]

theorem sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [CompleteOrderedField.mul_comm, mul_sub, CompleteOrderedField.mul_comm c a,
      CompleteOrderedField.mul_comm c b]

theorem mul_inv_cancel' {a : R} (ha : a ≠ 0) : a * a⁻¹ = 1 :=
  CompleteOrderedField.mul_inv_cancel a ha

theorem inv_mul_cancel {a : R} (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [CompleteOrderedField.mul_comm, mul_inv_cancel' ha]

theorem div_self {a : R} (ha : a ≠ 0) : a / a = 1 := by
  rw [CompleteOrderedField.div_eq_mul_inv, mul_inv_cancel' ha]

theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.mul_assoc,
      inv_mul_cancel hb, CompleteOrderedField.mul_one]

theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.mul_assoc,
      mul_inv_cancel' hb, CompleteOrderedField.mul_one]

theorem div_mul_div {a b c d : R} (hb : b ≠ 0) (hd : d ≠ 0) : (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h
    have h1 := congrArg (fun x => x * d⁻¹) h
    rw [CompleteOrderedField.mul_assoc, mul_inv_cancel' hd,
        CompleteOrderedField.mul_one, zero_mul] at h1
    exact hb h1
  have hmul : ((a / b) * (c / d)) * (b * d) = a * c := by
    calc ((a / b) * (c / d)) * (b * d)
        = (a / b) * ((c / d) * (b * d)) := CompleteOrderedField.mul_assoc _ _ _
      _ = (a / b) * (b * ((c / d) * d)) := by
            rw [CompleteOrderedField.mul_comm (c / d) (b * d),
                CompleteOrderedField.mul_assoc b d (c / d),
                CompleteOrderedField.mul_comm d (c / d)]
      _ = ((a / b) * b) * ((c / d) * d) := (CompleteOrderedField.mul_assoc _ _ _).symm
      _ = a * c := by rw [div_mul_cancel hb, div_mul_cancel hd]
  rw [← hmul, mul_div_cancel hbd]

theorem mul_div_assoc (a b c : R) : a * (b / c) = (a * b) / c := by
  rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.div_eq_mul_inv,
      CompleteOrderedField.mul_assoc]

/-! ### Order Lemmas -/

theorem lt_irrefl (a : R) : ¬ a < a := by
  intro h
  exact ((CompleteOrderedField.lt_iff_le_not_ge a a).mp h).2 (CompleteOrderedField.le_refl a)

theorem le_of_lt {a b : R} (h : a < b) : a ≤ b :=
  ((CompleteOrderedField.lt_iff_le_not_ge a b).mp h).1

theorem not_le_of_gt {a b : R} (h : a < b) : ¬ b ≤ a :=
  ((CompleteOrderedField.lt_iff_le_not_ge a b).mp h).2

theorem ne_of_lt {a b : R} (h : a < b) : a ≠ b := by
  intro eq
  subst eq
  exact lt_irrefl a h

theorem ne_of_gt {a b : R} (h : b < a) : a ≠ b :=
  (ne_of_lt h).symm

theorem lt_of_not_ge {a b : R} (h : ¬ b ≤ a) : a < b := by
  cases CompleteOrderedField.le_total a b with
  | inl hab => exact (CompleteOrderedField.lt_iff_le_not_ge a b).mpr ⟨hab, h⟩
  | inr hba => exact False.elim (h hba)

theorem not_lt_of_ge {a b : R} (h : b ≤ a) : ¬ a < b := by
  intro hlt
  exact not_le_of_gt hlt h

theorem le_of_not_gt {a b : R} (h : ¬ b < a) : a ≤ b := by
  cases CompleteOrderedField.le_total a b with
  | inl hab => exact hab
  | inr hba =>
      by_cases hab : a ≤ b
      · exact hab
      · exact False.elim (h ((CompleteOrderedField.lt_iff_le_not_ge b a).mpr ⟨hba, hab⟩))

theorem lt_trichotomy (a b : R) : a < b ∨ a = b ∨ b < a := by
  by_cases hab : b ≤ a
  · by_cases hba : a ≤ b
    · exact Or.inr (Or.inl (CompleteOrderedField.le_antisymm a b hba hab))
    · exact Or.inr (Or.inr (lt_of_not_ge hba))
  · exact Or.inl (lt_of_not_ge hab)

theorem lt_of_lt_of_le {a b c : R} (hab : a < b) (hbc : b ≤ c) : a < c := by
  apply (CompleteOrderedField.lt_iff_le_not_ge a c).mpr
  refine ⟨CompleteOrderedField.le_trans a b c (le_of_lt hab) hbc, ?_⟩
  intro hca
  exact not_le_of_gt hab (CompleteOrderedField.le_trans b c a hbc hca)

theorem lt_of_le_of_lt {a b c : R} (hab : a ≤ b) (hbc : b < c) : a < c := by
  apply (CompleteOrderedField.lt_iff_le_not_ge a c).mpr
  refine ⟨CompleteOrderedField.le_trans a b c hab (le_of_lt hbc), ?_⟩
  intro hca
  exact not_le_of_gt hbc (CompleteOrderedField.le_trans c a b hca hab)

theorem lt_trans {a b c : R} (hab : a < b) (hbc : b < c) : a < c :=
  lt_of_lt_of_le hab (le_of_lt hbc)

instance : Trans (· < · : R → R → Prop) (· ≤ ·) (· < ·) where
  trans := lt_of_lt_of_le

instance : Trans (· ≤ · : R → R → Prop) (· < ·) (· < ·) where
  trans := lt_of_le_of_lt

instance : Trans (· < · : R → R → Prop) (· < ·) (· < ·) where
  trans := lt_trans

theorem lt_iff_le_and_ne {a b : R} : a < b ↔ a ≤ b ∧ a ≠ b := by
  constructor
  · intro h; exact ⟨le_of_lt h, ne_of_lt h⟩
  · rintro ⟨hle, hne⟩
    apply (CompleteOrderedField.lt_iff_le_not_ge a b).mpr
    refine ⟨hle, ?_⟩
    intro hge
    exact hne (CompleteOrderedField.le_antisymm a b hle hge)

theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [CompleteOrderedField.add_comm a c, CompleteOrderedField.add_comm b c]
  exact CompleteOrderedField.add_le_add_left a b h c

theorem add_le_add {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d :=
  CompleteOrderedField.le_trans (a + c) (b + c) (b + d)
    (add_le_add_right hab c) (CompleteOrderedField.add_le_add_left c d hcd b)

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  apply (CompleteOrderedField.lt_iff_le_not_ge (c + a) (c + b)).mpr
  refine ⟨CompleteOrderedField.add_le_add_left a b (le_of_lt h) c, ?_⟩
  intro hge
  have h1 := CompleteOrderedField.add_le_add_left (c + b) (c + a) hge (-c)
  rw [← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add,
      ← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add] at h1
  exact not_le_of_gt h h1

theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [CompleteOrderedField.add_comm a c, CompleteOrderedField.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add_of_lt_of_le {a b c d : R} (hab : a < b) (hcd : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right hab c) (CompleteOrderedField.add_le_add_left c d hcd b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (hab : a ≤ b) (hcd : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right hab c) (add_lt_add_left hcd b)

theorem add_lt_add {a b c d : R} (hab : a < b) (hcd : c < d) : a + c < b + d :=
  add_lt_add_of_lt_of_le hab (le_of_lt hcd)

theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a)
  rw [CompleteOrderedField.add_neg_cancel, ← CompleteOrderedField.sub_eq_add_neg] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [CompleteOrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right h (-a)
  rw [CompleteOrderedField.add_neg_cancel, ← CompleteOrderedField.sub_eq_add_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_right h a
  rw [CompleteOrderedField.zero_add, sub_add_cancel] at h1
  exact h1

theorem neg_nonneg_of_nonpos {a : R} (h : a ≤ 0) : 0 ≤ -a := by
  simpa [zero_sub] using sub_nonneg_of_le h

theorem neg_pos_of_neg {a : R} (h : a < 0) : 0 < -a := by
  have := sub_pos_of_lt h
  rwa [zero_sub] at this

theorem neg_neg_of_pos {a : R} (h : 0 < a) : -a < 0 := by
  have h1 := add_lt_add_right h (-a)
  rw [CompleteOrderedField.zero_add, CompleteOrderedField.add_neg_cancel] at h1
  exact h1

theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  apply le_of_sub_nonneg
  rw [CompleteOrderedField.sub_eq_add_neg, neg_neg, CompleteOrderedField.add_comm,
      ← CompleteOrderedField.sub_eq_add_neg]
  exact sub_nonneg_of_le h

theorem neg_lt_neg {a b : R} (h : a < b) : -b < -a := by
  apply lt_of_sub_pos
  rw [CompleteOrderedField.sub_eq_add_neg, neg_neg, CompleteOrderedField.add_comm,
      ← CompleteOrderedField.sub_eq_add_neg]
  exact sub_pos_of_lt h

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  by_cases ha0 : a = 0
  · rw [ha0, zero_mul]; exact CompleteOrderedField.le_refl 0
  · by_cases hb0 : b = 0
    · rw [hb0, mul_zero]; exact CompleteOrderedField.le_refl 0
    · exact le_of_lt (CompleteOrderedField.mul_pos a b
        (lt_iff_le_and_ne.mpr ⟨ha, Ne.symm ha0⟩)
        (lt_iff_le_and_ne.mpr ⟨hb, Ne.symm hb0⟩))

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply le_of_sub_nonneg
  rw [← mul_sub]
  exact mul_nonneg hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [CompleteOrderedField.mul_comm a c, CompleteOrderedField.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply lt_of_sub_pos
  rw [← mul_sub]
  exact CompleteOrderedField.mul_pos c (b - a) hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [CompleteOrderedField.mul_comm a c, CompleteOrderedField.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_nonneg {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    a * c ≤ b * d :=
  CompleteOrderedField.le_trans (a * c) (a * d) (b * d)
    (mul_le_mul_of_nonneg_left hcd ha) (mul_le_mul_of_nonneg_right hab hd)

theorem le_of_mul_le_mul_right {a b c : R} (h : a * c ≤ b * c) (hc : 0 < c) : a ≤ b := by
  apply le_of_not_gt
  intro hlt
  exact not_le_of_gt (mul_lt_mul_of_pos_right hlt hc) h

theorem lt_of_mul_lt_mul_right {a b c : R} (h : a * c < b * c) (hc : 0 < c) : a < b := by
  apply lt_of_not_ge
  intro hle
  exact not_lt_of_ge (mul_le_mul_of_nonneg_right hle (le_of_lt hc)) h

theorem inv_pos {a : R} (ha : 0 < a) : 0 < a⁻¹ := by
  apply lt_of_not_ge
  intro hle
  have h1 : a * a⁻¹ ≤ a * 0 := mul_le_mul_of_nonneg_left hle (le_of_lt ha)
  rw [mul_inv_cancel' (ne_of_gt ha), mul_zero] at h1
  exact not_le_of_gt (CompleteOrderedField.zero_lt_one (R := R)) h1

theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [CompleteOrderedField.div_eq_mul_inv]
  exact CompleteOrderedField.mul_pos a b⁻¹ ha (inv_pos hb)

theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [CompleteOrderedField.div_eq_mul_inv]
  exact mul_nonneg ha (le_of_lt (inv_pos hb))

theorem div_le_iff {a b c : R} (hb : 0 < b) : a / b ≤ c ↔ a ≤ c * b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [CompleteOrderedField.mul_assoc, mul_inv_cancel' (ne_of_gt hb),
        CompleteOrderedField.mul_one, ← CompleteOrderedField.div_eq_mul_inv] at h1
    exact h1

theorem le_div_iff {a b c : R} (hb : 0 < b) : c ≤ a / b ↔ c * b ≤ a := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hb)
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hb))
    rw [CompleteOrderedField.mul_assoc, mul_inv_cancel' (ne_of_gt hb),
        CompleteOrderedField.mul_one, ← CompleteOrderedField.div_eq_mul_inv] at h1
    exact h1

theorem div_lt_iff {a b c : R} (hb : 0 < b) : a / b < c ↔ a < c * b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [CompleteOrderedField.mul_assoc, mul_inv_cancel' (ne_of_gt hb),
        CompleteOrderedField.mul_one, ← CompleteOrderedField.div_eq_mul_inv] at h1
    exact h1

theorem lt_div_iff {a b c : R} (hb : 0 < b) : c < a / b ↔ c * b < a := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hb
    rwa [div_mul_cancel (ne_of_gt hb)] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hb)
    rw [CompleteOrderedField.mul_assoc, mul_inv_cancel' (ne_of_gt hb),
        CompleteOrderedField.mul_one, ← CompleteOrderedField.div_eq_mul_inv] at h1
    exact h1

/-! ### `maxR`, `minR`, `absR`, `natR`, `powR` -/

noncomputable def maxR (a b : R) : R := if a ≤ b then b else a
noncomputable def minR (a b : R) : R := if a ≤ b then a else b
noncomputable def absR (a : R) : R := if 0 ≤ a then a else -a

def natR : Nat → R
  | 0 => 0
  | n + 1 => natR n + 1

def powR (a : R) : Nat → R
  | 0 => 1
  | n + 1 => a * powR a n

theorem le_maxR_left (a b : R) : a ≤ maxR a b := by
  unfold maxR; split
  · assumption
  · exact CompleteOrderedField.le_refl a

theorem le_maxR_right (a b : R) : b ≤ maxR a b := by
  unfold maxR; split
  · exact CompleteOrderedField.le_refl b
  · next h => exact le_of_lt (lt_of_not_ge h)

theorem maxR_le {a b c : R} (ha : a ≤ c) (hb : b ≤ c) : maxR a b ≤ c := by
  unfold maxR; split
  · exact hb
  · exact ha

theorem maxR_le_iff (a b c : R) : maxR a b ≤ c ↔ a ≤ c ∧ b ≤ c :=
  ⟨fun h => ⟨CompleteOrderedField.le_trans a _ c (le_maxR_left a b) h,
             CompleteOrderedField.le_trans b _ c (le_maxR_right a b) h⟩,
   fun ⟨ha, hb⟩ => maxR_le ha hb⟩

theorem maxR_lt {a b c : R} (ha : a < c) (hb : b < c) : maxR a b < c := by
  unfold maxR; split
  · exact hb
  · exact ha

theorem maxR_lt_iff (a b c : R) : maxR a b < c ↔ a < c ∧ b < c :=
  ⟨fun h => ⟨lt_of_le_of_lt (le_maxR_left a b) h, lt_of_le_of_lt (le_maxR_right a b) h⟩,
   fun ⟨ha, hb⟩ => maxR_lt ha hb⟩

theorem maxR_comm (a b : R) : maxR a b = maxR b a :=
  CompleteOrderedField.le_antisymm _ _
    (maxR_le (le_maxR_right b a) (le_maxR_left b a))
    (maxR_le (le_maxR_right a b) (le_maxR_left a b))

theorem maxR_self (a : R) : maxR a a = a :=
  CompleteOrderedField.le_antisymm _ _
    (maxR_le (CompleteOrderedField.le_refl a) (CompleteOrderedField.le_refl a))
    (le_maxR_left a a)

theorem minR_le_left (a b : R) : minR a b ≤ a := by
  unfold minR; split
  · exact CompleteOrderedField.le_refl a
  · next h => exact le_of_lt (lt_of_not_ge h)

theorem minR_le_right (a b : R) : minR a b ≤ b := by
  unfold minR; split
  · assumption
  · exact CompleteOrderedField.le_refl b

theorem le_minR {a b c : R} (ha : c ≤ a) (hb : c ≤ b) : c ≤ minR a b := by
  unfold minR; split
  · exact ha
  · exact hb

theorem minR_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < minR a b := by
  unfold minR; split
  · exact ha
  · exact hb

theorem absR_nonneg (a : R) : 0 ≤ absR a := by
  unfold absR; split
  · assumption
  · next h => exact neg_nonneg_of_nonpos (le_of_lt (lt_of_not_ge h))

theorem absR_zero : absR (0 : R) = 0 := by
  unfold absR
  simp [CompleteOrderedField.le_refl (0 : R)]

theorem absR_neg (a : R) : absR (-a) = absR a := by
  unfold absR
  by_cases h : 0 ≤ a
  · by_cases h0 : a = 0
    · subst h0; simp [neg_zero]
    · have ha : 0 < a := lt_iff_le_and_ne.mpr ⟨h, Ne.symm h0⟩
      have hna : ¬ 0 ≤ -a := not_le_of_gt (neg_neg_of_pos ha)
      simp [h, hna, neg_neg]
  · have hna : 0 ≤ -a := neg_nonneg_of_nonpos (le_of_lt (lt_of_not_ge h))
    simp [h, hna]

theorem absR_sub_comm (a b : R) : absR (a - b) = absR (b - a) := by
  rw [← absR_neg (a - b), neg_sub]

theorem le_absR_self (a : R) : a ≤ absR a := by
  unfold absR; split
  · exact CompleteOrderedField.le_refl a
  · next h =>
      have hlt : a < 0 := lt_of_not_ge h
      exact CompleteOrderedField.le_trans a 0 (-a) (le_of_lt hlt) (neg_nonneg_of_nonpos (le_of_lt hlt))

theorem neg_le_absR_self (a : R) : -a ≤ absR a := by
  rw [← absR_neg a]
  exact le_absR_self (-a)

theorem absR_le_iff {a b : R} : absR a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, CompleteOrderedField.le_trans a (absR a) b (le_absR_self a) h⟩
    have h1 := CompleteOrderedField.le_trans (-a) (absR a) b (neg_le_absR_self a) h
    simpa [neg_neg] using neg_le_neg h1
  · rintro ⟨h1, h2⟩
    unfold absR; split
    · exact h2
    · simpa [neg_neg] using neg_le_neg h1

theorem absR_lt_iff {a b : R} : absR a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_absR_self a) h⟩
    have h1 := lt_of_le_of_lt (neg_le_absR_self a) h
    simpa [neg_neg] using neg_lt_neg h1
  · rintro ⟨h1, h2⟩
    unfold absR; split
    · exact h2
    · simpa [neg_neg] using neg_lt_neg h1

theorem absR_add_le (a b : R) : absR (a + b) ≤ absR a + absR b := by
  rw [absR_le_iff]
  refine ⟨?_, add_le_add (le_absR_self a) (le_absR_self b)⟩
  rw [neg_add]
  have ha : -absR a ≤ a := (absR_le_iff.mp (CompleteOrderedField.le_refl (absR a))).1
  have hb : -absR b ≤ b := (absR_le_iff.mp (CompleteOrderedField.le_refl (absR b))).1
  exact add_le_add ha hb

theorem absR_mul (a b : R) : absR (a * b) = absR a * absR b := by
  unfold absR
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := mul_nonneg ha hb
    simp [ha, hb, hab]
  · have hb_lt : b < 0 := lt_of_not_ge hb
    have hnb : 0 ≤ -b := neg_nonneg_of_nonpos (le_of_lt hb_lt)
    by_cases ha0 : a = 0
    · subst ha0; simp [zero_mul, CompleteOrderedField.le_refl (0 : R)]
    · have ha_pos : 0 < a := lt_iff_le_and_ne.mpr ⟨ha, Ne.symm ha0⟩
      have hab_neg : a * b < 0 := by
        have hpos := CompleteOrderedField.mul_pos a (-b) ha_pos (neg_pos_of_neg hb_lt)
        rw [mul_neg] at hpos
        have hlt := neg_lt_neg hpos
        rw [neg_neg, neg_zero] at hlt
        exact hlt
      have hnab : ¬ 0 ≤ a * b := not_le_of_gt hab_neg
      simp [ha, hb, hnab, mul_neg]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    by_cases hb0 : b = 0
    · subst hb0; simp [mul_zero, CompleteOrderedField.le_refl (0 : R)]
    · have hb_pos : 0 < b := lt_iff_le_and_ne.mpr ⟨hb, Ne.symm hb0⟩
      have hab_neg : a * b < 0 := by
        have hpos := CompleteOrderedField.mul_pos (-a) b (neg_pos_of_neg ha_lt) hb_pos
        rw [neg_mul] at hpos
        have hlt := neg_lt_neg hpos
        rw [neg_neg, neg_zero] at hlt
        exact hlt
      have hnab : ¬ 0 ≤ a * b := not_le_of_gt hab_neg
      simp [ha, hb, hnab, neg_mul]
  · have ha_lt : a < 0 := lt_of_not_ge ha
    have hb_lt : b < 0 := lt_of_not_ge hb
    have hab_pos : 0 ≤ a * b := by
      rw [← neg_mul_neg]
      exact mul_nonneg (neg_nonneg_of_nonpos (le_of_lt ha_lt)) (neg_nonneg_of_nonpos (le_of_lt hb_lt))
    simp [ha, hb, hab_pos, neg_mul_neg]

theorem absR_eq_zero_iff (a : R) : absR a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := absR_le_iff.mp (by rw [h]; exact CompleteOrderedField.le_refl (0 : R))
    rw [neg_zero] at h1
    exact CompleteOrderedField.le_antisymm a 0 h1.2 h1.1
  · intro h; subst h; exact absR_zero

theorem natR_pos {n : Nat} (hn : 0 < n) : (0 : R) < natR n := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp [natR, CompleteOrderedField.zero_add, CompleteOrderedField.zero_lt_one]
      · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
        have h1 : (0 : R) < natR k := ih hkpos
        have h2 : (0 : R) < 1 := CompleteOrderedField.zero_lt_one
        exact lt_trans h1 (by simpa [natR, CompleteOrderedField.add_zero] using add_lt_add_left h2 (natR k))

theorem natR_mono {m n : Nat} (h : m ≤ n) : (natR m : R) ≤ (natR n : R) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; exact CompleteOrderedField.le_refl (0 : R)
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact CompleteOrderedField.le_refl _
      · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne h hmk)
        have h1 := ih hle
        have h2 : (natR k : R) ≤ (natR k : R) + 1 := by
          simpa [CompleteOrderedField.add_zero] using
            CompleteOrderedField.add_le_add_left (0 : R) 1 (le_of_lt CompleteOrderedField.zero_lt_one) (natR k)
        exact CompleteOrderedField.le_trans _ _ _ h1 h2

theorem powR_pos {a : R} (ha : 0 < a) (n : Nat) : 0 < powR a n := by
  induction n with
  | zero => exact CompleteOrderedField.zero_lt_one
  | succ k ih => exact CompleteOrderedField.mul_pos a (powR a k) ha ih

theorem powR_nonneg {a : R} (ha : 0 ≤ a) (n : Nat) : 0 ≤ powR a n := by
  induction n with
  | zero => exact le_of_lt CompleteOrderedField.zero_lt_one
  | succ k ih => exact mul_nonneg ha ih

theorem powR_le_one {a : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (n : Nat) : powR a n ≤ 1 := by
  induction n with
  | zero => exact CompleteOrderedField.le_refl (1 : R)
  | succ k ih =>
      calc a * powR a k ≤ 1 * 1 := mul_le_mul_nonneg ha1 ih ha0 (le_of_lt CompleteOrderedField.zero_lt_one)
        _ = 1 := CompleteOrderedField.one_mul 1

theorem powR_antitone {a : R} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    powR a n ≤ powR a m := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
      subst hm; exact CompleteOrderedField.le_refl _
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; exact CompleteOrderedField.le_refl _
      · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
        have hstep : powR a (k + 1) ≤ powR a k := by
          change a * powR a k ≤ powR a k
          simpa [CompleteOrderedField.one_mul] using mul_le_mul_of_nonneg_right ha1 (powR_nonneg ha0 k)
        exact CompleteOrderedField.le_trans _ _ _ hstep (ih hle)

/-! ### Archimedean Property, `sInf`, Monotone Convergence, Bolzano–Weierstrass, Extreme Value Theorem -/

theorem archimedean (x : R) : ∃ n : Nat, x < natR n := by
  apply Classical.byContradiction; intro h
  have hle : ∀ n : Nat, natR n ≤ x := fun n => le_of_not_gt (fun hn => h ⟨n, hn⟩)
  let S : R → Prop := fun y => ∃ n : Nat, y = natR n
  have hne : ∃ y, S y := ⟨0, 0, rfl⟩
  have hbdd : ∃ M, ∀ y, S y → y ≤ M := ⟨x, by rintro y ⟨n, rfl⟩; exact hle n⟩
  let s := CompleteOrderedField.sSup S
  have hs1 : s - 1 < s := by
    have h0 := add_lt_add_left (neg_neg_of_pos (CompleteOrderedField.zero_lt_one (R := R))) s
    rwa [← CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_zero] at h0
  have hex : ∃ y, S y ∧ s - 1 < y := by
    apply Classical.byContradiction; intro hno
    have hle_s1 : ∀ y, S y → y ≤ s - 1 := fun y hy => le_of_not_gt (fun hygt => hno ⟨y, hy, hygt⟩)
    exact not_le_of_gt hs1 (CompleteOrderedField.sSup_le S hne (s - 1) hle_s1)
  rcases hex with ⟨y, ⟨n, rfl⟩, hlt⟩
  have hlt2 : s < natR (n + 1) := by
    have h_add := add_lt_add_right hlt 1
    rw [sub_add_cancel] at h_add
    exact h_add
  have hle2 : natR (n + 1) ≤ s := CompleteOrderedField.le_sSup S hbdd (natR (n + 1)) ⟨n + 1, rfl⟩
  exact not_le_of_gt hlt2 hle2

noncomputable def sInf (S : R → Prop) : R :=
  -CompleteOrderedField.sSup (fun y => S (-y))

theorem sInf_le {S : R → Prop} (hbdd : ∃ m : R, ∀ x : R, S x → m ≤ x) {x : R} (hx : S x) :
    sInf S ≤ x := by
  rcases hbdd with ⟨m, hm⟩
  have hbdd' : ∃ M, ∀ y, S (-y) → y ≤ M := ⟨-m, by
    intro y hy
    simpa [neg_neg] using neg_le_neg (hm (-y) hy)⟩
  have hle := CompleteOrderedField.le_sSup (fun y => S (-y)) hbdd' (-x) (by simpa [neg_neg] using hx)
  simpa [sInf, neg_neg] using neg_le_neg hle

theorem le_sInf {S : R → Prop} (hne : ∃ x : R, S x) {m : R} (hm : ∀ x : R, S x → m ≤ x) :
    m ≤ sInf S := by
  rcases hne with ⟨x, hx⟩
  have hne' : ∃ y, S (-y) := ⟨-x, by simpa [neg_neg] using hx⟩
  have hle := CompleteOrderedField.sSup_le (fun y => S (-y)) hne' (-m) (by
    intro y hy
    simpa [neg_neg] using neg_le_neg (hm (-y) hy))
  simpa [sInf, neg_neg] using neg_le_neg hle

theorem exists_lt_of_sInf_lt {S : R → Prop} (hbdd : ∃ m : R, ∀ x : R, S x → m ≤ x)
    (hne : ∃ x : R, S x) {b : R} (hb : sInf S < b) : ∃ x : R, S x ∧ x < b := by
  apply Classical.byContradiction; intro hno
  have hm : ∀ x, S x → b ≤ x := fun x hx => le_of_not_gt (fun hlt => hno ⟨x, hx, hlt⟩)
  exact not_le_of_gt hb (le_sInf hne hm)

theorem exists_gt_of_lt_sSup {S : R → Prop} (hne : ∃ x : R, S x)
    (hbdd : ∃ M : R, ∀ x : R, S x → x ≤ M) {a : R} (ha : a < CompleteOrderedField.sSup S) :
    ∃ x : R, S x ∧ a < x := by
  apply Classical.byContradiction; intro hno
  have hM : ∀ x, S x → x ≤ a := fun x hx => le_of_not_gt (fun hgt => hno ⟨x, hx, hgt⟩)
  exact not_le_of_gt ha (CompleteOrderedField.sSup_le S hne a hM)

def Tendsto (u : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → absR (u n - L) < ε

def Tendsto2 (u : Nat → R × R) (L : R × R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
    absR ((u n).1 - L.1) < ε ∧ absR ((u n).2 - L.2) < ε

theorem tendsto_unique {u : Nat → R} {L1 L2 : R} (h1 : Tendsto u L1) (h2 : Tendsto u L2) :
    L1 = L2 := by
  apply Classical.byContradiction; intro hne
  have hpos : 0 < absR (L1 - L2) := by
    apply lt_iff_le_and_ne.mpr
    refine ⟨absR_nonneg (L1 - L2), ?_⟩
    intro hz
    have := (absR_eq_zero_iff (L1 - L2)).mp hz.symm
    have hL : L1 = L2 := by
      have := congrArg (fun x => x + L2) this
      simpa [sub_add_cancel, CompleteOrderedField.zero_add] using this
    exact hne hL
  let eps := absR (L1 - L2) / natR 2
  have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
  have heps : 0 < eps := div_pos hpos h2pos
  rcases h1 eps heps with ⟨N1, hN1⟩
  rcases h2 eps heps with ⟨N2, hN2⟩
  let N := Nat.max N1 N2
  have hn1 := hN1 N (Nat.le_max_left N1 N2)
  have hn2 := hN2 N (Nat.le_max_right N1 N2)
  have htri : absR (L1 - L2) ≤ absR (L1 - u N) + absR (u N - L2) := by
    have heq : L1 - L2 = (L1 - u N) + (u N - L2) := by
      rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg,
          CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
          ← CompleteOrderedField.add_assoc (-u N) (u N) (-L2),
          neg_add_cancel, CompleteOrderedField.zero_add]
    rw [heq]
    exact absR_add_le _ _
  rw [absR_sub_comm L1 (u N)] at htri
  have hsum : absR (u N - L1) + absR (u N - L2) < eps + eps := add_lt_add hn1 hn2
  have heps2 : eps + eps = absR (L1 - L2) := by
    have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
    calc eps + eps = (1 : R) * eps + 1 * eps := by rw [CompleteOrderedField.one_mul]
      _ = ((1 : R) + 1) * eps := (right_distrib 1 1 eps).symm
      _ = (absR (L1 - L2) / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
      _ = absR (L1 - L2) := div_mul_cancel (ne_of_gt h2pos)
  rw [heps2] at hsum
  exact lt_irrefl (absR (L1 - L2)) (lt_of_le_of_lt htri hsum)

theorem tendsto_subseq {u : Nat → R} {L : R} (hu : Tendsto u L)
    (idx : Nat → Nat) (hmono : ∀ k, idx k < idx (k + 1)) :
    Tendsto (fun k => u (idx k)) L := by
  have hge : ∀ k, k ≤ idx k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.le_trans (Nat.succ_le_succ ih) (hmono k)
  intro ε hε
  rcases hu ε hε with ⟨N, hN⟩
  exact ⟨N, fun k hk => hN (idx k) (Nat.le_trans hk (hge k))⟩

theorem monotone_bdd_below_converges (u : Nat → R)
    (hanti : ∀ n, u (n + 1) ≤ u n) (B : R) (hbdd : ∀ n, B ≤ u n) :
    ∃ L : R, B ≤ L ∧ (∀ n, L ≤ u n) ∧ Tendsto u L := by
  have hanti_le : ∀ m n, m ≤ n → u n ≤ u m := by
    intro m n hmn
    induction n with
    | zero =>
        have hm : m = 0 := Nat.eq_zero_of_le_zero hmn
        subst hm; exact CompleteOrderedField.le_refl _
    | succ k ih =>
        by_cases hmk : m = k + 1
        · subst hmk; exact CompleteOrderedField.le_refl _
        · have hle : m ≤ k := Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne hmn hmk)
          exact CompleteOrderedField.le_trans _ _ _ (hanti k) (ih hle)
  let S : R → Prop := fun y => ∃ n : Nat, y = u n
  have hne : ∃ y, S y := ⟨u 0, 0, rfl⟩
  have hbddS : ∃ m, ∀ y, S y → m ≤ y := ⟨B, by rintro y ⟨n, rfl⟩; exact hbdd n⟩
  let L := sInf S
  have hBL : B ≤ L := le_sInf hne (by rintro y ⟨n, rfl⟩; exact hbdd n)
  have hLu : ∀ n, L ≤ u n := fun n => sInf_le hbddS ⟨n, rfl⟩
  refine ⟨L, hBL, hLu, ?_⟩
  intro ε hε
  have hLlt : L < L + ε := by
    simpa [CompleteOrderedField.add_zero] using add_lt_add_left hε L
  rcases exists_lt_of_sInf_lt hbddS hne hLlt with ⟨y, ⟨N, rfl⟩, hy⟩
  refine ⟨N, fun n hn => ?_⟩
  rw [absR_lt_iff]
  refine ⟨lt_of_lt_of_le (neg_neg_of_pos hε) (sub_nonneg_of_le (hLu n)), ?_⟩
  have hun : u n < L + ε := lt_of_le_of_lt (hanti_le N n hn) hy
  have h1 := add_lt_add_right hun (-L)
  rw [← CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_comm L ε,
      CompleteOrderedField.add_assoc, CompleteOrderedField.add_neg_cancel,
      CompleteOrderedField.add_zero] at h1
  exact h1

theorem bolzano_weierstrass_1d (u : Nat → R) (a b : R) (hab : ∀ n, a ≤ u n ∧ u n ≤ b) :
    ∃ L : R, a ≤ L ∧ L ≤ b ∧
      ∃ idx : Nat → Nat, (∀ k, idx k < idx (k + 1)) ∧ Tendsto (fun k => u (idx k)) L := by
  let S : R → Prop := fun x => x ≤ b ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ x ≤ u n
  have hSa : S a := ⟨CompleteOrderedField.le_trans a (u 0) b (hab 0).1 (hab 0).2,
                    fun N => ⟨N, Nat.le_refl N, (hab N).1⟩⟩
  have hne : ∃ x, S x := ⟨a, hSa⟩
  have hbdd : ∃ M, ∀ x, S x → x ≤ M := ⟨b, fun _ hx => hx.1⟩
  let L := CompleteOrderedField.sSup S
  have haL : a ≤ L := CompleteOrderedField.le_sSup S hbdd a hSa
  have hLb : L ≤ b := CompleteOrderedField.sSup_le S hne b (fun _ hx => hx.1)
  have h_upper : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → u n < L + ε := by
    intro ε hε
    have hLlt : L < L + ε := by
      simpa [CompleteOrderedField.add_zero] using add_lt_add_left hε L
    have hnot : ¬ S (L + ε) := fun hS => not_le_of_gt hLlt (CompleteOrderedField.le_sSup S hbdd (L + ε) hS)
    apply Classical.byContradiction; intro hno
    have hall : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ L + ε ≤ u n := by
      intro N
      apply Classical.byContradiction; intro hno2
      exact hno ⟨N, fun n hn => lt_of_not_ge (fun hge => hno2 ⟨n, hn, hge⟩)⟩
    have hleb : L + ε ≤ b := by
      rcases hall 0 with ⟨n, _, hn⟩
      exact CompleteOrderedField.le_trans _ _ _ hn (hab n).2
    exact hnot ⟨hleb, hall⟩
  have h_lower : ∀ ε : R, 0 < ε → ∀ M : Nat, ∃ n : Nat, M ≤ n ∧ L - ε < u n := by
    intro ε hε M
    have hltL : L - ε < L := by
      have h0 := add_lt_add_left (neg_neg_of_pos hε) L
      rwa [← CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_zero] at h0
    rcases exists_gt_of_lt_sSup hne hbdd hltL with ⟨x, hx, hxt⟩
    rcases hx.2 M with ⟨n, hMn, hxn⟩
    exact ⟨n, hMn, lt_of_lt_of_le hxt hxn⟩
  have step_choice : ∀ k M : Nat, ∃ n : Nat, M ≤ n ∧ absR (u n - L) < 1 / natR (k + 1) := by
    intro k M
    have heps : (0 : R) < 1 / natR (k + 1) := div_pos CompleteOrderedField.zero_lt_one (natR_pos (Nat.succ_pos k))
    rcases h_upper (1 / natR (k + 1)) heps with ⟨N1, hN1⟩
    rcases h_lower (1 / natR (k + 1)) heps (Nat.max M N1) with ⟨n, hn, hlow⟩
    refine ⟨n, Nat.le_trans (Nat.le_max_left M N1) hn, ?_⟩
    have hup := hN1 n (Nat.le_trans (Nat.le_max_right M N1) hn)
    rw [absR_lt_iff]
    refine ⟨?_, ?_⟩
    · have h1 := add_lt_add_right hlow (-L)
      have hlhs : (L - 1 / natR (k + 1)) + (-L) = -(1 / natR (k + 1)) := by
        rw [CompleteOrderedField.sub_eq_add_neg L (1 / natR (k + 1)),
            CompleteOrderedField.add_comm L,
            CompleteOrderedField.add_assoc,
            CompleteOrderedField.add_neg_cancel,
            CompleteOrderedField.add_zero]
      rw [hlhs, ← CompleteOrderedField.sub_eq_add_neg] at h1
      exact h1
    · have h1 := add_lt_add_right hup (-L)
      have hlhs : (L + 1 / natR (k + 1)) + (-L) = 1 / natR (k + 1) := by
        rw [CompleteOrderedField.add_comm L,
            CompleteOrderedField.add_assoc,
            CompleteOrderedField.add_neg_cancel,
            CompleteOrderedField.add_zero]
      rw [hlhs, ← CompleteOrderedField.sub_eq_add_neg] at h1
      exact h1
  let idx : Nat → Nat := Nat.rec
    (Classical.choose (step_choice 0 0))
    (fun k prev => Classical.choose (step_choice (k + 1) (prev + 1)))
  have hidx_spec : ∀ k, absR (u (idx k) - L) < 1 / natR (k + 1) := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec (step_choice 0 0)).2
    | succ k => exact (Classical.choose_spec (step_choice (k + 1) (idx k + 1))).2
  have hidx_mono : ∀ k, idx k < idx (k + 1) := fun k =>
    (Classical.choose_spec (step_choice (k + 1) (idx k + 1))).1
  refine ⟨L, haL, hLb, idx, hidx_mono, ?_⟩
  intro ε hε
  rcases archimedean (1 / ε) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have h1 : 1 / natR (k + 1) < ε := by
    have hkpos : (0 : R) < natR (k + 1) := natR_pos (Nat.succ_pos k)
    rw [div_lt_iff hkpos, CompleteOrderedField.mul_comm ε (natR (k + 1)), ← div_lt_iff hε]
    have hNle : (natR N : R) ≤ natR (k + 1) := natR_mono (Nat.le_trans hk (Nat.le_succ k))
    exact lt_of_lt_of_le hN hNle
  exact lt_trans (hidx_spec k) h1

theorem bolzano_weierstrass_2d (u : Nat → R × R) (a1 b1 a2 b2 : R)
    (h1 : ∀ n, a1 ≤ (u n).1 ∧ (u n).1 ≤ b1)
    (h2 : ∀ n, a2 ≤ (u n).2 ∧ (u n).2 ≤ b2) :
    ∃ L : R × R, a1 ≤ L.1 ∧ L.1 ≤ b1 ∧ a2 ≤ L.2 ∧ L.2 ≤ b2 ∧
      ∃ idx : Nat → Nat, (∀ k, idx k < idx (k + 1)) ∧ Tendsto2 (fun k => u (idx k)) L := by
  rcases bolzano_weierstrass_1d (fun n => (u n).1) a1 b1 h1 with ⟨L1, ha1, hb1, idx1, hm1, ht1⟩
  rcases bolzano_weierstrass_1d (fun k => (u (idx1 k)).2) a2 b2 (fun k => h2 (idx1 k)) with
    ⟨L2, ha2, hb2, idx2, hm2, ht2⟩
  have ht1' : Tendsto (fun m => (u (idx1 (idx2 m))).1) L1 := tendsto_subseq ht1 idx2 hm2
  refine ⟨(L1, L2), ha1, hb1, ha2, hb2, fun m => idx1 (idx2 m), ?_, ?_⟩
  · intro m
    have hlt1 : idx2 m < idx2 (m + 1) := hm2 m
    have mono1 : ∀ i j, i < j → idx1 i < idx1 j := by
      intro i j hij
      induction hij with
      | refl => exact hm1 i
      | step _ ih => exact Nat.lt_trans ih (hm1 _)
    exact mono1 _ _ hlt1
  · intro ε hε
    rcases ht1' ε hε with ⟨N1, hN1⟩
    rcases ht2 ε hε with ⟨N2, hN2⟩
    exact ⟨Nat.max N1 N2, fun m hm => ⟨hN1 m (Nat.le_trans (Nat.le_max_left N1 N2) hm),
                                        hN2 m (Nat.le_trans (Nat.le_max_right N1 N2) hm)⟩⟩

def ContinuousAt2 (φ : R × R → R) (X0 : R × R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ X : R × R, absR (X.1 - X0.1) < δ → absR (X.2 - X0.2) < δ → absR (φ X - φ X0) < ε

theorem extreme_value_2d (K : R × R → Prop) (a1 b1 a2 b2 : R)
    (hne : ∃ X, K X)
    (hbdd1 : ∀ X, K X → a1 ≤ X.1 ∧ X.1 ≤ b1)
    (hbdd2 : ∀ X, K X → a2 ≤ X.2 ∧ X.2 ≤ b2)
    (hclosed : ∀ seq : Nat → R × R, ∀ L : R × R, (∀ n, K (seq n)) → Tendsto2 seq L → K L)
    (φ : R × R → R) (hcont : ∀ X, K X → ContinuousAt2 φ X)
    (B_lo : R) (hblo : ∀ X, K X → B_lo ≤ φ X) :
    ∃ Xstar : R × R, K Xstar ∧ ∀ X : R × R, K X → φ Xstar ≤ φ X := by
  let S : R → Prop := fun y => ∃ X, K X ∧ φ X = y
  rcases hne with ⟨X0, hX0⟩
  have hSne : ∃ y, S y := ⟨φ X0, X0, hX0, rfl⟩
  have hSbdd : ∃ m, ∀ y, S y → m ≤ y := ⟨B_lo, by rintro y ⟨X, hKX, rfl⟩; exact hblo X hKX⟩
  let m := sInf S
  have hm_le : ∀ X, K X → m ≤ φ X := fun X hKX => sInf_le hSbdd ⟨X, hKX, rfl⟩
  have hex_k : ∀ k : Nat, ∃ X : R × R, K X ∧ φ X < m + 1 / natR (k + 1) := by
    intro k
    have heps : (0 : R) < 1 / natR (k + 1) := div_pos CompleteOrderedField.zero_lt_one (natR_pos (Nat.succ_pos k))
    have hlt : m < m + 1 / natR (k + 1) := by
      simpa [CompleteOrderedField.add_zero] using add_lt_add_left heps m
    rcases exists_lt_of_sInf_lt hSbdd hSne hlt with ⟨y, ⟨X, hKX, rfl⟩, hy⟩
    exact ⟨X, hKX, hy⟩
  let seq : Nat → R × R := fun k => Classical.choose (hex_k k)
  have hseqK : ∀ k, K (seq k) := fun k => (Classical.choose_spec (hex_k k)).1
  have hseq_lt : ∀ k, φ (seq k) < m + 1 / natR (k + 1) := fun k => (Classical.choose_spec (hex_k k)).2
  rcases bolzano_weierstrass_2d seq a1 b1 a2 b2 (fun k => hbdd1 _ (hseqK k)) (fun k => hbdd2 _ (hseqK k)) with
    ⟨Xstar, _, _, _, _, idx, hidx_mono, ht⟩
  have hKXstar : K Xstar := hclosed (fun k => seq (idx k)) Xstar (fun k => hseqK (idx k)) ht
  have hm_eq : φ Xstar = m := by
    apply CompleteOrderedField.le_antisymm _ _
    · apply le_of_not_gt
      intro hgt
      let eps := (φ Xstar - m) / natR 2
      have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
      have heps : 0 < eps := div_pos (sub_pos_of_lt hgt) h2pos
      rcases hcont Xstar hKXstar eps heps with ⟨δ, hδ, hcontδ⟩
      rcases ht δ hδ with ⟨N1, hN1⟩
      rcases archimedean (1 / eps) with ⟨N2, hN2⟩
      let k := Nat.max N1 N2
      have hidx_ge : k ≤ idx k := by
        clear hN1 ht hcontδ hseqK hseq_lt hKXstar
        induction k with
        | zero => exact Nat.zero_le _
        | succ j ih => exact Nat.le_trans (Nat.succ_le_succ ih) (hidx_mono j)
      have hXY := hN1 k (Nat.le_max_left N1 N2)
      have hphi := hcontδ (seq (idx k)) hXY.1 hXY.2
      have h1 : 1 / natR (idx k + 1) < eps := by
        have hkpos : (0 : R) < natR (idx k + 1) := natR_pos (Nat.succ_pos _)
        rw [div_lt_iff hkpos, CompleteOrderedField.mul_comm eps (natR (idx k + 1)), ← div_lt_iff heps]
        have hNle : (natR N2 : R) ≤ natR (idx k + 1) :=
          natR_mono (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_trans hidx_ge (Nat.le_succ _)))
        exact lt_of_lt_of_le hN2 hNle
      have hlow : φ Xstar - eps < φ (seq (idx k)) := by
        have hlt := (absR_lt_iff.mp hphi).1
        have h2 := add_lt_add_right hlt (φ Xstar)
        rw [sub_add_cancel, CompleteOrderedField.add_comm (-eps), ← CompleteOrderedField.sub_eq_add_neg] at h2
        exact h2
      have hhigh : φ (seq (idx k)) < m + eps := lt_trans (hseq_lt (idx k)) (add_lt_add_left h1 m)
      have hcomb : φ Xstar - eps < m + eps := lt_trans hlow hhigh
      have hdiff : φ Xstar - m < eps + eps := by
        have h2 := add_lt_add_right hcomb (eps - m)
        have lhs_eq : (φ Xstar - eps) + (eps - m) = φ Xstar - m := by
          rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg,
              CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
              ← CompleteOrderedField.add_assoc (-eps) eps (-m), neg_add_cancel,
              CompleteOrderedField.zero_add]
        have rhs_eq : (m + eps) + (eps - m) = eps + eps := by
          rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_comm m eps,
              CompleteOrderedField.add_assoc, ← CompleteOrderedField.add_assoc m eps (-m),
              CompleteOrderedField.add_comm m eps, CompleteOrderedField.add_assoc,
              CompleteOrderedField.add_neg_cancel, CompleteOrderedField.add_zero]
        rwa [lhs_eq, rhs_eq] at h2
      have heps2 : eps + eps = φ Xstar - m := by
        have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
        calc eps + eps = (1 : R) * eps + 1 * eps := by rw [CompleteOrderedField.one_mul]
          _ = ((1 : R) + 1) * eps := (right_distrib 1 1 eps).symm
          _ = ((φ Xstar - m) / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
          _ = φ Xstar - m := div_mul_cancel (ne_of_gt h2pos)
      rw [heps2] at hdiff
      exact lt_irrefl _ hdiff
    · exact hm_le Xstar hKXstar
  exact ⟨Xstar, hKXstar, fun X hKX => by rw [hm_eq]; exact hm_le X hKX⟩

theorem tendsto_le_of_le {u : Nat → R} {L B : R} (hu : Tendsto u L) (hle : ∀ n, B ≤ u n) : B ≤ L := by
  apply le_of_not_gt
  intro hlt
  rcases hu (B - L) (sub_pos_of_lt hlt) with ⟨N, hN⟩
  have h1 := (absR_lt_iff.mp (hN N (Nat.le_refl N))).2
  have h2 := add_lt_add_right h1 L
  rw [sub_add_cancel, sub_add_cancel] at h2
  exact not_le_of_gt h2 (hle N)

theorem tendsto_ge_of_le {u : Nat → R} {L B : R} (hu : Tendsto u L) (hle : ∀ n, u n ≤ B) : L ≤ B := by
  apply le_of_not_gt
  intro hlt
  rcases hu (L - B) (sub_pos_of_lt hlt) with ⟨N, hN⟩
  have h1 := (absR_lt_iff.mp (hN N (Nat.le_refl N))).1
  have h2 := add_lt_add_right h1 L
  rw [sub_add_cancel, neg_sub, CompleteOrderedField.sub_eq_add_neg,
      CompleteOrderedField.add_assoc, CompleteOrderedField.add_comm (-L) L,
      CompleteOrderedField.add_neg_cancel, CompleteOrderedField.add_zero] at h2
  exact not_le_of_gt h2 (hle N)

end FieldLemmas

/-! ## Section 2: Model Definitions, Contest Competition Hypotheses, `Lambda`, and Continuity -/

section Model

variable {R : Type} [CompleteOrderedField R]

open Classical

def PosPair (X : R × R) : Prop := (0 : R) < X.1 ∧ 0 < X.2
def NonnegPair (X : R × R) : Prop := (0 : R) ≤ X.1 ∧ 0 ≤ X.2

def ContinuousOnPos (f : R → R) : Prop :=
  ∀ x : R, 0 < x → ∀ ε : R, 0 < ε → ∃ δ : R, 0 < δ ∧
    ∀ y : R, 0 < y → absR (y - x) < δ → absR (f y - f x) < ε

structure StrictContest (f : R → R) (b M : R) : Prop where
  b_gt_one : (1 : R) < b
  M_pos : (0 : R) < M
  f_pos : ∀ x : R, (0 : R) ≤ x → (0 : R) < f x
  f_zero : f 0 = b
  f_strict_dec : ∀ x y : R, (0 : R) ≤ x → x < y → f y < f x
  xf_strict_inc : ∀ x y : R, (0 : R) < x → x < y → x * f x < y * f y
  xf_bounded : ∀ x : R, (0 : R) ≤ x → x * f x ≤ M
  f_cont : ContinuousOnPos f

theorem StrictContest.f_antitone {f : R → R} {b M : R} (hf : StrictContest f b M)
    {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : f y ≤ f x := by
  by_cases heq : x = y
  · subst heq; exact CompleteOrderedField.le_refl _
  · exact le_of_lt (hf.f_strict_dec x y hx (lt_iff_le_and_ne.mpr ⟨hxy, heq⟩))

theorem StrictContest.xf_mono {f : R → R} {b M : R} (hf : StrictContest f b M)
    {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) : x * f x ≤ y * f y := by
  by_cases heq : x = y
  · subst heq; exact CompleteOrderedField.le_refl _
  · by_cases hx0 : x = 0
    · subst hx0; rw [zero_mul]
      have hy : 0 < y := lt_iff_le_and_ne.mpr ⟨hxy, heq⟩
      exact le_of_lt (CompleteOrderedField.mul_pos y (f y) hy (hf.f_pos y hxy))
    · have hxpos : 0 < x := lt_iff_le_and_ne.mpr ⟨hx, Ne.symm hx0⟩
      exact le_of_lt (hf.xf_strict_inc x y hxpos (lt_iff_le_and_ne.mpr ⟨hxy, heq⟩))

structure PeriodicStocking (h : Nat → R) (p : Nat) : Prop where
  p_pos : 0 < p
  h_nonneg : ∀ n : Nat, (0 : R) ≤ h n
  h_periodic : ∀ n : Nat, h (n + p) = h n
  h_nontrivial : ∃ j0 : Nat, j0 < p ∧ (0 : R) < h j0

def step (f : R → R) (c : R) (X : R × R) : R × R :=
  (X.2, X.2 * f X.1 + c)

def orbit (f : R → R) (h : Nat → R) (X0 : R × R) : Nat → R × R
  | 0 => X0
  | n + 1 => step f (h n) (orbit f h X0 n)

def Phi (f : R → R) (h : Nat → R) (p : Nat) (X : R × R) : R × R :=
  orbit f h X p

def Psi (f : R → R) (h : Nat → R) (p : Nat) (X : R × R) : R × R :=
  orbit f h X (3 * p)

theorem orbit_add (f : R → R) (h : Nat → R) (X0 : R × R) (m n : Nat) :
    orbit f h X0 (m + n) = orbit f (fun k => h (m + k)) (orbit f h X0 m) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      show step f (h (m + k)) (orbit f h X0 (m + k)) =
           step f (h (m + k)) (orbit f (fun k => h (m + k)) (orbit f h X0 m) k)
      rw [ih]

theorem orbit_periodic_shift {f : R → R} {h : Nat → R} {p : Nat}
    (hh : PeriodicStocking h p) (X0 : R × R) (m n : Nat) :
    orbit f h X0 (m * p + n) = orbit f h (orbit f h X0 (m * p)) n := by
  rw [orbit_add]
  congr 1
  funext k
  clear X0
  induction m with
  | zero => simp [Nat.zero_mul]
  | succ m ihm =>
      have heq : (m + 1) * p + k = (m * p + k) + p := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      rw [heq, hh.h_periodic, ihm]

theorem orbit_periodic_fixed {f : R → R} {h : Nat → R} {p : Nat}
    (hh : PeriodicStocking h p) {X : R × R} (hX : Phi f h p X = X) (m : Nat) :
    orbit f h X (m * p) = X := by
  induction m with
  | zero => simp [Nat.zero_mul, orbit]
  | succ m ihm =>
      have heq : (m + 1) * p = m * p + p := by rw [Nat.add_mul, Nat.one_mul]
      rw [heq, orbit_periodic_shift hh X m p, ihm]
      exact hX

theorem Psi_eq_Phi3 {f : R → R} {h : Nat → R} {p : Nat}
    (hh : PeriodicStocking h p) (X : R × R) :
    Psi f h p X = Phi f h p (Phi f h p (Phi f h p X)) := by
  unfold Psi Phi
  have h3 : 3 * p = 2 * p + p := by omega
  have h2 : 2 * p = 1 * p + p := by omega
  have h1 : 1 * p = p := by omega
  rw [h3, orbit_periodic_shift hh X 2 p, h2, orbit_periodic_shift hh X 1 p, h1]

theorem Psi_Phi_comm {f : R → R} {h : Nat → R} {p : Nat}
    (hh : PeriodicStocking h p) (X : R × R) :
    Psi f h p (Phi f h p X) = Phi f h p (Psi f h p X) := by
  rw [Psi_eq_Phi3 hh, Psi_eq_Phi3 hh]

noncomputable def Lambda (X Y : R × R) : R :=
  maxR (maxR (maxR (X.1 / Y.1) (Y.1 / X.1)) (maxR (X.2 / Y.2) (Y.2 / X.2)))
       (maxR ((X.2 * Y.1) / (Y.2 * X.1)) ((Y.2 * X.1) / (X.2 * Y.1)))

theorem Lambda_symm (X Y : R × R) : Lambda X Y = Lambda Y X := by
  unfold Lambda
  rw [maxR_comm (X.1 / Y.1) (Y.1 / X.1),
      maxR_comm (X.2 / Y.2) (Y.2 / X.2),
      maxR_comm ((X.2 * Y.1) / (Y.2 * X.1)) ((Y.2 * X.1) / (X.2 * Y.1)),
      maxR_comm (maxR (Y.1 / X.1) (X.1 / Y.1)) (maxR (Y.2 / X.2) (X.2 / Y.2))]

theorem Lambda_self {X : R × R} (hX : PosPair X) : Lambda X X = 1 := by
  unfold Lambda
  have h1 : X.1 ≠ 0 := ne_of_gt hX.1
  have h2 : X.2 ≠ 0 := ne_of_gt hX.2
  have h12 : X.2 * X.1 ≠ 0 := ne_of_gt (CompleteOrderedField.mul_pos X.2 X.1 hX.2 hX.1)
  rw [div_self h1, div_self h2, div_self h12]
  simp only [maxR_self]

theorem Lambda_ge_one {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) : (1 : R) ≤ Lambda X Y := by
  have h1 : 1 ≤ maxR (X.1 / Y.1) (Y.1 / X.1) := by
    apply le_of_not_gt
    intro hlt
    rw [maxR_lt_iff] at hlt
    have hb : 0 < Y.1 / X.1 := div_pos hY.1 hX.1
    have hmul : (X.1 / Y.1) * (Y.1 / X.1) < 1 * 1 :=
      lt_trans (mul_lt_mul_of_pos_right hlt.1 hb) (mul_lt_mul_of_pos_left hlt.2 CompleteOrderedField.zero_lt_one)
    rw [CompleteOrderedField.one_mul, div_mul_div (ne_of_gt hY.1) (ne_of_gt hX.1),
        CompleteOrderedField.mul_comm Y.1 X.1, div_self (ne_of_gt (CompleteOrderedField.mul_pos X.1 Y.1 hX.1 hY.1))] at hmul
    exact lt_irrefl 1 hmul
  unfold Lambda
  have h2 := CompleteOrderedField.le_trans 1 _ _ h1 (le_maxR_left _ (maxR (X.2 / Y.2) (Y.2 / X.2)))
  exact CompleteOrderedField.le_trans 1 _ _ h2 (le_maxR_left _ (maxR ((X.2 * Y.1) / (Y.2 * X.1)) ((Y.2 * X.1) / (X.2 * Y.1))))

theorem Lambda_le_iff {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (lam : R) :
    Lambda X Y ≤ lam ↔
      X.1 ≤ lam * Y.1 ∧ Y.1 ≤ lam * X.1 ∧
      X.2 ≤ lam * Y.2 ∧ Y.2 ≤ lam * X.2 ∧
      X.2 * Y.1 ≤ lam * (Y.2 * X.1) ∧ Y.2 * X.1 ≤ lam * (X.2 * Y.1) := by
  unfold Lambda
  rw [maxR_le_iff, maxR_le_iff, maxR_le_iff, maxR_le_iff, maxR_le_iff]
  rw [div_le_iff hY.1, div_le_iff hX.1, div_le_iff hY.2, div_le_iff hX.2,
      div_le_iff (CompleteOrderedField.mul_pos _ _ hY.2 hX.1),
      div_le_iff (CompleteOrderedField.mul_pos _ _ hX.2 hY.1)]
  constructor
  · intro h
    rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩

theorem Lambda_lt_iff {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (lam : R) :
    Lambda X Y < lam ↔
      X.1 < lam * Y.1 ∧ Y.1 < lam * X.1 ∧
      X.2 < lam * Y.2 ∧ Y.2 < lam * X.2 ∧
      X.2 * Y.1 < lam * (Y.2 * X.1) ∧ Y.2 * X.1 < lam * (X.2 * Y.1) := by
  unfold Lambda
  rw [maxR_lt_iff, maxR_lt_iff, maxR_lt_iff, maxR_lt_iff, maxR_lt_iff]
  rw [div_lt_iff hY.1, div_lt_iff hX.1, div_lt_iff hY.2, div_lt_iff hX.2,
      div_lt_iff (CompleteOrderedField.mul_pos _ _ hY.2 hX.1),
      div_lt_iff (CompleteOrderedField.mul_pos _ _ hX.2 hY.1)]
  constructor
  · intro h
    rcases h with ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩
    exact ⟨h1, h2, h3, h4, h5, h6⟩
  · intro h
    rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, ⟨h5, h6⟩⟩

theorem Lambda_eq_one_iff {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) :
    Lambda X Y = 1 ↔ X = Y := by
  constructor
  · intro h
    have hle := (Lambda_le_iff hX hY 1).mp (by rw [h]; exact CompleteOrderedField.le_refl (1 : R))
    rw [CompleteOrderedField.one_mul, CompleteOrderedField.one_mul,
        CompleteOrderedField.one_mul, CompleteOrderedField.one_mul] at hle
    exact Prod.ext (CompleteOrderedField.le_antisymm _ _ hle.1 hle.2.1)
                   (CompleteOrderedField.le_antisymm _ _ hle.2.2.1 hle.2.2.2.1)
  · intro h; subst h; exact Lambda_self hX

theorem Lambda_gt_one_of_ne {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (hne : X ≠ Y) :
    (1 : R) < Lambda X Y := by
  apply lt_iff_le_and_ne.mpr
  refine ⟨Lambda_ge_one hX hY, ?_⟩
  intro heq
  exact hne ((Lambda_eq_one_iff hX hY).mp heq.symm)

theorem Lambda_box {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) {lam : R}
    (hlam : Lambda X Y ≤ lam) :
    Y.1 / lam ≤ X.1 ∧ X.1 ≤ lam * Y.1 ∧ Y.2 / lam ≤ X.2 ∧ X.2 ≤ lam * Y.2 := by
  have h1 : 1 ≤ lam := CompleteOrderedField.le_trans 1 (Lambda X Y) lam (Lambda_ge_one hX hY) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le CompleteOrderedField.zero_lt_one h1
  have hle := (Lambda_le_iff hX hY lam).mp hlam
  refine ⟨(div_le_iff hlam_pos).mpr (by rw [CompleteOrderedField.mul_comm]; exact hle.2.1),
          hle.1,
          (div_le_iff hlam_pos).mpr (by rw [CompleteOrderedField.mul_comm]; exact hle.2.2.2.1),
          hle.2.2.1⟩

theorem Lambda_close_implies_abs_close {X Y : R × R} (hX : PosPair X) (hY : PosPair Y)
    {ε : R} (hε : 0 < ε) {lam : R} (hlam : Lambda X Y ≤ lam)
    (h1 : (lam - 1) * Y.1 < ε) (h2 : (lam - 1) * Y.2 < ε) :
    absR (X.1 - Y.1) < ε ∧ absR (X.2 - Y.2) < ε := by
  have hlam_ge1 : 1 ≤ lam := CompleteOrderedField.le_trans 1 (Lambda X Y) lam (Lambda_ge_one hX hY) hlam
  have hlam_pos : 0 < lam := lt_of_lt_of_le CompleteOrderedField.zero_lt_one hlam_ge1
  have hbox := Lambda_box hX hY hlam
  have bound_coord : ∀ x y : R, 0 < y → y / lam ≤ x → x ≤ lam * y → (lam - 1) * y < ε → absR (x - y) < ε := by
    intro x y hypos hlo hhi he
    have hhi' : x - y ≤ (lam - 1) * y := by
      have := add_le_add_right hhi (-y)
      rwa [← CompleteOrderedField.sub_eq_add_neg,
           show lam * y + -y = (lam - 1) * y by
             rw [sub_mul, CompleteOrderedField.one_mul, CompleteOrderedField.sub_eq_add_neg]] at this
    have hlo' : -((lam - 1) * y) ≤ x - y := by
      have hsub1 : (lam - 1) * (y / lam) ≤ (lam - 1) * y := by
        apply mul_le_mul_of_nonneg_left _ (sub_nonneg_of_le hlam_ge1)
        exact (div_le_iff hlam_pos).mpr (CompleteOrderedField.le_trans y (1 * y) (y * lam)
          (by rw [CompleteOrderedField.one_mul]; exact CompleteOrderedField.le_refl y)
          (by rw [CompleteOrderedField.mul_comm y lam]; exact mul_le_mul_of_nonneg_right hlam_ge1 (le_of_lt hypos)))
      have h_eq : y - y / lam = (lam - 1) * (y / lam) := by
        rw [sub_mul, CompleteOrderedField.one_mul, CompleteOrderedField.mul_comm lam (y / lam),
            div_mul_cancel (ne_of_gt hlam_pos)]
      have h_le1 : y - y / lam ≤ (lam - 1) * y := by rw [h_eq]; exact hsub1
      have h_le2 : y - x ≤ y - y / lam := by
        rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg]
        exact CompleteOrderedField.add_le_add_left _ _ (neg_le_neg hlo) y
      have h_le3 : y - x ≤ (lam - 1) * y := CompleteOrderedField.le_trans _ _ _ h_le2 h_le1
      have h_neg := neg_le_neg h_le3
      rwa [neg_sub] at h_neg
    rw [absR_lt_iff]
    exact ⟨lt_of_lt_of_le (neg_lt_neg he) hlo', lt_of_le_of_lt hhi' he⟩
  exact ⟨bound_coord X.1 Y.1 hY.1 hbox.1 hbox.2.1 h1,
         bound_coord X.2 Y.2 hY.2 hbox.2.2.1 hbox.2.2.2 h2⟩

/-! ### Continuity Combinators for `step`, `orbit`, `Psi`, and `Lambda` -/

theorem continuousAt2_const (c : R) (X0 : R × R) : ContinuousAt2 (fun _ => c) X0 := by
  intro ε hε
  exact ⟨1, CompleteOrderedField.zero_lt_one, fun _ _ _ => by rwa [sub_self, absR_zero]⟩

theorem continuousAt2_fst (X0 : R × R) : ContinuousAt2 Prod.fst X0 := by
  intro ε hε; exact ⟨ε, hε, fun _ h1 _ => h1⟩

theorem continuousAt2_snd (X0 : R × R) : ContinuousAt2 Prod.snd X0 := by
  intro ε hε; exact ⟨ε, hε, fun _ _ h2 => h2⟩

theorem continuousAt2_add {g1 g2 : R × R → R} {X0 : R × R}
    (h1 : ContinuousAt2 g1 X0) (h2 : ContinuousAt2 g2 X0) :
    ContinuousAt2 (fun X => g1 X + g2 X) X0 := by
  intro ε hε
  have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
  let eps := ε / natR 2
  have heps : 0 < eps := div_pos hε h2pos
  rcases h1 eps heps with ⟨d1, hd1, hg1⟩
  rcases h2 eps heps with ⟨d2, hd2, hg2⟩
  refine ⟨minR d1 d2, minR_pos hd1 hd2, fun X hX1 hX2 => ?_⟩
  have ha := hg1 X (lt_of_lt_of_le hX1 (minR_le_left d1 d2)) (lt_of_lt_of_le hX2 (minR_le_left d1 d2))
  have hb := hg2 X (lt_of_lt_of_le hX1 (minR_le_right d1 d2)) (lt_of_lt_of_le hX2 (minR_le_right d1 d2))
  have heq : (g1 X + g2 X) - (g1 X0 + g2 X0) = (g1 X - g1 X0) + (g2 X - g2 X0) := by
    rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg,
        CompleteOrderedField.sub_eq_add_neg, neg_add, CompleteOrderedField.add_assoc,
        CompleteOrderedField.add_comm (g2 X) (-g1 X0 + -g2 X0),
        CompleteOrderedField.add_assoc (-g1 X0) (-g2 X0) (g2 X),
        CompleteOrderedField.add_comm (-g2 X0) (g2 X),
        ← CompleteOrderedField.add_assoc (g1 X) (-g1 X0) (g2 X + -g2 X0)]
  have hle : absR ((g1 X + g2 X) - (g1 X0 + g2 X0)) ≤ absR (g1 X - g1 X0) + absR (g2 X - g2 X0) := by
    rw [heq]; exact absR_add_le _ _
  have heps2 : eps + eps = ε := by
    have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
    calc eps + eps = (1 : R) * eps + 1 * eps := by rw [CompleteOrderedField.one_mul]
      _ = ((1 : R) + 1) * eps := (right_distrib 1 1 eps).symm
      _ = (ε / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
      _ = ε := div_mul_cancel (ne_of_gt h2pos)
  exact lt_of_le_of_lt hle (by rw [← heps2]; exact add_lt_add ha hb)

theorem continuousAt2_maxR {g1 g2 : R × R → R} {X0 : R × R}
    (h1 : ContinuousAt2 g1 X0) (h2 : ContinuousAt2 g2 X0) :
    ContinuousAt2 (fun X => maxR (g1 X) (g2 X)) X0 := by
  intro ε hε
  rcases h1 ε hε with ⟨d1, hd1, hg1⟩
  rcases h2 ε hε with ⟨d2, hd2, hg2⟩
  refine ⟨minR d1 d2, minR_pos hd1 hd2, fun X hX1 hX2 => ?_⟩
  have ha := hg1 X (lt_of_lt_of_le hX1 (minR_le_left d1 d2)) (lt_of_lt_of_le hX2 (minR_le_left d1 d2))
  have hb := hg2 X (lt_of_lt_of_le hX1 (minR_le_right d1 d2)) (lt_of_lt_of_le hX2 (minR_le_right d1 d2))
  have ha_lt := absR_lt_iff.mp ha
  have hb_lt := absR_lt_iff.mp hb
  rw [absR_lt_iff]
  constructor
  · have hl1 : maxR (g1 X0) (g2 X0) - ε < g1 X ∨ maxR (g1 X0) (g2 X0) - ε < g2 X := by
      unfold maxR; split
      · right
        have hsub := add_lt_add_right hb_lt.1 (g2 X0)
        rw [sub_add_cancel, CompleteOrderedField.add_comm (-ε), ← CompleteOrderedField.sub_eq_add_neg] at hsub
        exact hsub
      · left
        have hsub := add_lt_add_right ha_lt.1 (g1 X0)
        rw [sub_add_cancel, CompleteOrderedField.add_comm (-ε), ← CompleteOrderedField.sub_eq_add_neg] at hsub
        exact hsub
    have hlt_max : maxR (g1 X0) (g2 X0) - ε < maxR (g1 X) (g2 X) := by
      cases hl1 with
      | inl h => exact lt_of_lt_of_le h (le_maxR_left _ _)
      | inr h => exact lt_of_lt_of_le h (le_maxR_right _ _)
    have h3 := add_lt_add_right hlt_max (-maxR (g1 X0) (g2 X0))
    have hlhs : (maxR (g1 X0) (g2 X0) - ε) + (-maxR (g1 X0) (g2 X0)) = -ε := by
      rw [CompleteOrderedField.sub_eq_add_neg (maxR (g1 X0) (g2 X0)) ε,
          CompleteOrderedField.add_comm (maxR (g1 X0) (g2 X0)) (-ε),
          CompleteOrderedField.add_assoc (-ε) (maxR (g1 X0) (g2 X0)) (-maxR (g1 X0) (g2 X0)),
          CompleteOrderedField.add_neg_cancel, CompleteOrderedField.add_zero]
    rw [hlhs, ← CompleteOrderedField.sub_eq_add_neg] at h3
    exact h3
  · have hmax_hi : maxR (g1 X) (g2 X) < maxR (g1 X0) (g2 X0) + ε := by
      rw [maxR_lt_iff]
      constructor
      · have hsub := add_lt_add_right ha_lt.2 (g1 X0)
        rw [sub_add_cancel] at hsub
        rw [CompleteOrderedField.add_comm ε (g1 X0)] at hsub
        exact lt_of_lt_of_le hsub (add_le_add_right (le_maxR_left (g1 X0) (g2 X0)) ε)
      · have hsub := add_lt_add_right hb_lt.2 (g2 X0)
        rw [sub_add_cancel] at hsub
        rw [CompleteOrderedField.add_comm ε (g2 X0)] at hsub
        exact lt_of_lt_of_le hsub (add_le_add_right (le_maxR_right (g1 X0) (g2 X0)) ε)
    have h3 := add_lt_add_right hmax_hi (-maxR (g1 X0) (g2 X0))
    rw [← CompleteOrderedField.sub_eq_add_neg,
        CompleteOrderedField.add_assoc (maxR (g1 X0) (g2 X0)) ε (-maxR (g1 X0) (g2 X0)),
        CompleteOrderedField.add_comm ε (-maxR (g1 X0) (g2 X0)),
        ← CompleteOrderedField.add_assoc (maxR (g1 X0) (g2 X0)) (-maxR (g1 X0) (g2 X0)) ε,
        CompleteOrderedField.add_neg_cancel, CompleteOrderedField.zero_add] at h3
    exact h3

theorem continuousAt2_mul {g1 g2 : R × R → R} {X0 : R × R}
    (h1 : ContinuousAt2 g1 X0) (h2 : ContinuousAt2 g2 X0) :
    ContinuousAt2 (fun X => g1 X * g2 X) X0 := by
  intro ε hε
  let M1 := absR (g1 X0) + 1
  let M2 := absR (g2 X0) + 1
  have hM1 : 0 < M1 := lt_of_le_of_lt (absR_nonneg _) (by simpa [CompleteOrderedField.add_zero] using add_lt_add_left (CompleteOrderedField.zero_lt_one (R := R)) (absR (g1 X0)))
  have hM2 : 0 < M2 := lt_of_le_of_lt (absR_nonneg _) (by simpa [CompleteOrderedField.add_zero] using add_lt_add_left (CompleteOrderedField.zero_lt_one (R := R)) (absR (g2 X0)))
  have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
  let eps1 := (ε / natR 2) / M2
  let eps2 := (ε / natR 2) / M1
  have heps1 : 0 < eps1 := div_pos (div_pos hε h2pos) hM2
  have heps2 : 0 < eps2 := div_pos (div_pos hε h2pos) hM1
  rcases h1 (minR 1 eps1) (minR_pos CompleteOrderedField.zero_lt_one heps1) with ⟨d1, hd1, hg1⟩
  rcases h2 eps2 heps2 with ⟨d2, hd2, hg2⟩
  refine ⟨minR d1 d2, minR_pos hd1 hd2, fun X hX1 hX2 => ?_⟩
  have ha := hg1 X (lt_of_lt_of_le hX1 (minR_le_left d1 d2)) (lt_of_lt_of_le hX2 (minR_le_left d1 d2))
  have hb := hg2 X (lt_of_lt_of_le hX1 (minR_le_right d1 d2)) (lt_of_lt_of_le hX2 (minR_le_right d1 d2))
  have ha1 : absR (g1 X - g1 X0) < 1 := lt_of_lt_of_le ha (minR_le_left 1 eps1)
  have ha_eps1 : absR (g1 X - g1 X0) < eps1 := lt_of_lt_of_le ha (minR_le_right 1 eps1)
  have hg1_bd : absR (g1 X) ≤ M1 := by
    have heq : g1 X = (g1 X - g1 X0) + g1 X0 := (sub_add_cancel _ _).symm
    calc absR (g1 X) = absR ((g1 X - g1 X0) + g1 X0) := by rw [← heq]
      _ ≤ absR (g1 X - g1 X0) + absR (g1 X0) := absR_add_le _ _
      _ ≤ 1 + absR (g1 X0) := add_le_add_right (le_of_lt ha1) _
      _ = M1 := CompleteOrderedField.add_comm _ _
  have heq : g1 X * g2 X - g1 X0 * g2 X0 = g1 X * (g2 X - g2 X0) + (g1 X - g1 X0) * g2 X0 := by
    rw [mul_sub, sub_mul, CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg,
        CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
        ← CompleteOrderedField.add_assoc (-(g1 X * g2 X0)) (g1 X * g2 X0) (-(g1 X0 * g2 X0)),
        neg_add_cancel, CompleteOrderedField.zero_add]
  have hle : absR (g1 X * g2 X - g1 X0 * g2 X0) ≤
      absR (g1 X) * absR (g2 X - g2 X0) + absR (g1 X - g1 X0) * absR (g2 X0) := by
    rw [heq]
    have htri := absR_add_le (g1 X * (g2 X - g2 X0)) ((g1 X - g1 X0) * g2 X0)
    rwa [absR_mul, absR_mul] at htri
  have ht1 : absR (g1 X) * absR (g2 X - g2 X0) < ε / natR 2 := by
    calc absR (g1 X) * absR (g2 X - g2 X0)
        ≤ M1 * absR (g2 X - g2 X0) := mul_le_mul_of_nonneg_right hg1_bd (absR_nonneg _)
      _ < M1 * eps2 := mul_lt_mul_of_pos_left hb hM1
      _ = ε / natR 2 := by rw [CompleteOrderedField.mul_comm, div_mul_cancel (ne_of_gt hM1)]
  have ht2 : absR (g1 X - g1 X0) * absR (g2 X0) < ε / natR 2 := by
    have hleM2 : absR (g2 X0) ≤ M2 := by
      simpa [CompleteOrderedField.add_zero] using
        CompleteOrderedField.add_le_add_left (0 : R) 1 (le_of_lt CompleteOrderedField.zero_lt_one) (absR (g2 X0))
    calc absR (g1 X - g1 X0) * absR (g2 X0)
        ≤ absR (g1 X - g1 X0) * M2 := mul_le_mul_of_nonneg_left hleM2 (absR_nonneg _)
      _ < eps1 * M2 := mul_lt_mul_of_pos_right ha_eps1 hM2
      _ = ε / natR 2 := div_mul_cancel (ne_of_gt hM2)
  have heps2' : ε / natR 2 + ε / natR 2 = ε := by
    have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
    calc ε / natR 2 + ε / natR 2 = (1 : R) * (ε / natR 2) + 1 * (ε / natR 2) := by rw [CompleteOrderedField.one_mul]
      _ = ((1 : R) + 1) * (ε / natR 2) := (right_distrib 1 1 _).symm
      _ = (ε / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
      _ = ε := div_mul_cancel (ne_of_gt h2pos)
  exact lt_of_le_of_lt hle (by rw [← heps2']; exact add_lt_add ht1 ht2)

theorem eq_of_mul_right_cancel {c : R} (hc : c ≠ 0) {a b : R} (h : a * c = b * c) : a = b := by
  have h1 := congrArg (fun x => x * c⁻¹) h
  rwa [CompleteOrderedField.mul_assoc, mul_inv_cancel' hc, CompleteOrderedField.mul_one,
       CompleteOrderedField.mul_assoc, mul_inv_cancel' hc, CompleteOrderedField.mul_one] at h1

theorem absR_div {a b : R} (hb : 0 < b) : absR (a / b) = absR a / b := by
  have hbi : 0 < b⁻¹ := inv_pos hb
  have heq : absR b⁻¹ = b⁻¹ := by
    unfold absR
    simp [le_of_lt hbi]
  rw [CompleteOrderedField.div_eq_mul_inv, absR_mul, heq, ← CompleteOrderedField.div_eq_mul_inv]

theorem continuousAt2_inv {g : R × R → R} {X0 : R × R} (hg : ContinuousAt2 g X0) (hpos : 0 < g X0) :
    ContinuousAt2 (fun X => (g X)⁻¹) X0 := by
  intro ε hε
  have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
  let half := g X0 / natR 2
  have hhalf : 0 < half := div_pos hpos h2pos
  have hhalf_eq : half + half = g X0 := by
    have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
    calc half + half = (1 : R) * half + 1 * half := by rw [CompleteOrderedField.one_mul]
      _ = ((1 : R) + 1) * half := (right_distrib 1 1 half).symm
      _ = (g X0 / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
      _ = g X0 := div_mul_cancel (ne_of_gt h2pos)
  let denom := half * g X0
  have hdenom : 0 < denom := CompleteOrderedField.mul_pos half (g X0) hhalf hpos
  let eps := minR half (ε * denom)
  have heps : 0 < eps := minR_pos hhalf (CompleteOrderedField.mul_pos ε denom hε hdenom)
  rcases hg eps heps with ⟨δ, hδ, hgd⟩
  refine ⟨δ, hδ, fun X h1 h2 => ?_⟩
  have hdiff := hgd X h1 h2
  have hdiff_half : absR (g X - g X0) < half := lt_of_lt_of_le hdiff (minR_le_left _ _)
  have hdiff_eps : absR (g X - g X0) < ε * denom := lt_of_lt_of_le hdiff (minR_le_right _ _)
  have hgX_pos : half < g X := by
    have hlow := (absR_lt_iff.mp hdiff_half).1
    have hadd := add_lt_add_right hlow (g X0)
    rw [sub_add_cancel] at hadd
    have hrhs : -half + g X0 = half := by
      rw [← hhalf_eq, ← CompleteOrderedField.add_assoc, neg_add_cancel, CompleteOrderedField.zero_add]
    rwa [hrhs] at hadd
  have hgX_gt0 : 0 < g X := lt_trans hhalf hgX_pos
  have hg1 : g X ≠ 0 := ne_of_gt hgX_gt0
  have hg0 : g X0 ≠ 0 := ne_of_gt hpos
  have hg10pos : 0 < g X * g X0 := CompleteOrderedField.mul_pos (g X) (g X0) hgX_gt0 hpos
  have hg10 : g X * g X0 ≠ 0 := ne_of_gt hg10pos
  have heq' : (g X)⁻¹ - (g X0)⁻¹ = (g X0 - g X) / (g X * g X0) := by
    apply eq_of_mul_right_cancel hg10
    rw [div_mul_cancel hg10, sub_mul]
    have t1 : (g X)⁻¹ * (g X * g X0) = g X0 := by
      rw [← CompleteOrderedField.mul_assoc, inv_mul_cancel hg1, CompleteOrderedField.one_mul]
    have t2 : (g X0)⁻¹ * (g X * g X0) = g X := by
      rw [CompleteOrderedField.mul_comm (g X) (g X0), ← CompleteOrderedField.mul_assoc,
          inv_mul_cancel hg0, CompleteOrderedField.one_mul]
    rw [t1, t2]
  rw [heq', absR_div hg10pos, absR_sub_comm (g X0) (g X), div_lt_iff hg10pos]
  have hden_le : denom ≤ g X * g X0 := mul_le_mul_of_nonneg_right (le_of_lt hgX_pos) (le_of_lt hpos)
  exact lt_of_lt_of_le hdiff_eps (mul_le_mul_of_nonneg_left hden_le (le_of_lt hε))

theorem continuousAt2_div {g1 g2 : R × R → R} {X0 : R × R}
    (h1 : ContinuousAt2 g1 X0) (h2 : ContinuousAt2 g2 X0) (hpos : 0 < g2 X0) :
    ContinuousAt2 (fun X => g1 X / g2 X) X0 := by
  have heq : (fun X => g1 X / g2 X) = (fun X => g1 X * (g2 X)⁻¹) := by
    funext X; exact CompleteOrderedField.div_eq_mul_inv (g1 X) (g2 X)
  rw [heq]
  exact continuousAt2_mul h1 (continuousAt2_inv h2 hpos)

theorem continuousAt2_comp_pos {f : R → R} {g : R × R → R} {X0 : R × R}
    (hf : ContinuousOnPos f) (hg : ContinuousAt2 g X0) (hpos : 0 < g X0) :
    ContinuousAt2 (fun X => f (g X)) X0 := by
  intro ε hε
  rcases hf (g X0) hpos ε hε with ⟨df, hdf, hfc⟩
  rcases hg (minR (g X0) df) (minR_pos hpos hdf) with ⟨dg, hdg, hgc⟩
  refine ⟨dg, hdg, fun X h1 h2 => ?_⟩
  have hgd := hgc X h1 h2
  have hgX0 : absR (g X - g X0) < g X0 := lt_of_lt_of_le hgd (minR_le_left _ _)
  have hgX_pos : 0 < g X := by
    have hlow := (absR_lt_iff.mp hgX0).1
    have hadd := add_lt_add_right hlow (g X0)
    rwa [sub_add_cancel, neg_add_cancel] at hadd
  exact hfc (g X) hgX_pos (lt_of_lt_of_le hgd (minR_le_right _ _))

theorem continuousAt2_comp2 {F : R × R → R} {g1 g2 : R × R → R} {X0 : R × R}
    (hF : ContinuousAt2 F (g1 X0, g2 X0))
    (h1 : ContinuousAt2 g1 X0) (h2 : ContinuousAt2 g2 X0) :
    ContinuousAt2 (fun X => F (g1 X, g2 X)) X0 := by
  intro ε hε
  rcases hF ε hε with ⟨dF, hdF, hFc⟩
  rcases h1 dF hdF with ⟨d1, hd1, hg1⟩
  rcases h2 dF hdF with ⟨d2, hd2, hg2⟩
  exact ⟨minR d1 d2, minR_pos hd1 hd2, fun X hx1 hx2 =>
    hFc (g1 X, g2 X)
      (hg1 X (lt_of_lt_of_le hx1 (minR_le_left _ _)) (lt_of_lt_of_le hx2 (minR_le_left _ _)))
      (hg2 X (lt_of_lt_of_le hx1 (minR_le_right _ _)) (lt_of_lt_of_le hx2 (minR_le_right _ _)))⟩

/-! ## Section 3: Geometric Contraction Engine & Continuity of Orbits -/

theorem step_pos {f : R → R} {b M : R} (hf : StrictContest f b M)
    {c : R} (hc : 0 ≤ c) {X : R × R} (hX : PosPair X) :
    PosPair (step f c X) := by
  refine ⟨hX.2, ?_⟩
  have hmul : 0 < X.2 * f X.1 := CompleteOrderedField.mul_pos X.2 (f X.1) hX.2 (hf.f_pos X.1 (le_of_lt hX.1))
  have hadd : X.2 * f X.1 ≤ X.2 * f X.1 + c := by
    simpa [CompleteOrderedField.add_zero] using CompleteOrderedField.add_le_add_left (0 : R) c hc (X.2 * f X.1)
  exact lt_of_lt_of_le hmul hadd

theorem orbit_pos {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n)
    {X : R × R} (hX : PosPair X) (n : Nat) :
    PosPair (orbit f h X n) := by
  induction n with
  | zero => exact hX
  | succ k ih => exact step_pos hf (hh k) ih

theorem step_continuous {f : R → R} {b M : R} (hf : StrictContest f b M) (c : R)
    {X0 : R × R} (hX0 : PosPair X0) :
    ContinuousAt2 (fun X => (step f c X).1) X0 ∧
    ContinuousAt2 (fun X => (step f c X).2) X0 := by
  refine ⟨continuousAt2_snd X0, ?_⟩
  exact continuousAt2_add
    (continuousAt2_mul (continuousAt2_snd X0) (continuousAt2_comp_pos hf.f_cont (continuousAt2_fst X0) hX0.1))
    (continuousAt2_const c X0)

theorem orbit_continuous {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n) (k : Nat) {X0 : R × R} (hX0 : PosPair X0) :
    ContinuousAt2 (fun X => (orbit f h X k).1) X0 ∧
    ContinuousAt2 (fun X => (orbit f h X k).2) X0 := by
  induction k with
  | zero => exact ⟨continuousAt2_fst X0, continuousAt2_snd X0⟩
  | succ k ih =>
      have hXk : PosPair (orbit f h X0 k) := orbit_pos hf hh hX0 k
      have hstep := step_continuous hf (h k) hXk
      exact ⟨continuousAt2_comp2 (F := fun Y => (step f (h k) Y).1) hstep.1 ih.1 ih.2,
             continuousAt2_comp2 (F := fun Y => (step f (h k) Y).2) hstep.2 ih.1 ih.2⟩

theorem Lambda_continuous_pair {g1 g2 k1 k2 : R × R → R} {X0 : R × R}
    (hg1 : ContinuousAt2 g1 X0) (hg2 : ContinuousAt2 g2 X0)
    (hk1 : ContinuousAt2 k1 X0) (hk2 : ContinuousAt2 k2 X0)
    (hgp : 0 < g1 X0 ∧ 0 < g2 X0) (hkp : 0 < k1 X0 ∧ 0 < k2 X0) :
    ContinuousAt2 (fun X => Lambda (g1 X, g2 X) (k1 X, k2 X)) X0 := by
  unfold Lambda
  dsimp only
  refine continuousAt2_maxR (continuousAt2_maxR
    (continuousAt2_maxR (continuousAt2_div hg1 hk1 hkp.1) (continuousAt2_div hk1 hg1 hgp.1))
    (continuousAt2_maxR (continuousAt2_div hg2 hk2 hkp.2) (continuousAt2_div hk2 hg2 hgp.2)))
    (continuousAt2_maxR
      (continuousAt2_div (continuousAt2_mul hg2 hk1) (continuousAt2_mul hk2 hg1)
        (CompleteOrderedField.mul_pos _ _ hkp.2 hgp.1))
      (continuousAt2_div (continuousAt2_mul hk2 hg1) (continuousAt2_mul hg2 hk1)
        (CompleteOrderedField.mul_pos _ _ hgp.2 hkp.1)))

theorem step_nonexpansive {f : R → R} {b M : R} (hf : StrictContest f b M)
    {c : R} (hc : 0 ≤ c) {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) :
    Lambda (step f c X) (step f c Y) ≤ Lambda X Y := by
  let lam := Lambda X Y
  have hlam1 : 1 ≤ lam := Lambda_ge_one hX hY
  have hle := (Lambda_le_iff hX hY lam).mp (CompleteOrderedField.le_refl lam)
  have hz_le : ∀ {a1 b1 a2 b2 : R}, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      b1 ≤ lam * b2 → b1 * a2 ≤ lam * (b2 * a1) →
      b1 * f a1 + c ≤ lam * (b2 * f a2 + c) := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hb_le hcross
    have hc_le : c ≤ lam * c := by
      simpa [CompleteOrderedField.one_mul] using mul_le_mul_of_nonneg_right hlam1 hc
    have hmul : b1 * f a1 ≤ lam * (b2 * f a2) := by
      cases CompleteOrderedField.le_total a1 a2 with
      | inl ha12 =>
          have h1 : (b1 * f a1) * a2 ≤ (lam * (b2 * f a2)) * a2 := by
            calc (b1 * f a1) * a2
                = (b1 * a2) * f a1 := mul_right_comm b1 (f a1) a2
              _ ≤ (lam * (b2 * a1)) * f a1 :=
                    mul_le_mul_of_nonneg_right hcross (le_of_lt (hf.f_pos a1 (le_of_lt ha1)))
              _ = (lam * b2) * (a1 * f a1) := by
                    rw [CompleteOrderedField.mul_assoc lam (b2 * a1) (f a1),
                        CompleteOrderedField.mul_assoc b2 a1 (f a1),
                        ← CompleteOrderedField.mul_assoc lam b2 (a1 * f a1)]
              _ ≤ (lam * b2) * (a2 * f a2) :=
                    mul_le_mul_of_nonneg_left (hf.xf_mono (le_of_lt ha1) ha12)
                      (mul_nonneg (le_of_lt (lt_of_lt_of_le CompleteOrderedField.zero_lt_one hlam1)) (le_of_lt hb2))
              _ = (lam * (b2 * f a2)) * a2 := by
                    rw [CompleteOrderedField.mul_assoc lam b2 (a2 * f a2),
                        CompleteOrderedField.mul_comm a2 (f a2),
                        ← CompleteOrderedField.mul_assoc b2 (f a2) a2,
                        ← CompleteOrderedField.mul_assoc lam (b2 * f a2) a2]
          exact le_of_mul_le_mul_right h1 ha2
      | inr ha21 =>
          have hfa : f a1 ≤ f a2 := hf.f_antitone (le_of_lt ha2) ha21
          calc b1 * f a1 ≤ (lam * b2) * f a1 :=
                mul_le_mul_of_nonneg_right hb_le (le_of_lt (hf.f_pos a1 (le_of_lt ha1)))
            _ ≤ (lam * b2) * f a2 :=
                mul_le_mul_of_nonneg_left hfa
                  (mul_nonneg (le_of_lt (lt_of_lt_of_le CompleteOrderedField.zero_lt_one hlam1)) (le_of_lt hb2))
            _ = lam * (b2 * f a2) := CompleteOrderedField.mul_assoc lam b2 (f a2)
    rw [CompleteOrderedField.left_distrib]
    exact add_le_add hmul hc_le
  have hcross_le : ∀ {a1 b1 a2 b2 : R}, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a2 ≤ lam * a1 → b2 ≤ lam * b1 →
      (b1 * f a1 + c) * b2 ≤ lam * ((b2 * f a2 + c) * b1) := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 ha_le hb_le
    rw [right_distrib, right_distrib, CompleteOrderedField.left_distrib]
    have hc_le : c * b2 ≤ lam * (c * b1) := by
      calc c * b2 ≤ c * (lam * b1) := mul_le_mul_of_nonneg_left hb_le hc
        _ = lam * (c * b1) := mul_left_comm c lam b1
    have hmain : (b1 * f a1) * b2 ≤ lam * ((b2 * f a2) * b1) := by
      have hb12pos : 0 < b1 * b2 := CompleteOrderedField.mul_pos b1 b2 hb1 hb2
      have hfa : f a1 ≤ lam * f a2 := by
        cases CompleteOrderedField.le_total a2 a1 with
        | inl ha21 =>
            have h1 := hf.f_antitone (le_of_lt ha2) ha21
            have h2 : f a2 ≤ lam * f a2 := by
              simpa [CompleteOrderedField.one_mul] using
                mul_le_mul_of_nonneg_right hlam1 (le_of_lt (hf.f_pos a2 (le_of_lt ha2)))
            exact CompleteOrderedField.le_trans _ _ _ h1 h2
        | inr ha12 =>
            have h1 : (f a1 * a1) * a2 ≤ (lam * f a2 * a1) * a2 := by
              calc (f a1 * a1) * a2
                  = (a1 * f a1) * a2 := by rw [CompleteOrderedField.mul_comm (f a1) a1]
                _ ≤ (a2 * f a2) * a2 := mul_le_mul_of_nonneg_right (hf.xf_mono (le_of_lt ha1) ha12) (le_of_lt ha2)
                _ ≤ (a2 * f a2) * (lam * a1) :=
                      mul_le_mul_of_nonneg_left ha_le
                        (le_of_lt (CompleteOrderedField.mul_pos a2 (f a2) ha2 (hf.f_pos a2 (le_of_lt ha2))))
                _ = (lam * f a2 * a1) * a2 := by
                      rw [CompleteOrderedField.mul_comm (a2 * f a2) (lam * a1),
                          CompleteOrderedField.mul_assoc lam a1 (a2 * f a2),
                          mul_left_comm a1 a2 (f a2),
                          CompleteOrderedField.mul_comm a1 (f a2),
                          mul_left_comm lam a2 (f a2 * a1),
                          CompleteOrderedField.mul_comm a2 (lam * (f a2 * a1)),
                          ← CompleteOrderedField.mul_assoc lam (f a2) a1]
            have h2 := le_of_mul_le_mul_right h1 ha2
            exact le_of_mul_le_mul_right h2 ha1
      calc (b1 * f a1) * b2 = (b1 * b2) * f a1 := mul_right_comm b1 (f a1) b2
        _ ≤ (b1 * b2) * (lam * f a2) := mul_le_mul_of_nonneg_left hfa (le_of_lt hb12pos)
        _ = lam * ((b2 * f a2) * b1) := by
              rw [CompleteOrderedField.mul_comm b1 b2,
                  mul_left_comm (b2 * b1) lam (f a2),
                  CompleteOrderedField.mul_assoc b2 b1 (f a2),
                  CompleteOrderedField.mul_comm b1 (f a2),
                  ← CompleteOrderedField.mul_assoc b2 (f a2) b1]
    exact add_le_add hmain hc_le
  have hSX : PosPair (step f c X) := step_pos hf hc hX
  have hSY : PosPair (step f c Y) := step_pos hf hc hY
  rw [Lambda_le_iff hSX hSY lam]
  refine ⟨hle.2.2.1, hle.2.2.2.1,
    hz_le hX.1 hX.2 hY.1 hY.2 hle.2.2.1 hle.2.2.2.2.1,
    hz_le hY.1 hY.2 hX.1 hX.2 hle.2.2.2.1 hle.2.2.2.2.2,
    hcross_le hX.1 hX.2 hY.1 hY.2 hle.2.1 hle.2.2.2.1,
    hcross_le hY.1 hY.2 hX.1 hX.2 hle.1 hle.2.2.1⟩

theorem step_strict_of_fst_ne {f : R → R} {b M : R} (hf : StrictContest f b M)
    {c : R} (hc : 0 ≤ c) {X Y : R × R} (hX : PosPair X) (hY : PosPair Y)
    (hfst : X.1 ≠ Y.1) {lam : R} (hlam : Lambda X Y ≤ lam) :
    let X1 := step f c X
    let Y1 := step f c Y
    X1.2 < lam * Y1.2 ∧ Y1.2 < lam * X1.2 ∧
    X1.2 * Y1.1 < lam * (Y1.2 * X1.1) ∧ Y1.2 * X1.1 < lam * (X1.2 * Y1.1) := by
  have hlam_gt1 : 1 < lam := lt_of_lt_of_le (Lambda_gt_one_of_ne hX hY (fun h => hfst (congrArg Prod.fst h))) hlam
  have hlam1 : 1 ≤ lam := le_of_lt hlam_gt1
  have hle := (Lambda_le_iff hX hY lam).mp hlam
  have hz_lt : ∀ {a1 b1 a2 b2 : R}, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a1 ≠ a2 → b1 ≤ lam * b2 → b1 * a2 ≤ lam * (b2 * a1) →
      b1 * f a1 + c < lam * (b2 * f a2 + c) := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hane hb_le hcross
    have hc_le : c ≤ lam * c := by
      simpa [CompleteOrderedField.one_mul] using mul_le_mul_of_nonneg_right hlam1 hc
    have hmul : b1 * f a1 < lam * (b2 * f a2) := by
      cases lt_trichotomy a1 a2 with
      | inl ha12 =>
          have h1 : (b1 * f a1) * a2 < (lam * (b2 * f a2)) * a2 := by
            calc (b1 * f a1) * a2
                = (b1 * a2) * f a1 := mul_right_comm b1 (f a1) a2
              _ ≤ (lam * (b2 * a1)) * f a1 :=
                    mul_le_mul_of_nonneg_right hcross (le_of_lt (hf.f_pos a1 (le_of_lt ha1)))
              _ = (lam * b2) * (a1 * f a1) := by
                    rw [CompleteOrderedField.mul_assoc lam (b2 * a1) (f a1),
                        CompleteOrderedField.mul_assoc b2 a1 (f a1),
                        ← CompleteOrderedField.mul_assoc lam b2 (a1 * f a1)]
              _ < (lam * b2) * (a2 * f a2) :=
                    mul_lt_mul_of_pos_left (hf.xf_strict_inc a1 a2 ha1 ha12)
                      (CompleteOrderedField.mul_pos lam b2 (lt_of_lt_of_le CompleteOrderedField.zero_lt_one hlam1) hb2)
              _ = (lam * (b2 * f a2)) * a2 := by
                    rw [CompleteOrderedField.mul_assoc lam b2 (a2 * f a2),
                        CompleteOrderedField.mul_comm a2 (f a2),
                        ← CompleteOrderedField.mul_assoc b2 (f a2) a2,
                        ← CompleteOrderedField.mul_assoc lam (b2 * f a2) a2]
          exact lt_of_mul_lt_mul_right h1 ha2
      | inr hrest =>
          cases hrest with
          | inl heq => exact False.elim (hane heq)
          | inr ha21 =>
              have hfa : f a1 < f a2 := hf.f_strict_dec a2 a1 (le_of_lt ha2) ha21
              calc b1 * f a1 ≤ (lam * b2) * f a1 :=
                    mul_le_mul_of_nonneg_right hb_le (le_of_lt (hf.f_pos a1 (le_of_lt ha1)))
                _ < (lam * b2) * f a2 :=
                    mul_lt_mul_of_pos_left hfa
                      (CompleteOrderedField.mul_pos lam b2 (lt_of_lt_of_le CompleteOrderedField.zero_lt_one hlam1) hb2)
                _ = lam * (b2 * f a2) := CompleteOrderedField.mul_assoc lam b2 (f a2)
    rw [CompleteOrderedField.left_distrib]
    exact add_lt_add_of_lt_of_le hmul hc_le
  have hcross_lt : ∀ {a1 b1 a2 b2 : R}, 0 < a1 → 0 < b1 → 0 < a2 → 0 < b2 →
      a1 ≠ a2 → a2 ≤ lam * a1 → b2 ≤ lam * b1 →
      (b1 * f a1 + c) * b2 < lam * ((b2 * f a2 + c) * b1) := by
    intro a1 b1 a2 b2 ha1 hb1 ha2 hb2 hane ha_le hb_le
    rw [right_distrib, right_distrib, CompleteOrderedField.left_distrib]
    have hc_le : c * b2 ≤ lam * (c * b1) := by
      calc c * b2 ≤ c * (lam * b1) := mul_le_mul_of_nonneg_left hb_le hc
        _ = lam * (c * b1) := mul_left_comm c lam b1
    have hmain : (b1 * f a1) * b2 < lam * ((b2 * f a2) * b1) := by
      have hb12pos : 0 < b1 * b2 := CompleteOrderedField.mul_pos b1 b2 hb1 hb2
      have hfa : f a1 < lam * f a2 := by
        cases lt_trichotomy a2 a1 with
        | inl ha21 =>
            have h1 := hf.f_strict_dec a2 a1 (le_of_lt ha2) ha21
            have h2 : f a2 ≤ lam * f a2 := by
              simpa [CompleteOrderedField.one_mul] using
                mul_le_mul_of_nonneg_right hlam1 (le_of_lt (hf.f_pos a2 (le_of_lt ha2)))
            exact lt_of_lt_of_le h1 h2
        | inr hrest =>
            cases hrest with
            | inl heq => exact False.elim (hane heq.symm)
            | inr ha12 =>
                have h1 : (f a1 * a1) * a2 < (lam * f a2 * a1) * a2 := by
                  calc (f a1 * a1) * a2
                      = (a1 * f a1) * a2 := by rw [CompleteOrderedField.mul_comm (f a1) a1]
                    _ < (a2 * f a2) * a2 := mul_lt_mul_of_pos_right (hf.xf_strict_inc a1 a2 ha1 ha12) ha2
                    _ ≤ (a2 * f a2) * (lam * a1) :=
                          mul_le_mul_of_nonneg_left ha_le
                            (le_of_lt (CompleteOrderedField.mul_pos a2 (f a2) ha2 (hf.f_pos a2 (le_of_lt ha2))))
                    _ = (lam * f a2 * a1) * a2 := by
                          rw [CompleteOrderedField.mul_comm (a2 * f a2) (lam * a1),
                              CompleteOrderedField.mul_assoc lam a1 (a2 * f a2),
                              mul_left_comm a1 a2 (f a2),
                              CompleteOrderedField.mul_comm a1 (f a2),
                              mul_left_comm lam a2 (f a2 * a1),
                              CompleteOrderedField.mul_comm a2 (lam * (f a2 * a1)),
                              ← CompleteOrderedField.mul_assoc lam (f a2) a1]
                have h2 := lt_of_mul_lt_mul_right h1 ha2
                exact lt_of_mul_lt_mul_right h2 ha1
      calc (b1 * f a1) * b2 = (b1 * b2) * f a1 := mul_right_comm b1 (f a1) b2
        _ < (b1 * b2) * (lam * f a2) := mul_lt_mul_of_pos_left hfa hb12pos
        _ = lam * ((b2 * f a2) * b1) := by
              rw [CompleteOrderedField.mul_comm b1 b2,
                  mul_left_comm (b2 * b1) lam (f a2),
                  CompleteOrderedField.mul_assoc b2 b1 (f a2),
                  CompleteOrderedField.mul_comm b1 (f a2),
                  ← CompleteOrderedField.mul_assoc b2 (f a2) b1]
    exact add_lt_add_of_lt_of_le hmain hc_le
  exact ⟨hz_lt hX.1 hX.2 hY.1 hY.2 hfst hle.2.2.1 hle.2.2.2.2.1,
         hz_lt hY.1 hY.2 hX.1 hX.2 hfst.symm hle.2.2.2.1 hle.2.2.2.2.2,
         hcross_lt hX.1 hX.2 hY.1 hY.2 hfst hle.2.1 hle.2.2.2.1,
         hcross_lt hY.1 hY.2 hX.1 hX.2 hfst.symm hle.1 hle.2.2.1⟩

theorem orbit_two_strict_of_fst_ne {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh0 : 0 ≤ h 0) (hh1 : 0 ≤ h 1)
    {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (hfst : X.1 ≠ Y.1) :
    Lambda (orbit f h X 2) (orbit f h Y 2) < Lambda X Y := by
  let lam := Lambda X Y
  have hlam_gt1 : 1 < lam := Lambda_gt_one_of_ne hX hY (fun e => hfst (congrArg Prod.fst e))
  let X1 := step f (h 0) X
  let Y1 := step f (h 0) Y
  have hX1 : PosPair X1 := step_pos hf hh0 hX
  have hY1 : PosPair Y1 := step_pos hf hh0 hY
  have hS1 := step_strict_of_fst_ne hf hh0 hX hY hfst (CompleteOrderedField.le_refl lam)
  have h1le : Lambda X1 Y1 ≤ lam := step_nonexpansive hf hh0 hX hY
  let X2 := step f (h 1) X1
  let Y2 := step f (h 1) Y1
  have hX2 : PosPair X2 := step_pos hf hh1 hX1
  have hY2 : PosPair Y2 := step_pos hf hh1 hY1
  change Lambda X2 Y2 < lam
  rw [Lambda_lt_iff hX2 hY2 lam]
  by_cases hy : X.2 = Y.2
  · have hX1_eq : X1.1 = Y1.1 := hy
    have hfy : 0 < f X1.1 := hf.f_pos X1.1 (le_of_lt hX1.1)
    have h12 : X1.2 < lam * Y1.2 := hS1.1
    have h21 : Y1.2 < lam * X1.2 := hS1.2.1
    have hS12_eq : ∀ {a b : R}, 0 < a → 0 < b → a < lam * b →
        a * f X1.1 + h 1 < lam * (b * f X1.1 + h 1) := by
      intro a b _ _ hab
      have h1 : a * f X1.1 < (lam * b) * f X1.1 := mul_lt_mul_of_pos_right hab hfy
      have h2 : h 1 ≤ lam * h 1 := by
        simpa [CompleteOrderedField.one_mul] using mul_le_mul_of_nonneg_right (le_of_lt hlam_gt1) hh1
      rw [CompleteOrderedField.left_distrib, ← CompleteOrderedField.mul_assoc]
      exact add_lt_add_of_lt_of_le h1 h2
    have hcross_eq : ∀ {a b : R}, 0 < a → 0 < b → b < lam * a →
        (a * f X1.1 + h 1) * b < lam * ((b * f X1.1 + h 1) * a) := by
      intro a b ha hb hba
      rw [right_distrib, right_distrib, CompleteOrderedField.left_distrib]
      have habpos : 0 < a * b * f X1.1 :=
        CompleteOrderedField.mul_pos (a * b) (f X1.1) (CompleteOrderedField.mul_pos a b ha hb) hfy
      have h1 : (a * f X1.1) * b < lam * ((b * f X1.1) * a) := by
        have heq1 : (a * f X1.1) * b = a * b * f X1.1 := mul_right_comm a (f X1.1) b
        have heq2 : (b * f X1.1) * a = a * b * f X1.1 := by
          rw [mul_right_comm b (f X1.1) a, CompleteOrderedField.mul_comm b a]
        rw [heq1, heq2]
        simpa [CompleteOrderedField.one_mul] using mul_lt_mul_of_pos_right hlam_gt1 habpos
      have h2 : h 1 * b ≤ lam * (h 1 * a) := by
        calc h 1 * b ≤ h 1 * (lam * a) := mul_le_mul_of_nonneg_left (le_of_lt hba) hh1
          _ = lam * (h 1 * a) := mul_left_comm (h 1) lam a
      exact add_lt_add_of_lt_of_le h1 h2
    refine ⟨h12, h21, ?_, ?_, ?_, ?_⟩
    · change X1.2 * f X1.1 + h 1 < lam * (Y1.2 * f Y1.1 + h 1)
      rw [← hX1_eq]; exact hS12_eq hX1.2 hY1.2 h12
    · change Y1.2 * f Y1.1 + h 1 < lam * (X1.2 * f X1.1 + h 1)
      rw [← hX1_eq]; exact hS12_eq hY1.2 hX1.2 h21
    · change (X1.2 * f X1.1 + h 1) * Y1.2 < lam * ((Y1.2 * f Y1.1 + h 1) * X1.2)
      rw [← hX1_eq]; exact hcross_eq hX1.2 hY1.2 h21
    · change (Y1.2 * f Y1.1 + h 1) * X1.2 < lam * ((X1.2 * f X1.1 + h 1) * Y1.2)
      rw [← hX1_eq]; exact hcross_eq hY1.2 hX1.2 h12
  · have hS2 := step_strict_of_fst_ne hf hh1 hX1 hY1 hy h1le
    exact ⟨hS1.1, hS1.2.1, hS2.1, hS2.2.1, hS2.2.2.1, hS2.2.2.2⟩

theorem orbit_three_strict_contraction {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n)
    {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (hne : X ≠ Y) :
    Lambda (orbit f h X 3) (orbit f h Y 3) < Lambda X Y := by
  by_cases hfst : X.1 = Y.1
  · have hsnd : X.2 ≠ Y.2 := fun h2 => hne (Prod.ext hfst h2)
    let X1 := orbit f h X 1
    let Y1 := orbit f h Y 1
    have hX1 : PosPair X1 := step_pos hf (hh 0) hX
    have hY1 : PosPair Y1 := step_pos hf (hh 0) hY
    have h1 : Lambda X1 Y1 ≤ Lambda X Y := step_nonexpansive hf (hh 0) hX hY
    have h2 : Lambda (orbit f (fun k => h (1 + k)) X1 2) (orbit f (fun k => h (1 + k)) Y1 2) < Lambda X1 Y1 :=
      orbit_two_strict_of_fst_ne hf (hh 1) (hh 2) hX1 hY1 hsnd
    rw [orbit_add f h X 1 2, orbit_add f h Y 1 2]
    exact lt_of_lt_of_le h2 h1
  · have h2 : Lambda (orbit f h X 2) (orbit f h Y 2) < Lambda X Y :=
      orbit_two_strict_of_fst_ne hf (hh 0) (hh 1) hX hY hfst
    have hX2 : PosPair (orbit f h X 2) := step_pos hf (hh 1) (step_pos hf (hh 0) hX)
    have hY2 : PosPair (orbit f h Y 2) := step_pos hf (hh 1) (step_pos hf (hh 0) hY)
    have h3 : Lambda (orbit f h X 3) (orbit f h Y 3) ≤ Lambda (orbit f h X 2) (orbit f h Y 2) :=
      step_nonexpansive hf (hh 2) hX2 hY2
    exact lt_of_le_of_lt h3 h2

theorem orbit_nonexpansive {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n)
    {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (k : Nat) :
    Lambda (orbit f h X k) (orbit f h Y k) ≤ Lambda X Y := by
  induction k with
  | zero => exact CompleteOrderedField.le_refl _
  | succ k ih =>
      have hXk : PosPair (orbit f h X k) := orbit_pos hf hh hX k
      have hYk : PosPair (orbit f h Y k) := orbit_pos hf hh hY k
      exact CompleteOrderedField.le_trans _ _ _ (step_nonexpansive hf (hh k) hXk hYk) ih

theorem orbit_ge_three_strict_contraction {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n)
    {X Y : R × R} (hX : PosPair X) (hY : PosPair Y) (hne : X ≠ Y)
    {k : Nat} (hk : 3 ≤ k) :
    Lambda (orbit f h X k) (orbit f h Y k) < Lambda X Y := by
  obtain ⟨m, rfl⟩ : ∃ m, k = 3 + m := ⟨k - 3, by omega⟩
  rw [orbit_add f h X 3 m, orbit_add f h Y 3 m]
  have hX3 : PosPair (orbit f h X 3) := orbit_pos hf hh hX 3
  have hY3 : PosPair (orbit f h Y 3) := orbit_pos hf hh hY 3
  have hm := orbit_nonexpansive hf (fun j => hh (3 + j)) hX3 hY3 m
  exact lt_of_le_of_lt hm (orbit_three_strict_contraction hf hh hX hY hne)

/-! ## Section 4: Invariant Region, Existence & Uniqueness of the Positive `p`-Periodic Solution -/

noncomputable def maxFin (h : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => maxR (maxFin h n) (h n)

theorem maxFin_nonneg (h : Nat → R) : (0 : R) ≤ maxFin h n := by
  induction n with
  | zero => exact CompleteOrderedField.le_refl 0
  | succ k ih => exact CompleteOrderedField.le_trans 0 _ _ ih (le_maxR_left _ _)

theorem le_maxFin {h : Nat → R} {j n : Nat} (hj : j < n) : h j ≤ maxFin h n := by
  induction n with
  | zero => omega
  | succ k ih =>
      by_cases hjk : j = k
      · subst hjk; exact le_maxR_right _ _
      · exact CompleteOrderedField.le_trans _ _ _ (ih (by omega)) (le_maxR_left _ _)

theorem periodic_le_maxFin {h : Nat → R} {p : Nat} (hh : PeriodicStocking h p) (n : Nat) :
    h n ≤ maxFin h p := by
  have hmod_mul : ∀ q r : Nat, h (q * p + r) = h r := by
    intro q r
    induction q with
    | zero => simp [Nat.zero_mul]
    | succ q ih =>
        have heq : (q + 1) * p + r = (q * p + r) + p := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [heq, hh.h_periodic, ih]
  have hdiv : n = (n / p) * p + n % p := by
    rw [Nat.mul_comm]; exact (Nat.div_add_mod n p).symm
  rw [hdiv, hmod_mul]
  exact le_maxFin (Nat.mod_lt n hh.p_pos)

theorem maxFin_pos_of_periodic {h : Nat → R} {p : Nat} (hh : PeriodicStocking h p) :
    (0 : R) < maxFin h p := by
  rcases hh.h_nontrivial with ⟨j0, hj0, hpos⟩
  exact lt_of_lt_of_le hpos (le_maxFin hj0)

def InP (b M hm : R) (X : R × R) : Prop :=
  0 ≤ X.1 ∧ X.1 ≤ b * M + b * hm + hm ∧
  0 ≤ X.2 ∧ X.2 ≤ b * M + b * hm + hm ∧
  X.2 ≤ b * X.1 + hm

theorem step_InP {f : R → R} {b M : R} (hf : StrictContest f b M)
    {hm c : R} (hc0 : 0 ≤ c) (hcm : c ≤ hm) {X : R × R} (hX : InP b M hm X) :
    InP b M hm (step f c X) := by
  let B := b * M + b * hm + hm
  have hb0 : 0 ≤ b := le_of_lt (lt_trans CompleteOrderedField.zero_lt_one hf.b_gt_one)
  have hfx_pos : 0 ≤ f X.1 := le_of_lt (hf.f_pos X.1 hX.1)
  have hfx_le_b : f X.1 ≤ b := by
    rw [← hf.f_zero]
    exact hf.f_antitone (CompleteOrderedField.le_refl 0) hX.1
  have hz0 : 0 ≤ X.2 * f X.1 + c :=
    add_le_add (mul_nonneg hX.2.2.1 hfx_pos) hc0 |> fun h => by
      simpa [CompleteOrderedField.zero_add] using h
  have hz_line : X.2 * f X.1 + c ≤ b * X.2 + hm :=
    add_le_add (by rw [CompleteOrderedField.mul_comm b X.2]; exact mul_le_mul_of_nonneg_left hfx_le_b hX.2.2.1) hcm
  have hz_B' : X.2 * f X.1 + c ≤ B := by
    have h1 : X.2 * f X.1 + c ≤ (b * X.1 + hm) * f X.1 + hm :=
      add_le_add (mul_le_mul_of_nonneg_right hX.2.2.2.2 hfx_pos) hcm
    have h2 : (b * X.1 + hm) * f X.1 + hm = b * (X.1 * f X.1) + hm * f X.1 + hm := by
      rw [right_distrib, CompleteOrderedField.mul_assoc]
    have h3 : b * (X.1 * f X.1) ≤ b * M := mul_le_mul_of_nonneg_left (hf.xf_bounded X.1 hX.1) hb0
    have h4 : hm * f X.1 ≤ b * hm := by
      rw [CompleteOrderedField.mul_comm b hm]
      exact mul_le_mul_of_nonneg_left hfx_le_b (CompleteOrderedField.le_trans 0 c hm hc0 hcm)
    have h5 : b * (X.1 * f X.1) + hm * f X.1 + hm ≤ b * M + b * hm + hm :=
      add_le_add (add_le_add h3 h4) (CompleteOrderedField.le_refl hm)
    rw [← h2] at h5
    exact CompleteOrderedField.le_trans _ _ _ h1 h5
  exact ⟨hX.2.2.1, hX.2.2.2.1, hz0, hz_B', hz_line⟩

theorem orbit_InP {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} {hm : R} (hh0 : ∀ n, 0 ≤ h n) (hhm : ∀ n, h n ≤ hm)
    {X : R × R} (hX : InP b M hm X) (n : Nat) :
    InP b M hm (orbit f h X n) := by
  induction n with
  | zero => exact hX
  | succ k ih => exact step_InP hf (hh0 k) (hhm k) ih

theorem orbit_lower_bound_inP {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} {hm : R} (hh0 : ∀ n, 0 ≤ h n) (hhm : ∀ n, h n ≤ hm)
    {c_step : R} (hc0 : 0 ≤ c_step)
    (hc_le : ∀ x : R, 0 ≤ x → x ≤ b * M + b * hm + hm → c_step ≤ f x)
    {X : R × R} (hX : InP b M hm X) {δ : R} (hδ0 : 0 ≤ δ) (hδ : δ ≤ X.2) (m : Nat) :
    δ * powR c_step m ≤ (orbit f h X m).2 := by
  induction m with
  | zero =>
      change δ * 1 ≤ X.2
      rwa [CompleteOrderedField.mul_one]
  | succ k ih =>
      have hXk : InP b M hm (orbit f h X k) := orbit_InP hf hh0 hhm hX k
      have hfx : c_step ≤ f (orbit f h X k).1 := hc_le _ hXk.1 hXk.2.1
      have hmul : (δ * powR c_step k) * c_step ≤ (orbit f h X k).2 * f (orbit f h X k).1 :=
        mul_le_mul_nonneg ih hfx (mul_nonneg hδ0 (powR_nonneg hc0 k)) (le_of_lt (hf.f_pos _ hXk.1))
      have heq : (δ * powR c_step k) * c_step = δ * powR c_step (k + 1) := by
        change (δ * powR c_step k) * c_step = δ * (c_step * powR c_step k)
        rw [CompleteOrderedField.mul_assoc, CompleteOrderedField.mul_comm (powR c_step k) c_step]
      rw [heq] at hmul
      have hadd : (orbit f h X k).2 * f (orbit f h X k).1 ≤ (orbit f h X k).2 * f (orbit f h X k).1 + h k := by
        simpa [CompleteOrderedField.add_zero] using CompleteOrderedField.add_le_add_left (0 : R) (h k) (hh0 k) _
      exact CompleteOrderedField.le_trans _ _ _ hmul hadd

theorem exists_unique_periodic_solution {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} {p : Nat} (hh : PeriodicStocking h p) :
    ∃ Xstar : R × R, PosPair Xstar ∧ Phi f h p Xstar = Xstar ∧
      ∀ Y : R × R, PosPair Y → Phi f h p Y = Y → Y = Xstar := by
  let hm := maxFin h p
  have hhm_pos : 0 < hm := maxFin_pos_of_periodic hh
  have hhm_le : ∀ n, h n ≤ hm := periodic_le_maxFin hh
  let B := b * M + b * hm + hm
  have hb_pos : 0 < b := lt_trans CompleteOrderedField.zero_lt_one hf.b_gt_one
  have hB_pos : 0 < B :=
    add_lt_add (add_lt_add (CompleteOrderedField.mul_pos b M hb_pos hf.M_pos)
                           (CompleteOrderedField.mul_pos b hm hb_pos hhm_pos)) hhm_pos |> fun h0 => by
      simpa [CompleteOrderedField.add_zero] using h0
  let c_step := minR 1 (f B)
  have hc_pos : 0 < c_step := minR_pos CompleteOrderedField.zero_lt_one (hf.f_pos B (le_of_lt hB_pos))
  have hc_le1 : c_step ≤ 1 := minR_le_left 1 (f B)
  have hc_le_f : ∀ x : R, 0 ≤ x → x ≤ B → c_step ≤ f x := fun x hx hxB =>
    CompleteOrderedField.le_trans _ (f B) (f x) (minR_le_right 1 (f B)) (hf.f_antitone hx hxB)
  rcases hh.h_nontrivial with ⟨j0, hj0, hj0_pos⟩
  let eps := h j0 * powR c_step (3 * p)
  have heps_pos : 0 < eps := CompleteOrderedField.mul_pos _ _ hj0_pos (powR_pos hc_pos (3 * p))
  have heps_le_hm : eps ≤ hm := by
    have h1 : eps ≤ h j0 := by
      simpa [CompleteOrderedField.mul_one] using
        mul_le_mul_of_nonneg_left (powR_le_one (le_of_lt hc_pos) hc_le1 (3 * p)) (le_of_lt hj0_pos)
    exact CompleteOrderedField.le_trans _ _ _ h1 (hhm_le j0)
  have heps_le_B : eps ≤ B := by
    have h0 : 0 ≤ b * M + b * hm :=
      add_le_add (le_of_lt (CompleteOrderedField.mul_pos b M hb_pos hf.M_pos))
                 (le_of_lt (CompleteOrderedField.mul_pos b hm hb_pos hhm_pos)) |> fun t => by
        simpa [CompleteOrderedField.add_zero] using t
    have hhm_B : hm ≤ B := by
      simpa [CompleteOrderedField.zero_add] using add_le_add_right h0 hm
    exact CompleteOrderedField.le_trans _ _ _ heps_le_hm hhm_B
  let InK : R × R → Prop := fun X => InP b M hm X ∧ eps ≤ X.1 ∧ eps ≤ X.2
  have hK_eps : InK (eps, eps) := by
    refine ⟨⟨le_of_lt heps_pos, heps_le_B, le_of_lt heps_pos, heps_le_B, ?_⟩,
            CompleteOrderedField.le_refl eps, CompleteOrderedField.le_refl eps⟩
    have hbeps : 0 ≤ b * eps := mul_nonneg (le_of_lt hb_pos) (le_of_lt heps_pos)
    have h1 : hm ≤ b * eps + hm := by simpa [CompleteOrderedField.zero_add] using add_le_add_right hbeps hm
    exact CompleteOrderedField.le_trans _ _ _ heps_le_hm h1
  have hK_pos : ∀ X, InK X → PosPair X := fun X hKX =>
    ⟨lt_of_lt_of_le heps_pos hKX.2.1, lt_of_lt_of_le heps_pos hKX.2.2⟩
  have hPsi_InK : ∀ X, InK X → InK (Psi f h p X) := by
    intro X hKX
    refine ⟨orbit_InP hf hh.h_nonneg hhm_le hKX.1 (3 * p), ?_, ?_⟩
    · -- (orbit f h X (3*p)).1 = (orbit f h X (3*p - 1)).2 ≥ eps
      have hp1 : 1 ≤ p := hh.p_pos
      have h3p_ge : j0 + 1 ≤ 3 * p - 1 := by omega
      have hsub1 : (orbit f h X (3 * p)).1 = (orbit f h X (3 * p - 1)).2 := by
        have heq : 3 * p = (3 * p - 1) + 1 := by omega
        rw [heq]; rfl
      unfold Psi
      rw [hsub1]
      have hsplit : 3 * p - 1 = (j0 + 1) + ((3 * p - 1) - (j0 + 1)) := by omega
      rw [hsplit, orbit_add]
      have hXj0 : InP b M hm (orbit f h X j0) := orbit_InP hf hh.h_nonneg hhm_le hKX.1 j0
      have hXj01 : InP b M hm (orbit f h X (j0 + 1)) := orbit_InP hf hh.h_nonneg hhm_le hKX.1 (j0 + 1)
      have hlow1 : h j0 ≤ (orbit f h X (j0 + 1)).2 := by
        have h0 : 0 ≤ (orbit f h X j0).2 * f (orbit f h X j0).1 :=
          mul_nonneg hXj0.2.2.1 (le_of_lt (hf.f_pos _ hXj0.1))
        simpa [orbit, step, CompleteOrderedField.zero_add] using add_le_add_right h0 (h j0)
      have hlow2 := orbit_lower_bound_inP hf (fun k => hh.h_nonneg (j0 + 1 + k)) (fun k => hhm_le (j0 + 1 + k))
        (le_of_lt hc_pos) hc_le_f hXj01 (le_of_lt hj0_pos) hlow1 ((3 * p - 1) - (j0 + 1))
      have hpow : powR c_step (3 * p) ≤ powR c_step ((3 * p - 1) - (j0 + 1)) :=
        powR_antitone (le_of_lt hc_pos) hc_le1 (by omega)
      exact CompleteOrderedField.le_trans _ _ _ (mul_le_mul_of_nonneg_left hpow (le_of_lt hj0_pos)) hlow2
    · -- (orbit f h X (3*p)).2 ≥ eps
      have hp1 : 1 ≤ p := hh.p_pos
      have h3p_ge : j0 + 1 ≤ 3 * p := by omega
      have hsplit : 3 * p = (j0 + 1) + (3 * p - (j0 + 1)) := by omega
      unfold Psi
      rw [hsplit, orbit_add]
      have hXj0 : InP b M hm (orbit f h X j0) := orbit_InP hf hh.h_nonneg hhm_le hKX.1 j0
      have hXj01 : InP b M hm (orbit f h X (j0 + 1)) := orbit_InP hf hh.h_nonneg hhm_le hKX.1 (j0 + 1)
      have hlow1 : h j0 ≤ (orbit f h X (j0 + 1)).2 := by
        have h0 : 0 ≤ (orbit f h X j0).2 * f (orbit f h X j0).1 :=
          mul_nonneg hXj0.2.2.1 (le_of_lt (hf.f_pos _ hXj0.1))
        simpa [orbit, step, CompleteOrderedField.zero_add] using add_le_add_right h0 (h j0)
      have hlow2 := orbit_lower_bound_inP hf (fun k => hh.h_nonneg (j0 + 1 + k)) (fun k => hhm_le (j0 + 1 + k))
        (le_of_lt hc_pos) hc_le_f hXj01 (le_of_lt hj0_pos) hlow1 (3 * p - (j0 + 1))
      have hpow : powR c_step (3 * p) ≤ powR c_step (3 * p - (j0 + 1)) :=
        powR_antitone (le_of_lt hc_pos) hc_le1 (by omega)
      exact CompleteOrderedField.le_trans _ _ _ (mul_le_mul_of_nonneg_left hpow (le_of_lt hj0_pos)) hlow2
  have hK_closed : ∀ seq : Nat → R × R, ∀ L : R × R, (∀ n, InK (seq n)) → Tendsto2 seq L → InK L := by
    intro seq L hseq hL
    have ht1 : Tendsto (fun n => (seq n).1) L.1 := fun e he => let ⟨N, hN⟩ := hL e he; ⟨N, fun n hn => (hN n hn).1⟩
    have ht2 : Tendsto (fun n => (seq n).2) L.2 := fun e he => let ⟨N, hN⟩ := hL e he; ⟨N, fun n hn => (hN n hn).2⟩
    have ht_line : Tendsto (fun n => b * (seq n).1 + hm - (seq n).2) (b * L.1 + hm - L.2) := by
      intro e he
      have h2pos : (0 : R) < natR 2 := natR_pos (by omega)
      have he2 : 0 < e / natR 2 := div_pos he h2pos
      have he1 : 0 < (e / natR 2) / b := div_pos he2 hb_pos
      rcases ht1 ((e / natR 2) / b) he1 with ⟨N1, hN1⟩
      rcases ht2 (e / natR 2) he2 with ⟨N2, hN2⟩
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      have ha := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have hb' := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      have heq : (b * (seq n).1 + hm - (seq n).2) - (b * L.1 + hm - L.2) =
          b * ((seq n).1 - L.1) + (L.2 - (seq n).2) := by
        rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg,
            CompleteOrderedField.sub_eq_add_neg, neg_add, neg_add, neg_neg,
            mul_sub, CompleteOrderedField.sub_eq_add_neg]
        rw [CompleteOrderedField.add_assoc (b * (seq n).1 + hm) (-(seq n).2) (-(b * L.1) + -hm + L.2)]
        -- direct ring-style rearrangement:
        have r1 : ∀ x y z w : R, (x + hm + -y) + (-z + -hm + w) = (x + -z) + (w + -y) := by
          intro x y z w
          calc (x + hm + -y) + (-z + -hm + w)
              = x + (hm + (-y + (-z + (-hm + w)))) := by simp only [CompleteOrderedField.add_assoc]
            _ = x + (hm + (-hm + (-z + (w + -y)))) := by
                  congr 2
                  rw [CompleteOrderedField.add_comm (-y) (-z + (-hm + w)),
                      ← CompleteOrderedField.add_assoc, CompleteOrderedField.add_comm (-z) (-hm),
                      CompleteOrderedField.add_assoc (-hm) (-z) w,
                      CompleteOrderedField.add_assoc (-hm) (-z + w) (-y),
                      CompleteOrderedField.add_assoc (-z) w (-y)]
            _ = x + (-z + (w + -y)) := by
                  rw [← CompleteOrderedField.add_assoc hm (-hm) _,
                      CompleteOrderedField.add_neg_cancel, CompleteOrderedField.zero_add]
            _ = (x + -z) + (w + -y) := (CompleteOrderedField.add_assoc _ _ _).symm
        rw [← CompleteOrderedField.add_assoc (b * (seq n).1 + hm) (-(seq n).2),
            CompleteOrderedField.sub_eq_add_neg L.2 (seq n).2]
        exact r1 (b * (seq n).1) (seq n).2 (b * L.1) L.2
      rw [heq]
      have htri := absR_add_le (b * ((seq n).1 - L.1)) (L.2 - (seq n).2)
      rw [absR_mul, show absR b = b from by unfold absR; simp [le_of_lt hb_pos],
          absR_sub_comm L.2 (seq n).2] at htri
      have ht_a : b * absR ((seq n).1 - L.1) < e / natR 2 := by
        calc b * absR ((seq n).1 - L.1) < b * ((e / natR 2) / b) := mul_lt_mul_of_pos_left ha hb_pos
          _ = e / natR 2 := by rw [CompleteOrderedField.mul_comm, div_mul_cancel (ne_of_gt hb_pos)]
      have heps2 : e / natR 2 + e / natR 2 = e := by
        have hnat2 : natR 2 = (1 : R) + 1 := by simp [natR, CompleteOrderedField.zero_add]
        calc e / natR 2 + e / natR 2 = (1 : R) * (e / natR 2) + 1 * (e / natR 2) := by rw [CompleteOrderedField.one_mul]
          _ = ((1 : R) + 1) * (e / natR 2) := (right_distrib 1 1 _).symm
          _ = (e / natR 2) * natR 2 := by rw [← hnat2, CompleteOrderedField.mul_comm]
          _ = e := div_mul_cancel (ne_of_gt h2pos)
      exact lt_of_le_of_lt htri (by rw [← heps2]; exact add_lt_add ht_a hb')
    have h_line_nonneg : 0 ≤ b * L.1 + hm - L.2 :=
      tendsto_le_of_le ht_line (fun n => sub_nonneg_of_le (hseq n).1.2.2.2.2)
    refine ⟨⟨tendsto_le_of_le ht1 (fun n => (hseq n).1.1),
             tendsto_ge_of_le ht1 (fun n => (hseq n).1.2.1),
             tendsto_le_of_le ht2 (fun n => (hseq n).1.2.2.1),
             tendsto_ge_of_le ht2 (fun n => (hseq n).1.2.2.2.1),
             le_of_sub_nonneg h_line_nonneg⟩,
            tendsto_le_of_le ht1 (fun n => (hseq n).2.1),
            tendsto_le_of_le ht2 (fun n => (hseq n).2.2)⟩
  let φ : R × R → R := fun X => Lambda X (Psi f h p X)
  have hφ_cont : ∀ X, InK X → ContinuousAt2 φ X := by
    intro X hKX
    have hPX := hK_pos X hKX
    have hPsiX : PosPair (Psi f h p X) := orbit_pos hf hh.h_nonneg hPX (3 * p)
    have hOc := orbit_continuous hf hh.h_nonneg (3 * p) hPX
    exact Lambda_continuous_pair (continuousAt2_fst X) (continuousAt2_snd X) hOc.1 hOc.2 hPX hPsiX
  have hφ_ge1 : ∀ X, InK X → (1 : R) ≤ φ X := fun X hKX =>
    Lambda_ge_one (hK_pos X hKX) (orbit_pos hf hh.h_nonneg (hK_pos X hKX) (3 * p))
  rcases extreme_value_2d InK eps B eps B ⟨(eps, eps), hK_eps⟩
      (fun X hKX => ⟨hKX.2.1, hKX.1.2.1⟩)
      (fun X hKX => ⟨hKX.2.2, hKX.1.2.2.2.1⟩)
      hK_closed φ hφ_cont 1 hφ_ge1 with ⟨Xstar, hKXstar, hmin⟩
  have hPXstar : PosPair Xstar := hK_pos Xstar hKXstar
  have hPsi_fixed : Psi f h p Xstar = Xstar := by
    apply Classical.byContradiction; intro hne
    have hKPsi : InK (Psi f h p Xstar) := hPsi_InK Xstar hKXstar
    have hmin_le : φ Xstar ≤ φ (Psi f h p Xstar) := hmin (Psi f h p Xstar) hKPsi
    have hlt : φ (Psi f h p Xstar) < φ Xstar := by
      have hp3 : 3 ≤ 3 * p := by have := hh.p_pos; omega
      have hsc := orbit_ge_three_strict_contraction hf hh.h_nonneg hPXstar (hK_pos _ hKPsi) (Ne.symm hne) hp3
      -- Wait: hsc gives Lambda (Psi Xstar) (Psi (Psi Xstar)) < Lambda Xstar (Psi Xstar)!
      change Lambda (Psi f h p Xstar) (Psi f h p (Psi f h p Xstar)) < Lambda Xstar (Psi f h p Xstar)
      exact hsc
    exact not_le_of_gt hlt hmin_le
  have hPhi_fixed : Phi f h p Xstar = Xstar := by
    apply Classical.byContradiction; intro hne
    have hPPhi : PosPair (Phi f h p Xstar) := orbit_pos hf hh.h_nonneg hPXstar p
    have hcomm : Psi f h p (Phi f h p Xstar) = Phi f h p Xstar := by
      rw [Psi_Phi_comm hh, hPsi_fixed]
    have hp3 : 3 ≤ 3 * p := by have := hh.p_pos; omega
    have hlt := orbit_ge_three_strict_contraction hf hh.h_nonneg hPPhi hPXstar hne hp3
    change Lambda (Psi f h p (Phi f h p Xstar)) (Psi f h p Xstar) < Lambda (Phi f h p Xstar) Xstar at hlt
    rw [hcomm, hPsi_fixed] at hlt
    exact lt_irrefl _ hlt
  refine ⟨Xstar, hPXstar, hPhi_fixed, ?_⟩
  intro Y hPY hPhiY
  apply Classical.byContradiction; intro hne
  have hPsiY : Psi f h p Y = Y := by
    rw [Psi_eq_Phi3 hh, hPhiY, hPhiY, hPhiY]
  have hp3 : 3 ≤ 3 * p := by have := hh.p_pos; omega
  have hlt := orbit_ge_three_strict_contraction hf hh.h_nonneg hPY hPXstar hne hp3
  change Lambda (Psi f h p Y) (Psi f h p Xstar) < Lambda Y Xstar at hlt
  rw [hPsiY, hPsi_fixed] at hlt
  exact lt_irrefl _ hlt

/-! ## Section 5: Global Lyapunov Stability & Global Attractivity (Conjecture 3.6) -/

theorem global_attractivity_pos {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} {p : Nat} (hh : PeriodicStocking h p)
    {Xstar : R × R} (hPXstar : PosPair Xstar) (hPhi : Phi f h p Xstar = Xstar)
    {X0 : R × R} (hPX0 : PosPair X0) :
    ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      absR ((orbit f h X0 n).1 - (orbit f h Xstar n).1) < ε ∧
      absR ((orbit f h X0 n).2 - (orbit f h Xstar n).2) < ε := by
  have hPsi_fixed : Psi f h p Xstar = Xstar := by
    rw [Psi_eq_Phi3 hh, hPhi, hPhi, hPhi]
  let u : Nat → R × R := fun m => orbit f h X0 (m * (3 * p))
  have hu_step : ∀ m, u (m + 1) = Psi f h p (u m) := by
    intro m
    show orbit f h X0 ((m + 1) * (3 * p)) = orbit f h (orbit f h X0 (m * (3 * p))) (3 * p)
    have h1 : (m + 1) * (3 * p) = (3 * m) * p + 3 * p := by
      rw [Nat.add_mul, Nat.one_mul, ← Nat.mul_assoc, Nat.mul_comm m 3, Nat.mul_assoc]
    have h2 : m * (3 * p) = (3 * m) * p := by
      rw [← Nat.mul_assoc, Nat.mul_comm m 3]
    rw [h1, h2, orbit_periodic_shift hh]
  have hu_pos : ∀ m, PosPair (u m) := fun m => orbit_pos hf hh.h_nonneg hPX0 (m * (3 * p))
  let r : Nat → R := fun m => Lambda (u m) Xstar
  have hr_anti : ∀ m, r (m + 1) ≤ r m := by
    intro m
    show Lambda (u (m + 1)) Xstar ≤ Lambda (u m) Xstar
    rw [hu_step m]
    have hnonexp := orbit_nonexpansive hf hh.h_nonneg (hu_pos m) hPXstar (3 * p)
    change Lambda (Psi f h p (u m)) (Psi f h p Xstar) ≤ Lambda (u m) Xstar at hnonexp
    rwa [hPsi_fixed] at hnonexp
  have hr_ge1 : ∀ m, (1 : R) ≤ r m := fun m => Lambda_ge_one (hu_pos m) hPXstar
  rcases monotone_bdd_below_converges r hr_anti 1 hr_ge1 with ⟨r_inf, hr_inf_ge1, hr_inf_le, hr_tend⟩
  have hbox_u : ∀ m, Xstar.1 / r 0 ≤ (u m).1 ∧ (u m).1 ≤ r 0 * Xstar.1 ∧
                     Xstar.2 / r 0 ≤ (u m).2 ∧ (u m).2 ≤ r 0 * Xstar.2 := by
    intro m
    have hm0 : r m ≤ r 0 := by
      induction m with
      | zero => exact CompleteOrderedField.le_refl _
      | succ k ih => exact CompleteOrderedField.le_trans _ _ _ (hr_anti k) ih
    exact Lambda_box (hu_pos m) hPXstar hm0
  have hr0_pos : 0 < r 0 := lt_of_lt_of_le CompleteOrderedField.zero_lt_one (hr_ge1 0)
  rcases bolzano_weierstrass_2d u (Xstar.1 / r 0) (r 0 * Xstar.1) (Xstar.2 / r 0) (r 0 * Xstar.2)
      (fun m => ⟨(hbox_u m).1, (hbox_u m).2.1⟩)
      (fun m => ⟨(hbox_u m).2.2.1, (hbox_u m).2.2.2⟩) with
    ⟨Xhat, hlo1, _, hlo2, _, idx, hidx_mono, hsub⟩
  have hPXhat : PosPair Xhat := ⟨lt_of_lt_of_le (div_pos hPXstar.1 hr0_pos) hlo1,
                                 lt_of_lt_of_le (div_pos hPXstar.2 hr0_pos) hlo2⟩
  have tendsto_comp_cont : ∀ (g : R × R → R), ContinuousAt2 g Xhat →
      Tendsto (fun k => g (u (idx k))) (g Xhat) := by
    intro g hg ε hε
    rcases hg ε hε with ⟨δ, hδ, hgc⟩
    rcases hsub δ hδ with ⟨N, hN⟩
    exact ⟨N, fun k hk => hgc (u (idx k)) (hN k hk).1 (hN k hk).2⟩
  have ht_lam1 : Tendsto (fun k => Lambda (u (idx k)) Xstar) (Lambda Xhat Xstar) :=
    tendsto_comp_cont (fun X => Lambda X Xstar)
      (Lambda_continuous_pair (continuousAt2_fst Xhat) (continuousAt2_snd Xhat)
        (continuousAt2_const Xstar.1 Xhat) (continuousAt2_const Xstar.2 Xhat) hPXhat hPXstar)
  have ht_r1 : Tendsto (fun k => r (idx k)) r_inf := tendsto_subseq hr_tend idx hidx_mono
  have h_lam_hat : Lambda Xhat Xstar = r_inf := tendsto_unique ht_lam1 ht_r1
  have ht_lam2 : Tendsto (fun k => Lambda (Psi f h p (u (idx k))) Xstar) (Lambda (Psi f h p Xhat) Xstar) := by
    have hOc := orbit_continuous hf hh.h_nonneg (3 * p) hPXhat
    have hPPsi : PosPair (Psi f h p Xhat) := orbit_pos hf hh.h_nonneg hPXhat (3 * p)
    exact tendsto_comp_cont (fun X => Lambda (Psi f h p X) Xstar)
      (Lambda_continuous_pair hOc.1 hOc.2 (continuousAt2_const Xstar.1 Xhat) (continuousAt2_const Xstar.2 Xhat) hPPsi hPXstar)
  have ht_r2 : Tendsto (fun k => r (idx k + 1)) r_inf := by
    intro ε hε
    rcases ht_r1 ε hε with ⟨N, hN⟩
    refine ⟨N, fun k hk => ?_⟩
    have h_low : r_inf ≤ r (idx k + 1) := hr_inf_le (idx k + 1)
    have h_hi : r (idx k + 1) ≤ r (idx k) := hr_anti (idx k)
    have hk_lt := (absR_lt_iff.mp (hN k hk)).2
    rw [absR_lt_iff]
    refine ⟨lt_of_lt_of_le (neg_neg_of_pos hε) (sub_nonneg_of_le h_low), ?_⟩
    have h1 := add_lt_add_right hk_lt (-r_inf)
    have hle_sub : r (idx k + 1) - r_inf ≤ r (idx k) - r_inf := by
      rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg]
      exact add_le_add_right h_hi (-r_inf)
    have hsub_lt : r (idx k) - r_inf < ε := (absR_lt_iff.mp (hN k hk)).2
    exact lt_of_le_of_lt hle_sub hsub_lt
  have h_lam_psi : Lambda (Psi f h p Xhat) Xstar = r_inf := by
    have heq : (fun k => Lambda (Psi f h p (u (idx k))) Xstar) = (fun k => r (idx k + 1)) := by
      funext k; rw [← hu_step (idx k)]
    rw [heq] at ht_lam2
    exact tendsto_unique ht_lam2 ht_r2
  have hXhat_eq : Xhat = Xstar := by
    apply Classical.byContradiction; intro hne
    have hp3 : 3 ≤ 3 * p := by have := hh.p_pos; omega
    have hlt := orbit_ge_three_strict_contraction hf hh.h_nonneg hPXhat hPXstar hne hp3
    change Lambda (Psi f h p Xhat) (Psi f h p Xstar) < Lambda Xhat Xstar at hlt
    rw [hPsi_fixed, h_lam_psi, h_lam_hat] at hlt
    exact lt_irrefl _ hlt
  have hr_inf_one : r_inf = 1 := by
    rw [← h_lam_hat, hXhat_eq, Lambda_self hPXstar]
  have hr_to_one : Tendsto r 1 := by rwa [hr_inf_one] at hr_tend
  let d : Nat → R := fun n => Lambda (orbit f h X0 n) (orbit f h Xstar n)
  have hd_anti : ∀ n, d (n + 1) ≤ d n := fun n =>
    step_nonexpansive hf (hh.h_nonneg n) (orbit_pos hf hh.h_nonneg hPX0 n) (orbit_pos hf hh.h_nonneg hPXstar n)
  have hd_ge1 : ∀ n, (1 : R) ≤ d n := fun n =>
    Lambda_ge_one (orbit_pos hf hh.h_nonneg hPX0 n) (orbit_pos hf hh.h_nonneg hPXstar n)
  have hd_sub : ∀ m, d (m * (3 * p)) = r m := by
    intro m
    show Lambda (u m) (orbit f h Xstar (m * (3 * p))) = Lambda (u m) Xstar
    have heq : m * (3 * p) = (3 * m) * p := by rw [← Nat.mul_assoc, Nat.mul_comm m 3]
    rw [heq, orbit_periodic_fixed hh hPhi (3 * m)]
  have hd_to_one : Tendsto d 1 := by
    intro ε hε
    rcases hr_to_one ε hε with ⟨M0, hM0⟩
    refine ⟨M0 * (3 * p), fun n hn => ?_⟩
    have h_low : (1 : R) ≤ d n := hd_ge1 n
    have h_hi : d n ≤ d (M0 * (3 * p)) := by
      clear hM0 h_low
      induction n with
      | zero =>
          have h0 : M0 * (3 * p) = 0 := Nat.eq_zero_of_le_zero hn
          rw [h0]; exact CompleteOrderedField.le_refl _
      | succ k ih =>
          by_cases heq : M0 * (3 * p) = k + 1
          · rw [heq]; exact CompleteOrderedField.le_refl _
          · exact CompleteOrderedField.le_trans _ _ _ (hd_anti k) (ih (by omega))
    rw [hd_sub M0] at h_hi
    have h_lt := (absR_lt_iff.mp (hM0 M0 (Nat.le_refl M0))).2
    rw [absR_lt_iff]
    refine ⟨lt_of_lt_of_le (neg_neg_of_pos hε) (sub_nonneg_of_le h_low), ?_⟩
    have hsub_le : d n - 1 ≤ r M0 - 1 := by
      rw [CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.sub_eq_add_neg]
      exact add_le_add_right h_hi (-1)
    exact lt_of_le_of_lt hsub_le h_lt
  -- Bound Xstar orbit coordinates by Mstar
  let Mstar : R := maxFin (fun j => maxR (orbit f h Xstar j).1 (orbit f h Xstar j).2) p + 1
  have hMstar_pos : 0 < Mstar := by
    have h0 : 0 ≤ maxFin (fun j => maxR (orbit f h Xstar j).1 (orbit f h Xstar j).2) p := maxFin_nonneg _
    exact lt_of_le_of_lt h0 (by simpa [CompleteOrderedField.add_zero] using add_lt_add_left (CompleteOrderedField.zero_lt_one (R := R)) _)
  have hXstar_bd : ∀ n, (orbit f h Xstar n).1 ≤ Mstar ∧ (orbit f h Xstar n).2 ≤ Mstar := by
    intro n
    have hmod_orb : orbit f h Xstar n = orbit f h Xstar (n % p) := by
      have hdiv : n = (n / p) * p + n % p := by
        rw [Nat.mul_comm]; exact (Nat.div_add_mod n p).symm
      have hs : orbit f h Xstar ((n / p) * p + n % p) = orbit f h (orbit f h Xstar ((n / p) * p)) (n % p) :=
        orbit_periodic_shift hh Xstar (n / p) (n % p)
      rw [orbit_periodic_fixed hh hPhi (n / p)] at hs
      calc orbit f h Xstar n = orbit f h Xstar ((n / p) * p + n % p) := by rw [← hdiv]
        _ = orbit f h Xstar (n % p) := hs
    rw [hmod_orb]
    have hle := le_maxFin (h := fun j => maxR (orbit f h Xstar j).1 (orbit f h Xstar j).2) (Nat.mod_lt n hh.p_pos)
    have hle1 : (orbit f h Xstar (n % p)).1 ≤ maxR (orbit f h Xstar (n % p)).1 (orbit f h Xstar (n % p)).2 := le_maxR_left _ _
    have hle2 : (orbit f h Xstar (n % p)).2 ≤ maxR (orbit f h Xstar (n % p)).1 (orbit f h Xstar (n % p)).2 := le_maxR_right _ _
    have hadd1 : ∀ x : R, x ≤ x + 1 := fun x => by
      simpa [CompleteOrderedField.add_zero] using CompleteOrderedField.add_le_add_left (0 : R) 1 (le_of_lt CompleteOrderedField.zero_lt_one) x
    exact ⟨CompleteOrderedField.le_trans _ _ _ hle1 (CompleteOrderedField.le_trans _ _ _ hle (hadd1 _)),
           CompleteOrderedField.le_trans _ _ _ hle2 (CompleteOrderedField.le_trans _ _ _ hle (hadd1 _))⟩
  intro ε hε
  rcases hd_to_one (ε / Mstar) (div_pos hε hMstar_pos) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hdn : d n - 1 < ε / Mstar := (absR_lt_iff.mp (hN n hn)).2
  have h1 : (d n - 1) * (orbit f h Xstar n).1 < ε := by
    have hd_nn : 0 ≤ d n - 1 := sub_nonneg_of_le (hd_ge1 n)
    calc (d n - 1) * (orbit f h Xstar n).1
        ≤ (d n - 1) * Mstar := mul_le_mul_of_nonneg_left (hXstar_bd n).1 hd_nn
      _ < (ε / Mstar) * Mstar := mul_lt_mul_of_pos_right hdn hMstar_pos
      _ = ε := div_mul_cancel (ne_of_gt hMstar_pos)
  have h2 : (d n - 1) * (orbit f h Xstar n).2 < ε := by
    have hd_nn : 0 ≤ d n - 1 := sub_nonneg_of_le (hd_ge1 n)
    calc (d n - 1) * (orbit f h Xstar n).2
        ≤ (d n - 1) * Mstar := mul_le_mul_of_nonneg_left (hXstar_bd n).2 hd_nn
      _ < (ε / Mstar) * Mstar := mul_lt_mul_of_pos_right hdn hMstar_pos
      _ = ε := div_mul_cancel (ne_of_gt hMstar_pos)
  exact Lambda_close_implies_abs_close
    (orbit_pos hf hh.h_nonneg hPX0 n)
    (orbit_pos hf hh.h_nonneg hPXstar n)
    hε (CompleteOrderedField.le_refl (d n)) h1 h2

theorem orbit_nonneg {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} (hh : ∀ n, 0 ≤ h n)
    {X : R × R} (hX : NonnegPair X) (n : Nat) :
    NonnegPair (orbit f h X n) := by
  induction n with
  | zero => exact hX
  | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have h1 : 0 ≤ (orbit f h X k).2 * f (orbit f h X k).1 :=
        mul_nonneg ih.2 (le_of_lt (hf.f_pos _ ih.1))
      show 0 ≤ (orbit f h X k).2 * f (orbit f h X k).1 + h k
      simpa [CompleteOrderedField.zero_add] using add_le_add h1 (hh k)

theorem conjecture_3_6_global_attractivity_nonneg {f : R → R} {b M : R} (hf : StrictContest f b M)
    {h : Nat → R} {p : Nat} (hh : PeriodicStocking h p) :
    ∃ Xstar : R × R, PosPair Xstar ∧ Phi f h p Xstar = Xstar ∧
      (∀ Y : R × R, PosPair Y → Phi f h p Y = Y → Y = Xstar) ∧
      (∀ X0 : R × R, NonnegPair X0 → ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n →
        absR ((orbit f h X0 n).1 - (orbit f h Xstar n).1) < ε ∧
        absR ((orbit f h X0 n).2 - (orbit f h Xstar n).2) < ε) := by
  rcases exists_unique_periodic_solution hf hh with ⟨Xstar, hPXstar, hPhi, huniq⟩
  refine ⟨Xstar, hPXstar, hPhi, huniq, ?_⟩
  intro X0 hNX0 ε hε
  rcases hh.h_nontrivial with ⟨j0, hj0, hj0_pos⟩
  let m0 := j0 + 2
  have hm0_pos : PosPair (orbit f h X0 m0) := by
    have hnn_j0 := orbit_nonneg hf hh.h_nonneg hNX0 j0
    have h1_snd : 0 < (orbit f h X0 (j0 + 1)).2 := by
      change 0 < (orbit f h X0 j0).2 * f (orbit f h X0 j0).1 + h j0
      have hmul : 0 ≤ (orbit f h X0 j0).2 * f (orbit f h X0 j0).1 :=
        mul_nonneg hnn_j0.2 (le_of_lt (hf.f_pos _ hnn_j0.1))
      simpa [CompleteOrderedField.zero_add] using add_lt_add_of_le_of_lt hmul hj0_pos
    have h1_fst_nn : 0 ≤ (orbit f h X0 (j0 + 1)).1 := hnn_j0.2
    refine ⟨h1_snd, ?_⟩
    change 0 < (orbit f h X0 (j0 + 1)).2 * f (orbit f h X0 (j0 + 1)).1 + h (j0 + 1)
    have hmul2 : 0 < (orbit f h X0 (j0 + 1)).2 * f (orbit f h X0 (j0 + 1)).1 :=
      CompleteOrderedField.mul_pos _ _ h1_snd (hf.f_pos _ h1_fst_nn)
    simpa [CompleteOrderedField.add_zero] using add_lt_add_of_lt_of_le hmul2 (hh.h_nonneg (j0 + 1))
  let h' : Nat → R := fun k => h (m0 + k)
  have hh' : PeriodicStocking h' p := by
    refine ⟨hh.p_pos, fun n => hh.h_nonneg (m0 + n), fun n => ?_, ?_⟩
    · show h (m0 + (n + p)) = h (m0 + n)
      have heq : m0 + (n + p) = (m0 + n) + p := by omega
      rw [heq, hh.h_periodic]
    · have hmod : ∀ k, h (k * p + j0) = h j0 := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
            have heq : (k + 1) * p + j0 = (k * p + j0) + p := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            rw [heq, hh.h_periodic, ih]
      let j1 := (p - (m0 % p) + j0) % p
      refine ⟨j1, Nat.mod_lt _ hh.p_pos, ?_⟩
      have hmod_eq : (m0 + j1) % p = j0 := by
        rw [Nat.add_mod m0 j1 p]
        dsimp only [j1]
        rw [Nat.mod_mod]
        have hstep : (m0 % p + (p - m0 % p + j0)) % p = (m0 % p + (p - m0 % p + j0) % p) % p := by
          rw [Nat.add_mod (m0 % p) (p - m0 % p + j0) p, Nat.mod_mod]
        rw [← hstep]
        have hlt : m0 % p < p := Nat.mod_lt m0 hh.p_pos
        have heq : m0 % p + (p - m0 % p + j0) = j0 + p := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hj0]
      have hdiv : m0 + j1 = ((m0 + j1) / p) * p + j0 := by
        rw [Nat.mul_comm, ← hmod_eq]; exact (Nat.div_add_mod (m0 + j1) p).symm
      show 0 < h (m0 + j1)
      rw [hdiv, hmod]
      exact hj0_pos
  let Xstar' := orbit f h Xstar m0
  have hPXstar' : PosPair Xstar' := orbit_pos hf hh.h_nonneg hPXstar m0
  have hPhi' : Phi f h' p Xstar' = Xstar' := by
    unfold Phi
    show orbit f (fun k => h (m0 + k)) (orbit f h Xstar m0) p = orbit f h Xstar m0
    rw [← orbit_add f h Xstar m0 p]
    have heq : m0 + p = p + m0 := by omega
    rw [heq, orbit_add f h Xstar p m0]
    have hP : orbit f h Xstar p = Xstar := hPhi
    rw [hP]
    have hper : ∀ k, h (p + k) = h k := fun k => by rw [Nat.add_comm]; exact hh.h_periodic k
    have heq2 : (fun k => h (p + k)) = h := funext hper
    rw [heq2]
  rcases global_attractivity_pos hf hh' hPXstar' hPhi' hm0_pos ε hε with ⟨N', hN'⟩
  refine ⟨m0 + N', fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = m0 + k := ⟨n - m0, by omega⟩
  rw [orbit_add f h X0 m0 k, orbit_add f h Xstar m0 k]
  exact hN' k (by omega)

/-! ## Section 6: Exact Sharpness Counterexample (Weak Monotonicity of `x * f x` Fails) -/

section SharpnessQ

structure Q where
  num : Int
  den : Int
  hpos : 0 < den
  deriving DecidableEq, Repr

def Q.eqv (a b : Q) : Prop := a.num * b.den = b.num * a.den
instance : DecidableRel Q.eqv := fun a b => inferInstanceAs (Decidable (a.num * b.den = b.num * a.den))

def Q.le (a b : Q) : Prop := a.num * b.den ≤ b.num * a.den
instance : DecidableRel Q.le := fun a b => inferInstanceAs (Decidable (a.num * b.den ≤ b.num * a.den))

def Q.norm (a : Q) : Q :=
  let g := Int.natAbs a.num |>.gcd (Int.natAbs a.den)
  if hg : 0 < g then
    ⟨a.num / (g : Int), a.den / (g : Int), by
      have hd : 0 < a.den := a.hpos
      have hg' : 0 < (g : Int) := by omega
      have hdvd : (g : Int) ∣ a.den := by
        have h1 : g ∣ Int.natAbs a.den := Nat.gcd_dvd_right _ _
        rcases h1 with ⟨k, hk⟩
        refine ⟨(k : Int), ?_⟩
        omega
      have hdiv_pos : 0 < a.den / (g : Int) := Int.ediv_pos_of_pos_of_dvd hd (by omega) hdvd
      exact hdiv_pos⟩
  else a

def Q.add (a b : Q) : Q := Q.norm ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def Q.mul (a b : Q) : Q := Q.norm ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hpos b.hpos⟩
def Q.divPos (a b : Q) (hb : 0 < b.num) : Q := Q.norm ⟨a.num * b.den, a.den * b.num, Int.mul_pos a.hpos hb⟩

def Q.ofNat (n : Nat) : Q := ⟨(n : Int), 1, by omega⟩
def Q.half : Q := ⟨1, 2, by omega⟩
def Q.two : Q := Q.ofNat 2

def f_sharp_Q (x : Q) : Q :=
  if Q.le x Q.half then Q.ofNat 4
  else if h : 0 < x.num then Q.divPos Q.two x h else Q.ofNat 4

def h_sharp_Q (n : Nat) : Q :=
  if n % 3 = 0 then Q.ofNat 3 else Q.ofNat 0

def step_Q (c : Q) (X : Q × Q) : Q × Q :=
  (X.2, Q.add (Q.mul X.2 (f_sharp_Q X.1)) c)

def orbit_Q (X0 : Q × Q) : Nat → Q × Q
  | 0 => X0
  | n + 1 => step_Q (h_sharp_Q n) (orbit_Q X0 n)

theorem orbit_Q_shift6 (X0 : Q × Q) (n : Nat) :
    orbit_Q X0 (6 + n) = orbit_Q (orbit_Q X0 6) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have hmod : h_sharp_Q (6 + k) = h_sharp_Q k := by
        unfold h_sharp_Q
        have heq : (6 + k) % 3 = k % 3 := by omega
        rw [heq]
      show step_Q (h_sharp_Q (6 + k)) (orbit_Q X0 (6 + k)) =
           step_Q (h_sharp_Q k) (orbit_Q (orbit_Q X0 6) k)
      rw [hmod, ih]

theorem sharp_Q_3cycle :
    orbit_Q (Q.ofNat 4, Q.ofNat 2) 3 = (Q.ofNat 4, Q.ofNat 2) := by
  decide

theorem sharp_Q_6cycle :
    orbit_Q (Q.ofNat 2, Q.ofNat 1) 6 = (Q.ofNat 2, Q.ofNat 1) := by
  decide

theorem sharp_Q_6cycle_ne_3cycle :
    orbit_Q (Q.ofNat 2, Q.ofNat 1) 3 ≠ (Q.ofNat 2, Q.ofNat 1) ∧
    (Q.ofNat 2, Q.ofNat 1) ≠ (Q.ofNat 4, Q.ofNat 2) := by
  decide

theorem sharp_Q_6cycle_iter (m : Nat) :
    orbit_Q (Q.ofNat 2, Q.ofNat 1) (6 * m) = (Q.ofNat 2, Q.ofNat 1) := by
  induction m with
  | zero => rfl
  | succ k ih =>
      have heq : 6 * (k + 1) = 6 + 6 * k := by omega
      rw [heq, orbit_Q_shift6, sharp_Q_6cycle, ih]

end SharpnessQ

/-! ### Sharpness Counterexample Inside `CompleteOrderedField R` -/

structure WeakContest (f : R → R) (b M : R) : Prop where
  b_gt_one : (1 : R) < b
  M_pos : (0 : R) < M
  f_pos : ∀ x : R, (0 : R) ≤ x → (0 : R) < f x
  f_zero : f 0 = b
  f_antitone : ∀ x y : R, (0 : R) ≤ x → x ≤ y → f y ≤ f x
  xf_mono : ∀ x y : R, (0 : R) ≤ x → x ≤ y → x * f x ≤ y * f y
  xf_bounded : ∀ x : R, (0 : R) ≤ x → x * f x ≤ M
  f_cont : ContinuousOnPos f

noncomputable def f_sharp_R : R → R :=
  fun x => if x ≤ (1 : R) / natR 2 then natR 4 else natR 2 / x

def h_sharp_R (n : Nat) : R :=
  if n % 3 = 0 then natR 3 else 0

theorem natR_add (a b : Nat) : (natR (a + b) : R) = natR a + natR b := by
  induction b with
  | zero => simp [natR, CompleteOrderedField.add_zero]
  | succ k ih =>
      rw [← Nat.add_assoc, natR, natR, ih, CompleteOrderedField.add_assoc]

theorem natR_mul (a b : Nat) : (natR (a * b) : R) = natR a * natR b := by
  induction b with
  | zero => simp [natR, mul_zero]
  | succ k ih =>
      rw [Nat.mul_succ, natR_add, ih, natR, CompleteOrderedField.left_distrib, CompleteOrderedField.mul_one]

theorem sharp_R_3cycle_and_6cycle :
    WeakContest (f_sharp_R (R := R)) (natR 4) (natR 2) ∧
    PeriodicStocking (h_sharp_R (R := R)) 3 ∧
    orbit (f_sharp_R (R := R)) h_sharp_R (natR 4, natR 2) 3 = (natR 4, natR 2) ∧
    (∀ m : Nat, orbit (f_sharp_R (R := R)) h_sharp_R (natR 2, natR 1) (6 * m) = (natR 2, natR 1)) ∧
    ((natR 2 : R), (natR 1 : R)) ≠ (natR 4, natR 2) := by
  have h1p : (0 : R) < natR 1 := natR_pos (by omega)
  have h2p : (0 : R) < natR 2 := natR_pos (by omega)
  have h3p : (0 : R) < natR 3 := natR_pos (by omega)
  have h4p : (0 : R) < natR 4 := natR_pos (by omega)
  have h8p : (0 : R) < natR 8 := natR_pos (by omega)
  have h_half_pos : (0 : R) < (1 : R) / natR 2 := div_pos CompleteOrderedField.zero_lt_one h2p
  have h_half_lt1 : (1 : R) / natR 2 < natR 1 := by
    rw [div_lt_iff h2p]
    have h1eq : (natR 1 : R) = 1 := by simp [natR, CompleteOrderedField.zero_add]
    have h1lt2 : (1 : R) < natR 2 := by
      have h2eq : (natR 2 : R) = 1 + 1 := by simp [natR, CompleteOrderedField.zero_add]
      rw [h2eq]
      simpa [CompleteOrderedField.add_zero] using add_lt_add_left (CompleteOrderedField.zero_lt_one (R := R)) (1 : R)
    rw [h1eq, CompleteOrderedField.one_mul]
    exact h1lt2
  have h_half_lt2 : (1 : R) / natR 2 < natR 2 := lt_of_lt_of_le h_half_lt1 (natR_mono (by omega))
  have h_half_lt4 : (1 : R) / natR 2 < natR 4 := lt_of_lt_of_le h_half_lt1 (natR_mono (by omega))
  have h_half_lt8 : (1 : R) / natR 2 < natR 8 := lt_of_lt_of_le h_half_lt1 (natR_mono (by omega))
  have hf_val : ∀ {x : R}, (1 : R) / natR 2 < x → f_sharp_R x = natR 2 / x := by
    intro x hx
    unfold f_sharp_R
    simp [not_le_of_gt hx]
  have hf_le : ∀ {x : R}, x ≤ (1 : R) / natR 2 → f_sharp_R x = natR 4 := by
    intro x hx
    unfold f_sharp_R
    simp [hx]
  have h_weak : WeakContest (f_sharp_R (R := R)) (natR 4) (natR 2) := by
    refine ⟨?_, h2p, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h14 : (natR 1 : R) < natR 4 := by
        have h3 : (0 : R) < natR 3 := h3p
        have heq : (natR 4 : R) = natR 1 + natR 3 := natR_add 1 3
        rw [heq]; simpa [CompleteOrderedField.add_zero] using add_lt_add_left h3 (natR 1)
      simpa [natR, CompleteOrderedField.zero_add] using h14
    · intro x _
      unfold f_sharp_R
      split
      · exact h4p
      · next hn => exact div_pos h2p (lt_trans h_half_pos (lt_of_not_ge hn))
    · apply hf_le (le_of_lt h_half_pos)
    · intro x y hx hxy
      by_cases hx1 : x ≤ (1 : R) / natR 2 <;> by_cases hy1 : y ≤ (1 : R) / natR 2
      · rw [hf_le hx1, hf_le hy1]; exact CompleteOrderedField.le_refl _
      · rw [hf_le hx1, hf_val (lt_of_not_ge hy1)]
        have hy_gt : (1 : R) / natR 2 < y := lt_of_not_ge hy1
        have hy_pos : 0 < y := lt_trans h_half_pos hy_gt
        rw [div_le_iff hy_pos]
        have h12 : (1 : R) / natR 2 * natR 4 = natR 2 := by
          rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.one_mul]
          have h4 : (natR 4 : R) = natR 2 * natR 2 := by rw [← natR_mul]
          rw [h4, ← CompleteOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2p), CompleteOrderedField.one_mul]
        calc natR 2 = (1 : R) / natR 2 * natR 4 := h12.symm
          _ ≤ y * natR 4 := mul_le_mul_of_nonneg_right (le_of_lt hy_gt) (le_of_lt h4p)
          _ = natR 4 * y := CompleteOrderedField.mul_comm _ _
      · exact False.elim (hx1 (CompleteOrderedField.le_trans _ _ _ hxy hy1))
      · have hx_gt : (1 : R) / natR 2 < x := lt_of_not_ge hx1
        have hy_gt : (1 : R) / natR 2 < y := lt_of_lt_of_le hx_gt hxy
        rw [hf_val hx_gt, hf_val hy_gt]
        have hxpos : 0 < x := lt_trans h_half_pos hx_gt
        have hypos : 0 < y := lt_trans h_half_pos hy_gt
        rw [div_le_iff hypos]
        have hmul : y * (natR 2 / x) = (natR 2 * y) / x := by
          rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.mul_comm y (natR 2 * x⁻¹),
              CompleteOrderedField.mul_assoc, CompleteOrderedField.mul_comm x⁻¹ y,
              ← CompleteOrderedField.mul_assoc, ← CompleteOrderedField.div_eq_mul_inv]
        rw [CompleteOrderedField.mul_comm (natR 2 / x) y, hmul, le_div_iff hxpos]
        exact mul_le_mul_of_nonneg_left hxy (le_of_lt h2p)
    · intro x y hx hxy
      by_cases hx1 : x ≤ (1 : R) / natR 2 <;> by_cases hy1 : y ≤ (1 : R) / natR 2
      · rw [hf_le hx1, hf_le hy1]
        exact mul_le_mul_of_nonneg_right hxy (le_of_lt h4p)
      · rw [hf_le hx1, hf_val (lt_of_not_ge hy1)]
        have hypos : 0 < y := lt_trans h_half_pos (lt_of_not_ge hy1)
        rw [CompleteOrderedField.mul_comm y (natR 2 / y), div_mul_cancel (ne_of_gt hypos)]
        have h12 : (1 : R) / natR 2 * natR 4 = natR 2 := by
          rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.one_mul]
          have h4 : (natR 4 : R) = natR 2 * natR 2 := by rw [← natR_mul]
          rw [h4, ← CompleteOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2p), CompleteOrderedField.one_mul]
        calc x * natR 4 ≤ (1 : R) / natR 2 * natR 4 := mul_le_mul_of_nonneg_right hx1 (le_of_lt h4p)
          _ = natR 2 := h12
      · exact False.elim (hx1 (CompleteOrderedField.le_trans _ _ _ hxy hy1))
      · have hx_gt : (1 : R) / natR 2 < x := lt_of_not_ge hx1
        have hy_gt : (1 : R) / natR 2 < y := lt_of_lt_of_le hx_gt hxy
        rw [hf_val hx_gt, hf_val hy_gt]
        have hxpos : 0 < x := lt_trans h_half_pos hx_gt
        have hypos : 0 < y := lt_trans h_half_pos hy_gt
        rw [CompleteOrderedField.mul_comm x _, div_mul_cancel (ne_of_gt hxpos),
            CompleteOrderedField.mul_comm y _, div_mul_cancel (ne_of_gt hypos)]
        exact CompleteOrderedField.le_refl _
    · intro x hx
      by_cases hx1 : x ≤ (1 : R) / natR 2
      · rw [hf_le hx1]
        have h12 : (1 : R) / natR 2 * natR 4 = natR 2 := by
          rw [CompleteOrderedField.div_eq_mul_inv, CompleteOrderedField.one_mul]
          have h4 : (natR 4 : R) = natR 2 * natR 2 := by rw [← natR_mul]
          rw [h4, ← CompleteOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2p), CompleteOrderedField.one_mul]
        calc x * natR 4 ≤ (1 : R) / natR 2 * natR 4 := mul_le_mul_of_nonneg_right hx1 (le_of_lt h4p)
          _ = natR 2 := h12
      · have hx_gt : (1 : R) / natR 2 < x := lt_of_not_ge hx1
        rw [hf_val hx_gt, CompleteOrderedField.mul_comm x _, div_mul_cancel (ne_of_gt (lt_trans h_half_pos hx_gt))]
        exact CompleteOrderedField.le_refl _
    · intro x hx ε hε
      let half := (1 : R) / natR 2
      cases lt_trichotomy x half with
      | inl hxlt =>
          refine ⟨half - x, sub_pos_of_lt hxlt, fun y hy hdiff => ?_⟩
          have hy_lt : y < half := by
            have h1 := (absR_lt_iff.mp hdiff).2
            have h2 := add_lt_add_right h1 x
            rwa [sub_add_cancel, sub_add_cancel] at h2
          rw [hf_le (le_of_lt hxlt), hf_le (le_of_lt hy_lt), sub_self, absR_zero]
          exact hε
      | inr hrest =>
          cases hrest with
          | inl hxeq =>
              subst hxeq
              have hinv : ContinuousAt2 (fun Z : R × R => natR 2 / Z.1) (half, 0) :=
                continuousAt2_div (continuousAt2_const (natR 2) (half, 0)) (continuousAt2_fst (half, 0)) h_half_pos
              rcases hinv ε hε with ⟨δ, hδ, hdc⟩
              refine ⟨δ, hδ, fun y hy hdiff => ?_⟩
              by_cases hy1 : y ≤ half
              · rw [hf_le (CompleteOrderedField.le_refl _), hf_le hy1, sub_self, absR_zero]
                exact hε
              · rw [hf_le (CompleteOrderedField.le_refl _), hf_val (lt_of_not_ge hy1)]
                have heq4 : natR 4 = natR 2 / half := by
                  apply eq_of_mul_right_cancel (ne_of_gt h_half_pos)
                  rw [div_mul_cancel (ne_of_gt h_half_pos)]
                  have h12 : natR 4 * half = natR 2 := by
                    dsimp only [half]
                    rw [CompleteOrderedField.mul_comm, CompleteOrderedField.div_eq_mul_inv,
                        CompleteOrderedField.one_mul]
                    have h4 : (natR 4 : R) = natR 2 * natR 2 := by rw [← natR_mul]
                    rw [h4, ← CompleteOrderedField.mul_assoc, inv_mul_cancel (ne_of_gt h2p), CompleteOrderedField.one_mul]
                  exact h12
                rw [heq4]
                exact hdc (y, 0) hdiff (by simpa [sub_self, absR_zero] using hδ)
          | inr hxgt =>
              have hinv : ContinuousAt2 (fun Z : R × R => natR 2 / Z.1) (x, 0) :=
                continuousAt2_div (continuousAt2_const (natR 2) (x, 0)) (continuousAt2_fst (x, 0)) hx
              rcases hinv ε hε with ⟨δ, hδ, hdc⟩
              let δ' := minR δ (x - half)
              have hδ' : 0 < δ' := minR_pos hδ (sub_pos_of_lt hxgt)
              refine ⟨δ', hδ', fun y hy hdiff => ?_⟩
              have hy_gt : half < y := by
                have h1 := (absR_lt_iff.mp (lt_of_lt_of_le hdiff (minR_le_right _ _))).1
                have h2 := add_lt_add_right h1 x
                rw [sub_add_cancel] at h2
                have hlhs : -(x - half) + x = half := by
                  rw [neg_sub, CompleteOrderedField.sub_eq_add_neg, CompleteOrderedField.add_assoc,
                      neg_add_cancel, CompleteOrderedField.add_zero]
                rwa [hlhs] at h2
              rw [hf_val hxgt, hf_val hy_gt]
              exact hdc (y, 0) (lt_of_lt_of_le hdiff (minR_le_left _ _)) (by simpa [sub_self, absR_zero] using hδ)
  have h_stock : PeriodicStocking (h_sharp_R (R := R)) 3 := by
    refine ⟨by omega, fun n => ?_, fun n => ?_, ⟨0, by omega, ?_⟩⟩
    · unfold h_sharp_R; split
      · exact le_of_lt h3p
      · exact CompleteOrderedField.le_refl _
    · unfold h_sharp_R
      have heq : (n + 3) % 3 = n % 3 := by omega
      rw [heq]
    · unfold h_sharp_R; simp; exact h3p
  have hmul_div : ∀ {a b : R}, 0 < a → a * (b / a) = b := by
    intro a b ha
    rw [CompleteOrderedField.mul_comm, div_mul_cancel (ne_of_gt ha)]
  have h1_4_2 : (natR 2 : R) * (natR 2 / natR 4) = natR 1 := by
    apply eq_of_mul_right_cancel (ne_of_gt h4p)
    rw [CompleteOrderedField.mul_assoc, div_mul_cancel (ne_of_gt h4p), ← natR_mul, ← natR_mul]
  have h2_8_1 : (natR 4 : R) * (natR 2 / natR 1) = natR 8 := by
    apply eq_of_mul_right_cancel (ne_of_gt h1p)
    rw [CompleteOrderedField.mul_assoc, div_mul_cancel (ne_of_gt h1p), ← natR_mul, ← natR_mul]
  have h8_4_4 : (natR 8 : R) * (natR 2 / natR 4) = natR 4 := by
    apply eq_of_mul_right_cancel (ne_of_gt h4p)
    rw [CompleteOrderedField.mul_assoc, div_mul_cancel (ne_of_gt h4p), ← natR_mul, ← natR_mul]
  have h4_8_1 : (natR 4 : R) * (natR 2 / natR 8) = natR 1 := by
    apply eq_of_mul_right_cancel (ne_of_gt h8p)
    rw [CompleteOrderedField.mul_assoc, div_mul_cancel (ne_of_gt h8p), ← natR_mul, ← natR_mul]
  have h2_4_4 : (natR 2 : R) * (natR 2 / natR 4) = natR 1 := h1_4_2
  have hh0 : h_sharp_R (R := R) 0 = natR 3 := by unfold h_sharp_R; simp
  have hh1 : h_sharp_R (R := R) 1 = 0 := by unfold h_sharp_R; simp
  have hh2 : h_sharp_R (R := R) 2 = 0 := by unfold h_sharp_R; simp
  have hh3 : h_sharp_R (R := R) 3 = natR 3 := by unfold h_sharp_R; simp
  have hh4 : h_sharp_R (R := R) 4 = 0 := by unfold h_sharp_R; simp
  have hh5 : h_sharp_R (R := R) 5 = 0 := by unfold h_sharp_R; simp
  have h4_2_4 : (natR 4 : R) * (natR 2 / natR 4) = natR 2 := hmul_div h4p
  have h3cyc : orbit (f_sharp_R (R := R)) h_sharp_R (natR 4, natR 2) 3 = (natR 4, natR 2) := by
    have t1 : step (f_sharp_R (R := R)) (h_sharp_R 0) (natR 4, natR 2) = (natR 2, natR 4) := by
      simp only [step, hh0, hf_val h_half_lt4, h1_4_2]
      rw [← natR_add]
    have t2 : step (f_sharp_R (R := R)) (h_sharp_R 1) (natR 2, natR 4) = (natR 4, natR 4) := by
      simp only [step, hh1, hf_val h_half_lt2, CompleteOrderedField.add_zero,
                 div_self (ne_of_gt h2p), CompleteOrderedField.mul_one]
    have t3 : step (f_sharp_R (R := R)) (h_sharp_R 2) (natR 4, natR 4) = (natR 4, natR 2) := by
      simp only [step, hh2, hf_val h_half_lt4, CompleteOrderedField.add_zero, h4_2_4]
    show step f_sharp_R (h_sharp_R 2) (step f_sharp_R (h_sharp_R 1) (step f_sharp_R (h_sharp_R 0) (natR 4, natR 2))) = (natR 4, natR 2)
    rw [t1, t2, t3]
  have h6cyc : orbit (f_sharp_R (R := R)) h_sharp_R (natR 2, natR 1) 6 = (natR 2, natR 1) := by
    have s1 : step (f_sharp_R (R := R)) (h_sharp_R 0) (natR 2, natR 1) = (natR 1, natR 4) := by
      simp only [step, hh0, hf_val h_half_lt2, div_self (ne_of_gt h2p), CompleteOrderedField.mul_one]
      rw [← natR_add]
    have s2 : step (f_sharp_R (R := R)) (h_sharp_R 1) (natR 1, natR 4) = (natR 4, natR 8) := by
      simp only [step, hh1, hf_val h_half_lt1, CompleteOrderedField.add_zero, h2_8_1]
    have s3 : step (f_sharp_R (R := R)) (h_sharp_R 2) (natR 4, natR 8) = (natR 8, natR 4) := by
      simp only [step, hh2, hf_val h_half_lt4, CompleteOrderedField.add_zero, h8_4_4]
    have s4 : step (f_sharp_R (R := R)) (h_sharp_R 3) (natR 8, natR 4) = (natR 4, natR 4) := by
      simp only [step, hh3, hf_val h_half_lt8, h4_8_1]
      rw [← natR_add]
    have s5 : step (f_sharp_R (R := R)) (h_sharp_R 4) (natR 4, natR 4) = (natR 4, natR 2) := by
      simp only [step, hh4, hf_val h_half_lt4, CompleteOrderedField.add_zero, h4_2_4]
    have s6 : step (f_sharp_R (R := R)) (h_sharp_R 5) (natR 4, natR 2) = (natR 2, natR 1) := by
      simp only [step, hh5, hf_val h_half_lt4, CompleteOrderedField.add_zero, h1_4_2]
    show step f_sharp_R (h_sharp_R 5) (step f_sharp_R (h_sharp_R 4) (step f_sharp_R (h_sharp_R 3)
         (step f_sharp_R (h_sharp_R 2) (step f_sharp_R (h_sharp_R 1) (step f_sharp_R (h_sharp_R 0) (natR 2, natR 1)))))) = (natR 2, natR 1)
    rw [s1, s2, s3, s4, s5, s6]
  refine ⟨h_weak, h_stock, h3cyc, ?_, ?_⟩
  · intro m
    induction m with
    | zero => rfl
    | succ k ih =>
        have heq : 6 * (k + 1) = 6 + 6 * k := by omega
        rw [heq, orbit_add]
        have hper6 : (fun j => h_sharp_R (R := R) (6 + j)) = h_sharp_R := by
          funext j; unfold h_sharp_R
          have : (6 + j) % 3 = j % 3 := by omega
          rw [this]
        rw [hper6, h6cyc, ih]
  · intro heq
    have h24 : (natR 2 : R) = natR 4 := congrArg Prod.fst heq
    have hlt : (natR 2 : R) < natR 4 := by
      have heq4 : (natR 4 : R) = natR 2 + natR 2 := natR_add 2 2
      rw [heq4]; simpa [CompleteOrderedField.add_zero] using add_lt_add_left h2p (natR 2)
    exact ne_of_lt hlt h24

end Model

end HLTH20022


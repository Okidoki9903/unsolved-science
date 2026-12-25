/-!
# Generalized Branciari Metrics: Resolution of Open Problem 5 and Open Problem 6 (Part 1)

This file provides a self-contained, pure Lean 4 (`Init`-only) formalization resolving:
1. **Open Problem 5** of A. Kostić, *Generalized Branciari Metrics: Fixed Point Results and
   Open Problems*, Eur. J. Pure Appl. Math. 18 (4) (2025), Article 7116:
   - **Banach Fixed Point Theorem** on complete ν-g.B.m.s. for all ν ≥ 2 and all q ∈ [0, 1).
   - **Kannan Fixed Point Theorem** on complete ν-g.B.m.s. for all ν ≥ 2 and all q ∈ [0, 1/ν).
   - **Sharp Counterexample** showing the Kannan Fixed Point Theorem FAILS on complete
     ν-g.B.m.s. for every ν ≥ 3 and every q ∈ [1/ν, 1/2) (indeed every q ∈ [1/ν, 1)).
2. **Open Problem 6 (Part 1)** of Kostić (2025):
   - Disproof of metrizability (and Hausdorffness) of 3-g.B.m.s. (and every ν-g.B.m.s. for ν ≥ 2).

All results are proved polymorphically over any `ArchimedeanOrderedField R` (which includes ℝ
and ℚ), and we also construct an explicit inhabitant `QRat` of `ArchimedeanOrderedField`.
-/

namespace GenBranciari

/-! ## Section 1: Archimedean Ordered Fields -/

class ArchimedeanOrderedField (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_assoc : ∀ a b c : R, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : R, add a b = add b a
  zero_add : ∀ a : R, add zero a = a
  add_left_neg : ∀ a : R, add (neg a) a = zero
  mul_assoc : ∀ a b c : R, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : R, mul a b = mul b a
  one_mul : ∀ a : R, mul one a = a
  left_distrib : ∀ a b c : R, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : R, a ≠ zero → mul a (inv a) = one
  inv_zero : inv zero = zero
  le_refl : ∀ a : R, le a a
  le_trans : ∀ a b c : R, le a b → le b c → le a c
  le_antisymm : ∀ a b : R, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ a b c : R, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : R, le zero a → le zero b → le zero (mul a b)
  zero_lt_one : lt zero one
  archimedean : ∀ x : R, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section FieldOps

variable {R : Type u} [F : ArchimedeanOrderedField R]

def fzero : R := F.zero
def fone : R := F.one
def fadd (a b : R) : R := F.add a b
def fneg (a : R) : R := F.neg a
def fsub (a b : R) : R := fadd a (fneg b)
def fmul (a b : R) : R := F.mul a b
def finv (a : R) : R := F.inv a
def fdiv (a b : R) : R := fmul a (finv b)
def fle (a b : R) : Prop := F.le a b
def flt (a b : R) : Prop := F.lt a b

def fofNat : Nat → R
  | 0 => fzero
  | n + 1 => fadd (fofNat n) fone

def fpow (a : R) : Nat → R
  | 0 => fone
  | n + 1 => fmul (fpow a n) a

theorem fadd_assoc (a b c : R) : fadd (fadd a b) c = fadd a (fadd b c) := F.add_assoc a b c
theorem fadd_comm (a b : R) : fadd a b = fadd b a := F.add_comm a b
theorem fzero_add (a : R) : fadd fzero a = a := F.zero_add a
theorem fadd_zero (a : R) : fadd a fzero = a := by rw [fadd_comm, fzero_add]
theorem fadd_left_neg (a : R) : fadd (fneg a) a = fzero := F.add_left_neg a
theorem fadd_right_neg (a : R) : fadd a (fneg a) = fzero := by rw [fadd_comm, fadd_left_neg]
theorem fsub_self (a : R) : fsub a a = fzero := fadd_right_neg a
theorem fadd_sub_cancel (a b : R) : fsub (fadd a b) b = a := by
  unfold fsub; rw [fadd_assoc, fadd_right_neg, fadd_zero]
theorem fsub_add_cancel (a b : R) : fadd (fsub a b) b = a := by
  unfold fsub; rw [fadd_assoc, fadd_left_neg, fadd_zero]
theorem fsub_zero (a : R) : fsub a fzero = a := by
  unfold fsub
  have h : fneg (fzero : R) = fzero := by
    have h1 := fadd_right_neg (fzero : R)
    rw [fzero_add] at h1; exact h1
  rw [h, fadd_zero]

theorem fmul_assoc (a b c : R) : fmul (fmul a b) c = fmul a (fmul b c) := F.mul_assoc a b c
theorem fmul_comm (a b : R) : fmul a b = fmul b a := F.mul_comm a b
theorem fone_mul (a : R) : fmul fone a = a := F.one_mul a
theorem fmul_one (a : R) : fmul a fone = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : R) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) :=
  F.left_distrib a b c
theorem fright_distrib (a b c : R) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : R} (h : fadd c a = fadd c b) : a = b := by
  have h1 := congrArg (fadd (fneg c)) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fmul_zero (a : R) : fmul a fzero = fzero := by
  have h : fadd (fmul a fzero) (fmul a fzero) = fadd (fmul a fzero) fzero := by
    rw [← fleft_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : R) : fmul fzero a = fzero := by rw [fmul_comm, fmul_zero]

theorem fneg_mul (a b : R) : fmul (fneg a) b = fneg (fmul a b) := by
  apply fadd_left_cancel (c := fmul a b)
  rw [← fright_distrib, fadd_right_neg, fzero_mul, fadd_right_neg]

theorem fmul_neg (a b : R) : fmul a (fneg b) = fneg (fmul a b) := by
  rw [fmul_comm, fneg_mul, fmul_comm]

theorem fleft_distrib_sub (a b c : R) : fmul a (fsub b c) = fsub (fmul a b) (fmul a c) := by
  unfold fsub; rw [fleft_distrib, fmul_neg]

theorem fright_distrib_sub (a b c : R) : fmul (fsub a b) c = fsub (fmul a c) (fmul b c) := by
  unfold fsub; rw [fright_distrib, fneg_mul]

theorem fmul_inv_cancel {a : R} (ha : a ≠ fzero) : fmul a (finv a) = fone :=
  F.mul_inv_cancel a ha

theorem finv_mul_cancel {a : R} (ha : a ≠ fzero) : fmul (finv a) a = fone := by
  rw [fmul_comm]; exact fmul_inv_cancel ha

theorem fdiv_mul_cancel {a b : R} (hb : b ≠ fzero) : fmul (fdiv a b) b = a := by
  unfold fdiv; rw [fmul_assoc, finv_mul_cancel hb, fmul_one]

theorem fmul_div_cancel {a b : R} (hb : b ≠ fzero) : fdiv (fmul a b) b = a := by
  unfold fdiv; rw [fmul_assoc, fmul_inv_cancel hb, fmul_one]

theorem fle_refl (a : R) : fle a a := F.le_refl a
theorem fle_trans {a b c : R} : fle a b → fle b c → fle a c := F.le_trans a b c
theorem fle_antisymm {a b : R} : fle a b → fle b a → a = b := F.le_antisymm a b
theorem fle_total (a b : R) : fle a b ∨ fle b a := F.le_total a b
theorem flt_iff {a b : R} : flt a b ↔ (fle a b ∧ ¬ fle b a) := F.lt_iff_le_not_le a b
theorem fle_of_lt {a b : R} (h : flt a b) : fle a b := (flt_iff.mp h).1
theorem fne_of_lt {a b : R} (h : flt a b) : a ≠ b := by
  intro heq; subst heq; exact (flt_iff.mp h).2 (fle_refl a)
theorem flt_irrefl (a : R) : ¬ flt a a := fun h => fne_of_lt h rfl
theorem fnot_le_of_lt {a b : R} (h : flt a b) : ¬ fle b a := (flt_iff.mp h).2
theorem fnot_lt_of_le {a b : R} (h : fle a b) : ¬ flt b a := fun hlt => (flt_iff.mp hlt).2 h
theorem flt_of_not_le {a b : R} (h : ¬ fle a b) : flt b a := by
  rcases fle_total a b with hab | hba
  · exact False.elim (h hab)
  · exact flt_iff.mpr ⟨hba, h⟩

theorem flt_trans {a b c : R} (h1 : flt a b) (h2 : flt b c) : flt a c := by
  rw [flt_iff] at *
  exact ⟨fle_trans h1.1 h2.1, fun hca => h1.2 (fle_trans h2.1 hca)⟩

theorem flt_of_le_of_lt {a b c : R} (h1 : fle a b) (h2 : flt b c) : flt a c := by
  rw [flt_iff] at *
  exact ⟨fle_trans h1 h2.1, fun hca => h2.2 (fle_trans hca h1)⟩

theorem flt_of_lt_of_le {a b c : R} (h1 : flt a b) (h2 : fle b c) : flt a c := by
  rw [flt_iff] at *
  exact ⟨fle_trans h1.1 h2, fun hca => h1.2 (fle_trans h2 hca)⟩

theorem fadd_le_add_left {a b : R} (h : fle a b) (c : R) : fle (fadd c a) (fadd c b) :=
  F.add_le_add_left a b c h

theorem fadd_le_add_right {a b : R} (h : fle a b) (c : R) : fle (fadd a c) (fadd b c) := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_le_add_left h c

theorem fadd_le_add {a b c d : R} (h1 : fle a b) (h2 : fle c d) : fle (fadd a c) (fadd b d) :=
  fle_trans (fadd_le_add_right h1 c) (fadd_le_add_left h2 b)

theorem fadd_lt_add_left {a b : R} (h : flt a b) (c : R) : flt (fadd c a) (fadd c b) := by
  rw [flt_iff] at *
  refine ⟨fadd_le_add_left h.1 c, fun hle => h.2 ?_⟩
  have h1 := fadd_le_add_left hle (fneg c)
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_lt_add_right {a b : R} (h : flt a b) (c : R) : flt (fadd a c) (fadd b c) := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_lt_add_left h c

theorem fadd_lt_add {a b c d : R} (h1 : flt a b) (h2 : flt c d) : flt (fadd a c) (fadd b d) :=
  flt_trans (fadd_lt_add_right h1 c) (fadd_lt_add_left h2 b)

theorem fsub_nonneg {a b : R} : fle fzero (fsub a b) ↔ fle b a := by
  constructor
  · intro h
    have h1 := fadd_le_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1; exact h1
  · intro h
    have h1 := fadd_le_add_right h (fneg b)
    rw [fadd_right_neg] at h1; exact h1

theorem fsub_pos {a b : R} : flt fzero (fsub a b) ↔ flt b a := by
  constructor
  · intro h
    have h1 := fadd_lt_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1; exact h1
  · intro h
    have h1 := fadd_lt_add_right h (fneg b)
    rw [fadd_right_neg] at h1; exact h1

theorem fle_sub_iff {a b c : R} : fle a (fsub b c) ↔ fle (fadd a c) b := by
  constructor
  · intro h
    have h1 := fadd_le_add_right h c
    rw [fsub_add_cancel] at h1; exact h1
  · intro h
    have h1 := fadd_le_add_right h (fneg c)
    rw [fadd_assoc, fadd_right_neg, fadd_zero] at h1; exact h1

theorem fsub_le_iff {a b c : R} : fle (fsub a b) c ↔ fle a (fadd c b) := by
  constructor
  · intro h
    have h1 := fadd_le_add_right h b
    rw [fsub_add_cancel] at h1; exact h1
  · intro h
    have h1 := fadd_le_add_right h (fneg b)
    rw [fadd_assoc, fadd_right_neg, fadd_zero] at h1; exact h1

theorem fmul_nonneg {a b : R} (ha : fle fzero a) (hb : fle fzero b) : fle fzero (fmul a b) :=
  F.mul_nonneg a b ha hb

theorem fmul_le_mul_of_nonneg_left {a b c : R} (h : fle a b) (hc : fle fzero c) :
    fle (fmul c a) (fmul c b) := by
  rw [← fsub_nonneg, ← fleft_distrib_sub]
  exact fmul_nonneg hc (fsub_nonneg.mpr h)

theorem fmul_le_mul_of_nonneg_right {a b c : R} (h : fle a b) (hc : fle fzero c) :
    fle (fmul a c) (fmul b c) := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_le_mul_of_nonneg_left h hc

theorem fzero_lt_one : flt (fzero : R) fone := F.zero_lt_one
theorem fzero_le_one : fle (fzero : R) fone := fle_of_lt fzero_lt_one

theorem fmul_pos {a b : R} (ha : flt fzero a) (hb : flt fzero b) : flt fzero (fmul a b) := by
  rw [flt_iff]
  refine ⟨fmul_nonneg (fle_of_lt ha) (fle_of_lt hb), fun hle => ?_⟩
  have hzero : fmul a b = fzero := fle_antisymm hle (fmul_nonneg (fle_of_lt ha) (fle_of_lt hb))
  have ha0 : a ≠ fzero := fun h => fne_of_lt ha h.symm
  have hb0 : b ≠ fzero := fun h => fne_of_lt hb h.symm
  have h1 := congrArg (fmul (finv a)) hzero
  rw [← fmul_assoc, finv_mul_cancel ha0, fone_mul, fmul_zero] at h1
  exact hb0 h1

theorem fmul_lt_mul_of_pos_left {a b c : R} (h : flt a b) (hc : flt fzero c) :
    flt (fmul c a) (fmul c b) := by
  rw [← fsub_pos, ← fleft_distrib_sub]
  exact fmul_pos hc (fsub_pos.mpr h)

theorem fmul_lt_mul_of_pos_right {a b c : R} (h : flt a b) (hc : flt fzero c) :
    flt (fmul a c) (fmul b c) := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_lt_mul_of_pos_left h hc

theorem finv_pos {a : R} (ha : flt fzero a) : flt fzero (finv a) := by
  apply flt_of_not_le
  intro hle
  have hneg : fle fzero (fneg (finv a)) := by
    have h1 := fadd_le_add_right hle (fneg (finv a))
    rw [fzero_add, fadd_right_neg] at h1; exact h1
  have hprod : fle fzero (fmul a (fneg (finv a))) := fmul_nonneg (fle_of_lt ha) hneg
  rw [fmul_neg, fmul_inv_cancel (fun h => fne_of_lt ha h.symm)] at hprod
  have h1 := fadd_le_add_right hprod fone
  rw [fzero_add, fadd_left_neg] at h1
  exact fnot_le_of_lt fzero_lt_one h1

theorem fdiv_pos {a b : R} (ha : flt fzero a) (hb : flt fzero b) : flt fzero (fdiv a b) :=
  fmul_pos ha (finv_pos hb)

theorem fdiv_nonneg {a b : R} (ha : fle fzero a) (hb : flt fzero b) : fle fzero (fdiv a b) :=
  fmul_nonneg ha (fle_of_lt (finv_pos hb))

theorem fle_div_iff {a b c : R} (hc : flt fzero c) : fle a (fdiv b c) ↔ fle (fmul a c) b := by
  have hc0 : c ≠ fzero := fun h => fne_of_lt hc h.symm
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hc)
    rw [fdiv_mul_cancel hc0] at h1; exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hc))
    rw [fmul_assoc, fmul_inv_cancel hc0, fmul_one] at h1; exact h1

theorem fdiv_le_iff {a b c : R} (hc : flt fzero c) : fle (fdiv a c) b ↔ fle a (fmul b c) := by
  have hc0 : c ≠ fzero := fun h => fne_of_lt hc h.symm
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hc)
    rw [fdiv_mul_cancel hc0] at h1; exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hc))
    rw [fmul_assoc, fmul_inv_cancel hc0, fmul_one] at h1; exact h1

theorem fdiv_lt_iff {a b c : R} (hc : flt fzero c) : flt (fdiv a c) b ↔ flt a (fmul b c) := by
  have hc0 : c ≠ fzero := fun h => fne_of_lt hc h.symm
  constructor
  · intro h
    have h1 := fmul_lt_mul_of_pos_right h hc
    rw [fdiv_mul_cancel hc0] at h1; exact h1
  · intro h
    have h1 := fmul_lt_mul_of_pos_right h (finv_pos hc)
    rw [fmul_assoc, fmul_inv_cancel hc0, fmul_one] at h1; exact h1

theorem fofNat_nonneg (n : Nat) : fle fzero (fofNat n : R) := by
  induction n with
  | zero => exact fle_refl _
  | succ k ih =>
    change fle fzero (fadd (fofNat k) fone)
    rw [← fzero_add (fzero : R)]
    exact fadd_le_add ih fzero_le_one

theorem fofNat_pos {n : Nat} (hn : 0 < n) : flt fzero (fofNat n : R) := by
  cases n with
  | zero => omega
  | succ k =>
    change flt fzero (fadd (fofNat k) fone)
    have h1 := fadd_lt_add_left (fzero_lt_one (R := R)) (fofNat k)
    rw [fadd_zero] at h1
    exact flt_of_le_of_lt (fofNat_nonneg k) h1

theorem fofNat_add (m n : Nat) : fofNat (m + n) = fadd (fofNat m : R) (fofNat n) := by
  induction n with
  | zero => simp [fofNat, fadd_zero]
  | succ k ih =>
    rw [Nat.add_succ]
    change fadd (fofNat (m + k)) fone = fadd (fofNat m) (fadd (fofNat k) fone)
    rw [ih, fadd_assoc]

theorem fofNat_mono {m n : Nat} (h : m ≤ n) : fle (fofNat m : R) (fofNat n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fofNat_add]
  have h1 := fadd_le_add_left (fofNat_nonneg (R := R) k) (fofNat m)
  rw [fadd_zero] at h1; exact h1

theorem fofNat_two_eq : (fofNat 2 : R) = fadd fone fone := by
  simp [fofNat, fzero_add]

theorem ftwo_mul (a : R) : fmul (fofNat 2) a = fadd a a := by
  rw [fofNat_two_eq, fright_distrib, fone_mul]

theorem fpow_nonneg {a : R} (ha : fle fzero a) (n : Nat) : fle fzero (fpow a n) := by
  induction n with
  | zero => exact fzero_le_one
  | succ k ih => exact fmul_nonneg ih ha

theorem fpow_pos {a : R} (ha : flt fzero a) (n : Nat) : flt fzero (fpow a n) := by
  induction n with
  | zero => exact fzero_lt_one
  | succ k ih => exact fmul_pos ih ha

theorem fpow_add (a : R) (m n : Nat) : fpow a (m + n) = fmul (fpow a m) (fpow a n) := by
  induction n with
  | zero => simp [fpow, fmul_one]
  | succ k ih =>
    rw [Nat.add_succ]
    change fmul (fpow a (m + k)) a = fmul (fpow a m) (fmul (fpow a k) a)
    rw [ih, fmul_assoc]

theorem fpow_mul (a : R) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => simp [fpow]
  | succ k ih =>
    rw [Nat.mul_succ, fpow_add, ih]; rfl

theorem fpow_le_one {a : R} (ha0 : fle fzero a) (ha1 : fle a fone) (n : Nat) :
    fle (fpow a n) fone := by
  induction n with
  | zero => exact fle_refl _
  | succ k ih =>
    change fle (fmul (fpow a k) a) fone
    have h1 := fmul_le_mul_of_nonneg_right ih ha0
    rw [fone_mul] at h1
    exact fle_trans h1 ha1

theorem fpow_lt_one {a : R} (ha0 : fle fzero a) (ha1 : flt a fone) {n : Nat} (hn : 0 < n) :
    flt (fpow a n) fone := by
  cases n with
  | zero => omega
  | succ k =>
    change flt (fmul (fpow a k) a) fone
    have hk : fle (fpow a k) fone := fpow_le_one ha0 (fle_of_lt ha1) k
    have h1 := fmul_le_mul_of_nonneg_right hk ha0
    rw [fone_mul] at h1
    exact flt_of_le_of_lt h1 ha1

theorem fpow_anti {a : R} (ha0 : fle fzero a) (ha1 : fle a fone) {m n : Nat} (h : m ≤ n) :
    fle (fpow a n) (fpow a m) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [fpow_add]
  have h1 := fmul_le_mul_of_nonneg_left (fpow_le_one ha0 ha1 k) (fpow_nonneg ha0 m)
  rw [fmul_one] at h1; exact h1

/-- Bernoulli's inequality: `(1 + h)^n ≥ 1 + n * h` for `h ≥ 0`. -/
theorem bernoulli_ineq {h : R} (hh : fle fzero h) (n : Nat) :
    fle (fadd fone (fmul (fofNat n) h)) (fpow (fadd fone h) n) := by
  induction n with
  | zero =>
    simp [fpow, fofNat, fzero_mul, fadd_zero]
    exact fle_refl _
  | succ k ih =>
    have h1h : fle fzero (fadd fone h) := by
      rw [← fzero_add (fzero : R)]; exact fadd_le_add fzero_le_one hh
    have step1 := fmul_le_mul_of_nonneg_right ih h1h
    have expand : fmul (fadd fone (fmul (fofNat k) h)) (fadd fone h) =
        fadd (fadd fone (fmul (fofNat (k + 1)) h)) (fmul (fofNat k) (fmul h h)) := by
      change fmul (fadd fone (fmul (fofNat k) h)) (fadd fone h) =
        fadd (fadd fone (fmul (fadd (fofNat k) fone) h)) (fmul (fofNat k) (fmul h h))
      rw [fleft_distrib, fright_distrib, fright_distrib, fone_mul, fmul_one, fone_mul,
          fright_distrib, fone_mul, fmul_assoc]
      rw [fadd_assoc fone, fadd_assoc fone, ← fadd_assoc (fmul (fofNat k) h)]
    have hsq : fle fzero (fmul (fofNat k) (fmul h h)) :=
      fmul_nonneg (fofNat_nonneg k) (fmul_nonneg hh hh)
    have step0 : fle (fadd fone (fmul (fofNat (k + 1)) h))
        (fadd (fadd fone (fmul (fofNat (k + 1)) h)) (fmul (fofNat k) (fmul h h))) := by
      have := fadd_le_add_left hsq (fadd fone (fmul (fofNat (k + 1)) h))
      rw [fadd_zero] at this; exact this
    rw [← expand] at step0
    exact fle_trans step0 step1

theorem fpow_inv (a : R) (ha : a ≠ fzero) (n : Nat) :
    fmul (fpow a n) (fpow (finv a) n) = fone := by
  induction n with
  | zero => simp [fpow, fone_mul]
  | succ k ih =>
    change fmul (fmul (fpow a k) a) (fmul (fpow (finv a) k) (finv a)) = fone
    rw [fmul_assoc (fpow a k), ← fmul_assoc a, fmul_comm a (fpow (finv a) k),
        fmul_assoc (fpow (finv a) k), fmul_inv_cancel ha, fmul_one, ih]

private theorem fofNat_eq_rec (n : Nat) :
    (fofNat n : R) = Nat.rec F.zero (fun _ acc => F.add acc F.one) n := by
  induction n with
  | zero => rfl
  | succ k ih => exact congrArg (fun x => F.add x F.one) ih

/-- Geometric decay: for `0 ≤ q < 1` and `ε > 0`, `q^n < ε` for all sufficiently large `n`. -/
theorem fpow_lt_of_lt_one {q : R} (hq0 : fle fzero q) (hq1 : flt q fone)
    {ε : R} (hε : flt fzero ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → flt (fpow q n) ε := by
  by_cases hqz : q = fzero
  · subst hqz
    refine ⟨1, fun n hn => ?_⟩
    cases n with
    | zero => omega
    | succ k =>
      change flt (fmul (fpow fzero k) fzero) ε
      rw [fmul_zero]; exact hε
  · have hqpos : flt fzero q := flt_iff.mpr ⟨hq0, fun hle => hqz (fle_antisymm hle hq0)⟩
    have hinv_gt : flt fone (finv q) := by
      have h1 := fmul_lt_mul_of_pos_right hq1 (finv_pos hqpos)
      rw [fmul_inv_cancel hqz, fone_mul] at h1; exact h1
    let h := fsub (finv q) fone
    have hh_pos : flt fzero h := fsub_pos.mpr hinv_gt
    have h1h : fadd fone h = finv q := by
      rw [fadd_comm]; exact fsub_add_cancel (finv q) fone
    obtain ⟨N, hN⟩ := F.archimedean (fdiv (finv ε) h)
    rw [← fofNat_eq_rec N] at hN
    have hN' : flt (finv ε) (fmul (fofNat N) h) := (fdiv_lt_iff hh_pos).mp hN
    refine ⟨N, fun n hn => ?_⟩
    have hNn : fle (fofNat N : R) (fofNat n) := fofNat_mono hn
    have hbern := bernoulli_ineq (fle_of_lt hh_pos) n
    rw [h1h] at hbern
    have hge1 : flt (finv ε) (fpow (finv q) n) := by
      have h1 := fmul_le_mul_of_nonneg_right hNn (fle_of_lt hh_pos)
      have h2 := flt_of_lt_of_le hN' h1
      have h3 : flt (fmul (fofNat n) h) (fadd fone (fmul (fofNat n) h)) := by
        have := fadd_lt_add_right (fzero_lt_one (R := R)) (fmul (fofNat n) h)
        rw [fzero_add] at this; exact this
      exact flt_of_lt_of_le (flt_trans h2 h3) hbern
    have hqnp : flt fzero (fpow q n) := fpow_pos hqpos n
    have hmul := fmul_lt_mul_of_pos_left hge1 hqnp
    rw [fpow_inv q hqz n] at hmul
    have hmul2 := fmul_lt_mul_of_pos_right hmul hε
    rw [fmul_assoc, finv_mul_cancel (fun h0 => fne_of_lt hε h0.symm), fmul_one, fone_mul] at hmul2
    exact hmul2

/-- Finite sum over `Fin m`. -/
def finSum : {m : Nat} → (Fin m → R) → R
  | 0, _ => fzero
  | _ + 1, f => fadd (finSum (fun i => f i.castSucc)) (f (Fin.last _))

theorem finSum_nonneg {m : Nat} {f : Fin m → R} (hf : ∀ i, fle fzero (f i)) :
    fle fzero (finSum f) := by
  induction m with
  | zero => exact fle_refl _
  | succ k ih =>
    change fle fzero (fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)))
    rw [← fzero_add (fzero : R)]
    exact fadd_le_add (ih (fun i => hf i.castSucc)) (hf (Fin.last k))

theorem finSum_le_finSum {m : Nat} {f g : Fin m → R} (h : ∀ i, fle (f i) (g i)) :
    fle (finSum f) (finSum g) := by
  induction m with
  | zero => exact fle_refl _
  | succ k ih =>
    exact fadd_le_add (ih (fun i => h i.castSucc)) (h (Fin.last k))

theorem finSum_add {m : Nat} (f g : Fin m → R) :
    finSum (fun i => fadd (f i) (g i)) = fadd (finSum f) (finSum g) := by
  induction m with
  | zero => simp [finSum, fzero_add]
  | succ k ih =>
    change fadd (finSum (fun i => fadd (f i.castSucc) (g i.castSucc)))
      (fadd (f (Fin.last k)) (g (Fin.last k))) =
      fadd (fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)))
           (fadd (finSum (fun i => g i.castSucc)) (g (Fin.last k)))
    rw [ih]
    rw [fadd_assoc, ← fadd_assoc (finSum (fun i => g i.castSucc)),
        fadd_comm (finSum (fun i => g i.castSucc)) (f (Fin.last k)),
        fadd_assoc (f (Fin.last k)), ← fadd_assoc]

theorem finSum_mul_left {m : Nat} (c : R) (f : Fin m → R) :
    finSum (fun i => fmul c (f i)) = fmul c (finSum f) := by
  induction m with
  | zero => simp [finSum, fmul_zero]
  | succ k ih =>
    change fadd (finSum (fun i => fmul c (f i.castSucc))) (fmul c (f (Fin.last k))) =
      fmul c (fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)))
    rw [ih, fleft_distrib]

theorem finSum_const (m : Nat) (c : R) :
    finSum (fun _ : Fin m => c) = fmul (fofNat m) c := by
  induction m with
  | zero => simp [finSum, fofNat, fzero_mul]
  | succ k ih =>
    change fadd (finSum (fun _ : Fin k => c)) c = fmul (fadd (fofNat k) fone) c
    rw [ih, fright_distrib, fone_mul]

theorem le_finSum_of_mem {m : Nat} {f : Fin m → R} (hf : ∀ i, fle fzero (f i)) (j : Fin m) :
    fle (f j) (finSum f) := by
  induction m with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    by_cases hlast : j.val = k
    · have hj : j = Fin.last k := Fin.ext hlast
      rw [hj]
      change fle (f (Fin.last k)) (fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)))
      have h1 := fadd_le_add_right (finSum_nonneg (fun i => hf i.castSucc)) (f (Fin.last k))
      rw [fzero_add] at h1; exact h1
    · have hlt : j.val < k := by omega
      let j' : Fin k := ⟨j.val, hlt⟩
      have hj : j = j'.castSucc := Fin.ext rfl
      rw [hj]
      change fle (f j'.castSucc) (fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)))
      have h1 := ih (fun i => hf i.castSucc) j'
      have h2 := fadd_le_add_left (hf (Fin.last k)) (finSum (fun i => f i.castSucc))
      rw [fadd_zero] at h2
      exact fle_trans h1 h2

theorem finSum_succ_first {m : Nat} (f : Fin (m + 1) → R) :
    finSum f = fadd (f ⟨0, Nat.zero_lt_succ m⟩) (finSum (fun i : Fin m => f i.succ)) := by
  induction m with
  | zero =>
    simp [finSum, fzero_add, fadd_zero]
  | succ k ih =>
    change fadd (finSum (fun i : Fin (k + 1) => f i.castSucc)) (f (Fin.last (k + 1))) =
      fadd (f ⟨0, by omega⟩) (fadd (finSum (fun i : Fin k => f i.succ.castSucc)) (f (Fin.last (k + 1))))
    rw [ih (fun i => f i.castSucc), fadd_assoc]
    rfl

theorem finSum_eq_zero {m : Nat} {f : Fin m → R} (hf : ∀ i, f i = fzero) : finSum f = fzero := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change fadd (finSum (fun i => f i.castSucc)) (f (Fin.last k)) = fzero
    rw [ih (fun i => hf i.castSucc), hf (Fin.last k), fzero_add]

theorem finSum_congr {m : Nat} {f g : Fin m → R} (h : ∀ i, f i = g i) : finSum f = finSum g := by
  have : f = g := funext h
  rw [this]

end FieldOps

/-! ### Concrete Inhabitant: The Rational Numbers `QRat` -/

private theorem int_ofNat_mul (m n : Nat) : Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := rfl
private theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n := by
  exact Int.ofNat_lt.mpr h
private theorem int_ofNat_nonneg (n : Nat) : (0 : Int) ≤ Int.ofNat n := Int.natCast_nonneg n
private theorem int_ofNat_one : Int.ofNat 1 = (1 : Int) := rfl
private theorem int_ofNat_toNat {z : Int} (h : 0 ≤ z) : Int.ofNat z.toNat = z := Int.toNat_of_nonneg h

structure QRatRep where
  num : Int
  den : Nat
  den_pos : 0 < den

def qratEquiv (a b : QRatRep) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem qratEquiv_refl (a : QRatRep) : qratEquiv a a := rfl

theorem qratEquiv_symm {a b : QRatRep} (h : qratEquiv a b) : qratEquiv b a := h.symm

theorem qratEquiv_trans {a b c : QRatRep} (h1 : qratEquiv a b) (h2 : qratEquiv b c) :
    qratEquiv a c := by
  unfold qratEquiv at *
  have hbd : (Int.ofNat b.den : Int) ≠ 0 := by
    have := int_ofNat_pos b.den_pos; omega
  have h3 : (a.num * Int.ofNat c.den) * Int.ofNat b.den =
            (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc (a.num * Int.ofNat c.den) * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd h3

instance qratSetoid : Setoid QRatRep where
  r := qratEquiv
  iseqv := ⟨qratEquiv_refl, qratEquiv_symm, qratEquiv_trans⟩

abbrev QRat : Type := Quotient qratSetoid

def qZero : QRat := Quotient.mk qratSetoid ⟨0, 1, Nat.zero_lt_one⟩
def qOne : QRat := Quotient.mk qratSetoid ⟨1, 1, Nat.zero_lt_one⟩

def qAddRep (a b : QRatRep) : QRatRep :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den,
   Nat.mul_pos a.den_pos b.den_pos⟩

def qNegRep (a : QRatRep) : QRatRep := ⟨-a.num, a.den, a.den_pos⟩

def qMulRep (a b : QRatRep) : QRatRep :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def qInvRep (a : QRatRep) : QRatRep :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.toNat, by omega⟩
  else if h2 : a.num < 0 then ⟨-Int.ofNat a.den, (-a.num).toNat, by omega⟩
  else ⟨0, 1, Nat.zero_lt_one⟩

def qLeRep (a b : QRatRep) : Prop :=
  a.num * Int.ofNat b.den ≤ b.num * Int.ofNat a.den

private theorem int_mul_cancel_pos {x y d : Int} (hd : 0 < d) (h : x * d ≤ y * d) : x ≤ y := by
  by_cases hxy : x ≤ y
  · exact hxy
  · have hyx : y < x := Int.not_le.mp hxy
    have hdiff : 0 < (x - y) * d := Int.mul_pos (Int.sub_pos.mpr hyx) hd
    rw [Int.sub_mul] at hdiff
    omega

theorem qAdd_wd (a1 b1 a2 b2 : QRatRep) (ha : qratEquiv a1 a2) (hb : qratEquiv b1 b2) :
    Quotient.mk qratSetoid (qAddRep a1 b1) = Quotient.mk qratSetoid (qAddRep a2 b2) := by
  apply Quotient.sound
  show (a1.num * Int.ofNat b1.den + b1.num * Int.ofNat a1.den) * Int.ofNat (a2.den * b2.den) =
       (a2.num * Int.ofNat b2.den + b2.num * Int.ofNat a2.den) * Int.ofNat (a1.den * b1.den)
  have hc1 : Int.ofNat (a2.den * b2.den) = Int.ofNat a2.den * Int.ofNat b2.den := int_ofNat_mul _ _
  have hc2 : Int.ofNat (a1.den * b1.den) = Int.ofNat a1.den * Int.ofNat b1.den := int_ofNat_mul _ _
  rw [hc1, hc2, Int.add_mul, Int.add_mul]
  unfold qratEquiv at ha hb
  have t1 : a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
            a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by
            rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b1.den), ← Int.mul_assoc]
      _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
      _ = a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b1.den), Int.mul_left_comm (Int.ofNat a1.den),
                ← Int.mul_assoc]
  have t2 : b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
            b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
    calc b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
        = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a2.den), Int.mul_left_comm (Int.ofNat a1.den),
                ← Int.mul_assoc]
      _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
      _ = b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
            rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a1.den), Int.mul_left_comm (Int.ofNat b1.den),
                ← Int.mul_assoc, Int.mul_comm (Int.ofNat b1.den)]
  rw [t1, t2]

theorem qNeg_wd (a1 a2 : QRatRep) (ha : qratEquiv a1 a2) :
    Quotient.mk qratSetoid (qNegRep a1) = Quotient.mk qratSetoid (qNegRep a2) := by
  apply Quotient.sound
  show -a1.num * Int.ofNat a2.den = -a2.num * Int.ofNat a1.den
  rw [Int.neg_mul, Int.neg_mul, ha]

theorem qMul_wd (a1 b1 a2 b2 : QRatRep) (ha : qratEquiv a1 a2) (hb : qratEquiv b1 b2) :
    Quotient.mk qratSetoid (qMulRep a1 b1) = Quotient.mk qratSetoid (qMulRep a2 b2) := by
  apply Quotient.sound
  show (a1.num * b1.num) * Int.ofNat (a2.den * b2.den) =
       (a2.num * b2.num) * Int.ofNat (a1.den * b1.den)
  rw [int_ofNat_mul, int_ofNat_mul]
  unfold qratEquiv at ha hb
  calc a1.num * b1.num * (Int.ofNat a2.den * Int.ofNat b2.den)
      = (a1.num * Int.ofNat a2.den) * (b1.num * Int.ofNat b2.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm b1.num, ← Int.mul_assoc]
    _ = (a2.num * Int.ofNat a1.den) * (b2.num * Int.ofNat b1.den) := by rw [ha, hb]
    _ = a2.num * b2.num * (Int.ofNat a1.den * Int.ofNat b1.den) := by
          rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a1.den), ← Int.mul_assoc]

theorem qInv_wd (a1 a2 : QRatRep) (ha : qratEquiv a1 a2) :
    Quotient.mk qratSetoid (qInvRep a1) = Quotient.mk qratSetoid (qInvRep a2) := by
  apply Quotient.sound
  unfold qInvRep qratEquiv at *
  have hd1 : (0 : Int) < Int.ofNat a1.den := int_ofNat_pos a1.den_pos
  have hd2 : (0 : Int) < Int.ofNat a2.den := int_ofNat_pos a2.den_pos
  by_cases h1 : a1.num > 0
  · have h2 : a2.num > 0 := by
      have hp : 0 < a1.num * Int.ofNat a2.den := Int.mul_pos h1 hd2
      rw [ha] at hp
      by_cases hle : a2.num ≤ 0
      · have : a2.num * Int.ofNat a1.den ≤ 0 := by
          have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1); exact this
        omega
      · omega
    simp only [h1, h2, ↓reduceDIte]
    show Int.ofNat a1.den * Int.ofNat a2.num.toNat = Int.ofNat a2.den * Int.ofNat a1.num.toNat
    have he1 : Int.ofNat a1.num.toNat = a1.num := int_ofNat_toNat (Int.le_of_lt h1)
    have he2 : Int.ofNat a2.num.toNat = a2.num := int_ofNat_toNat (Int.le_of_lt h2)
    rw [he1, he2, Int.mul_comm (Int.ofNat a1.den), Int.mul_comm (Int.ofNat a2.den), ha]
  · by_cases h1n : a1.num < 0
    · have h2 : ¬ (a2.num > 0) := by
        intro hp
        have hpos : 0 < a2.num * Int.ofNat a1.den := Int.mul_pos hp hd1
        rw [← ha] at hpos
        have hneg : a1.num * Int.ofNat a2.den ≤ 0 :=
          Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1n) (Int.le_of_lt hd2)
        omega
      have h2n : a2.num < 0 := by
        have hneg : a1.num * Int.ofNat a2.den < 0 :=
          Int.mul_neg_of_neg_of_pos h1n hd2
        rw [ha] at hneg
        by_cases hge : 0 ≤ a2.num
        · have : 0 ≤ a2.num * Int.ofNat a1.den := Int.mul_nonneg hge (Int.le_of_lt hd1)
          omega
        · omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      show -Int.ofNat a1.den * Int.ofNat (-a2.num).toNat =
           -Int.ofNat a2.den * Int.ofNat (-a1.num).toNat
      have he1 : Int.ofNat (-a1.num).toNat = -a1.num := int_ofNat_toNat (by omega)
      have he2 : Int.ofNat (-a2.num).toNat = -a2.num := int_ofNat_toNat (by omega)
      rw [he1, he2, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm (Int.ofNat a1.den), Int.mul_comm (Int.ofNat a2.den), ha]
    · have h1z : a1.num = 0 := by omega
      have h2z : a2.num = 0 := by
        rw [h1z, Int.zero_mul] at ha
        rcases Int.mul_eq_zero.mp ha.symm with h | h
        · exact h
        · omega
      have h2 : ¬ (a2.num > 0) := by omega
      have h2n : ¬ (a2.num < 0) := by omega
      simp only [h1, h1n, h2, h2n, ↓reduceDIte]
      rfl

theorem qLe_wd (a1 b1 a2 b2 : QRatRep) (ha : qratEquiv a1 a2) (hb : qratEquiv b1 b2) :
    qLeRep a1 b1 = qLeRep a2 b2 := by
  apply propext
  unfold qLeRep qratEquiv at *
  have hd1 : (0 : Int) < Int.ofNat a1.den := int_ofNat_pos a1.den_pos
  have hd2 : (0 : Int) < Int.ofNat a2.den := int_ofNat_pos a2.den_pos
  have hb1 : (0 : Int) < Int.ofNat b1.den := int_ofNat_pos b1.den_pos
  have hb2 : (0 : Int) < Int.ofNat b2.den := int_ofNat_pos b2.den_pos
  constructor
  · intro h
    apply int_mul_cancel_pos (Int.mul_pos hd1 hb1)
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd2 hb2))
    have hl : a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) =
              a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) := by
      calc a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den)
          = (a2.num * Int.ofNat a1.den) * (Int.ofNat b2.den * Int.ofNat b1.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b2.den), ← Int.mul_assoc]
        _ = (a1.num * Int.ofNat a2.den) * (Int.ofNat b2.den * Int.ofNat b1.den) := by rw [← ha]
        _ = a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b2.den), Int.mul_left_comm (Int.ofNat a2.den),
                  ← Int.mul_assoc]
    have hr : b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) =
              b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) := by
      calc b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den)
          = (b2.num * Int.ofNat b1.den) * (Int.ofNat a2.den * Int.ofNat a1.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a1.den), Int.mul_left_comm (Int.ofNat a2.den),
                  ← Int.mul_assoc]
        _ = (b1.num * Int.ofNat b2.den) * (Int.ofNat a2.den * Int.ofNat a1.den) := by rw [← hb]
        _ = b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a2.den), Int.mul_left_comm (Int.ofNat b2.den),
                  ← Int.mul_assoc, Int.mul_comm (Int.ofNat b2.den)]
    rw [hl, hr]; exact hmul
  · intro h
    apply int_mul_cancel_pos (Int.mul_pos hd2 hb2)
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos hd1 hb1))
    have hl : a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
              a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
      calc a1.num * Int.ofNat b1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
          = (a1.num * Int.ofNat a2.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by
              rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat b1.den), ← Int.mul_assoc]
        _ = (a2.num * Int.ofNat a1.den) * (Int.ofNat b1.den * Int.ofNat b2.den) := by rw [ha]
        _ = a2.num * Int.ofNat b2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b1.den), Int.mul_left_comm (Int.ofNat a1.den),
                  ← Int.mul_assoc]
    have hr : b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den) =
              b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
      calc b1.num * Int.ofNat a1.den * (Int.ofNat a2.den * Int.ofNat b2.den)
          = (b1.num * Int.ofNat b2.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a2.den), Int.mul_left_comm (Int.ofNat a1.den),
                  ← Int.mul_assoc]
        _ = (b2.num * Int.ofNat b1.den) * (Int.ofNat a1.den * Int.ofNat a2.den) := by rw [hb]
        _ = b2.num * Int.ofNat a2.den * (Int.ofNat a1.den * Int.ofNat b1.den) := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a1.den), Int.mul_left_comm (Int.ofNat b1.den),
                  ← Int.mul_assoc, Int.mul_comm (Int.ofNat b1.den)]
    rw [hl, hr]; exact hmul

def qAdd : QRat → QRat → QRat := Quotient.lift₂ (fun a b => Quotient.mk qratSetoid (qAddRep a b)) qAdd_wd
def qNeg : QRat → QRat := Quotient.lift (fun a => Quotient.mk qratSetoid (qNegRep a)) qNeg_wd
def qMul : QRat → QRat → QRat := Quotient.lift₂ (fun a b => Quotient.mk qratSetoid (qMulRep a b)) qMul_wd
def qInv : QRat → QRat := Quotient.lift (fun a => Quotient.mk qratSetoid (qInvRep a)) qInv_wd
def qLe : QRat → QRat → Prop := Quotient.lift₂ qLeRep qLe_wd
def qLt (a b : QRat) : Prop := qLe a b ∧ ¬ qLe b a

private theorem qNat_eq (n : Nat) :
    Nat.rec qZero (fun _ acc => qAdd acc qOne) n =
    Quotient.mk qratSetoid ⟨Int.ofNat n, 1, Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change qAdd (Nat.rec qZero (fun _ acc => qAdd acc qOne) k) qOne = _
    rw [ih]
    apply Quotient.sound
    show (Int.ofNat k * Int.ofNat 1 + 1 * Int.ofNat 1) * Int.ofNat 1 =
         Int.ofNat (k + 1) * Int.ofNat (1 * 1)
    simp only [Nat.mul_one, int_ofNat_one, Int.mul_one]
    exact (Int.natCast_add k 1).symm

instance : ArchimedeanOrderedField QRat where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  le := qLe
  lt := qLt
  add_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
    apply Quotient.sound
    show ((a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat c.den +
          c.num * Int.ofNat (a.den * b.den)) * Int.ofNat (a.den * (b.den * c.den)) =
         (a.num * Int.ofNat (b.den * c.den) +
          (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) * Int.ofNat a.den) *
         Int.ofNat (a.den * b.den * c.den)
    rw [Nat.mul_assoc a.den b.den c.den]
    apply congrArg (· * Int.ofNat (a.den * (b.den * c.den)))
    rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul, Int.add_assoc,
        Int.mul_assoc a.num, Int.mul_assoc b.num, Int.mul_assoc b.num,
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat c.den),
        Int.mul_assoc c.num,
        Int.mul_comm (Int.ofNat a.den) (Int.ofNat b.den)]
  add_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun a b => ?_)
    apply Quotient.sound
    show (a.num * Int.ofNat b.den + b.num * Int.ofNat a.den) * Int.ofNat (b.den * a.den) =
         (b.num * Int.ofNat a.den + a.num * Int.ofNat b.den) * Int.ofNat (a.den * b.den)
    rw [Int.add_comm, Nat.mul_comm b.den a.den]
  zero_add := by
    intro a; refine Quotient.inductionOn a (fun a => ?_)
    apply Quotient.sound
    show (0 * Int.ofNat a.den + a.num * Int.ofNat 1) * Int.ofNat a.den =
         a.num * Int.ofNat (1 * a.den)
    simp [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul]
  add_left_neg := by
    intro a; refine Quotient.inductionOn a (fun a => ?_)
    apply Quotient.sound
    show (-a.num * Int.ofNat a.den + a.num * Int.ofNat a.den) * Int.ofNat 1 =
         0 * Int.ofNat (a.den * a.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul]
  mul_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
    apply Quotient.sound
    show a.num * b.num * c.num * Int.ofNat (a.den * (b.den * c.den)) =
         a.num * (b.num * c.num) * Int.ofNat (a.den * b.den * c.den)
    rw [Int.mul_assoc a.num b.num c.num, Nat.mul_assoc]
  mul_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun a b => ?_)
    apply Quotient.sound
    show a.num * b.num * Int.ofNat (b.den * a.den) = b.num * a.num * Int.ofNat (a.den * b.den)
    rw [Int.mul_comm a.num b.num, Nat.mul_comm b.den a.den]
  one_mul := by
    intro a; refine Quotient.inductionOn a (fun a => ?_)
    apply Quotient.sound
    show 1 * a.num * Int.ofNat a.den = a.num * Int.ofNat (1 * a.den)
    simp [Int.one_mul, Nat.one_mul]
  left_distrib := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun a b c => ?_)
    apply Quotient.sound
    show a.num * (b.num * Int.ofNat c.den + c.num * Int.ofNat b.den) *
         Int.ofNat (a.den * b.den * (a.den * c.den)) =
         (a.num * b.num * Int.ofNat (a.den * c.den) + a.num * c.num * Int.ofNat (a.den * b.den)) *
         Int.ofNat (a.den * (b.den * c.den))
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    simp only [int_ofNat_mul]
    have t1 : a.num * (b.num * Int.ofNat c.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * b.num * (Int.ofNat a.den * Int.ofNat c.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
      simp only [Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat a.den),
          Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat b.den)]
      congr 1
      rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat c.den)]
      congr 1
      rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den)]
    have t2 : a.num * (c.num * Int.ofNat b.den) *
              (Int.ofNat a.den * Int.ofNat b.den * (Int.ofNat a.den * Int.ofNat c.den)) =
              a.num * c.num * (Int.ofNat a.den * Int.ofNat b.den) *
              (Int.ofNat a.den * (Int.ofNat b.den * Int.ofNat c.den)) := by
      simp only [Int.mul_assoc]
      congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den)]
      congr 1; congr 1
      rw [Int.mul_left_comm (Int.ofNat b.den) (Int.ofNat a.den)]
    rw [t1, t2]
  zero_ne_one := by
    intro h
    have h1 := Quotient.exact h
    show False
    unfold qratEquiv at h1
    change (0 : Int) * 1 = 1 * 1 at h1
    omega
  mul_inv_cancel := by
    intro a; refine Quotient.inductionOn a (fun a ha => ?_)
    have hnum : a.num ≠ 0 := by
      intro hz; apply ha; apply Quotient.sound
      show a.num * Int.ofNat 1 = 0 * Int.ofNat a.den
      rw [hz]; simp
    apply Quotient.sound
    unfold qInvRep
    by_cases hp : a.num > 0
    · simp only [hp, ↓reduceDIte]
      show a.num * Int.ofNat a.den * Int.ofNat 1 = 1 * Int.ofNat (a.den * a.num.toNat)
      rw [int_ofNat_mul, Int.one_mul, int_ofNat_one, Int.mul_one]
      have : Int.ofNat a.num.toNat = a.num := int_ofNat_toNat (Int.le_of_lt hp)
      rw [this, Int.mul_comm]
    · have hn : a.num < 0 := by omega
      simp only [hp, hn, ↓reduceDIte]
      show a.num * -Int.ofNat a.den * Int.ofNat 1 = 1 * Int.ofNat (a.den * (-a.num).toNat)
      rw [int_ofNat_mul, Int.one_mul, int_ofNat_one, Int.mul_one]
      have : Int.ofNat (-a.num).toNat = -a.num := int_ofNat_toNat (by omega)
      rw [this, Int.mul_neg, Int.mul_neg, Int.mul_comm]
  inv_zero := rfl
  le_refl := by
    intro a; refine Quotient.inductionOn a (fun a => Int.le_refl _)
  le_trans := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun a b c h1 h2 => ?_)
    show a.num * Int.ofNat c.den ≤ c.num * Int.ofNat a.den
    have hbd : (0 : Int) < Int.ofNat b.den := int_ofNat_pos b.den_pos
    apply int_mul_cancel_pos hbd
    have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt (int_ofNat_pos c.den_pos))
    have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt (int_ofNat_pos a.den_pos))
    have eq1 : a.num * Int.ofNat c.den * Int.ofNat b.den =
               a.num * Int.ofNat b.den * Int.ofNat c.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
    have eq2 : b.num * Int.ofNat a.den * Int.ofNat c.den =
               b.num * Int.ofNat c.den * Int.ofNat a.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
    have eq3 : c.num * Int.ofNat b.den * Int.ofNat a.den =
               c.num * Int.ofNat a.den * Int.ofNat b.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
    rw [eq1]; rw [eq2] at h1'; rw [eq3] at h2'
    exact Int.le_trans h1' h2'
  le_antisymm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun a b h1 h2 => ?_)
    apply Quotient.sound
    exact Int.le_antisymm h1 h2
  le_total := by
    intro a b; refine Quotient.inductionOn₂ a b (fun a b => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun a b c h => ?_)
    show (c.num * Int.ofNat a.den + a.num * Int.ofNat c.den) * Int.ofNat (c.den * b.den) ≤
         (c.num * Int.ofNat b.den + b.num * Int.ofNat c.den) * Int.ofNat (c.den * a.den)
    rw [int_ofNat_mul, int_ofNat_mul, Int.add_mul, Int.add_mul]
    have eqc : c.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat b.den) =
               c.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat a.den) := by
      rw [Int.mul_assoc, Int.mul_left_comm (Int.ofNat a.den), Int.mul_comm (Int.ofNat a.den),
          ← Int.mul_left_comm (Int.ofNat b.den), ← Int.mul_assoc]
    rw [eqc]
    apply Int.add_le_add_left
    have hcc : (0 : Int) ≤ Int.ofNat c.den * Int.ofNat c.den :=
      Int.mul_nonneg (int_ofNat_nonneg _) (int_ofNat_nonneg _)
    have hm := Int.mul_le_mul_of_nonneg_right h hcc
    have e1 : a.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat b.den) =
              a.num * Int.ofNat b.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (Int.ofNat c.den) (Int.ofNat b.den),
          Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat b.den)]
    have e2 : b.num * Int.ofNat c.den * (Int.ofNat c.den * Int.ofNat a.den) =
              b.num * Int.ofNat a.den * (Int.ofNat c.den * Int.ofNat c.den) := by
      simp only [Int.mul_assoc]; congr 1
      rw [Int.mul_comm (Int.ofNat c.den) (Int.ofNat a.den),
          Int.mul_left_comm (Int.ofNat c.den) (Int.ofNat a.den)]
    rw [e1, e2]; exact hm
  mul_nonneg := by
    intro a b; refine Quotient.inductionOn₂ a b (fun a b ha hb => ?_)
    show 0 * Int.ofNat (a.den * b.den) ≤ a.num * b.num * Int.ofNat 1
    have ha' : 0 ≤ a.num := by
      change 0 * Int.ofNat a.den ≤ a.num * Int.ofNat 1 at ha
      simp only [Int.zero_mul, int_ofNat_one, Int.mul_one] at ha; exact ha
    have hb' : 0 ≤ b.num := by
      change 0 * Int.ofNat b.den ≤ b.num * Int.ofNat 1 at hb
      simp only [Int.zero_mul, int_ofNat_one, Int.mul_one] at hb; exact hb
    simp only [Int.zero_mul, int_ofNat_one, Int.mul_one]
    exact Int.mul_nonneg ha' hb'
  zero_lt_one := by
    constructor
    · show 0 * Int.ofNat 1 ≤ 1 * Int.ofNat 1
      simp only [int_ofNat_one]; omega
    · show ¬ (1 * Int.ofNat 1 ≤ 0 * Int.ofNat 1)
      simp only [int_ofNat_one]; omega
  archimedean := by
    intro x; refine Quotient.inductionOn x (fun a => ?_)
    refine ⟨a.num.toNat + 1, ?_⟩
    have hqn : Nat.rec qZero (fun _ acc => qAdd acc qOne) (a.num.toNat + 1) =
        Quotient.mk qratSetoid ⟨Int.ofNat (a.num.toNat + 1), 1, Nat.zero_lt_one⟩ :=
      qNat_eq (a.num.toNat + 1)
    change qLt (Quotient.mk qratSetoid a) (Nat.rec qZero (fun _ acc => qAdd acc qOne) (a.num.toNat + 1))
    rw [hqn]
    have hd : 1 ≤ Int.ofNat a.den := Int.ofNat_le.mpr a.den_pos
    have h1 : a.num < Int.ofNat (a.num.toNat + 1) := by
      have hle : a.num ≤ Int.ofNat a.num.toNat := Int.self_le_toNat a.num
      have hsucc : Int.ofNat (a.num.toNat + 1) = Int.ofNat a.num.toNat + 1 := Int.natCast_add _ 1
      omega
    have h2 : Int.ofNat (a.num.toNat + 1) ≤ Int.ofNat (a.num.toNat + 1) * Int.ofNat a.den := by
      have hm := Int.mul_le_mul_of_nonneg_left hd (int_ofNat_nonneg (a.num.toNat + 1))
      rw [Int.mul_one] at hm; exact hm
    constructor
    · show a.num * Int.ofNat 1 ≤ Int.ofNat (a.num.toNat + 1) * Int.ofNat a.den
      simp only [int_ofNat_one, Int.mul_one]
      exact Int.le_trans (Int.le_of_lt h1) h2
    · show ¬ (Int.ofNat (a.num.toNat + 1) * Int.ofNat a.den ≤ a.num * Int.ofNat 1)
      simp only [int_ofNat_one, Int.mul_one]
      omega

/-! ## Section 2: ν-Generalized Branciari Metric Spaces (Kostić 2025, Definition 2.1 & (ν-iii)) -/

/-- The upper-triangular double sum `∑_{0 ≤ i < j < m} f i j`. -/
def upperSum {R : Type u} [ArchimedeanOrderedField R] {m : Nat} (f : Fin m → Fin m → R) : R :=
  finSum (fun i : Fin m => finSum (fun j : Fin m => if i.val < j.val then f i j else fzero))

/-- A ν-generalized Branciari metric space (ν-g.B.m.s.) as defined in Kostić (2025),
    Section 4, Open Problem 5 (extending Definition 2.1 from ν = 2 to general ν ≥ 2). -/
structure NuGBMS (R : Type u) [ArchimedeanOrderedField R] (nu : Nat) (X : Type v) where
  d : X → X → R
  nonneg : ∀ x y : X, fle fzero (d x y)
  eq_zero_iff : ∀ x y : X, d x y = fzero ↔ x = y
  symm : ∀ x y : X, d x y = d y x
  poly_ineq : ∀ (pts : Fin (nu + 2) → X),
    (∀ i j : Fin nu, i ≠ j → pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨j.val + 1, by omega⟩) →
    (∀ i : Fin nu, pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨0, by omega⟩ ∧
                   pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨nu + 1, by omega⟩) →
    fle (fmul (fofNat 2) (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)))
        (upperSum (fun i j => d (pts i) (pts j)))

section NuGBMSBasics

variable {R : Type u} [ArchimedeanOrderedField R] {nu : Nat} {X : Type v}

def ConvergesTo (S : NuGBMS R nu X) (seq : Nat → X) (a : X) : Prop :=
  ∀ ε : R, flt fzero ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → flt (S.d (seq n) a) ε

def IsCauchy (S : NuGBMS R nu X) (seq : Nat → X) : Prop :=
  ∀ ε : R, flt fzero ε → ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m → flt (S.d (seq n) (seq m)) ε

def IsComplete (S : NuGBMS R nu X) : Prop :=
  ∀ seq : Nat → X, IsCauchy S seq → ∃ a : X, ConvergesTo S seq a

def iter (T : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => T (iter T n x)

theorem iter_add (T : X → X) (m n : Nat) (x : X) :
    iter T (m + n) x = iter T m (iter T n x) := by
  induction m with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.succ_add]
    change T (iter T (k + n) x) = T (iter T k (iter T n x))
    rw [ih]

theorem iter_comm (T : X → X) (n : Nat) (x : X) :
    iter T n (T x) = T (iter T n x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change T (iter T k (T x)) = T (T (iter T k x))
    rw [ih]

theorem iter_mul (T : X → X) (m k : Nat) (x : X) :
    iter (iter T m) k x = iter T (k * m) x := by
  induction k with
  | zero => simp [iter]
  | succ j ih =>
    rw [Nat.succ_mul]
    change iter T m (iter (iter T m) j x) = iter T (j * m + m) x
    rw [ih, Nat.add_comm, iter_add]

theorem NuGBMS.self_eq_zero (S : NuGBMS R nu X) (x : X) : S.d x x = fzero :=
  (S.eq_zero_iff x x).mpr rfl

theorem NuGBMS.pos_of_ne (S : NuGBMS R nu X) {x y : X} (h : x ≠ y) : flt fzero (S.d x y) := by
  rw [flt_iff]
  refine ⟨S.nonneg x y, fun hle => h ((S.eq_zero_iff x y).mp (fle_antisymm hle (S.nonneg x y)))⟩

/-- Split `upperSum` on `Fin (nu + 2)` into:
    1) the endpoint edge `f 0 (nu+1)`,
    2) the left fan `∑_{i < nu} f 0 (i+1)`,
    3) the interior `upperSum` on `Fin nu` (`1 ≤ i < j ≤ nu`),
    4) the right fan `∑_{i < nu} f (i+1) (nu+1)`. -/
theorem upperSum_split (f : Fin (nu + 2) → Fin (nu + 2) → R) :
    upperSum f =
      fadd (f ⟨0, by omega⟩ ⟨nu + 1, by omega⟩)
        (fadd (finSum (fun i : Fin nu => f ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩))
          (fadd (upperSum (fun i j : Fin nu => f ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩))
                (finSum (fun i : Fin nu => f ⟨i.val + 1, by omega⟩ ⟨nu + 1, by omega⟩)))) := by
  unfold upperSum
  -- Peel i = 0 from outer finSum
  rw [finSum_succ_first]
  -- Peel i = nu + 1 (last) from remaining outer finSum of size nu + 1
  have houter_last :
      finSum (fun i : Fin (nu + 1) =>
        finSum (fun j : Fin (nu + 2) => if i.succ.val < j.val then f i.succ j else fzero)) =
      finSum (fun i : Fin nu =>
        finSum (fun j : Fin (nu + 2) =>
          if i.val + 1 < j.val then f ⟨i.val + 1, by omega⟩ j else fzero)) := by
    change fadd (finSum (fun i : Fin nu =>
        finSum (fun j : Fin (nu + 2) =>
          if i.castSucc.succ.val < j.val then f i.castSucc.succ j else fzero)))
      (finSum (fun j : Fin (nu + 2) =>
        if (Fin.last nu).succ.val < j.val then f (Fin.last nu).succ j else fzero)) = _
    have hzero_last :
        finSum (fun j : Fin (nu + 2) =>
          if (Fin.last nu).succ.val < j.val then f (Fin.last nu).succ j else fzero) = fzero := by
      apply finSum_eq_zero; intro j
      have hnot : ¬ ((Fin.last nu).succ.val < j.val) := by
        simp only [Fin.last, Fin.succ]; omega
      simp only [hnot, ↓reduceIte]
    rw [hzero_last, fadd_zero]
    apply finSum_congr; intro i; apply finSum_congr; intro j
    rfl
  rw [houter_last]
  -- Simplify i = 0 inner sum: peel j = 0 (gives 0) and j = nu + 1 (gives f 0 (nu+1))
  have hi0 :
      finSum (fun j : Fin (nu + 2) => if (0 : Nat) < j.val then f ⟨0, by omega⟩ j else fzero) =
      fadd (finSum (fun i : Fin nu => f ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩))
           (f ⟨0, by omega⟩ ⟨nu + 1, by omega⟩) := by
    rw [finSum_succ_first]
    have h00 : (if (0 : Nat) < (⟨0, by omega⟩ : Fin (nu + 2)).val then
        f ⟨0, by omega⟩ ⟨0, by omega⟩ else fzero) = fzero := by simp
    rw [h00, fzero_add]
    change fadd (finSum (fun i : Fin nu =>
        if (0 : Nat) < i.castSucc.succ.val then f ⟨0, by omega⟩ i.castSucc.succ else fzero))
      (if (0 : Nat) < (Fin.last nu).succ.val then f ⟨0, by omega⟩ (Fin.last nu).succ else fzero) = _
    have hpos_last : (0 : Nat) < (Fin.last nu).succ.val := by simp [Fin.last]
    simp only [hpos_last, ↓reduceIte]
    have heq_f : finSum (fun i : Fin nu =>
        if (0 : Nat) < i.castSucc.succ.val then f ⟨0, by omega⟩ i.castSucc.succ else fzero) =
        finSum (fun i : Fin nu => f ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩) := by
      apply finSum_congr; intro i
      have hpos_i : (0 : Nat) < i.castSucc.succ.val := by simp
      simp only [hpos_i, ↓reduceIte]; rfl
    rw [heq_f]; rfl
  rw [hi0]
  -- Simplify each inner sum for i : Fin nu: peel j = 0 (0) and j = nu + 1 (f (i+1) (nu+1))
  have hmid :
      finSum (fun i : Fin nu =>
        finSum (fun j : Fin (nu + 2) =>
          if i.val + 1 < j.val then f ⟨i.val + 1, by omega⟩ j else fzero)) =
      fadd (finSum (fun i : Fin nu =>
              finSum (fun j : Fin nu =>
                if i.val < j.val then f ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ else fzero)))
           (finSum (fun i : Fin nu => f ⟨i.val + 1, by omega⟩ ⟨nu + 1, by omega⟩)) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    rw [finSum_succ_first]
    have h0 : (if i.val + 1 < (⟨0, by omega⟩ : Fin (nu + 2)).val then
        f ⟨i.val + 1, by omega⟩ ⟨0, by omega⟩ else fzero) = fzero := by simp
    rw [h0, fzero_add]
    change fadd (finSum (fun j : Fin nu =>
        if i.val + 1 < j.castSucc.succ.val then
          f ⟨i.val + 1, by omega⟩ j.castSucc.succ else fzero))
      (if i.val + 1 < (Fin.last nu).succ.val then
        f ⟨i.val + 1, by omega⟩ (Fin.last nu).succ else fzero) = _
    have hlt_last : i.val + 1 < (Fin.last nu).succ.val := by simp [Fin.last]
    simp only [hlt_last, ↓reduceIte]
    have heq_in : finSum (fun j : Fin nu =>
        if i.val + 1 < j.castSucc.succ.val then
          f ⟨i.val + 1, by omega⟩ j.castSucc.succ else fzero) =
        finSum (fun j : Fin nu =>
          if i.val < j.val then f ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ else fzero) := by
      apply finSum_congr; intro j
      have hiff : (i.val + 1 < j.castSucc.succ.val) ↔ (i.val < j.val) := by
        simp [Fin.castSucc, Fin.succ]
      by_cases h : i.val < j.val
      · have h' : i.val + 1 < j.castSucc.succ.val := hiff.mpr h
        simp only [h, h', ↓reduceIte]; rfl
      · have h' : ¬ (i.val + 1 < j.castSucc.succ.val) := fun hc => h (hiff.mp hc)
        simp only [h, h', ↓reduceIte]
    rw [heq_in]; rfl
  rw [hmid]
  -- Rearrange addition
  rw [fadd_comm (finSum (fun i : Fin nu => f ⟨0, by omega⟩ ⟨i.val + 1, by omega⟩))
                (f ⟨0, by omega⟩ ⟨nu + 1, by omega⟩)]
  rw [fadd_assoc]

/-- Subtracting `d (pts 0) (pts (nu+1))` from both sides of `poly_ineq`. -/
theorem NuGBMS.poly_ineq_split (S : NuGBMS R nu X) (pts : Fin (nu + 2) → X)
    (hmid : ∀ i j : Fin nu, i ≠ j → pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨j.val + 1, by omega⟩)
    (hend : ∀ i : Fin nu, pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨0, by omega⟩ ∧
                          pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨nu + 1, by omega⟩) :
    fle (S.d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩))
        (fadd (finSum (fun i : Fin nu => S.d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩)))
          (fadd (upperSum (fun i j : Fin nu => S.d (pts ⟨i.val + 1, by omega⟩) (pts ⟨j.val + 1, by omega⟩)))
                (finSum (fun i : Fin nu => S.d (pts ⟨i.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩))))) := by
  have h := S.poly_ineq pts hmid hend
  rw [ftwo_mul, upperSum_split] at h
  have h1 := fadd_le_add_left h (fneg (S.d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)))
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

/-- Helper: constructing `pts : Fin (nu + 2) → X` from endpoints `x, y` and interior `mid : Fin nu → X`. -/
def mkPts (x y : X) (mid : Fin nu → X) : Fin (nu + 2) → X :=
  fun k =>
    if h0 : k.val = 0 then x
    else if h1 : k.val < nu + 1 then mid ⟨k.val - 1, by omega⟩
    else y

theorem NuGBMS.poly_ineq_of_pts (S : NuGBMS R nu X) (x y : X) (mid : Fin nu → X)
    (hmid : ∀ i j : Fin nu, i ≠ j → mid i ≠ mid j)
    (hend : ∀ i : Fin nu, mid i ≠ x ∧ mid i ≠ y) :
    fle (S.d x y)
        (fadd (finSum (fun i : Fin nu => S.d x (mid i)))
          (fadd (upperSum (fun i j : Fin nu => S.d (mid i) (mid j)))
                (finSum (fun i : Fin nu => S.d (mid i) y)))) := by
  have h := S.poly_ineq_split (mkPts x y mid)
    (by
      intro i j hij
      simp only [mkPts, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
      have hi : i.val + 1 < nu + 1 := by omega
      have hj : j.val + 1 < nu + 1 := by omega
      simp only [hi, hj, ↓reduceDIte]
      exact hmid i j hij)
    (by
      intro i
      simp only [mkPts, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
      have hi : i.val + 1 < nu + 1 := by omega
      have hn : ¬ (nu + 1 < nu + 1) := by omega
      simp only [hi, hn, ↓reduceDIte]
      exact hend i)
  have hp0 : mkPts x y mid ⟨0, by omega⟩ = x := by simp [mkPts]
  have hplast : mkPts x y mid ⟨nu + 1, by omega⟩ = y := by
    simp only [mkPts]
    have h2 : ¬ (nu + 1 < nu + 1) := by omega
    simp [h2]
  have hpmid : ∀ i : Fin nu, mkPts x y mid ⟨i.val + 1, by omega⟩ = mid i := by
    intro i
    simp only [mkPts, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceDIte]
    have hi : i.val + 1 < nu + 1 := by omega
    simp only [hi, ↓reduceDIte]
    congr 1
  rw [hp0, hplast] at h
  have h1 : finSum (fun i : Fin nu => S.d x (mkPts x y mid ⟨i.val + 1, by omega⟩)) =
            finSum (fun i : Fin nu => S.d x (mid i)) :=
    finSum_congr (fun i => by rw [hpmid i])
  have h2 : upperSum (fun i j : Fin nu =>
              S.d (mkPts x y mid ⟨i.val + 1, by omega⟩) (mkPts x y mid ⟨j.val + 1, by omega⟩)) =
            upperSum (fun i j : Fin nu => S.d (mid i) (mid j)) := by
    unfold upperSum
    apply finSum_congr; intro i; apply finSum_congr; intro j
    by_cases hij : i.val < j.val
    · simp only [hij, ↓reduceIte, hpmid i, hpmid j]
    · simp only [hij, ↓reduceIte]
  have h3 : finSum (fun i : Fin nu => S.d (mkPts x y mid ⟨i.val + 1, by omega⟩) y) =
            finSum (fun i : Fin nu => S.d (mid i) y) :=
    finSum_congr (fun i => by rw [hpmid i])
  rw [h1, h2, h3] at h
  exact h

/-- Helper: if `seq` is pairwise distinct, it eventually avoids any two points `x, y`. -/
theorem exists_avoid_two {seq : Nat → X} (hdist : ∀ n m : Nat, n ≠ m → seq n ≠ seq m) (x y : X) :
    ∃ P : Nat, ∀ n : Nat, P ≤ n → seq n ≠ x ∧ seq n ≠ y := by
  have avoid_one : ∀ z : X, ∃ P : Nat, ∀ n : Nat, P ≤ n → seq n ≠ z := by
    intro z
    by_cases hex : ∃ k : Nat, seq k = z
    · obtain ⟨k, hk⟩ := hex
      refine ⟨k + 1, fun n hn heq => ?_⟩
      have : n ≠ k := by omega
      exact hdist n k this (heq.trans hk.symm)
    · refine ⟨0, fun n _ heq => hex ⟨n, heq⟩⟩
  obtain ⟨Px, hPx⟩ := avoid_one x
  obtain ⟨Py, hPy⟩ := avoid_one y
  exact ⟨Nat.max Px Py, fun n hn => ⟨hPx n (Nat.le_trans (Nat.le_max_left _ _) hn),
                                      hPy n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩⟩

/-! ## Section 3: Generalized Lemma 2.1 (Uniqueness of Limits for Pairwise-Distinct Cauchy Sequences) -/

theorem unique_limit_of_cauchy_distinct (S : NuGBMS R nu X) {seq : Nat → X}
    (hcauchy : IsCauchy S seq)
    (hdist : ∀ n m : Nat, n ≠ m → seq n ≠ seq m)
    {x y : X} (hx : ConvergesTo S seq x) (hy : ConvergesTo S seq y) :
    x = y := by
  by_cases hxy : x = y
  · exact hxy
  · exfalso
    have hdpos : flt fzero (S.d x y) := S.pos_of_ne hxy
    -- Total number of terms in the RHS is at most (nu + nu*nu + nu) = nu*(nu + 2), plus 1 to be > 0
    let M : Nat := nu * nu + 2 * nu + 1
    have hMpos : flt fzero (fofNat M : R) := fofNat_pos (by omega)
    let δ : R := fdiv (S.d x y) (fofNat M)
    have hδpos : flt fzero δ := fdiv_pos hdpos hMpos
    obtain ⟨Px, hPx⟩ := hx δ hδpos
    obtain ⟨Py, hPy⟩ := hy δ hδpos
    obtain ⟨Pc, hPc⟩ := hcauchy δ hδpos
    obtain ⟨Pa, hPa⟩ := exists_avoid_two hdist x y
    let N := Nat.max (Nat.max Px Py) (Nat.max Pc Pa)
    have hN_Px : Px ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hN_Py : Py ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hN_Pc : Pc ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hN_Pa : Pa ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    let mid : Fin nu → X := fun i => seq (N + i.val)
    have hbound := S.poly_ineq_of_pts x y mid
      (fun i j hij => hdist (N + i.val) (N + j.val) (fun heq => hij (Fin.ext (by omega))))
      (fun i => hPa (N + i.val) (by omega))
    -- Bound each of the three sums
    have hs1 : fle (finSum (fun i : Fin nu => S.d x (mid i))) (fmul (fofNat nu) δ) := by
      rw [← finSum_const nu δ]
      apply finSum_le_finSum; intro i
      rw [S.symm]
      exact fle_of_lt (hPx (N + i.val) (by omega))
    have hs3 : fle (finSum (fun i : Fin nu => S.d (mid i) y)) (fmul (fofNat nu) δ) := by
      rw [← finSum_const nu δ]
      apply finSum_le_finSum; intro i
      exact fle_of_lt (hPy (N + i.val) (by omega))
    have hs2 : fle (upperSum (fun i j : Fin nu => S.d (mid i) (mid j)))
                   (fmul (fofNat (nu * nu)) δ) := by
      unfold upperSum
      have hinner : ∀ i : Fin nu,
          fle (finSum (fun j : Fin nu => if i.val < j.val then S.d (mid i) (mid j) else fzero))
              (fmul (fofNat nu) δ) := by
        intro i
        rw [← finSum_const nu δ]
        apply finSum_le_finSum; intro j
        by_cases hij : i.val < j.val
        · simp only [hij, ↓reduceIte]
          exact fle_of_lt (hPc (N + i.val) (N + j.val) (by omega) (by omega))
        · simp only [hij, ↓reduceIte]
          exact fle_of_lt hδpos
      have houter := finSum_le_finSum hinner
      rw [finSum_const] at houter
      have hmul_nat : fmul (fofNat nu : R) (fmul (fofNat nu) δ) = fmul (fofNat (nu * nu)) δ := by
        rw [← fmul_assoc]
        congr 1
        have hnat_mul : ∀ a b : Nat, fmul (fofNat a : R) (fofNat b) = fofNat (a * b) := by
          intro a b; induction a with
          | zero => simp [fofNat, fzero_mul]
          | succ k ih =>
            rw [Nat.succ_mul]
            change fmul (fadd (fofNat k) fone) (fofNat b) = fofNat (k * b + b)
            rw [fright_distrib, fone_mul, ih, fofNat_add]
        exact hnat_mul nu nu
      rw [hmul_nat] at houter
      exact houter
    have htotal : fle (S.d x y) (fmul (fofNat (nu * nu + 2 * nu)) δ) := by
      have hsum := fadd_le_add hs1 (fadd_le_add hs2 hs3)
      have hcomb : fadd (fmul (fofNat nu) δ) (fadd (fmul (fofNat (nu * nu)) δ) (fmul (fofNat nu) δ)) =
                   fmul (fofNat (nu * nu + 2 * nu)) δ := by
        rw [← fright_distrib, ← fright_distrib, ← fofNat_add, ← fofNat_add]
        congr 2; omega
      rw [hcomb] at hsum
      exact fle_trans hbound hsum
    have hstrict : flt (fmul (fofNat (nu * nu + 2 * nu)) δ) (fmul (fofNat M) δ) := by
      apply fmul_lt_mul_of_pos_right _ hδpos
      have : fofNat M = fadd (fofNat (nu * nu + 2 * nu) : R) fone := rfl
      rw [this]
      have h1 := fadd_lt_add_left (fzero_lt_one (R := R)) (fofNat (nu * nu + 2 * nu))
      rw [fadd_zero] at h1; exact h1
    have hMδ : fmul (fofNat M) δ = S.d x y := by
      rw [fmul_comm]; exact fdiv_mul_cancel (fun h0 => fne_of_lt hMpos h0.symm)
    rw [hMδ] at hstrict
    exact flt_irrefl (S.d x y) (flt_of_le_of_lt htotal hstrict)

/-! ## Section 4: Open Problem 5 (Part A) — Banach Fixed Point Theorem on ν-g.B.m.s. -/

/-- Helper: `d(T^n x, T^n y) ≤ q^n * d(x, y)` for a Banach contraction. -/
theorem banach_iter_le (S : NuGBMS R nu X) {T : X → X} {q : R}
    (hq0 : fle fzero q)
    (hT : ∀ x y : X, fle (S.d (T x) (T y)) (fmul q (S.d x y)))
    (n : Nat) (x y : X) :
    fle (S.d (iter T n x) (iter T n y)) (fmul (fpow q n) (S.d x y)) := by
  induction n with
  | zero => simp [iter, fpow, fone_mul]; exact fle_refl _
  | succ k ih =>
    change fle (S.d (T (iter T k x)) (T (iter T k y))) (fmul (fmul (fpow q k) q) (S.d x y))
    have h1 := hT (iter T k x) (iter T k y)
    have h2 := fmul_le_mul_of_nonneg_left ih hq0
    rw [← fmul_assoc, fmul_comm q (fpow q k)] at h2
    exact fle_trans h1 h2

/-- Helper: finite geometric sum `∑_{i < nu} q^{i+1} < 1` whenever `0 ≤ q < 1/2`. -/
theorem geom_sum_lt_one {q : R} (hq0 : fle fzero q)
    (hqhalf : flt (fmul (fofNat 2) q) fone) (m : Nat) :
    flt (finSum (fun i : Fin m => fpow q (i.val + 1))) fone := by
  have h1mq_pos : flt fzero (fsub fone q) := by
    rw [fsub_pos]
    have hq_le_2q : fle q (fmul (fofNat 2) q) := by
      rw [ftwo_mul]
      have := fadd_le_add_left hq0 q
      rw [fadd_zero] at this; exact this
    exact flt_of_le_of_lt hq_le_2q hqhalf
  -- Prove (1 - q) * ∑_{i=0}^{m-1} q^{i+1} = q - q^{m+1}
  have hid : ∀ k : Nat,
      fmul (fsub fone q) (finSum (fun i : Fin k => fpow q (i.val + 1))) =
      fsub q (fpow q (k + 1)) := by
    intro k; induction k with
    | zero =>
      simp [finSum, fpow, fmul_zero, fone_mul, fsub_self]
    | succ j ih =>
      change fmul (fsub fone q)
        (fadd (finSum (fun i : Fin j => fpow q (i.val + 1))) (fpow q (j + 1))) =
        fsub q (fpow q (j + 2))
      rw [fleft_distrib, ih, fright_distrib_sub, fone_mul]
      have hstep : fmul q (fpow q (j + 1)) = fpow q (j + 2) := by
        rw [fmul_comm]; rfl
      rw [hstep]
      unfold fsub
      rw [fadd_assoc, ← fadd_assoc (fneg (fpow q (j + 1))), fadd_left_neg, fzero_add]
  have hmul_lt : flt (fmul (fsub fone q) (finSum (fun i : Fin m => fpow q (i.val + 1))))
                     (fmul (fsub fone q) fone) := by
    rw [hid m, fmul_one]
    have hq_lt : flt q (fsub fone q) := by
      have h1 := fadd_lt_add_right hqhalf (fneg q)
      rw [ftwo_mul, fadd_assoc, fadd_right_neg, fadd_zero] at h1
      exact h1
    have hsub_le : fle (fsub q (fpow q (m + 1))) q := by
      rw [fsub_le_iff]
      have := fadd_le_add_left (fpow_nonneg hq0 (m + 1)) q
      rw [fadd_zero] at this; exact this
    exact flt_of_le_of_lt hsub_le hq_lt
  -- Cancel (1 - q) > 0
  have h1 := fmul_lt_mul_of_pos_left hmul_lt (finv_pos h1mq_pos)
  rw [← fmul_assoc, ← fmul_assoc, finv_mul_cancel (fun h0 => fne_of_lt h1mq_pos h0.symm),
      fone_mul, fone_mul] at h1
  exact h1

/-- Banach fixed point theorem on ν-g.B.m.s. for the small-constant case `2 * q < 1`. -/
theorem banach_fixed_point_nu_gbms_small (S : NuGBMS R nu X)
    (hcomp : IsComplete S) {T : X → X} {q : R}
    (hq0 : fle fzero q) (hqhalf : flt (fmul (fofNat 2) q) fone)
    (hT : ∀ x y : X, fle (S.d (T x) (T y)) (fmul q (S.d x y)))
    (x0 : X) :
    ∃ a : X, T a = a ∧ (∀ b : X, T b = b → b = a) ∧
      (∀ x : X, ConvergesTo S (fun n => iter T n x) a) := by
  have hq1 : flt q fone := by
    have hle : fle q (fmul (fofNat 2) q) := by
      rw [ftwo_mul]; have := fadd_le_add_left hq0 q; rw [fadd_zero] at this; exact this
    exact flt_of_le_of_lt hle hqhalf
  -- Uniqueness of any fixed point
  have huniq : ∀ a b : X, T a = a → T b = b → b = a := by
    intro a b ha hb
    by_cases hba : b = a
    · exact hba
    · exfalso
      have hdpos : flt fzero (S.d b a) := S.pos_of_ne hba
      have h1 : fle (S.d b a) (fmul q (S.d b a)) := by
        have := hT b a; rw [hb, ha] at this; exact this
      have h2 : flt (fmul q (S.d b a)) (fmul fone (S.d b a)) :=
        fmul_lt_mul_of_pos_right hq1 hdpos
      rw [fone_mul] at h2
      exact flt_irrefl _ (flt_of_le_of_lt h1 h2)
  -- For ANY starting point x, its orbit converges to a fixed point of T
  have horbit : ∀ x : X, ∃ a : X, T a = a ∧ ConvergesTo S (fun n => iter T n x) a := by
    intro x
    let seq : Nat → X := fun n => iter T n x
    by_cases hfix : ∃ n : Nat, seq n = seq (n + 1)
    · obtain ⟨n, hn⟩ := hfix
      have hTa : T (seq n) = seq n := hn.symm
      refine ⟨seq n, hTa, fun ε hε => ⟨n, fun m hm => ?_⟩⟩
      have heq : seq m = seq n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction k with
        | zero => rfl
        | succ j ih =>
          change T (seq (n + j)) = seq n
          rw [ih, hTa]
      change flt (S.d (seq m) (seq n)) ε
      rw [heq, S.self_eq_zero]; exact hε
    · -- No consecutive equal terms => all terms are pairwise distinct
      have hne_succ : ∀ n : Nat, seq n ≠ seq (n + 1) := fun n heq => hfix ⟨n, heq⟩
      have hdist_lt : ∀ n m : Nat, n < m → seq n ≠ seq m := by
        intro n m hlt heq
        have hpos : flt fzero (S.d (seq n) (seq (n + 1))) := S.pos_of_ne (hne_succ n)
        have hstep : fle (S.d (seq m) (seq (m + 1)))
                         (fmul (fpow q (m - n)) (S.d (seq n) (seq (n + 1)))) := by
          have hm1 : seq m = iter T (m - n) (seq n) := by
            change iter T m x = iter T (m - n) (iter T n x)
            rw [← iter_add]; congr 1; omega
          have hm2 : seq (m + 1) = iter T (m - n) (seq (n + 1)) := by
            change iter T (m + 1) x = iter T (m - n) (iter T (n + 1) x)
            rw [← iter_add]; congr 1; omega
          rw [hm1, hm2]
          exact banach_iter_le S hq0 hT (m - n) (seq n) (seq (n + 1))
        have heq_next : seq (m + 1) = seq (n + 1) := congrArg T heq.symm
        rw [heq.symm, heq_next] at hstep
        have hpow_lt : flt (fpow q (m - n)) fone := fpow_lt_one hq0 hq1 (by omega)
        have hstrict := fmul_lt_mul_of_pos_right hpow_lt hpos
        rw [fone_mul] at hstrict
        exact flt_irrefl _ (flt_of_le_of_lt hstep hstrict)
      have hdist : ∀ n m : Nat, n ≠ m → seq n ≠ seq m := by
        intro n m hnm
        by_cases hlt : n < m
        · exact hdist_lt n m hlt
        · exact fun heq => hdist_lt m n (by omega) heq.symm
      -- Strong induction bound: d(seq 0, seq n) ≤ c / (1 - S_q)
      let c : R := fadd (finSum (fun i : Fin nu => S.d (seq 0) (seq (i.val + 1))))
                        (upperSum (fun i j : Fin nu => S.d (seq (i.val + 1)) (seq (j.val + 1))))
      have hc0 : fle fzero c := by
        rw [← fzero_add (fzero : R)]
        apply fadd_le_add
        · exact finSum_nonneg (fun i => S.nonneg _ _)
        · exact finSum_nonneg (fun i => finSum_nonneg (fun j => by
            by_cases h : i.val < j.val <;> simp [h, S.nonneg, fle_refl]))
      let Sq : R := finSum (fun i : Fin nu => fpow q (i.val + 1))
      have hSq_nonneg : fle fzero Sq := finSum_nonneg (fun i => fpow_nonneg hq0 _)
      have hSq_lt : flt Sq fone := geom_sum_lt_one hq0 hqhalf nu
      have h1mSq_pos : flt fzero (fsub fone Sq) := fsub_pos.mpr hSq_lt
      let B : R := fdiv c (fsub fone Sq)
      have hB_nonneg : fle fzero B := fdiv_nonneg hc0 h1mSq_pos
      have hc_le_B : fle c B := by
        rw [fle_div_iff h1mSq_pos]
        have h1mSq_le1 : fle (fsub fone Sq) fone := by
          rw [fsub_le_iff]
          have := fadd_le_add_left hSq_nonneg fone; rw [fadd_zero] at this; exact this
        have h1 := fmul_le_mul_of_nonneg_left h1mSq_le1 hc0
        rw [fmul_one] at h1; exact h1
      have hB_eq : fadd c (fmul Sq B) = B := by
        have hne : fsub fone Sq ≠ fzero := fun h0 => fne_of_lt h1mSq_pos h0.symm
        have h1 : fmul (fadd c (fmul Sq B)) (fsub fone Sq) = fmul B (fsub fone Sq) := by
          rw [fright_distrib, fmul_assoc Sq B, fdiv_mul_cancel hne,
              fleft_distrib_sub, fmul_one, fmul_comm c Sq, fsub_add_cancel]
        have h2 := congrArg (fun z => fmul z (finv (fsub fone Sq))) h1
        rw [fmul_assoc, fmul_assoc, fmul_inv_cancel hne, fmul_one, fmul_one] at h2
        exact h2
      have hbound_n : ∀ n : Nat, fle (S.d (seq 0) (seq n)) B := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          by_cases h0 : n = 0
          · subst h0; rw [S.self_eq_zero]; exact hB_nonneg
          · by_cases hle : n ≤ nu
            · let idx : Fin nu := ⟨n - 1, by omega⟩
              have hidx : idx.val + 1 = n := by simp [idx]; omega
              have hmem : fle (S.d (seq 0) (seq (idx.val + 1)))
                              (finSum (fun i : Fin nu => S.d (seq 0) (seq (i.val + 1)))) :=
                le_finSum_of_mem (f := fun i : Fin nu => S.d (seq 0) (seq (i.val + 1)))
                  (fun i => S.nonneg _ _) idx
              rw [hidx] at hmem
              have hup0 : fle fzero (upperSum (fun i j : Fin nu =>
                  S.d (seq (i.val + 1)) (seq (j.val + 1)))) :=
                finSum_nonneg (fun i => finSum_nonneg (fun j => by
                  by_cases h : i.val < j.val <;> simp [h, S.nonneg, fle_refl]))
              have hle_c : fle (S.d (seq 0) (seq n)) c := by
                have h1 := fadd_le_add_left hup0 (finSum (fun i : Fin nu => S.d (seq 0) (seq (i.val + 1))))
                rw [fadd_zero] at h1
                exact fle_trans hmem h1
              exact fle_trans hle_c hc_le_B
            · -- n ≥ nu + 1: apply poly_ineq_of_pts to (seq 0, seq n) with mid i = seq (i + 1)
              have hpoly := S.poly_ineq_of_pts (seq 0) (seq n) (fun i : Fin nu => seq (i.val + 1))
                (fun i j hij => hdist (i.val + 1) (j.val + 1) (fun heq => hij (Fin.ext (by omega))))
                (fun i => ⟨hdist (i.val + 1) 0 (by omega), hdist (i.val + 1) n (by omega)⟩)
              rw [← fadd_assoc] at hpoly
              -- Bound each term d(seq (i+1), seq n) ≤ q^{i+1} * d(seq 0, seq (n - (i+1))) ≤ q^{i+1} * B
              have htail : fle (finSum (fun i : Fin nu => S.d (seq (i.val + 1)) (seq n)))
                               (fmul Sq B) := by
                rw [fmul_comm, ← finSum_mul_left]
                apply finSum_le_finSum; intro i
                have hi1 : seq (i.val + 1) = iter T (i.val + 1) (seq 0) := rfl
                have hin : seq n = iter T (i.val + 1) (seq (n - (i.val + 1))) := by
                  change iter T n x = iter T (i.val + 1) (iter T (n - (i.val + 1)) x)
                  rw [← iter_add]; congr 1; omega
                rw [hi1, hin]
                have hstep := banach_iter_le S hq0 hT (i.val + 1) (seq 0) (seq (n - (i.val + 1)))
                have hih := ih (n - (i.val + 1)) (by omega)
                have hmul := fmul_le_mul_of_nonneg_left hih (fpow_nonneg hq0 (i.val + 1))
                rw [fmul_comm B (fpow q (i.val + 1))]
                exact fle_trans hstep hmul
              have hcomb := fle_trans hpoly (fadd_le_add_left htail c)
              rw [hB_eq] at hcomb
              exact hcomb
      -- Deduce seq is Cauchy
      have hcauchy : IsCauchy S seq := by
        intro ε hε
        let B1 := fadd B fone
        have hB1pos : flt fzero B1 := by
          have := fadd_lt_add_left (fzero_lt_one (R := R)) B
          rw [fadd_zero] at this
          exact flt_of_le_of_lt hB_nonneg this
        obtain ⟨N, hN⟩ := fpow_lt_of_lt_one hq0 hq1 (fdiv_pos hε hB1pos)
        have hlt_case : ∀ n m : Nat, N ≤ n → n < m → flt (S.d (seq n) (seq m)) ε := by
          intro n m hn hlt
          have h1 : fle (S.d (seq n) (seq m)) (fmul (fpow q n) (S.d (seq 0) (seq (m - n)))) := by
            have hn' : seq n = iter T n (seq 0) := rfl
            have hm' : seq m = iter T n (seq (m - n)) := by
              change iter T m x = iter T n (iter T (m - n) x)
              rw [← iter_add]; congr 1; omega
            rw [hn', hm']
            exact banach_iter_le S hq0 hT n (seq 0) (seq (m - n))
          have h2 : fle (fmul (fpow q n) (S.d (seq 0) (seq (m - n)))) (fmul (fpow q n) B1) := by
            apply fmul_le_mul_of_nonneg_left _ (fpow_nonneg hq0 n)
            have hB_le : fle B B1 := by
              have := fadd_le_add_left (fzero_le_one (R := R)) B
              rw [fadd_zero] at this; exact this
            exact fle_trans (hbound_n (m - n)) hB_le
          have h3 : flt (fmul (fpow q n) B1) ε := by
            have := fmul_lt_mul_of_pos_right (hN n hn) hB1pos
            rw [fdiv_mul_cancel (fun h0 => fne_of_lt hB1pos h0.symm)] at this
            exact this
          exact flt_of_le_of_lt (fle_trans h1 h2) h3
        refine ⟨N, fun n m hn hm => ?_⟩
        by_cases hnm : n = m
        · subst hnm; rw [S.self_eq_zero]; exact hε
        · by_cases hlt : n < m
          · exact hlt_case n m hn hlt
          · rw [S.symm]; exact hlt_case m n hm (by omega)
      -- Completeness gives a limit a
      obtain ⟨a, ha⟩ := hcomp seq hcauchy
      -- Shifted sequence seq (n+1) is also Cauchy, distinct, and converges to both a and T a
      have hcauchy_shift : IsCauchy S (fun n => seq (n + 1)) := by
        intro ε hε
        obtain ⟨N, hN⟩ := hcauchy ε hε
        exact ⟨N, fun n m hn hm => hN (n + 1) (m + 1) (by omega) (by omega)⟩
      have hdist_shift : ∀ n m : Nat, n ≠ m → seq (n + 1) ≠ seq (m + 1) :=
        fun n m hnm => hdist (n + 1) (m + 1) (by omega)
      have ha_shift : ConvergesTo S (fun n => seq (n + 1)) a := by
        intro ε hε
        obtain ⟨N, hN⟩ := ha ε hε
        exact ⟨N, fun n hn => hN (n + 1) (by omega)⟩
      have hTa_shift : ConvergesTo S (fun n => seq (n + 1)) (T a) := by
        intro ε hε
        obtain ⟨N, hN⟩ := ha ε hε
        refine ⟨N, fun n hn => ?_⟩
        have h1 : fle (S.d (seq (n + 1)) (T a)) (fmul q (S.d (seq n) a)) := hT (seq n) a
        have h2 : fle (fmul q (S.d (seq n) a)) (S.d (seq n) a) := by
          have := fmul_le_mul_of_nonneg_right (fle_of_lt hq1) (S.nonneg (seq n) a)
          rw [fone_mul] at this; exact this
        exact flt_of_le_of_lt (fle_trans h1 h2) (hN n hn)
      have hTa : T a = a := (unique_limit_of_cauchy_distinct S hcauchy_shift hdist_shift ha_shift hTa_shift).symm
      exact ⟨a, hTa, ha⟩
  obtain ⟨a, ha_fix, _⟩ := horbit x0
  refine ⟨a, ha_fix, fun b hb => huniq a b ha_fix hb, fun x => ?_⟩
  obtain ⟨ax, hax_fix, hax_conv⟩ := horbit x
  rw [huniq a ax ha_fix hax_fix] at hax_conv
  exact hax_conv

/-- **Theorem (Open Problem 5, Part A — Banach Fixed Point Theorem on ν-g.B.m.s.)**:
    For every ν ≥ 2, every complete ν-g.B.m.s. `(X, d)` with `x0 : X`, and every Banach
    contraction `T : X → X` with constant `q ∈ [0, 1)`, `T` has a unique fixed point `a ∈ X`
    and `T^n x → a` for all `x ∈ X`. -/
theorem banach_fixed_point_nu_gbms (S : NuGBMS R nu X)
    (hcomp : IsComplete S) {T : X → X} {q : R}
    (hq0 : fle fzero q) (hq1 : flt q fone)
    (hT : ∀ x y : X, fle (S.d (T x) (T y)) (fmul q (S.d x y)))
    (x0 : X) :
    ∃ a : X, T a = a ∧ (∀ b : X, T b = b → b = a) ∧
      (∀ x : X, ConvergesTo S (fun n => iter T n x) a) := by
  have h2pos : flt fzero (fofNat 2 : R) := fofNat_pos (by omega)
  have hhalf_pos : flt fzero (fdiv fone (fofNat 2 : R)) := fdiv_pos fzero_lt_one h2pos
  obtain ⟨N0, hN0⟩ := fpow_lt_of_lt_one hq0 hq1 hhalf_pos
  let n0 : Nat := N0 + 1
  have hn0_pos : 0 < n0 := by omega
  have hqn0_lt : flt (fmul (fofNat 2) (fpow q n0)) fone := by
    have h1 := fmul_lt_mul_of_pos_right (hN0 n0 (by omega)) h2pos
    rw [fmul_comm (fpow q n0), fdiv_mul_cancel (fun h0 => fne_of_lt h2pos h0.symm)] at h1
    exact h1
  let Tn0 : X → X := iter T n0
  have hTn0 : ∀ x y : X, fle (S.d (Tn0 x) (Tn0 y)) (fmul (fpow q n0) (S.d x y)) :=
    banach_iter_le S hq0 hT n0
  obtain ⟨a, ha_fix, ha_uniq, ha_conv⟩ :=
    banach_fixed_point_nu_gbms_small S hcomp (fpow_nonneg hq0 n0) hqn0_lt hTn0 x0
  have hTa : T a = a := by
    apply ha_uniq (T a)
    show iter T n0 (T a) = T a
    rw [iter_comm]
    exact congrArg T ha_fix
  have huniq : ∀ b : X, T b = b → b = a := by
    intro b hb
    apply ha_uniq b
    show iter T n0 b = b
    clear ha_fix ha_uniq ha_conv hTa
    induction n0 with
    | zero => rfl
    | succ k ih => change T (iter T k b) = b; rw [ih, hb]
  refine ⟨a, hTa, huniq, fun x ε hε => ?_⟩
  -- Split n = k * n0 + r with r < n0 and take max of thresholds K_r over r < n0
  have hmax : ∀ m : Nat, ∃ K : Nat, ∀ r : Nat, r < m → ∀ k : Nat, K ≤ k →
      flt (S.d (iter T (k * n0 + r) x) a) ε := by
    intro m; induction m with
    | zero => exact ⟨0, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
    | succ j ih =>
      obtain ⟨Kj, hKj⟩ := ih
      obtain ⟨Klast, hKlast⟩ := ha_conv (iter T j x) ε hε
      refine ⟨Nat.max Kj Klast, fun r hr k hk => ?_⟩
      by_cases hlt : r < j
      · exact hKj r hlt k (Nat.le_trans (Nat.le_max_left _ _) hk)
      · have hrj : r = j := by omega
        subst hrj
        have heq : iter T (k * n0 + r) x = iter Tn0 k (iter T r x) := by
          rw [iter_add, iter_mul]
        rw [heq]
        exact hKlast k (Nat.le_trans (Nat.le_max_right _ _) hk)
  obtain ⟨K, hK⟩ := hmax n0
  refine ⟨K * n0, fun n hn => ?_⟩
  have hdiv : n = (n / n0) * n0 + (n % n0) := by
    have := Nat.div_add_mod n n0; rw [Nat.mul_comm] at this; exact this.symm
  have hmod : n % n0 < n0 := Nat.mod_lt n hn0_pos
  have hkge : K ≤ n / n0 := by
    have := Nat.div_le_div_right (c := n0) hn
    rwa [Nat.mul_div_cancel K hn0_pos] at this
  rw [hdiv]
  exact hK (n % n0) hmod (n / n0) hkge

/-! ## Section 5: Open Problem 5 (Part B) — Kannan Fixed Point Theorem on ν-g.B.m.s. (q < 1/ν) -/

/-- **Theorem (Open Problem 5, Part B — Kannan Fixed Point Theorem on ν-g.B.m.s.)**:
    For every ν ≥ 2, every complete ν-g.B.m.s. `(X, d)` with `x0 : X`, and every Kannan
    contraction `T : X → X` with constant `q ∈ [0, 1/ν)` (i.e. `0 ≤ q` and `ν * q < 1`),
    `T` has a unique fixed point `a ∈ X` and `T^n x → a` for all `x ∈ X`. -/
theorem kannan_fixed_point_nu_gbms (S : NuGBMS R nu X) (hnu : 2 ≤ nu)
    (hcomp : IsComplete S) {T : X → X} {q : R}
    (hq0 : fle fzero q) (hqnu : flt (fmul (fofNat nu) q) fone)
    (hT : ∀ x y : X, fle (S.d (T x) (T y)) (fmul q (fadd (S.d x (T x)) (S.d y (T y)))))
    (x0 : X) :
    ∃ a : X, T a = a ∧ (∀ b : X, T b = b → b = a) ∧
      (∀ x : X, ConvergesTo S (fun n => iter T n x) a) := by
  have h2q : flt (fmul (fofNat 2) q) fone := by
    have hle := fmul_le_mul_of_nonneg_right (fofNat_mono (R := R) hnu) hq0
    exact flt_of_le_of_lt hle hqnu
  have hq_lt_1 : flt q fone := by
    have hle : fle q (fmul (fofNat 2) q) := by
      rw [ftwo_mul]; have := fadd_le_add_left hq0 q; rw [fadd_zero] at this; exact this
    exact flt_of_le_of_lt hle h2q
  have h1mq_pos : flt fzero (fsub fone q) := fsub_pos.mpr hq_lt_1
  let r : R := fdiv q (fsub fone q)
  have hr0 : fle fzero r := fdiv_nonneg hq0 h1mq_pos
  have hr1 : flt r fone := by
    rw [fdiv_lt_iff h1mq_pos, fone_mul]
    have h1 := fadd_lt_add_right h2q (fneg q)
    rw [ftwo_mul, fadd_assoc, fadd_right_neg, fadd_zero] at h1
    exact h1
  -- Uniqueness of fixed point
  have huniq : ∀ a b : X, T a = a → T b = b → b = a := by
    intro a b ha hb
    have h1 := hT b a
    rw [hb, ha, S.self_eq_zero, S.self_eq_zero, fzero_add, fmul_zero] at h1
    exact (S.eq_zero_iff b a).mp (fle_antisymm h1 (S.nonneg b a))
  -- Step contraction: d(T^{n+1} x, T^{n+2} x) ≤ r * d(T^n x, T^{n+1} x)
  have hstep : ∀ x : X, fle (S.d (T x) (T (T x))) (fmul r (S.d x (T x))) := by
    intro x
    have h1 := hT x (T x)
    rw [fleft_distrib] at h1
    have h2 : fle (fsub (S.d (T x) (T (T x))) (fmul q (S.d (T x) (T (T x)))))
                  (fmul q (S.d x (T x))) := by
      rw [fsub_le_iff]; exact h1
    have hfact : fsub (S.d (T x) (T (T x))) (fmul q (S.d (T x) (T (T x)))) =
                 fmul (S.d (T x) (T (T x))) (fsub fone q) := by
      rw [fleft_distrib_sub, fmul_one, fmul_comm q]
    rw [hfact] at h2
    have h3 := (fle_div_iff h1mq_pos).mpr h2
    have hdiv_eq : fdiv (fmul q (S.d x (T x))) (fsub fone q) = fmul r (S.d x (T x)) := by
      unfold r fdiv
      rw [fmul_assoc, fmul_comm (S.d x (T x)) (finv (fsub fone q)), ← fmul_assoc]
    rw [hdiv_eq] at h3
    exact h3
  have horbit : ∀ x : X, ∃ a : X, T a = a ∧ ConvergesTo S (fun n => iter T n x) a := by
    intro x
    let seq : Nat → X := fun n => iter T n x
    have hgeom : ∀ n : Nat, fle (S.d (seq n) (seq (n + 1))) (fmul (fpow r n) (S.d (seq 0) (seq 1))) := by
      intro n; induction n with
      | zero => simp [fpow, fone_mul]; exact fle_refl _
      | succ k ih =>
        have h1 : fle (S.d (seq (k + 1)) (seq (k + 2))) (fmul r (S.d (seq k) (seq (k + 1)))) :=
          hstep (seq k)
        have h2 := fmul_le_mul_of_nonneg_left ih hr0
        rw [← fmul_assoc, fmul_comm r (fpow r k)] at h2
        exact fle_trans h1 h2
    by_cases hfix : ∃ n : Nat, seq n = seq (n + 1)
    · obtain ⟨n, hn⟩ := hfix
      have hTa : T (seq n) = seq n := hn.symm
      refine ⟨seq n, hTa, fun ε hε => ⟨n, fun m hm => ?_⟩⟩
      have heq : seq m = seq n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
        clear hm
        induction k with
        | zero => rfl
        | succ j ih => change T (seq (n + j)) = seq n; rw [ih, hTa]
      change flt (S.d (seq m) (seq n)) ε
      rw [heq, S.self_eq_zero]; exact hε
    · have hne_succ : ∀ n : Nat, seq n ≠ seq (n + 1) := fun n heq => hfix ⟨n, heq⟩
      have hdist_lt : ∀ n m : Nat, n < m → seq n ≠ seq m := by
        intro n m hlt heq
        have hpos : flt fzero (S.d (seq n) (seq (n + 1))) := S.pos_of_ne (hne_succ n)
        -- By induction on k = m - n: d(seq (n+k), seq (n+k+1)) ≤ r^k * d(seq n, seq (n+1))
        have hrel : ∀ k : Nat, fle (S.d (seq (n + k)) (seq (n + k + 1)))
                                   (fmul (fpow r k) (S.d (seq n) (seq (n + 1)))) := by
          intro k; induction k with
          | zero => simp [fpow, fone_mul]; exact fle_refl _
          | succ j ih =>
            have h1 : fle (S.d (seq (n + j + 1)) (seq (n + j + 2)))
                          (fmul r (S.d (seq (n + j)) (seq (n + j + 1)))) := hstep (seq (n + j))
            have h2 := fmul_le_mul_of_nonneg_left ih hr0
            rw [← fmul_assoc, fmul_comm r (fpow r j)] at h2
            exact fle_trans h1 h2
        have hm_eq : n + (m - n) = m := by omega
        have hrel_m := hrel (m - n)
        rw [hm_eq] at hrel_m
        have heq_next : seq (m + 1) = seq (n + 1) := congrArg T heq.symm
        rw [heq.symm, heq_next] at hrel_m
        have hpow_lt : flt (fpow r (m - n)) fone := fpow_lt_one hr0 hr1 (by omega)
        have hstrict := fmul_lt_mul_of_pos_right hpow_lt hpos
        rw [fone_mul] at hstrict
        exact flt_irrefl _ (flt_of_le_of_lt hrel_m hstrict)
      have hdist : ∀ n m : Nat, n ≠ m → seq n ≠ seq m := by
        intro n m hnm
        by_cases hlt : n < m
        · exact hdist_lt n m hlt
        · exact fun heq => hdist_lt m n (by omega) heq.symm
      -- Directly prove seq is Cauchy using Kannan condition!
      have hcauchy : IsCauchy S seq := by
        intro ε hε
        let D1 : R := fadd (S.d (seq 0) (seq 1)) fone
        have hD1pos : flt fzero D1 := by
          have := fadd_lt_add_left (fzero_lt_one (R := R)) (S.d (seq 0) (seq 1))
          rw [fadd_zero] at this
          exact flt_of_le_of_lt (S.nonneg _ _) this
        have h2D1pos : flt fzero (fmul (fofNat 2) D1) := fmul_pos (fofNat_pos (by omega)) hD1pos
        obtain ⟨N, hN⟩ := fpow_lt_of_lt_one hr0 hr1 (fdiv_pos hε h2D1pos)
        refine ⟨N + 1, fun n m hn hm => ?_⟩
        have hn1 : 1 ≤ n := by omega
        have hm1 : 1 ≤ m := by omega
        have hkan : fle (S.d (seq n) (seq m))
                        (fmul q (fadd (S.d (seq (n - 1)) (seq n)) (S.d (seq (m - 1)) (seq m)))) := by
          have hn' : seq n = T (seq (n - 1)) := by
            have : n = (n - 1) + 1 := by omega
            conv => lhs; rw [this]
            rfl
          have hm' : seq m = T (seq (m - 1)) := by
            have : m = (m - 1) + 1 := by omega
            conv => lhs; rw [this]
            rfl
          have h := hT (seq (n - 1)) (seq (m - 1))
          rw [← hn', ← hm'] at h; exact h
        have hgn : fle (S.d (seq (n - 1)) (seq n)) (fmul (fpow r (n - 1)) D1) := by
          have hg := hgeom (n - 1)
          have : (n - 1) + 1 = n := by omega
          rw [this] at hg
          have hDle : fle (S.d (seq 0) (seq 1)) D1 := by
            have := fadd_le_add_left (fzero_le_one (R := R)) (S.d (seq 0) (seq 1))
            rw [fadd_zero] at this; exact this
          exact fle_trans hg (fmul_le_mul_of_nonneg_left hDle (fpow_nonneg hr0 (n - 1)))
        have hgm : fle (S.d (seq (m - 1)) (seq m)) (fmul (fpow r (m - 1)) D1) := by
          have hg := hgeom (m - 1)
          have : (m - 1) + 1 = m := by omega
          rw [this] at hg
          have hDle : fle (S.d (seq 0) (seq 1)) D1 := by
            have := fadd_le_add_left (fzero_le_one (R := R)) (S.d (seq 0) (seq 1))
            rw [fadd_zero] at this; exact this
          exact fle_trans hg (fmul_le_mul_of_nonneg_left hDle (fpow_nonneg hr0 (m - 1)))
        have hdiv_eq2 : fmul (fdiv ε (fmul (fofNat 2) D1)) D1 = fdiv ε (fofNat 2) := by
          have h2ne : (fofNat 2 : R) ≠ fzero := fun h0 => fne_of_lt (fofNat_pos (by omega)) h0.symm
          have h2Dne : fmul (fofNat 2) D1 ≠ fzero := fun h0 => fne_of_lt h2D1pos h0.symm
          have heq : fmul (fmul (fdiv ε (fmul (fofNat 2) D1)) D1) (fofNat 2) = ε := by
            rw [fmul_assoc (fdiv ε (fmul (fofNat 2) D1)), fmul_comm D1 (fofNat 2),
                fdiv_mul_cancel h2Dne]
          have h3 := congrArg (fun z => fmul z (finv (fofNat 2))) heq
          rw [fmul_assoc, fmul_inv_cancel h2ne, fmul_one] at h3
          exact h3
        have hrn_lt : flt (fmul (fpow r (n - 1)) D1) (fdiv ε (fofNat 2)) := by
          rw [← hdiv_eq2]
          exact fmul_lt_mul_of_pos_right (hN (n - 1) (by omega)) hD1pos
        have hrm_lt : flt (fmul (fpow r (m - 1)) D1) (fdiv ε (fofNat 2)) := by
          rw [← hdiv_eq2]
          exact fmul_lt_mul_of_pos_right (hN (m - 1) (by omega)) hD1pos
        have hsum_lt : flt (fadd (S.d (seq (n - 1)) (seq n)) (S.d (seq (m - 1)) (seq m))) ε := by
          have h1 := fadd_lt_add (flt_of_le_of_lt hgn hrn_lt) (flt_of_le_of_lt hgm hrm_lt)
          have hhalf : fadd (fdiv ε (fofNat 2)) (fdiv ε (fofNat 2)) = ε := by
            rw [← ftwo_mul, fmul_comm, fdiv_mul_cancel (fun h0 => fne_of_lt (fofNat_pos (by omega)) h0.symm)]
          rw [hhalf] at h1; exact h1
        have hqle1 : fle (fmul q (fadd (S.d (seq (n - 1)) (seq n)) (S.d (seq (m - 1)) (seq m))))
                         (fadd (S.d (seq (n - 1)) (seq n)) (S.d (seq (m - 1)) (seq m))) := by
          have hnn : fle fzero (fadd (S.d (seq (n - 1)) (seq n)) (S.d (seq (m - 1)) (seq m))) := by
            rw [← fzero_add (fzero : R)]; exact fadd_le_add (S.nonneg _ _) (S.nonneg _ _)
          have := fmul_le_mul_of_nonneg_right (fle_of_lt hq_lt_1) hnn
          rw [fone_mul] at this; exact this
        exact flt_of_le_of_lt (fle_trans hkan hqle1) hsum_lt
      -- Completeness gives a limit a
      obtain ⟨a, ha⟩ := hcomp seq hcauchy
      -- Prove T a = a using (1 - nu * q) * d(a, T a) = 0
      have hTa : T a = a := by
        by_cases hne : a = T a
        · exact hne.symm
        · exfalso
          have hdpos : flt fzero (S.d a (T a)) := S.pos_of_ne hne
          have h1mnuq_pos : flt fzero (fsub fone (fmul (fofNat nu) q)) := fsub_pos.mpr hqnu
          let lhs : R := fmul (fsub fone (fmul (fofNat nu) q)) (S.d a (T a))
          have hlhs_pos : flt fzero lhs := fmul_pos h1mnuq_pos hdpos
          let M : Nat := nu * nu + 2 * nu + 1
          have hMpos : flt fzero (fofNat M : R) := fofNat_pos (by omega)
          let δ : R := fdiv lhs (fofNat M)
          have hδpos : flt fzero δ := fdiv_pos hlhs_pos hMpos
          obtain ⟨Pa, hPa⟩ := ha δ hδpos
          obtain ⟨Pc, hPc⟩ := hcauchy δ hδpos
          obtain ⟨Pav, hPav⟩ := exists_avoid_two hdist a (T a)
          let N : Nat := Nat.max (Nat.max Pa (Pc + 1)) (Nat.max Pav 1)
          have hN_Pa : Pa ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
          have hN_Pc : Pc + 1 ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
          have hN_Pav : Pav ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
          have hN_1 : 1 ≤ N := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
          let mid : Fin nu → X := fun i => seq (N + i.val)
          have hpoly := S.poly_ineq_of_pts a (T a) mid
            (fun i j hij => hdist (N + i.val) (N + j.val) (fun heq => hij (Fin.ext (by omega))))
            (fun i => hPav (N + i.val) (by omega))
          -- Bound the three sums:
          -- Sum 1: ∑ d(a, seq (N+i)) ≤ nu * δ
          have hs1 : fle (finSum (fun i : Fin nu => S.d a (mid i))) (fmul (fofNat nu) δ) := by
            rw [← finSum_const nu δ]
            apply finSum_le_finSum; intro i
            rw [S.symm]
            exact fle_of_lt (hPa (N + i.val) (by omega))
          -- Sum 2: upperSum d(mid i, mid j) ≤ (nu * nu) * δ
          have hs2 : fle (upperSum (fun i j : Fin nu => S.d (mid i) (mid j)))
                         (fmul (fofNat (nu * nu)) δ) := by
            unfold upperSum
            have hinner : ∀ i : Fin nu,
                fle (finSum (fun j : Fin nu => if i.val < j.val then S.d (mid i) (mid j) else fzero))
                    (fmul (fofNat nu) δ) := by
              intro i
              rw [← finSum_const nu δ]
              apply finSum_le_finSum; intro j
              by_cases hij : i.val < j.val
              · simp only [hij, ↓reduceIte]
                exact fle_of_lt (hPc (N + i.val) (N + j.val) (by omega) (by omega))
              · simp only [hij, ↓reduceIte]
                exact fle_of_lt hδpos
            have houter := finSum_le_finSum hinner
            rw [finSum_const] at houter
            have hmul_nat : fmul (fofNat nu : R) (fmul (fofNat nu) δ) = fmul (fofNat (nu * nu)) δ := by
              rw [← fmul_assoc]; congr 1
              have hnat_mul : ∀ u v : Nat, fmul (fofNat u : R) (fofNat v) = fofNat (u * v) := by
                intro u v; induction u with
                | zero => simp [fofNat, fzero_mul]
                | succ k ih =>
                  rw [Nat.succ_mul]
                  change fmul (fadd (fofNat k) fone) (fofNat v) = fofNat (k * v + v)
                  rw [fright_distrib, fone_mul, ih, fofNat_add]
              exact hnat_mul nu nu
            rw [hmul_nat] at houter; exact houter
          -- Sum 3: ∑ d(seq (N+i), T a) ≤ nu * δ + (nu * q) * d(a, T a)
          have hs3 : fle (finSum (fun i : Fin nu => S.d (mid i) (T a)))
                         (fadd (fmul (fofNat nu) δ) (fmul (fmul (fofNat nu) q) (S.d a (T a)))) := by
            have hterm : ∀ i : Fin nu,
                fle (S.d (mid i) (T a)) (fadd δ (fmul q (S.d a (T a)))) := by
              intro i
              have hi1 : 1 ≤ N + i.val := by omega
              have hmid_eq : mid i = T (seq (N + i.val - 1)) := by
                change seq (N + i.val) = T (seq (N + i.val - 1))
                have : N + i.val = (N + i.val - 1) + 1 := by omega
                conv => lhs; rw [this]
                rfl
              rw [hmid_eq]
              have hkan := hT (seq (N + i.val - 1)) a
              rw [fleft_distrib] at hkan
              have hstep_lt : flt (S.d (seq (N + i.val - 1)) (T (seq (N + i.val - 1)))) δ := by
                have : T (seq (N + i.val - 1)) = seq (N + i.val) := hmid_eq.symm
                rw [this]
                exact hPc (N + i.val - 1) (N + i.val) (by omega) (by omega)
              have hqstep : fle (fmul q (S.d (seq (N + i.val - 1)) (T (seq (N + i.val - 1))))) δ := by
                have h1 := fmul_le_mul_of_nonneg_right (fle_of_lt hq_lt_1)
                  (S.nonneg (seq (N + i.val - 1)) (T (seq (N + i.val - 1))))
                rw [fone_mul] at h1
                exact fle_trans h1 (fle_of_lt hstep_lt)
              exact fle_trans hkan (fadd_le_add_right hqstep (fmul q (S.d a (T a))))
            have hsum := finSum_le_finSum hterm
            rw [finSum_add, finSum_const, finSum_const, ← fmul_assoc] at hsum
            exact hsum
          -- Combine all three sums:
          -- d(a, Ta) ≤ (nu*nu + 2*nu) * δ + (nu * q) * d(a, Ta)
          have hcomb : fle (S.d a (T a))
                           (fadd (fmul (fofNat (nu * nu + 2 * nu)) δ)
                                 (fmul (fmul (fofNat nu) q) (S.d a (T a)))) := by
            have h1 := fle_trans hpoly (fadd_le_add hs1 (fadd_le_add hs2 hs3))
            have hrearr :
                fadd (fmul (fofNat nu) δ)
                  (fadd (fmul (fofNat (nu * nu)) δ)
                        (fadd (fmul (fofNat nu) δ) (fmul (fmul (fofNat nu) q) (S.d a (T a))))) =
                fadd (fmul (fofNat (nu * nu + 2 * nu)) δ)
                     (fmul (fmul (fofNat nu) q) (S.d a (T a))) := by
              rw [← fadd_assoc (fmul (fofNat (nu * nu)) δ), ← fadd_assoc (fmul (fofNat nu) δ)]
              congr 1
              rw [← fright_distrib, ← fright_distrib, ← fofNat_add, ← fofNat_add]
              congr 2; omega
            rw [hrearr] at h1; exact h1
          -- Subtract (nu * q) * d(a, Ta) from both sides
          have hsub_le : fle lhs (fmul (fofNat (nu * nu + 2 * nu)) δ) := by
            have hlhs_eq : lhs = fsub (S.d a (T a)) (fmul (fmul (fofNat nu) q) (S.d a (T a))) := by
              unfold lhs; rw [fright_distrib_sub, fone_mul]
            rw [hlhs_eq, fsub_le_iff]; exact hcomb
          -- Strict contradiction: (nu*nu + 2*nu) * δ < M * δ = lhs
          have hstrict : flt (fmul (fofNat (nu * nu + 2 * nu)) δ) (fmul (fofNat M) δ) := by
            apply fmul_lt_mul_of_pos_right _ hδpos
            have : fofNat M = fadd (fofNat (nu * nu + 2 * nu) : R) fone := rfl
            rw [this]
            have h1 := fadd_lt_add_left (fzero_lt_one (R := R)) (fofNat (nu * nu + 2 * nu))
            rw [fadd_zero] at h1; exact h1
          have hMδ : fmul (fofNat M) δ = lhs := by
            rw [fmul_comm]; exact fdiv_mul_cancel (fun h0 => fne_of_lt hMpos h0.symm)
          rw [hMδ] at hstrict
          exact flt_irrefl lhs (flt_of_le_of_lt hsub_le hstrict)
      exact ⟨a, hTa, ha⟩
  obtain ⟨a, ha_fix, _⟩ := horbit x0
  refine ⟨a, ha_fix, fun b hb => huniq a b ha_fix hb, fun x => ?_⟩
  obtain ⟨ax, hax_fix, hax_conv⟩ := horbit x
  rw [huniq a ax ha_fix hax_fix] at hax_conv
  exact hax_conv

/-! ## Section 6: Open Problem 5 (Part C) — Sharp Counterexample for Kannan on ν-g.B.m.s. (q ≥ 1/ν) -/

/-- Underlying point set `{a, b} ⊔ ℕ` for the Kannan counterexample on ν-g.B.m.s. -/
inductive KannanCounterX where
  | a : KannanCounterX
  | b : KannanCounterX
  | pt : Nat → KannanCounterX
  deriving DecidableEq

/-- The fixed-point-free self-map `T(a) = b`, `T(b) = pt 0`, `T(pt n) = pt (n+1)`. -/
def kannanCounterT : KannanCounterX → KannanCounterX
  | .a => .b
  | .b => .pt 0
  | .pt n => .pt (n + 1)

/-- The distance function for the Kannan counterexample:
    `d(a, b) = 1`, `d(b, pt n) = q`, `d(a, pt n) = (q^2/2) * q^n`,
    `d(pt n, pt m) = (q^2/2) * (q^n + q^m)` for `n ≠ m`. -/
def kannanCounterD {R : Type u} [ArchimedeanOrderedField R] (q : R) :
    KannanCounterX → KannanCounterX → R
  | .a, .a => fzero
  | .b, .b => fzero
  | .a, .b => fone
  | .b, .a => fone
  | .b, .pt _ => q
  | .pt _, .b => q
  | .a, .pt n => fmul (fdiv (fmul q q) (fofNat 2)) (fpow q n)
  | .pt n, .a => fmul (fdiv (fmul q q) (fofNat 2)) (fpow q n)
  | .pt n, .pt m =>
      if n = m then fzero
      else fmul (fdiv (fmul q q) (fofNat 2)) (fadd (fpow q n) (fpow q m))

/-- **Theorem (Open Problem 5, Part C — Sharp Counterexample for Kannan on ν-g.B.m.s.)**:
    For EVERY `nu ≥ 3` and EVERY `q` with `1 ≤ nu * q` and `q < 1` (in particular every
    `q ∈ [1/ν, 1/2)`), there exists a complete ν-g.B.m.s. `(KannanCounterX, d)` on which
    `kannanCounterT` is a Kannan contraction with constant `q` yet has **NO fixed point**. -/
theorem kannan_counterexample_nu_gbms {R : Type u} [ArchimedeanOrderedField R]
    (nu : Nat) (hnu : 3 ≤ nu) {q : R}
    (hqnu : fle fone (fmul (fofNat nu) q)) (hq1 : flt q fone) :
    ∃ (S : NuGBMS R nu KannanCounterX),
      IsComplete S ∧
      (∀ x y : KannanCounterX,
        fle (S.d (kannanCounterT x) (kannanCounterT y))
            (fmul q (fadd (S.d x (kannanCounterT x)) (S.d y (kannanCounterT y))))) ∧
      (∀ x : KannanCounterX, kannanCounterT x ≠ x) := by
  have h2pos : flt fzero (fofNat 2 : R) := fofNat_pos (by omega)
  have hnupos : flt fzero (fofNat nu : R) := fofNat_pos (by omega)
  have hqpos : flt fzero q := by
    apply flt_of_not_le; intro hle
    have hneg : fle fzero (fneg q) := by
      have := fadd_le_add_right hle (fneg q); rw [fzero_add, fadd_right_neg] at this; exact this
    have hp : fle fzero (fmul (fofNat nu) (fneg q)) := fmul_nonneg (fle_of_lt hnupos) hneg
    rw [fmul_neg] at hp
    have h1 := fadd_le_add_right hp (fmul (fofNat nu) q)
    rw [fzero_add, fadd_left_neg] at h1
    exact fnot_le_of_lt fzero_lt_one (fle_trans hqnu h1)
  have hq0 : fle fzero q := fle_of_lt hqpos
  let α : R := fdiv (fmul q q) (fofNat 2)
  have hαpos : flt fzero α := fdiv_pos (fmul_pos hqpos hqpos) h2pos
  have h2α : fmul (fofNat 2) α = fmul q q := by
    rw [fmul_comm]; exact fdiv_mul_cancel (fun h0 => fne_of_lt h2pos h0.symm)
  have hq2_lt_q : flt (fmul q q) q := by
    have := fmul_lt_mul_of_pos_left hq1 hqpos
    rw [fmul_one] at this; exact this
  -- Basic properties of d := kannanCounterD q
  let d := kannanCounterD q
  have hd_nonneg : ∀ x y, fle fzero (d x y) := by
    intro x y; cases x <;> cases y <;> simp only [d, kannanCounterD]
    · exact fle_refl _
    · exact fzero_le_one
    · exact fle_of_lt (fmul_pos hαpos (fpow_pos hqpos _))
    · exact fzero_le_one
    · exact fle_refl _
    · exact hq0
    · exact fle_of_lt (fmul_pos hαpos (fpow_pos hqpos _))
    · exact hq0
    · rename_i n m
      by_cases h : n = m
      · simp [h, fle_refl]
      · simp only [h, ↓reduceIte]
        have hsum_pos : flt fzero (fadd (fpow q n) (fpow q m)) := by
          have := fadd_lt_add (fpow_pos hqpos n) (fpow_pos hqpos m)
          rw [fzero_add] at this; exact this
        exact fle_of_lt (fmul_pos hαpos hsum_pos)
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y; cases x <;> cases y <;> simp only [d, kannanCounterD]
    rename_i n m
    by_cases h : n = m
    · subst h; simp
    · have h' : m ≠ n := Ne.symm h
      simp only [h, h', ↓reduceIte, fadd_comm]
  have hd_eq_zero : ∀ x y, d x y = fzero ↔ x = y := by
    intro x y; constructor
    · intro h
      cases x <;> cases y <;> simp only [d, kannanCounterD] at h
      · rfl
      · exact False.elim (fne_of_lt fzero_lt_one h.symm)
      · exact False.elim (fne_of_lt (fmul_pos hαpos (fpow_pos hqpos _)) h.symm)
      · exact False.elim (fne_of_lt fzero_lt_one h.symm)
      · rfl
      · exact False.elim (fne_of_lt hqpos h.symm)
      · exact False.elim (fne_of_lt (fmul_pos hαpos (fpow_pos hqpos _)) h.symm)
      · exact False.elim (fne_of_lt hqpos h.symm)
      · rename_i n m
        by_cases hnm : n = m
        · subst hnm; rfl
        · simp only [hnm, ↓reduceIte] at h
          have hpos : flt fzero (fmul α (fadd (fpow q n) (fpow q m))) := by
            apply fmul_pos hαpos
            have := fadd_lt_add (fpow_pos hqpos n) (fpow_pos hqpos m)
            rw [fzero_add] at this; exact this
          exact False.elim (fne_of_lt hpos h.symm)
    · intro h; subst h; cases x <;> simp [d, kannanCounterD]
  -- Triangle inequality on the star metric {a} ∪ {pt n}
  have hstar_tri : ∀ x y z : KannanCounterX, x ≠ .b → y ≠ .b → z ≠ .b →
      fle (d x z) (fadd (d x y) (d y z)) := by
    intro x y z hx hy hz
    cases x with
    | b => exact absurd rfl hx
    | a =>
      cases z with
      | b => exact absurd rfl hz
      | a =>
        simp only [d, kannanCounterD]
        have h := fadd_le_add (hd_nonneg .a y) (hd_nonneg y .a)
        rw [fzero_add] at h; exact h
      | pt m =>
        cases y with
        | b => exact absurd rfl hy
        | a => simp only [d, kannanCounterD, fzero_add]; exact fle_refl _
        | pt k =>
          simp only [d, kannanCounterD]
          by_cases hkm : k = m
          · subst hkm; simp only [↓reduceIte, fadd_zero]; exact fle_refl _
          · simp only [hkm, ↓reduceIte]
            rw [fleft_distrib]
            have h0 : fle fzero (fadd (fmul α (fpow q k)) (fmul α (fpow q k))) := by
              rw [← fzero_add (fzero : R)]
              exact fadd_le_add (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
                                (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
            have h1 := fadd_le_add_right h0 (fmul α (fpow q m))
            rw [fzero_add, fadd_assoc] at h1
            exact h1
    | pt n =>
      cases z with
      | b => exact absurd rfl hz
      | a =>
        cases y with
        | b => exact absurd rfl hy
        | a => simp only [d, kannanCounterD, fadd_zero]; exact fle_refl _
        | pt k =>
          simp only [d, kannanCounterD]
          by_cases hnk : n = k
          · subst hnk; simp only [↓reduceIte, fzero_add]; exact fle_refl _
          · simp only [hnk, ↓reduceIte]
            rw [fleft_distrib, fadd_assoc]
            have h0 : fle fzero (fadd (fmul α (fpow q k)) (fmul α (fpow q k))) := by
              rw [← fzero_add (fzero : R)]
              exact fadd_le_add (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
                                (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
            have h1 := fadd_le_add_left h0 (fmul α (fpow q n))
            rw [fadd_zero] at h1; exact h1
      | pt m =>
        by_cases hnm : n = m
        · subst hnm; simp only [d, kannanCounterD, ↓reduceIte]
          have h := fadd_le_add (hd_nonneg (.pt n) y) (hd_nonneg y (.pt n))
          rw [fzero_add] at h; exact h
        · cases y with
          | b => exact absurd rfl hy
          | a =>
            simp only [d, kannanCounterD, hnm, ↓reduceIte]
            rw [fleft_distrib]; exact fle_refl _
          | pt k =>
            simp only [d, kannanCounterD, hnm, ↓reduceIte]
            by_cases hnk : n = k
            · subst hnk; simp only [↓reduceIte, hnm, fzero_add]; exact fle_refl _
            · by_cases hkm : k = m
              · subst hkm; simp only [hnk, ↓reduceIte, fadd_zero]; exact fle_refl _
              · simp only [hnk, hkm, ↓reduceIte]
                rw [fleft_distrib, fleft_distrib, fleft_distrib]
                have h2k : fle fzero (fadd (fmul α (fpow q k)) (fmul α (fpow q k))) := by
                  have h := fadd_le_add (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
                                        (fle_of_lt (fmul_pos hαpos (fpow_pos hqpos k)))
                  rw [fzero_add] at h; exact h
                have h1 := fadd_le_add_left h2k (fadd (fmul α (fpow q n)) (fmul α (fpow q m)))
                rw [fadd_zero] at h1
                have hrearr :
                    fadd (fadd (fmul α (fpow q n)) (fmul α (fpow q m)))
                         (fadd (fmul α (fpow q k)) (fmul α (fpow q k))) =
                    fadd (fadd (fmul α (fpow q n)) (fmul α (fpow q k)))
                         (fadd (fmul α (fpow q k)) (fmul α (fpow q m))) := by
                  rw [fadd_assoc (fmul α (fpow q n)), fadd_assoc (fmul α (fpow q n))]
                  congr 1
                  rw [← fadd_assoc (fmul α (fpow q m)),
                      fadd_comm (fmul α (fpow q m)) (fmul α (fpow q k)),
                      fadd_assoc (fmul α (fpow q k)),
                      fadd_comm (fmul α (fpow q m)) (fmul α (fpow q k))]
                rw [hrearr] at h1; exact h1
  -- Bound on non-b pairs: d(x, y) ≤ q^2 < q
  have hnonb_le_q2 : ∀ x y : KannanCounterX, x ≠ .b → y ≠ .b → fle (d x y) (fmul q q) := by
    intro x y hx hy
    cases x with
    | b => exact absurd rfl hx
    | a =>
      cases y with
      | b => exact absurd rfl hy
      | a => simp only [d, kannanCounterD]; exact fmul_nonneg hq0 hq0
      | pt m =>
        simp only [d, kannanCounterD]
        have h1 : fle (fmul α (fpow q m)) α := by
          have := fmul_le_mul_of_nonneg_left (fpow_le_one hq0 (fle_of_lt hq1) m) (fle_of_lt hαpos)
          rw [fmul_one] at this; exact this
        have h2 : fle α (fmul q q) := by
          rw [← h2α, ftwo_mul]
          have := fadd_le_add_left (fle_of_lt hαpos) α; rw [fadd_zero] at this; exact this
        exact fle_trans h1 h2
    | pt n =>
      cases y with
      | b => exact absurd rfl hy
      | a =>
        simp only [d, kannanCounterD]
        have h1 : fle (fmul α (fpow q n)) α := by
          have := fmul_le_mul_of_nonneg_left (fpow_le_one hq0 (fle_of_lt hq1) n) (fle_of_lt hαpos)
          rw [fmul_one] at this; exact this
        have h2 : fle α (fmul q q) := by
          rw [← h2α, ftwo_mul]
          have := fadd_le_add_left (fle_of_lt hαpos) α; rw [fadd_zero] at this; exact this
        exact fle_trans h1 h2
      | pt m =>
        simp only [d, kannanCounterD]
        by_cases hnm : n = m
        · simp only [hnm, ↓reduceIte]; exact fmul_nonneg hq0 hq0
        · simp only [hnm, ↓reduceIte]
          have hsum_le : fle (fadd (fpow q n) (fpow q m)) (fofNat 2) := by
            rw [fofNat_two_eq]
            exact fadd_le_add (fpow_le_one hq0 (fle_of_lt hq1) n) (fpow_le_one hq0 (fle_of_lt hq1) m)
          have h1 := fmul_le_mul_of_nonneg_left hsum_le (fle_of_lt hαpos)
          rw [fmul_comm α (fofNat 2), h2α] at h1; exact h1
  -- Verify poly_ineq for all (nu+2)-tuples
  have hpoly : ∀ (pts : Fin (nu + 2) → KannanCounterX),
      (∀ i j : Fin nu, i ≠ j → pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨j.val + 1, by omega⟩) →
      (∀ i : Fin nu, pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨0, by omega⟩ ∧
                     pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨nu + 1, by omega⟩) →
      fle (fmul (fofNat 2) (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)))
          (upperSum (fun i j => d (pts i) (pts j))) := by
    intro pts hmid hend
    rw [ftwo_mul, upperSum_split]
    -- Suffices to bound d(pts 0, pts (nu+1)) by the remaining three sums
    apply fadd_le_add_left
    let S1 := finSum (fun i : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩))
    let S2 := upperSum (fun i j : Fin nu => d (pts ⟨i.val + 1, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
    let S3 := finSum (fun i : Fin nu => d (pts ⟨i.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩))
    have hS1_nn : fle fzero S1 := finSum_nonneg (fun i => hd_nonneg _ _)
    have hS2_nn : fle fzero S2 := finSum_nonneg (fun i => finSum_nonneg (fun j => by
      by_cases h : i.val < j.val <;> simp [h, hd_nonneg, fle_refl]))
    have hS3_nn : fle fzero S3 := finSum_nonneg (fun i => hd_nonneg _ _)
    show fle (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)) (fadd S1 (fadd S2 S3))
    -- Case split on where .b appears
    by_cases h0b : pts ⟨0, by omega⟩ = .b
    · -- pts 0 = .b
      cases hlast : pts ⟨nu + 1, by omega⟩ with
      | b =>
        rw [h0b]; simp only [d, kannanCounterD]
        have h23 : fle fzero (fadd S2 S3) := by
          have := fadd_le_add hS2_nn hS3_nn; rw [fzero_add] at this; exact this
        have h123 := fadd_le_add hS1_nn h23; rw [fzero_add] at h123; exact h123
      | a =>
        -- {pts 0, pts (nu+1)} = {.b, .a}, so d = 1, and every mid point is .pt _ so d(.b, mid i) = q
        rw [h0b]; simp only [d, kannanCounterD]
        have hS1_ge : fle (fmul (fofNat nu) q) S1 := by
          rw [← finSum_const nu q]
          apply finSum_le_finSum; intro i
          have hne0 : pts ⟨i.val + 1, by omega⟩ ≠ .b := by rw [← h0b]; exact (hend i).1
          have hnel : pts ⟨i.val + 1, by omega⟩ ≠ .a := by rw [← hlast]; exact (hend i).2
          rw [h0b]
          cases hm : pts ⟨i.val + 1, by omega⟩ with
          | a => exact absurd hm hnel
          | b => exact absurd hm hne0
          | pt n => simp only [d, kannanCounterD]; exact fle_refl q
        have htail_nn : fle fzero (fadd S2 S3) := by
          rw [← fzero_add (fzero : R)]; exact fadd_le_add hS2_nn hS3_nn
        have h1 := fadd_le_add_left htail_nn S1; rw [fadd_zero] at h1
        exact fle_trans hqnu (fle_trans hS1_ge h1)
      | pt m =>
        -- pts 0 = .b, pts (nu+1) = .pt m, so d = q. Since nu ≥ 3, at least one mid point is .pt _
        rw [h0b]; simp only [d, kannanCounterD]
        have hex_pt : ∃ i : Fin nu, ∃ k : Nat, pts ⟨i.val + 1, by omega⟩ = .pt k := by
          let i0 : Fin nu := ⟨0, by omega⟩
          let i1 : Fin nu := ⟨1, by omega⟩
          cases hm0 : pts ⟨i0.val + 1, by omega⟩ with
          | pt k => exact ⟨i0, k, hm0⟩
          | b => exact absurd hm0 (by rw [← h0b]; exact (hend i0).1)
          | a =>
            cases hm1 : pts ⟨i1.val + 1, by omega⟩ with
            | pt k => exact ⟨i1, k, hm1⟩
            | b => exact absurd hm1 (by rw [← h0b]; exact (hend i1).1)
            | a => exact absurd (hm0.trans hm1.symm) (hmid i0 i1 (fun heq => by
                have := congrArg Fin.val heq; simp [i0, i1] at this))
        obtain ⟨i, k, hik⟩ := hex_pt
        have hmem : fle (d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩)) S1 :=
          le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
            (fun j => hd_nonneg _ _) i
        rw [h0b, hik] at hmem; simp only [d, kannanCounterD] at hmem
        have htail_nn : fle fzero (fadd S2 S3) := by
          rw [← fzero_add (fzero : R)]; exact fadd_le_add hS2_nn hS3_nn
        have h1 := fadd_le_add_left htail_nn S1; rw [fadd_zero] at h1
        exact fle_trans hmem h1
    · -- pts 0 ≠ .b
      by_cases hlb : pts ⟨nu + 1, by omega⟩ = .b
      · -- pts (nu+1) = .b, symmetric to above using S3
        cases hfirst : pts ⟨0, by omega⟩ with
        | b => exact absurd hfirst h0b
        | a =>
          rw [hlb]; simp only [d, kannanCounterD]
          have hS3_ge : fle (fmul (fofNat nu) q) S3 := by
            rw [← finSum_const nu q]
            apply finSum_le_finSum; intro i
            have hne0 : pts ⟨i.val + 1, by omega⟩ ≠ .a := by rw [← hfirst]; exact (hend i).1
            have hnel : pts ⟨i.val + 1, by omega⟩ ≠ .b := by rw [← hlb]; exact (hend i).2
            rw [hlb]
            cases hm : pts ⟨i.val + 1, by omega⟩ with
            | a => exact absurd hm hne0
            | b => exact absurd hm hnel
            | pt n => simp only [d, kannanCounterD]; exact fle_refl q
          have hhead_nn : fle fzero (fadd S1 S2) := by
            rw [← fzero_add (fzero : R)]; exact fadd_le_add hS1_nn hS2_nn
          have h1 := fadd_le_add_right hhead_nn S3; rw [fzero_add, fadd_assoc] at h1
          exact fle_trans hqnu (fle_trans hS3_ge h1)
        | pt m =>
          rw [hlb]; simp only [d, kannanCounterD]
          have hex_pt : ∃ i : Fin nu, ∃ k : Nat, pts ⟨i.val + 1, by omega⟩ = .pt k := by
            let i0 : Fin nu := ⟨0, by omega⟩
            let i1 : Fin nu := ⟨1, by omega⟩
            cases hm0 : pts ⟨i0.val + 1, by omega⟩ with
            | pt k => exact ⟨i0, k, hm0⟩
            | b => exact absurd hm0 (by rw [← hlb]; exact (hend i0).2)
            | a =>
              cases hm1 : pts ⟨i1.val + 1, by omega⟩ with
              | pt k => exact ⟨i1, k, hm1⟩
              | b => exact absurd hm1 (by rw [← hlb]; exact (hend i1).2)
              | a => exact absurd (hm0.trans hm1.symm) (hmid i0 i1 (fun heq => by
                have := congrArg Fin.val heq; simp [i0, i1] at this))
          obtain ⟨i, k, hik⟩ := hex_pt
          have hmem : fle (d (pts ⟨i.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩)) S3 :=
            le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨j.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩))
              (fun j => hd_nonneg _ _) i
          rw [hlb, hik] at hmem; simp only [d, kannanCounterD] at hmem
          have hhead_nn : fle fzero (fadd S1 S2) := by
            rw [← fzero_add (fzero : R)]; exact fadd_le_add hS1_nn hS2_nn
          have h1 := fadd_le_add_right hhead_nn S3; rw [fzero_add, fadd_assoc] at h1
          exact fle_trans hmem h1
      · -- Neither pts 0 nor pts (nu+1) is .b
        by_cases hmidb : ∃ i : Fin nu, pts ⟨i.val + 1, by omega⟩ = .b
        · -- Some intermediate point is .b: then d(pts 0, pts (nu+1)) ≤ q^2 < q ≤ d(pts 0, .b) ≤ S1
          obtain ⟨i, hib⟩ := hmidb
          have hd_le_q : fle (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)) q :=
            fle_trans (hnonb_le_q2 _ _ h0b hlb) (fle_of_lt hq2_lt_q)
          have hq_le_edge : fle q (d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩)) := by
            rw [hib]
            cases h0 : pts ⟨0, by omega⟩ with
            | b => exact absurd h0 h0b
            | a => simp only [d, kannanCounterD]; exact fle_of_lt hq1
            | pt n => simp only [d, kannanCounterD]; exact fle_refl q
          have hmem : fle (d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩)) S1 :=
            le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
              (fun j => hd_nonneg _ _) i
          have htail_nn : fle fzero (fadd S2 S3) := by
            rw [← fzero_add (fzero : R)]; exact fadd_le_add hS2_nn hS3_nn
          have h1 := fadd_le_add_left htail_nn S1; rw [fadd_zero] at h1
          exact fle_trans hd_le_q (fle_trans hq_le_edge (fle_trans hmem h1))
        · -- No point is .b: use star triangle inequality through pts 1!
          let i0 : Fin nu := ⟨0, by omega⟩
          have h1nb : pts ⟨i0.val + 1, by omega⟩ ≠ .b := fun h => hmidb ⟨i0, h⟩
          have htri := hstar_tri (pts ⟨0, by omega⟩) (pts ⟨i0.val + 1, by omega⟩)
                                 (pts ⟨nu + 1, by omega⟩) h0b h1nb hlb
          have hmem1 : fle (d (pts ⟨0, by omega⟩) (pts ⟨i0.val + 1, by omega⟩)) S1 :=
            le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
              (fun j => hd_nonneg _ _) i0
          have hmem3 : fle (d (pts ⟨i0.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩)) S3 :=
            le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨j.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩))
              (fun j => hd_nonneg _ _) i0
          have hS3_le : fle S3 (fadd S2 S3) := by
            have := fadd_le_add_right hS2_nn S3; rw [fzero_add] at this; exact this
          exact fle_trans htri (fadd_le_add hmem1 (fle_trans hmem3 hS3_le))
  let S : NuGBMS R nu KannanCounterX := ⟨d, hd_nonneg, hd_eq_zero, hd_symm, hpoly⟩
  -- 1. Prove S is complete
  have hcomp : IsComplete S := by
    intro seq hcauchy
    by_cases hconst : ∃ N : Nat, ∃ c : KannanCounterX, ∀ n : Nat, N ≤ n → seq n = c
    · obtain ⟨N, c, hc⟩ := hconst
      refine ⟨c, fun ε hε => ⟨N, fun n hn => ?_⟩⟩
      rw [hc n hn, S.self_eq_zero]; exact hε
    · -- Not eventually constant => must converge to .a!
      refine ⟨.a, fun ε hε => ?_⟩
      -- Choose M so that α * q^M < ε (and α * q^M < q)
      have hεα : flt fzero (fdiv ε α) := fdiv_pos hε hαpos
      obtain ⟨M, hM⟩ := fpow_lt_of_lt_one hq0 hq1 hεα
      -- Let δ = min(q, α * q^M) > 0; wait: α * q^M ≤ α < q^2 < q already!
      let δ : R := fmul α (fpow q M)
      have hδpos : flt fzero δ := fmul_pos hαpos (fpow_pos hqpos M)
      have hδ_lt_q : flt δ q := by
        have h1 : fle δ α := by
          have := fmul_le_mul_of_nonneg_left (fpow_le_one hq0 (fle_of_lt hq1) M) (fle_of_lt hαpos)
          rw [fmul_one] at this; exact this
        have h2 : fle α (fmul q q) := by
          rw [← h2α, ftwo_mul]
          have := fadd_le_add_left (fle_of_lt hαpos) α; rw [fadd_zero] at this; exact this
        exact flt_of_le_of_lt (fle_trans h1 h2) hq2_lt_q
      obtain ⟨N, hN⟩ := hcauchy δ hδpos
      -- Since seq is not eventually constant, for every n ≥ N there exists m ≥ N with seq m ≠ seq n
      have hne_ex : ∀ n : Nat, N ≤ n → ∃ m : Nat, N ≤ m ∧ seq m ≠ seq n := by
        intro n _
        by_cases hall : ∀ m : Nat, N ≤ m → seq m = seq n
        · exact False.elim (hconst ⟨N, seq n, hall⟩)
        · exact Classical.byContradiction (fun hno =>
            hall (fun m hm => Classical.byContradiction (fun hne => hno ⟨m, hm, hne⟩)))
      refine ⟨N, fun n hn => ?_⟩
      obtain ⟨m, hm, hmn⟩ := hne_ex n hn
      have hlt_δ : flt (d (seq n) (seq m)) δ := hN n m hn hm
      cases hsn : seq n with
      | a => simp only [S, d, kannanCounterD]; exact hε
      | b =>
        exfalso
        rw [hsn] at hlt_δ hmn
        cases hsm : seq m with
        | b => exact hmn (hsm.trans rfl)
        | a =>
          rw [hsm] at hlt_δ; simp only [d, kannanCounterD] at hlt_δ
          exact flt_irrefl fone (flt_trans hlt_δ (flt_trans hδ_lt_q hq1))
        | pt k =>
          rw [hsm] at hlt_δ; simp only [d, kannanCounterD] at hlt_δ
          exact flt_irrefl q (flt_trans hlt_δ hδ_lt_q)
      | pt k =>
        -- Show M ≤ k, hence d(pt k, a) = α * q^k ≤ α * q^M < ε
        have hMk : M ≤ k := by
          apply Classical.byContradiction; intro hklt
          have hkle : k ≤ M := by omega
          have hpow_ge : fle (fpow q M) (fpow q k) := fpow_anti hq0 (fle_of_lt hq1) hkle
          rw [hsn] at hlt_δ hmn
          cases hsm : seq m with
          | b =>
            rw [hsm] at hlt_δ; simp only [d, kannanCounterD] at hlt_δ
            exact flt_irrefl q (flt_trans hlt_δ hδ_lt_q)
          | a =>
            rw [hsm] at hlt_δ; simp only [d, kannanCounterD] at hlt_δ
            have hge := fmul_le_mul_of_nonneg_left hpow_ge (fle_of_lt hαpos)
            exact fnot_lt_of_le hge hlt_δ
          | pt j =>
            rw [hsm] at hlt_δ hmn
            have hkj : k ≠ j := fun heq => hmn (congrArg KannanCounterX.pt heq.symm)
            simp only [d, kannanCounterD, hkj, ↓reduceIte] at hlt_δ
            have hge1 : fle (fpow q k) (fadd (fpow q k) (fpow q j)) := by
              have := fadd_le_add_left (fpow_nonneg hq0 j) (fpow q k)
              rw [fadd_zero] at this; exact this
            have hge := fmul_le_mul_of_nonneg_left (fle_trans hpow_ge hge1) (fle_of_lt hαpos)
            exact fnot_lt_of_le hge hlt_δ
        show flt (d (.pt k) .a) ε
        simp only [d, kannanCounterD]
        have h1 : fle (fmul α (fpow q k)) (fmul α (fpow q M)) :=
          fmul_le_mul_of_nonneg_left (fpow_anti hq0 (fle_of_lt hq1) hMk) (fle_of_lt hαpos)
        have h2 : flt (fmul α (fpow q M)) ε := by
          have := fmul_lt_mul_of_pos_left (hM M (Nat.le_refl M)) hαpos
          rw [fmul_comm α (fdiv ε α), fdiv_mul_cancel (fun h0 => fne_of_lt hαpos h0.symm)] at this
          exact this
        exact flt_of_le_of_lt h1 h2
  -- 2. Verify Kannan contraction for all pairs (x, y)
  have hkan : ∀ x y : KannanCounterX,
      fle (S.d (kannanCounterT x) (kannanCounterT y))
          (fmul q (fadd (S.d x (kannanCounterT x)) (S.d y (kannanCounterT y)))) := by
    intro x y
    -- Helper: d(x, T x) for each constructor
    cases x <;> cases y <;> simp only [S, d, kannanCounterT, kannanCounterD]
    · -- (a, a): 0 ≤ q * (1 + 1)
      exact fmul_nonneg hq0 (by rw [← fzero_add (fzero : R)]; exact fadd_le_add fzero_le_one fzero_le_one)
    · -- (a, b): q ≤ q * (1 + q)
      rw [fleft_distrib, fmul_one]
      have := fadd_le_add_left (fmul_nonneg hq0 hq0) q; rw [fadd_zero] at this; exact this
    · -- (a, pt m): q ≤ q * (1 + d(pt m, pt (m+1)))
      rename_i m
      rw [fleft_distrib, fmul_one]
      have hnn : fle fzero (d (.pt m) (.pt (m + 1))) := hd_nonneg _ _
      have := fadd_le_add_left (fmul_nonneg hq0 hnn) q; rw [fadd_zero] at this; exact this
    · -- (b, a): q ≤ q * (q + 1)
      rw [fleft_distrib, fmul_one, fadd_comm]
      have := fadd_le_add_left (fmul_nonneg hq0 hq0) q; rw [fadd_zero] at this; exact this
    · -- (b, b): 0 ≤ q * (q + q)
      simp only [↓reduceIte]
      exact fmul_nonneg hq0 (by rw [← fzero_add (fzero : R)]; exact fadd_le_add hq0 hq0)
    · -- (b, pt m): d(pt 0, pt (m+1)) ≤ q * (q + d(pt m, pt (m+1)))
      rename_i m
      have hne0 : (0 : Nat) ≠ m + 1 := by omega
      simp only [hne0, ↓reduceIte]
      have hle_q2 : fle (fmul α (fadd (fpow q 0) (fpow q (m + 1)))) (fmul q q) := by
        have hsum : fle (fadd (fpow q 0) (fpow q (m + 1))) (fofNat 2) := by
          rw [fofNat_two_eq]
          exact fadd_le_add (fpow_le_one hq0 (fle_of_lt hq1) 0) (fpow_le_one hq0 (fle_of_lt hq1) (m + 1))
        have h1 := fmul_le_mul_of_nonneg_left hsum (fle_of_lt hαpos)
        rw [fmul_comm α (fofNat 2), h2α] at h1; exact h1
      rw [fleft_distrib q]
      have hnn : fle fzero (d (.pt m) (.pt (m + 1))) := hd_nonneg _ _
      have h2 := fadd_le_add_left (fmul_nonneg hq0 hnn) (fmul q q)
      rw [fadd_zero] at h2
      exact fle_trans hle_q2 h2
    · -- (pt n, a): q ≤ q * (d(pt n, pt (n+1)) + 1)
      rename_i n
      rw [fleft_distrib q, fmul_one, fadd_comm]
      have hnn : fle fzero (d (.pt n) (.pt (n + 1))) := hd_nonneg _ _
      have := fadd_le_add_left (fmul_nonneg hq0 hnn) q; rw [fadd_zero] at this; exact this
    · -- (pt n, b): d(pt (n+1), pt 0) ≤ q * (d(pt n, pt (n+1)) + q)
      rename_i n
      have hne0 : n + 1 ≠ (0 : Nat) := by omega
      simp only [hne0, ↓reduceIte]
      have hle_q2 : fle (fmul α (fadd (fpow q (n + 1)) (fpow q 0))) (fmul q q) := by
        have hsum : fle (fadd (fpow q (n + 1)) (fpow q 0)) (fofNat 2) := by
          rw [fofNat_two_eq]
          exact fadd_le_add (fpow_le_one hq0 (fle_of_lt hq1) (n + 1)) (fpow_le_one hq0 (fle_of_lt hq1) 0)
        have h1 := fmul_le_mul_of_nonneg_left hsum (fle_of_lt hαpos)
        rw [fmul_comm α (fofNat 2), h2α] at h1; exact h1
      rw [fleft_distrib q]
      have hnn : fle fzero (d (.pt n) (.pt (n + 1))) := hd_nonneg _ _
      have h2 := fadd_le_add_right (fmul_nonneg hq0 hnn) (fmul q q)
      rw [fzero_add] at h2
      exact fle_trans hle_q2 h2
    · -- (pt n, pt m):
      rename_i n m
      have hne1 : n ≠ n + 1 := by omega
      have hne2 : m ≠ m + 1 := by omega
      simp only [hne1, hne2, ↓reduceIte]
      by_cases hnm : n + 1 = m + 1
      · have hnm' : n = m := by omega
        subst hnm'
        simp only [↓reduceIte]
        have hnn1 : fle fzero (fmul α (fadd (fpow q n) (fpow q (n + 1)))) :=
          fle_of_lt (fmul_pos hαpos (by have := fadd_lt_add (fpow_pos hqpos n) (fpow_pos hqpos (n + 1)); rw [fzero_add] at this; exact this))
        have hsum := fadd_le_add hnn1 hnn1; rw [fzero_add] at hsum
        exact fmul_nonneg hq0 hsum
      · simp only [hnm, ↓reduceIte]
        -- LHS = α * (q^{n+1} + q^{m+1}) = q * α * (q^n + q^m)
        -- RHS = q * (α * (q^n + q^{n+1}) + α * (q^m + q^{m+1}))
        have hlhs_eq : fmul α (fadd (fpow q (n + 1)) (fpow q (m + 1))) =
                       fmul q (fmul α (fadd (fpow q n) (fpow q m))) := by
          change fmul α (fadd (fmul (fpow q n) q) (fmul (fpow q m) q)) = _
          rw [← fright_distrib, fmul_comm (fadd (fpow q n) (fpow q m)) q,
              ← fmul_assoc, fmul_comm α q, fmul_assoc]
        rw [hlhs_eq]
        apply fmul_le_mul_of_nonneg_left _ hq0
        rw [← fleft_distrib]
        apply fmul_le_mul_of_nonneg_left _ (fle_of_lt hαpos)
        have h1 : fle (fpow q n) (fadd (fpow q n) (fpow q (n + 1))) := by
          have := fadd_le_add_left (fpow_nonneg hq0 (n + 1)) (fpow q n)
          rw [fadd_zero] at this; exact this
        have h2 : fle (fpow q m) (fadd (fpow q m) (fpow q (m + 1))) := by
          have := fadd_le_add_left (fpow_nonneg hq0 (m + 1)) (fpow q m)
          rw [fadd_zero] at this; exact this
        exact fadd_le_add h1 h2
  -- 3. No fixed point
  have hnofix : ∀ x : KannanCounterX, kannanCounterT x ≠ x := by
    intro x; cases x with
    | a => intro h; cases h
    | b => intro h; cases h
    | pt n => intro h; injection h with h'; omega
  exact ⟨S, hcomp, hkan, hnofix⟩

/-! ## Section 7: Open Problem 6 (Part 1) — Non-Metrizability of 3-g.B.m.s. (and every ν-g.B.m.s., ν ≥ 2) -/

/-- Distance function on `Nat` for the non-metrizable ν-g.B.m.s. counterexample:
    `d(x, x) = 0`, `d(0, n) = d(1, n) = 1/n` for `n ≥ 2`, and `d(x, y) = 1` otherwise. -/
def nonMetD {R : Type u} [ArchimedeanOrderedField R] (x y : Nat) : R :=
  if x = y then fzero
  else if x < 2 ∧ 2 ≤ y then fdiv fone (fofNat y)
  else if y < 2 ∧ 2 ≤ x then fdiv fone (fofNat x)
  else fone

/-- **Theorem (Open Problem 6, Part 1 — Non-unique limits in every ν-g.B.m.s. class, ν ≥ 2)**:
    For every `nu ≥ 2` (in particular `nu = 3`, i.e., 3-g.B.m.s.), there exists a ν-g.B.m.s.
    `(Nat, nonMetD)` in which the sequence `n ↦ n + 2` converges simultaneously to both `0` and `1`. -/
theorem nu_gbms_non_unique_limits {R : Type u} [ArchimedeanOrderedField R]
    (nu : Nat) (hnu : 2 ≤ nu) :
    ∃ (S : NuGBMS R nu Nat),
      ConvergesTo S (fun n => n + 2) 0 ∧ ConvergesTo S (fun n => n + 2) 1 ∧ (0 : Nat) ≠ 1 := by
  let d : Nat → Nat → R := nonMetD
  have hd_nonneg : ∀ x y, fle fzero (d x y) := by
    intro x y; unfold d nonMetD
    split
    · exact fle_refl _
    · split
      · rename_i h1 h2; exact fle_of_lt (fdiv_pos fzero_lt_one (fofNat_pos (by omega)))
      · split
        · rename_i h1 h2 h3; exact fle_of_lt (fdiv_pos fzero_lt_one (fofNat_pos (by omega)))
        · exact fzero_le_one
  have hd_le_one : ∀ x y, fle (d x y) fone := by
    intro x y; unfold d nonMetD
    split
    · exact fzero_le_one
    · split
      · rename_i h1 h2
        rw [fdiv_le_iff (fofNat_pos (by omega)), fone_mul]
        have h1le : fle (fofNat 1 : R) (fofNat y) := fofNat_mono (by omega)
        have hf1 : (fofNat 1 : R) = fone := by simp [fofNat, fzero_add]
        rw [hf1] at h1le; exact h1le
      · split
        · rename_i h1 h2 h3
          rw [fdiv_le_iff (fofNat_pos (by omega)), fone_mul]
          have h1le : fle (fofNat 1 : R) (fofNat x) := fofNat_mono (by omega)
          have hf1 : (fofNat 1 : R) = fone := by simp [fofNat, fzero_add]
          rw [hf1] at h1le; exact h1le
        · exact fle_refl _
  have hd_symm : ∀ x y, d x y = d y x := by
    intro x y; unfold d nonMetD
    by_cases hxy : x = y
    · subst hxy; simp
    · have hyx : y ≠ x := Ne.symm hxy
      simp only [hxy, hyx, ↓reduceIte]
      by_cases h1 : x < 2 ∧ 2 ≤ y
      · have h2 : ¬ (y < 2 ∧ 2 ≤ x) := by omega
        simp [h1, h2]
      · by_cases h2 : y < 2 ∧ 2 ≤ x
        · simp [h1, h2]
        · simp [h1, h2]
  have hd_eq_zero : ∀ x y, d x y = fzero ↔ x = y := by
    intro x y; constructor
    · intro h; unfold d nonMetD at h
      by_cases hxy : x = y
      · exact hxy
      · simp only [hxy, ↓reduceIte] at h
        split at h
        · rename_i h1; exact False.elim (fne_of_lt (fdiv_pos fzero_lt_one (fofNat_pos (by omega))) h.symm)
        · split at h
          · rename_i h1 h2; exact False.elim (fne_of_lt (fdiv_pos fzero_lt_one (fofNat_pos (by omega))) h.symm)
          · exact False.elim (fne_of_lt fzero_lt_one h.symm)
    · intro h; subst h; simp [d, nonMetD]
  -- Helper: if x ≠ y and both are < 2 or both are ≥ 2, then d(x, y) = 1
  have hd_eq_one_same_side : ∀ x y : Nat, x ≠ y → ((x < 2 ∧ y < 2) ∨ (2 ≤ x ∧ 2 ≤ y)) → d x y = fone := by
    intro x y hne hside
    unfold d nonMetD
    simp only [hne, ↓reduceIte]
    have h1 : ¬ (x < 2 ∧ 2 ≤ y) := by omega
    have h2 : ¬ (y < 2 ∧ 2 ≤ x) := by omega
    simp [h1, h2]
  -- Verify poly_ineq for any nu ≥ 2
  have hpoly : ∀ (pts : Fin (nu + 2) → Nat),
      (∀ i j : Fin nu, i ≠ j → pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨j.val + 1, by omega⟩) →
      (∀ i : Fin nu, pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨0, by omega⟩ ∧
                     pts ⟨i.val + 1, by omega⟩ ≠ pts ⟨nu + 1, by omega⟩) →
      fle (fmul (fofNat 2) (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)))
          (upperSum (fun i j => d (pts i) (pts j))) := by
    intro pts hmid hend
    rw [ftwo_mul, upperSum_split]
    apply fadd_le_add_left
    let S1 := finSum (fun i : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩))
    let S2 := upperSum (fun i j : Fin nu => d (pts ⟨i.val + 1, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
    let S3 := finSum (fun i : Fin nu => d (pts ⟨i.val + 1, by omega⟩) (pts ⟨nu + 1, by omega⟩))
    have hS1_nn : fle fzero S1 := finSum_nonneg (fun i => hd_nonneg _ _)
    have hS2_nn : fle fzero S2 := finSum_nonneg (fun i => finSum_nonneg (fun j => by
      by_cases h : i.val < j.val <;> simp [h, hd_nonneg, fle_refl]))
    have hS3_nn : fle fzero S3 := finSum_nonneg (fun i => hd_nonneg _ _)
    show fle (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)) (fadd S1 (fadd S2 S3))
    -- It suffices to exhibit ONE pair in S1, S2, or S3 with distance 1 (since d(pts 0, pts (nu+1)) ≤ 1)!
    have hfrom_S1 : ∀ i : Fin nu, d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩) = fone →
        fle (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)) (fadd S1 (fadd S2 S3)) := by
      intro i hi
      have hmem : fle (d (pts ⟨0, by omega⟩) (pts ⟨i.val + 1, by omega⟩)) S1 :=
        le_finSum_of_mem (f := fun j : Fin nu => d (pts ⟨0, by omega⟩) (pts ⟨j.val + 1, by omega⟩))
          (fun j => hd_nonneg _ _) i
      rw [hi] at hmem
      have h23 : fle fzero (fadd S2 S3) := by
        have := fadd_le_add hS2_nn hS3_nn; rw [fzero_add] at this; exact this
      have h1 := fadd_le_add_left h23 S1; rw [fadd_zero] at h1
      exact fle_trans (hd_le_one _ _) (fle_trans hmem h1)
    have hfrom_S2 : ∀ i j : Fin nu, i.val < j.val →
        d (pts ⟨i.val + 1, by omega⟩) (pts ⟨j.val + 1, by omega⟩) = fone →
        fle (d (pts ⟨0, by omega⟩) (pts ⟨nu + 1, by omega⟩)) (fadd S1 (fadd S2 S3)) := by
      intro i j hij hd1
      have hinner_nn : ∀ a : Fin nu,
          fle fzero (finSum (fun b : Fin nu => if a.val < b.val then
            d (pts ⟨a.val + 1, by omega⟩) (pts ⟨b.val + 1, by omega⟩) else fzero)) :=
        fun a => finSum_nonneg (fun b => by by_cases h : a.val < b.val <;> simp [h, hd_nonneg, fle_refl])
      have hmem_in : fle (if i.val < j.val then d (pts ⟨i.val + 1, by omega⟩) (pts ⟨j.val + 1, by omega⟩) else fzero)
                         (finSum (fun b : Fin nu => if i.val < b.val then
                           d (pts ⟨i.val + 1, by omega⟩) (pts ⟨b.val + 1, by omega⟩) else fzero)) :=
        le_finSum_of_mem (f := fun b : Fin nu => if i.val < b.val then
          d (pts ⟨i.val + 1, by omega⟩) (pts ⟨b.val + 1, by omega⟩) else fzero)
          (fun b => by by_cases h : i.val < b.val <;> simp [h, hd_nonneg, fle_refl]) j
      simp only [hij, ↓reduceIte, hd1] at hmem_in
      have hmem_out : fle (finSum (fun b : Fin nu => if i.val < b.val then
                            d (pts ⟨i.val + 1, by omega⟩) (pts ⟨b.val + 1, by omega⟩) else fzero)) S2 :=
        le_finSum_of_mem (f := fun a : Fin nu => finSum (fun b : Fin nu => if a.val < b.val then
          d (pts ⟨a.val + 1, by omega⟩) (pts ⟨b.val + 1, by omega⟩) else fzero)) hinner_nn i
      have h1_le_S2 : fle fone S2 := fle_trans hmem_in hmem_out
      have hS2_le_23 : fle S2 (fadd S2 S3) := by
        have := fadd_le_add_left hS3_nn S2; rw [fadd_zero] at this; exact this
      have h23_le_123 : fle (fadd S2 S3) (fadd S1 (fadd S2 S3)) := by
        have := fadd_le_add_right hS1_nn (fadd S2 S3); rw [fzero_add] at this; exact this
      exact fle_trans (hd_le_one _ _) (fle_trans h1_le_S2 (fle_trans hS2_le_23 h23_le_123))
    -- Look at the first two interior points i0 = 0, i1 = 1 (exist since nu ≥ 2) and pts 0!
    let i0 : Fin nu := ⟨0, by omega⟩
    let i1 : Fin nu := ⟨1, by omega⟩
    have h01_ne : pts ⟨i0.val + 1, by omega⟩ ≠ pts ⟨i1.val + 1, by omega⟩ :=
      hmid i0 i1 (fun heq => by have := congrArg Fin.val heq; simp [i0, i1] at this)
    have hp0_ne_i0 : pts ⟨0, by omega⟩ ≠ pts ⟨i0.val + 1, by omega⟩ := (hend i0).1.symm
    have hp0_ne_i1 : pts ⟨0, by omega⟩ ≠ pts ⟨i1.val + 1, by omega⟩ := (hend i1).1.symm
    -- Pigeonhole on {pts 0, pts 1, pts 2} vs the two sides {< 2} and {≥ 2}!
    by_cases h0s : pts ⟨0, by omega⟩ < 2
    · by_cases h1s : pts ⟨i0.val + 1, by omega⟩ < 2
      · exact hfrom_S1 i0 (hd_eq_one_same_side _ _ hp0_ne_i0 (Or.inl ⟨h0s, h1s⟩))
      · by_cases h2s : pts ⟨i1.val + 1, by omega⟩ < 2
        · exact hfrom_S1 i1 (hd_eq_one_same_side _ _ hp0_ne_i1 (Or.inl ⟨h0s, h2s⟩))
        · exact hfrom_S2 i0 i1 (by simp [i0, i1]) (hd_eq_one_same_side _ _ h01_ne (Or.inr ⟨by omega, by omega⟩))
    · by_cases h1s : 2 ≤ pts ⟨i0.val + 1, by omega⟩
      · exact hfrom_S1 i0 (hd_eq_one_same_side _ _ hp0_ne_i0 (Or.inr ⟨by omega, h1s⟩))
      · by_cases h2s : 2 ≤ pts ⟨i1.val + 1, by omega⟩
        · exact hfrom_S1 i1 (hd_eq_one_same_side _ _ hp0_ne_i1 (Or.inr ⟨by omega, h2s⟩))
        · exact hfrom_S2 i0 i1 (by simp [i0, i1]) (hd_eq_one_same_side _ _ h01_ne (Or.inl ⟨by omega, by omega⟩))
  let S : NuGBMS R nu Nat := ⟨d, hd_nonneg, hd_eq_zero, hd_symm, hpoly⟩
  -- Prove (n ↦ n + 2) converges to both 0 and 1
  have hconv : ∀ a : Nat, a < 2 → ConvergesTo S (fun n => n + 2) a := by
    intro a ha ε hε
    obtain ⟨N, hN⟩ := ArchimedeanOrderedField.archimedean (finv ε)
    rw [← fofNat_eq_rec N] at hN
    refine ⟨N, fun n hn => ?_⟩
    show flt (nonMetD (n + 2) a) ε
    unfold nonMetD
    have hne : n + 2 ≠ a := by omega
    have hnot1 : ¬ (n + 2 < 2 ∧ 2 ≤ a) := by omega
    have h2 : a < 2 ∧ 2 ≤ n + 2 := ⟨ha, by omega⟩
    simp only [hne, hnot1, h2, and_self, ↓reduceIte]
    rw [fdiv_lt_iff (fofNat_pos (by omega))]
    have hNle : fle (fofNat N : R) (fofNat (n + 2)) := fofNat_mono (by omega)
    have hlt := flt_of_lt_of_le hN hNle
    have hmul := fmul_lt_mul_of_pos_left hlt hε
    rw [fmul_inv_cancel (fun h0 => fne_of_lt hε h0.symm)] at hmul
    exact hmul
  exact ⟨S, hconv 0 (by omega), hconv 1 (by omega), by omega⟩

/-- Standard metric space structure over an Archimedean ordered field `R`. -/
structure StdMetric (R : Type u) [ArchimedeanOrderedField R] (X : Type v) where
  ρ : X → X → R
  nonneg : ∀ x y : X, fle fzero (ρ x y)
  eq_zero_iff : ∀ x y : X, ρ x y = fzero ↔ x = y
  symm : ∀ x y : X, ρ x y = ρ y x
  triangle : ∀ x y z : X, fle (ρ x z) (fadd (ρ x y) (ρ y z))

/-- **Corollary (Open Problem 6, Part 1 — Disproof of Metrizability of 3-g.B.m.s. and ν-g.B.m.s.)**:
    For every `nu ≥ 2` (and in particular `nu = 3`, i.e., 3-g.B.m.s.), there exists a ν-g.B.m.s.
    `(Nat, d)` such that NO metric `ρ` on `Nat` can induce the same convergent sequences.
    (In particular, unlike Suzuki–Alamri–Kikkawa [15] for 3-generalized metric spaces,
    NOT every 3-g.B.m.s. is metrizable.) -/
theorem nu_gbms_not_metrizable {R : Type u} [ArchimedeanOrderedField R]
    (nu : Nat) (hnu : 2 ≤ nu) :
    ∃ (S : NuGBMS R nu Nat),
      ¬ ∃ (M : StdMetric R Nat),
        ∀ (seq : Nat → Nat) (a : Nat),
          ConvergesTo S seq a ↔
          (∀ ε : R, flt fzero ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → flt (M.ρ (seq n) a) ε) := by
  obtain ⟨S, h0, h1, h01⟩ := nu_gbms_non_unique_limits (R := R) nu hnu
  refine ⟨S, fun ⟨M, hcompat⟩ => ?_⟩
  have hM0 := (hcompat (fun n => n + 2) 0).mp h0
  have hM1 := (hcompat (fun n => n + 2) 1).mp h1
  have hpos : flt fzero (M.ρ 0 1) := by
    rw [flt_iff]
    exact ⟨M.nonneg 0 1, fun hle => h01 ((M.eq_zero_iff 0 1).mp (fle_antisymm hle (M.nonneg 0 1)))⟩
  have h2pos : flt fzero (fofNat 2 : R) := fofNat_pos (by omega)
  let half : R := fdiv (M.ρ 0 1) (fofNat 2)
  have hhalf_pos : flt fzero half := fdiv_pos hpos h2pos
  obtain ⟨N0, hN0⟩ := hM0 half hhalf_pos
  obtain ⟨N1, hN1⟩ := hM1 half hhalf_pos
  let n := Nat.max N0 N1
  have ht := M.triangle 0 (n + 2) 1
  rw [M.symm 0 (n + 2)] at ht
  have hlt := fadd_lt_add (hN0 n (Nat.le_max_left _ _)) (hN1 n (Nat.le_max_right _ _))
  have hsum : fadd half half = M.ρ 0 1 := by
    rw [← ftwo_mul, fmul_comm, fdiv_mul_cancel (fun h0 => fne_of_lt h2pos h0.symm)]
  rw [hsum] at hlt
  exact flt_irrefl (M.ρ 0 1) (flt_of_le_of_lt ht hlt)

theorem three_gbms_not_metrizable {R : Type u} [ArchimedeanOrderedField R] :
    ∃ (S : NuGBMS R 3 Nat),
      ¬ ∃ (M : StdMetric R Nat),
        ∀ (seq : Nat → Nat) (a : Nat),
          ConvergesTo S seq a ↔
          (∀ ε : R, flt fzero ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → flt (M.ρ (seq n) a) ε) :=
  nu_gbms_not_metrizable 3 (by omega)

end NuGBMSBasics

end GenBranciari

#print axioms GenBranciari.unique_limit_of_cauchy_distinct
#print axioms GenBranciari.banach_fixed_point_nu_gbms
#print axioms GenBranciari.kannan_fixed_point_nu_gbms
#print axioms GenBranciari.kannan_counterexample_nu_gbms
#print axioms GenBranciari.nu_gbms_non_unique_limits
#print axioms GenBranciari.nu_gbms_not_metrizable
#print axioms GenBranciari.three_gbms_not_metrizable

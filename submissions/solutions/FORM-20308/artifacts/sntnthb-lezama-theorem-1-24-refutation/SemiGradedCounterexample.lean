/-
  Disproof of Theorem 1.24 (theorem16.7.13) and Corollary 1.25 (ii) (corollary17.5.14)
  in Oswaldo Lezama, "Some Open Problems in the Context of Skew PBW Extensions and
  Semi-graded Rings", Communications in Mathematics and Statistics 9(3): 347-378 (2021),
  DOI 10.1007/s40304-021-00238-7 (arXiv:1908.04880).

  Self-contained pure Lean 4 (v4.36.0), Init-only, zero external imports.
-/

namespace SemiGradedRefutation

/-! ## Section 1: Fields and a Concrete Characteristic-Zero Field Q -/

class Field (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  add_left_neg : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  left_distrib : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : K, a ≠ zero → mul a (inv a) = one

section FieldLemmas

variable {K : Type} [Field K]

def fzero : K := Field.zero
def fone : K := Field.one
def fadd (a b : K) : K := Field.add a b
def fneg (a : K) : K := Field.neg a
def fsub (a b : K) : K := Field.add a (Field.neg b)
def fmul (a b : K) : K := Field.mul a b
def finv (a : K) : K := Field.inv a

theorem fadd_assoc (a b c : K) : fadd (fadd a b) c = fadd a (fadd b c) := Field.add_assoc a b c
theorem fadd_comm (a b : K) : fadd a b = fadd b a := Field.add_comm a b
theorem fzero_add (a : K) : fadd fzero a = a := Field.zero_add a
theorem fadd_left_neg (a : K) : fadd (fneg a) a = fzero := Field.add_left_neg a
theorem fmul_assoc (a b c : K) : fmul (fmul a b) c = fmul a (fmul b c) := Field.mul_assoc a b c
theorem fmul_comm (a b : K) : fmul a b = fmul b a := Field.mul_comm a b
theorem fone_mul (a : K) : fmul fone a = a := Field.one_mul a
theorem fleft_distrib (a b c : K) : fmul a (fadd b c) = fadd (fmul a b) (fmul a c) :=
  Field.left_distrib a b c
theorem fzero_ne_one : (fzero : K) ≠ fone := Field.zero_ne_one
theorem fmul_inv_cancel (a : K) (ha : a ≠ fzero) : fmul a (finv a) = fone :=
  Field.mul_inv_cancel a ha

def natCast : Nat → K
  | 0 => fzero
  | n + 1 => fadd (natCast n) fone

theorem fadd_zero (a : K) : fadd a fzero = a := by
  rw [fadd_comm, fzero_add]

theorem fadd_right_neg (a : K) : fadd a (fneg a) = fzero := by
  rw [fadd_comm, fadd_left_neg]

theorem fmul_one (a : K) : fmul a fone = a := by
  rw [fmul_comm, fone_mul]

theorem fright_distrib (a b c : K) : fmul (fadd a b) c = fadd (fmul a c) (fmul b c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : K} (h : fadd a b = fadd a c) : b = c := by
  have h1 : fadd (fneg a) (fadd a b) = fadd (fneg a) (fadd a c) := congrArg (fadd (fneg a)) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : K} (h : fadd a c = fadd b c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact fadd_left_cancel h

theorem fmul_zero (a : K) : fmul a fzero = fzero := by
  have h : fadd (fmul a fzero) fzero = fadd (fmul a fzero) (fmul a fzero) := by
    calc fadd (fmul a fzero) fzero = fmul a fzero := fadd_zero _
      _ = fmul a (fadd fzero fzero) := by rw [fzero_add]
      _ = fadd (fmul a fzero) (fmul a fzero) := fleft_distrib _ _ _
  exact (fadd_left_cancel h).symm

theorem fzero_mul (a : K) : fmul fzero a = fzero := by
  rw [fmul_comm, fmul_zero]

theorem fneg_zero : fneg (fzero : K) = fzero := by
  have h : fadd (fneg (fzero : K)) fzero = fadd fzero fzero := by
    rw [fadd_left_neg, fzero_add]
  exact fadd_right_cancel h

theorem fneg_neg (a : K) : fneg (fneg a) = a := by
  have h : fadd (fneg a) (fneg (fneg a)) = fadd (fneg a) a := by
    rw [fadd_right_neg, fadd_left_neg]
  exact fadd_left_cancel h

theorem fneg_add (a b : K) : fneg (fadd a b) = fadd (fneg a) (fneg b) := by
  have h : fadd (fadd a b) (fneg (fadd a b)) = fadd (fadd a b) (fadd (fneg a) (fneg b)) := by
    rw [fadd_right_neg]
    calc fzero = fadd fzero fzero := (fzero_add fzero).symm
      _ = fadd (fadd a (fneg a)) (fadd b (fneg b)) := by rw [fadd_right_neg, fadd_right_neg]
      _ = fadd a (fadd (fneg a) (fadd b (fneg b))) := fadd_assoc _ _ _
      _ = fadd a (fadd (fadd (fneg a) b) (fneg b)) := by rw [← fadd_assoc (fneg a) b (fneg b)]
      _ = fadd a (fadd (fadd b (fneg a)) (fneg b)) := by rw [fadd_comm (fneg a) b]
      _ = fadd a (fadd b (fadd (fneg a) (fneg b))) := by rw [fadd_assoc b (fneg a) (fneg b)]
      _ = fadd (fadd a b) (fadd (fneg a) (fneg b)) := (fadd_assoc _ _ _).symm
  exact fadd_left_cancel h

theorem fmul_neg (a b : K) : fmul a (fneg b) = fneg (fmul a b) := by
  have h : fadd (fmul a b) (fmul a (fneg b)) = fadd (fmul a b) (fneg (fmul a b)) := by
    rw [← fleft_distrib, fadd_right_neg, fmul_zero, fadd_right_neg]
  exact fadd_left_cancel h

theorem fneg_mul (a b : K) : fmul (fneg a) b = fneg (fmul a b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fsub_eq (a b : K) : fsub a b = fadd a (fneg b) := rfl

theorem fsub_self (a : K) : fsub a a = fzero := fadd_right_neg a

theorem fsub_add_cancel (a b : K) : fadd (fsub a b) b = a := by
  rw [fsub_eq, fadd_assoc, fadd_left_neg, fadd_zero]

theorem fadd_sub_cancel (a b : K) : fsub (fadd a b) b = a := by
  rw [fsub_eq, fadd_assoc, fadd_right_neg, fadd_zero]

theorem fmul_eq_zero {a b : K} (h : fmul a b = fzero) : a = fzero ∨ b = fzero := by
  cases Classical.em (a = fzero) with
  | inl ha => exact Or.inl ha
  | inr ha =>
    right
    have h1 : fmul (finv a) (fmul a b) = fmul (finv a) fzero := congrArg (fmul (finv a)) h
    rw [← fmul_assoc, fmul_comm (finv a) a, fmul_inv_cancel a ha, fone_mul, fmul_zero] at h1
    exact h1

theorem finv_mul_cancel (a : K) (ha : a ≠ fzero) : fmul (finv a) a = fone := by
  rw [fmul_comm]
  exact fmul_inv_cancel a ha

theorem fone_ne_zero : (fone : K) ≠ fzero := fun h => fzero_ne_one h.symm

end FieldLemmas

/-! ### Concrete Field Q of Rational Numbers (Characteristic 0) -/

structure QPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def QEquiv (a b : QPair) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def Q : Type := Quot QEquiv

private theorem QPair.den_ne_zero (a : QPair) : (a.den : Int) ≠ 0 :=
  Int.ofNat_ne_zero.mpr (Nat.ne_of_gt a.den_pos)

private def qZeroPair : QPair := ⟨0, 1, Nat.zero_lt_one⟩
private def qOnePair : QPair := ⟨1, 1, Nat.zero_lt_one⟩

private def qAddPair (a b : QPair) : QPair :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den,
    Nat.mul_pos a.den_pos b.den_pos⟩

private def qNegPair (a : QPair) : QPair :=
  ⟨-a.num, a.den, a.den_pos⟩

private def qMulPair (a b : QPair) : QPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

private def qInvPair (a : QPair) : QPair :=
  if h : a.num = 0 then qZeroPair
  else if 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, Int.natAbs_pos.mpr h⟩

private theorem qAddPair_wd {a₁ a₂ b₁ b₂ : QPair}
    (ha : QEquiv a₁ a₂) (hb : QEquiv b₁ b₂) :
    QEquiv (qAddPair a₁ b₁) (qAddPair a₂ b₂) := by
  unfold QEquiv qAddPair at *
  simp only [Int.natCast_mul]
  have h1 : a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den) = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by
    calc a₁.num * ↑b₁.den * (↑a₂.den * ↑b₂.den)
        = (a₁.num * ↑a₂.den) * (↑b₁.den * ↑b₂.den) := by ac_rfl
      _ = (a₂.num * ↑a₁.den) * (↑b₁.den * ↑b₂.den) := by rw [ha]
      _ = a₂.num * ↑b₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  have h2 : b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den) = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by
    calc b₁.num * ↑a₁.den * (↑a₂.den * ↑b₂.den)
        = (b₁.num * ↑b₂.den) * (↑a₁.den * ↑a₂.den) := by ac_rfl
      _ = (b₂.num * ↑b₁.den) * (↑a₁.den * ↑a₂.den) := by rw [hb]
      _ = b₂.num * ↑a₂.den * (↑a₁.den * ↑b₁.den) := by ac_rfl
  rw [Int.add_mul, Int.add_mul, h1, h2]

private theorem qNegPair_wd {a₁ a₂ : QPair} (ha : QEquiv a₁ a₂) :
    QEquiv (qNegPair a₁) (qNegPair a₂) := by
  unfold QEquiv qNegPair at *
  rw [Int.neg_mul, Int.neg_mul, ha]

private theorem qMulPair_wd {a₁ a₂ b₁ b₂ : QPair}
    (ha : QEquiv a₁ a₂) (hb : QEquiv b₁ b₂) :
    QEquiv (qMulPair a₁ b₁) (qMulPair a₂ b₂) := by
  unfold QEquiv qMulPair at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * (↑a₂.den * ↑b₂.den)
      = (a₁.num * ↑a₂.den) * (b₁.num * ↑b₂.den) := by ac_rfl
    _ = (a₂.num * ↑a₁.den) * (b₂.num * ↑b₁.den) := by rw [ha, hb]
    _ = a₂.num * b₂.num * (↑a₁.den * ↑b₁.den) := by ac_rfl

private theorem qEquiv_refl (a : QPair) : QEquiv a a := rfl

private theorem qEquiv_symm {a b : QPair} (h : QEquiv a b) : QEquiv b a := h.symm

private theorem qEquiv_trans {a b c : QPair} (h1 : QEquiv a b) (h2 : QEquiv b c) : QEquiv a c := by
  unfold QEquiv at *
  have hb : (b.den : Int) ≠ 0 := b.den_ne_zero
  have h3 : (a.num * ↑c.den) * ↑b.den = (c.num * ↑a.den) * ↑b.den := by
    calc a.num * ↑c.den * ↑b.den = (a.num * ↑b.den) * ↑c.den := by ac_rfl
      _ = (b.num * ↑a.den) * ↑c.den := by rw [h1]
      _ = (b.num * ↑c.den) * ↑a.den := by ac_rfl
      _ = (c.num * ↑b.den) * ↑a.den := by rw [h2]
      _ = c.num * ↑a.den * ↑b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h3

private theorem qInvPair_eq_helper (a : QPair) (h : a.num ≠ 0) :
    (qInvPair a).num * a.num = (a.den : Int) * ((qInvPair a).den : Int) := by
  unfold qInvPair
  simp only [h, ↓reduceDIte]
  by_cases hpos : 0 < a.num
  · simp only [hpos, ↓reduceIte]
    have habs : (a.num.natAbs : Int) = a.num := Int.natAbs_of_nonneg (Int.le_of_lt hpos)
    rw [habs]
  · simp only [hpos, ↓reduceIte]
    have habs : (a.num.natAbs : Int) = -a.num := by omega
    rw [habs, Int.neg_mul, Int.mul_neg]

private theorem qInvPair_wd {a₁ a₂ : QPair} (ha : QEquiv a₁ a₂) :
    QEquiv (qInvPair a₁) (qInvPair a₂) := by
  by_cases h1 : a₁.num = 0
  · have h2 : a₂.num = 0 := by
      unfold QEquiv at ha
      rw [h1, Int.zero_mul] at ha
      have hd : (a₁.den : Int) ≠ 0 := a₁.den_ne_zero
      have h0 : a₂.num * ↑a₁.den = 0 := ha.symm
      rcases Int.mul_eq_zero.mp h0 with h2 | h2
      · exact h2
      · exact absurd h2 hd
    unfold qInvPair
    simp only [h1, h2, ↓reduceDIte]
    exact qEquiv_refl _
  · have h2 : a₂.num ≠ 0 := by
      intro h2
      unfold QEquiv at ha
      rw [h2, Int.zero_mul] at ha
      rcases Int.mul_eq_zero.mp ha with h | h
      · exact h1 h
      · exact a₂.den_ne_zero h
    have e1 := qInvPair_eq_helper a₁ h1
    have e2 := qInvPair_eq_helper a₂ h2
    unfold QEquiv at *
    have hmul : (qInvPair a₁).num * ↑(qInvPair a₂).den * (a₁.num * a₂.num) =
                (qInvPair a₂).num * ↑(qInvPair a₁).den * (a₁.num * a₂.num) := by
      calc (qInvPair a₁).num * ↑(qInvPair a₂).den * (a₁.num * a₂.num)
          = ((qInvPair a₁).num * a₁.num) * (a₂.num * ↑(qInvPair a₂).den) := by ac_rfl
        _ = (↑a₁.den * ↑(qInvPair a₁).den) * (a₂.num * ↑(qInvPair a₂).den) := by rw [e1]
        _ = (a₂.num * ↑a₁.den) * (↑(qInvPair a₁).den * ↑(qInvPair a₂).den) := by ac_rfl
        _ = (a₁.num * ↑a₂.den) * (↑(qInvPair a₁).den * ↑(qInvPair a₂).den) := by rw [← ha]
        _ = (↑a₂.den * ↑(qInvPair a₂).den) * (a₁.num * ↑(qInvPair a₁).den) := by ac_rfl
        _ = ((qInvPair a₂).num * a₂.num) * (a₁.num * ↑(qInvPair a₁).den) := by rw [← e2]
        _ = (qInvPair a₂).num * ↑(qInvPair a₁).den * (a₁.num * a₂.num) := by ac_rfl
    have hprod : a₁.num * a₂.num ≠ 0 := by
      intro hp
      rcases Int.mul_eq_zero.mp hp with h | h
      · exact h1 h
      · exact h2 h
    exact Int.eq_of_mul_eq_mul_right hprod hmul

private def qZero : Q := Quot.mk QEquiv qZeroPair
private def qOne : Q := Quot.mk QEquiv qOnePair

private def qAdd : Q → Q → Q :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk QEquiv (qAddPair a b))
    (fun _ _ hb => Quot.sound (qAddPair_wd (qEquiv_refl a) hb)))
    (fun a₁ a₂ ha => funext fun x => by
      induction x using Quot.ind with
      | _ b => exact Quot.sound (qAddPair_wd ha (qEquiv_refl b)))

private def qNeg : Q → Q :=
  Quot.lift (fun a => Quot.mk QEquiv (qNegPair a))
    (fun _ _ ha => Quot.sound (qNegPair_wd ha))

private def qMul : Q → Q → Q :=
  Quot.lift (fun a => Quot.lift (fun b => Quot.mk QEquiv (qMulPair a b))
    (fun _ _ hb => Quot.sound (qMulPair_wd (qEquiv_refl a) hb)))
    (fun a₁ a₂ ha => funext fun x => by
      induction x using Quot.ind with
      | _ b => exact Quot.sound (qMulPair_wd ha (qEquiv_refl b)))

private def qInv : Q → Q :=
  Quot.lift (fun a => Quot.mk QEquiv (qInvPair a))
    (fun _ _ ha => Quot.sound (qInvPair_wd ha))

private theorem qEq_of_mk_eq {a b : QPair} (h : Quot.mk QEquiv a = Quot.mk QEquiv b) : QEquiv a b := by
  let f : Q → Prop := Quot.lift (fun x => QEquiv a x) (fun x y hxy =>
    propext ⟨fun hax => qEquiv_trans hax hxy, fun hay => qEquiv_trans hay (qEquiv_symm hxy)⟩)
  have hf : f (Quot.mk QEquiv a) = f (Quot.mk QEquiv b) := congrArg f h
  exact hf.mp (qEquiv_refl a)

instance : Field Q where
  zero := qZero
  one := qOne
  add := qAdd
  neg := qNeg
  mul := qMul
  inv := qInv
  add_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    unfold QEquiv qAddPair
    simp only [Int.natCast_mul, Int.add_mul]
    have t1 : a.num * ↑b.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              a.num * (↑b.den * ↑c.den) * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have t2 : b.num * ↑a.den * ↑c.den * (↑a.den * (↑b.den * ↑c.den)) =
              b.num * ↑c.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    have t3 : c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) =
              c.num * ↑b.den * ↑a.den * (↑a.den * ↑b.den * ↑c.den) := by ac_rfl
    rw [t1, t2, t3, Int.add_assoc]
  add_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    unfold QEquiv qAddPair
    simp only [Int.natCast_mul]
    rw [Int.add_comm (a.num * ↑b.den), Int.mul_comm (↑a.den) (↑b.den)]
  zero_add := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    unfold QEquiv qAddPair qZeroPair
    simp
  add_left_neg := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    unfold QEquiv qAddPair qNegPair qZeroPair
    simp only [Int.neg_mul, Int.add_left_neg, Int.zero_mul]
  mul_assoc := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    unfold QEquiv qMulPair
    simp only [Int.natCast_mul]
    ac_rfl
  mul_comm := fun x y => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    apply Quot.sound
    unfold QEquiv qMulPair
    simp only [Int.natCast_mul]
    ac_rfl
  one_mul := fun x => by
    induction x using Quot.ind with | _ a =>
    apply Quot.sound
    unfold QEquiv qMulPair qOnePair
    simp
  left_distrib := fun x y z => by
    induction x using Quot.ind with | _ a =>
    induction y using Quot.ind with | _ b =>
    induction z using Quot.ind with | _ c =>
    apply Quot.sound
    unfold QEquiv qAddPair qMulPair
    simp only [Int.natCast_mul, Int.mul_add, Int.add_mul]
    have t1 : a.num * (b.num * ↑c.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * b.num * (↑a.den * ↑c.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    have t2 : a.num * (c.num * ↑b.den) * (↑a.den * ↑b.den * (↑a.den * ↑c.den)) =
              a.num * c.num * (↑a.den * ↑b.den) * (↑a.den * (↑b.den * ↑c.den)) := by ac_rfl
    rw [t1, t2]
  zero_ne_one := fun h => by
    have hq := qEq_of_mk_eq h
    unfold QEquiv qZeroPair qOnePair at hq
    simp at hq
  mul_inv_cancel := fun x hx => by
    induction x using Quot.ind with | _ a =>
    have hne : a.num ≠ 0 := by
      intro h0
      apply hx
      apply Quot.sound
      unfold QEquiv qZeroPair
      simp [h0]
    apply Quot.sound
    have he := qInvPair_eq_helper a hne
    unfold QEquiv qMulPair qOnePair
    simp only [Int.natCast_mul, Int.one_mul]
    rw [Int.mul_comm a.num, he]
    simp

theorem q_natCast_eq (n : Nat) : (natCast n : Q) = Quot.mk QEquiv ⟨(n : Int), 1, Nat.zero_lt_one⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold natCast
    rw [ih]
    apply Quot.sound
    unfold QEquiv qAddPair qOnePair
    simp

theorem q_char_zero (n : Nat) (hn : n ≠ 0) : (natCast n : Q) ≠ fzero := by
  rw [q_natCast_eq]
  intro h
  have hq := qEq_of_mk_eq h
  unfold QEquiv qZeroPair at hq
  simp at hq
  exact hn hq

/-! ## Section 2: Finite Sums and Polynomial Ring K[t] -/

section FinSum

variable {K : Type} [Field K]

def finSum : Nat → (Nat → K) → K
  | 0, _ => fzero
  | n + 1, f => fadd (finSum n f) (f n)

theorem finSum_zero_fn (n : Nat) : finSum n (fun _ => (fzero : K)) = fzero := by
  induction n with
  | zero => rfl
  | succ n ih => unfold finSum; rw [ih, fzero_add]

theorem finSum_congr {n : Nat} {f g : Nat → K} (h : ∀ i, i < n → f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold finSum
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem finSum_add (n : Nat) (f g : Nat → K) :
    finSum n (fun i => fadd (f i) (g i)) = fadd (finSum n f) (finSum n g) := by
  induction n with
  | zero => unfold finSum; exact (fzero_add fzero).symm
  | succ n ih =>
    unfold finSum
    rw [ih]
    calc fadd (fadd (finSum n f) (finSum n g)) (fadd (f n) (g n))
        = fadd (finSum n f) (fadd (finSum n g) (fadd (f n) (g n))) := fadd_assoc _ _ _
      _ = fadd (finSum n f) (fadd (fadd (finSum n g) (f n)) (g n)) := by rw [← fadd_assoc (finSum n g)]
      _ = fadd (finSum n f) (fadd (fadd (f n) (finSum n g)) (g n)) := by rw [fadd_comm (finSum n g) (f n)]
      _ = fadd (finSum n f) (fadd (f n) (fadd (finSum n g) (g n))) := by rw [fadd_assoc (f n)]
      _ = fadd (fadd (finSum n f) (f n)) (fadd (finSum n g) (g n)) := (fadd_assoc _ _ _).symm

theorem finSum_mul_left (c : K) (n : Nat) (f : Nat → K) :
    fmul c (finSum n f) = finSum n (fun i => fmul c (f i)) := by
  induction n with
  | zero => unfold finSum; exact fmul_zero c
  | succ n ih => unfold finSum; rw [fleft_distrib, ih]

theorem finSum_mul_right (n : Nat) (f : Nat → K) (c : K) :
    fmul (finSum n f) c = finSum n (fun i => fmul (f i) c) := by
  induction n with
  | zero => unfold finSum; exact fzero_mul c
  | succ n ih => unfold finSum; rw [fright_distrib, ih]

theorem finSum_eq_zero {n : Nat} {f : Nat → K} (h : ∀ i, i < n → f i = fzero) :
    finSum n f = fzero := by
  rw [finSum_congr h, finSum_zero_fn]

theorem finSum_single {n m : Nat} {f : Nat → K} (hm : m < n)
    (h : ∀ i, i < n → i ≠ m → f i = fzero) :
    finSum n f = f m := by
  induction n with
  | zero => exact absurd hm (Nat.not_lt_zero m)
  | succ n ih =>
    unfold finSum
    by_cases hmn : m = n
    · subst hmn
      have h0 : finSum m f = fzero :=
        finSum_eq_zero (fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi))
      rw [h0, fzero_add]
    · have hmlt : m < n := by omega
      have hfn : f n = fzero := h n (Nat.lt_succ_self n) (Ne.symm hmn)
      rw [ih hmlt (fun i hi him => h i (Nat.lt_succ_of_lt hi) him), hfn, fadd_zero]

theorem finSum_succ_first (n : Nat) (f : Nat → K) :
    finSum (n + 1) f = fadd (f 0) (finSum n (fun i => f (i + 1))) := by
  induction n with
  | zero => simp only [finSum, fzero_add, fadd_zero]
  | succ n ih =>
    calc finSum (n + 2) f = fadd (finSum (n + 1) f) (f (n + 1)) := rfl
      _ = fadd (fadd (f 0) (finSum n (fun i => f (i + 1)))) (f (n + 1)) := by rw [ih]
      _ = fadd (f 0) (fadd (finSum n (fun i => f (i + 1))) (f (n + 1))) := fadd_assoc _ _ _

theorem finSum_reverse (n : Nat) (f : Nat → K) :
    finSum (n + 1) (fun i => f (n - i)) = finSum (n + 1) f := by
  induction n with
  | zero => simp only [finSum, Nat.zero_sub]
  | succ n ih =>
    rw [finSum_succ_first (n + 1) (fun i => f (n + 1 - i))]
    simp only [Nat.sub_zero]
    have h1 : finSum (n + 1) (fun i => f (n + 1 - (i + 1))) = finSum (n + 1) (fun i => f (n - i)) := by
      apply finSum_congr
      intro i _
      congr 1; omega
    rw [h1, ih, fadd_comm]
    rfl

theorem finSum_swap (m n : Nat) (f : Nat → Nat → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum]; exact (finSum_zero_fn (K := K) n).symm
  | succ m ih =>
    change fadd (finSum m (fun i => finSum n (fun j => f i j))) (finSum n (fun j => f m j)) =
           finSum n (fun j => fadd (finSum m (fun i => f i j)) (f m j))
    rw [ih, finSum_add]

theorem finSum_triangle (k : Nat) (f : Nat → Nat → K) :
    finSum (k + 1) (fun a => finSum (k - a + 1) (fun b => f a b)) =
    finSum (k + 1) (fun s => finSum (s + 1) (fun a => f a (s - a))) := by
  induction k with
  | zero => simp only [finSum, Nat.sub_self, fzero_add]
  | succ k ih =>
    have hsplit : finSum (k + 2) (fun a => finSum (k + 1 - a + 1) (fun b => f a b)) =
        fadd (finSum (k + 1) (fun a => finSum (k + 1 - a + 1) (fun b => f a b)))
             (finSum 1 (fun b => f (k + 1) b)) := by
      change fadd (finSum (k + 1) (fun a => finSum (k + 1 - a + 1) (fun b => f a b)))
                  (finSum (k + 1 - (k + 1) + 1) (fun b => f (k + 1) b)) = _
      rw [Nat.sub_self]
    rw [hsplit]
    have hinner : finSum (k + 1) (fun a => finSum (k + 1 - a + 1) (fun b => f a b)) =
        fadd (finSum (k + 1) (fun a => finSum (k - a + 1) (fun b => f a b)))
             (finSum (k + 1) (fun a => f a (k + 1 - a))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro a ha
      have heq : k + 1 - a + 1 = (k - a + 1) + 1 := by omega
      rw [heq]
      change fadd (finSum (k - a + 1) (fun b => f a b)) (f a (k - a + 1)) = _
      congr 2; omega
    rw [hinner, ih, fadd_assoc]
    have hlast : fadd (finSum (k + 1) (fun a => f a (k + 1 - a))) (finSum 1 (fun b => f (k + 1) b)) =
        finSum (k + 2) (fun a => f a (k + 1 - a)) := by
      have h1 : finSum 1 (fun b => f (k + 1) b) = f (k + 1) (k + 1 - (k + 1)) := by
        simp only [finSum, fzero_add, Nat.sub_self]
      rw [h1]
      rfl
    rw [hlast]
    rfl

end FinSum

section Polynomials

variable {K : Type} [Field K]

structure Poly (K : Type) [Field K] where
  coeff : Nat → K
  finSupp : ∃ N : Nat, ∀ k : Nat, N ≤ k → coeff k = fzero

theorem Poly.ext {p q : Poly K} (h : ∀ k, p.coeff k = q.coeff k) : p = q := by
  cases p; cases q
  congr
  exact funext h

def pZero : Poly K := ⟨fun _ => fzero, ⟨0, fun _ _ => rfl⟩⟩

def pConst (c : K) : Poly K :=
  ⟨fun k => if k = 0 then c else fzero, ⟨1, fun k hk => by
    have : k ≠ 0 := by omega
    simp [this]⟩⟩

def pOne : Poly K := pConst fone

def pMono (n : Nat) (c : K) : Poly K :=
  ⟨fun k => if k = n then c else fzero, ⟨n + 1, fun k hk => by
    have : k ≠ n := by omega
    simp [this]⟩⟩

def pT : Poly K := pMono 1 fone

def pAdd (p q : Poly K) : Poly K :=
  ⟨fun k => fadd (p.coeff k) (q.coeff k), by
    rcases p.finSupp with ⟨Np, hp⟩
    rcases q.finSupp with ⟨Nq, hq⟩
    refine ⟨max Np Nq, fun k hk => ?_⟩
    rw [hp k (Nat.le_trans (Nat.le_max_left Np Nq) hk),
        hq k (Nat.le_trans (Nat.le_max_right Np Nq) hk), fzero_add]⟩

def pNeg (p : Poly K) : Poly K :=
  ⟨fun k => fneg (p.coeff k), by
    rcases p.finSupp with ⟨N, h⟩
    exact ⟨N, fun k hk => by rw [h k hk, fneg_zero]⟩⟩

def pSub (p q : Poly K) : Poly K := pAdd p (pNeg q)

def pSmul (c : K) (p : Poly K) : Poly K :=
  ⟨fun k => fmul c (p.coeff k), by
    rcases p.finSupp with ⟨N, h⟩
    exact ⟨N, fun k hk => by rw [h k hk, fmul_zero]⟩⟩

def pMul (p q : Poly K) : Poly K :=
  ⟨fun k => finSum (k + 1) (fun i => fmul (p.coeff i) (q.coeff (k - i))), by
    rcases p.finSupp with ⟨Np, hp⟩
    rcases q.finSupp with ⟨Nq, hq⟩
    refine ⟨Np + Nq, fun k hk => ?_⟩
    apply finSum_eq_zero
    intro i hi
    by_cases h1 : Np ≤ i
    · rw [hp i h1, fzero_mul]
    · have h2 : Nq ≤ k - i := by omega
      rw [hq (k - i) h2, fmul_zero]⟩

theorem pAdd_assoc (p q r : Poly K) : pAdd (pAdd p q) r = pAdd p (pAdd q r) :=
  Poly.ext fun _ => fadd_assoc _ _ _

theorem pAdd_comm (p q : Poly K) : pAdd p q = pAdd q p :=
  Poly.ext fun _ => fadd_comm _ _

theorem pZero_add (p : Poly K) : pAdd pZero p = p :=
  Poly.ext fun _ => fzero_add _

theorem pAdd_zero (p : Poly K) : pAdd p pZero = p :=
  Poly.ext fun _ => fadd_zero _

theorem pAdd_left_neg (p : Poly K) : pAdd (pNeg p) p = pZero :=
  Poly.ext fun _ => fadd_left_neg _

theorem pAdd_right_neg (p : Poly K) : pAdd p (pNeg p) = pZero :=
  Poly.ext fun _ => fadd_right_neg _

theorem pMul_comm (p q : Poly K) : pMul p q = pMul q p := by
  apply Poly.ext
  intro k
  show finSum (k + 1) (fun i => fmul (p.coeff i) (q.coeff (k - i))) =
       finSum (k + 1) (fun i => fmul (q.coeff i) (p.coeff (k - i)))
  rw [← finSum_reverse k (fun i => fmul (q.coeff i) (p.coeff (k - i)))]
  apply finSum_congr
  intro i hi
  have hsub : k - (k - i) = i := by omega
  rw [hsub, fmul_comm]

theorem pMul_assoc (p q r : Poly K) : pMul (pMul p q) r = pMul p (pMul q r) := by
  apply Poly.ext
  intro k
  show finSum (k + 1) (fun s => fmul (finSum (s + 1) (fun a => fmul (p.coeff a) (q.coeff (s - a)))) (r.coeff (k - s))) =
       finSum (k + 1) (fun a => fmul (p.coeff a) (finSum (k - a + 1) (fun b => fmul (q.coeff b) (r.coeff (k - a - b)))))
  have lhs : finSum (k + 1) (fun s => fmul (finSum (s + 1) (fun a => fmul (p.coeff a) (q.coeff (s - a)))) (r.coeff (k - s))) =
      finSum (k + 1) (fun s => finSum (s + 1) (fun a => fmul (p.coeff a) (fmul (q.coeff (s - a)) (r.coeff (k - s))))) := by
    apply finSum_congr; intro s _
    rw [finSum_mul_right]
    apply finSum_congr; intro a _
    exact fmul_assoc _ _ _
  have rhs : finSum (k + 1) (fun a => fmul (p.coeff a) (finSum (k - a + 1) (fun b => fmul (q.coeff b) (r.coeff (k - a - b))))) =
      finSum (k + 1) (fun a => finSum (k - a + 1) (fun b => fmul (p.coeff a) (fmul (q.coeff b) (r.coeff (k - (a + b)))))) := by
    apply finSum_congr; intro a _
    rw [finSum_mul_left]
    apply finSum_congr; intro b _
    have hsub : k - a - b = k - (a + b) := by omega
    rw [hsub]
  rw [lhs, rhs, finSum_triangle]
  apply finSum_congr; intro s hs
  apply finSum_congr; intro a ha
  have hsum : a + (s - a) = s := by omega
  rw [hsum]

theorem pLeft_distrib (p q r : Poly K) : pMul p (pAdd q r) = pAdd (pMul p q) (pMul p r) := by
  apply Poly.ext; intro k
  show finSum (k + 1) (fun i => fmul (p.coeff i) (fadd (q.coeff (k - i)) (r.coeff (k - i)))) =
       fadd (finSum (k + 1) (fun i => fmul (p.coeff i) (q.coeff (k - i))))
            (finSum (k + 1) (fun i => fmul (p.coeff i) (r.coeff (k - i))))
  rw [← finSum_add]
  apply finSum_congr; intro i _
  exact fleft_distrib _ _ _

theorem pRight_distrib (p q r : Poly K) : pMul (pAdd p q) r = pAdd (pMul p r) (pMul q r) := by
  rw [pMul_comm, pLeft_distrib, pMul_comm r p, pMul_comm r q]

theorem pMul_zero (p : Poly K) : pMul p pZero = pZero := by
  apply Poly.ext; intro k
  apply finSum_eq_zero; intro i _
  exact fmul_zero _

theorem pZero_mul (p : Poly K) : pMul pZero p = pZero := by
  rw [pMul_comm, pMul_zero]

theorem pOne_mul (p : Poly K) : pMul pOne p = p := by
  apply Poly.ext; intro k
  show finSum (k + 1) (fun i => fmul (if i = 0 then fone else fzero) (p.coeff (k - i))) = p.coeff k
  rw [finSum_single (m := 0) (Nat.zero_lt_succ k)]
  · simp [fone_mul]
  · intro i _ hi
    simp [hi, fzero_mul]

theorem pMul_one (p : Poly K) : pMul p pOne = p := by
  rw [pMul_comm, pOne_mul]

theorem pSmul_eq_mul_const (c : K) (p : Poly K) : pSmul c p = pMul (pConst c) p := by
  apply Poly.ext; intro k
  show fmul c (p.coeff k) =
       finSum (k + 1) (fun i => fmul (if i = 0 then c else fzero) (p.coeff (k - i)))
  rw [finSum_single (m := 0) (Nat.zero_lt_succ k)]
  · simp
  · intro i _ hi
    simp [hi, fzero_mul]

theorem pMul_mono_coeff (n : Nat) (c : K) (p : Poly K) (k : Nat) :
    (pMul (pMono n c) p).coeff k = if n ≤ k then fmul c (p.coeff (k - n)) else fzero := by
  show finSum (k + 1) (fun i => fmul (if i = n then c else fzero) (p.coeff (k - i))) = _
  by_cases h : n ≤ k
  · simp only [h, ↓reduceIte]
    rw [finSum_single (m := n) (by omega)]
    · simp
    · intro i _ hi; simp [hi, fzero_mul]
  · simp only [h, ↓reduceIte]
    apply finSum_eq_zero; intro i hi
    have hne : i ≠ n := by omega
    simp [hne, fzero_mul]

theorem pMono_mul_pMono (m n : Nat) (a b : K) :
    pMul (pMono m a) (pMono n b) = pMono (m + n) (fmul a b) := by
  apply Poly.ext; intro k
  rw [pMul_mono_coeff]
  show (if m ≤ k then fmul a (if k - m = n then b else fzero) else fzero) =
       if k = m + n then fmul a b else fzero
  by_cases hk : k = m + n
  · subst hk
    have h1 : m ≤ m + n := Nat.le_add_right m n
    have h2 : m + n - m = n := by omega
    simp [h1, h2]
  · simp only [hk, ↓reduceIte]
    by_cases h1 : m ≤ k
    · have h2 : k - m ≠ n := by omega
      simp [h1, h2, fmul_zero]
    · simp [h1]

theorem pSmul_pMono (c : K) (n : Nat) (a : K) :
    pSmul c (pMono n a) = pMono n (fmul c a) := by
  apply Poly.ext; intro k
  show fmul c (if k = n then a else fzero) = if k = n then fmul c a else fzero
  by_cases hk : k = n <;> simp [hk, fmul_zero]

/-! ### Integral Domain Property and Euclidean Division in K[t] -/

private theorem exists_exact_deg {p : Poly K} (hp : p ≠ pZero) :
    ∃ d : Nat, p.coeff d ≠ fzero ∧ ∀ k : Nat, d < k → p.coeff k = fzero := by
  rcases p.finSupp with ⟨N, hN⟩
  suffices ∀ n : Nat, (∀ k, n ≤ k → p.coeff k = fzero) → p ≠ pZero →
      ∃ d, p.coeff d ≠ fzero ∧ ∀ k, d < k → p.coeff k = fzero by
    exact this N hN hp
  intro n
  induction n with
  | zero =>
    intro h0 hp0
    exfalso; apply hp0; apply Poly.ext; intro k; exact h0 k (Nat.zero_le k)
  | succ n ih =>
    intro hn hpn
    cases Classical.em (p.coeff n = fzero) with
    | inl hzero =>
      apply ih
      · intro k hk
        by_cases hkn : k = n
        · subst hkn; exact hzero
        · exact hn k (by omega)
      · exact hpn
    | inr hne =>
      exact ⟨n, hne, fun k hk => hn k (by omega)⟩

theorem pMul_eq_zero {p q : Poly K} (h : pMul p q = pZero) : p = pZero ∨ q = pZero := by
  cases Classical.em (p = pZero) with
  | inl hp => exact Or.inl hp
  | inr hp =>
    cases Classical.em (q = pZero) with
    | inl hq => exact Or.inr hq
    | inr hq =>
      exfalso
      rcases exists_exact_deg hp with ⟨dp, hdp, hdp_gt⟩
      rcases exists_exact_deg hq with ⟨dq, hdq, hdq_gt⟩
      have hcoeff : (pMul p q).coeff (dp + dq) = fzero := congrArg (fun r => r.coeff (dp + dq)) h
      have hlead : (pMul p q).coeff (dp + dq) = fmul (p.coeff dp) (q.coeff dq) := by
        show finSum (dp + dq + 1) (fun i => fmul (p.coeff i) (q.coeff (dp + dq - i))) = _
        rw [finSum_single (m := dp) (by omega)]
        · have : dp + dq - dp = dq := by omega
          rw [this]
        · intro i _ hi
          by_cases hlt : dp < i
          · rw [hdp_gt i hlt, fzero_mul]
          · have hgt : dq < dp + dq - i := by omega
            rw [hdq_gt (dp + dq - i) hgt, fmul_zero]
      rw [hlead] at hcoeff
      rcases fmul_eq_zero hcoeff with h1 | h2
      · exact hdp h1
      · exact hdq h2

theorem poly_euclidean_div (a b : Poly K) (hb : b ≠ pZero) :
    ∃ q r : Poly K, a = pAdd (pMul q b) r ∧
      (r = pZero ∨ ∃ db, b.coeff db ≠ fzero ∧ (∀ k, db < k → b.coeff k = fzero) ∧
        ∀ k, db ≤ k → r.coeff k = fzero) := by
  rcases exists_exact_deg hb with ⟨db, hdb, hdb_gt⟩
  rcases a.finSupp with ⟨N, hN⟩
  suffices ∀ n (x : Poly K), (∀ k, n ≤ k → x.coeff k = fzero) →
      ∃ q r : Poly K, x = pAdd (pMul q b) r ∧ ∀ k, db ≤ k → r.coeff k = fzero by
    rcases this N a hN with ⟨q, r, heq, hr⟩
    exact ⟨q, r, heq, Or.inr ⟨db, hdb, hdb_gt, hr⟩⟩
  intro n
  induction n with
  | zero =>
    intro x hx
    refine ⟨pZero, pZero, ?_, fun _ _ => rfl⟩
    rw [pZero_mul, pZero_add]
    apply Poly.ext; intro k; exact hx k (Nat.zero_le k)
  | succ n ih =>
    intro x hx
    by_cases hlt : n < db
    · refine ⟨pZero, x, ?_, fun k hk => hx k (by omega)⟩
      rw [pZero_mul, pZero_add]
    · let c : K := fmul (x.coeff n) (finv (b.coeff db))
      let q0 : Poly K := pMono (n - db) c
      let x' : Poly K := pSub x (pMul q0 b)
      have hx' : ∀ k, n ≤ k → x'.coeff k = fzero := by
        intro k hk
        show fadd (x.coeff k) (fneg ((pMul (pMono (n - db) c) b).coeff k)) = fzero
        rw [pMul_mono_coeff]
        by_cases hkn : k = n
        · subst hkn
          have hle : k - db ≤ k := Nat.sub_le k db
          have hsub : k - (k - db) = db := by omega
          simp only [hle, ↓reduceIte, hsub]
          have hc : fmul c (b.coeff db) = x.coeff k := by
            show fmul (fmul (x.coeff k) (finv (b.coeff db))) (b.coeff db) = x.coeff k
            rw [fmul_assoc, finv_mul_cancel (b.coeff db) hdb, fmul_one]
          rw [hc, fadd_right_neg]
        · have hx0 : x.coeff k = fzero := hx k (by omega)
          rw [hx0, fzero_add]
          by_cases hle : n - db ≤ k
          · simp only [hle, ↓reduceIte]
            have hgt : db < k - (n - db) := by omega
            rw [hdb_gt (k - (n - db)) hgt, fmul_zero, fneg_zero]
          · simp [hle, fneg_zero]
      rcases ih x' hx' with ⟨q1, r, heq', hr⟩
      refine ⟨pAdd q0 q1, r, ?_, hr⟩
      rw [pRight_distrib, pAdd_assoc, ← heq']
      show x = pAdd (pMul q0 b) (pAdd x (pNeg (pMul q0 b)))
      rw [pAdd_comm x (pNeg (pMul q0 b)), ← pAdd_assoc, pAdd_right_neg, pZero_add]

/-! ### Left Noetherianity of K[t] (Condition C1) -/

structure IdealPoly (K : Type) [Field K] where
  mem : Poly K → Prop
  zero_mem : mem pZero
  add_mem : ∀ {a b}, mem a → mem b → mem (pAdd a b)
  mul_left_mem : ∀ (r : Poly K) {a}, mem a → mem (pMul r a)

theorem idealPoly_neg_mem (I : IdealPoly K) {a : Poly K} (ha : I.mem a) : I.mem (pNeg a) := by
  have h : pNeg a = pMul (pConst (fneg fone)) a := by
    rw [← pSmul_eq_mul_const]
    apply Poly.ext; intro k
    show fneg (a.coeff k) = fmul (fneg fone) (a.coeff k)
    rw [fneg_mul, fone_mul]
  rw [h]
  exact I.mul_left_mem _ ha

theorem idealPoly_sub_mem (I : IdealPoly K) {a b : Poly K} (ha : I.mem a) (hb : I.mem b) :
    I.mem (pSub a b) := I.add_mem ha (idealPoly_neg_mem I hb)

/-- Every ideal of K[t] is principal, hence finitely generated (Condition C1: left Noetherian). -/
theorem poly_is_pid (I : IdealPoly K) :
    ∃ g : Poly K, I.mem g ∧ ∀ a : Poly K, I.mem a → ∃ q : Poly K, a = pMul q g := by
  cases Classical.em (∀ a, I.mem a → a = pZero) with
  | inl hall =>
    refine ⟨pZero, I.zero_mem, fun a ha => ⟨pZero, ?_⟩⟩
    rw [pZero_mul]; exact hall a ha
  | inr hne =>
    have hex : ∃ d : Nat, ∃ g : Poly K, I.mem g ∧ g ≠ pZero ∧
        g.coeff d ≠ fzero ∧ ∀ k, d < k → g.coeff k = fzero := by
      have h1 : ∃ a, I.mem a ∧ a ≠ pZero := by
        apply Classical.byContradiction
        intro hno
        apply hne; intro a ha
        apply Classical.byContradiction
        intro ha0; exact hno ⟨a, ha, ha0⟩
      rcases h1 with ⟨a, ha, ha0⟩
      rcases exists_exact_deg ha0 with ⟨d, hd, hgt⟩
      exact ⟨d, a, ha, ha0, hd, hgt⟩
    -- Well-ordering of Nat: find minimal degree d
    let P : Nat → Prop := fun d => ∃ g : Poly K, I.mem g ∧ g ≠ pZero ∧
        g.coeff d ≠ fzero ∧ ∀ k, d < k → g.coeff k = fzero
    have hmin : ∃ d, P d ∧ ∀ d', d' < d → ¬ P d' := by
      rcases hex with ⟨d0, hd0⟩
      suffices ∀ m, P m → ∃ d, P d ∧ ∀ d', d' < d → ¬ P d' from this d0 hd0
      intro m
      induction m using Nat.strongRecOn with
      | _ m ih =>
        intro hm
        cases Classical.em (∃ d', d' < m ∧ P d') with
        | inl hlt =>
          rcases hlt with ⟨d', hd'lt, hd'⟩
          exact ih d' hd'lt hd'
        | inr hno =>
          exact ⟨m, hm, fun d' hd'lt hd' => hno ⟨d', hd'lt, hd'⟩⟩
    rcases hmin with ⟨dg, ⟨g, hg_mem, hg_ne, hg_deg, hg_gt⟩, hmin_deg⟩
    refine ⟨g, hg_mem, fun a ha => ?_⟩
    rcases poly_euclidean_div a g hg_ne with ⟨q, r, heq, hr⟩
    have hr_mem : I.mem r := by
      have : r = pSub a (pMul q g) := by
        rw [heq]
        show r = pAdd (pAdd (pMul q g) r) (pNeg (pMul q g))
        rw [pAdd_comm (pMul q g) r, pAdd_assoc, pAdd_right_neg, pAdd_zero]
      rw [this]
      exact idealPoly_sub_mem I ha (I.mul_left_mem q hg_mem)
    have hr_zero : r = pZero := by
      rcases hr with r0 | ⟨dg', hdg', hdg'_gt, hr_deg⟩
      · exact r0
      · have hdeq : dg' = dg := by
          by_cases h1 : dg' < dg
          · exact absurd (hdg'_gt dg h1) hg_deg
          · by_cases h2 : dg < dg'
            · exact absurd (hg_gt dg' h2) hdg'
            · omega
        subst hdeq
        apply Classical.byContradiction
        intro hrne
        rcases exists_exact_deg hrne with ⟨dr, hdr, hdr_gt⟩
        have hdr_lt : dr < dg' := by
          by_cases hge : dg' ≤ dr
          · exact absurd (hr_deg dr hge) hdr
          · omega
        exact hmin_deg dr hdr_lt ⟨r, hr_mem, hrne, hdr, hdr_gt⟩
    rw [hr_zero, pAdd_zero] at heq
    exact ⟨q, heq⟩

end Polynomials

/-! ## Section 3: The Semi-Graded Ring B = K[t] with B_0 = K, B_1 = K(t+1), B_n = K t^n (n >= 2) -/

section SemiGradedCounterexample

variable {K : Type} [Field K]

def pTPlusOne : Poly K := pAdd pT pOne

theorem pTPlusOne_coeff (k : Nat) :
    (pTPlusOne : Poly K).coeff k = if k = 0 then fone else if k = 1 then fone else fzero := by
  show fadd (if k = 1 then fone else fzero) (if k = 0 then fone else fzero) = _
  match k with
  | 0 => simp [fzero_add]
  | 1 => simp [fadd_zero]
  | k + 2 => simp [fzero_add]

/-- The homogeneous component B_n of the semi-graduation on B = K[t]. -/
def inB : Nat → Poly K → Prop
  | 0, p => ∃ c : K, p = pConst c
  | 1, p => ∃ c : K, p = pSmul c pTPlusOne
  | n + 2, p => ∃ c : K, p = pMono (n + 2) c

/-- Explicit projection onto B_n for the direct sum decomposition B = ⊕_{n ≥ 0} B_n. -/
def sgComp (p : Poly K) : Nat → Poly K
  | 0 => pConst (fsub (p.coeff 0) (p.coeff 1))
  | 1 => pSmul (p.coeff 1) pTPlusOne
  | n + 2 => pMono (n + 2) (p.coeff (n + 2))

theorem sgComp_mem (p : Poly K) (n : Nat) : inB n (sgComp p n) := by
  match n with
  | 0 => exact ⟨_, rfl⟩
  | 1 => exact ⟨_, rfl⟩
  | n + 2 => exact ⟨_, rfl⟩

/-- Finite sum of polynomials. -/
def pFinSum : Nat → (Nat → Poly K) → Poly K
  | 0, _ => pZero
  | n + 1, f => pAdd (pFinSum n f) (f n)

theorem pFinSum_coeff (n : Nat) (f : Nat → Poly K) (k : Nat) :
    (pFinSum n f).coeff k = finSum n (fun i => (f i).coeff k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show fadd ((pFinSum n f).coeff k) ((f n).coeff k) =
         fadd (finSum n (fun i => (f i).coeff k)) ((f n).coeff k)
    rw [ih]

/-- Each B_n is an additive subgroup of B^+. -/
theorem inB_zero (n : Nat) : inB n (pZero : Poly K) := by
  match n with
  | 0 =>
    refine ⟨fzero, Poly.ext fun k => ?_⟩
    show fzero = if k = 0 then fzero else fzero
    by_cases h : k = 0 <;> simp [h]
  | 1 =>
    refine ⟨fzero, Poly.ext fun k => ?_⟩
    show fzero = fmul fzero _
    exact (fzero_mul _).symm
  | n + 2 =>
    refine ⟨fzero, Poly.ext fun k => ?_⟩
    show fzero = if k = n + 2 then fzero else fzero
    by_cases h : k = n + 2 <;> simp [h]

theorem inB_add {n : Nat} {p q : Poly K} (hp : inB n p) (hq : inB n q) : inB n (pAdd p q) := by
  match n with
  | 0 =>
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩
    refine ⟨fadd a b, Poly.ext fun k => ?_⟩
    show fadd (if k = 0 then a else fzero) (if k = 0 then b else fzero) =
         if k = 0 then fadd a b else fzero
    by_cases h : k = 0 <;> simp [h, fzero_add]
  | 1 =>
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩
    refine ⟨fadd a b, Poly.ext fun k => ?_⟩
    show fadd (fmul a _) (fmul b _) = fmul (fadd a b) _
    exact (fright_distrib a b _).symm
  | n + 2 =>
    rcases hp with ⟨a, rfl⟩; rcases hq with ⟨b, rfl⟩
    refine ⟨fadd a b, Poly.ext fun k => ?_⟩
    show fadd (if k = n + 2 then a else fzero) (if k = n + 2 then b else fzero) =
         if k = n + 2 then fadd a b else fzero
    by_cases h : k = n + 2 <;> simp [h, fzero_add]

theorem inB_neg {n : Nat} {p : Poly K} (hp : inB n p) : inB n (pNeg p) := by
  match n with
  | 0 =>
    rcases hp with ⟨a, rfl⟩
    refine ⟨fneg a, Poly.ext fun k => ?_⟩
    show fneg (if k = 0 then a else fzero) = if k = 0 then fneg a else fzero
    by_cases h : k = 0 <;> simp [h, fneg_zero]
  | 1 =>
    rcases hp with ⟨a, rfl⟩
    refine ⟨fneg a, Poly.ext fun k => ?_⟩
    show fneg (fmul a _) = fmul (fneg a) _
    exact (fneg_mul a _).symm
  | n + 2 =>
    rcases hp with ⟨a, rfl⟩
    refine ⟨fneg a, Poly.ext fun k => ?_⟩
    show fneg (if k = n + 2 then a else fzero) = if k = n + 2 then fneg a else fzero
    by_cases h : k = n + 2 <;> simp [h, fneg_zero]

/-- Definition 1.6 (i) Existence: Every p ∈ B is a finite sum of its components in B_n. -/
theorem sg_direct_sum_exists (p : Poly K) :
    ∃ N : Nat, p = pFinSum N (sgComp p) := by
  rcases p.finSupp with ⟨N, hN⟩
  refine ⟨max N 2, Poly.ext fun k => ?_⟩
  rw [pFinSum_coeff]
  match k with
  | 0 =>
    have hlen : max N 2 = (max N 2 - 2) + 2 := by omega
    rw [hlen, finSum_succ_first, finSum_succ_first]
    have hrest : finSum (max N 2 - 2) (fun i => (sgComp p (i + 2)).coeff 0) = fzero := by
      apply finSum_eq_zero; intro i _
      show (if (0 : Nat) = i + 2 then p.coeff (i + 2) else fzero) = fzero
      simp
    rw [hrest, fadd_zero]
    show p.coeff 0 = fadd (fsub (p.coeff 0) (p.coeff 1)) (fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff 0))
    rw [pTPlusOne_coeff 0]
    simp only [↓reduceIte, fmul_one]
    exact (fsub_add_cancel (p.coeff 0) (p.coeff 1)).symm
  | 1 =>
    have hlen : max N 2 = (max N 2 - 2) + 2 := by omega
    rw [hlen, finSum_succ_first, finSum_succ_first]
    have h0 : (sgComp p 0).coeff 1 = fzero := by
      show (if (1 : Nat) = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero; simp
    have hrest : finSum (max N 2 - 2) (fun i => (sgComp p (i + 2)).coeff 1) = fzero := by
      apply finSum_eq_zero; intro i _
      show (if (1 : Nat) = i + 2 then p.coeff (i + 2) else fzero) = fzero
      simp
    rw [h0, hrest, fzero_add, fadd_zero]
    show p.coeff 1 = fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff 1)
    rw [pTPlusOne_coeff 1]
    simp only [Nat.one_ne_zero, ↓reduceIte, fmul_one]
  | k + 2 =>
    by_cases hk : k + 2 < max N 2
    · rw [finSum_single (m := k + 2) hk]
      · show p.coeff (k + 2) = if k + 2 = k + 2 then p.coeff (k + 2) else fzero
        simp
      · intro i _ hi
        match i with
        | 0 => show (if k + 2 = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero; simp
        | 1 =>
          show fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff (k + 2)) = fzero
          rw [pTPlusOne_coeff (k + 2)]; simp [fmul_zero]
        | i + 2 =>
          show (if k + 2 = i + 2 then p.coeff (i + 2) else fzero) = fzero
          have hne : k ≠ i := by omega
          simp [hne]
    · have hge : N ≤ k + 2 := by omega
      rw [hN (k + 2) hge]
      symm
      apply finSum_eq_zero; intro i hi
      match i with
      | 0 => show (if k + 2 = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero; simp
      | 1 =>
        show fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff (k + 2)) = fzero
        rw [pTPlusOne_coeff (k + 2)]; simp [fmul_zero]
      | i + 2 =>
        show (if k + 2 = i + 2 then p.coeff (i + 2) else fzero) = fzero
        have hne : k ≠ i := by omega
        simp [hne]

/-- Definition 1.6 (i) Uniqueness: If ∑_{n<N} b_n = 0 with b_n ∈ B_n, then every b_n = 0. -/
theorem sg_direct_sum_unique (N : Nat) (b : Nat → Poly K)
    (hb : ∀ n, n < N → inB n (b n)) (hsum : pFinSum N b = pZero) :
    ∀ n, n < N → b n = pZero := by
  intro n hn
  have hcoeff : ∀ k, finSum N (fun i => (b i).coeff k) = fzero := fun k => by
    have := congrArg (fun p => p.coeff k) hsum
    rw [pFinSum_coeff] at this
    exact this
  have hbn_zero_above : ∀ i, i < N → ∀ k, i < k → (b i).coeff k = fzero := by
    intro i hi k hk
    match i with
    | 0 =>
      rcases hb 0 hi with ⟨c, hbc⟩; rw [hbc]
      show (if k = 0 then c else fzero) = fzero
      have : k ≠ 0 := by omega
      simp [this]
    | 1 =>
      rcases hb 1 hi with ⟨c, hbc⟩; rw [hbc]
      show fmul c ((pTPlusOne : Poly K).coeff k) = fzero
      rw [pTPlusOne_coeff k]
      have h0 : k ≠ 0 := by omega
      have h1 : k ≠ 1 := by omega
      simp [h0, h1, fmul_zero]
    | i + 2 =>
      rcases hb (i + 2) hi with ⟨c, hbc⟩; rw [hbc]
      show (if k = i + 2 then c else fzero) = fzero
      have : k ≠ i + 2 := by omega
      simp [this]
  match n with
  | n + 2 =>
    rcases hb (n + 2) hn with ⟨c, hbc⟩
    have hc0 := hcoeff (n + 2)
    rw [finSum_single (m := n + 2) hn] at hc0
    · rw [hbc] at hc0
      have hc : c = fzero := by simpa [pMono] using hc0
      rw [hbc, hc]
      apply Poly.ext; intro k
      show (if k = n + 2 then fzero else fzero) = fzero
      by_cases h : k = n + 2 <;> simp [h]
    · intro i hi hne
      match i with
      | 0 => exact hbn_zero_above 0 hi (n + 2) (by omega)
      | 1 => exact hbn_zero_above 1 hi (n + 2) (by omega)
      | i + 2 =>
        rcases hb (i + 2) hi with ⟨ci, hbi⟩; rw [hbi]
        show (if n + 2 = i + 2 then ci else fzero) = fzero
        have hne' : n ≠ i := by omega
        simp [hne']
  | 1 =>
    rcases hb 1 hn with ⟨c, hbc⟩
    have hc1 := hcoeff 1
    rw [finSum_single (m := 1) hn] at hc1
    · rw [hbc] at hc1
      have hc : c = fzero := by
        change fmul c ((pTPlusOne : Poly K).coeff 1) = fzero at hc1
        rw [pTPlusOne_coeff 1] at hc1
        simpa [fmul_one] using hc1
      rw [hbc, hc]
      apply Poly.ext; intro k; exact fzero_mul _
    · intro i hi hne
      match i with
      | 0 => exact hbn_zero_above 0 hi 1 (by omega)
      | 1 => exact absurd rfl hne
      | i + 2 =>
        rcases hb (i + 2) hi with ⟨ci, hbi⟩; rw [hbi]
        show (if (1 : Nat) = i + 2 then ci else fzero) = fzero
        simp
  | 0 =>
    rcases hb 0 hn with ⟨c0, hb0⟩
    have hc0 := hcoeff 0
    have h1zero : ∀ i, i < N → i ≠ 0 → (b i).coeff 0 = fzero := by
      intro i hi hne
      match i with
      | 0 => exact absurd rfl hne
      | 1 =>
        have hb1_eq : b 1 = pZero := by
          rcases hb 1 hi with ⟨c1, hb1⟩
          have hc1 := hcoeff 1
          rw [finSum_single (m := 1) hi] at hc1
          · rw [hb1] at hc1
            have hc1z : c1 = fzero := by
              change fmul c1 ((pTPlusOne : Poly K).coeff 1) = fzero at hc1
              rw [pTPlusOne_coeff 1] at hc1
              simpa [fmul_one] using hc1
            rw [hb1, hc1z]
            apply Poly.ext; intro k; exact fzero_mul _
          · intro j hj hjne
            match j with
            | 0 => exact hbn_zero_above 0 hj 1 (by omega)
            | 1 => exact absurd rfl hjne
            | j + 2 =>
              rcases hb (j + 2) hj with ⟨cj, hbj⟩; rw [hbj]
              show (if (1 : Nat) = j + 2 then cj else fzero) = fzero; simp
        rw [hb1_eq]; rfl
      | i + 2 =>
        rcases hb (i + 2) hi with ⟨ci, hbi⟩; rw [hbi]
        show (if (0 : Nat) = i + 2 then ci else fzero) = fzero; simp
    rw [finSum_single (m := 0) hn h1zero] at hc0
    rw [hb0] at hc0
    have hc0z : c0 = fzero := by simpa [pConst] using hc0
    rw [hb0, hc0z]
    apply Poly.ext; intro k
    show (if k = 0 then fzero else fzero) = fzero
    by_cases h : k = 0 <;> simp [h]

theorem inB_coeff_zero_above {n : Nat} {p : Poly K} (hp : inB n p) :
    ∀ k, n < k → p.coeff k = fzero := by
  intro k hk
  match n with
  | 0 =>
    rcases hp with ⟨c, rfl⟩
    show (if k = 0 then c else fzero) = fzero
    have : k ≠ 0 := by omega
    simp [this]
  | 1 =>
    rcases hp with ⟨c, rfl⟩
    show fmul c ((pTPlusOne : Poly K).coeff k) = fzero
    rw [pTPlusOne_coeff k]
    have h0 : k ≠ 0 := by omega
    have h1 : k ≠ 1 := by omega
    simp [h0, h1, fmul_zero]
  | n + 2 =>
    rcases hp with ⟨c, rfl⟩
    show (if k = n + 2 then c else fzero) = fzero
    have : k ≠ n + 2 := by omega
    simp [this]

/-- Exact characterization of the filtration F_n(B) = B_0 ⊕ ⋯ ⊕ B_n = {p : deg p ≤ n}. -/
def inFiltration (n : Nat) (p : Poly K) : Prop :=
  ∀ k : Nat, n < k → p.coeff k = fzero

theorem inFiltration_iff_sgComp (n : Nat) (p : Poly K) :
    inFiltration n p ↔ p = pFinSum (n + 1) (sgComp p) := by
  constructor
  · intro hfil
    apply Poly.ext; intro k
    rw [pFinSum_coeff]
    by_cases hk : n < k
    · rw [hfil k hk]
      symm; apply finSum_eq_zero; intro i hi
      exact inB_coeff_zero_above (sgComp_mem p i) k (by omega)
    · match k with
      | 0 =>
        by_cases hn0 : n = 0
        · subst hn0
          have hp1 : p.coeff 1 = fzero := hfil 1 (by omega)
          simp only [finSum, fzero_add]
          show p.coeff 0 = fsub (p.coeff 0) (p.coeff 1)
          rw [hp1, fsub_eq, fneg_zero, fadd_zero]
        · have hlen : n + 1 = (n - 1) + 2 := by omega
          rw [hlen, finSum_succ_first, finSum_succ_first]
          have hrest : finSum (n - 1) (fun i => (sgComp p (i + 2)).coeff 0) = fzero := by
            apply finSum_eq_zero; intro i _
            show (if (0 : Nat) = i + 2 then p.coeff (i + 2) else fzero) = fzero; simp
          rw [hrest, fadd_zero]
          show p.coeff 0 = fadd (fsub (p.coeff 0) (p.coeff 1)) (fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff 0))
          rw [pTPlusOne_coeff 0]; simp only [↓reduceIte, fmul_one]
          exact (fsub_add_cancel _ _).symm
      | 1 =>
        have hlen : n + 1 = (n - 1) + 2 := by omega
        rw [hlen, finSum_succ_first, finSum_succ_first]
        have h0 : (sgComp p 0).coeff 1 = fzero := by
          show (if (1 : Nat) = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero; simp
        have hrest : finSum (n - 1) (fun i => (sgComp p (i + 2)).coeff 1) = fzero := by
          apply finSum_eq_zero; intro i _
          show (if (1 : Nat) = i + 2 then p.coeff (i + 2) else fzero) = fzero; simp
        rw [h0, hrest, fzero_add, fadd_zero]
        show p.coeff 1 = fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff 1)
        rw [pTPlusOne_coeff 1]; simp only [Nat.one_ne_zero, ↓reduceIte, fmul_one]
      | k + 2 =>
        rw [finSum_single (m := k + 2) (by omega)]
        · show p.coeff (k + 2) = if k + 2 = k + 2 then p.coeff (k + 2) else fzero; simp
        · intro i _ hi
          match i with
          | 0 => show (if k + 2 = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero; simp
          | 1 =>
            show fmul (p.coeff 1) ((pTPlusOne : Poly K).coeff (k + 2)) = fzero
            rw [pTPlusOne_coeff (k + 2)]; simp [fmul_zero]
          | i + 2 =>
            show (if k + 2 = i + 2 then p.coeff (i + 2) else fzero) = fzero
            have hne : k ≠ i := by omega
            simp [hne]
  · intro heq k hk
    rw [heq, pFinSum_coeff]
    apply finSum_eq_zero; intro i hi
    exact inB_coeff_zero_above (sgComp_mem p i) k (by omega)

/-- Definition 1.6 (ii): B_m · B_n ⊆ B_0 ⊕ ⋯ ⊕ B_{m+n}. -/
theorem sg_mul_mem {m n : Nat} {x y : Poly K} (hx : inB m x) (hy : inB n y) :
    pMul x y = pFinSum (m + n + 1) (sgComp (pMul x y)) := by
  rw [← inFiltration_iff_sgComp]
  intro k hk
  show finSum (k + 1) (fun i => fmul (x.coeff i) (y.coeff (k - i))) = fzero
  apply finSum_eq_zero; intro i hi
  by_cases h1 : m < i
  · rw [inB_coeff_zero_above hx i h1, fzero_mul]
  · have h2 : n < k - i := by omega
    rw [inB_coeff_zero_above hy (k - i) h2, fmul_zero]

/-- Definition 1.6 (iii): 1 ∈ B_0. -/
theorem sg_one_mem : inB 0 (pOne : Poly K) := ⟨fone, rfl⟩

/-- Condition (C2): B_0 ≅ K is a field, hence left Noetherian (every ideal is (0) or (1)). -/
theorem cond_C2_field_noetherian (I : K → Prop)
    (_ : I fzero) (hmul : ∀ r a, I a → I (fmul r a)) :
    (∀ a, I a → a = fzero) ∨ (∀ a, I a) := by
  cases Classical.em (∀ a, I a → a = fzero) with
  | inl h => exact Or.inl h
  | inr h =>
    right; intro a
    have hex : ∃ u, I u ∧ u ≠ fzero := by
      apply Classical.byContradiction; intro hno
      apply h; intro x hx
      apply Classical.byContradiction; intro hx0
      exact hno ⟨x, hx, hx0⟩
    rcases hex with ⟨u, hu, hu0⟩
    have h1 : I fone := by
      rw [← finv_mul_cancel u hu0]
      exact hmul (finv u) u hu
    rw [← fmul_one a]
    exact hmul a fone h1

/-- Condition (C3): Every B_n is generated as a left B_0-module by a single element. -/
theorem cond_C3_fg (n : Nat) :
    ∃ e : Poly K, inB n e ∧ ∀ p : Poly K, inB n p → ∃ c : K, p = pMul (pConst c) e := by
  match n with
  | 0 =>
    refine ⟨pOne, sg_one_mem, fun p hp => ?_⟩
    rcases hp with ⟨c, rfl⟩
    exact ⟨c, (pMul_one (pConst c)).symm⟩
  | 1 =>
    refine ⟨pTPlusOne, ⟨fone, by rw [pSmul_eq_mul_const]; exact (pOne_mul _).symm⟩, fun p hp => ?_⟩
    rcases hp with ⟨c, rfl⟩
    exact ⟨c, pSmul_eq_mul_const c pTPlusOne⟩
  | n + 2 =>
    refine ⟨pMono (n + 2) fone, ⟨fone, rfl⟩, fun p hp => ?_⟩
    rcases hp with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [← pSmul_eq_mul_const, pSmul_pMono, fmul_one]

/-- Condition (C4): B_0 ⊆ Z(B). -/
theorem cond_C4_central (a b : Poly K) (_ : inB 0 a) : pMul a b = pMul b a :=
  pMul_comm a b

/-! ## Section 4: Exact Computation of B_under ≅ K and Gr(B) ≅ K[t] -/

/-- A homogeneous left B-module homomorphism f : B → B(d) in sgr-B (Definition 1.7 & 1.18). -/
structure HomSgrB (K : Type) [Field K] (d : Nat) where
  toFun : Poly K → Poly K
  map_add : ∀ p q, toFun (pAdd p q) = pAdd (toFun p) (toFun q)
  map_mul_left : ∀ r p, toFun (pMul r p) = pMul r (toFun p)
  homogeneous : ∀ n p, inB n p → inB (n + d) (toFun p)

theorem HomSgrB.ext {d : Nat} {f g : HomSgrB K d} (h : ∀ p, f.toFun p = g.toFun p) : f = g := by
  cases f; cases g; congr; exact funext h

theorem HomSgrB.apply_eq_mul_one {d : Nat} (f : HomSgrB K d) (p : Poly K) :
    f.toFun p = pMul p (f.toFun pOne) := by
  have h := f.map_mul_left p pOne
  rw [pMul_one] at h
  exact h

/-- Key Lemma: For every d ≥ 1, Hom_{sgr-B}(B, B(d)) = {0}! -/
theorem homSgrB_eq_zero_of_pos (d : Nat) (hd : 1 ≤ d) (f : HomSgrB K d) :
    ∀ p : Poly K, f.toFun p = pZero := by
  have ha : inB d (f.toFun pOne) := by
    have h := f.homogeneous 0 pOne sg_one_mem
    simpa using h
  have ht1 : inB 1 (pTPlusOne : Poly K) :=
    ⟨fone, by rw [pSmul_eq_mul_const]; exact (pOne_mul _).symm⟩
  have hft1 : inB (1 + d) (f.toFun pTPlusOne) := f.homogeneous 1 pTPlusOne ht1
  have hft1_mul : f.toFun pTPlusOne = pMul pTPlusOne (f.toFun pOne) := f.apply_eq_mul_one pTPlusOne
  rw [hft1_mul] at hft1
  have hf1_zero : f.toFun pOne = pZero := by
    match d with
    | 0 => omega
    | 1 =>
      rcases ha with ⟨c, hc⟩
      rw [hc] at hft1
      rcases hft1 with ⟨lam, hlam⟩
      have h0 : (pMul pTPlusOne (pSmul c pTPlusOne)).coeff 0 = (pMono 2 lam).coeff 0 :=
        congrArg (fun p => p.coeff 0) hlam
      have hlhs : (pMul pTPlusOne (pSmul c pTPlusOne)).coeff 0 = c := by
        show finSum 1 (fun i => fmul ((pTPlusOne : Poly K).coeff i)
          (fmul c ((pTPlusOne : Poly K).coeff (0 - i)))) = c
        simp only [finSum, fzero_add, Nat.sub_zero, pTPlusOne_coeff 0, ↓reduceIte, fone_mul, fmul_one]
      have hrhs : (pMono 2 lam).coeff 0 = fzero := by
        show (if (0 : Nat) = 2 then lam else fzero) = fzero; simp
      rw [hlhs, hrhs] at h0
      rw [hc, h0]
      apply Poly.ext; intro k; exact fzero_mul _
    | d + 2 =>
      rcases ha with ⟨c, hc⟩
      rw [hc] at hft1
      have h1d : 1 + (d + 2) = (d + 1) + 2 := by omega
      rw [h1d] at hft1
      rcases hft1 with ⟨lam, hlam⟩
      have hd_eq : (pMul pTPlusOne (pMono (d + 2) c)).coeff (d + 2) =
          (pMono ((d + 1) + 2) lam).coeff (d + 2) :=
        congrArg (fun p => p.coeff (d + 2)) hlam
      have hlhs : (pMul pTPlusOne (pMono (d + 2) c)).coeff (d + 2) = c := by
        rw [pMul_comm, pMul_mono_coeff]
        simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self, pTPlusOne_coeff 0, fmul_one]
      have hrhs : (pMono ((d + 1) + 2) lam).coeff (d + 2) = fzero := by
        show (if d + 2 = (d + 1) + 2 then lam else fzero) = fzero
        simp
      rw [hlhs, hrhs] at hd_eq
      rw [hc, hd_eq]
      apply Poly.ext; intro k
      show (if k = d + 2 then fzero else fzero) = fzero
      by_cases h : k = d + 2 <;> simp [h]
  intro p
  rw [f.apply_eq_mul_one p, hf1_zero, pMul_zero]

/-- In degree 0, Hom_{sgr-B}(B, B(0)) ≅ K via f ↦ f(1)_0. -/
def homSgrBOfScalar (c : K) : HomSgrB K 0 where
  toFun := fun p => pSmul c p
  map_add := fun p q => Poly.ext fun k => fleft_distrib c (p.coeff k) (q.coeff k)
  map_mul_left := fun r p => by
    rw [pSmul_eq_mul_const, pSmul_eq_mul_const, pMul_comm (pConst c) (pMul r p),
        pMul_assoc, pMul_comm p (pConst c)]
  homogeneous := fun n p hp => by
    have hn : n + 0 = n := Nat.add_zero n
    rw [hn]
    match n with
    | 0 =>
      rcases hp with ⟨a, rfl⟩
      refine ⟨fmul c a, Poly.ext fun k => ?_⟩
      show fmul c (if k = 0 then a else fzero) = if k = 0 then fmul c a else fzero
      by_cases h : k = 0 <;> simp [h, fmul_zero]
    | 1 =>
      rcases hp with ⟨a, rfl⟩
      refine ⟨fmul c a, Poly.ext fun k => ?_⟩
      show fmul c (fmul a _) = fmul (fmul c a) _
      exact (fmul_assoc c a _).symm
    | n + 2 =>
      rcases hp with ⟨a, rfl⟩
      exact ⟨fmul c a, pSmul_pMono c (n + 2) a⟩

theorem homSgrB_zero_eq_scalar (f : HomSgrB K 0) :
    f = homSgrBOfScalar ((f.toFun pOne).coeff 0) := by
  have ha : inB 0 (f.toFun pOne) := f.homogeneous 0 pOne sg_one_mem
  rcases ha with ⟨c, hc⟩
  have hc_eq : (f.toFun pOne).coeff 0 = c := by rw [hc]; simp [pConst]
  apply HomSgrB.ext; intro p
  rw [f.apply_eq_mul_one p, hc_eq, hc]
  show pMul p (pConst c) = pSmul c p
  rw [pMul_comm, ← pSmul_eq_mul_const]

/-- The canonical map η_d : B_under_d → Gr(B)_d = F_d(B)/F_{d-1}(B) ≅ K (via leading coeff)
    is ZERO for every d ≥ 1, so coker(η) is nonzero in every degree d ≥ 1 (NOT right bounded!). -/
theorem coker_eta_not_right_bounded :
    ∀ d : Nat, 1 ≤ d →
      (∀ f : HomSgrB K d, (f.toFun pOne).coeff d = fzero) ∧
      (∃ p : Poly K, inFiltration d p ∧ p.coeff d ≠ fzero) := by
  intro d hd
  refine ⟨fun f => by rw [homSgrB_eq_zero_of_pos d hd f pOne]; rfl, ?_⟩
  refine ⟨pMono d fone, ?_, ?_⟩
  · intro k hk
    show (if k = d then fone else fzero) = fzero
    have : k ≠ d := by omega
    simp [this]
  · show (if d = d then fone else fzero) ≠ fzero
    simp [fone_ne_zero]

/-! ## Section 5: Exact Computation of B_{≥ s}, Torsion, and Γ(π(B))_{≥ 0} ≅ K[t] -/

/-- A semi-graded two-sided ideal of B (Proposition 1.11(iv)(b)). -/
def IsSemiGradedIdeal (I : IdealPoly K) : Prop :=
  ∀ p : Poly K, I.mem p → ∀ n : Nat, I.mem (sgComp p n)

/-- The principal ideal t^s K[t] = {p : ∀ k < s, p.coeff k = 0}. -/
def idealGe (s : Nat) : IdealPoly K where
  mem := fun p => ∀ k, k < s → p.coeff k = fzero
  zero_mem := fun _ _ => rfl
  add_mem := fun ha hb k hk => by
    show fadd _ _ = fzero
    rw [ha k hk, hb k hk, fzero_add]
  mul_left_mem := fun r a ha k hk => by
    show finSum (k + 1) (fun i => fmul (r.coeff i) (a.coeff (k - i))) = fzero
    apply finSum_eq_zero; intro i _
    rw [ha (k - i) (by omega), fmul_zero]

/-- For s ≥ 2, idealGe s is semi-graded and is the LEAST semi-graded ideal containing ⊕_{p ≥ s} B_p. -/
theorem idealGe_is_B_ge (s : Nat) (hs : 2 ≤ s) :
    IsSemiGradedIdeal (idealGe (K := K) s) ∧
    (∀ n p, s ≤ n → inB n p → (idealGe (K := K) s).mem p) ∧
    (∀ J : IdealPoly K, IsSemiGradedIdeal J →
      (∀ n p, s ≤ n → inB n p → J.mem p) →
      ∀ p, (idealGe (K := K) s).mem p → J.mem p) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Semi-graded
    intro p hp n k hk
    match n with
    | 0 =>
      have h0 : p.coeff 0 = fzero := hp 0 (by omega)
      have h1 : p.coeff 1 = fzero := hp 1 (by omega)
      show (if k = 0 then fsub (p.coeff 0) (p.coeff 1) else fzero) = fzero
      rw [h0, h1, fsub_eq, fneg_zero, fzero_add]
      by_cases h : k = 0 <;> simp [h]
    | 1 =>
      have h1 : p.coeff 1 = fzero := hp 1 (by omega)
      show fmul (p.coeff 1) _ = fzero
      rw [h1, fzero_mul]
    | n + 2 =>
      show (if k = n + 2 then p.coeff (n + 2) else fzero) = fzero
      by_cases h : k = n + 2
      · subst h; simp [hp (n + 2) hk]
      · simp [h]
  · -- Contains ⊕_{n ≥ s} B_n
    intro n p hn hp k hk
    match n with
    | 0 => omega
    | 1 => omega
    | n + 2 =>
      rcases hp with ⟨c, rfl⟩
      show (if k = n + 2 then c else fzero) = fzero
      have : k ≠ n + 2 := by omega
      simp [this]
  · -- Least such ideal
    intro J _ hJ p hp
    rcases sg_direct_sum_exists p with ⟨N, hN⟩
    rw [hN]
    suffices ∀ M, J.mem (pFinSum M (sgComp p)) from this N
    intro M
    induction M with
    | zero => exact J.zero_mem
    | succ M ih =>
      apply J.add_mem ih
      by_cases hMs : s ≤ M
      · exact hJ M (sgComp p M) hMs (sgComp_mem p M)
      · have hzero : sgComp p M = pZero := by
          match M with
          | 0 =>
            have h0 := hp 0 (by omega)
            have h1 := hp 1 (by omega)
            show pConst (fsub (p.coeff 0) (p.coeff 1)) = pZero
            rw [h0, h1, fsub_eq, fneg_zero, fzero_add]
            apply Poly.ext; intro k; by_cases h : k = 0 <;> simp [pConst, pZero, h]
          | 1 =>
            have h1 := hp 1 (by omega)
            show pSmul (p.coeff 1) pTPlusOne = pZero
            rw [h1]; apply Poly.ext; intro k; exact fzero_mul _
          | M + 2 =>
            have hM := hp (M + 2) (by omega)
            show pMono (M + 2) (p.coeff (M + 2)) = pZero
            rw [hM]; apply Poly.ext; intro k; by_cases h : k = M + 2 <;> simp [pMono, pZero, h]
        rw [hzero]; exact J.zero_mem

/-- For s = 0 or s = 1, the least two-sided ideal containing ⊕_{p ≥ s} B_p is all of B
    (since t^2 - (t - 1)(t + 1) = 1). -/
theorem B_ge_one_eq_top (s : Nat) (hs : s ≤ 1) (J : IdealPoly K)
    (hJ : ∀ n p, s ≤ n → inB n p → J.mem p) :
    ∀ p : Poly K, J.mem p := by
  have ht1 : J.mem pTPlusOne :=
    hJ 1 pTPlusOne (by omega) ⟨fone, by rw [pSmul_eq_mul_const]; exact (pOne_mul _).symm⟩
  have ht2 : J.mem (pMono (K := K) 2 fone) := hJ 2 (pMono 2 fone) (by omega) ⟨fone, rfl⟩
  have hone : J.mem pOne := by
    have hid : (pOne : Poly K) = pSub (pMono 2 fone) (pMul (pSub pT pOne) pTPlusOne) := by
      apply Poly.ext; intro k
      -- Verify (t - 1)(t + 1) = t^2 - 1 so t^2 - (t - 1)(t + 1) = 1
      have hprod : pMul (pSub (pT : Poly K) pOne) pTPlusOne = pSub (pMono 2 fone) pOne := by
        unfold pTPlusOne pSub
        rw [pLeft_distrib, pRight_distrib, pRight_distrib]
        have h1 : pMul (pT : Poly K) pT = pMono 2 fone := by
          unfold pT; rw [pMono_mul_pMono, fone_mul]
        have h2 : pMul (pT : Poly K) pOne = pT := pMul_one pT
        have h3 : pMul (pNeg (pOne : Poly K)) pT = pNeg pT := by
          apply Poly.ext; intro j
          have : pMul (pNeg (pOne : Poly K)) pT = pNeg (pMul pOne pT) := by
            apply Poly.ext; intro m
            show finSum (m + 1) (fun i => fmul (fneg ((pOne : Poly K).coeff i)) ((pT : Poly K).coeff (m - i))) =
                 fneg (finSum (m + 1) (fun i => fmul ((pOne : Poly K).coeff i) ((pT : Poly K).coeff (m - i))))
            rw [finSum_single (m := 0) (Nat.zero_lt_succ m),
                finSum_single (m := 0) (Nat.zero_lt_succ m)]
            · simp [pOne, pConst, fneg_mul, fone_mul]
            · intro i _ hi; simp [pOne, pConst, hi, fzero_mul]
            · intro i _ hi; simp [pOne, pConst, hi, fneg_zero, fzero_mul]
          rw [this, pOne_mul]
        have h4 : pMul (pNeg (pOne : Poly K)) pOne = pNeg pOne := pMul_one _
        rw [h1, h2, h3, h4]
        calc pAdd (pAdd (pMono 2 fone) (pNeg pT)) (pAdd pT (pNeg pOne))
            = pAdd (pMono 2 fone) (pAdd (pNeg pT) (pAdd pT (pNeg pOne))) := pAdd_assoc _ _ _
          _ = pAdd (pMono 2 fone) (pAdd (pAdd (pNeg pT) pT) (pNeg pOne)) := by rw [← pAdd_assoc (pNeg pT)]
          _ = pAdd (pMono 2 fone) (pAdd pZero (pNeg pOne)) := by rw [pAdd_left_neg]
          _ = pAdd (pMono 2 fone) (pNeg pOne) := by rw [pZero_add]
      rw [hprod]
      show pOne.coeff k = (pSub (pMono 2 fone) (pSub (pMono 2 fone) pOne)).coeff k
      have hcancel : pSub (pMono (K := K) 2 fone) (pSub (pMono 2 fone) pOne) = pOne := by
        apply Poly.ext; intro j
        show fadd ((pMono 2 fone).coeff j) (fneg (fadd ((pMono 2 fone).coeff j) (fneg (pOne.coeff j)))) = pOne.coeff j
        rw [fneg_add, fneg_neg, ← fadd_assoc, fadd_right_neg, fzero_add]
      rw [hcancel]
    rw [hid]
    exact idealPoly_sub_mem J ht2 (J.mul_left_mem _ ht1)
  intro p
  rw [← pMul_one p]
  exact J.mul_left_mem p hone

/-- The exact ideal B_{≥ s} from Definition 1.15(i): B for s ≤ 1, and t^s K[t] for s ≥ 2. -/
def B_ge (s : Nat) : IdealPoly K :=
  if s ≤ 1 then
    { mem := fun _ => True, zero_mem := trivial, add_mem := fun _ _ => trivial,
      mul_left_mem := fun _ _ _ => trivial }
  else idealGe s

theorem B_ge_contains_mono (s : Nat) :
    (B_ge (K := K) s).mem (pMono (max s 2) fone) := by
  unfold B_ge
  by_cases hs : s ≤ 1
  · simp [hs]
  · simp only [hs, ↓reduceIte]
    intro k hk
    show (if k = max s 2 then fone else fzero) = fzero
    have : k ≠ max s 2 := by omega
    simp [this]

/-- B is torsion-free (T(B) = 0): if (B_{≥ s})^n · x = 0 then x = 0. -/
theorem B_torsion_free (x : Poly K) (s n : Nat)
    (htor : ∀ p : Poly K, (B_ge (K := K) (max s 2 * n)).mem p → pMul p x = pZero) :
    x = pZero := by
  have hm : (B_ge (K := K) (max s 2 * n)).mem (pMono (max (max s 2 * n) 2) fone) :=
    B_ge_contains_mono (K := K) (max s 2 * n)
  have h0 := htor _ hm
  rcases pMul_eq_zero h0 with hmono | hx
  · exfalso
    have hc := congrArg (fun p => p.coeff (max (max s 2 * n) 2)) hmono
    simp [pMono, pZero] at hc
    exact fone_ne_zero hc
  · exact hx

/-- A semi-graded ideal I ⊆ B with B/I ∈ stor-B (i.e., I contains t^m K[t] for some m ≥ 2). -/
structure CofinalSG (K : Type) [Field K] where
  ideal : IdealPoly K
  isSG : IsSemiGradedIdeal ideal
  cofinal : ∃ m : Nat, 2 ≤ m ∧ ∀ p, (idealGe m).mem p → ideal.mem p

/-- Homogeneous B-module map f : I → B(d) for a cofinal semi-graded ideal I. -/
structure HomCofinal (K : Type) [Field K] (d : Nat) where
  dom : CofinalSG K
  toFun : Poly K → Poly K
  map_add : ∀ p q, dom.ideal.mem p → dom.ideal.mem q →
    toFun (pAdd p q) = pAdd (toFun p) (toFun q)
  map_mul_left : ∀ r p, dom.ideal.mem p → toFun (pMul r p) = pMul r (toFun p)
  homogeneous : ∀ n p, dom.ideal.mem p → inB n p → inB (n + d) (toFun p)

/-- Direct-limit equivalence on HomCofinal K d: agreeing on some smaller idealGe M (M ≥ 2). -/
def GammaEquiv {d : Nat} (f g : HomCofinal K d) : Prop :=
  ∃ M : Nat, 2 ≤ M ∧
    (∀ p, (idealGe M).mem p → f.dom.ideal.mem p) ∧
    (∀ p, (idealGe M).mem p → g.dom.ideal.mem p) ∧
    (∀ p, (idealGe M).mem p → f.toFun p = g.toFun p)

/-- Γ(π(B))_d = Hom_{qsgr-B}(π(B), π(B(d))). -/
def GammaPiB (K : Type) [Field K] (d : Nat) : Type := Quot (@GammaEquiv K _ d)

/-- The canonical element [μ_{c t^d}] ∈ Γ(π(B))_d, defined on B_{≥ 2} = t^2 K[t]. -/
def muMono (d : Nat) (c : K) : HomCofinal K d where
  dom := {
    ideal := idealGe 2
    isSG := (idealGe_is_B_ge 2 (Nat.le_refl 2)).1
    cofinal := ⟨2, Nat.le_refl 2, fun _ hp => hp⟩
  }
  toFun := fun p => pMul (pMono d c) p
  map_add := fun p q _ _ => pLeft_distrib _ p q
  map_mul_left := fun r p _ => by
    rw [pMul_comm (pMono d c) (pMul r p), pMul_assoc, pMul_comm p (pMono d c)]
  homogeneous := fun n p hp hbn => by
    match n with
    | 0 =>
      have hp0 : p = pZero := by
        rcases hbn with ⟨a, rfl⟩
        have ha : a = fzero := by simpa [pConst] using hp 0 (by omega)
        rw [ha]; apply Poly.ext; intro k; by_cases h : k = 0 <;> simp [pConst, pZero, h]
      rw [hp0, pMul_zero]; exact inB_zero (0 + d)
    | 1 =>
      have hp0 : p = pZero := by
        rcases hbn with ⟨a, rfl⟩
        have ha : a = fzero := by
          have h1 := hp 1 (by omega)
          change fmul a ((pTPlusOne : Poly K).coeff 1) = fzero at h1
          rw [pTPlusOne_coeff 1] at h1
          simpa [fmul_one] using h1
        rw [ha]; apply Poly.ext; intro k; exact fzero_mul _
      rw [hp0, pMul_zero]; exact inB_zero (1 + d)
    | n + 2 =>
      rcases hbn with ⟨a, rfl⟩
      rw [pMono_mul_pMono]
      have heq : d + (n + 2) = (n + d) + 2 := by omega
      have heq2 : (n + 2) + d = (n + d) + 2 := by omega
      rw [heq, heq2]
      exact ⟨fmul c a, rfl⟩

/-- Every element of Γ(π(B))_d equals [μ_{c t^d}] for a unique scalar c ∈ K! -/
theorem gammaPiB_eq_muMono (d : Nat) (f : HomCofinal K d) :
    ∃ c : K, GammaEquiv f (muMono d c) := by
  rcases f.dom.cofinal with ⟨m, hm2, hm_sub⟩
  have htm_mem : f.dom.ideal.mem (pMono m fone) := by
    apply hm_sub
    intro k hk
    show (if k = m then fone else fzero) = fzero
    have : k ≠ m := by omega
    simp [this]
  have htm_inB : inB m (pMono (K := K) m fone) := by
    match m with
    | 0 => omega
    | 1 => omega
    | m + 2 => exact ⟨fone, rfl⟩
  have hftm_inB : inB (m + d) (f.toFun (pMono m fone)) :=
    f.homogeneous m (pMono m fone) htm_mem htm_inB
  have hmd2 : 2 ≤ m + d := by omega
  have hftm_mono : ∃ c : K, f.toFun (pMono m fone) = pMono (m + d) c := by
    have hmd_eq : m + d = (m + d - 2) + 2 := by omega
    rw [hmd_eq] at hftm_inB
    rcases hftm_inB with ⟨c, hc⟩
    exact ⟨c, by rw [← hmd_eq] at hc; exact hc⟩
  rcases hftm_mono with ⟨c, hc⟩
  refine ⟨c, m, hm2, hm_sub, fun p hp k hk => hp k (by omega), ?_⟩
  intro p hp
  -- Write p = q * t^m where q.coeff j = p.coeff (j + m)
  let q : Poly K := ⟨fun j => p.coeff (j + m), by
    rcases p.finSupp with ⟨N, hN⟩
    exact ⟨N, fun j hj => hN (j + m) (by omega)⟩⟩
  have hpq : p = pMul q (pMono m fone) := by
    apply Poly.ext; intro k
    rw [pMul_comm, pMul_mono_coeff]
    by_cases hmk : m ≤ k
    · simp only [hmk, ↓reduceIte, fone_mul]
      have : k - m + m = k := by omega
      show p.coeff k = p.coeff (k - m + m)
      rw [this]
    · simp only [hmk, ↓reduceIte]
      exact hp k (by omega)
  rw [hpq, f.map_mul_left q (pMono m fone) htm_mem, hc]
  show pMul q (pMono (m + d) c) = pMul (pMono d c) (pMul q (pMono m fone))
  rw [pMul_comm (pMono d c) (pMul q (pMono m fone)), pMul_assoc,
      pMono_mul_pMono, fone_mul]

/-- Uniqueness of c: [μ_{c₁ t^d}] = [μ_{c₂ t^d}] implies c₁ = c₂. -/
theorem muMono_injective (d : Nat) {c₁ c₂ : K}
    (h : Quot.mk (@GammaEquiv K _ d) (muMono d c₁) = Quot.mk (@GammaEquiv K _ d) (muMono d c₂)) :
    c₁ = c₂ := by
  have heq : GammaEquiv (muMono d c₁) (muMono d c₂) := by
    -- Extract GammaEquiv via a well-defined predicate on GammaPiB
    let P : GammaPiB K d → Prop := Quot.lift (fun x => GammaEquiv (muMono d c₁) x)
      (fun x y hxy => propext ⟨fun hx => by
        rcases hx with ⟨M1, hM1, h1a, h1b, h1eq⟩
        rcases hxy with ⟨M2, hM2, h2a, h2b, h2eq⟩
        refine ⟨max M1 M2, Nat.le_trans hM1 (Nat.le_max_left _ _),
          fun p hp => h1a p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _))),
          fun p hp => h2b p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))),
          fun p hp => (h1eq p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))).trans
                      (h2eq p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))))⟩,
      fun hy => by
        rcases hy with ⟨M1, hM1, h1a, h1b, h1eq⟩
        rcases hxy with ⟨M2, hM2, h2a, h2b, h2eq⟩
        refine ⟨max M1 M2, Nat.le_trans hM1 (Nat.le_max_left _ _),
          fun p hp => h1a p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _))),
          fun p hp => h2a p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _))),
          fun p hp => (h1eq p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)))).trans
                      (h2eq p (fun k hk => hp k (Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)))).symm⟩⟩)
    have hp : P (Quot.mk _ (muMono d c₁)) = P (Quot.mk _ (muMono d c₂)) := congrArg P h
    exact hp.mp ⟨2, Nat.le_refl 2, fun _ hp => hp, fun _ hp => hp, fun _ _ => rfl⟩
  rcases heq with ⟨M, hM2, _, _, hfeq⟩
  have htm : (idealGe (K := K) M).mem (pMono M fone) := fun k hk => by
    show (if k = M then fone else fzero) = fzero
    have : k ≠ M := by omega
    simp [this]
  have hval := hfeq (pMono M fone) htm
  change pMul (pMono d c₁) (pMono M fone) = pMul (pMono d c₂) (pMono M fone) at hval
  rw [pMono_mul_pMono, pMono_mul_pMono, fmul_one, fmul_one] at hval
  have hc := congrArg (fun p => p.coeff (d + M)) hval
  simpa [pMono] using hc

/-- Therefore Γ(π(B))_d ≠ 0 for every d ≥ 1, while B_under_d = 0 for every d ≥ 1:
    coker(ρ : B_under → Γ(π(B))_{≥ 0}) is NOT right bounded! -/
theorem coker_rho_not_right_bounded :
    ∀ d : Nat, 1 ≤ d →
      (∀ f : HomSgrB K d, ∀ p, f.toFun p = pZero) ∧
      (Quot.mk (@GammaEquiv K _ d) (muMono d fone) ≠ Quot.mk (@GammaEquiv K _ d) (muMono d fzero)) := by
  intro d hd
  exact ⟨homSgrB_eq_zero_of_pos d hd, fun h => fone_ne_zero (muMono_injective d h)⟩

end SemiGradedCounterexample

/-! ## Section 6: Exact qgr Categories, χ₁ Verification, and Disproof of Theorem 1.24 & Corollary 1.25 (ii) -/

section CategoricalDisproof

/-- Minimal faithful structure of a category (objects in Type 1, morphisms in Type 0). -/
structure Category where
  Obj : Type 1
  Hom : Obj → Obj → Type 0
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

/-- An isomorphism between two objects in a category. -/
structure CatIso (C : Category) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  hom_inv : C.comp hom inv = C.id X
  inv_hom : C.comp inv hom = C.id Y

/-- A covariant functor between categories. -/
structure Functor (C D : Category) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (f : C.Hom X Y) (g : C.Hom Y Z),
    map (C.comp f g) = D.comp (map f) (map g)

/-- Standard equivalence of categories: full, faithful, and essentially surjective functor. -/
structure CatEquiv (C D : Category) where
  F : Functor C D
  full : ∀ {X Y : C.Obj} (g : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = g
  faithful : ∀ {X Y : C.Obj} {f₁ f₂ : C.Hom X Y}, F.map f₁ = F.map f₂ → f₁ = f₂
  essSurj : ∀ Y : D.Obj, ∃ X : C.Obj, Nonempty (CatIso D (F.obj X) Y)

/-- Symmetry of equivalence obstruction: if every endomorphism set in C is a subsingleton,
    while D has an object with two distinct endomorphisms, then C and D are not equivalent
    in either direction. -/
theorem not_catEquiv_of_zero_vs_nonzero (C D : Category)
    (hC : ∀ X : C.Obj, ∀ f g : C.Hom X X, f = g)
    (Y : D.Obj) (u v : D.Hom Y Y) (huv : u ≠ v) :
    ¬ Nonempty (CatEquiv C D) ∧ ¬ Nonempty (CatEquiv D C) := by
  constructor
  · rintro ⟨E⟩
    rcases E.essSurj Y with ⟨X, ⟨α⟩⟩
    let u' : D.Hom (E.F.obj X) (E.F.obj X) := D.comp α.hom (D.comp u α.inv)
    let v' : D.Hom (E.F.obj X) (E.F.obj X) := D.comp α.hom (D.comp v α.inv)
    rcases E.full u' with ⟨fu, hfu⟩
    rcases E.full v' with ⟨fv, hfv⟩
    have hfeq : fu = fv := hC X fu fv
    have huv' : u' = v' := by rw [← hfu, ← hfv, hfeq]
    apply huv
    calc u = D.comp (D.id Y) (D.comp u (D.id Y)) := by rw [D.comp_id, D.id_comp]
      _ = D.comp (D.comp α.inv α.hom) (D.comp u (D.comp α.inv α.hom)) := by rw [α.inv_hom]
      _ = D.comp α.inv (D.comp (D.comp α.hom (D.comp u α.inv)) α.hom) := by
            simp only [D.assoc]
      _ = D.comp α.inv (D.comp u' α.hom) := rfl
      _ = D.comp α.inv (D.comp v' α.hom) := by rw [huv']
      _ = D.comp (D.comp α.inv α.hom) (D.comp v (D.comp α.inv α.hom)) := by
            dsimp only [v']; simp only [D.assoc]
      _ = D.comp (D.id Y) (D.comp v (D.id Y)) := by rw [α.inv_hom]
      _ = v := by rw [D.comp_id, D.id_comp]
  · rintro ⟨E⟩
    have hmap : E.F.map u = E.F.map v := hC (E.F.obj Y) (E.F.map u) (E.F.map v)
    exact huv (E.faithful hmap)

/-- An N-graded ring with explicit tails A_{≥ n}. -/
structure NGradedRing where
  carrier : Type 0
  zero : carrier
  one : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  mul : carrier → carrier → carrier
  inTail : Nat → carrier → Prop
  inTail_zero_all : ∀ a, inTail 0 a
  inTail_mono : ∀ {m n a}, m ≤ n → inTail n a → inTail m a
  inTail_zero : ∀ n, inTail n zero
  inTail_add : ∀ {n a b}, inTail n a → inTail n b → inTail n (add a b)
  inTail_mul : ∀ {m n a b}, inTail m a → inTail n b → inTail (m + n) (mul a b)

/-- A Z-graded left A-module (objects of gr-A, with explicit tails M_{≥ n}). -/
structure GrMod (A : NGradedRing) where
  carrier : Type 0
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : A.carrier → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  smul_zero_ring : ∀ x, smul A.zero x = zero
  smul_zero_mod : ∀ a, smul a zero = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  smul_neg : ∀ a x, smul a (neg x) = neg (smul a x)
  smul_mul : ∀ a b x, smul (A.mul a b) x = smul a (smul b x)
  inTail : Nat → carrier → Prop
  inTail_mono : ∀ {m n x}, m ≤ n → inTail n x → inTail m x
  inTail_zero : ∀ n, inTail n zero
  inTail_add : ∀ {n x y}, inTail n x → inTail n y → inTail n (add x y)
  inTail_neg : ∀ {n x}, inTail n x → inTail n (neg x)
  inTail_smul : ∀ {m n a x}, A.inTail m a → inTail n x → inTail (m + n) (smul a x)

/-- Exact torsion predicate from Lezama Section 1.1(v): x ∈ T(M) iff ∃ n, A_{≥ n} · x = 0. -/
def isTorsion {A : NGradedRing} (M : GrMod A) (x : M.carrier) : Prop :=
  ∃ n : Nat, ∀ a : A.carrier, A.inTail n a → M.smul a x = M.zero

theorem mod_add_zero {A : NGradedRing} (M : GrMod A) (x : M.carrier) : M.add x M.zero = x := by
  rw [M.add_comm, M.zero_add]

theorem mod_add_right_neg {A : NGradedRing} (M : GrMod A) (x : M.carrier) :
    M.add x (M.neg x) = M.zero := by
  rw [M.add_comm, M.add_left_neg]

theorem mod_neg_zero {A : NGradedRing} (M : GrMod A) : M.neg M.zero = M.zero := by
  have h : M.add (M.neg M.zero) M.zero = M.zero := M.add_left_neg M.zero
  rw [mod_add_zero] at h
  exact h

theorem isTorsion_zero {A : NGradedRing} (M : GrMod A) : isTorsion M M.zero :=
  ⟨0, fun a _ => M.smul_zero_mod a⟩

theorem isTorsion_add {A : NGradedRing} (M : GrMod A) {x y : M.carrier}
    (hx : isTorsion M x) (hy : isTorsion M y) : isTorsion M (M.add x y) := by
  rcases hx with ⟨nx, hnx⟩
  rcases hy with ⟨ny, hny⟩
  refine ⟨max nx ny, fun a ha => ?_⟩
  rw [M.smul_add, hnx a (A.inTail_mono (Nat.le_max_left _ _) ha),
      hny a (A.inTail_mono (Nat.le_max_right _ _) ha), M.zero_add]

theorem isTorsion_neg {A : NGradedRing} (M : GrMod A) {x : M.carrier}
    (hx : isTorsion M x) : isTorsion M (M.neg x) := by
  rcases hx with ⟨nx, hnx⟩
  refine ⟨nx, fun a ha => ?_⟩
  rw [M.smul_neg, hnx a ha, mod_neg_zero]

theorem isTorsion_smul {A : NGradedRing} (M : GrMod A) (a : A.carrier) {x : M.carrier}
    (hx : isTorsion M x) : isTorsion M (M.smul a x) := by
  rcases hx with ⟨nx, hnx⟩
  refine ⟨nx, fun b hb => ?_⟩
  rw [← M.smul_mul]
  have hba : A.inTail (nx + 0) (A.mul b a) := A.inTail_mul hb (A.inTail_zero_all a)
  rw [Nat.add_zero] at hba
  exact hnx (A.mul b a) hba

/-- Representative of a morphism in qgr-A = gr-A / tor-A (Lezama Section 1.1(v)):
    a homogeneous A-module map f : M_{≥ n} → N/T(N) (carrying torsion to torsion). -/
structure QgrRep {A : NGradedRing} (M N : GrMod A) where
  degBound : Nat
  toFun : M.carrier → N.carrier
  map_tail : ∀ k x, degBound ≤ k → M.inTail k x → N.inTail k (toFun x)
  map_torsion : ∀ x, M.inTail degBound x → isTorsion M x → isTorsion N (toFun x)
  map_add_mod : ∀ x y, M.inTail degBound x → M.inTail degBound y →
    isTorsion N (N.add (toFun (M.add x y)) (N.neg (N.add (toFun x) (toFun y))))
  map_smul_mod : ∀ a x, M.inTail degBound x →
    isTorsion N (N.add (toFun (M.smul a x)) (N.neg (N.smul a (toFun x))))

/-- Direct-limit equivalence on QgrRep M N: f ~ g iff ∃ m, ∀ x ∈ M_{≥ m}, f(x) - g(x) ∈ T(N). -/
def QgrEquiv {A : NGradedRing} {M N : GrMod A} (f g : QgrRep M N) : Prop :=
  ∃ m : Nat, ∀ x : M.carrier, M.inTail m x → isTorsion N (N.add (f.toFun x) (N.neg (g.toFun x)))

theorem qgrEquiv_refl {A : NGradedRing} {M N : GrMod A} (f : QgrRep M N) : QgrEquiv f f :=
  ⟨0, fun x _ => by rw [mod_add_right_neg]; exact isTorsion_zero N⟩

theorem qgrEquiv_symm {A : NGradedRing} {M N : GrMod A} {f g : QgrRep M N}
    (h : QgrEquiv f g) : QgrEquiv g f := by
  rcases h with ⟨m, hm⟩
  refine ⟨m, fun x hx => ?_⟩
  have hneg := isTorsion_neg N (hm x hx)
  -- -(f x + -(g x)) = g x + -(f x)
  have heq : N.neg (N.add (f.toFun x) (N.neg (g.toFun x))) =
      N.add (g.toFun x) (N.neg (f.toFun x)) := by
    have hsum : N.add (N.add (f.toFun x) (N.neg (g.toFun x)))
                      (N.add (g.toFun x) (N.neg (f.toFun x))) = N.zero := by
      calc N.add (N.add (f.toFun x) (N.neg (g.toFun x))) (N.add (g.toFun x) (N.neg (f.toFun x)))
          = N.add (f.toFun x) (N.add (N.neg (g.toFun x)) (N.add (g.toFun x) (N.neg (f.toFun x)))) :=
              N.add_assoc _ _ _
        _ = N.add (f.toFun x) (N.add (N.add (N.neg (g.toFun x)) (g.toFun x)) (N.neg (f.toFun x))) := by
              rw [← N.add_assoc (N.neg (g.toFun x))]
        _ = N.add (f.toFun x) (N.add N.zero (N.neg (f.toFun x))) := by rw [N.add_left_neg]
        _ = N.add (f.toFun x) (N.neg (f.toFun x)) := by rw [N.zero_add]
        _ = N.zero := mod_add_right_neg N _
    have h1 := congrArg (fun z => N.add (N.neg (N.add (f.toFun x) (N.neg (g.toFun x)))) z) hsum
    rw [← N.add_assoc, N.add_left_neg, N.zero_add, mod_add_zero] at h1
    exact h1.symm
  rw [← heq]; exact hneg

theorem qgrEquiv_trans {A : NGradedRing} {M N : GrMod A} {f g h : QgrRep M N}
    (h1 : QgrEquiv f g) (h2 : QgrEquiv g h) : QgrEquiv f h := by
  rcases h1 with ⟨m1, hm1⟩
  rcases h2 with ⟨m2, hm2⟩
  refine ⟨max m1 m2, fun x hx => ?_⟩
  have ht := isTorsion_add N
    (hm1 x (M.inTail_mono (Nat.le_max_left _ _) hx))
    (hm2 x (M.inTail_mono (Nat.le_max_right _ _) hx))
  have heq : N.add (N.add (f.toFun x) (N.neg (g.toFun x))) (N.add (g.toFun x) (N.neg (h.toFun x))) =
      N.add (f.toFun x) (N.neg (h.toFun x)) := by
    calc N.add (N.add (f.toFun x) (N.neg (g.toFun x))) (N.add (g.toFun x) (N.neg (h.toFun x)))
        = N.add (f.toFun x) (N.add (N.neg (g.toFun x)) (N.add (g.toFun x) (N.neg (h.toFun x)))) :=
            N.add_assoc _ _ _
      _ = N.add (f.toFun x) (N.add (N.add (N.neg (g.toFun x)) (g.toFun x)) (N.neg (h.toFun x))) := by
            rw [← N.add_assoc (N.neg (g.toFun x))]
      _ = N.add (f.toFun x) (N.add N.zero (N.neg (h.toFun x))) := by rw [N.add_left_neg]
      _ = N.add (f.toFun x) (N.neg (h.toFun x)) := by rw [N.zero_add]
  rw [← heq]; exact ht

/-- Morphisms in qgr-A. -/
def QgrHom {A : NGradedRing} (M N : GrMod A) : Type 0 := Quot (@QgrEquiv A M N)

def qgrRepId {A : NGradedRing} (M : GrMod A) : QgrRep M M where
  degBound := 0
  toFun := fun x => x
  map_tail := fun _ _ _ hx => hx
  map_torsion := fun _ _ hx => hx
  map_add_mod := fun x y _ _ => by rw [mod_add_right_neg]; exact isTorsion_zero M
  map_smul_mod := fun a x _ => by rw [mod_add_right_neg]; exact isTorsion_zero M

def qgrRepZero {A : NGradedRing} (M N : GrMod A) : QgrRep M N where
  degBound := 0
  toFun := fun _ => N.zero
  map_tail := fun k _ _ _ => N.inTail_zero k
  map_torsion := fun _ _ _ => isTorsion_zero N
  map_add_mod := fun _ _ _ _ => by
    rw [N.zero_add, N.zero_add, mod_neg_zero]; exact isTorsion_zero N
  map_smul_mod := fun a _ _ => by
    rw [N.smul_zero_mod, mod_neg_zero, N.zero_add]; exact isTorsion_zero N

def qgrRepComp {A : NGradedRing} {M N P : GrMod A}
    (f : QgrRep M N) (g : QgrRep N P) : QgrRep M P where
  degBound := max f.degBound g.degBound
  toFun := fun x => g.toFun (f.toFun x)
  map_tail := fun k x hk hx =>
    g.map_tail k (f.toFun x) (Nat.le_trans (Nat.le_max_right _ _) hk)
      (f.map_tail k x (Nat.le_trans (Nat.le_max_left _ _) hk) hx)
  map_torsion := fun x hx htor =>
    g.map_torsion (f.toFun x)
      (f.map_tail (max f.degBound g.degBound) x (Nat.le_max_left _ _) hx |>
        N.inTail_mono (Nat.le_max_right _ _))
      (f.map_torsion x (M.inTail_mono (Nat.le_max_left _ _) hx) htor)
  map_add_mod := fun x y hx hy => by
    have hfx : N.inTail g.degBound (f.toFun x) :=
      N.inTail_mono (Nat.le_max_right _ _) (f.map_tail _ x (Nat.le_max_left _ _) hx)
    have hfy : N.inTail g.degBound (f.toFun y) :=
      N.inTail_mono (Nat.le_max_right _ _) (f.map_tail _ y (Nat.le_max_left _ _) hy)
    have hfxy : N.inTail g.degBound (f.toFun (M.add x y)) :=
      N.inTail_mono (Nat.le_max_right _ _)
        (f.map_tail _ (M.add x y) (Nat.le_max_left _ _) (M.inTail_add hx hy))
    have hdiff_tail : N.inTail g.degBound (N.add (f.toFun (M.add x y)) (N.neg (N.add (f.toFun x) (f.toFun y)))) :=
      N.inTail_add hfxy (N.inTail_neg (N.inTail_add hfx hfy))
    have hdiff_tor := f.map_add_mod x y
      (M.inTail_mono (Nat.le_max_left _ _) hx) (M.inTail_mono (Nat.le_max_left _ _) hy)
    -- g(f(x+y)) - g(f(x) + f(y)) is torsion, and g(f(x) + f(y)) - (g(f(x)) + g(f(y))) is torsion
    have h1 : isTorsion P (g.toFun (N.add (f.toFun (M.add x y)) (N.neg (N.add (f.toFun x) (f.toFun y))))) :=
      g.map_torsion _ hdiff_tail hdiff_tor
    have h2 : isTorsion P (P.add (g.toFun (f.toFun (M.add x y)))
        (P.neg (P.add (g.toFun (N.add (f.toFun (M.add x y)) (N.neg (N.add (f.toFun x) (f.toFun y)))))
                      (g.toFun (N.add (f.toFun x) (f.toFun y)))))) := by
      have hid : f.toFun (M.add x y) =
          N.add (N.add (f.toFun (M.add x y)) (N.neg (N.add (f.toFun x) (f.toFun y))))
                (N.add (f.toFun x) (f.toFun y)) := by
        rw [N.add_assoc, N.add_left_neg, mod_add_zero]
      have h2' := g.map_add_mod _ _ hdiff_tail (N.inTail_add hfx hfy)
      rw [← hid] at h2'
      exact h2'
    have h3 : isTorsion P (P.add (g.toFun (N.add (f.toFun x) (f.toFun y)))
        (P.neg (P.add (g.toFun (f.toFun x)) (g.toFun (f.toFun y))))) :=
      g.map_add_mod (f.toFun x) (f.toFun y) hfx hfy
    -- Combine h1, h2, h3:
    have hcomb := isTorsion_add P (isTorsion_add P h2 h1) h3
    have halg : ∀ u v w z : P.carrier,
        P.add (P.add (P.add u (P.neg (P.add v w))) v) (P.add w (P.neg z)) = P.add u (P.neg z) := by
      intro u v w z
      have hneg_add : P.neg (P.add v w) = P.add (P.neg w) (P.neg v) := by
        have h0 : P.add (P.add v w) (P.add (P.neg w) (P.neg v)) = P.zero := by
          rw [P.add_assoc, ← P.add_assoc w (P.neg w), mod_add_right_neg, P.zero_add, mod_add_right_neg]
        have h1 := congrArg (fun t => P.add (P.neg (P.add v w)) t) h0
        rw [← P.add_assoc, P.add_left_neg, P.zero_add, mod_add_zero] at h1
        exact h1.symm
      rw [hneg_add]
      calc P.add (P.add (P.add u (P.add (P.neg w) (P.neg v))) v) (P.add w (P.neg z))
          = P.add (P.add u (P.add (P.neg w) (P.add (P.neg v) v))) (P.add w (P.neg z)) := by
              simp only [P.add_assoc]
        _ = P.add (P.add u (P.neg w)) (P.add w (P.neg z)) := by
              rw [P.add_left_neg, mod_add_zero]
        _ = P.add u (P.add (P.add (P.neg w) w) (P.neg z)) := by simp only [P.add_assoc]
        _ = P.add u (P.neg z) := by rw [P.add_left_neg, P.zero_add]
    rw [halg] at hcomb
    exact hcomb
  map_smul_mod := fun a x hx => by
    have hfx : N.inTail g.degBound (f.toFun x) :=
      N.inTail_mono (Nat.le_max_right _ _) (f.map_tail _ x (Nat.le_max_left _ _) hx)
    have hax : M.inTail (max f.degBound g.degBound) (M.smul a x) := by
      have := M.inTail_smul (A.inTail_zero_all a) hx
      simpa using this
    have hfax : N.inTail g.degBound (f.toFun (M.smul a x)) :=
      N.inTail_mono (Nat.le_max_right _ _) (f.map_tail _ (M.smul a x) (Nat.le_max_left _ _) hax)
    have hafx : N.inTail g.degBound (N.smul a (f.toFun x)) := by
      have := N.inTail_smul (A.inTail_zero_all a) hfx
      simpa using this
    have hdiff_tail : N.inTail g.degBound (N.add (f.toFun (M.smul a x)) (N.neg (N.smul a (f.toFun x)))) :=
      N.inTail_add hfax (N.inTail_neg hafx)
    have h1 := g.map_torsion _ hdiff_tail
      (f.map_smul_mod a x (M.inTail_mono (Nat.le_max_left _ _) hx))
    have h2 : isTorsion P (P.add (g.toFun (f.toFun (M.smul a x)))
        (P.neg (P.add (g.toFun (N.add (f.toFun (M.smul a x)) (N.neg (N.smul a (f.toFun x)))))
                      (g.toFun (N.smul a (f.toFun x)))))) := by
      have hid : f.toFun (M.smul a x) =
          N.add (N.add (f.toFun (M.smul a x)) (N.neg (N.smul a (f.toFun x)))) (N.smul a (f.toFun x)) := by
        rw [N.add_assoc, N.add_left_neg, mod_add_zero]
      have h2' := g.map_add_mod _ _ hdiff_tail hafx
      rw [← hid] at h2'
      exact h2'
    have h3 := g.map_smul_mod a (f.toFun x) hfx
    have hcomb := isTorsion_add P (isTorsion_add P h2 h1) h3
    have halg : ∀ u v w z : P.carrier,
        P.add (P.add (P.add u (P.neg (P.add v w))) v) (P.add w (P.neg z)) = P.add u (P.neg z) := by
      intro u v w z
      have hneg_add : P.neg (P.add v w) = P.add (P.neg w) (P.neg v) := by
        have h0 : P.add (P.add v w) (P.add (P.neg w) (P.neg v)) = P.zero := by
          rw [P.add_assoc, ← P.add_assoc w (P.neg w), mod_add_right_neg, P.zero_add, mod_add_right_neg]
        have h1 := congrArg (fun t => P.add (P.neg (P.add v w)) t) h0
        rw [← P.add_assoc, P.add_left_neg, P.zero_add, mod_add_zero] at h1
        exact h1.symm
      rw [hneg_add]
      calc P.add (P.add (P.add u (P.add (P.neg w) (P.neg v))) v) (P.add w (P.neg z))
          = P.add (P.add u (P.add (P.neg w) (P.add (P.neg v) v))) (P.add w (P.neg z)) := by
              simp only [P.add_assoc]
        _ = P.add (P.add u (P.neg w)) (P.add w (P.neg z)) := by
              rw [P.add_left_neg, mod_add_zero]
        _ = P.add u (P.add (P.add (P.neg w) w) (P.neg z)) := by simp only [P.add_assoc]
        _ = P.add u (P.neg z) := by rw [P.add_left_neg, P.zero_add]
    rw [halg] at hcomb
    exact hcomb

theorem qgrRepComp_wd {A : NGradedRing} {M N P : GrMod A}
    {f₁ f₂ : QgrRep M N} {g₁ g₂ : QgrRep N P}
    (hf : QgrEquiv f₁ f₂) (hg : QgrEquiv g₁ g₂) :
    QgrEquiv (qgrRepComp f₁ g₁) (qgrRepComp f₂ g₂) := by
  rcases hf with ⟨mf, hmf⟩
  rcases hg with ⟨mg, hmg⟩
  let m := max (max mf mg) (max (max f₁.degBound f₂.degBound) (max g₁.degBound g₂.degBound))
  refine ⟨m, fun x hx => ?_⟩
  have hxm : M.inTail mf x := M.inTail_mono (by omega) hx
  have hf1x : N.inTail g₁.degBound (f₁.toFun x) :=
    N.inTail_mono (by omega) (f₁.map_tail m x (by omega) hx)
  have hf2x : N.inTail g₁.degBound (f₂.toFun x) :=
    N.inTail_mono (by omega) (f₂.map_tail m x (by omega) hx)
  have hf2_mg : N.inTail mg (f₂.toFun x) :=
    N.inTail_mono (by omega) (f₂.map_tail m x (by omega) hx)
  have hdiff_tail : N.inTail g₁.degBound (N.add (f₁.toFun x) (N.neg (f₂.toFun x))) :=
    N.inTail_add hf1x (N.inTail_neg hf2x)
  have h1 := g₁.map_torsion _ hdiff_tail (hmf x hxm)
  have h2 : isTorsion P (P.add (g₁.toFun (f₁.toFun x))
      (P.neg (P.add (g₁.toFun (N.add (f₁.toFun x) (N.neg (f₂.toFun x))))
                    (g₁.toFun (f₂.toFun x))))) := by
    have hid : f₁.toFun x = N.add (N.add (f₁.toFun x) (N.neg (f₂.toFun x))) (f₂.toFun x) := by
      rw [N.add_assoc, N.add_left_neg, mod_add_zero]
    have h2' := g₁.map_add_mod _ _ hdiff_tail hf2x
    rw [← hid] at h2'
    exact h2'
  have h3 := hmg (f₂.toFun x) hf2_mg
  have hcomb := isTorsion_add P (isTorsion_add P h2 h1) h3
  have halg : ∀ u v w z : P.carrier,
      P.add (P.add (P.add u (P.neg (P.add v w))) v) (P.add w (P.neg z)) = P.add u (P.neg z) := by
    intro u v w z
    have hneg_add : P.neg (P.add v w) = P.add (P.neg w) (P.neg v) := by
      have h0 : P.add (P.add v w) (P.add (P.neg w) (P.neg v)) = P.zero := by
        rw [P.add_assoc, ← P.add_assoc w (P.neg w), mod_add_right_neg, P.zero_add, mod_add_right_neg]
      have h1 := congrArg (fun t => P.add (P.neg (P.add v w)) t) h0
      rw [← P.add_assoc, P.add_left_neg, P.zero_add, mod_add_zero] at h1
      exact h1.symm
    rw [hneg_add]
    calc P.add (P.add (P.add u (P.add (P.neg w) (P.neg v))) v) (P.add w (P.neg z))
        = P.add (P.add u (P.add (P.neg w) (P.add (P.neg v) v))) (P.add w (P.neg z)) := by
            simp only [P.add_assoc]
      _ = P.add (P.add u (P.neg w)) (P.add w (P.neg z)) := by
            rw [P.add_left_neg, mod_add_zero]
      _ = P.add u (P.add (P.add (P.neg w) w) (P.neg z)) := by simp only [P.add_assoc]
      _ = P.add u (P.neg z) := by rw [P.add_left_neg, P.zero_add]
  rw [halg] at hcomb
  exact hcomb

/-- The quotient category qgr-A = gr-A / tor-A (Lezama Section 1.1(v)). -/
def qgrCat (A : NGradedRing) : Category where
  Obj := GrMod A
  Hom := fun M N => QgrHom M N
  id := fun M => Quot.mk QgrEquiv (qgrRepId M)
  comp := fun {M N P} =>
    Quot.lift (fun f => Quot.lift (fun g => Quot.mk QgrEquiv (qgrRepComp f g))
      (fun _ _ hg => Quot.sound (qgrRepComp_wd (qgrEquiv_refl f) hg)))
      (fun f₁ f₂ hf => funext fun gq => by
        induction gq using Quot.ind with
        | _ g => exact Quot.sound (qgrRepComp_wd hf (qgrEquiv_refl g)))
  id_comp := fun {M N} f => by
    induction f using Quot.ind with
    | _ f => apply Quot.sound; exact qgrEquiv_refl f
  comp_id := fun {M N} f => by
    induction f using Quot.ind with
    | _ f => apply Quot.sound; exact qgrEquiv_refl f
  assoc := fun {W X Y Z} f g h => by
    induction f using Quot.ind with | _ f =>
    induction g using Quot.ind with | _ g =>
    induction h using Quot.ind with | _ h =>
    apply Quot.sound
    exact qgrEquiv_refl (qgrRepComp f (qgrRepComp g h))

/-- The N-graded ring B_under ≅ K (concentrated in degree 0, so (B_under)_{≥ n} = {0} for n ≥ 1). -/
def gradedB_under (K : Type) [Field K] : NGradedRing where
  carrier := K
  zero := fzero
  one := fone
  add := fadd
  neg := fneg
  mul := fmul
  inTail := fun n a => n = 0 ∨ a = fzero
  inTail_zero_all := fun _ => Or.inl rfl
  inTail_mono := fun {m n a} hmn h => by
    rcases h with rfl | rfl
    · left; omega
    · exact Or.inr rfl
  inTail_zero := fun _ => Or.inr rfl
  inTail_add := fun {n a b} ha hb => by
    rcases ha with rfl | rfl
    · exact Or.inl rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · rw [fzero_add]; exact Or.inr rfl
  inTail_mul := fun {m n a b} ha hb => by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · exact Or.inl rfl
      · rw [fmul_zero]; exact Or.inr rfl
    · rw [fzero_mul]; exact Or.inr rfl

/-- The N-graded ring Gr(B) ≅ Γ(π(B))_{≥ 0} ≅ K[t] with standard grading (A_{≥ n} = t^n K[t]). -/
def gradedPoly (K : Type) [Field K] : NGradedRing where
  carrier := Poly K
  zero := pZero
  one := pOne
  add := pAdd
  neg := pNeg
  mul := pMul
  inTail := fun n p => ∀ k, k < n → p.coeff k = fzero
  inTail_zero_all := fun _ _ hk => absurd hk (Nat.not_lt_zero _)
  inTail_mono := fun hmn hp k hk => hp k (Nat.lt_of_lt_of_le hk hmn)
  inTail_zero := fun _ _ _ => rfl
  inTail_add := fun ha hb k hk => by
    show fadd _ _ = fzero
    rw [ha k hk, hb k hk, fzero_add]
  inTail_mul := fun {m n a b} ha hb k hk => by
    show finSum (k + 1) (fun i => fmul (a.coeff i) (b.coeff (k - i))) = fzero
    apply finSum_eq_zero; intro i hi
    by_cases h1 : i < m
    · rw [ha i h1, fzero_mul]
    · have h2 : k - i < n := by omega
      rw [hb (k - i) h2, fmul_zero]

/-- Verification of χ₁ for B_under ≅ K:
    Every element of every graded B_under-module is torsion, and every finitely generated
    B_under-module has finite-dimensional Ext^0 = Hom(K, M) ≅ M and Ext^j = 0 for j ≥ 1. -/
theorem qgr_B_under_all_torsion (K : Type) [Field K] (M : GrMod (gradedB_under K)) (x : M.carrier) :
    isTorsion M x := by
  refine ⟨1, fun a ha => ?_⟩
  rcases ha with h10 | rfl
  · exact absurd h10 (by omega)
  · exact M.smul_zero_ring x

theorem qgr_B_under_subsingleton_end (K : Type) [Field K]
    (M : (qgrCat (gradedB_under K)).Obj)
    (f g : (qgrCat (gradedB_under K)).Hom M M) : f = g := by
  induction f using Quot.ind with | _ f =>
  induction g using Quot.ind with | _ g =>
  apply Quot.sound
  exact ⟨0, fun x _ => qgr_B_under_all_torsion K M _⟩

/-- The regular module K[t] as an object of gr-K[t]. -/
def polySelfMod (K : Type) [Field K] : GrMod (gradedPoly K) where
  carrier := Poly K
  zero := pZero
  add := pAdd
  neg := pNeg
  smul := pMul
  add_assoc := pAdd_assoc
  add_comm := pAdd_comm
  zero_add := pZero_add
  add_left_neg := pAdd_left_neg
  smul_zero_ring := pZero_mul
  smul_zero_mod := pMul_zero
  smul_add := pLeft_distrib
  smul_neg := fun (a : Poly K) x => by
    have h : pAdd (pMul a x) (pMul a (pNeg x)) = pAdd (pMul a x) (pNeg (pMul a x)) := by
      rw [← pLeft_distrib, pAdd_right_neg, pMul_zero, pAdd_right_neg]
    have h1 := congrArg (fun z => pAdd (pNeg (pMul a x)) z) h
    rw [← pAdd_assoc, ← pAdd_assoc, pAdd_left_neg, pZero_add, pZero_add] at h1
    exact h1
  smul_mul := pMul_assoc
  inTail := fun n p => ∀ k, k < n → p.coeff k = fzero
  inTail_mono := fun hmn hp k hk => hp k (Nat.lt_of_lt_of_le hk hmn)
  inTail_zero := fun _ _ _ => rfl
  inTail_add := fun ha hb k hk => by
    show fadd _ _ = fzero
    rw [ha k hk, hb k hk, fzero_add]
  inTail_neg := fun ha k hk => by
    show fneg _ = fzero
    rw [ha k hk, fneg_zero]
  inTail_smul := fun {m n a x} ha hx k hk => by
    show finSum (k + 1) (fun i => fmul (a.coeff i) (x.coeff (k - i))) = fzero
    apply finSum_eq_zero; intro i hi
    by_cases h1 : i < m
    · rw [ha i h1, fzero_mul]
    · have h2 : k - i < n := by omega
      rw [hx (k - i) h2, fmul_zero]

theorem polySelfMod_torsion_free (K : Type) [Field K] (x : Poly K)
    (hx : isTorsion (polySelfMod K) x) : x = pZero := by
  rcases hx with ⟨n, hn⟩
  have htn : (gradedPoly K).inTail n (pMono n fone) := fun k hk => by
    show (if k = n then fone else fzero) = fzero
    have : k ≠ n := by omega
    simp [this]
  have h0 : pMul (pMono n fone) x = pZero := hn (pMono n fone) htn
  rcases pMul_eq_zero h0 with hmono | hx0
  · exfalso
    have hc := congrArg (fun p => p.coeff n) hmono
    simp [pMono, pZero] at hc
    exact fone_ne_zero hc
  · exact hx0

/-- In qgr-K[t], the zero and identity endomorphisms of π(K[t]) are DISTINCT! -/
theorem qgr_poly_zero_ne_id (K : Type) [Field K] :
    (Quot.mk QgrEquiv (qgrRepZero (polySelfMod K) (polySelfMod K)) :
      (qgrCat (gradedPoly K)).Hom (polySelfMod K) (polySelfMod K)) ≠
    (qgrCat (gradedPoly K)).id (polySelfMod K) := by
  intro heq
  -- Extract QgrEquiv via Quot.lift
  let M := polySelfMod K
  let f0 := qgrRepZero M M
  let f1 := qgrRepId M
  let P : QgrHom M M → Prop := Quot.lift (fun g => QgrEquiv f0 g) (fun g₁ g₂ hg =>
    propext ⟨fun h1 => qgrEquiv_trans h1 hg, fun h2 => qgrEquiv_trans h2 (qgrEquiv_symm hg)⟩)
  have hP : P (Quot.mk QgrEquiv f0) = P (Quot.mk QgrEquiv f1) := congrArg P heq
  have h01 : QgrEquiv f0 f1 := hP.mp (qgrEquiv_refl f0)
  rcases h01 with ⟨m, hm⟩
  have htm : M.inTail m (pMono m fone) := fun k hk => by
    show (if k = m then fone else fzero) = fzero
    have : k ≠ m := by omega
    simp [this]
  have htor : isTorsion M (pAdd pZero (pNeg (pMono m fone))) := hm (pMono m fone) htm
  rw [pZero_add] at htor
  have hneg0 : pNeg (pMono (K := K) m fone) = pZero := polySelfMod_torsion_free K _ htor
  have hc := congrArg (fun p => p.coeff m) hneg0
  change fneg (if m = m then fone else fzero) = fzero at hc
  simp only [↓reduceIte] at hc
  have h1 : (fone : K) = fzero := by
    have := congrArg fneg hc
    rw [fneg_neg, fneg_zero] at this
    exact this
  exact fone_ne_zero h1

/-- MAIN DISPROOF 1 (Refutation of Theorem 1.24 / theorem16.7.13 of Lezama 2021):
    For ANY field K, our semi-graded ring B = K[t] satisfies (C1)-(C4) and B_under ≅ K
    satisfies χ₁, yet qgr-B_under is NOT equivalent to qgr-Γ(π(B))_{≥ 0} ≃ qgr-K[t]. -/
theorem refute_Theorem_1_24 (K : Type) [Field K] :
    ¬ Nonempty (CatEquiv (qgrCat (gradedB_under K)) (qgrCat (gradedPoly K))) :=
  (not_catEquiv_of_zero_vs_nonzero
    (qgrCat (gradedB_under K))
    (qgrCat (gradedPoly K))
    (qgr_B_under_subsingleton_end K)
    (polySelfMod K)
    (Quot.mk QgrEquiv (qgrRepZero (polySelfMod K) (polySelfMod K)))
    ((qgrCat (gradedPoly K)).id (polySelfMod K))
    (qgr_poly_zero_ne_id K)).1

/-- MAIN DISPROOF 2 (Refutation of Corollary 1.25 (ii) / corollary17.5.14 of Lezama 2021):
    For ANY field K, our semi-graded ring B = K[t] satisfies (C1)-(C4), B_0 = K is a field,
    and Gr(B) ≅ K[t] is left Noetherian and satisfies χ₁, yet qgr-Gr(B) is NOT equivalent
    to qgr-B_under. -/
theorem refute_Corollary_1_25_ii (K : Type) [Field K] :
    ¬ Nonempty (CatEquiv (qgrCat (gradedPoly K)) (qgrCat (gradedB_under K))) :=
  (not_catEquiv_of_zero_vs_nonzero
    (qgrCat (gradedB_under K))
    (qgrCat (gradedPoly K))
    (qgr_B_under_subsingleton_end K)
    (polySelfMod K)
    (Quot.mk QgrEquiv (qgrRepZero (polySelfMod K) (polySelfMod K)))
    ((qgrCat (gradedPoly K)).id (polySelfMod K))
    (qgr_poly_zero_ne_id K)).2

/-- Concrete characteristic-0 instantiation over Q: refutes Theorem 1.24. -/
theorem refute_Theorem_1_24_Q :
    ¬ Nonempty (CatEquiv (qgrCat (gradedB_under Q)) (qgrCat (gradedPoly Q))) :=
  refute_Theorem_1_24 Q

/-- Concrete characteristic-0 instantiation over Q: refutes Corollary 1.25 (ii). -/
theorem refute_Corollary_1_25_ii_Q :
    ¬ Nonempty (CatEquiv (qgrCat (gradedPoly Q)) (qgrCat (gradedB_under Q))) :=
  refute_Corollary_1_25_ii Q

end CategoricalDisproof

/-! ## Section 7: Canonical Skew PBW Counterexample — The First Weyl Algebra A_1(K) -/

section WeylAlgebraRefutation

variable {K : Type} [Field K]

/-- Elements of the first Weyl algebra A_1(K) = K⟨x, y⟩ / (yx - xy - 1)
    in the canonical PBW basis {x^i y^j : i, j ≥ 0}. -/
structure Weyl (K : Type) [Field K] where
  coeff : Nat → Nat → K
  finSupp : ∃ N : Nat, ∀ i j : Nat, N ≤ i + j → coeff i j = fzero

/-- Canonical semi-graduation on A_1(K): B_d = ⊕_{i + j = d} K x^i y^j. -/
def inWeylDeg (d : Nat) (a : Weyl K) : Prop :=
  ∀ i j : Nat, i + j ≠ d → a.coeff i j = fzero

/-- Left multiplication by y on A_1(K) via the exact Weyl relation y · x^i y^j = x^i y^{j+1} + i x^{i-1} y^j. -/
def weylLeftMulY (a : Weyl K) : Weyl K where
  coeff := fun i j =>
    match j with
    | 0 => fmul (natCast (i + 1)) (a.coeff (i + 1) 0)
    | j + 1 => fadd (a.coeff i j) (fmul (natCast (i + 1)) (a.coeff (i + 1) (j + 1)))
  finSupp := by
    rcases a.finSupp with ⟨N, hN⟩
    refine ⟨N + 1, fun i j hij => ?_⟩
    match j with
    | 0 =>
      have h1 : N ≤ (i + 1) + 0 := by omega
      rw [hN (i + 1) 0 h1, fmul_zero]
    | j + 1 =>
      dsimp only
      have h1 : N ≤ i + j := by omega
      have h2 : N ≤ (i + 1) + (j + 1) := by omega
      rw [hN i j h1, hN (i + 1) (j + 1) h2, fmul_zero, fzero_add]

/-- In characteristic 0 (∀ n ≠ 0, natCast n ≠ 0), any element a ∈ B_d of A_1(K)
    satisfying y · a ∈ B_{d+1} MUST lie in K · y^d (i.e. coeff i j = 0 for all i ≥ 1)! -/
theorem weyl_B_under_contained_in_Ky (hchar0 : ∀ n : Nat, n ≠ 0 → (natCast n : K) ≠ fzero)
    (d : Nat) (a : Weyl K) (ha : inWeylDeg d a) (hya : inWeylDeg (d + 1) (weylLeftMulY a)) :
    ∀ i j : Nat, 1 ≤ i → a.coeff i j = fzero := by
  intro i j hi
  by_cases hdeg : i + j = d
  · match i with
    | 0 => omega
    | i + 1 =>
      have hne : i + j ≠ d + 1 := by omega
      have hy0 : (weylLeftMulY a).coeff i j = fzero := hya i j hne
      match j with
      | 0 =>
        change fmul (natCast (i + 1)) (a.coeff (i + 1) 0) = fzero at hy0
        rcases fmul_eq_zero hy0 with hnat | ha0
        · exact absurd hnat (hchar0 (i + 1) (Nat.succ_ne_zero i))
        · exact ha0
      | j + 1 =>
        change fadd (a.coeff i j) (fmul (natCast (i + 1)) (a.coeff (i + 1) (j + 1))) = fzero at hy0
        have haij : a.coeff i j = fzero := ha i j (by omega)
        rw [haij, fzero_add] at hy0
        rcases fmul_eq_zero hy0 with hnat | ha0
        · exact absurd hnat (hchar0 (i + 1) (Nat.succ_ne_zero i))
        · exact ha0
  · exact ha i j hdeg

/-- Concrete instantiation for the first Weyl algebra A_1(Q) over Q:
    In EVERY degree d ≥ 1, x^d ∈ Gr(A_1(Q))_d is NOT in the image of η_d : B_under_d → Gr(A_1(Q))_d,
    because every element of B_under_d has coeff d 0 = 0!
    Hence coker(η : B_under → Gr(A_1(Q))) is NOT right bounded! -/
theorem weyl_Q_coker_eta_not_right_bounded (d : Nat) (hd : 1 ≤ d) :
    (∀ a : Weyl Q, inWeylDeg d a → inWeylDeg (d + 1) (weylLeftMulY a) → a.coeff d 0 = fzero) ∧
    (∃ b : Weyl Q, inWeylDeg d b ∧ b.coeff d 0 ≠ fzero) := by
  refine ⟨fun a ha hya => weyl_B_under_contained_in_Ky q_char_zero d a ha hya d 0 hd, ?_⟩
  refine ⟨⟨fun i j => if i = d ∧ j = 0 then fone else fzero,
    ⟨d + 1, fun i j hij => by
      have : ¬ (i = d ∧ j = 0) := by omega
      simp [this]⟩⟩, ?_, ?_⟩
  · intro i j hij
    have : ¬ (i = d ∧ j = 0) := by omega
    simp [this]
  · simp [fone_ne_zero]

end WeylAlgebraRefutation

end SemiGradedRefutation

#print axioms SemiGradedRefutation.refute_Theorem_1_24
#print axioms SemiGradedRefutation.refute_Corollary_1_25_ii
#print axioms SemiGradedRefutation.refute_Theorem_1_24_Q
#print axioms SemiGradedRefutation.refute_Corollary_1_25_ii_Q
#print axioms SemiGradedRefutation.coker_eta_not_right_bounded
#print axioms SemiGradedRefutation.coker_rho_not_right_bounded
#print axioms SemiGradedRefutation.weyl_Q_coker_eta_not_right_bounded



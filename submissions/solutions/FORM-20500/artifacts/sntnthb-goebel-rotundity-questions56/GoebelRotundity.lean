/-!
# Negative Resolution of Kazimierz Goebel's Rotundity Problem (FORM-20500, Questions 5 & 6)

Standalone, zero-import (`Init`-only) Lean 4 formalization resolving Kazimierz Goebel's
1989 open problem (Questions 5 and 6 in T. Bermudez, M. Gonzalez, J. Pello,
"Several Open Problems in Operator Theory", Extracta Mathematicae 28(2), 2013, pp. 149-156):

  Fix `a ∈ (0, 2)` and let `E_a` be the class of all two-dimensional real Banach spaces
  `(E, ‖·‖)` having characteristic of convexity `ε₀(E) = a`.
  - Question 5: Does there exist a space `E_a ∈ E_a` such that `δ_E(ε) ≤ δ_{E_a}(ε)`
    for all `E ∈ E_a` and all `ε ∈ [a, 2)`?
  - Question 6: If the answer to Question 5 is positive, is such a space `E_a` unique?

We prove that the answer to Question 5 is **NO** for every `a ∈ (0, 2)`, which also
resolves Question 6 negatively/vacuously for every `a ∈ (0, 2)`. We also establish the
sharp universal upper bound `δ_E(ε) ≤ (ε - a) / (2 - a)` for all `E ∈ E_a`, `ε ∈ [a, 2]`,
and the exact right-derivative supremum `sup_{E ∈ E_a} δ_E'(a⁺) = 1 / (2 - a)` (partial
progress on Question 4).
-/

namespace GoebelRotundity

/-! ## Section 1: Exact Rationals (`Q`) -/

structure PreQ where
  num : Int
  den : Int
  den_pos : (0 : Int) < den

namespace PreQ

def eqv (a b : PreQ) : Prop := a.num * b.den = b.num * a.den

theorem eqv_refl (a : PreQ) : eqv a a := rfl
theorem eqv_symm {a b : PreQ} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : PreQ} (hab : eqv a b) (hbc : eqv b c) : eqv a c := by
  unfold eqv at *
  have hbp := b.den_pos
  have hb : b.den ≠ 0 := by omega
  have h1 : a.num * c.den * b.den = c.num * a.den * b.den := by
    calc a.num * c.den * b.den
        = (a.num * b.den) * c.den := by ac_rfl
      _ = (b.num * a.den) * c.den := by rw [hab]
      _ = (b.num * c.den) * a.den := by ac_rfl
      _ = (c.num * b.den) * a.den := by rw [hbc]
      _ = c.num * a.den * b.den := by ac_rfl
  exact Int.eq_of_mul_eq_mul_right hb h1

instance setoid : Setoid PreQ where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def ofInt (n : Int) : PreQ := ⟨n, 1, by decide⟩
def add (a b : PreQ) : PreQ := ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def neg (a : PreQ) : PreQ := ⟨-a.num, a.den, a.den_pos⟩
def mul (a b : PreQ) : PreQ := ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩
def inv (a : PreQ) : PreQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ofInt 0

def le (a b : PreQ) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : PreQ) : Prop := a.num * b.den < b.num * a.den

theorem add_resp {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (add a b) (add a' b') := by
  unfold eqv add at *; simp only
  calc (a.num * b.den + b.num * a.den) * (a'.den * b'.den)
      = (a.num * a'.den) * (b.den * b'.den) + (b.num * b'.den) * (a.den * a'.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl
    _ = (a'.num * a.den) * (b.den * b'.den) + (b'.num * b.den) * (a.den * a'.den) := by rw [ha, hb]
    _ = (a'.num * b'.den + b'.num * a'.den) * (a.den * b.den) := by
          rw [Int.add_mul]; congr 1 <;> ac_rfl

theorem neg_resp {a a' : PreQ} (ha : eqv a a') : eqv (neg a) (neg a') := by
  unfold eqv neg at *; simp only [Int.neg_mul]; exact congrArg Neg.neg ha

theorem mul_resp {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    eqv (mul a b) (mul a' b') := by
  unfold eqv mul at *; simp only
  calc a.num * b.num * (a'.den * b'.den)
      = (a.num * a'.den) * (b.num * b'.den) := by ac_rfl
    _ = (a'.num * a.den) * (b'.num * b.den) := by rw [ha, hb]
    _ = a'.num * b'.num * (a.den * b.den) := by ac_rfl

private theorem int_pos_of_mul_pos {x y : Int} (hxy : 0 < x * y) (hy : 0 < y) : 0 < x := by
  apply Classical.byContradiction
  intro hx
  have h1 : (-x) * y ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  rw [Int.neg_mul] at h1
  omega

private theorem int_neg_of_mul_neg {x y : Int} (hxy : x * y < 0) (hy : 0 < y) : x < 0 := by
  apply Classical.byContradiction
  intro hx
  have h1 : x * y ≥ 0 := Int.mul_nonneg (by omega) (by omega)
  omega

theorem inv_resp {a a' : PreQ} (ha : eqv a a') : eqv (inv a) (inv a') := by
  unfold eqv inv at *
  have hda := a.den_pos; have hda' := a'.den_pos
  split
  · next h1 =>
    have h1' : 0 < a'.num := int_pos_of_mul_pos (by rw [← ha]; exact Int.mul_pos h1 hda') hda
    simp only [h1', dite_true]
    rw [Int.mul_comm, ← ha, Int.mul_comm]
  · next h1 =>
    split
    · next h2 =>
      have h1' : ¬ (0 < a'.num) := by
        intro hc
        have : 0 < a.num := int_pos_of_mul_pos (by rw [ha]; exact Int.mul_pos hc hda) hda'
        omega
      have h2' : a'.num < 0 := by
        have hneg : a'.num * a.den < 0 := by
          rw [← ha]
          have : 0 < (-a.num) * a'.den := Int.mul_pos (by omega) hda'
          rw [Int.neg_mul] at this; omega
        exact int_neg_of_mul_neg hneg hda
      simp only [h1', h2', dite_false, dite_true]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_neg]
      rw [Int.mul_comm, ← ha, Int.mul_comm]
    · next h2 =>
      have hz : a.num = 0 := by omega
      have hz' : a'.num = 0 := by
        rw [hz, Int.zero_mul] at ha
        have : a'.num = 0 ∨ a.den = 0 := Int.mul_eq_zero.mp ha.symm
        omega
      simp only [hz', Int.lt_irrefl, dite_false]

theorem le_resp {a a' b b' : PreQ} (ha : eqv a a') (hb : eqv b b') :
    le a b ↔ le a' b' := by
  have aux : ∀ x x' y y' : PreQ, eqv x x' → eqv y y' → le x y → le x' y' := by
    intro x x' y y' hx hy hxy
    unfold eqv le at *
    have h1 := Int.mul_le_mul_of_nonneg_right hxy (Int.le_of_lt (Int.mul_pos x'.den_pos y'.den_pos))
    have e1 : x.num * y.den * (x'.den * y'.den) = (x.num * x'.den) * (y.den * y'.den) := by ac_rfl
    have e2 : y.num * x.den * (x'.den * y'.den) = (y.num * y'.den) * (x.den * x'.den) := by ac_rfl
    rw [e1, e2, hx, hy] at h1
    have e3 : x'.num * x.den * (y.den * y'.den) = (x'.num * y'.den) * (x.den * y.den) := by ac_rfl
    have e4 : y'.num * y.den * (x.den * x'.den) = (y'.num * x'.den) * (x.den * y.den) := by ac_rfl
    rw [e3, e4] at h1
    exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos x.den_pos y.den_pos)
  exact ⟨aux a a' b b' ha hb, aux a' a b' b ha.symm hb.symm⟩

end PreQ

def Q : Type := Quotient PreQ.setoid

namespace Q

def mk (a : PreQ) : Q := Quotient.mk PreQ.setoid a
def ofInt (n : Int) : Q := mk (PreQ.ofInt n)
def ofNat (n : Nat) : Q := ofInt (Int.ofNat n)

instance : OfNat Q n where ofNat := ofNat n
instance : Zero Q where zero := ofInt 0
instance : One Q where one := ofInt 1

def add : Q → Q → Q := Quotient.lift₂ (fun a b => mk (PreQ.add a b)) (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_resp ha hb))
def neg : Q → Q := Quotient.lift (fun a => mk (PreQ.neg a)) (fun _ _ ha => Quotient.sound (PreQ.neg_resp ha))
def mul : Q → Q → Q := Quotient.lift₂ (fun a b => mk (PreQ.mul a b)) (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_resp ha hb))
def inv : Q → Q := Quotient.lift (fun a => mk (PreQ.inv a)) (fun _ _ ha => Quotient.sound (PreQ.inv_resp ha))
def sub (a b : Q) : Q := add a (neg b)
def div (a b : Q) : Q := mul a (inv b)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

def le : Q → Q → Prop := Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => propext (PreQ.le_resp ha hb))
def lt (a b : Q) : Prop := le a b ∧ a ≠ b

instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add; simp only
  rw [Int.add_comm, Int.mul_comm x.den y.den]

theorem add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add; simp only [Int.add_mul]
  have t1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) = x.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
  have t2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) = y.num * z.den * x.den * (x.den * y.den * z.den) := by ac_rfl
  have t3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) = z.num * y.den * x.den * (x.den * y.den * z.den) := by ac_rfl
  omega

theorem zero_add (a : Q) : 0 + a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; simp

theorem add_zero (a : Q) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.neg PreQ.ofInt
  simp [Int.neg_mul]; omega

theorem mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul; simp only; ac_rfl

theorem mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul; simp only; ac_rfl

theorem one_mul (a : Q) : 1 * a = a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.ofInt; simp

theorem mul_one (a : Q) : a * 1 = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.add; simp only
  simp only [Int.add_mul, Int.mul_add]
  have t1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den)) = x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
  have t2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den)) = x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
  omega

theorem right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with
  | _ x =>
    have hx : x.num ≠ 0 := by
      intro h
      apply ha
      apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.ofInt; simp [h]
    apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.mul PreQ.inv PreQ.ofInt
    by_cases h1 : 0 < x.num
    · simp only [h1, dite_true]; ac_rfl
    · have h2 : x.num < 0 := by omega
      simp only [h1, h2, dite_false, dite_true]
      simp [Int.mul_neg, Int.mul_comm]

theorem le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind; exact Int.le_refl _

theorem le_antisymm {a b : Q} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind; induction b using Quotient.ind
  apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv; exact Int.le_antisymm hab hba

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change PreQ.le x z
  unfold PreQ.le at *
  have h1 := Int.mul_le_mul_of_nonneg_right hab (Int.le_of_lt z.den_pos)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (Int.le_of_lt x.den_pos)
  have e1 : x.num * z.den * y.den = x.num * y.den * z.den := by ac_rfl
  have e2 : y.num * x.den * z.den = y.num * z.den * x.den := by ac_rfl
  have e3 : z.num * y.den * x.den = z.num * x.den * y.den := by ac_rfl
  exact Int.le_of_mul_le_mul_right (by omega) y.den_pos

theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind; induction b using Quotient.ind
  exact Int.le_total _ _

theorem add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change PreQ.le (PreQ.add z x) (PreQ.add z y)
  unfold PreQ.le PreQ.add at *; simp only [Int.add_mul]
  have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos))
  have e1 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
  have e2 : x.num * z.den * (z.den * y.den) = x.num * y.den * (z.den * z.den) := by ac_rfl
  have e3 : y.num * z.den * (z.den * x.den) = y.num * x.den * (z.den * z.den) := by ac_rfl
  omega

theorem mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change PreQ.le (PreQ.ofInt 0) (PreQ.mul x y)
  have ha' : PreQ.le (PreQ.ofInt 0) x := ha
  have hb' : PreQ.le (PreQ.ofInt 0) y := hb
  unfold PreQ.le PreQ.ofInt PreQ.mul at *; simp only [Int.zero_mul, Int.mul_one] at *
  exact Int.mul_nonneg ha' hb'

theorem zero_lt_one : (0 : Q) < 1 := by
  refine ⟨?_, ?_⟩
  · change PreQ.le (PreQ.ofInt 0) (PreQ.ofInt 1); unfold PreQ.le PreQ.ofInt; decide
  · intro h
    have h1 : PreQ.eqv (PreQ.ofInt 0) (PreQ.ofInt 1) := Quotient.exact h
    unfold PreQ.eqv PreQ.ofInt at h1; simp at h1

theorem sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl
theorem neg_add_cancel (a : Q) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_self (a : Q) : a - a = 0 := add_neg_cancel a
theorem neg_neg (a : Q) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a
theorem neg_zero : -(0 : Q) = 0 := by
  calc -(0 : Q) = 0 + -(0 : Q) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0
theorem neg_add (a b : Q) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
            rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _
theorem mul_zero (a : Q) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← left_distrib, add_zero]
  calc a * 0 = a * 0 + 0 := (add_zero _).symm
    _ = a * 0 + (a * 0 + -(a * 0)) := by rw [add_neg_cancel]
    _ = (a * 0 + a * 0) + -(a * 0) := (add_assoc _ _ _).symm
    _ = a * 0 + -(a * 0) := by rw [h]
    _ = 0 := add_neg_cancel _
theorem zero_mul (a : Q) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _
theorem neg_mul (a b : Q) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]
theorem add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c
theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by
    rw [add_comm (-a), add_assoc, neg_add_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rw [e1, e2] at h1; exact h1
theorem sub_nonneg_of_le {a b : Q} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a); rw [add_neg_cancel] at h1; exact h1
theorem le_of_sub_nonneg {a b : Q} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
theorem not_lt_of_le {a b : Q} (h : b ≤ a) : ¬ (a < b) := by
  intro ⟨h1, h2⟩; exact h2 (le_antisymm h1 h)
theorem le_of_not_lt {a b : Q} (h : ¬ (a < b)) : b ≤ a := by
  rcases le_total a b with h1 | h2
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · exact False.elim (h ⟨h1, heq⟩)
  · exact h2
theorem lt_of_not_le {a b : Q} (h : ¬ (b ≤ a)) : a < b := by
  rcases le_total a b with h1 | h2
  · refine ⟨h1, ?_⟩; intro heq; rw [heq] at h; exact h (le_refl b)
  · exact False.elim (h h2)
theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1
theorem lt_irrefl (a : Q) : ¬ (a < a) := fun h => h.2 rfl
theorem lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro heq; rw [heq] at h1; exact h2.2 (le_antisymm h2.1 h1)
theorem lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro heq; rw [← heq] at h2; exact h1.2 (le_antisymm h1.1 h2)
theorem lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1
theorem add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, ?_⟩
  intro heq; apply h.2
  calc a = -c + (c + a) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -c + (c + b) := by rw [heq]
    _ = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c
theorem add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)
theorem sub_pos_of_lt {a b : Q} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right h (-a); rw [add_neg_cancel] at h1; exact h1
theorem lt_of_sub_pos {a b : Q} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_right h a
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
theorem mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg_of_le h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact le_of_sub_nonneg h1
theorem mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc
theorem mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : (1 : Q) = 0 := by
    calc (1 : Q) = (a * inv a) * (b * inv b) := by rw [mul_inv_cancel ha0, mul_inv_cancel hb0, mul_one]
      _ = (a * b) * (inv a * inv b) := by
          rw [mul_assoc, ← mul_assoc (inv a), mul_comm (inv a) b, mul_assoc b, ← mul_assoc]
      _ = 0 * (inv a * inv b) := by rw [← heq]
      _ = 0 := zero_mul _
  exact zero_lt_one.2 h1.symm
theorem mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos hc (sub_pos_of_lt h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact lt_of_sub_pos h1
theorem mul_lt_mul_of_pos_right {a b c : Q} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc
theorem inv_pos {a : Q} (ha : 0 < a) : 0 < inv a := by
  apply lt_of_not_le
  intro h
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
  rw [mul_inv_cancel (fun e => ha.2 e.symm), mul_zero] at h1
  exact not_lt_of_le h1 zero_lt_one

open Classical in
noncomputable def abs (a : Q) : Q := if 0 ≤ a then a else -a
open Classical in
noncomputable def max (a b : Q) : Q := if a ≤ b then b else a

theorem abs_nonneg (a : Q) : 0 ≤ abs a := by
  unfold abs; split
  · assumption
  · next h => exact le_of_lt (by have := lt_of_not_le h; have := add_lt_add_right this (-a); rw [zero_add, add_neg_cancel] at this; exact this)

theorem le_abs_self (a : Q) : a ≤ abs a := by
  unfold abs; split
  · exact le_refl a
  · next h =>
    have hlt := lt_of_not_le h
    exact le_trans hlt.1 (le_of_lt (by have := add_lt_add_right hlt (-a); rw [zero_add, add_neg_cancel] at this; exact this))

theorem neg_le_abs (a : Q) : -a ≤ abs a := by
  unfold abs; split
  · next h =>
    have h1 : -a ≤ 0 := by have := neg_le_neg h; rw [neg_zero] at this; exact this
    exact le_trans h1 h
  · exact le_refl (-a)

theorem abs_le {a b : Q} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs a) h)
    rw [neg_neg] at h1; exact h1
  · intro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have h3 := neg_le_neg h1; rw [neg_neg] at h3; exact h3

theorem abs_lt {a b : Q} : abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, lt_of_le_of_lt (le_abs_self a) h⟩
    have h1 := lt_of_le_of_lt (neg_le_abs a) h
    have h2 := add_lt_add_right (add_lt_add_left h1 (-b)) a
    have e1 : -b + -a + a = -b := by rw [add_assoc, neg_add_cancel, add_zero]
    have e2 : -b + b + a = a := by rw [neg_add_cancel, zero_add]
    rw [e1, e2] at h2; exact h2
  · intro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have h3 := add_lt_add_right (add_lt_add_left h1 b) (-a)
      have e1 : b + -b + -a = -a := by rw [add_neg_cancel, zero_add]
      have e2 : b + a + -a = b := by rw [add_assoc, add_neg_cancel, add_zero]
      rw [e1, e2] at h3; exact h3

theorem abs_neg (a : Q) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le]; exact ⟨neg_le_neg (le_abs_self a), neg_le_abs a⟩
  · rw [abs_le]; have h := neg_le_abs (-a); rw [neg_neg] at h
    exact ⟨neg_le_neg (le_abs_self (-a)) |> fun t => by rw [neg_neg] at t; exact t, h⟩

theorem abs_sub_comm (a b : Q) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [← h, abs_neg]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  have ha : -abs a ≤ a := by have := neg_le_neg (neg_le_abs a); rw [neg_neg] at this; exact this
  have hb : -abs b ≤ b := by have := neg_le_neg (neg_le_abs b); rw [neg_neg] at this; exact this
  exact add_le_add ha hb

theorem abs_sub_triangle (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _

theorem abs_of_nonneg {a : Q} (ha : 0 ≤ a) : abs a = a := by unfold abs; simp [ha]
theorem abs_of_nonpos {a : Q} (ha : a ≤ 0) : abs a = -a := by
  unfold abs; split
  · next h => have h0 : a = 0 := le_antisymm ha h; rw [h0, neg_zero]
  · rfl

theorem abs_mul (a b : Q) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hnb : b ≤ 0 := le_of_lt (lt_of_not_le hb)
    have hnb' : 0 ≤ -b := by have := neg_le_neg hnb; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg ha hnb'); rw [mul_neg, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonneg ha, abs_of_nonpos hnb, abs_of_nonpos hab, mul_neg]
  · have hna : a ≤ 0 := le_of_lt (lt_of_not_le ha)
    have hna' : 0 ≤ -a := by have := neg_le_neg hna; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by
      have := neg_le_neg (mul_nonneg hna' hb); rw [neg_mul, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonpos hna, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hna : a ≤ 0 := le_of_lt (lt_of_not_le ha)
    have hnb : b ≤ 0 := le_of_lt (lt_of_not_le hb)
    have hna' : 0 ≤ -a := by have := neg_le_neg hna; rw [neg_zero] at this; exact this
    have hnb' : 0 ≤ -b := by have := neg_le_neg hnb; rw [neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by
      have := mul_nonneg hna' hnb'; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [abs_of_nonpos hna, abs_of_nonpos hnb, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]

theorem le_max_left (a b : Q) : a ≤ max a b := by
  unfold max; split; assumption; exact le_refl a
theorem le_max_right (a b : Q) : b ≤ max a b := by
  unfold max; split; exact le_refl b; next h => exact le_of_lt (lt_of_not_le h)
theorem max_le {a b c : Q} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by
  unfold max; split; exact h2; exact h1

theorem zero_lt_two : (0 : Q) < 2 := by
  have h1 : (0 : Q) + 0 < 1 + 1 := add_lt_add zero_lt_one zero_lt_one
  rw [add_zero] at h1
  have e2 : (1 : Q) + 1 = 2 := by
    apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; decide
  rw [e2] at h1; exact h1

theorem half_pos {a : Q} (ha : 0 < a) : 0 < a / 2 :=
  mul_pos ha (inv_pos zero_lt_two)

theorem half_add_half (a : Q) : a / 2 + a / 2 = a := by
  have e2 : (2 : Q) = 1 + 1 := by
    apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; decide
  have h20 : (2 : Q) ≠ 0 := fun h => zero_lt_two.2 h.symm
  calc a / 2 + a / 2 = a * inv 2 + a * inv 2 := rfl
    _ = a * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = a * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = a * (2 * inv 2) := by rw [← e2]
    _ = a * 1 := by rw [mul_inv_cancel h20]
    _ = a := mul_one a

theorem exists_nat_gt (q : Q) : ∃ n : Nat, q < ofNat n := by
  induction q using Quotient.ind with | _ x =>
  refine ⟨x.num.natAbs + 1, ?_⟩
  have hden := x.den_pos
  have hlt : x.num * 1 < Int.ofNat (x.num.natAbs + 1) * x.den := by
    have h1 : x.num < Int.ofNat (x.num.natAbs + 1) := by
      cases hx : x.num with
      | ofNat m => simp; omega
      | negSucc m => simp; omega
    have hnn : (0 : Int) ≤ Int.ofNat (x.num.natAbs + 1) := Int.natCast_nonneg _
    have h2 : Int.ofNat (x.num.natAbs + 1) ≤ Int.ofNat (x.num.natAbs + 1) * x.den := by
      have : (1 : Int) ≤ x.den := by omega
      have := Int.mul_le_mul_of_nonneg_left this hnn
      rw [Int.mul_one] at this; exact this
    omega
  refine ⟨?_, ?_⟩
  · change PreQ.le x (PreQ.ofInt (Int.ofNat (x.num.natAbs + 1)))
    unfold PreQ.le PreQ.ofInt; dsimp only; omega
  · intro h
    have h1 : PreQ.eqv x (PreQ.ofInt (Int.ofNat (x.num.natAbs + 1))) := Quotient.exact h
    unfold PreQ.eqv PreQ.ofInt at h1; dsimp only at h1; omega

def pow2 : Nat → Q
  | 0 => 1
  | n + 1 => 2 * pow2 n

theorem pow2_pos (n : Nat) : 0 < pow2 n := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact mul_pos zero_lt_two ih

theorem one_le_pow2 (n : Nat) : (1 : Q) ≤ pow2 n := by
  induction n with
  | zero => exact le_refl 1
  | succ m ihm =>
    unfold pow2
    have h2 : (1 : Q) ≤ 2 := by
      change PreQ.le (PreQ.ofInt 1) (PreQ.ofInt 2); unfold PreQ.le PreQ.ofInt; decide
    calc (1 : Q) = 1 * 1 := (one_mul 1).symm
      _ ≤ 2 * pow2 m := le_trans (mul_le_mul_of_nonneg_right h2 zero_lt_one.1) (mul_le_mul_of_nonneg_left ihm zero_lt_two.1)

theorem ofNat_le_pow2 (n : Nat) : ofNat n ≤ pow2 n := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih =>
    have e1 : ofNat (k + 1) = ofNat k + 1 := by
      apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; simp
    have e2 : pow2 (k + 1) = pow2 k + pow2 k := by
      change 2 * pow2 k = pow2 k + pow2 k
      have h2 : (2 : Q) = 1 + 1 := by
        apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; decide
      rw [h2, right_distrib, one_mul]
    rw [e1, e2]
    exact add_le_add ih (one_le_pow2 k)

theorem exists_inv_pow2_lt {eps : Q} (heps : 0 < eps) : ∃ n : Nat, inv (pow2 n) < eps := by
  rcases exists_nat_gt (inv eps) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have h1 : inv eps < pow2 n := lt_of_lt_of_le hn (ofNat_le_pow2 n)
  have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left h1 heps) (inv_pos (pow2_pos n))
  rw [mul_inv_cancel (fun e => heps.2 e.symm), one_mul, mul_assoc, mul_inv_cancel (fun e => (pow2_pos n).2 e.symm), mul_one] at h2
  exact h2

instance : Trans (α := Q) LE.le LE.le LE.le := ⟨fun h1 h2 => Q.le_trans h1 h2⟩
instance : Trans (α := Q) LE.le LT.lt LT.lt := ⟨fun h1 h2 => Q.lt_of_le_of_lt h1 h2⟩
instance : Trans (α := Q) LT.lt LE.le LT.lt := ⟨fun h1 h2 => Q.lt_of_lt_of_le h1 h2⟩
instance : Trans (α := Q) LT.lt LT.lt LT.lt := ⟨fun h1 h2 => Q.lt_trans h1 h2⟩

end Q

/-! ## Section 2: Complete Ordered Field `R` (Cauchy Reals) -/

structure CSeq where
  seq : Nat → Q
  cauchy : ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (seq m - seq n) < eps

namespace CSeq

def eqv (f g : CSeq) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f.seq n - g.seq n) < eps

theorem eqv_refl (f : CSeq) : eqv f f := by
  intro eps heps; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem eqv_symm {f g : CSeq} (h : eqv f g) : eqv g f := by
  intro eps heps
  rcases h eps heps with ⟨N, hN⟩
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem eqv_trans {f g h : CSeq} (hfg : eqv f g) (hgh : eqv g h) : eqv f h := by
  intro eps heps
  rcases hfg (eps / 2) (Q.half_pos heps) with ⟨N1, hN1⟩
  rcases hgh (eps / 2) (Q.half_pos heps) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have h3 := Q.add_lt_add h1 h2
  rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_sub_triangle _ _ _) h3

instance setoid : Setoid CSeq where
  r := eqv
  iseqv := ⟨eqv_refl, eqv_symm, eqv_trans⟩

def const (q : Q) : CSeq where
  seq := fun _ => q
  cauchy := fun eps heps => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps⟩

noncomputable def maxPrefix (f : Nat → Q) : Nat → Q
  | 0 => Q.abs (f 0)
  | n + 1 => Q.max (maxPrefix f n) (Q.abs (f (n + 1)))

theorem le_maxPrefix (f : Nat → Q) : ∀ k n : Nat, k ≤ n → Q.abs (f k) ≤ maxPrefix f n := by
  intro k n
  induction n with
  | zero => intro hk; have h0 : k = 0 := by omega
            rw [h0]; exact Q.le_refl _
  | succ m ih =>
    intro hk
    by_cases hkm : k ≤ m
    · exact Q.le_trans (ih hkm) (Q.le_max_left _ _)
    · have : k = m + 1 := by omega
      subst this; exact Q.le_max_right _ _

theorem bounded (f : CSeq) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (f.seq n) ≤ B := by
  rcases f.cauchy 1 Q.zero_lt_one with ⟨N, hN⟩
  refine ⟨Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1) + 1, ?_, ?_⟩
  · have h0 : (0 : Q) ≤ Q.abs (f.seq N) + 1 := Q.add_le_add (Q.abs_nonneg _) Q.zero_lt_one.1
    have h1 : (0 : Q) ≤ Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1) := Q.le_trans h0 (Q.le_max_right _ _)
    exact Q.lt_of_le_of_lt h1 (by have := Q.add_lt_add_left Q.zero_lt_one (Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1)); rw [Q.add_zero] at this; exact this)
  · intro n
    have hle1 : Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1) ≤
                Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1) + 1 :=
      Q.le_of_lt (by have := Q.add_lt_add_left Q.zero_lt_one (Q.max (maxPrefix f.seq N) (Q.abs (f.seq N) + 1)); rw [Q.add_zero] at this; exact this)
    by_cases hn : n ≤ N
    · exact Q.le_trans (Q.le_trans (le_maxPrefix f.seq n N hn) (Q.le_max_left _ _)) hle1
    · have hNle : N ≤ n := by omega
      have hdiff := Q.le_of_lt (hN n N hNle (Nat.le_refl N))
      have htri : Q.abs (f.seq n) ≤ Q.abs (f.seq N) + 1 := by
        have h := Q.abs_add_le (f.seq n - f.seq N) (f.seq N)
        have heq : (f.seq n - f.seq N) + f.seq N = f.seq n := by
          rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        rw [heq] at h
        rw [Q.add_comm (Q.abs (f.seq N)) 1]
        exact Q.le_trans h (Q.add_le_add_right hdiff (Q.abs (f.seq N)))
      exact Q.le_trans (Q.le_trans htri (Q.le_max_right _ _)) hle1

def add (f g : CSeq) : CSeq where
  seq := fun n => f.seq n + g.seq n
  cauchy := by
    intro eps heps
    rcases f.cauchy (eps / 2) (Q.half_pos heps) with ⟨N1, hN1⟩
    rcases g.cauchy (eps / 2) (Q.half_pos heps) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : (f.seq m + g.seq m) - (f.seq n + g.seq n) = (f.seq m - f.seq n) + (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.neg_add]
      rw [Q.add_assoc, ← Q.add_assoc (g.seq m), Q.add_comm (g.seq m) (-f.seq n), Q.add_assoc (-f.seq n), ← Q.add_assoc]
    rw [heq]
    have h3 := Q.add_lt_add h1 h2
    rw [Q.half_add_half] at h3
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

def neg (f : CSeq) : CSeq where
  seq := fun n => -f.seq n
  cauchy := by
    intro eps heps
    rcases f.cauchy eps heps with ⟨N, hN⟩
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : -f.seq m - -f.seq n = -(f.seq m - f.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def mul (f g : CSeq) : CSeq where
  seq := fun n => f.seq n * g.seq n
  cauchy := by
    intro eps heps
    rcases bounded f with ⟨Bf, hBf, hfB⟩
    rcases bounded g with ⟨Bg, hBg, hgB⟩
    have h1 : 0 < (eps / 2) * Q.inv Bg := Q.mul_pos (Q.half_pos heps) (Q.inv_pos hBg)
    have h2 : 0 < (eps / 2) * Q.inv Bf := Q.mul_pos (Q.half_pos heps) (Q.inv_pos hBf)
    rcases f.cauchy ((eps / 2) * Q.inv Bg) h1 with ⟨N1, hN1⟩
    rcases g.cauchy ((eps / 2) * Q.inv Bf) h2 with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hf := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have hg := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : f.seq m * g.seq m - f.seq n * g.seq n =
               (f.seq m - f.seq n) * g.seq m + f.seq n * (g.seq m - g.seq n) := by
      simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
      rw [Q.add_assoc, ← Q.add_assoc (-(f.seq n * g.seq m)), Q.neg_add_cancel, Q.zero_add]
    rw [heq]
    have t1 : Q.abs ((f.seq m - f.seq n) * g.seq m) < eps / 2 := by
      rw [Q.abs_mul]
      have ha := Q.mul_le_mul_of_nonneg_left (hgB m) (Q.abs_nonneg (f.seq m - f.seq n))
      have hb := Q.mul_lt_mul_of_pos_right hf hBg
      rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel (fun e => hBg.2 e.symm), Q.mul_one] at hb
      exact Q.lt_of_le_of_lt ha hb
    have t2 : Q.abs (f.seq n * (g.seq m - g.seq n)) < eps / 2 := by
      rw [Q.abs_mul]
      have ha := Q.mul_le_mul_of_nonneg_right (hfB n) (Q.abs_nonneg (g.seq m - g.seq n))
      have hb := Q.mul_lt_mul_of_pos_left hg hBf
      rw [Q.mul_comm (eps / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hBf.2 e.symm), Q.one_mul] at hb
      exact Q.lt_of_le_of_lt ha hb
    have h3 := Q.add_lt_add t1 t2
    rw [Q.half_add_half] at h3
    exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

theorem not_eqv_zero_imp_pos_bound {f : CSeq} (h : ¬ eqv f (const 0)) :
    ∃ c : Q, 0 < c ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → c ≤ Q.abs (f.seq n) := by
  have h1 : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (f.seq n - 0) < eps) := by
    apply Classical.byContradiction
    intro hc; apply h
    intro eps heps
    apply Classical.byContradiction
    intro hN
    apply hc
    refine ⟨eps, heps, fun N => ?_⟩
    apply Classical.byContradiction
    intro hn
    apply hN; refine ⟨N, fun n hle => ?_⟩
    apply Classical.byContradiction
    intro hlt; exact hn ⟨n, hle, hlt⟩
  rcases h1 with ⟨eps, heps, hinf⟩
  rcases f.cauchy (eps / 2) (Q.half_pos heps) with ⟨N0, hN0⟩
  rcases hinf N0 with ⟨n0, hn0, hge⟩
  have hge' : eps ≤ Q.abs (f.seq n0) := by
    have := Q.le_of_not_lt hge
    rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero] at this
    exact this
  refine ⟨eps / 2, Q.half_pos heps, N0, fun n hn => ?_⟩
  have hd := Q.le_of_lt (hN0 n0 n hn0 hn)
  have htri : Q.abs (f.seq n0) ≤ Q.abs (f.seq n0 - f.seq n) + Q.abs (f.seq n) := by
    have h := Q.abs_add_le (f.seq n0 - f.seq n) (f.seq n)
    have heq : (f.seq n0 - f.seq n) + f.seq n = f.seq n0 := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
    rw [heq] at h; exact h
  have hsum : eps / 2 + eps / 2 ≤ eps / 2 + Q.abs (f.seq n) := by
    rw [Q.half_add_half]
    exact Q.le_trans hge' (Q.le_trans htri (Q.add_le_add_right hd _))
  have hres := Q.add_le_add_left hsum (-(eps / 2))
  rw [← Q.add_assoc, Q.neg_add_cancel, Q.zero_add, ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add] at hres
  exact hres

open Classical in
noncomputable def inv (f : CSeq) : CSeq :=
  if h : eqv f (const 0) then const 0
  else
    { seq := fun n => Q.inv (f.seq n)
      cauchy := by
        rcases not_eqv_zero_imp_pos_bound h with ⟨c, hc, N1, hN1⟩
        intro eps heps
        have heps' : 0 < eps * (c * c) := Q.mul_pos heps (Q.mul_pos hc hc)
        rcases f.cauchy (eps * (c * c)) heps' with ⟨N2, hN2⟩
        refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
        have hm1 : c ≤ Q.abs (f.seq m) := hN1 m (Nat.le_trans (Nat.le_max_left _ _) hm)
        have hn1 : c ≤ Q.abs (f.seq n) := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hfm0 : f.seq m ≠ 0 := by
          intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hm1; exact Q.not_lt_of_le hm1 hc
        have hfn0 : f.seq n ≠ 0 := by
          intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hn1; exact Q.not_lt_of_le hn1 hc
        have hdiff := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        have heq : Q.inv (f.seq m) - Q.inv (f.seq n) = (f.seq n - f.seq m) * (Q.inv (f.seq m) * Q.inv (f.seq n)) := by
          rw [Q.sub_eq_add_neg (f.seq n), Q.right_distrib, Q.neg_mul]
          have t1 : f.seq n * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq m) := by
            rw [Q.mul_comm (Q.inv (f.seq m)), ← Q.mul_assoc, Q.mul_inv_cancel hfn0, Q.one_mul]
          have t2 : f.seq m * (Q.inv (f.seq m) * Q.inv (f.seq n)) = Q.inv (f.seq n) := by
            rw [← Q.mul_assoc, Q.mul_inv_cancel hfm0, Q.one_mul]
          rw [t1, t2, ← Q.sub_eq_add_neg]
        rw [heq, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
        have habs_inv : ∀ x : Q, x ≠ 0 → Q.abs (Q.inv x) = Q.inv (Q.abs x) := by
          intro x hx
          have hax : Q.abs x ≠ 0 := by
            intro h0
            have hle := Q.abs_le.mp (by rw [h0]; exact Q.le_refl 0)
            rw [Q.neg_zero] at hle
            exact hx (Q.le_antisymm hle.2 hle.1)
          have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
            rw [← Q.abs_mul, Q.mul_inv_cancel hx, Q.abs_of_nonneg Q.zero_lt_one.1]
          calc Q.abs (Q.inv x) = 1 * Q.abs (Q.inv x) := (Q.one_mul _).symm
            _ = (Q.inv (Q.abs x) * Q.abs x) * Q.abs (Q.inv x) := by rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel hax]
            _ = Q.inv (Q.abs x) * (Q.abs x * Q.abs (Q.inv x)) := Q.mul_assoc _ _ _
            _ = Q.inv (Q.abs x) * 1 := by rw [h1]
            _ = Q.inv (Q.abs x) := Q.mul_one _
        rw [habs_inv _ hfm0, habs_inv _ hfn0]
        have hinv_le : ∀ {x y : Q}, 0 < x → x ≤ y → Q.inv y ≤ Q.inv x := by
          intro x y hx hxy
          have hy : 0 < y := Q.lt_of_lt_of_le hx hxy
          have h1 := Q.mul_le_mul_of_nonneg_left hxy (Q.inv_pos hx).1
          have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hy).1
          rw [Q.mul_comm (Q.inv x) x, Q.mul_inv_cancel (fun e => hx.2 e.symm), Q.one_mul,
              Q.mul_assoc, Q.mul_inv_cancel (fun e => hy.2 e.symm), Q.mul_one] at h2
          exact h2
        have hm2 := hinv_le hc hm1
        have hn2 := hinv_le hc hn1
        have hprod : Q.inv (Q.abs (f.seq m)) * Q.inv (Q.abs (f.seq n)) ≤ Q.inv c * Q.inv c :=
          Q.le_trans (Q.mul_le_mul_of_nonneg_right hm2 (Q.inv_pos (Q.lt_of_lt_of_le hc hn1)).1)
                     (Q.mul_le_mul_of_nonneg_left hn2 (Q.inv_pos hc).1)
        have hstep1 := Q.mul_le_mul_of_nonneg_left hprod (Q.abs_nonneg (f.seq m - f.seq n))
        have hstep2 := Q.mul_lt_mul_of_pos_right hdiff (Q.mul_pos (Q.inv_pos hc) (Q.inv_pos hc))
        have hcancel : eps * (c * c) * (Q.inv c * Q.inv c) = eps := by
          have hc0 : c ≠ 0 := fun e => hc.2 e.symm
          calc eps * (c * c) * (Q.inv c * Q.inv c)
              = eps * ((c * c) * (Q.inv c * Q.inv c)) := Q.mul_assoc _ _ _
            _ = eps * ((c * Q.inv c) * (c * Q.inv c)) := by
                congr 1
                rw [Q.mul_assoc c c, ← Q.mul_assoc c (Q.inv c), Q.mul_comm c (Q.inv c),
                    Q.mul_assoc (Q.inv c), ← Q.mul_assoc c, Q.mul_comm (Q.inv c) c]
            _ = eps * (1 * 1) := by rw [Q.mul_inv_cancel hc0]
            _ = eps := by rw [Q.mul_one, Q.mul_one]
        rw [hcancel] at hstep2
        exact Q.lt_of_le_of_lt hstep1 hstep2 }

theorem add_resp {f f' g g' : CSeq} (hf : eqv f f') (hg : eqv g g') :
    eqv (add f g) (add f' g') := by
  intro eps heps
  rcases hf (eps / 2) (Q.half_pos heps) with ⟨N1, hN1⟩
  rcases hg (eps / 2) (Q.half_pos heps) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have heq : (f.seq n + g.seq n) - (f'.seq n + g'.seq n) = (f.seq n - f'.seq n) + (g.seq n - g'.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add]
    rw [Q.add_assoc, ← Q.add_assoc (g.seq n), Q.add_comm (g.seq n) (-f'.seq n), Q.add_assoc (-f'.seq n), ← Q.add_assoc]
  change Q.abs ((f.seq n + g.seq n) - (f'.seq n + g'.seq n)) < eps
  rw [heq]
  have h3 := Q.add_lt_add h1 h2; rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

theorem neg_resp {f f' : CSeq} (hf : eqv f f') : eqv (neg f) (neg f') := by
  intro eps heps
  rcases hf eps heps with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (-f.seq n - -f'.seq n) < eps
  have heq : -f.seq n - -f'.seq n = -(f.seq n - f'.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
  rw [heq, Q.abs_neg]; exact hN n hn

theorem mul_resp {f f' g g' : CSeq} (hf : eqv f f') (hg : eqv g g') :
    eqv (mul f g) (mul f' g') := by
  intro eps heps
  rcases bounded g with ⟨Bg, hBg, hgB⟩
  rcases bounded f' with ⟨Bf', hBf', hf'B⟩
  rcases hf ((eps / 2) * Q.inv Bg) (Q.mul_pos (Q.half_pos heps) (Q.inv_pos hBg)) with ⟨N1, hN1⟩
  rcases hg ((eps / 2) * Q.inv Bf') (Q.mul_pos (Q.half_pos heps) (Q.inv_pos hBf')) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change Q.abs (f.seq n * g.seq n - f'.seq n * g'.seq n) < eps
  have heq : f.seq n * g.seq n - f'.seq n * g'.seq n =
             (f.seq n - f'.seq n) * g.seq n + f'.seq n * (g.seq n - g'.seq n) := by
    simp only [Q.sub_eq_add_neg, Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg]
    rw [Q.add_assoc, ← Q.add_assoc (-(f'.seq n * g.seq n)), Q.neg_add_cancel, Q.zero_add]
  rw [heq]
  have t1 : Q.abs ((f.seq n - f'.seq n) * g.seq n) < eps / 2 := by
    rw [Q.abs_mul]
    have ha := Q.mul_le_mul_of_nonneg_left (hgB n) (Q.abs_nonneg (f.seq n - f'.seq n))
    have hb := Q.mul_lt_mul_of_pos_right h1 hBg
    rw [Q.mul_assoc, Q.mul_comm (Q.inv Bg) Bg, Q.mul_inv_cancel (fun e => hBg.2 e.symm), Q.mul_one] at hb
    exact Q.lt_of_le_of_lt ha hb
  have t2 : Q.abs (f'.seq n * (g.seq n - g'.seq n)) < eps / 2 := by
    rw [Q.abs_mul]
    have ha := Q.mul_le_mul_of_nonneg_right (hf'B n) (Q.abs_nonneg (g.seq n - g'.seq n))
    have hb := Q.mul_lt_mul_of_pos_left h2 hBf'
    rw [Q.mul_comm (eps / 2), ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hBf'.2 e.symm), Q.one_mul] at hb
    exact Q.lt_of_le_of_lt ha hb
  have h3 := Q.add_lt_add t1 t2; rw [Q.half_add_half] at h3
  exact Q.lt_of_le_of_lt (Q.abs_add_le _ _) h3

theorem inv_resp {f g : CSeq} (hfg : eqv f g) : eqv (inv f) (inv g) := by
  by_cases hf : eqv f (const 0)
  · have hg : eqv g (const 0) := eqv_trans (eqv_symm hfg) hf
    unfold inv; simp [hf, hg]; exact eqv_refl _
  · have hg : ¬ eqv g (const 0) := fun h => hf (eqv_trans hfg h)
    unfold inv; simp only [hf, hg, dite_false]
    rcases not_eqv_zero_imp_pos_bound hf with ⟨cf, hcf, Nf, hNf⟩
    rcases not_eqv_zero_imp_pos_bound hg with ⟨cg, hcg, Ng, hNg⟩
    intro eps heps
    rcases hfg (eps * (cf * cg)) (Q.mul_pos heps (Q.mul_pos hcf hcg)) with ⟨N3, hN3⟩
    refine ⟨Nat.max (Nat.max Nf Ng) N3, fun n hn => ?_⟩
    have hfn : cf ≤ Q.abs (f.seq n) := hNf n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn)
    have hgn : cg ≤ Q.abs (g.seq n) := hNg n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn)
    have hd := hN3 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have hfn0 : f.seq n ≠ 0 := by intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hfn; exact Q.not_lt_of_le hfn hcf
    have hgn0 : g.seq n ≠ 0 := by intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hgn; exact Q.not_lt_of_le hgn hcg
    change Q.abs (Q.inv (f.seq n) - Q.inv (g.seq n)) < eps
    have heq : Q.inv (f.seq n) - Q.inv (g.seq n) = (g.seq n - f.seq n) * (Q.inv (f.seq n) * Q.inv (g.seq n)) := by
      rw [Q.sub_eq_add_neg (g.seq n), Q.right_distrib, Q.neg_mul]
      have t1 : g.seq n * (Q.inv (f.seq n) * Q.inv (g.seq n)) = Q.inv (f.seq n) := by
        rw [Q.mul_comm (Q.inv (f.seq n)), ← Q.mul_assoc, Q.mul_inv_cancel hgn0, Q.one_mul]
      have t2 : f.seq n * (Q.inv (f.seq n) * Q.inv (g.seq n)) = Q.inv (g.seq n) := by
        rw [← Q.mul_assoc, Q.mul_inv_cancel hfn0, Q.one_mul]
      rw [t1, t2, ← Q.sub_eq_add_neg]
    rw [heq, Q.abs_mul, Q.abs_mul, Q.abs_sub_comm]
    have habs_inv : ∀ x : Q, x ≠ 0 → Q.abs (Q.inv x) = Q.inv (Q.abs x) := by
      intro x hx
      have hax : Q.abs x ≠ 0 := by
        intro h0
        have hle := Q.abs_le.mp (by rw [h0]; exact Q.le_refl 0)
        rw [Q.neg_zero] at hle; exact hx (Q.le_antisymm hle.2 hle.1)
      have h1 : Q.abs x * Q.abs (Q.inv x) = 1 := by
        rw [← Q.abs_mul, Q.mul_inv_cancel hx, Q.abs_of_nonneg Q.zero_lt_one.1]
      calc Q.abs (Q.inv x) = 1 * Q.abs (Q.inv x) := (Q.one_mul _).symm
        _ = (Q.inv (Q.abs x) * Q.abs x) * Q.abs (Q.inv x) := by rw [Q.mul_comm (Q.inv _), Q.mul_inv_cancel hax]
        _ = Q.inv (Q.abs x) * (Q.abs x * Q.abs (Q.inv x)) := Q.mul_assoc _ _ _
        _ = Q.inv (Q.abs x) := by rw [h1, Q.mul_one]
    rw [habs_inv _ hfn0, habs_inv _ hgn0]
    have hinv_le : ∀ {x y : Q}, 0 < x → x ≤ y → Q.inv y ≤ Q.inv x := by
      intro x y hx hxy
      have hy : 0 < y := Q.lt_of_lt_of_le hx hxy
      have h1 := Q.mul_le_mul_of_nonneg_left hxy (Q.inv_pos hx).1
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos hy).1
      rw [Q.mul_comm (Q.inv x) x, Q.mul_inv_cancel (fun e => hx.2 e.symm), Q.one_mul,
          Q.mul_assoc, Q.mul_inv_cancel (fun e => hy.2 e.symm), Q.mul_one] at h2
      exact h2
    have hprod : Q.inv (Q.abs (f.seq n)) * Q.inv (Q.abs (g.seq n)) ≤ Q.inv cf * Q.inv cg :=
      Q.le_trans (Q.mul_le_mul_of_nonneg_right (hinv_le hcf hfn) (Q.inv_pos (Q.lt_of_lt_of_le hcg hgn)).1)
                 (Q.mul_le_mul_of_nonneg_left (hinv_le hcg hgn) (Q.inv_pos hcf).1)
    have hstep1 := Q.mul_le_mul_of_nonneg_left hprod (Q.abs_nonneg (f.seq n - g.seq n))
    have hstep2 := Q.mul_lt_mul_of_pos_right hd (Q.mul_pos (Q.inv_pos hcf) (Q.inv_pos hcg))
    have hcancel : eps * (cf * cg) * (Q.inv cf * Q.inv cg) = eps := by
      have hcf0 : cf ≠ 0 := fun e => hcf.2 e.symm
      have hcg0 : cg ≠ 0 := fun e => hcg.2 e.symm
      calc eps * (cf * cg) * (Q.inv cf * Q.inv cg)
          = eps * ((cf * Q.inv cf) * (cg * Q.inv cg)) := by
              rw [Q.mul_assoc, Q.mul_assoc cf, ← Q.mul_assoc cg (Q.inv cf), Q.mul_comm cg (Q.inv cf), Q.mul_assoc (Q.inv cf), ← Q.mul_assoc cf]
        _ = eps * (1 * 1) := by rw [Q.mul_inv_cancel hcf0, Q.mul_inv_cancel hcg0]
        _ = eps := by rw [Q.mul_one, Q.mul_one]
    rw [hcancel] at hstep2
    exact Q.lt_of_le_of_lt hstep1 hstep2

def le (f g : CSeq) : Prop :=
  ∀ eps : Q, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → f.seq n ≤ g.seq n + eps

theorem le_resp {f f' g g' : CSeq} (hf : eqv f f') (hg : eqv g g') :
    le f g ↔ le f' g' := by
  have aux : ∀ a a' b b' : CSeq, eqv a a' → eqv b b' → le a b → le a' b' := by
    intro a a' b b' ha hb hab eps heps
    have he3 : 0 < eps / 2 / 2 := Q.half_pos (Q.half_pos heps)
    rcases ha (eps / 2 / 2) he3 with ⟨N1, hN1⟩
    rcases hb (eps / 2 / 2) he3 with ⟨N2, hN2⟩
    rcases hab (eps / 2) (Q.half_pos heps) with ⟨N3, hN3⟩
    refine ⟨Nat.max (Nat.max N1 N2) N3, fun n hn => ?_⟩
    have h1 := Q.abs_lt.mp (hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn))
    have h2 := Q.abs_lt.mp (hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn))
    have h3 := hN3 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have ha' : a'.seq n ≤ a.seq n + eps / 2 / 2 := by
      have t := Q.add_le_add_right (Q.le_of_lt h1.1) (a'.seq n + eps / 2 / 2)
      have e1 : -(eps / 2 / 2) + (a'.seq n + eps / 2 / 2) = a'.seq n := by
        rw [Q.add_comm (a'.seq n), ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
      have e2 : (a.seq n - a'.seq n) + (a'.seq n + eps / 2 / 2) = a.seq n + eps / 2 / 2 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-a'.seq n), Q.neg_add_cancel, Q.zero_add]
      rw [e1, e2] at t; exact t
    have hb' : b.seq n ≤ b'.seq n + eps / 2 / 2 := by
      have t := Q.add_le_add_right (Q.le_of_lt h2.2) (b'.seq n)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (eps / 2 / 2)] at t; exact t
    have h4 : eps / 2 / 2 + eps / 2 / 2 = eps / 2 := Q.half_add_half (eps / 2)
    calc a'.seq n ≤ a.seq n + eps / 2 / 2 := ha'
      _ ≤ (b.seq n + eps / 2) + eps / 2 / 2 := Q.add_le_add_right h3 _
      _ ≤ ((b'.seq n + eps / 2 / 2) + eps / 2) + eps / 2 / 2 := Q.add_le_add_right (Q.add_le_add_right hb' _) _
      _ = b'.seq n + (eps / 2 + (eps / 2 / 2 + eps / 2 / 2)) := by
          rw [Q.add_assoc (b'.seq n), Q.add_assoc (b'.seq n), Q.add_comm (eps / 2 / 2) (eps / 2), Q.add_assoc (eps / 2)]
      _ = b'.seq n + eps := by rw [h4, Q.half_add_half]
  exact ⟨aux f f' g g' hf hg, aux f' f g' g (eqv_symm hf) (eqv_symm hg)⟩

end CSeq

def R : Type := Quotient CSeq.setoid

namespace R

def mk (f : CSeq) : R := Quotient.mk CSeq.setoid f
def ofQ (q : Q) : R := mk (CSeq.const q)
def ofInt (n : Int) : R := ofQ (Q.ofInt n)
def ofNat (n : Nat) : R := ofQ (Q.ofNat n)

instance : OfNat R n where ofNat := ofNat n
instance : Zero R where zero := ofQ 0
instance : One R where one := ofQ 1

def add : R → R → R := Quotient.lift₂ (fun f g => mk (CSeq.add f g)) (fun _ _ _ _ hf hg => Quotient.sound (CSeq.add_resp hf hg))
def neg : R → R := Quotient.lift (fun f => mk (CSeq.neg f)) (fun _ _ hf => Quotient.sound (CSeq.neg_resp hf))
def mul : R → R → R := Quotient.lift₂ (fun f g => mk (CSeq.mul f g)) (fun _ _ _ _ hf hg => Quotient.sound (CSeq.mul_resp hf hg))
noncomputable def inv : R → R := Quotient.lift (fun f => mk (CSeq.inv f)) (fun _ _ hf => Quotient.sound (CSeq.inv_resp hf))
def sub (a b : R) : R := add a (neg b)
noncomputable def div (a b : R) : R := mul a (inv b)

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨sub⟩
instance : Mul R := ⟨mul⟩
noncomputable instance : Div R := ⟨div⟩

def le : R → R → Prop := Quotient.lift₂ CSeq.le (fun _ _ _ _ hf hg => propext (CSeq.le_resp hf hg))
def lt (a b : R) : Prop := le a b ∧ a ≠ b

instance : LE R := ⟨le⟩
instance : LT R := ⟨lt⟩

theorem add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + g.seq n) - (g.seq n + f.seq n)) < eps
  rw [Q.add_comm (f.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (((f.seq n + g.seq n) + h.seq n) - (f.seq n + (g.seq n + h.seq n))) < eps
  rw [Q.add_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem zero_add (a : R) : 0 + a = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((0 + f.seq n) - f.seq n) < eps
  rw [Q.zero_add, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem add_zero (a : R) : a + 0 = a := by rw [add_comm, zero_add]

theorem add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n + -f.seq n) - 0) < eps
  rw [Q.add_neg_cancel, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (f.seq n * g.seq n - g.seq n * f.seq n) < eps
  rw [Q.mul_comm (f.seq n), Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs ((f.seq n * g.seq n) * h.seq n - f.seq n * (g.seq n * h.seq n)) < eps
  rw [Q.mul_assoc, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem one_mul (a : R) : 1 * a = a := by
  induction a using Quotient.ind with | _ f =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (1 * f.seq n - f.seq n) < eps
  rw [Q.one_mul, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem mul_one (a : R) : a * 1 = a := by rw [mul_comm, one_mul]

theorem left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  apply Quotient.sound; intro eps heps; refine ⟨0, fun n _ => ?_⟩
  change Q.abs (f.seq n * (g.seq n + h.seq n) - (f.seq n * g.seq n + f.seq n * h.seq n)) < eps
  rw [Q.left_distrib, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem mul_inv_cancel {a : R} (ha : a ≠ 0) : a * inv a = 1 := by
  induction a using Quotient.ind with | _ f =>
  have hf : ¬ CSeq.eqv f (CSeq.const 0) := fun h => ha (Quotient.sound h)
  rcases CSeq.not_eqv_zero_imp_pos_bound hf with ⟨c, hc, N, hN⟩
  apply Quotient.sound; intro eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hfn := hN n hn
  have hfn0 : f.seq n ≠ 0 := by intro hz; rw [hz, Q.abs_of_nonneg (Q.le_refl 0)] at hfn; exact Q.not_lt_of_le hfn hc
  change Q.abs (f.seq n * (CSeq.inv f).seq n - 1) < eps
  unfold CSeq.inv; simp only [hf, dite_false]
  rw [Q.mul_inv_cancel hfn0, Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps

theorem le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ f =>
  intro eps heps; refine ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_left heps.1 (f.seq n); rw [Q.add_zero] at this; exact this

theorem le_trans {a b c : R} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ h =>
  intro eps heps
  rcases hab (eps / 2) (Q.half_pos heps) with ⟨N1, hN1⟩
  rcases hbc (eps / 2) (Q.half_pos heps) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  calc f.seq n ≤ g.seq n + eps / 2 := h1
    _ ≤ (h.seq n + eps / 2) + eps / 2 := Q.add_le_add_right h2 _
    _ = h.seq n + eps := by rw [Q.add_assoc, Q.half_add_half]

theorem le_antisymm {a b : R} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  apply Quotient.sound; intro eps heps
  rcases hab (eps / 2) (Q.half_pos heps) with ⟨N1, hN1⟩
  rcases hba (eps / 2) (Q.half_pos heps) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hlt : eps / 2 < eps := by
    have := Q.add_lt_add_left (Q.half_pos heps) (eps / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  rw [Q.abs_lt]
  refine ⟨?_, ?_⟩
  · have t := Q.add_le_add_right h2 (-(g.seq n) + -(eps / 2))
    have e1 : g.seq n + (-(g.seq n) + -(eps / 2)) = -(eps / 2) := by
      rw [← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
    have e2 : (f.seq n + eps / 2) + (-(g.seq n) + -(eps / 2)) = f.seq n - g.seq n := by
      rw [Q.add_comm (-(g.seq n)), ← Q.add_assoc, Q.add_assoc (f.seq n), Q.add_neg_cancel, Q.add_zero, Q.sub_eq_add_neg]
    rw [e1, e2] at t
    have hneg : -eps < -(eps / 2) := by
      have := Q.add_lt_add_left hlt (-eps + -(eps / 2))
      have u1 : (-eps + -(eps / 2)) + eps / 2 = -eps := by rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      have u2 : (-eps + -(eps / 2)) + eps = -(eps / 2) := by rw [Q.add_comm (-eps), Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
      rw [u1, u2] at this; exact this
    exact Q.lt_of_lt_of_le hneg t
  · have t := Q.add_le_add_right h1 (-(g.seq n))
    have e1 : (g.seq n + eps / 2) + -(g.seq n) = eps / 2 := by
      rw [Q.add_comm (g.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    rw [e1, ← Q.sub_eq_add_neg] at t
    exact Q.lt_of_le_of_lt t hlt

theorem le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  by_cases h : CSeq.le f g
  · exact Or.inl h
  · right
    -- Not (f ≤ g) means ∃ eps > 0, infinitely often g.seq n + eps < f.seq n
    have h1 : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ g.seq n + eps < f.seq n := by
      apply Classical.byContradiction
      intro hc; apply h
      intro eps heps
      apply Classical.byContradiction
      intro hN; apply hc
      refine ⟨eps, heps, fun N => ?_⟩
      apply Classical.byContradiction
      intro hn; apply hN; refine ⟨N, fun n hle => ?_⟩
      exact Q.le_of_not_lt (fun hlt => hn ⟨n, hle, hlt⟩)
    rcases h1 with ⟨eps, heps, hinf⟩
    rcases f.cauchy (eps / 2 / 2) (Q.half_pos (Q.half_pos heps)) with ⟨N1, hN1⟩
    rcases g.cauchy (eps / 2 / 2) (Q.half_pos (Q.half_pos heps)) with ⟨N2, hN2⟩
    rcases hinf (Nat.max N1 N2) with ⟨n0, hn0, hgt⟩
    intro delta hdelta
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have hf := Q.abs_lt.mp (hN1 n0 n (Nat.le_trans (Nat.le_max_left _ _) hn0) (Nat.le_trans (Nat.le_max_left _ _) hn))
    have hg := Q.abs_lt.mp (hN2 n0 n (Nat.le_trans (Nat.le_max_right _ _) hn0) (Nat.le_trans (Nat.le_max_right _ _) hn))
    have hfn : f.seq n0 - eps / 2 / 2 ≤ f.seq n := by
      have t := Q.add_le_add_right (Q.le_of_lt hf.2) (f.seq n - eps / 2 / 2)
      have e1 : (f.seq n0 - f.seq n) + (f.seq n - eps / 2 / 2) = f.seq n0 - eps / 2 / 2 := by
        simp only [Q.sub_eq_add_neg]; rw [Q.add_assoc, ← Q.add_assoc (-f.seq n), Q.neg_add_cancel, Q.zero_add]
      have e2 : eps / 2 / 2 + (f.seq n - eps / 2 / 2) = f.seq n := by
        rw [Q.sub_eq_add_neg, Q.add_comm (f.seq n), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [e1, e2] at t; exact t
    have hgn : g.seq n ≤ g.seq n0 + eps / 2 / 2 := by
      have t := Q.add_le_add_right (Q.le_of_lt hg.1) (g.seq n + eps / 2 / 2)
      have e1 : -(eps / 2 / 2) + (g.seq n + eps / 2 / 2) = g.seq n := by
        rw [Q.add_comm (g.seq n), ← Q.add_assoc, Q.neg_add_cancel, Q.zero_add]
      have e2 : (g.seq n0 - g.seq n) + (g.seq n + eps / 2 / 2) = g.seq n0 + eps / 2 / 2 := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, ← Q.add_assoc (-g.seq n), Q.neg_add_cancel, Q.zero_add]
      rw [e1, e2] at t; exact t
    have hgf : g.seq n ≤ f.seq n := by
      have h4 : eps / 2 / 2 + eps / 2 / 2 = eps / 2 := Q.half_add_half (eps / 2)
      have hhalf : eps / 2 ≤ eps := by
        have := Q.add_le_add_left (Q.half_pos heps).1 (eps / 2)
        rw [Q.add_zero, Q.half_add_half] at this; exact this
      have hstep : g.seq n + eps / 2 / 2 ≤ f.seq n + eps / 2 / 2 := by
        calc g.seq n + eps / 2 / 2 ≤ (g.seq n0 + eps / 2 / 2) + eps / 2 / 2 := Q.add_le_add_right hgn _
          _ = g.seq n0 + eps / 2 := by rw [Q.add_assoc, h4]
          _ ≤ g.seq n0 + eps := Q.add_le_add_left hhalf _
          _ ≤ f.seq n0 := Q.le_of_lt hgt
          _ = (f.seq n0 - eps / 2 / 2) + eps / 2 / 2 := by rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
          _ ≤ f.seq n + eps / 2 / 2 := Q.add_le_add_right hfn _
      have t := Q.add_le_add_right hstep (-(eps / 2 / 2))
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at t
      exact t
    exact Q.le_trans hgf (by have := Q.add_le_add_left hdelta.1 (f.seq n); rw [Q.add_zero] at this; exact this)

theorem add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  induction c using Quotient.ind with | _ k =>
  intro eps heps
  rcases h eps heps with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  change k.seq n + f.seq n ≤ (k.seq n + g.seq n) + eps
  rw [Q.add_assoc]; exact Q.add_le_add_left (hN n hn) (k.seq n)

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ f =>
  induction b using Quotient.ind with | _ g =>
  rcases CSeq.bounded f with ⟨Bf, hBf, hfB⟩
  rcases CSeq.bounded g with ⟨Bg, hBg, hgB⟩
  intro eps heps
  open Classical in
  let eps0 : Q := if eps ≤ 1 then eps else 1
  have heps0_pos : 0 < eps0 := by
    dsimp only [eps0]; split; exact heps; exact Q.zero_lt_one
  have heps0_le_eps : eps0 ≤ eps := by
    dsimp only [eps0]; split; exact Q.le_refl eps; next h => exact Q.le_of_lt (Q.lt_of_not_le h)
  have heps0_le_one : eps0 ≤ 1 := by
    dsimp only [eps0]; split; assumption; exact Q.le_refl 1
  have hsum : 0 < Bf + Bg + 1 :=
    Q.lt_of_lt_of_le hBf (Q.le_trans (by have := Q.add_le_add_left hBg.1 Bf; rw [Q.add_zero] at this; exact this)
                                     (by have := Q.add_le_add_left Q.zero_lt_one.1 (Bf + Bg); rw [Q.add_zero] at this; exact this))
  have hsum1 : 1 ≤ Bf + Bg + 1 := by
    have := Q.add_le_add_right (Q.add_le_add hBf.1 hBg.1) (1 : Q)
    rw [Q.add_zero, Q.zero_add] at this; exact this
  let d : Q := eps0 * Q.inv (Bf + Bg + 1)
  have hd_pos : 0 < d := Q.mul_pos heps0_pos (Q.inv_pos hsum)
  have hd_le_one : d ≤ 1 := by
    have h1 : Q.inv (Bf + Bg + 1) ≤ 1 := by
      have t := Q.mul_le_mul_of_nonneg_right hsum1 (Q.inv_pos hsum).1
      rw [Q.one_mul, Q.mul_inv_cancel (fun e => hsum.2 e.symm)] at t; exact t
    calc d = eps0 * Q.inv (Bf + Bg + 1) := rfl
      _ ≤ 1 * 1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right heps0_le_one (Q.inv_pos hsum).1)
                              (Q.mul_le_mul_of_nonneg_left h1 Q.zero_lt_one.1)
      _ = 1 := Q.mul_one 1
  rcases ha d hd_pos with ⟨N1, hN1⟩
  rcases hb d hd_pos with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hf := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hg := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  change (0 : Q) ≤ f.seq n * g.seq n + eps
  have hprod : 0 ≤ (f.seq n + d) * (g.seq n + d) := Q.mul_nonneg hf hg
  have hexp : (f.seq n + d) * (g.seq n + d) = f.seq n * g.seq n + d * (f.seq n + g.seq n + d) := by
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.mul_comm (f.seq n) d]
    rw [Q.add_assoc (f.seq n * g.seq n)]
    congr 1; rw [Q.add_assoc]
  rw [hexp] at hprod
  have hbound : d * (f.seq n + g.seq n + d) ≤ eps := by
    have t1 : f.seq n ≤ Bf := Q.le_trans (Q.le_abs_self _) (hfB n)
    have t2 : g.seq n ≤ Bg := Q.le_trans (Q.le_abs_self _) (hgB n)
    have t3 : f.seq n + g.seq n + d ≤ Bf + Bg + 1 := Q.add_le_add (Q.add_le_add t1 t2) hd_le_one
    have t4 := Q.mul_le_mul_of_nonneg_left t3 hd_pos.1
    have t5 : d * (Bf + Bg + 1) = eps0 := by
      dsimp only [d]; rw [Q.mul_assoc, Q.mul_comm (Q.inv _), Q.mul_inv_cancel (fun e => hsum.2 e.symm), Q.mul_one]
    rw [t5] at t4
    exact Q.le_trans t4 heps0_le_eps
  exact Q.le_trans hprod (Q.add_le_add_left hbound _)

theorem zero_lt_one : (0 : R) < 1 := by
  refine ⟨?_, ?_⟩
  · intro eps heps; refine ⟨0, fun _ _ => ?_⟩
    change (0 : Q) ≤ 1 + eps
    exact Q.add_le_add Q.zero_lt_one.1 heps.1 |> fun t => by rw [Q.add_zero] at t; exact t
  · intro h
    have h1 := Quotient.exact h
    rcases h1 (1 / 2) (Q.half_pos Q.zero_lt_one) with ⟨N, hN⟩
    have h2 := hN N (Nat.le_refl N)
    change Q.abs ((0 : Q) - 1) < 1 / 2 at h2
    rw [Q.sub_eq_add_neg, Q.zero_add, Q.abs_neg, Q.abs_of_nonneg Q.zero_lt_one.1] at h2
    have h3 : (1 / 2 : Q) < 1 := by
      have := Q.add_lt_add_left (Q.half_pos Q.zero_lt_one) (1 / 2)
      rw [Q.add_zero, Q.half_add_half] at this; exact this
    exact Q.lt_irrefl 1 (Q.lt_trans h2 h3)

/-! ### Ordered-field lemmas on `R` -/

theorem sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem neg_add_cancel (a : R) : (-a) + a = 0 := by rw [add_comm, add_neg_cancel]
theorem sub_self (a : R) : a - a = 0 := add_neg_cancel a
theorem neg_neg (a : R) : -(-a) = a := by
  calc -(-a) = -(-a) + 0 := (add_zero _).symm
    _ = -(-a) + (-a + a) := by rw [neg_add_cancel]
    _ = (-(-a) + -a) + a := (add_assoc _ _ _).symm
    _ = 0 + a := by rw [neg_add_cancel]
    _ = a := zero_add a
theorem neg_zero : -(0 : R) = 0 := by
  calc -(0 : R) = 0 + -(0 : R) := (zero_add _).symm
    _ = 0 := add_neg_cancel 0
theorem neg_add (a b : R) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
            rw [add_assoc, ← add_assoc b, add_comm b (-a), add_assoc (-a), ← add_assoc]
      _ = 0 + 0 := by rw [add_neg_cancel, add_neg_cancel]
      _ = 0 := add_zero 0
  calc -(a + b) = -(a + b) + 0 := (add_zero _).symm
    _ = -(a + b) + ((a + b) + (-a + -b)) := by rw [h]
    _ = (-(a + b) + (a + b)) + (-a + -b) := (add_assoc _ _ _).symm
    _ = 0 + (-a + -b) := by rw [neg_add_cancel]
    _ = -a + -b := zero_add _
theorem mul_zero (a : R) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 := by rw [← left_distrib, add_zero]
  calc a * 0 = a * 0 + 0 := (add_zero _).symm
    _ = a * 0 + (a * 0 + -(a * 0)) := by rw [add_neg_cancel]
    _ = (a * 0 + a * 0) + -(a * 0) := (add_assoc _ _ _).symm
    _ = a * 0 + -(a * 0) := by rw [h]
    _ = 0 := add_neg_cancel _
theorem zero_mul (a : R) : 0 * a = 0 := by rw [mul_comm, mul_zero]
theorem mul_neg (a b : R) : a * (-b) = -(a * b) := by
  have h : a * b + a * (-b) = 0 := by rw [← left_distrib, add_neg_cancel, mul_zero]
  calc a * (-b) = 0 + a * (-b) := (zero_add _).symm
    _ = (-(a * b) + a * b) + a * (-b) := by rw [neg_add_cancel]
    _ = -(a * b) + (a * b + a * (-b)) := add_assoc _ _ _
    _ = -(a * b) + 0 := by rw [h]
    _ = -(a * b) := add_zero _
theorem neg_mul (a b : R) : (-a) * b = -(a * b) := by rw [mul_comm, mul_neg, mul_comm]
theorem add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]; exact add_le_add_left h c
theorem add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)
theorem neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have h1 := add_le_add_left h (-a + -b)
  have e1 : (-a + -b) + a = -b := by rw [add_comm (-a), add_assoc, neg_add_cancel, add_zero]
  have e2 : (-a + -b) + b = -a := by rw [add_assoc, neg_add_cancel, add_zero]
  rw [e1, e2] at h1; exact h1
theorem sub_nonneg_of_le {a b : R} (h : a ≤ b) : 0 ≤ b - a := by
  have h1 := add_le_add_right h (-a); rw [add_neg_cancel] at h1; exact h1
theorem le_of_sub_nonneg {a b : R} (h : 0 ≤ b - a) : a ≤ b := by
  have h1 := add_le_add_right h a
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
theorem not_lt_of_le {a b : R} (h : b ≤ a) : ¬ (a < b) := by
  intro ⟨h1, h2⟩; exact h2 (le_antisymm h1 h)
theorem le_of_not_lt {a b : R} (h : ¬ (a < b)) : b ≤ a := by
  rcases le_total a b with h1 | h2
  · by_cases heq : a = b
    · rw [heq]; exact le_refl b
    · exact False.elim (h ⟨h1, heq⟩)
  · exact h2
theorem lt_of_not_le {a b : R} (h : ¬ (b ≤ a)) : a < b := by
  rcases le_total a b with h1 | h2
  · refine ⟨h1, ?_⟩; intro heq; rw [heq] at h; exact h (le_refl b)
  · exact False.elim (h h2)
theorem le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1
theorem lt_irrefl (a : R) : ¬ (a < a) := fun h => h.2 rfl
theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨le_trans h1 h2.1, ?_⟩
  intro heq; rw [heq] at h1; exact h2.2 (le_antisymm h2.1 h1)
theorem lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨le_trans h1.1 h2, ?_⟩
  intro heq; rw [← heq] at h2; exact h1.2 (le_antisymm h1.1 h2)
theorem lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 h2.1

instance : Trans (α := R) LE.le LE.le LE.le := ⟨fun h1 h2 => R.le_trans h1 h2⟩
instance : Trans (α := R) LE.le LT.lt LT.lt := ⟨fun h1 h2 => R.lt_of_le_of_lt h1 h2⟩
instance : Trans (α := R) LT.lt LE.le LT.lt := ⟨fun h1 h2 => R.lt_of_lt_of_le h1 h2⟩
instance : Trans (α := R) LT.lt LT.lt LT.lt := ⟨fun h1 h2 => R.lt_trans h1 h2⟩
instance : Std.Associative (α := R) (· + ·) := ⟨R.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨R.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨R.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨R.mul_comm⟩

theorem add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  refine ⟨add_le_add_left h.1 c, ?_⟩
  intro heq; apply h.2
  calc a = -c + (c + a) := by rw [← add_assoc, neg_add_cancel, zero_add]
    _ = -c + (c + b) := by rw [heq]
    _ = b := by rw [← add_assoc, neg_add_cancel, zero_add]
theorem add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  rw [add_comm a c, add_comm b c]; exact add_lt_add_left h c
theorem add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)
theorem sub_pos_of_lt {a b : R} (h : a < b) : 0 < b - a := by
  have h1 := add_lt_add_right h (-a); rw [add_neg_cancel] at h1; exact h1
theorem lt_of_sub_pos {a b : R} (h : 0 < b - a) : a < b := by
  have h1 := add_lt_add_right h a
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1; exact h1
theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have h1 : 0 ≤ c * (b - a) := mul_nonneg hc (sub_nonneg_of_le h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1; exact le_of_sub_nonneg h1
theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_le_mul_of_nonneg_left h hc
theorem mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨mul_nonneg ha.1 hb.1, ?_⟩
  intro heq
  have ha0 : a ≠ 0 := fun h => ha.2 h.symm
  have hb0 : b ≠ 0 := fun h => hb.2 h.symm
  have h1 : (1 : R) = 0 := by
    calc (1 : R) = (a * inv a) * (b * inv b) := by rw [mul_inv_cancel ha0, mul_inv_cancel hb0, mul_one]
      _ = (a * b) * (inv a * inv b) := by
          rw [mul_assoc, ← mul_assoc (inv a), mul_comm (inv a) b, mul_assoc b, ← mul_assoc]
      _ = 0 * (inv a * inv b) := by rw [← heq]
      _ = 0 := zero_mul _
  exact zero_lt_one.2 h1.symm
theorem mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have h1 : 0 < c * (b - a) := mul_pos hc (sub_pos_of_lt h)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1; exact lt_of_sub_pos h1
theorem mul_lt_mul_of_pos_right {a b c : R} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]; exact mul_lt_mul_of_pos_left h hc
theorem inv_pos {a : R} (ha : 0 < a) : 0 < inv a := by
  apply lt_of_not_le; intro h
  have h1 : a * inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h ha.1
  rw [mul_inv_cancel (fun e => ha.2 e.symm), mul_zero] at h1
  exact not_lt_of_le h1 zero_lt_one
theorem div_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := mul_pos ha (inv_pos hb)
theorem div_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := mul_nonneg ha (inv_pos hb).1
theorem div_mul_cancel {a b : R} (hb : b ≠ 0) : (a / b) * b = a := by
  change (a * inv b) * b = a; rw [mul_assoc, mul_comm (inv b) b, mul_inv_cancel hb, mul_one]
theorem mul_div_cancel {a b : R} (hb : b ≠ 0) : (a * b) / b = a := by
  change (a * b) * inv b = a; rw [mul_assoc, mul_inv_cancel hb, mul_one]
theorem le_div_iff {a b c : R} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel (fun e => hc.2 e.symm)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rw [mul_assoc, mul_inv_cancel (fun e => hc.2 e.symm), mul_one] at h1; exact h1
theorem div_le_iff {a b c : R} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h hc.1
    rw [div_mul_cancel (fun e => hc.2 e.symm)] at h1; exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (inv_pos hc).1
    rw [mul_assoc, mul_inv_cancel (fun e => hc.2 e.symm), mul_one] at h1; exact h1
theorem div_lt_iff {a b c : R} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (fun e => hc.2 e.symm)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel (fun e => hc.2 e.symm), mul_one] at h1; exact h1
theorem lt_div_iff {a b c : R} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (fun e => hc.2 e.symm)] at h1; exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [mul_assoc, mul_inv_cancel (fun e => hc.2 e.symm), mul_one] at h1; exact h1

open Classical in
noncomputable def abs (a : R) : R := if 0 ≤ a then a else -a
open Classical in
noncomputable def max (a b : R) : R := if a ≤ b then b else a
open Classical in
noncomputable def min (a b : R) : R := if a ≤ b then a else b

theorem abs_of_nonneg {a : R} (ha : 0 ≤ a) : abs a = a := by unfold abs; simp [ha]
theorem abs_of_nonpos {a : R} (ha : a ≤ 0) : abs a = -a := by
  unfold abs; split
  · next h => have h0 : a = 0 := le_antisymm ha h; rw [h0, neg_zero]
  · rfl
theorem abs_nonneg (a : R) : 0 ≤ abs a := by
  unfold abs; split
  · assumption
  · next h => exact le_of_lt (by have := lt_of_not_le h; have := add_lt_add_right this (-a); rw [zero_add, add_neg_cancel] at this; exact this)
theorem le_abs_self (a : R) : a ≤ abs a := by
  unfold abs; split
  · exact le_refl a
  · next h =>
    have hlt := lt_of_not_le h
    exact le_trans hlt.1 (le_of_lt (by have := add_lt_add_right hlt (-a); rw [zero_add, add_neg_cancel] at this; exact this))
theorem neg_le_abs (a : R) : -a ≤ abs a := by
  unfold abs; split
  · next h => exact le_trans (by have := neg_le_neg h; rw [neg_zero] at this; exact this) h
  · exact le_refl (-a)
theorem abs_le {a b : R} : abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, le_trans (le_abs_self a) h⟩
    have h1 := neg_le_neg (le_trans (neg_le_abs a) h); rw [neg_neg] at h1; exact h1
  · intro ⟨h1, h2⟩
    unfold abs; split
    · exact h2
    · have h3 := neg_le_neg h1; rw [neg_neg] at h3; exact h3
theorem abs_neg (a : R) : abs (-a) = abs a := by
  apply le_antisymm
  · rw [abs_le]; exact ⟨neg_le_neg (le_abs_self a), neg_le_abs a⟩
  · rw [abs_le]; have h := neg_le_abs (-a); rw [neg_neg] at h
    exact ⟨by have := neg_le_neg (le_abs_self (-a)); rw [neg_neg] at this; exact this, h⟩
theorem abs_add_le (a b : R) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le]
  refine ⟨?_, add_le_add (le_abs_self a) (le_abs_self b)⟩
  rw [neg_add]
  have ha : -abs a ≤ a := by have := neg_le_neg (neg_le_abs a); rw [neg_neg] at this; exact this
  have hb : -abs b ≤ b := by have := neg_le_neg (neg_le_abs b); rw [neg_neg] at this; exact this
  exact add_le_add ha hb
theorem abs_sub_comm (a b : R) : abs (a - b) = abs (b - a) := by
  have h : -(a - b) = b - a := by rw [sub_eq_add_neg, neg_add, neg_neg, add_comm, ← sub_eq_add_neg]
  rw [← h, abs_neg]
theorem abs_sub_triangle (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-b), neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _
theorem abs_mul (a b : R) : abs (a * b) = abs a * abs b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (mul_nonneg ha hb)]
  · have hnb : b ≤ 0 := le_of_lt (lt_of_not_le hb)
    have hnb' : 0 ≤ -b := by have := neg_le_neg hnb; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by have := neg_le_neg (mul_nonneg ha hnb'); rw [mul_neg, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonneg ha, abs_of_nonpos hnb, abs_of_nonpos hab, mul_neg]
  · have hna : a ≤ 0 := le_of_lt (lt_of_not_le ha)
    have hna' : 0 ≤ -a := by have := neg_le_neg hna; rw [neg_zero] at this; exact this
    have hab : a * b ≤ 0 := by have := neg_le_neg (mul_nonneg hna' hb); rw [neg_mul, neg_neg, neg_zero] at this; exact this
    rw [abs_of_nonpos hna, abs_of_nonneg hb, abs_of_nonpos hab, neg_mul]
  · have hna : a ≤ 0 := le_of_lt (lt_of_not_le ha)
    have hnb : b ≤ 0 := le_of_lt (lt_of_not_le hb)
    have hna' : 0 ≤ -a := by have := neg_le_neg hna; rw [neg_zero] at this; exact this
    have hnb' : 0 ≤ -b := by have := neg_le_neg hnb; rw [neg_zero] at this; exact this
    have hab : 0 ≤ a * b := by have := mul_nonneg hna' hnb'; rw [neg_mul, mul_neg, neg_neg] at this; exact this
    rw [abs_of_nonpos hna, abs_of_nonpos hnb, abs_of_nonneg hab, neg_mul, mul_neg, neg_neg]
theorem abs_eq_zero_iff (a : R) : abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have hle := abs_le.mp (by rw [h]; exact le_refl 0)
    rw [neg_zero] at hle; exact le_antisymm hle.2 hle.1
  · intro h; rw [h, abs_of_nonneg (le_refl 0)]

theorem le_max_left (a b : R) : a ≤ max a b := by unfold max; split; assumption; exact le_refl a
theorem le_max_right (a b : R) : b ≤ max a b := by unfold max; split; exact le_refl b; next h => exact le_of_lt (lt_of_not_le h)
theorem max_le {a b c : R} (h1 : a ≤ c) (h2 : b ≤ c) : max a b ≤ c := by unfold max; split; exact h2; exact h1
theorem min_le_left (a b : R) : min a b ≤ a := by unfold min; split; exact le_refl a; next h => exact le_of_lt (lt_of_not_le h)
theorem min_le_right (a b : R) : min a b ≤ b := by unfold min; split; assumption; exact le_refl b
theorem le_min {a b c : R} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ min a b := by unfold min; split; exact h1; exact h2
theorem min_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < min a b := by unfold min; split; exact ha; exact hb

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p + q) - (p + q)) < eps; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps
theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs ((p * q) - (p * q)) < eps; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps
theorem ofQ_neg (p : Q) : ofQ (-p) = -(ofQ p) := by
  apply Quotient.sound; intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change Q.abs (-p - -p) < eps; rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl 0)]; exact heps
theorem ofQ_le_ofQ {p q : Q} (h : p ≤ q) : ofQ p ≤ ofQ q := by
  intro eps heps; refine ⟨0, fun _ _ => ?_⟩
  change p ≤ q + eps
  exact Q.le_trans h (by have := Q.add_le_add_left heps.1 q; rw [Q.add_zero] at this; exact this)
theorem ofQ_lt_ofQ {p q : Q} (h : p < q) : ofQ p < ofQ q := by
  refine ⟨ofQ_le_ofQ h.1, ?_⟩
  intro heq
  have h1 := Quotient.exact heq
  rcases h1 ((q - p) / 2) (Q.half_pos (Q.sub_pos_of_lt h)) with ⟨N, hN⟩
  have h2 := hN N (Nat.le_refl N)
  change Q.abs (p - q) < (q - p) / 2 at h2
  rw [Q.abs_sub_comm, Q.abs_of_nonneg (Q.sub_nonneg_of_le h.1)] at h2
  have h3 : (q - p) / 2 < q - p := by
    have := Q.add_lt_add_left (Q.half_pos (Q.sub_pos_of_lt h)) ((q - p) / 2)
    rw [Q.add_zero, Q.half_add_half] at this; exact this
  exact Q.lt_irrefl _ (Q.lt_trans h2 h3)

theorem zero_lt_two : (0 : R) < 2 := ofQ_lt_ofQ Q.zero_lt_two
theorem one_add_one : (1 : R) + 1 = 2 := by
  change ofQ 1 + ofQ 1 = ofQ 2
  rw [← ofQ_add]
  congr 1

theorem half_pos {a : R} (ha : 0 < a) : 0 < a / 2 := div_pos ha zero_lt_two
theorem half_add_half (a : R) : a / 2 + a / 2 = a := by
  have h20 : (2 : R) ≠ 0 := fun h => zero_lt_two.2 h.symm
  calc a / 2 + a / 2 = a * inv 2 + a * inv 2 := rfl
    _ = a * (inv 2 + inv 2) := (left_distrib _ _ _).symm
    _ = a * ((1 + 1) * inv 2) := by rw [right_distrib, one_mul]
    _ = a * (2 * inv 2) := by rw [one_add_one]
    _ = a * 1 := by rw [mul_inv_cancel h20]
    _ = a := mul_one a

theorem exists_nat_gt (x : R) : ∃ n : Nat, x < ofNat n := by
  induction x using Quotient.ind with | _ f =>
  rcases CSeq.bounded f with ⟨B, hB, hfB⟩
  rcases Q.exists_nat_gt (B + 1) with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hle : mk f ≤ ofQ B := by
    intro eps heps; refine ⟨0, fun k _ => ?_⟩
    exact Q.le_trans (Q.le_trans (Q.le_abs_self _) (hfB k))
                     (by have := Q.add_le_add_left heps.1 B; rw [Q.add_zero] at this; exact this)
  have hlt : ofQ B < ofQ (Q.ofNat n) := ofQ_lt_ofQ (Q.lt_trans (by have := Q.add_lt_add_left Q.zero_lt_one B; rw [Q.add_zero] at this; exact this) hn)
  exact lt_of_le_of_lt hle hlt

theorem exists_rat_between {x y : R} (hxy : x < y) : ∃ q : Q, x < ofQ q ∧ ofQ q < y := by
  induction x using Quotient.ind with | _ f =>
  induction y using Quotient.ind with | _ g =>
  have hngf : ¬ CSeq.le g f := fun h => hxy.2 (le_antisymm hxy.1 h)
  have h1 : ∃ eps : Q, 0 < eps ∧ ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ f.seq k + eps < g.seq k := by
    apply Classical.byContradiction; intro hc; apply hngf
    intro eps heps; apply Classical.byContradiction; intro hN; apply hc
    refine ⟨eps, heps, fun N => ?_⟩; apply Classical.byContradiction; intro hk; apply hN
    refine ⟨N, fun k hle => Q.le_of_not_lt (fun hlt => hk ⟨k, hle, hlt⟩)⟩
  rcases h1 with ⟨eps, heps, hinf⟩
  rcases f.cauchy (eps / 2 / 2 / 2) (Q.half_pos (Q.half_pos (Q.half_pos heps))) with ⟨N1, hN1⟩
  rcases g.cauchy (eps / 2 / 2 / 2) (Q.half_pos (Q.half_pos (Q.half_pos heps))) with ⟨N2, hN2⟩
  rcases hinf (Nat.max N1 N2) with ⟨k, hk, hfg⟩
  let q : Q := (f.seq k + g.seq k) / 2
  refine ⟨q, ?_, ?_⟩
  · have hgap : f.seq k + eps / 2 < q := by
      have h2 := Q.add_lt_add_left hfg (f.seq k)
      have h3 := Q.mul_lt_mul_of_pos_right h2 (Q.inv_pos Q.zero_lt_two)
      have e1 : (f.seq k + (f.seq k + eps)) * Q.inv 2 = f.seq k + eps / 2 := by
        rw [← Q.add_assoc, Q.right_distrib, Q.right_distrib]
        change (f.seq k / 2 + f.seq k / 2) + eps / 2 = f.seq k + eps / 2
        rw [Q.half_add_half]
      rw [e1] at h3; exact h3
    have hle : mk f ≤ ofQ (f.seq k + eps / 2 / 2 / 2) := by
      intro d hd; refine ⟨Nat.max N1 N2, fun m hm => ?_⟩
      have hfm := (Q.abs_lt.mp (hN1 m k (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hk))).2
      have t := Q.add_le_add_right (Q.le_of_lt hfm) (f.seq k)
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.neg_add_cancel, Q.add_zero, Q.add_comm (eps / 2 / 2 / 2)] at t
      exact Q.le_trans t (by have := Q.add_le_add_left hd.1 (f.seq k + eps / 2 / 2 / 2); rw [Q.add_zero] at this; exact this)
    have hlt1 : f.seq k + eps / 2 / 2 / 2 < f.seq k + eps / 2 := by
      have h1' : eps / 2 / 2 / 2 < eps / 2 / 2 := by
        have := Q.add_lt_add_left (Q.half_pos (Q.half_pos (Q.half_pos heps))) (eps / 2 / 2 / 2)
        rw [Q.add_zero, Q.half_add_half] at this; exact this
      have h2' : eps / 2 / 2 < eps / 2 := by
        have := Q.add_lt_add_left (Q.half_pos (Q.half_pos heps)) (eps / 2 / 2)
        rw [Q.add_zero, Q.half_add_half] at this; exact this
      exact Q.add_lt_add_left (Q.lt_trans h1' h2') (f.seq k)
    exact lt_of_le_of_lt hle (ofQ_lt_ofQ (Q.lt_trans hlt1 hgap))
  · have hgap : q < g.seq k - eps / 2 := by
      have h2 := Q.add_lt_add_right hfg (g.seq k)
      have h2' : (f.seq k + g.seq k) + eps < g.seq k + g.seq k := by
        have e : f.seq k + eps + g.seq k = (f.seq k + g.seq k) + eps := by
          rw [Q.add_assoc, Q.add_comm eps (g.seq k), ← Q.add_assoc]
        rw [← e]; exact h2
      have h3 := Q.mul_lt_mul_of_pos_right h2' (Q.inv_pos Q.zero_lt_two)
      have e1 : (g.seq k + g.seq k) * Q.inv 2 = g.seq k := by
        rw [Q.right_distrib]; exact Q.half_add_half (g.seq k)
      rw [Q.right_distrib, e1] at h3
      have h4 := Q.add_lt_add_right h3 (-(eps / 2))
      change ((f.seq k + g.seq k) / 2 + eps / 2) + -(eps / 2) < g.seq k + -(eps / 2) at h4
      rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h4; exact h4
    have hle : ofQ (g.seq k - eps / 2 / 2 / 2) ≤ mk g := by
      intro d hd; refine ⟨Nat.max N1 N2, fun m hm => ?_⟩
      have hgm := (Q.abs_lt.mp (hN2 k m (Nat.le_trans (Nat.le_max_right _ _) hk) (Nat.le_trans (Nat.le_max_right _ _) hm))).2
      have t := Q.add_le_add_right (Q.le_of_lt hgm) (g.seq m - eps / 2 / 2 / 2)
      have e1 : (g.seq k - g.seq m) + (g.seq m - eps / 2 / 2 / 2) = g.seq k - eps / 2 / 2 / 2 := by
        simp only [Q.sub_eq_add_neg]; rw [Q.add_assoc, ← Q.add_assoc (-g.seq m), Q.neg_add_cancel, Q.zero_add]
      have e2 : eps / 2 / 2 / 2 + (g.seq m - eps / 2 / 2 / 2) = g.seq m := by
        rw [Q.sub_eq_add_neg, Q.add_comm (g.seq m), ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [e1, e2] at t
      exact Q.le_trans t (by have := Q.add_le_add_left hd.1 (g.seq m); rw [Q.add_zero] at this; exact this)
    have hlt1 : g.seq k - eps / 2 < g.seq k - eps / 2 / 2 / 2 := by
      have h1' : eps / 2 / 2 / 2 < eps / 2 / 2 := by
        have := Q.add_lt_add_left (Q.half_pos (Q.half_pos (Q.half_pos heps))) (eps / 2 / 2 / 2)
        rw [Q.add_zero, Q.half_add_half] at this; exact this
      have h2' : eps / 2 / 2 < eps / 2 := by
        have := Q.add_lt_add_left (Q.half_pos (Q.half_pos heps)) (eps / 2 / 2)
        rw [Q.add_zero, Q.half_add_half] at this; exact this
      have h3' := Q.lt_trans h1' h2'
      have h4' : -(eps / 2) < -(eps / 2 / 2 / 2) := by
        have := Q.add_lt_add_left h3' (-(eps / 2) + -(eps / 2 / 2 / 2))
        have u1 : (-(eps / 2) + -(eps / 2 / 2 / 2)) + eps / 2 / 2 / 2 = -(eps / 2) := by rw [Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        have u2 : (-(eps / 2) + -(eps / 2 / 2 / 2)) + eps / 2 = -(eps / 2 / 2 / 2) := by rw [Q.add_comm (-(eps / 2)), Q.add_assoc, Q.neg_add_cancel, Q.add_zero]
        rw [u1, u2] at this; exact this
      exact Q.add_lt_add_left h4' (g.seq k)
    exact lt_of_lt_of_le (ofQ_lt_ofQ (Q.lt_trans hgap hlt1)) hle

/-! ### Completeness: `sSup`, `sInf`, and 1D Bolzano-Weierstrass via Dyadic Bisection -/

open Classical in
noncomputable def bisect (P : Q → Prop) (lo0 hi0 : Q) : Nat → Q × Q
  | 0 => (lo0, hi0)
  | n + 1 =>
    let (l, h) := bisect P lo0 hi0 n
    let mid := (l + h) / 2
    if P mid then (mid, h) else (l, mid)

open Classical in
theorem bisect_succ (P : Q → Prop) (lo0 hi0 : Q) (k : Nat) :
    bisect P lo0 hi0 (k + 1) =
      let l := (bisect P lo0 hi0 k).1
      let h := (bisect P lo0 hi0 k).2
      let mid := (l + h) / 2
      if P mid then (mid, h) else (l, mid) := rfl

theorem bisect_inv (P : Q → Prop) (lo0 hi0 : Q) (h0 : lo0 ≤ hi0) (hp0 : P lo0) (hnp0 : ¬ P hi0) :
    ∀ n : Nat,
      (bisect P lo0 hi0 n).1 ≤ (bisect P lo0 hi0 n).2 ∧
      (bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1 = (hi0 - lo0) * Q.inv (Q.pow2 n) ∧
      P (bisect P lo0 hi0 n).1 ∧ ¬ P (bisect P lo0 hi0 n).2 := by
  intro n
  induction n with
  | zero =>
    change lo0 ≤ hi0 ∧ hi0 - lo0 = (hi0 - lo0) * Q.inv 1 ∧ P lo0 ∧ ¬ P hi0
    have hinv1 : Q.inv (1 : Q) = 1 := by
      have := Q.mul_inv_cancel (fun e => Q.zero_lt_one.2 e.symm); rw [Q.one_mul] at this; exact this
    rw [hinv1, Q.mul_one]
    exact ⟨h0, rfl, hp0, hnp0⟩
  | succ k ih =>
    rcases ih with ⟨hle, hlen, hpl, hnph⟩
    rw [bisect_succ]
    dsimp only
    let l := (bisect P lo0 hi0 k).1
    let h := (bisect P lo0 hi0 k).2
    let mid := (l + h) / 2
    have hmid_l : l ≤ mid := by
      have t := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_left hle l) (Q.inv_pos Q.zero_lt_two).1
      rw [Q.right_distrib] at t
      change l / 2 + l / 2 ≤ mid at t
      rw [Q.half_add_half] at t; exact t
    have hmid_h : mid ≤ h := by
      have t := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_right hle h) (Q.inv_pos Q.zero_lt_two).1
      rw [Q.right_distrib h h] at t
      change mid ≤ h / 2 + h / 2 at t
      rw [Q.half_add_half] at t; exact t
    have hinv_succ : Q.inv (Q.pow2 (k + 1)) = Q.inv (Q.pow2 k) * Q.inv 2 := by
      change Q.inv (2 * Q.pow2 k) = Q.inv (Q.pow2 k) * Q.inv 2
      have h20 : (2 : Q) ≠ 0 := fun e => Q.zero_lt_two.2 e.symm
      have hp0' : Q.pow2 k ≠ 0 := fun e => (Q.pow2_pos k).2 e.symm
      have hprod0 : 2 * Q.pow2 k ≠ 0 := fun e => (Q.mul_pos Q.zero_lt_two (Q.pow2_pos k)).2 e.symm
      have h1 : (2 * Q.pow2 k) * (Q.inv (Q.pow2 k) * Q.inv 2) = 1 := by
        rw [Q.mul_assoc 2, ← Q.mul_assoc (Q.pow2 k), Q.mul_inv_cancel hp0', Q.one_mul, Q.mul_inv_cancel h20]
      calc Q.inv (2 * Q.pow2 k) = 1 * Q.inv (2 * Q.pow2 k) := (Q.one_mul _).symm
        _ = ((Q.inv (Q.pow2 k) * Q.inv 2) * (2 * Q.pow2 k)) * Q.inv (2 * Q.pow2 k) := by rw [Q.mul_comm _ (2 * Q.pow2 k), h1]
        _ = (Q.inv (Q.pow2 k) * Q.inv 2) * ((2 * Q.pow2 k) * Q.inv (2 * Q.pow2 k)) := Q.mul_assoc _ _ _
        _ = Q.inv (Q.pow2 k) * Q.inv 2 := by rw [Q.mul_inv_cancel hprod0, Q.mul_one]
    have hdiff_r : h - mid = (h - l) / 2 := by
      have e : h - mid = (h + h) / 2 - (l + h) / 2 := by
        have : (h + h) / 2 = h := by change (h + h) * Q.inv 2 = h; rw [Q.right_distrib]; exact Q.half_add_half h
        rw [this]
      rw [e]; change (h + h) * Q.inv 2 + -((l + h) * Q.inv 2) = (h + -l) * Q.inv 2
      rw [← Q.neg_mul, ← Q.right_distrib, Q.neg_add]
      congr 1
      rw [Q.add_assoc, ← Q.add_assoc h (-l), Q.add_comm h (-l), Q.add_assoc (-l), Q.add_neg_cancel, Q.add_zero, Q.add_comm]
    have hdiff_l : mid - l = (h - l) / 2 := by
      have e : mid - l = (l + h) / 2 - (l + l) / 2 := by
        have : (l + l) / 2 = l := by change (l + l) * Q.inv 2 = l; rw [Q.right_distrib]; exact Q.half_add_half l
        rw [this]
      rw [e]; change (l + h) * Q.inv 2 + -((l + l) * Q.inv 2) = (h + -l) * Q.inv 2
      rw [← Q.neg_mul, ← Q.right_distrib, Q.neg_add]
      congr 1
      rw [Q.add_comm l h, Q.add_assoc, ← Q.add_assoc l (-l), Q.add_neg_cancel, Q.zero_add]
    split
    · next hpm =>
      refine ⟨hmid_h, ?_, hpm, hnph⟩
      rw [hdiff_r, hlen, hinv_succ]; exact Q.mul_assoc _ _ _
    · next hpm =>
      refine ⟨hmid_l, ?_, hpl, hpm⟩
      rw [hdiff_l, hlen, hinv_succ]; exact Q.mul_assoc _ _ _

theorem bisect_mono (P : Q → Prop) (lo0 hi0 : Q) (h0 : lo0 ≤ hi0) (hp0 : P lo0) (hnp0 : ¬ P hi0) :
    ∀ m n : Nat, m ≤ n →
      (bisect P lo0 hi0 m).1 ≤ (bisect P lo0 hi0 n).1 ∧
      (bisect P lo0 hi0 n).2 ≤ (bisect P lo0 hi0 m).2 := by
  have step : ∀ k : Nat, (bisect P lo0 hi0 k).1 ≤ (bisect P lo0 hi0 (k + 1)).1 ∧
                         (bisect P lo0 hi0 (k + 1)).2 ≤ (bisect P lo0 hi0 k).2 := by
    intro k
    have hle := (bisect_inv P lo0 hi0 h0 hp0 hnp0 k).1
    rw [bisect_succ]; dsimp only
    let l := (bisect P lo0 hi0 k).1
    let h := (bisect P lo0 hi0 k).2
    have hmid_l : l ≤ (l + h) / 2 := by
      have t := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_left hle l) (Q.inv_pos Q.zero_lt_two).1
      rw [Q.right_distrib l l] at t; change l / 2 + l / 2 ≤ (l + h) / 2 at t; rw [Q.half_add_half] at t; exact t
    have hmid_h : (l + h) / 2 ≤ h := by
      have t := Q.mul_le_mul_of_nonneg_right (Q.add_le_add_right hle h) (Q.inv_pos Q.zero_lt_two).1
      rw [Q.right_distrib h h] at t; change (l + h) / 2 ≤ h / 2 + h / 2 at t; rw [Q.half_add_half] at t; exact t
    split
    · exact ⟨hmid_l, Q.le_refl h⟩
    · exact ⟨Q.le_refl l, hmid_h⟩
  intro m n hmn
  induction hmn with
  | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | @step k _ ih =>
    have hs := step k
    exact ⟨Q.le_trans ih.1 hs.1, Q.le_trans hs.2 ih.2⟩

noncomputable def bisectLimit (P : Q → Prop) (lo0 hi0 : Q) (h0 : lo0 ≤ hi0) (hp0 : P lo0) (hnp0 : ¬ P hi0) : R :=
  mk { seq := fun n => (bisect P lo0 hi0 n).1
       cauchy := by
         intro eps heps
         have hspan : 0 < hi0 - lo0 + 1 := by
           have := Q.add_le_add_right (Q.sub_nonneg_of_le h0) (1 : Q)
           rw [Q.zero_add] at this
           exact Q.lt_of_lt_of_le Q.zero_lt_one this
         rcases Q.exists_inv_pow2_lt (Q.mul_pos heps (Q.inv_pos hspan)) with ⟨N, hN⟩
         refine ⟨N, fun m n hm hn => ?_⟩
         have hinv := bisect_inv P lo0 hi0 h0 hp0 hnp0 N
         have hm' := bisect_mono P lo0 hi0 h0 hp0 hnp0 N m hm
         have hn' := bisect_mono P lo0 hi0 h0 hp0 hnp0 N n hn
         have hm_le : (bisect P lo0 hi0 m).1 ≤ (bisect P lo0 hi0 N).2 :=
           Q.le_trans (bisect_inv P lo0 hi0 h0 hp0 hnp0 m).1 hm'.2
         have hn_le : (bisect P lo0 hi0 n).1 ≤ (bisect P lo0 hi0 N).2 :=
           Q.le_trans (bisect_inv P lo0 hi0 h0 hp0 hnp0 n).1 hn'.2
         have hdiff_le : Q.abs ((bisect P lo0 hi0 m).1 - (bisect P lo0 hi0 n).1) ≤
                         (bisect P lo0 hi0 N).2 - (bisect P lo0 hi0 N).1 := by
           rw [Q.abs_le]
           refine ⟨?_, ?_⟩
           · have t := Q.add_le_add hm'.1 (Q.neg_le_neg hn_le)
             have e : -(bisect P lo0 hi0 N).2 + (bisect P lo0 hi0 N).1 = -((bisect P lo0 hi0 N).2 - (bisect P lo0 hi0 N).1) := by
               rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg]
             rw [Q.add_comm (bisect P lo0 hi0 N).1, e] at t; exact t
           · exact Q.add_le_add hm_le (Q.neg_le_neg hn'.1)
         rw [hinv.2.1] at hdiff_le
         have hlt : (hi0 - lo0) * Q.inv (Q.pow2 N) < eps := by
           have h1 : hi0 - lo0 ≤ hi0 - lo0 + 1 :=
             Q.le_of_lt (by have := Q.add_lt_add_left Q.zero_lt_one (hi0 - lo0); rw [Q.add_zero] at this; exact this)
           have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos (Q.pow2_pos N)).1
           have h3 := Q.mul_lt_mul_of_pos_left hN hspan
           rw [Q.mul_comm eps, ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hspan.2 e.symm), Q.one_mul] at h3
           exact Q.lt_of_le_of_lt h2 h3
         exact Q.lt_of_le_of_lt hdiff_le hlt }

theorem bisectLimit_bounds (P : Q → Prop) (lo0 hi0 : Q) (h0 : lo0 ≤ hi0) (hp0 : P lo0) (hnp0 : ¬ P hi0) (n : Nat) :
    ofQ (bisect P lo0 hi0 n).1 ≤ bisectLimit P lo0 hi0 h0 hp0 hnp0 ∧
    bisectLimit P lo0 hi0 h0 hp0 hnp0 ≤ ofQ (bisect P lo0 hi0 n).2 := by
  constructor
  · intro eps heps; refine ⟨n, fun k hk => ?_⟩
    have h1 := (bisect_mono P lo0 hi0 h0 hp0 hnp0 n k hk).1
    exact Q.le_trans h1 (by have := Q.add_le_add_left heps.1 (bisect P lo0 hi0 k).1; rw [Q.add_zero] at this; exact this)
  · intro eps heps; refine ⟨n, fun k hk => ?_⟩
    have h1 := Q.le_trans (bisect_inv P lo0 hi0 h0 hp0 hnp0 k).1 (bisect_mono P lo0 hi0 h0 hp0 hnp0 n k hk).2
    exact Q.le_trans h1 (by have := Q.add_le_add_left heps.1 (bisect P lo0 hi0 n).2; rw [Q.add_zero] at this; exact this)

theorem ofQ_le_iff {p q : Q} : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Q.le_of_not_lt; intro hlt
    exact not_lt_of_le h (ofQ_lt_ofQ hlt)
  · exact ofQ_le_ofQ

theorem exists_sSup (S : R → Prop) (hne : ∃ x, S x) (hbdd : ∃ B, ∀ x, S x → x ≤ B) :
    ∃ s : R, (∀ x, S x → x ≤ s) ∧ (∀ B, (∀ x, S x → x ≤ B) → s ≤ B) := by
  rcases hne with ⟨x0, hx0⟩
  rcases hbdd with ⟨B0, hB0⟩
  rcases exists_nat_gt (-x0) with ⟨nlo, hnlo⟩
  rcases exists_nat_gt B0 with ⟨nhi, hnhi⟩
  let lo0 : Q := -(Q.ofNat nlo)
  let hi0 : Q := Q.ofNat nhi
  have hlo0 : ofQ lo0 < x0 := by
    have t := neg_le_neg hnlo.1; rw [neg_neg] at t
    refine ⟨by rw [ofQ_neg]; exact t, fun heq => ?_⟩
    rw [ofQ_neg] at heq; apply hnlo.2
    have := congrArg Neg.neg heq; rw [neg_neg] at this; exact this.symm
  have hhi0 : B0 < ofQ hi0 := hnhi
  have h0 : lo0 ≤ hi0 := ofQ_le_iff.mp (lt_of_lt_of_le hlo0 (le_trans (hB0 x0 hx0) hhi0.1)).1
  let P : Q → Prop := fun q => ∃ x, S x ∧ ofQ q ≤ x
  have hp0 : P lo0 := ⟨x0, hx0, hlo0.1⟩
  have hnp0 : ¬ P hi0 := by
    intro ⟨x, hx, hle⟩
    exact not_lt_of_le (le_trans hle (hB0 x hx)) hhi0
  let s := bisectLimit P lo0 hi0 h0 hp0 hnp0
  refine ⟨s, ?_, ?_⟩
  · intro x hx
    apply le_of_not_lt; intro hsx
    rcases exists_rat_between hsx with ⟨q1, hsq1, hq1x⟩
    -- Pick n so that (hi0 - lo0) / 2^n < q1 - ... actually pick q0 between s and q1!
    have hgap : 0 < ofQ q1 - s := sub_pos_of_lt hsq1
    rcases exists_rat_between (lt_of_le_of_lt (le_refl 0) hgap) with ⟨eps, heps0, heps⟩
    have hepsQ : (0 : Q) < eps := by
      apply Q.lt_of_not_le; intro hle; exact not_lt_of_le (ofQ_le_ofQ hle) heps0
    have hspan : 0 < hi0 - lo0 + 1 := by
      have := Q.add_le_add_right (Q.sub_nonneg_of_le h0) (1 : Q)
      rw [Q.zero_add] at this; exact Q.lt_of_lt_of_le Q.zero_lt_one this
    rcases Q.exists_inv_pow2_lt (Q.mul_pos hepsQ (Q.inv_pos hspan)) with ⟨n, hn⟩
    have hinv := bisect_inv P lo0 hi0 h0 hp0 hnp0 n
    have hbnd := bisectLimit_bounds P lo0 hi0 h0 hp0 hnp0 n
    have hdiff_lt : (bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1 < eps := by
      rw [hinv.2.1]
      have h1 : hi0 - lo0 ≤ hi0 - lo0 + 1 :=
        Q.le_of_lt (by have := Q.add_lt_add_left Q.zero_lt_one (hi0 - lo0); rw [Q.add_zero] at this; exact this)
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos (Q.pow2_pos n)).1
      have h3 := Q.mul_lt_mul_of_pos_left hn hspan
      rw [Q.mul_comm eps, ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hspan.2 e.symm), Q.one_mul] at h3
      exact Q.lt_of_le_of_lt h2 h3
    -- Then hi n = lo n + (hi n - lo n) < s + eps < q1 < x, contradicting ¬ P (hi n)!
    have hhi_lt_x : ofQ (bisect P lo0 hi0 n).2 < x := by
      have h1 : ofQ (bisect P lo0 hi0 n).2 = ofQ (bisect P lo0 hi0 n).1 + ofQ ((bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1) := by
        rw [← ofQ_add]; congr 1
        rw [Q.sub_eq_add_neg, Q.add_comm (bisect P lo0 hi0 n).2, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
      rw [h1]
      have h2 : ofQ (bisect P lo0 hi0 n).1 + ofQ ((bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1) < s + ofQ eps :=
        lt_of_le_of_lt (add_le_add_right hbnd.1 _) (add_lt_add_left (ofQ_lt_ofQ hdiff_lt) s)
      have h3 : s + ofQ eps < ofQ q1 := by
        have t := add_lt_add_left heps s
        rw [sub_eq_add_neg, add_comm (ofQ q1), ← add_assoc, add_neg_cancel, zero_add] at t; exact t
      exact lt_trans (lt_trans h2 h3) hq1x
    exact hinv.2.2.2 ⟨x, hx, hhi_lt_x.1⟩
  · intro B hB
    apply le_of_not_lt; intro hBs
    -- Since B < s, pick q between B and s; then for large n, lo n > B, so ∃ x ∈ S, B < lo n ≤ x, contradicting hB!
    have hgap : 0 < s - B := sub_pos_of_lt hBs
    rcases exists_rat_between hgap with ⟨eps, heps0, heps⟩
    have hepsQ : (0 : Q) < eps := by
      apply Q.lt_of_not_le; intro hle; exact not_lt_of_le (ofQ_le_ofQ hle) heps0
    have hspan : 0 < hi0 - lo0 + 1 := by
      have := Q.add_le_add_right (Q.sub_nonneg_of_le h0) (1 : Q)
      rw [Q.zero_add] at this; exact Q.lt_of_lt_of_le Q.zero_lt_one this
    rcases Q.exists_inv_pow2_lt (Q.mul_pos hepsQ (Q.inv_pos hspan)) with ⟨n, hn⟩
    have hinv := bisect_inv P lo0 hi0 h0 hp0 hnp0 n
    have hbnd := bisectLimit_bounds P lo0 hi0 h0 hp0 hnp0 n
    have hdiff_lt : (bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1 < eps := by
      rw [hinv.2.1]
      have h1 : hi0 - lo0 ≤ hi0 - lo0 + 1 :=
        Q.le_of_lt (by have := Q.add_lt_add_left Q.zero_lt_one (hi0 - lo0); rw [Q.add_zero] at this; exact this)
      have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos (Q.pow2_pos n)).1
      have h3 := Q.mul_lt_mul_of_pos_left hn hspan
      rw [Q.mul_comm eps, ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hspan.2 e.symm), Q.one_mul] at h3
      exact Q.lt_of_le_of_lt h2 h3
    rcases hinv.2.2.1 with ⟨x, hx, hlo_x⟩
    have hB_lt_lo : B < ofQ (bisect P lo0 hi0 n).1 := by
      have h1 : s ≤ ofQ (bisect P lo0 hi0 n).1 + ofQ ((bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1) := by
        have e : ofQ (bisect P lo0 hi0 n).1 + ofQ ((bisect P lo0 hi0 n).2 - (bisect P lo0 hi0 n).1) = ofQ (bisect P lo0 hi0 n).2 := by
          rw [← ofQ_add]; congr 1
          rw [Q.sub_eq_add_neg, Q.add_comm (bisect P lo0 hi0 n).2, ← Q.add_assoc, Q.add_neg_cancel, Q.zero_add]
        rw [e]; exact hbnd.2
      have h2 : s < ofQ (bisect P lo0 hi0 n).1 + ofQ eps :=
        lt_of_le_of_lt h1 (add_lt_add_left (ofQ_lt_ofQ hdiff_lt) _)
      have h3 : B + ofQ eps < s := by
        have t := add_lt_add_left heps B
        rw [sub_eq_add_neg, add_comm s, ← add_assoc, add_neg_cancel, zero_add] at t; exact t
      have h4 := lt_trans h3 h2
      have t := add_lt_add_right h4 (-(ofQ eps))
      rw [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at t; exact t
    exact not_lt_of_le (hB x hx) (lt_of_lt_of_le hB_lt_lo hlo_x)

open Classical in
noncomputable def sSup (S : R → Prop) : R :=
  if h : (∃ x, S x) ∧ (∃ B, ∀ x, S x → x ≤ B) then
    Classical.choose (exists_sSup S h.1 h.2)
  else 0

theorem le_sSup {S : R → Prop} (hbdd : ∃ B, ∀ x, S x → x ≤ B) {x : R} (hx : S x) :
    x ≤ sSup S := by
  have h : (∃ y, S y) ∧ (∃ B, ∀ y, S y → y ≤ B) := ⟨⟨x, hx⟩, hbdd⟩
  unfold sSup; simp only [h]
  exact (Classical.choose_spec (exists_sSup S h.1 h.2)).1 x hx

theorem sSup_le {S : R → Prop} (hne : ∃ x, S x) {B : R} (hB : ∀ x, S x → x ≤ B) :
    sSup S ≤ B := by
  have h : (∃ y, S y) ∧ (∃ C, ∀ y, S y → y ≤ C) := ⟨hne, ⟨B, hB⟩⟩
  unfold sSup; simp only [h]
  exact (Classical.choose_spec (exists_sSup S h.1 h.2)).2 B hB

noncomputable def sInf (S : R → Prop) : R := -sSup (fun y => S (-y))

theorem sInf_le {S : R → Prop} (hbdd : ∃ B, ∀ x, S x → B ≤ x) {x : R} (hx : S x) :
    sInf S ≤ x := by
  unfold sInf
  have hbdd' : ∃ C, ∀ y, S (-y) → y ≤ C := by
    rcases hbdd with ⟨B, hB⟩
    refine ⟨-B, fun y hy => ?_⟩
    have := neg_le_neg (hB (-y) hy); rw [neg_neg] at this; exact this
  have h1 : -x ≤ sSup (fun y => S (-y)) := le_sSup hbdd' (by rw [neg_neg]; exact hx)
  have h2 := neg_le_neg h1; rw [neg_neg] at h2; exact h2

theorem le_sInf {S : R → Prop} (hne : ∃ x, S x) {B : R} (hB : ∀ x, S x → B ≤ x) :
    B ≤ sInf S := by
  unfold sInf
  have hne' : ∃ y, S (-y) := by rcases hne with ⟨x, hx⟩; exact ⟨-x, by rw [neg_neg]; exact hx⟩
  have h1 : sSup (fun y => S (-y)) ≤ -B := sSup_le hne' (fun y hy => by
    have := neg_le_neg (hB (-y) hy); rw [neg_neg] at this; exact this)
  have h2 := neg_le_neg h1; rw [neg_neg] at h2; exact h2

/-! ### 1D Bolzano-Weierstrass on `R` -/

/-- Convergence of a sequence in `R`. -/
def Tendsto (u : Nat → R) (L : R) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (u n - L) < eps

/-- Strictly increasing subsequence extraction `Nat → Nat`. -/
def StrictMonoNat (φ : Nat → Nat) : Prop := ∀ n : Nat, φ n < φ (n + 1)

theorem strictMonoNat_ge (φ : Nat → Nat) (hφ : StrictMonoNat φ) : ∀ n : Nat, n ≤ φ n := by
  intro n; induction n with
  | zero => exact Nat.zero_le _
  | succ k ih => have := hφ k; omega

theorem strictMonoNat_comp {φ ψ : Nat → Nat} (hφ : StrictMonoNat φ) (hψ : StrictMonoNat ψ) :
    StrictMonoNat (fun n => φ (ψ n)) := by
  have mono : ∀ a b : Nat, a < b → φ a < φ b := by
    intro a b hab
    induction hab with
    | refl => exact hφ a
    | @step m _ ih => exact Nat.lt_trans ih (hφ m)
  intro n; exact mono _ _ (hψ n)

theorem tendsto_subseq {u : Nat → R} {L : R} (hu : Tendsto u L) {φ : Nat → Nat} (hφ : StrictMonoNat φ) :
    Tendsto (fun n => u (φ n)) L := by
  intro eps heps
  rcases hu eps heps with ⟨N, hN⟩
  exact ⟨N, fun n hn => hN (φ n) (Nat.le_trans hn (strictMonoNat_ge φ hφ n))⟩

theorem bolzano_weierstrass_1d (u : Nat → R) (M : R) (hM : ∀ n : Nat, abs (u n) ≤ M) :
    ∃ (φ : Nat → Nat) (L : R), StrictMonoNat φ ∧ Tendsto (fun n => u (φ n)) L := by
  rcases exists_nat_gt M with ⟨K, hK⟩
  let lo0 : Q := -(Q.ofNat K)
  let hi0 : Q := Q.ofNat K
  have hKpos : (0 : R) < ofNat K := lt_of_le_of_lt (le_trans (abs_nonneg (u 0)) (hM 0)) hK
  have h0 : lo0 ≤ hi0 := by
    apply ofQ_le_iff.mp
    rw [ofQ_neg]
    exact le_trans (by have := neg_le_neg hKpos.1; rw [neg_zero] at this; exact this) hKpos.1
  -- Predicate P q := infinitely many n satisfy ofQ q ≤ u n
  let P : Q → Prop := fun q => ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ofQ q ≤ u n
  have hp0 : P lo0 := by
    intro N; refine ⟨N, Nat.le_refl N, ?_⟩
    have h1 := (abs_le.mp (hM N)).1
    have h2 : ofQ lo0 ≤ -M := by rw [ofQ_neg]; exact neg_le_neg hK.1
    exact le_trans h2 h1
  have hnp0 : ¬ P hi0 := by
    intro h
    rcases h 0 with ⟨n, _, hn⟩
    have h1 := (abs_le.mp (hM n)).2
    exact not_lt_of_le (le_trans hn h1) hK
  -- Wait: for P lo0 and ¬ P hi0, bisect P maintains:
  -- infinitely many n have lo k ≤ u n, and ONLY FINITELY MANY have hi k ≤ u n!
  -- Therefore, infinitely many n satisfy lo k ≤ u n < hi k!
  have hinf_in : ∀ k N : Nat, ∃ n : Nat, N ≤ n ∧
      ofQ (bisect P lo0 hi0 k).1 ≤ u n ∧ u n < ofQ (bisect P lo0 hi0 k).2 := by
    intro k N
    have hinv := bisect_inv P lo0 hi0 h0 hp0 hnp0 k
    -- ¬ P (hi k) means ∃ N0, ∀ n ≥ N0, ¬ (ofQ (hi k) ≤ u n), i.e., u n < ofQ (hi k)
    have hN0 : ∃ N0 : Nat, ∀ n : Nat, N0 ≤ n → u n < ofQ (bisect P lo0 hi0 k).2 := by
      apply Classical.byContradiction; intro hc; apply hinv.2.2.2
      intro M0; apply Classical.byContradiction; intro hm; apply hc
      refine ⟨M0, fun n hn => lt_of_not_le (fun hle => hm ⟨n, hn, hle⟩)⟩
    rcases hN0 with ⟨N0, hN0⟩
    rcases hinv.2.2.1 (Nat.max N N0) with ⟨n, hn, hlo⟩
    exact ⟨n, Nat.le_trans (Nat.le_max_left _ _) hn, hlo, hN0 n (Nat.le_trans (Nat.le_max_right _ _) hn)⟩
  -- Build strictly increasing φ inductively
  let pick : Nat → Nat := Nat.rec
    (Classical.choose (hinf_in 0 0))
    (fun k prev => Classical.choose (hinf_in (k + 1) (prev + 1)))
  have hpick_spec : ∀ k : Nat,
      ofQ (bisect P lo0 hi0 k).1 ≤ u (pick k) ∧ u (pick k) < ofQ (bisect P lo0 hi0 k).2 := by
    intro k; cases k with
    | zero => exact (Classical.choose_spec (hinf_in 0 0)).2
    | succ m => exact (Classical.choose_spec (hinf_in (m + 1) (pick m + 1))).2
  have hpick_mono : StrictMonoNat pick := by
    intro k
    have h := (Classical.choose_spec (hinf_in (k + 1) (pick k + 1))).1
    exact Nat.lt_of_succ_le h
  let L := bisectLimit P lo0 hi0 h0 hp0 hnp0
  refine ⟨pick, L, hpick_mono, ?_⟩
  intro eps heps
  rcases exists_rat_between heps with ⟨epsQ, hepsQ0, hepsQ_lt⟩
  have hepsQ_pos : (0 : Q) < epsQ := by
    apply Q.lt_of_not_le; intro hle; exact not_lt_of_le (ofQ_le_ofQ hle) hepsQ0
  have hspan : 0 < hi0 - lo0 + 1 := by
    have := Q.add_le_add_right (Q.sub_nonneg_of_le h0) (1 : Q)
    rw [Q.zero_add] at this; exact Q.lt_of_lt_of_le Q.zero_lt_one this
  rcases Q.exists_inv_pow2_lt (Q.mul_pos hepsQ_pos (Q.inv_pos hspan)) with ⟨N, hN⟩
  refine ⟨N, fun k hk => ?_⟩
  have hinv := bisect_inv P lo0 hi0 h0 hp0 hnp0 N
  have hmono := bisect_mono P lo0 hi0 h0 hp0 hnp0 N k hk
  have hbnd := bisectLimit_bounds P lo0 hi0 h0 hp0 hnp0 N
  have huk := hpick_spec k
  have hu_lo : ofQ (bisect P lo0 hi0 N).1 ≤ u (pick k) := le_trans (ofQ_le_ofQ hmono.1) huk.1
  have hu_hi : u (pick k) ≤ ofQ (bisect P lo0 hi0 N).2 := le_trans huk.2.1 (ofQ_le_ofQ hmono.2)
  have hdiff_le : abs (u (pick k) - L) ≤ ofQ ((bisect P lo0 hi0 N).2 - (bisect P lo0 hi0 N).1) := by
    rw [abs_le]
    have e : ofQ ((bisect P lo0 hi0 N).2 - (bisect P lo0 hi0 N).1) =
             ofQ (bisect P lo0 hi0 N).2 - ofQ (bisect P lo0 hi0 N).1 := by
      rw [Q.sub_eq_add_neg, ofQ_add, ofQ_neg, ← sub_eq_add_neg]
    rw [e]
    refine ⟨?_, ?_⟩
    · have h1 := add_le_add hu_lo (neg_le_neg hbnd.2)
      have e2 : -(ofQ (bisect P lo0 hi0 N).2 - ofQ (bisect P lo0 hi0 N).1) =
                ofQ (bisect P lo0 hi0 N).1 + -(ofQ (bisect P lo0 hi0 N).2) := by
        rw [sub_eq_add_neg, neg_add, neg_neg, add_comm]
      rw [e2]; exact h1
    · exact add_le_add hu_hi (neg_le_neg hbnd.1)
  have hdiff_lt : (bisect P lo0 hi0 N).2 - (bisect P lo0 hi0 N).1 < epsQ := by
    rw [hinv.2.1]
    have h1 : hi0 - lo0 ≤ hi0 - lo0 + 1 :=
      Q.le_of_lt (by have := Q.add_lt_add_left Q.zero_lt_one (hi0 - lo0); rw [Q.add_zero] at this; exact this)
    have h2 := Q.mul_le_mul_of_nonneg_right h1 (Q.inv_pos (Q.pow2_pos N)).1
    have h3 := Q.mul_lt_mul_of_pos_left hN hspan
    rw [Q.mul_comm epsQ, ← Q.mul_assoc, Q.mul_inv_cancel (fun e => hspan.2 e.symm), Q.one_mul] at h3
    exact Q.lt_of_le_of_lt h2 h3
  exact lt_of_le_of_lt hdiff_le (lt_trans (ofQ_lt_ofQ hdiff_lt) hepsQ_lt)

theorem ofNat_le_ofNat {m n : Nat} (h : m ≤ n) : ofNat m ≤ ofNat n := by
  apply ofQ_le_ofQ
  change PreQ.le (PreQ.ofInt (Int.ofNat m)) (PreQ.ofInt (Int.ofNat n))
  unfold PreQ.le PreQ.ofInt; dsimp only
  rw [Int.mul_one, Int.mul_one]
  exact Int.ofNat_le.mpr h

theorem ofNat_pos {n : Nat} (h : 0 < n) : (0 : R) < ofNat n := by
  apply ofQ_lt_ofQ
  refine ⟨?_, ?_⟩
  · change PreQ.le (PreQ.ofInt 0) (PreQ.ofInt (Int.ofNat n))
    unfold PreQ.le PreQ.ofInt; dsimp only; rw [Int.mul_one, Int.mul_one]
    exact Int.ofNat_le.mpr (Nat.zero_le n)
  · intro heq
    have h1 : PreQ.eqv (PreQ.ofInt 0) (PreQ.ofInt (Int.ofNat n)) := Quotient.exact heq
    unfold PreQ.eqv PreQ.ofInt at h1; dsimp only at h1
    rw [Int.mul_one, Int.mul_one] at h1
    have h2 : (0 : Nat) = n := Int.ofNat.inj h1
    omega

end R

/-! ## Section 3: Two-Dimensional Real Normed Spaces, Modulus & Characteristic of Convexity -/

abbrev Vec2 := R × R

def vadd (x y : Vec2) : Vec2 := (x.1 + y.1, x.2 + y.2)
def vneg (x : Vec2) : Vec2 := (-x.1, -x.2)
def vsub (x y : Vec2) : Vec2 := (x.1 - y.1, x.2 - y.2)
def vsmul (c : R) (x : Vec2) : Vec2 := (c * x.1, c * x.2)
noncomputable def vhalf (x : Vec2) : Vec2 := (x.1 / 2, x.2 / 2)

/-- A norm on the two-dimensional real vector space `R × R`.
Every two-dimensional real Banach space is linearly isometric to `(R × R, N)` for some `N : Norm2D`. -/
structure Norm2D where
  val : Vec2 → R
  nonneg : ∀ x, 0 ≤ val x
  eq_zero_iff : ∀ x, val x = 0 ↔ x = (0, 0)
  smul : ∀ (c : R) (x : Vec2), val (vsmul c x) = R.abs c * val x
  triangle : ∀ x y, val (vadd x y) ≤ val x + val y

namespace Norm2D

theorem val_zero (N : Norm2D) : N.val (0, 0) = 0 := (N.eq_zero_iff (0, 0)).mpr rfl

theorem val_neg (N : Norm2D) (x : Vec2) : N.val (vneg x) = N.val x := by
  have h1 : vneg x = vsmul (-1) x := by
    unfold vneg vsmul; rw [R.neg_mul, R.neg_mul, R.one_mul, R.one_mul]
  rw [h1, N.smul, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.one_mul]

theorem val_sub_comm (N : Norm2D) (x y : Vec2) : N.val (vsub x y) = N.val (vsub y x) := by
  have h : vsub x y = vneg (vsub y x) := by
    unfold vsub vneg
    have e : ∀ a b : R, a - b = -(b - a) := fun a b => by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
    rw [e x.1 y.1, e x.2 y.2]
  rw [h, val_neg]

theorem val_sub_triangle (N : Norm2D) (x y z : Vec2) :
    N.val (vsub x z) ≤ N.val (vsub x y) + N.val (vsub y z) := by
  have h : vsub x z = vadd (vsub x y) (vsub y z) := by
    unfold vsub vadd
    have e : ∀ a b c : R, a - c = (a - b) + (b - c) := fun a b c => by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, ← R.add_assoc (-b), R.neg_add_cancel, R.zero_add]
    rw [e x.1 y.1 z.1, e x.2 y.2 z.2]
  rw [h]; exact N.triangle _ _

theorem abs_sub_le (N : Norm2D) (x y : Vec2) : R.abs (N.val x - N.val y) ≤ N.val (vsub x y) := by
  rw [R.abs_le]
  have h1 : N.val x ≤ N.val y + N.val (vsub x y) := by
    have e : x = vadd y (vsub x y) := by
      unfold vadd vsub
      have f : ∀ a b : R, a = b + (a - b) := fun a b => by
        rw [R.sub_eq_add_neg, R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      exact Prod.ext (f x.1 y.1) (f x.2 y.2)
    conv => lhs; rw [e]
    exact N.triangle _ _
  have h2 : N.val y ≤ N.val x + N.val (vsub x y) := by
    rw [val_sub_comm]
    have e : y = vadd x (vsub y x) := by
      unfold vadd vsub
      have f : ∀ a b : R, a = b + (a - b) := fun a b => by
        rw [R.sub_eq_add_neg, R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      exact Prod.ext (f y.1 x.1) (f y.2 x.2)
    conv => lhs; rw [e]
    exact N.triangle _ _
  refine ⟨?_, ?_⟩
  · have t := R.add_le_add_right h2 (-N.val y + -N.val (vsub x y))
    have e1 : N.val y + (-N.val y + -N.val (vsub x y)) = -N.val (vsub x y) := by
      rw [← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have e2 : (N.val x + N.val (vsub x y)) + (-N.val y + -N.val (vsub x y)) = N.val x - N.val y := by
      rw [R.add_comm (-N.val y), ← R.add_assoc, R.add_assoc (N.val x), R.add_neg_cancel, R.add_zero, R.sub_eq_add_neg]
    rw [e1, e2] at t; exact t
  · have t := R.add_le_add_right h1 (-N.val y)
    have e1 : (N.val y + N.val (vsub x y)) + -N.val y = N.val (vsub x y) := by
      rw [R.add_comm (N.val y), R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [e1, ← R.sub_eq_add_neg] at t; exact t

theorem val_vhalf (N : Norm2D) (x : Vec2) : N.val (vhalf x) = N.val x / 2 := by
  have h : vhalf x = vsmul (R.inv 2) x := by
    unfold vhalf vsmul; change (x.1 * R.inv 2, x.2 * R.inv 2) = (R.inv 2 * x.1, R.inv 2 * x.2)
    rw [R.mul_comm x.1, R.mul_comm x.2]
  rw [h, N.smul, R.abs_of_nonneg (R.inv_pos R.zero_lt_two).1, R.mul_comm]; rfl

theorem val_vhalf_vadd_le (N : Norm2D) {x y : Vec2} (hx : N.val x ≤ 1) (hy : N.val y ≤ 1) :
    N.val (vhalf (vadd x y)) ≤ 1 := by
  rw [val_vhalf]
  have h1 : N.val (vadd x y) ≤ 2 := by
    calc N.val (vadd x y) ≤ N.val x + N.val y := N.triangle x y
      _ ≤ 1 + 1 := R.add_le_add hx hy
      _ = 2 := R.one_add_one
  have h2 := R.mul_le_mul_of_nonneg_right h1 (R.inv_pos R.zero_lt_two).1
  rw [R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)] at h2
  exact h2

theorem val_convex_le (N : Norm2D) {x y : Vec2} {t : R} (hx : N.val x ≤ 1) (hy : N.val y ≤ 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    N.val (vadd (vsmul (1 - t) x) (vsmul t y)) ≤ 1 := by
  have h1mt : 0 ≤ 1 - t := R.sub_nonneg_of_le ht1
  calc N.val (vadd (vsmul (1 - t) x) (vsmul t y))
      ≤ N.val (vsmul (1 - t) x) + N.val (vsmul t y) := N.triangle _ _
    _ = (1 - t) * N.val x + t * N.val y := by
        rw [N.smul, N.smul, R.abs_of_nonneg h1mt, R.abs_of_nonneg ht0]
    _ ≤ (1 - t) * 1 + t * 1 := R.add_le_add (R.mul_le_mul_of_nonneg_left hx h1mt) (R.mul_le_mul_of_nonneg_left hy ht0)
    _ = 1 := by rw [R.mul_one, R.mul_one, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]

theorem exists_unit_vec (N : Norm2D) : ∃ u : Vec2, N.val u = 1 := by
  have hne : ((1 : R), (0 : R)) ≠ (0, 0) := by
    intro h; have h1 := congrArg Prod.fst h; exact R.zero_lt_one.2 h1.symm
  have hpos : 0 < N.val (1, 0) := by
    refine ⟨N.nonneg _, fun h => hne ((N.eq_zero_iff _).mp h.symm)⟩
  refine ⟨vsmul (R.inv (N.val (1, 0))) (1, 0), ?_⟩
  rw [N.smul, R.abs_of_nonneg (R.inv_pos hpos).1, R.mul_comm, R.mul_inv_cancel (fun e => hpos.2 e.symm)]

/-- The modulus of convexity `δ_N(ε)` as defined by Clarkson / Goebel:
`δ_N(ε) = inf { 1 - ‖(x + y) / 2‖ : ‖x‖ ≤ 1, ‖y‖ ≤ 1, ‖x - y‖ ≥ ε }`. -/
noncomputable def delta (N : Norm2D) (eps : R) : R :=
  R.sInf (fun t => ∃ x y : Vec2, N.val x ≤ 1 ∧ N.val y ≤ 1 ∧ eps ≤ N.val (vsub x y) ∧
                                 t = 1 - N.val (vhalf (vadd x y)))

/-- The characteristic of convexity `ε₀(N) = sup { ε ∈ [0, 2] : δ_N(ε) = 0 }`. -/
noncomputable def eps0 (N : Norm2D) : R :=
  R.sSup (fun eps => 0 ≤ eps ∧ eps ≤ 2 ∧ delta N eps = 0)

/-- The class `E_a` of two-dimensional real Banach spaces with `ε₀(E) = a`. -/
def InClassE (a : R) (N : Norm2D) : Prop := eps0 N = a

theorem delta_set_nonempty (N : Norm2D) {eps : R} (heps : eps ≤ 2) :
    ∃ t, ∃ x y : Vec2, N.val x ≤ 1 ∧ N.val y ≤ 1 ∧ eps ≤ N.val (vsub x y) ∧
                       t = 1 - N.val (vhalf (vadd x y)) := by
  rcases exists_unit_vec N with ⟨u, hu⟩
  refine ⟨1 - N.val (vhalf (vadd u (vneg u))), u, vneg u, by rw [hu]; exact R.le_refl 1, ?_, ?_, rfl⟩
  · rw [val_neg, hu]; exact R.le_refl 1
  · have hsub : vsub u (vneg u) = vsmul 2 u := by
      unfold vsub vneg vsmul
      have e : ∀ a : R, a - -a = 2 * a := fun a => by
        rw [R.sub_eq_add_neg, R.neg_neg, ← R.one_add_one, R.right_distrib, R.one_mul]
      rw [e u.1, e u.2]
    rw [hsub, N.smul, R.abs_of_nonneg R.zero_lt_two.1, hu, R.mul_one]; exact heps

theorem delta_set_bdd_below (N : Norm2D) (eps : R) :
    ∃ B, ∀ t, (∃ x y : Vec2, N.val x ≤ 1 ∧ N.val y ≤ 1 ∧ eps ≤ N.val (vsub x y) ∧
                             t = 1 - N.val (vhalf (vadd x y))) → B ≤ t := by
  refine ⟨0, fun t ⟨x, y, hx, hy, _, ht⟩ => ?_⟩
  rw [ht]; exact R.sub_nonneg_of_le (val_vhalf_vadd_le N hx hy)

theorem delta_le (N : Norm2D) {eps : R} {x y : Vec2}
    (hx : N.val x ≤ 1) (hy : N.val y ≤ 1) (hxy : eps ≤ N.val (vsub x y)) :
    delta N eps ≤ 1 - N.val (vhalf (vadd x y)) :=
  R.sInf_le (delta_set_bdd_below N eps) ⟨x, y, hx, hy, hxy, rfl⟩

theorem le_delta (N : Norm2D) {eps c : R} (heps : eps ≤ 2)
    (h : ∀ x y : Vec2, N.val x ≤ 1 → N.val y ≤ 1 → eps ≤ N.val (vsub x y) →
                       c ≤ 1 - N.val (vhalf (vadd x y))) :
    c ≤ delta N eps :=
  R.le_sInf (delta_set_nonempty N heps) (fun _ ⟨x, y, hx, hy, hxy, ht⟩ => by rw [ht]; exact h x y hx hy hxy)

theorem delta_nonneg (N : Norm2D) {eps : R} (heps : eps ≤ 2) : 0 ≤ delta N eps :=
  le_delta N heps (fun _ _ hx hy _ => R.sub_nonneg_of_le (val_vhalf_vadd_le N hx hy))

theorem delta_zero (N : Norm2D) : delta N 0 = 0 := by
  apply R.le_antisymm
  · rcases exists_unit_vec N with ⟨u, hu⟩
    have h1 : delta N 0 ≤ 1 - N.val (vhalf (vadd u u)) :=
      delta_le N (by rw [hu]; exact R.le_refl 1) (by rw [hu]; exact R.le_refl 1) (N.nonneg _)
    have huu : vhalf (vadd u u) = u := by
      unfold vhalf vadd
      have e : ∀ a : R, (a + a) / 2 = a := fun a => by
        change (a + a) * R.inv 2 = a; rw [R.right_distrib]; exact R.half_add_half a
      rw [e u.1, e u.2]
    rw [huu, hu, R.sub_self] at h1; exact h1
  · exact delta_nonneg N R.zero_lt_two.1

theorem delta_mono (N : Norm2D) {e1 e2 : R} (h12 : e1 ≤ e2) (he2 : e2 ≤ 2) :
    delta N e1 ≤ delta N e2 :=
  le_delta N he2 (fun _ _ hx hy hxy => delta_le N hx hy (R.le_trans h12 hxy))

theorem eps0_le_of_pos_above (N : Norm2D) {a : R}
    (hpos : ∀ eps : R, a < eps → eps ≤ 2 → 0 < delta N eps) :
    eps0 N ≤ a := by
  apply R.sSup_le ⟨0, R.le_refl 0, R.zero_lt_two.1, delta_zero N⟩
  intro eps ⟨_, he2, hd0⟩
  apply R.le_of_not_lt; intro hlt
  have hp := hpos eps hlt he2
  rw [hd0] at hp; exact R.lt_irrefl 0 hp

theorem le_eps0_of_delta_zero (N : Norm2D) {a : R} (ha0 : 0 ≤ a) (ha2 : a ≤ 2) (hd : delta N a = 0) :
    a ≤ eps0 N :=
  R.le_sSup ⟨2, fun _ h => h.2.1⟩ ⟨ha0, ha2, hd⟩

/-- Pullback norm along a linear isomorphism `x ↦ x.1 • w + x.2 • m`. -/
def basisMap (w m : Vec2) (p : Vec2) : Vec2 := vadd (vsmul p.1 w) (vsmul p.2 m)

theorem basisMap_add (w m p q : Vec2) :
    basisMap w m (vadd p q) = vadd (basisMap w m p) (basisMap w m q) := by
  apply Prod.ext
  · change (p.1 + q.1) * w.1 + (p.2 + q.2) * m.1 = (p.1 * w.1 + p.2 * m.1) + (q.1 * w.1 + q.2 * m.1)
    rw [R.right_distrib, R.right_distrib, R.add_assoc (p.1 * w.1), ← R.add_assoc (q.1 * w.1),
        R.add_comm (q.1 * w.1) (p.2 * m.1), R.add_assoc (p.2 * m.1), ← R.add_assoc]
  · change (p.1 + q.1) * w.2 + (p.2 + q.2) * m.2 = (p.1 * w.2 + p.2 * m.2) + (q.1 * w.2 + q.2 * m.2)
    rw [R.right_distrib, R.right_distrib, R.add_assoc (p.1 * w.2), ← R.add_assoc (q.1 * w.2),
        R.add_comm (q.1 * w.2) (p.2 * m.2), R.add_assoc (p.2 * m.2), ← R.add_assoc]

theorem basisMap_smul (w m : Vec2) (c : R) (p : Vec2) :
    basisMap w m (vsmul c p) = vsmul c (basisMap w m p) := by
  apply Prod.ext
  · change (c * p.1) * w.1 + (c * p.2) * m.1 = c * (p.1 * w.1 + p.2 * m.1)
    rw [R.left_distrib, R.mul_assoc, R.mul_assoc]
  · change (c * p.1) * w.2 + (c * p.2) * m.2 = c * (p.1 * w.2 + p.2 * m.2)
    rw [R.left_distrib, R.mul_assoc, R.mul_assoc]

theorem basisMap_sub (w m p q : Vec2) :
    basisMap w m (vsub p q) = vsub (basisMap w m p) (basisMap w m q) := by
  have h1 : vsub p q = vadd p (vsmul (-1) q) := by
    apply Prod.ext
    · change p.1 - q.1 = p.1 + (-1) * q.1; rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
    · change p.2 - q.2 = p.2 + (-1) * q.2; rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  have h2 : vsub (basisMap w m p) (basisMap w m q) = vadd (basisMap w m p) (vsmul (-1) (basisMap w m q)) := by
    apply Prod.ext
    · change (basisMap w m p).1 - (basisMap w m q).1 = (basisMap w m p).1 + (-1) * (basisMap w m q).1
      rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
    · change (basisMap w m p).2 - (basisMap w m q).2 = (basisMap w m p).2 + (-1) * (basisMap w m q).2
      rw [R.neg_mul, R.one_mul, R.sub_eq_add_neg]
  rw [h1, h2, basisMap_add, basisMap_smul]

theorem basisMap_vhalf (w m p : Vec2) :
    basisMap w m (vhalf p) = vhalf (basisMap w m p) := by
  have h1 : ∀ v : Vec2, vhalf v = vsmul (R.inv 2) v := fun v => by
    unfold vhalf vsmul; apply Prod.ext <;> (change _ * R.inv 2 = R.inv 2 * _; rw [R.mul_comm])
  rw [h1 p, h1 (basisMap w m p), basisMap_smul]

/-- If `w, m` are linearly independent in `R × R`, then `basisMap w m` is bijective and
induces a linearly isometric `Norm2D`. -/
def pullbackNorm (N : Norm2D) (w m : Vec2)
    (hind : ∀ p : Vec2, basisMap w m p = (0, 0) → p = (0, 0)) : Norm2D where
  val := fun p => N.val (basisMap w m p)
  nonneg := fun p => N.nonneg _
  eq_zero_iff := fun p => by
    constructor
    · intro h; exact hind p ((N.eq_zero_iff _).mp h)
    · intro h; rw [h]
      have hz : basisMap w m (0, 0) = (0, 0) := by
        apply Prod.ext
        · change 0 * w.1 + 0 * m.1 = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]
        · change 0 * w.2 + 0 * m.2 = 0; rw [R.zero_mul, R.zero_mul, R.add_zero]
      rw [hz]; exact val_zero N
  smul := fun c p => by rw [basisMap_smul, N.smul]
  triangle := fun p q => by rw [basisMap_add]; exact N.triangle _ _

theorem basisMap_surj (w m : Vec2)
    (hind : ∀ p : Vec2, basisMap w m p = (0, 0) → p = (0, 0)) (z : Vec2) :
    ∃ p : Vec2, basisMap w m p = z := by
  let det := w.1 * m.2 - m.1 * w.2
  have hdet : det ≠ 0 := by
    intro hd
    have hp : basisMap w m (m.2, -w.2) = (0, 0) := by
      apply Prod.ext
      · change m.2 * w.1 + (-w.2) * m.1 = 0
        rw [R.mul_comm m.2 w.1, R.neg_mul, R.mul_comm w.2 m.1, ← R.sub_eq_add_neg]; exact hd
      · change m.2 * w.2 + (-w.2) * m.2 = 0
        rw [R.neg_mul, R.mul_comm w.2 m.2, R.add_neg_cancel]
    have hq : basisMap w m (-m.1, w.1) = (0, 0) := by
      apply Prod.ext
      · change (-m.1) * w.1 + w.1 * m.1 = 0
        rw [R.neg_mul, R.mul_comm m.1 w.1, R.neg_add_cancel]
      · change (-m.1) * w.2 + w.1 * m.2 = 0
        rw [R.add_comm, R.neg_mul, ← R.sub_eq_add_neg]; exact hd
    have hp0 := hind _ hp
    have hq0 := hind _ hq
    have hw1 : w.1 = 0 := congrArg Prod.snd hq0
    have hw2 : w.2 = 0 := by
      have := congrArg Prod.snd hp0; dsimp only at this
      have := congrArg Neg.neg this; rw [R.neg_neg, R.neg_zero] at this; exact this
    have hw0 : basisMap w m (1, 0) = (0, 0) := by
      apply Prod.ext
      · change 1 * w.1 + 0 * m.1 = 0; rw [hw1, R.mul_zero, R.zero_mul, R.add_zero]
      · change 1 * w.2 + 0 * m.2 = 0; rw [hw2, R.mul_zero, R.zero_mul, R.add_zero]
    have h10 := hind _ hw0
    exact R.zero_lt_one.2 (congrArg Prod.fst h10).symm
  let u := (z.1 * m.2 - m.1 * z.2) / det
  let v := (w.1 * z.2 - z.1 * w.2) / det
  refine ⟨(u, v), ?_⟩
  apply Prod.ext
  · change ((z.1 * m.2 - m.1 * z.2) * R.inv det) * w.1 + ((w.1 * z.2 - z.1 * w.2) * R.inv det) * m.1 = z.1
    have hnum : (z.1 * m.2 - m.1 * z.2) * w.1 + (w.1 * z.2 - z.1 * w.2) * m.1 = z.1 * det := by
      simp only [R.sub_eq_add_neg, R.right_distrib, R.neg_mul]
      have t1 : z.1 * m.2 * w.1 = z.1 * (w.1 * m.2) := by rw [R.mul_assoc, R.mul_comm m.2 w.1]
      have t2 : -(m.1 * z.2 * w.1) + w.1 * z.2 * m.1 = 0 := by
        have e : m.1 * z.2 * w.1 = w.1 * z.2 * m.1 := by rw [R.mul_comm m.1 z.2, R.mul_assoc, R.mul_comm m.1 w.1, ← R.mul_assoc, R.mul_comm z.2 w.1]
        rw [e, R.neg_add_cancel]
      have t3 : -(z.1 * w.2 * m.1) = -(z.1 * (m.1 * w.2)) := by rw [R.mul_assoc, R.mul_comm w.2 m.1]
      rw [t1, t3, R.add_assoc (z.1 * (w.1 * m.2)), ← R.add_assoc (-(m.1 * z.2 * w.1)), t2, R.zero_add]
      dsimp only [det]; rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    calc ((z.1 * m.2 - m.1 * z.2) * R.inv det) * w.1 + ((w.1 * z.2 - z.1 * w.2) * R.inv det) * m.1
        = ((z.1 * m.2 - m.1 * z.2) * w.1 + (w.1 * z.2 - z.1 * w.2) * m.1) * R.inv det := by
            rw [R.right_distrib]; congr 1 <;> (rw [R.mul_assoc, R.mul_comm (R.inv det), ← R.mul_assoc])
      _ = (z.1 * det) * R.inv det := by rw [hnum]
      _ = z.1 := by rw [R.mul_assoc, R.mul_inv_cancel hdet, R.mul_one]
  · change ((z.1 * m.2 - m.1 * z.2) * R.inv det) * w.2 + ((w.1 * z.2 - z.1 * w.2) * R.inv det) * m.2 = z.2
    have hnum : (z.1 * m.2 - m.1 * z.2) * w.2 + (w.1 * z.2 - z.1 * w.2) * m.2 = z.2 * det := by
      simp only [R.sub_eq_add_neg, R.right_distrib, R.neg_mul]
      have t1 : z.1 * m.2 * w.2 + -(z.1 * w.2 * m.2) = 0 := by
        have e : z.1 * m.2 * w.2 = z.1 * w.2 * m.2 := by rw [R.mul_assoc, R.mul_comm m.2 w.2, ← R.mul_assoc]
        rw [e, R.add_neg_cancel]
      have t2 : -(m.1 * z.2 * w.2) = -(z.2 * (m.1 * w.2)) := by rw [R.mul_comm m.1 z.2, R.mul_assoc, R.mul_comm m.1 w.2]
      have t3 : w.1 * z.2 * m.2 = z.2 * (w.1 * m.2) := by rw [R.mul_comm w.1 z.2, R.mul_assoc]
      rw [t2, t3]
      calc (z.1 * m.2 * w.2 + -(z.2 * (m.1 * w.2))) + (z.2 * (w.1 * m.2) + -(z.1 * w.2 * m.2))
          = (z.1 * m.2 * w.2 + -(z.1 * w.2 * m.2)) + (z.2 * (w.1 * m.2) + -(z.2 * (m.1 * w.2))) := by
              rw [R.add_comm (z.2 * (w.1 * m.2)), R.add_assoc (z.1 * m.2 * w.2),
                  ← R.add_assoc (-(z.2 * (m.1 * w.2))), R.add_comm (-(z.2 * (m.1 * w.2))) (-(z.1 * w.2 * m.2)),
                  R.add_assoc (-(z.1 * w.2 * m.2)), ← R.add_assoc (z.1 * m.2 * w.2), R.add_comm (-(z.2 * (m.1 * w.2)))]
        _ = 0 + (z.2 * (w.1 * m.2) + -(z.2 * (m.1 * w.2))) := by rw [t1]
        _ = z.2 * (w.1 * m.2) + -(z.2 * (m.1 * w.2)) := R.zero_add _
        _ = z.2 * det := by dsimp only [det]; rw [R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    calc ((z.1 * m.2 - m.1 * z.2) * R.inv det) * w.2 + ((w.1 * z.2 - z.1 * w.2) * R.inv det) * m.2
        = ((z.1 * m.2 - m.1 * z.2) * w.2 + (w.1 * z.2 - z.1 * w.2) * m.2) * R.inv det := by
            rw [R.right_distrib]; congr 1 <;> (rw [R.mul_assoc, R.mul_comm (R.inv det), ← R.mul_assoc])
      _ = (z.2 * det) * R.inv det := by rw [hnum]
      _ = z.2 := by rw [R.mul_assoc, R.mul_inv_cancel hdet, R.mul_one]

theorem delta_pullback (N : Norm2D) (w m : Vec2)
    (hind : ∀ p : Vec2, basisMap w m p = (0, 0) → p = (0, 0)) (eps : R) :
    delta (pullbackNorm N w m hind) eps = delta N eps := by
  unfold delta
  congr 1; funext t; apply propext
  constructor
  · rintro ⟨p, q, hp, hq, hpq, ht⟩
    refine ⟨basisMap w m p, basisMap w m q, hp, hq, ?_, ?_⟩
    · rw [← basisMap_sub]; exact hpq
    · rw [← basisMap_add, ← basisMap_vhalf]; exact ht
  · rintro ⟨x, y, hx, hy, hxy, ht⟩
    rcases basisMap_surj w m hind x with ⟨p, rfl⟩
    rcases basisMap_surj w m hind y with ⟨q, rfl⟩
    refine ⟨p, q, hx, hy, ?_, ?_⟩
    · change eps ≤ N.val (basisMap w m (vsub p q)); rw [basisMap_sub]; exact hxy
    · change t = 1 - N.val (basisMap w m (vhalf (vadd p q))); rw [basisMap_vhalf, basisMap_add]; exact ht

theorem eps0_pullback (N : Norm2D) (w m : Vec2)
    (hind : ∀ p : Vec2, basisMap w m p = (0, 0) → p = (0, 0)) :
    eps0 (pullbackNorm N w m hind) = eps0 N := by
  unfold eps0
  congr 1; funext eps; rw [delta_pullback]

/-! ### Equivalence of norms on `R × R` and existence of an attaining flat chord -/

theorem norm_le_linf (N : Norm2D) (x : Vec2) :
    N.val x ≤ (N.val (1, 0) + N.val (0, 1)) * R.max (R.abs x.1) (R.abs x.2) := by
  have hx : x = vadd (vsmul x.1 (1, 0)) (vsmul x.2 (0, 1)) := by
    unfold vadd vsmul; rw [R.mul_one, R.mul_zero, R.mul_zero, R.mul_one, R.add_zero, R.zero_add]
  conv => lhs; rw [hx]
  calc N.val (vadd (vsmul x.1 (1, 0)) (vsmul x.2 (0, 1)))
      ≤ N.val (vsmul x.1 (1, 0)) + N.val (vsmul x.2 (0, 1)) := N.triangle _ _
    _ = R.abs x.1 * N.val (1, 0) + R.abs x.2 * N.val (0, 1) := by rw [N.smul, N.smul]
    _ ≤ R.max (R.abs x.1) (R.abs x.2) * N.val (1, 0) + R.max (R.abs x.1) (R.abs x.2) * N.val (0, 1) :=
        R.add_le_add (R.mul_le_mul_of_nonneg_right (R.le_max_left _ _) (N.nonneg _))
                     (R.mul_le_mul_of_nonneg_right (R.le_max_right _ _) (N.nonneg _))
    _ = (N.val (1, 0) + N.val (0, 1)) * R.max (R.abs x.1) (R.abs x.2) := by
        rw [← R.left_distrib, R.mul_comm]

theorem norm_tendsto (N : Norm2D) {u1 u2 : Nat → R} {L1 L2 : R}
    (h1 : R.Tendsto u1 L1) (h2 : R.Tendsto u2 L2) :
    R.Tendsto (fun n => N.val (u1 n, u2 n)) (N.val (L1, L2)) := by
  intro eps heps
  let C := N.val (1, 0) + N.val (0, 1) + 1
  have hC : 0 < C := R.lt_of_le_of_lt (R.add_le_add (N.nonneg _) (N.nonneg _) |> fun t => by rw [R.add_zero] at t; exact t)
                                      (by have := R.add_lt_add_left R.zero_lt_one (N.val (1, 0) + N.val (0, 1)); rw [R.add_zero] at this; exact this)
  rcases h1 (eps / C) (R.div_pos heps hC) with ⟨N1, hN1⟩
  rcases h2 (eps / C) (R.div_pos heps hC) with ⟨N2, hN2⟩
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1' := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2' := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hmax : R.max (R.abs (u1 n - L1)) (R.abs (u2 n - L2)) < eps / C := by
    unfold R.max; split; exact h2'; exact h1'
  have hstep : N.val (vsub (u1 n, u2 n) (L1, L2)) ≤ C * R.max (R.abs (u1 n - L1)) (R.abs (u2 n - L2)) := by
    have hleC : N.val (1, 0) + N.val (0, 1) ≤ C :=
      R.le_of_lt (by have := R.add_lt_add_left R.zero_lt_one (N.val (1, 0) + N.val (0, 1)); rw [R.add_zero] at this; exact this)
    exact R.le_trans (norm_le_linf N (vsub (u1 n, u2 n) (L1, L2)))
                     (R.mul_le_mul_of_nonneg_right hleC (R.le_trans (R.abs_nonneg _) (R.le_max_left _ _)))
  have hlt : C * R.max (R.abs (u1 n - L1)) (R.abs (u2 n - L2)) < eps := by
    have t := R.mul_lt_mul_of_pos_left hmax hC
    rw [R.mul_comm C (eps / C), R.div_mul_cancel (fun e => hC.2 e.symm)] at t; exact t
  exact R.lt_of_le_of_lt (R.le_trans (abs_sub_le N (u1 n, u2 n) (L1, L2)) hstep) hlt

theorem exists_linf_le_C_norm (N : Norm2D) :
    ∃ M : R, 0 < M ∧ ∀ x : Vec2, R.max (R.abs x.1) (R.abs x.2) ≤ M * N.val x := by
  have hm : ∃ m : R, 0 < m ∧ ∀ x : Vec2, R.max (R.abs x.1) (R.abs x.2) = 1 → m ≤ N.val x := by
    apply Classical.byContradiction
    intro hc
    have hex : ∀ n : Nat, ∃ x : Vec2, R.max (R.abs x.1) (R.abs x.2) = 1 ∧ N.val x < R.inv (R.ofNat (n + 1)) := by
      intro n
      have hpos : (0 : R) < R.inv (R.ofNat (n + 1)) := R.inv_pos (R.ofNat_pos (Nat.succ_pos n))
      apply Classical.byContradiction; intro hnot; apply hc
      refine ⟨R.inv (R.ofNat (n + 1)), hpos, fun x hx => R.le_of_not_lt (fun hlt => hnot ⟨x, hx, hlt⟩)⟩
    let xs : Nat → Vec2 := fun n => Classical.choose (hex n)
    have hxs : ∀ n : Nat, R.max (R.abs (xs n).1) (R.abs (xs n).2) = 1 ∧ N.val (xs n) < R.inv (R.ofNat (n + 1)) :=
      fun n => Classical.choose_spec (hex n)
    have hb1 : ∀ n : Nat, R.abs (xs n).1 ≤ 1 := fun n => R.le_trans (R.le_max_left _ _) (by rw [(hxs n).1]; exact R.le_refl 1)
    rcases R.bolzano_weierstrass_1d (fun n => (xs n).1) 1 hb1 with ⟨φ1, L1, hφ1, hL1⟩
    have hb2 : ∀ n : Nat, R.abs (xs (φ1 n)).2 ≤ 1 := fun n => R.le_trans (R.le_max_right _ _) (by rw [(hxs (φ1 n)).1]; exact R.le_refl 1)
    rcases R.bolzano_weierstrass_1d (fun n => (xs (φ1 n)).2) 1 hb2 with ⟨φ2, L2, hφ2, hL2⟩
    let φ : Nat → Nat := fun n => φ1 (φ2 n)
    have hφ : R.StrictMonoNat φ := R.strictMonoNat_comp hφ1 hφ2
    have hL1' : R.Tendsto (fun n => (xs (φ n)).1) L1 := R.tendsto_subseq hL1 hφ2
    have hNlim : R.Tendsto (fun n => N.val (xs (φ n))) (N.val (L1, L2)) := norm_tendsto N hL1' hL2
    have hNL0 : N.val (L1, L2) = 0 := by
      apply R.le_antisymm _ (N.nonneg _)
      apply R.le_of_not_lt; intro hpos
      rcases hNlim (N.val (L1, L2) / 2) (R.half_pos hpos) with ⟨N0, hN0⟩
      rcases R.exists_nat_gt (2 / N.val (L1, L2)) with ⟨K, hK⟩
      let k := Nat.max N0 K
      have hk1 := (R.abs_le.mp (R.le_of_lt (hN0 k (Nat.le_max_left _ _)))).1
      have hlb : N.val (L1, L2) / 2 ≤ N.val (xs (φ k)) := by
        have t := R.add_le_add_right hk1 (N.val (L1, L2))
        rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at t
        have e : -(N.val (L1, L2) / 2) + N.val (L1, L2) = N.val (L1, L2) / 2 := by
          conv => lhs; rhs; rw [← R.half_add_half (N.val (L1, L2))]
          rw [← R.add_assoc, R.neg_add_cancel, R.zero_add]
        rw [e] at t; exact t
      have hub : N.val (xs (φ k)) < R.inv (R.ofNat (φ k + 1)) := (hxs (φ k)).2
      have hK_le : R.ofNat K ≤ R.ofNat (φ k + 1) :=
        R.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right N0 K) (Nat.le_trans (R.strictMonoNat_ge φ hφ k) (Nat.le_succ _)))
      have hinv_lt : R.inv (R.ofNat (φ k + 1)) < N.val (L1, L2) / 2 := by
        have h2d : 2 / N.val (L1, L2) < R.ofNat (φ k + 1) := R.lt_of_lt_of_le hK hK_le
        have hpos_phi : (0 : R) < R.ofNat (φ k + 1) := R.lt_trans (R.div_pos R.zero_lt_two hpos) h2d
        have t := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_left h2d (R.half_pos hpos)) (R.inv_pos hpos_phi)
        have e1 : (N.val (L1, L2) / 2) * (2 / N.val (L1, L2)) = 1 := by
          change (N.val (L1, L2) * R.inv 2) * (2 * R.inv (N.val (L1, L2))) = 1
          rw [R.mul_assoc, ← R.mul_assoc (R.inv 2), R.mul_comm (R.inv 2) 2,
              R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.one_mul,
              R.mul_inv_cancel (fun e => hpos.2 e.symm)]
        rw [e1, R.one_mul, R.mul_assoc, R.mul_inv_cancel (fun e => hpos_phi.2 e.symm), R.mul_one] at t
        exact t
      exact R.not_lt_of_le hlb (R.lt_trans hub hinv_lt)
    have hL00 := (N.eq_zero_iff (L1, L2)).mp hNL0
    have hL10 : L1 = 0 := congrArg Prod.fst hL00
    have hL20 : L2 = 0 := congrArg Prod.snd hL00
    rw [hL10] at hL1'; rw [hL20] at hL2
    rcases hL1' (1 / 2) (R.half_pos R.zero_lt_one) with ⟨N1, hN1⟩
    rcases hL2 (1 / 2) (R.half_pos R.zero_lt_one) with ⟨N2, hN2⟩
    let k := Nat.max N1 N2
    have h1 := hN1 k (Nat.le_max_left _ _); rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero] at h1
    have h2 := hN2 k (Nat.le_max_right _ _); rw [R.sub_eq_add_neg, R.neg_zero, R.add_zero] at h2
    have hmax_lt : R.max (R.abs (xs (φ k)).1) (R.abs (xs (φ k)).2) < 1 := by
      have hhalf : (1 : R) / 2 < 1 := by
        have := R.add_lt_add_left (R.half_pos R.zero_lt_one) (1 / 2)
        rw [R.add_zero, R.half_add_half] at this; exact this
      unfold R.max; split; exact R.lt_trans h2 hhalf; exact R.lt_trans h1 hhalf
    rw [(hxs (φ k)).1] at hmax_lt
    exact R.lt_irrefl 1 hmax_lt
  rcases hm with ⟨m, hmpos, hmle⟩
  refine ⟨R.inv m, R.inv_pos hmpos, fun x => ?_⟩
  let r := R.max (R.abs x.1) (R.abs x.2)
  change r ≤ R.inv m * N.val x
  by_cases hr0 : r = 0
  · rw [hr0]; exact R.mul_nonneg (R.inv_pos hmpos).1 (N.nonneg x)
  · have hrpos : 0 < r := ⟨R.le_trans (R.abs_nonneg _) (R.le_max_left _ _), fun e => hr0 e.symm⟩
    have hunit : R.max (R.abs (vsmul (R.inv r) x).1) (R.abs (vsmul (R.inv r) x).2) = 1 := by
      unfold vsmul; simp only [R.abs_mul, R.abs_of_nonneg (R.inv_pos hrpos).1]
      have hmax_mul : R.max (R.inv r * R.abs x.1) (R.inv r * R.abs x.2) = R.inv r * r := by
        apply R.le_antisymm
        · exact R.max_le (R.mul_le_mul_of_nonneg_left (R.le_max_left _ _) (R.inv_pos hrpos).1)
                         (R.mul_le_mul_of_nonneg_left (R.le_max_right _ _) (R.inv_pos hrpos).1)
        · by_cases h12 : R.abs x.1 ≤ R.abs x.2
          · have hr : r = R.abs x.2 := by dsimp only [r]; unfold R.max; simp [h12]
            rw [hr]; exact R.le_max_right _ _
          · have hr : r = R.abs x.1 := by dsimp only [r]; unfold R.max; simp [h12]
            rw [hr]; exact R.le_max_left _ _
      rw [hmax_mul, R.mul_comm, R.mul_inv_cancel hr0]
    have h1 := hmle (vsmul (R.inv r) x) hunit
    rw [N.smul, R.abs_of_nonneg (R.inv_pos hrpos).1] at h1
    have h2 := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left h1 hrpos.1) (R.inv_pos hmpos).1
    have e1 : r * m * R.inv m = r := by rw [R.mul_assoc, R.mul_inv_cancel (fun e => hmpos.2 e.symm), R.mul_one]
    have e2 : r * (R.inv r * N.val x) * R.inv m = R.inv m * N.val x := by
      rw [← R.mul_assoc r (R.inv r), R.mul_inv_cancel hr0, R.one_mul, R.mul_comm]
    rw [e1, e2] at h2; exact h2

theorem exists_attaining_flat_chord (N : Norm2D) {a : R} (ha0 : 0 < a) (ha2 : a < 2) (hE : eps0 N = a) :
    ∃ x y : Vec2, N.val x ≤ 1 ∧ N.val y ≤ 1 ∧ N.val (vsub x y) = a ∧ N.val (vhalf (vadd x y)) = 1 := by
  -- For each n : Nat, pick eps_n = a - a / (n + 2) < a, so delta N eps_n = 0!
  -- Hence ∃ x_n, y_n with N x_n ≤ 1, N y_n ≤ 1, N (x_n - y_n) ≥ eps_n, 1 - N((x_n+y_n)/2) < 1/(n+1).
  have hdelta_lt : ∀ eps : R, 0 ≤ eps → eps < a → delta N eps = 0 := by
    intro eps he0 hea
    -- Since eps < a = eps0 N, there exists eps' > eps with delta N eps' = 0!
    have hex : ∃ e' : R, eps ≤ e' ∧ e' ≤ 2 ∧ delta N e' = 0 := by
      apply Classical.byContradiction; intro hc
      have hsup : eps0 N ≤ eps := R.sSup_le ⟨0, R.le_refl 0, R.zero_lt_two.1, delta_zero N⟩ (fun e ⟨_, he2, hd0⟩ =>
        R.le_of_not_lt (fun hlt => hc ⟨e, hlt.1, he2, hd0⟩))
      rw [hE] at hsup; exact R.not_lt_of_le hsup hea
    rcases hex with ⟨e', hee', he'2, hde'⟩
    apply R.le_antisymm
    · rw [← hde']; exact delta_mono N hee' he'2
    · exact delta_nonneg N (R.le_trans hee' he'2)
  have hpair : ∀ n : Nat, ∃ p : Vec2 × Vec2,
      N.val p.1 ≤ 1 ∧ N.val p.2 ≤ 1 ∧
      a - a / R.ofNat (n + 2) ≤ N.val (vsub p.1 p.2) ∧
      1 - N.val (vhalf (vadd p.1 p.2)) < R.inv (R.ofNat (n + 1)) := by
    intro n
    have hn2_pos : (0 : R) < R.ofNat (n + 2) := R.ofNat_pos (by omega)
    have hn2_ge1 : (1 : R) ≤ R.ofNat (n + 2) := by
      change R.ofNat 1 ≤ R.ofNat (n + 2); exact R.ofNat_le_ofNat (by omega)
    have hn1_pos : (0 : R) < R.ofNat (n + 1) := R.ofNat_pos (Nat.succ_pos n)
    let e := a - a / R.ofNat (n + 2)
    have he_lt : e < a := by
      have hpos := R.div_pos ha0 hn2_pos
      have t := R.add_lt_add_left hpos e
      rw [R.add_zero] at t
      have eq1 : e + a / R.ofNat (n + 2) = a := by
        dsimp only [e]; rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [eq1] at t; exact t
    have he_nonneg : 0 ≤ e := by
      apply R.sub_nonneg_of_le
      rw [R.div_le_iff hn2_pos]
      have t := R.mul_le_mul_of_nonneg_left hn2_ge1 ha0.1
      rw [R.mul_one] at t; exact t
    have hde : delta N e = 0 := hdelta_lt e he_nonneg he_lt
    apply Classical.byContradiction; intro hc
    have hlb : R.inv (R.ofNat (n + 1)) ≤ delta N e :=
      le_delta N (R.le_trans he_lt.1 ha2.1) (fun x y hx hy hxy => R.le_of_not_lt (fun hlt => hc ⟨(x, y), hx, hy, hxy, hlt⟩))
    rw [hde] at hlb
    exact R.not_lt_of_le hlb (R.inv_pos hn1_pos)
  let seq : Nat → Vec2 × Vec2 := fun n => Classical.choose (hpair n)
  have hseq : ∀ n : Nat,
      N.val (seq n).1 ≤ 1 ∧ N.val (seq n).2 ≤ 1 ∧
      a - a / R.ofNat (n + 2) ≤ N.val (vsub (seq n).1 (seq n).2) ∧
      1 - N.val (vhalf (vadd (seq n).1 (seq n).2)) < R.inv (R.ofNat (n + 1)) :=
    fun n => Classical.choose_spec (hpair n)
  rcases exists_linf_le_C_norm N with ⟨M, hMpos, hM⟩
  have hb_x1 : ∀ n, R.abs (seq n).1.1 ≤ M := fun n =>
    R.le_trans (R.le_max_left _ _) (R.le_trans (hM (seq n).1) (by have := R.mul_le_mul_of_nonneg_left (hseq n).1 hMpos.1; rw [R.mul_one] at this; exact this))
  rcases R.bolzano_weierstrass_1d (fun n => (seq n).1.1) M hb_x1 with ⟨φ1, x1, hφ1, hx1⟩
  have hb_x2 : ∀ n, R.abs (seq (φ1 n)).1.2 ≤ M := fun n =>
    R.le_trans (R.le_max_right _ _) (R.le_trans (hM (seq (φ1 n)).1) (by have := R.mul_le_mul_of_nonneg_left (hseq (φ1 n)).1 hMpos.1; rw [R.mul_one] at this; exact this))
  rcases R.bolzano_weierstrass_1d (fun n => (seq (φ1 n)).1.2) M hb_x2 with ⟨φ2, x2, hφ2, hx2⟩
  let ψ2 := fun n => φ1 (φ2 n)
  have hψ2 : R.StrictMonoNat ψ2 := R.strictMonoNat_comp hφ1 hφ2
  have hb_y1 : ∀ n, R.abs (seq (ψ2 n)).2.1 ≤ M := fun n =>
    R.le_trans (R.le_max_left _ _) (R.le_trans (hM (seq (ψ2 n)).2) (by have := R.mul_le_mul_of_nonneg_left (hseq (ψ2 n)).2.1 hMpos.1; rw [R.mul_one] at this; exact this))
  rcases R.bolzano_weierstrass_1d (fun n => (seq (ψ2 n)).2.1) M hb_y1 with ⟨φ3, y1, hφ3, hy1⟩
  let ψ3 := fun n => ψ2 (φ3 n)
  have hψ3 : R.StrictMonoNat ψ3 := R.strictMonoNat_comp hψ2 hφ3
  have hb_y2 : ∀ n, R.abs (seq (ψ3 n)).2.2 ≤ M := fun n =>
    R.le_trans (R.le_max_right _ _) (R.le_trans (hM (seq (ψ3 n)).2) (by have := R.mul_le_mul_of_nonneg_left (hseq (ψ3 n)).2.1 hMpos.1; rw [R.mul_one] at this; exact this))
  rcases R.bolzano_weierstrass_1d (fun n => (seq (ψ3 n)).2.2) M hb_y2 with ⟨φ4, y2, hφ4, hy2⟩
  let φ := fun n => ψ3 (φ4 n)
  have hφ : R.StrictMonoNat φ := R.strictMonoNat_comp hψ3 hφ4
  have hx1' : R.Tendsto (fun n => (seq (φ n)).1.1) x1 := R.tendsto_subseq (R.tendsto_subseq (R.tendsto_subseq hx1 hφ2) hφ3) hφ4
  have hx2' : R.Tendsto (fun n => (seq (φ n)).1.2) x2 := R.tendsto_subseq (R.tendsto_subseq hx2 hφ3) hφ4
  have hy1' : R.Tendsto (fun n => (seq (φ n)).2.1) y1 := R.tendsto_subseq hy1 hφ4
  have hy2' : R.Tendsto (fun n => (seq (φ n)).2.2) y2 := hy2
  -- Helper: Tendsto preserves ≤ B and ≥ B
  have tendsto_le : ∀ {u : Nat → R} {L B : R}, R.Tendsto u L → (∀ n, u n ≤ B) → L ≤ B := by
    intro u L B hu hB
    apply R.le_of_not_lt; intro hBL
    rcases hu (L - B) (R.sub_pos_of_lt hBL) with ⟨N0, hN0⟩
    have h1 := (R.abs_le.mp (R.le_of_lt (hN0 N0 (Nat.le_refl N0)))).1
    have h2 : B < u N0 := by
      have t := R.add_lt_add_right (R.lt_of_le_of_lt (R.le_refl _) (by
        have hlt := hN0 N0 (Nat.le_refl N0)
        have hm := (R.abs_le.mp (R.le_of_lt hlt)).1
        -- Wait: abs (u N0 - L) < L - B => -(L - B) < u N0 - L => B < u N0
        have hlt2 : -(L - B) < u N0 - L := by
          apply R.lt_of_not_le; intro hle
          have hneg : L - u N0 ≥ L - B := by
            have := R.neg_le_neg hle; rw [R.neg_neg] at this
            have e : -(u N0 - L) = L - u N0 := by rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
            rw [e] at this; exact this
          have habs : L - u N0 ≤ R.abs (u N0 - L) := by rw [R.abs_sub_comm]; exact R.le_abs_self _
          exact R.not_lt_of_le (R.le_trans hneg habs) hlt
        exact hlt2)) L
      have e1 : -(L - B) + L = B := by rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-L), R.add_assoc, R.neg_add_cancel, R.add_zero]
      have e2 : (u N0 - L) + L = u N0 := by rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
      rw [e1, e2] at t; exact t
    exact R.not_lt_of_le (hB N0) h2
  have hx_le1 : N.val (x1, x2) ≤ 1 := tendsto_le (norm_tendsto N hx1' hx2') (fun n => (hseq (φ n)).1)
  have hy_le1 : N.val (y1, y2) ≤ 1 := tendsto_le (norm_tendsto N hy1' hy2') (fun n => (hseq (φ n)).2.1)
  -- Tendsto for difference and midpoint
  have tendsto_sub : ∀ {u v : Nat → R} {Lu Lv : R}, R.Tendsto u Lu → R.Tendsto v Lv → R.Tendsto (fun n => u n - v n) (Lu - Lv) := by
    intro u v Lu Lv hu hv eps heps
    rcases hu (eps / 2) (R.half_pos heps) with ⟨N1, hN1⟩
    rcases hv (eps / 2) (R.half_pos heps) with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have e : (u n - v n) - (Lu - Lv) = (u n - Lu) + (Lv - v n) := by
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_assoc (u n), ← R.add_assoc (-v n), R.add_comm (-v n) (-Lu), R.add_assoc (-Lu), ← R.add_assoc, R.add_comm (-v n) Lv]
    rw [e]
    have h2' : R.abs (Lv - v n) < eps / 2 := by rw [R.abs_sub_comm]; exact h2
    have h3 := R.add_lt_add h1 h2'
    rw [R.half_add_half] at h3
    exact R.lt_of_le_of_lt (R.abs_add_le _ _) h3
  have tendsto_mid : ∀ {u v : Nat → R} {Lu Lv : R}, R.Tendsto u Lu → R.Tendsto v Lv → R.Tendsto (fun n => (u n + v n) / 2) ((Lu + Lv) / 2) := by
    intro u v Lu Lv hu hv eps heps
    rcases hu eps heps with ⟨N1, hN1⟩
    rcases hv eps heps with ⟨N2, hN2⟩
    refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    have e : (u n + v n) / 2 - (Lu + Lv) / 2 = ((u n - Lu) + (v n - Lv)) / 2 := by
      change (u n + v n) * R.inv 2 + -((Lu + Lv) * R.inv 2) = ((u n + -Lu) + (v n + -Lv)) * R.inv 2
      rw [← R.neg_mul, ← R.right_distrib, R.neg_add]
      congr 1
      rw [R.add_assoc (u n), ← R.add_assoc (v n), R.add_comm (v n) (-Lu), R.add_assoc (-Lu), ← R.add_assoc]
    rw [e]; change R.abs (((u n - Lu) + (v n - Lv)) * R.inv 2) < eps
    rw [R.abs_mul, R.abs_of_nonneg (R.inv_pos R.zero_lt_two).1]
    have hsum : R.abs ((u n - Lu) + (v n - Lv)) < eps + eps :=
      R.lt_of_le_of_lt (R.abs_add_le _ _) (R.add_lt_add h1 h2)
    have hmul := R.mul_lt_mul_of_pos_right hsum (R.inv_pos R.zero_lt_two)
    rw [R.right_distrib] at hmul
    change R.abs ((u n - Lu) + (v n - Lv)) * R.inv 2 < eps / 2 + eps / 2 at hmul
    rw [R.half_add_half] at hmul; exact hmul
  have hdiff_lim := norm_tendsto N (tendsto_sub hx1' hy1') (tendsto_sub hx2' hy2')
  have hmid_lim := norm_tendsto N (tendsto_mid hx1' hy1') (tendsto_mid hx2' hy2')
  -- Prove N (x - y) ≥ a
  have hdiff_ge : a ≤ N.val (vsub (x1, x2) (y1, y2)) := by
    apply R.le_of_not_lt; intro hlt
    let g := a - N.val (vsub (x1, x2) (y1, y2))
    have hg : 0 < g := R.sub_pos_of_lt hlt
    rcases hdiff_lim (g / 2) (R.half_pos hg) with ⟨N0, hN0⟩
    rcases R.exists_nat_gt (2 * a / g) with ⟨K, hK⟩
    let k := Nat.max N0 K
    have h1 := (R.abs_le.mp (R.le_of_lt (hN0 k (Nat.le_max_left _ _)))).2
    have hub : N.val (vsub (seq (φ k)).1 (seq (φ k)).2) ≤ N.val (vsub (x1, x2) (y1, y2)) + g / 2 := by
      change N.val (vsub (seq (φ k)).1 (seq (φ k)).2) - N.val (vsub (x1, x2) (y1, y2)) ≤ g / 2 at h1
      have t := R.add_le_add_right h1 (N.val (vsub (x1, x2) (y1, y2)))
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm (g / 2)] at t; exact t
    have hlb : a - a / R.ofNat (φ k + 2) ≤ N.val (vsub (seq (φ k)).1 (seq (φ k)).2) := (hseq (φ k)).2.2.1
    have hK_le : R.ofNat K ≤ R.ofNat (φ k + 2) :=
      R.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right N0 K) (Nat.le_trans (R.strictMonoNat_ge φ hφ k) (by omega)))
    have hdiv_lt : a / R.ofNat (φ k + 2) < g / 2 := by
      have h2ag : 2 * a / g < R.ofNat (φ k + 2) := R.lt_of_lt_of_le hK hK_le
      have hpos_phi : (0 : R) < R.ofNat (φ k + 2) := R.lt_trans (R.div_pos (R.mul_pos R.zero_lt_two ha0) hg) h2ag
      rw [R.div_lt_iff hpos_phi]
      have t := R.mul_lt_mul_of_pos_left h2ag (R.half_pos hg)
      have e1 : (g / 2) * (2 * a / g) = a := by
        change (g * R.inv 2) * ((2 * a) * R.inv g) = a
        rw [R.mul_assoc, ← R.mul_assoc (R.inv 2), ← R.mul_assoc (R.inv 2) 2 a,
            R.mul_comm (R.inv 2) 2, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.one_mul,
            R.mul_comm a (R.inv g), ← R.mul_assoc g, R.mul_inv_cancel (fun e => hg.2 e.symm), R.one_mul]
      rw [e1] at t; exact t
    have hcomb : a - g / 2 < a - a / R.ofNat (φ k + 2) := by
      have t := R.add_lt_add_left (R.lt_of_sub_pos (by
        have := R.sub_pos_of_lt hdiv_lt
        have e : (-(a / R.ofNat (φ k + 2))) - (-(g / 2)) = g / 2 - a / R.ofNat (φ k + 2) := by
          rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
        rw [e]; exact this)) a
      exact t
    have hcontra : a - g / 2 < N.val (vsub (x1, x2) (y1, y2)) + g / 2 := R.lt_of_lt_of_le hcomb (R.le_trans hlb hub)
    have heq : N.val (vsub (x1, x2) (y1, y2)) + g / 2 = a - g / 2 := by
      dsimp only [g]
      have h1 : N.val (vsub (x1, x2) (y1, y2)) + (a - N.val (vsub (x1, x2) (y1, y2))) = a := by
        rw [R.sub_eq_add_neg, R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hsum : (N.val (vsub (x1, x2) (y1, y2)) + (a - N.val (vsub (x1, x2) (y1, y2))) / 2) + (a - N.val (vsub (x1, x2) (y1, y2))) / 2 =
                  (a - (a - N.val (vsub (x1, x2) (y1, y2))) / 2) + (a - N.val (vsub (x1, x2) (y1, y2))) / 2 := by
        rw [R.add_assoc, R.half_add_half, h1, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
      have hcancel := congrArg (fun z => z + -((a - N.val (vsub (x1, x2) (y1, y2))) / 2)) hsum
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at hcancel
      exact hcancel
    rw [heq] at hcontra; exact R.lt_irrefl _ hcontra
  -- Prove N ((x + y) / 2) = 1
  have hmid_eq1 : N.val (vhalf (vadd (x1, x2) (y1, y2))) = 1 := by
    apply R.le_antisymm (val_vhalf_vadd_le N hx_le1 hy_le1)
    apply R.le_of_not_lt; intro hlt
    let g := 1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))
    have hg : 0 < g := R.sub_pos_of_lt hlt
    rcases hmid_lim (g / 2) (R.half_pos hg) with ⟨N0, hN0⟩
    rcases R.exists_nat_gt (2 / g) with ⟨K, hK⟩
    let k := Nat.max N0 K
    have h1 := (R.abs_le.mp (R.le_of_lt (hN0 k (Nat.le_max_left _ _)))).2
    have hub : N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) ≤ N.val (vhalf (vadd (x1, x2) (y1, y2))) + g / 2 := by
      change N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) - N.val (vhalf (vadd (x1, x2) (y1, y2))) ≤ g / 2 at h1
      have t := R.add_le_add_right h1 (N.val (vhalf (vadd (x1, x2) (y1, y2))))
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm (g / 2)] at t; exact t
    have hlb : 1 - R.inv (R.ofNat (φ k + 1)) < N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) := by
      have h := (hseq (φ k)).2.2.2
      have t := R.add_lt_add_right h (N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) - R.inv (R.ofNat (φ k + 1)))
      have e1 : (1 - N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2))) + (N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) - R.inv (R.ofNat (φ k + 1))) = 1 - R.inv (R.ofNat (φ k + 1)) := by
        simp only [R.sub_eq_add_neg]; rw [R.add_assoc, ← R.add_assoc (-N.val _), R.neg_add_cancel, R.zero_add]
      have e2 : R.inv (R.ofNat (φ k + 1)) + (N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) - R.inv (R.ofNat (φ k + 1))) = N.val (vhalf (vadd (seq (φ k)).1 (seq (φ k)).2)) := by
        rw [R.sub_eq_add_neg, R.add_comm (N.val _), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [e1, e2] at t; exact t
    have hK_le : R.ofNat K ≤ R.ofNat (φ k + 1) :=
      R.ofNat_le_ofNat (Nat.le_trans (Nat.le_max_right N0 K) (Nat.le_trans (R.strictMonoNat_ge φ hφ k) (Nat.le_succ _)))
    have hinv_lt : R.inv (R.ofNat (φ k + 1)) < g / 2 := by
      have h2g : 2 / g < R.ofNat (φ k + 1) := R.lt_of_lt_of_le hK hK_le
      have hpos_phi : (0 : R) < R.ofNat (φ k + 1) := R.lt_trans (R.div_pos R.zero_lt_two hg) h2g
      have t := R.mul_lt_mul_of_pos_right (R.mul_lt_mul_of_pos_left h2g (R.half_pos hg)) (R.inv_pos hpos_phi)
      have e1 : (g / 2) * (2 / g) = 1 := by
        change (g * R.inv 2) * (2 * R.inv g) = 1
        rw [R.mul_assoc, ← R.mul_assoc (R.inv 2), R.mul_comm (R.inv 2) 2, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm),
            R.one_mul, R.mul_inv_cancel (fun e => hg.2 e.symm)]
      rw [e1, R.one_mul, R.mul_assoc, R.mul_inv_cancel (fun e => hpos_phi.2 e.symm), R.mul_one] at t
      exact t
    have hcomb : 1 - g / 2 < 1 - R.inv (R.ofNat (φ k + 1)) := by
      have t := R.add_lt_add_left (R.lt_of_sub_pos (by
        have := R.sub_pos_of_lt hinv_lt
        have e : (-(R.inv (R.ofNat (φ k + 1)))) - (-(g / 2)) = g / 2 - R.inv (R.ofNat (φ k + 1)) := by
          rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
        rw [e]; exact this)) 1
      exact t
    have hcontra : 1 - g / 2 < N.val (vhalf (vadd (x1, x2) (y1, y2))) + g / 2 :=
      R.lt_of_lt_of_le (R.lt_trans hcomb hlb) hub
    have heq : N.val (vhalf (vadd (x1, x2) (y1, y2))) + g / 2 = 1 - g / 2 := by
      dsimp only [g]
      have h1 : N.val (vhalf (vadd (x1, x2) (y1, y2))) + (1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) = 1 := by
        rw [R.sub_eq_add_neg, R.add_comm 1, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have hsum : (N.val (vhalf (vadd (x1, x2) (y1, y2))) + (1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) / 2) + (1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) / 2 =
                  (1 - (1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) / 2) + (1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) / 2 := by
        rw [R.add_assoc, R.half_add_half, h1, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
      have hcancel := congrArg (fun z => z + -((1 - N.val (vhalf (vadd (x1, x2) (y1, y2)))) / 2)) hsum
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc, R.add_neg_cancel, R.add_zero] at hcancel
      exact hcancel
    rw [heq] at hcontra; exact R.lt_irrefl _ hcontra
  -- Finally, N(x - y) = a (cannot be > a since delta N (N(x-y)) = 0 would imply N(x-y) ≤ eps0 N = a)
  have hdiff_eq : N.val (vsub (x1, x2) (y1, y2)) = a := by
    apply R.le_antisymm _ hdiff_ge
    have hd0 : delta N (N.val (vsub (x1, x2) (y1, y2))) = 0 := by
      apply R.le_antisymm
      · have h := delta_le N hx_le1 hy_le1 (R.le_refl _)
        rw [hmid_eq1, R.sub_self] at h; exact h
      · have hle2 : N.val (vsub (x1, x2) (y1, y2)) ≤ 2 := by
          have e : vsub (x1, x2) (y1, y2) = vadd (x1, x2) (vneg (y1, y2)) := by
            unfold vsub vadd vneg; apply Prod.ext <;> exact R.sub_eq_add_neg _ _
          rw [e]
          calc N.val (vadd (x1, x2) (vneg (y1, y2))) ≤ N.val (x1, x2) + N.val (vneg (y1, y2)) := N.triangle _ _
            _ = N.val (x1, x2) + N.val (y1, y2) := by rw [val_neg]
            _ ≤ 1 + 1 := R.add_le_add hx_le1 hy_le1
            _ = 2 := R.one_add_one
        exact delta_nonneg N hle2
    have hle2 : N.val (vsub (x1, x2) (y1, y2)) ≤ 2 := by
      have e : vsub (x1, x2) (y1, y2) = vadd (x1, x2) (vneg (y1, y2)) := by
        unfold vsub vadd vneg; apply Prod.ext <;> exact R.sub_eq_add_neg _ _
      rw [e]
      calc N.val (vadd (x1, x2) (vneg (y1, y2))) ≤ N.val (x1, x2) + N.val (vneg (y1, y2)) := N.triangle _ _
        _ = N.val (x1, x2) + N.val (y1, y2) := by rw [val_neg]
        _ ≤ 1 + 1 := R.add_le_add hx_le1 hy_le1
        _ = 2 := R.one_add_one
    rw [← hE]
    exact le_eps0_of_delta_zero N (N.nonneg _) hle2 hd0
  exact ⟨(x1, x2), (y1, y2), hx_le1, hy_le1, hdiff_eq, hmid_eq1⟩

end Norm2D

/-! ## Section 4: Theorem A — Universal Upper Bound & Strict Slope Gap for Every `E ∈ E_a` -/

namespace TheoremA

open Norm2D

/-- Normalized coordinates for any `N ∈ E_a`: there is an isometric norm `N'` with
`N'(1, 0) = 1`, `N'(0, 1) = 1`, `N'(a/2, 1) ≤ 1`, `N'(-a/2, 1) ≤ 1`, and `|v| ≤ N'(u, v)`. -/
theorem normalized_coords (N : Norm2D) {a : R} (ha0 : 0 < a) (ha2 : a < 2) (hE : eps0 N = a) :
    ∃ N' : Norm2D,
      (∀ eps, delta N' eps = delta N eps) ∧
      eps0 N' = a ∧
      N'.val (1, 0) = 1 ∧
      N'.val (0, 1) = 1 ∧
      N'.val (a / 2, 1) ≤ 1 ∧
      N'.val (-(a / 2), 1) ≤ 1 ∧
      (∀ u v : R, R.abs v ≤ N'.val (u, v)) := by
  rcases exists_attaining_flat_chord N ha0 ha2 hE with ⟨x, y, hx, hy, hxy, hmid⟩
  let m : Vec2 := vhalf (vadd x y)
  let w : Vec2 := vsmul (R.inv a) (vsub x y)
  have hm1 : N.val m = 1 := hmid
  have hw1 : N.val w = 1 := by
    dsimp only [w]
    rw [N.smul, R.abs_of_nonneg (R.inv_pos ha0).1, hxy, R.mul_comm, R.mul_inv_cancel (fun e => ha0.2 e.symm)]
  have hx_eq : basisMap w m (a / 2, 1) = x := by
    apply Prod.ext
    · change (a / 2) * (R.inv a * (x.1 - y.1)) + 1 * ((x.1 + y.1) / 2) = x.1
      rw [R.one_mul]
      have ha0' : a ≠ 0 := fun e => ha0.2 e.symm
      have e1 : (a / 2) * (R.inv a * (x.1 - y.1)) = (x.1 - y.1) / 2 := by
        change (a * R.inv 2) * (R.inv a * (x.1 - y.1)) = (x.1 - y.1) * R.inv 2
        rw [R.mul_comm a (R.inv 2), R.mul_assoc, ← R.mul_assoc a (R.inv a), R.mul_inv_cancel ha0', R.one_mul, R.mul_comm]
      rw [e1]
      change (x.1 - y.1) * R.inv 2 + (x.1 + y.1) * R.inv 2 = x.1
      rw [← R.right_distrib, R.sub_eq_add_neg, R.add_assoc x.1, ← R.add_assoc (-y.1),
          R.add_comm (-y.1) x.1, R.add_assoc x.1, R.neg_add_cancel, R.add_zero, R.right_distrib]
      exact R.half_add_half x.1
    · change (a / 2) * (R.inv a * (x.2 - y.2)) + 1 * ((x.2 + y.2) / 2) = x.2
      rw [R.one_mul]
      have ha0' : a ≠ 0 := fun e => ha0.2 e.symm
      have e1 : (a / 2) * (R.inv a * (x.2 - y.2)) = (x.2 - y.2) / 2 := by
        change (a * R.inv 2) * (R.inv a * (x.2 - y.2)) = (x.2 - y.2) * R.inv 2
        rw [R.mul_comm a (R.inv 2), R.mul_assoc, ← R.mul_assoc a (R.inv a), R.mul_inv_cancel ha0', R.one_mul, R.mul_comm]
      rw [e1]
      change (x.2 - y.2) * R.inv 2 + (x.2 + y.2) * R.inv 2 = x.2
      rw [← R.right_distrib, R.sub_eq_add_neg, R.add_assoc x.2, ← R.add_assoc (-y.2),
          R.add_comm (-y.2) x.2, R.add_assoc x.2, R.neg_add_cancel, R.add_zero, R.right_distrib]
      exact R.half_add_half x.2
  have hy_eq : basisMap w m (-(a / 2), 1) = y := by
    apply Prod.ext
    · change (-(a / 2)) * (R.inv a * (x.1 - y.1)) + 1 * ((x.1 + y.1) / 2) = y.1
      rw [R.one_mul, R.neg_mul]
      have ha0' : a ≠ 0 := fun e => ha0.2 e.symm
      have e1 : (a / 2) * (R.inv a * (x.1 - y.1)) = (x.1 - y.1) / 2 := by
        change (a * R.inv 2) * (R.inv a * (x.1 - y.1)) = (x.1 - y.1) * R.inv 2
        rw [R.mul_comm a (R.inv 2), R.mul_assoc, ← R.mul_assoc a (R.inv a), R.mul_inv_cancel ha0', R.one_mul, R.mul_comm]
      rw [e1]
      change -((x.1 - y.1) * R.inv 2) + (x.1 + y.1) * R.inv 2 = y.1
      rw [← R.neg_mul, ← R.right_distrib, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc (-x.1), R.add_comm y.1 (x.1 + y.1), ← R.add_assoc (-x.1), ← R.add_assoc (-x.1),
          R.neg_add_cancel, R.zero_add, R.right_distrib]
      exact R.half_add_half y.1
    · change (-(a / 2)) * (R.inv a * (x.2 - y.2)) + 1 * ((x.2 + y.2) / 2) = y.2
      rw [R.one_mul, R.neg_mul]
      have ha0' : a ≠ 0 := fun e => ha0.2 e.symm
      have e1 : (a / 2) * (R.inv a * (x.2 - y.2)) = (x.2 - y.2) / 2 := by
        change (a * R.inv 2) * (R.inv a * (x.2 - y.2)) = (x.2 - y.2) * R.inv 2
        rw [R.mul_comm a (R.inv 2), R.mul_assoc, ← R.mul_assoc a (R.inv a), R.mul_inv_cancel ha0', R.one_mul, R.mul_comm]
      rw [e1]
      change -((x.2 - y.2) * R.inv 2) + (x.2 + y.2) * R.inv 2 = y.2
      rw [← R.neg_mul, ← R.right_distrib, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.add_assoc (-x.2), R.add_comm y.2 (x.2 + y.2), ← R.add_assoc (-x.2), ← R.add_assoc (-x.2),
          R.neg_add_cancel, R.zero_add, R.right_distrib]
      exact R.half_add_half y.2
  -- Prove w, m linearly independent
  have hind : ∀ p : Vec2, basisMap w m p = (0, 0) → p = (0, 0) := by
    intro p hp
    -- First show |p.1| = |p.2|
    have habs : R.abs p.1 = R.abs p.2 := by
      have h1 : vsmul p.1 w = vneg (vsmul p.2 m) := by
        have e : ∀ u v : R, u + v = 0 → u = -v := fun u v huv => by
          calc u = u + (v + -v) := by rw [R.add_neg_cancel, R.add_zero]
            _ = (u + v) + -v := (R.add_assoc _ _ _).symm
            _ = 0 + -v := by rw [huv]
            _ = -v := R.zero_add _
        apply Prod.ext
        · exact e (p.1 * w.1) (p.2 * m.1) (congrArg Prod.fst hp)
        · exact e (p.1 * w.2) (p.2 * m.2) (congrArg Prod.snd hp)
      have h2 := congrArg N.val h1
      rw [val_neg, N.smul p.1 w, N.smul p.2 m, hw1, hm1, R.mul_one, R.mul_one] at h2
      exact h2
    by_cases hp1 : p.1 = 0
    · have hp2 : p.2 = 0 := (R.abs_eq_zero_iff p.2).mp (by rw [← habs, hp1, R.abs_of_nonneg (R.le_refl 0)])
      exact Prod.ext hp1 hp2
    · -- Then w = ±m, so either x = (1 + a/2) m or y = (1 + a/2) m, contradicting N x ≤ 1 and N y ≤ 1!
      have hp2 : p.2 ≠ 0 := by
        intro h0; apply hp1; exact (R.abs_eq_zero_iff p.1).mp (by rw [habs, h0, R.abs_of_nonneg (R.le_refl 0)])
      -- Either p.1 = p.2 or p.1 = -p.2
      have hcases : p.1 = p.2 ∨ p.1 = -p.2 := by
        by_cases h1 : 0 ≤ p.1 <;> by_cases h2 : 0 ≤ p.2
        · left; rw [R.abs_of_nonneg h1, R.abs_of_nonneg h2] at habs; exact habs
        · right; rw [R.abs_of_nonneg h1, R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h2))] at habs; exact habs
        · right; rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h1)), R.abs_of_nonneg h2] at habs
          have := congrArg Neg.neg habs; rw [R.neg_neg] at this; exact this
        · left; rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h1)), R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h2))] at habs
          have := congrArg Neg.neg habs; rw [R.neg_neg, R.neg_neg] at this; exact this
      have h1pa : 1 < 1 + a / 2 := by
        have := R.add_lt_add_left (R.half_pos ha0) 1; rw [R.add_zero] at this; exact this
      rcases hcases with heq | heq
      · -- p.1 = p.2 => w = -m => y = (1 + a/2) m => N y = 1 + a/2 > 1
        have hwm : w = vneg m := by
          have hs := congrArg (vsmul (R.inv p.1)) hp
          have e : ∀ u v : R, R.inv p.1 * (p.1 * u + p.1 * v) = 0 → u = -v := fun u v h => by
            rw [← R.left_distrib, ← R.mul_assoc, R.mul_comm (R.inv p.1), R.mul_inv_cancel hp1, R.one_mul] at h
            calc u = u + (v + -v) := by rw [R.add_neg_cancel, R.add_zero]
              _ = (u + v) + -v := (R.add_assoc _ _ _).symm
              _ = 0 + -v := by rw [h]
              _ = -v := R.zero_add _
          rw [heq] at hs
          apply Prod.ext
          · exact e w.1 m.1 (by have := congrArg Prod.fst hs; dsimp only [basisMap, vadd, vsmul] at this; rw [R.mul_zero] at this; rw [← heq] at this; exact this)
          · exact e w.2 m.2 (by have := congrArg Prod.snd hs; dsimp only [basisMap, vadd, vsmul] at this; rw [R.mul_zero] at this; rw [← heq] at this; exact this)
        have hy_big : y = vsmul (1 + a / 2) m := by
          rw [← hy_eq, hwm]; apply Prod.ext
          · change (-(a / 2)) * (-m.1) + 1 * m.1 = (1 + a / 2) * m.1
            rw [R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, R.right_distrib, R.one_mul, R.add_comm]
          · change (-(a / 2)) * (-m.2) + 1 * m.2 = (1 + a / 2) * m.2
            rw [R.neg_mul, R.mul_neg, R.neg_neg, R.one_mul, R.right_distrib, R.one_mul, R.add_comm]
        rw [hy_big, N.smul, R.abs_of_nonneg (R.le_trans R.zero_lt_one.1 h1pa.1), hm1, R.mul_one] at hy
        exact False.elim (R.not_lt_of_le hy h1pa)
      · -- p.1 = -p.2 => w = m => x = (1 + a/2) m => N x = 1 + a/2 > 1
        have hwm : w = m := by
          have hs := congrArg (vsmul (R.inv p.2)) hp
          have e : ∀ u v : R, R.inv p.2 * ((-p.2) * u + p.2 * v) = 0 → u = v := fun u v h => by
            rw [R.neg_mul, ← R.mul_neg, ← R.left_distrib, ← R.mul_assoc, R.mul_comm (R.inv p.2), R.mul_inv_cancel hp2, R.one_mul] at h
            calc u = u + (-u + v) := by rw [h, R.add_zero]
              _ = (u + -u) + v := (R.add_assoc _ _ _).symm
              _ = 0 + v := by rw [R.add_neg_cancel]
              _ = v := R.zero_add _
          apply Prod.ext
          · exact e w.1 m.1 (by have := congrArg Prod.fst hs; dsimp only [basisMap, vadd, vsmul] at this; rw [heq, R.mul_zero] at this; exact this)
          · exact e w.2 m.2 (by have := congrArg Prod.snd hs; dsimp only [basisMap, vadd, vsmul] at this; rw [heq, R.mul_zero] at this; exact this)
        have hx_big : x = vsmul (1 + a / 2) m := by
          rw [← hx_eq, hwm]; apply Prod.ext
          · change (a / 2) * m.1 + 1 * m.1 = (1 + a / 2) * m.1
            rw [R.one_mul, R.right_distrib, R.one_mul, R.add_comm]
          · change (a / 2) * m.2 + 1 * m.2 = (1 + a / 2) * m.2
            rw [R.one_mul, R.right_distrib, R.one_mul, R.add_comm]
        rw [hx_big, N.smul, R.abs_of_nonneg (R.le_trans R.zero_lt_one.1 h1pa.1), hm1, R.mul_one] at hx
        exact False.elim (R.not_lt_of_le hx h1pa)
  let N' := pullbackNorm N w m hind
  have h10 : N'.val (1, 0) = 1 := by
    change N.val (basisMap w m (1, 0)) = 1
    have e : basisMap w m (1, 0) = w := by
      apply Prod.ext
      · change 1 * w.1 + 0 * m.1 = w.1; rw [R.one_mul, R.zero_mul, R.add_zero]
      · change 1 * w.2 + 0 * m.2 = w.2; rw [R.one_mul, R.zero_mul, R.add_zero]
    rw [e]; exact hw1
  have h01 : N'.val (0, 1) = 1 := by
    change N.val (basisMap w m (0, 1)) = 1
    have e : basisMap w m (0, 1) = m := by
      apply Prod.ext
      · change 0 * w.1 + 1 * m.1 = m.1; rw [R.zero_mul, R.one_mul, R.zero_add]
      · change 0 * w.2 + 1 * m.2 = m.2; rw [R.zero_mul, R.one_mul, R.zero_add]
    rw [e]; exact hm1
  have hxa : N'.val (a / 2, 1) ≤ 1 := by change N.val (basisMap w m (a / 2, 1)) ≤ 1; rw [hx_eq]; exact hx
  have hya : N'.val (-(a / 2), 1) ≤ 1 := by change N.val (basisMap w m (-(a / 2), 1)) ≤ 1; rw [hy_eq]; exact hy
  -- Prove |v| ≤ N'(u, v) for all u, v (4-line convexity proof, no Hahn-Banach needed!)
  have hge1 : ∀ u : R, 1 ≤ N'.val (u, 1) := by
    intro u
    apply R.le_of_not_lt; intro hlt
    by_cases hu0 : u = 0
    · rw [hu0, h01] at hlt; exact R.lt_irrefl 1 hlt
    · by_cases hupos : 0 < u
      · -- (0, 1) = (u / (u + a/2)) * (-a/2, 1) + ((a/2) / (u + a/2)) * (u, 1)
        let denom := u + a / 2
        have hdpos : 0 < denom := R.add_lt_add hupos (R.half_pos ha0) |> fun t => by rw [R.add_zero] at t; exact t
        have hdne : denom ≠ 0 := fun e => hdpos.2 e.symm
        let t1 := u / denom
        let t2 := (a / 2) / denom
        have ht1 : 0 < t1 := R.div_pos hupos hdpos
        have ht2 : 0 < t2 := R.div_pos (R.half_pos ha0) hdpos
        have hsum : t1 + t2 = 1 := by
          change u * R.inv denom + (a / 2) * R.inv denom = 1
          rw [← R.right_distrib]; exact R.mul_inv_cancel hdne
        have hcomb : ((0 : R), (1 : R)) = vadd (vsmul t1 (-(a / 2), 1)) (vsmul t2 (u, 1)) := by
          apply Prod.ext
          · change 0 = (u * R.inv denom) * (-(a / 2)) + ((a / 2) * R.inv denom) * u
            rw [R.mul_neg, R.mul_assoc, R.mul_comm (R.inv denom) (a / 2), ← R.mul_assoc,
                R.mul_assoc ((a / 2)), R.mul_comm (R.inv denom) u, ← R.mul_assoc,
                R.mul_comm (a / 2) u, R.neg_add_cancel]
          · change 1 = t1 * 1 + t2 * 1; rw [R.mul_one, R.mul_one, hsum]
        have htri : (1 : R) < 1 := by
          calc (1 : R) = N'.val (0, 1) := h01.symm
            _ = N'.val (vadd (vsmul t1 (-(a / 2), 1)) (vsmul t2 (u, 1))) := by rw [← hcomb]
            _ ≤ N'.val (vsmul t1 (-(a / 2), 1)) + N'.val (vsmul t2 (u, 1)) := N'.triangle _ _
            _ = t1 * N'.val (-(a / 2), 1) + t2 * N'.val (u, 1) := by
                rw [N'.smul, N'.smul, R.abs_of_nonneg ht1.1, R.abs_of_nonneg ht2.1]
            _ ≤ t1 * 1 + t2 * N'.val (u, 1) := R.add_le_add_right (R.mul_le_mul_of_nonneg_left hya ht1.1) _
            _ < t1 * 1 + t2 * 1 := R.add_lt_add_left (R.mul_lt_mul_of_pos_left hlt ht2) _
            _ = 1 := by rw [R.mul_one, R.mul_one, hsum]
        exact R.lt_irrefl 1 htri
      · -- u < 0: (0, 1) = ((-u) / (-u + a/2)) * (a/2, 1) + ((a/2) / (-u + a/2)) * (u, 1)
        have huneg : 0 < -u := by
          have hlt0 : u < 0 := ⟨R.le_of_not_lt hupos, hu0⟩
          have := R.add_lt_add_right hlt0 (-u); rw [R.zero_add, R.add_neg_cancel] at this; exact this
        let denom := -u + a / 2
        have hdpos : 0 < denom := R.add_lt_add huneg (R.half_pos ha0) |> fun t => by rw [R.add_zero] at t; exact t
        have hdne : denom ≠ 0 := fun e => hdpos.2 e.symm
        let t1 := (-u) / denom
        let t2 := (a / 2) / denom
        have ht1 : 0 < t1 := R.div_pos huneg hdpos
        have ht2 : 0 < t2 := R.div_pos (R.half_pos ha0) hdpos
        have hsum : t1 + t2 = 1 := by
          change (-u) * R.inv denom + (a / 2) * R.inv denom = 1
          rw [← R.right_distrib]; exact R.mul_inv_cancel hdne
        have hcomb : ((0 : R), (1 : R)) = vadd (vsmul t1 (a / 2, 1)) (vsmul t2 (u, 1)) := by
          apply Prod.ext
          · change 0 = ((-u) * R.inv denom) * (a / 2) + ((a / 2) * R.inv denom) * u
            rw [R.neg_mul, R.neg_mul, R.mul_assoc, R.mul_comm (R.inv denom) (a / 2), ← R.mul_assoc,
                R.mul_assoc (a / 2), R.mul_comm (R.inv denom) u, ← R.mul_assoc,
                R.mul_comm (a / 2) u, R.neg_add_cancel]
          · change 1 = t1 * 1 + t2 * 1; rw [R.mul_one, R.mul_one, hsum]
        have htri : (1 : R) < 1 := by
          calc (1 : R) = N'.val (0, 1) := h01.symm
            _ = N'.val (vadd (vsmul t1 (a / 2, 1)) (vsmul t2 (u, 1))) := by rw [← hcomb]
            _ ≤ N'.val (vsmul t1 (a / 2, 1)) + N'.val (vsmul t2 (u, 1)) := N'.triangle _ _
            _ = t1 * N'.val (a / 2, 1) + t2 * N'.val (u, 1) := by
                rw [N'.smul, N'.smul, R.abs_of_nonneg ht1.1, R.abs_of_nonneg ht2.1]
            _ ≤ t1 * 1 + t2 * N'.val (u, 1) := R.add_le_add_right (R.mul_le_mul_of_nonneg_left hxa ht1.1) _
            _ < t1 * 1 + t2 * 1 := R.add_lt_add_left (R.mul_lt_mul_of_pos_left hlt ht2) _
            _ = 1 := by rw [R.mul_one, R.mul_one, hsum]
        exact R.lt_irrefl 1 htri
  have habs_snd : ∀ u v : R, R.abs v ≤ N'.val (u, v) := by
    intro u v
    by_cases hv : v = 0
    · rw [hv, R.abs_of_nonneg (R.le_refl 0)]; exact N'.nonneg _
    · have h1 : (u, v) = vsmul v (u / v, 1) := by
        apply Prod.ext
        · change u = v * (u * R.inv v); rw [R.mul_comm u, ← R.mul_assoc, R.mul_inv_cancel hv, R.one_mul]
        · change v = v * 1; rw [R.mul_one]
      rw [h1, N'.smul]
      have t := R.mul_le_mul_of_nonneg_left (hge1 (u / v)) (R.abs_nonneg v)
      rw [R.mul_one] at t; exact t
  refine ⟨N', fun eps => delta_pullback N w m hind eps, by rw [eps0_pullback, hE], h10, h01, hxa, hya, habs_snd⟩

/-- Universal sharp upper bound: for every `a ∈ (0, 2)`, every `E ∈ E_a`, and every `ε ∈ [a, 2]`,
`δ_E(ε) ≤ (ε - a) / (2 - a)`. -/
theorem universal_upper_bound (N : Norm2D) {a : R} (ha0 : 0 < a) (ha2 : a < 2) (hE : InClassE a N)
    {eps : R} (he_lo : a ≤ eps) (he_hi : eps ≤ 2) :
    delta N eps ≤ (eps - a) / (2 - a) := by
  rcases normalized_coords N ha0 ha2 hE with ⟨N', hdel, _, h10, h01, hxa, hya, _⟩
  rw [← hdel eps]
  have h2a : 0 < 2 - a := R.sub_pos_of_lt ha2
  let t : R := (eps - a) / (2 - a)
  have ht0 : 0 ≤ t := R.div_nonneg (R.sub_nonneg_of_le he_lo) h2a
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [R.div_le_iff h2a, R.one_mul]
    exact R.add_le_add_right he_hi (-a)
  let p : Vec2 := vadd (vsmul (1 - t) (a / 2, 1)) (vsmul t (1, 0))
  let q : Vec2 := vadd (vsmul (1 - t) (-(a / 2), 1)) (vsmul t (-1, 0))
  have hp : N'.val p ≤ 1 := val_convex_le N' hxa (by rw [h10]; exact R.le_refl 1) ht0 ht1
  have hq : N'.val q ≤ 1 := val_convex_le N' hya (by
    have e : ((-1 : R), (0 : R)) = vneg (1, 0) := by unfold vneg; rw [R.neg_zero]
    rw [e, val_neg, h10]; exact R.le_refl 1) ht0 ht1
  have hdiff : vsub p q = vsmul eps (1, 0) := by
    apply Prod.ext
    · change ((1 - t) * (a / 2) + t * 1) - ((1 - t) * (-(a / 2)) + t * (-1)) = eps * 1
      rw [R.mul_one, R.mul_one, R.mul_neg, R.mul_neg, R.mul_one, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.neg_neg]
      have h1 : ((1 - t) * (a / 2) + t) + ((1 - t) * (a / 2) + t) = (1 - t) * a + t * 2 := by
        have e : (1 - t) * (a / 2) + (1 - t) * (a / 2) = (1 - t) * a := by
          rw [← R.left_distrib, R.half_add_half]
        have e2 : t + t = t * 2 := by rw [← R.one_add_one, R.left_distrib, R.mul_one]
        rw [R.add_assoc ((1 - t) * (a / 2)), ← R.add_assoc t, R.add_comm t ((1 - t) * (a / 2)),
            R.add_assoc ((1 - t) * (a / 2)), ← R.add_assoc ((1 - t) * (a / 2)), e, e2]
      rw [h1]
      have h2 : (1 - t) * a + t * 2 = a + t * (2 - a) := by
        rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul, R.add_assoc a,
            R.add_comm (-(t * a)), ← R.sub_eq_add_neg, R.sub_eq_add_neg 2 a, R.left_distrib, R.mul_neg, R.sub_eq_add_neg]
      rw [h2]
      dsimp only [t]
      rw [R.div_mul_cancel (fun e => h2a.2 e.symm), R.sub_eq_add_neg, R.add_comm eps, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    · change ((1 - t) * 1 + t * 0) - ((1 - t) * 1 + t * 0) = eps * 0
      rw [R.sub_self, R.mul_zero]
  have hmid : vhalf (vadd p q) = vsmul (1 - t) (0, 1) := by
    apply Prod.ext
    · change (((1 - t) * (a / 2) + t * 1) + ((1 - t) * (-(a / 2)) + t * (-1))) / 2 = (1 - t) * 0
      rw [R.mul_zero, R.mul_one, R.mul_neg, R.mul_neg, R.mul_one,
          R.add_assoc ((1 - t) * (a / 2)), ← R.add_assoc t, R.add_comm t (-((1 - t) * (a / 2))),
          R.add_assoc (-((1 - t) * (a / 2))), R.add_neg_cancel, R.add_zero, R.add_neg_cancel]
      change 0 * R.inv 2 = 0; exact R.zero_mul _
    · change (((1 - t) * 1 + t * 0) + ((1 - t) * 1 + t * 0)) / 2 = (1 - t) * 1
      rw [R.mul_one, R.mul_zero, R.add_zero]
      change ((1 - t) + (1 - t)) * R.inv 2 = 1 - t
      rw [R.right_distrib]; exact R.half_add_half (1 - t)
  have hdn : N'.val (vsub p q) = eps := by
    rw [hdiff, N'.smul, R.abs_of_nonneg (R.le_trans ha0.1 he_lo), h10, R.mul_one]
  have hmn : N'.val (vhalf (vadd p q)) = 1 - t := by
    rw [hmid, N'.smul, R.abs_of_nonneg (R.sub_nonneg_of_le ht1), h01, R.mul_one]
  have hle := delta_le N' hp hq (by rw [hdn]; exact R.le_refl eps)
  rw [hmn] at hle
  have e : 1 - (1 - t) = t := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  rw [e] at hle; exact hle

/-- Helper for Case 1 of Theorem A: if some interior point on the right segment `[(a/2, 1), (1, 0)]`
has norm strictly less than 1, then `δ_{N'}(ε) ≤ c (ε - a)` near `a⁺` with `c < 1 / (2 - a)`. -/
private theorem case1_right (N' : Norm2D) {a : R} (ha0 : 0 < a) (ha2 : a < 2) (hE : eps0 N' = a)
    (h10 : N'.val (1, 0) = 1) (h01 : N'.val (0, 1) = 1)
    (hxa : N'.val (a / 2, 1) ≤ 1) (hya : N'.val (-(a / 2), 1) ≤ 1)
    (habs_snd : ∀ u v : R, R.abs v ≤ N'.val (u, v))
    {t0 : R} (ht0_pos : 0 < t0) (ht0_lt1 : t0 < 1)
    (hstrict : N'.val (vadd (vsmul (1 - t0) (a / 2, 1)) (vsmul t0 (1, 0))) < 1) :
    ∃ c eta : R, c < 1 / (2 - a) ∧ 0 < eta ∧
      ∀ eps : R, a ≤ eps → eps ≤ a + eta → delta N' eps ≤ c * (eps - a) := by
  let L : R := 1 - a / 2
  have h2a : 0 < 2 - a := R.sub_pos_of_lt ha2
  have hL_eq : L = (2 - a) / 2 := by
    dsimp only [L]
    have h2 : (2 : R) * R.inv 2 = 1 := R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)
    change 1 - a / 2 = (2 - a) * R.inv 2
    rw [R.sub_eq_add_neg 2 a, R.right_distrib, R.neg_mul, h2]; rfl
  have hLpos : 0 < L := by rw [hL_eq]; exact R.half_pos h2a
  let z0 : Vec2 := vadd (vsmul (1 - t0) (a / 2, 1)) (vsmul t0 (1, 0))
  have hz0_eq : z0 = (a / 2 + t0 * L, 1 - t0) := by
    apply Prod.ext
    · change (1 - t0) * (a / 2) + t0 * 1 = a / 2 + t0 * (1 - a / 2)
      rw [R.mul_one, R.sub_eq_add_neg 1 t0, R.right_distrib, R.one_mul, R.neg_mul,
          R.sub_eq_add_neg 1 (a / 2), R.left_distrib, R.mul_one, R.mul_neg,
          R.add_assoc (a / 2), R.add_comm (-(t0 * (a / 2)))]
    · change (1 - t0) * 1 + t0 * 0 = 1 - t0; rw [R.mul_one, R.mul_zero, R.add_zero]
  let r0 : R := N'.val z0
  let s0 : R := t0 * L
  have hs0_pos : 0 < s0 := R.mul_pos ht0_pos hLpos
  let mu : R := 1 - r0
  have hmu_pos : 0 < mu := R.sub_pos_of_lt hstrict
  let d0 : R := t0 - mu
  have hd0_lt_t0 : d0 < t0 := by
    have t := R.add_lt_add_left hmu_pos d0
    rw [R.add_zero] at t
    have e : d0 + mu = t0 := by dsimp only [d0]; rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero]
    rw [e] at t; exact t
  have hd0_nonneg : 0 ≤ d0 := by
    have h1 : 1 - t0 ≤ r0 := by
      have h := habs_snd (a / 2 + s0) (1 - t0)
      rw [R.abs_of_nonneg (R.sub_nonneg_of_le ht0_lt1.1), ← hz0_eq] at h; exact h
    have e : d0 = r0 - (1 - t0) := by
      dsimp only [d0, mu]
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
      rw [R.add_comm t0, ← R.add_assoc, R.add_comm (-1) r0, R.add_assoc]
    rw [e]; exact R.sub_nonneg_of_le h1
  let p0 : Vec2 := (a / 2 + s0, 1 - d0)
  have hp0_eq : p0 = vadd z0 (vsmul mu (0, 1)) := by
    rw [hz0_eq]; apply Prod.ext
    · change a / 2 + s0 = (a / 2 + s0) + mu * 0; rw [R.mul_zero, R.add_zero]
    · change 1 - (t0 - mu) = (1 - t0) + mu * 1
      rw [R.mul_one, R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_assoc]
  have hp0_le1 : N'.val p0 ≤ 1 := by
    rw [hp0_eq]
    calc N'.val (vadd z0 (vsmul mu (0, 1)))
        ≤ N'.val z0 + N'.val (vsmul mu (0, 1)) := N'.triangle _ _
      _ = r0 + mu := by rw [N'.smul, R.abs_of_nonneg hmu_pos.1, h01, R.mul_one]
      _ = 1 := by dsimp only [mu]; rw [R.sub_eq_add_neg, R.add_comm 1, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hd0_pos : 0 < d0 := by
    refine ⟨hd0_nonneg, fun heq => ?_⟩
    have hd00 : d0 = 0 := heq.symm
    have hp0' : p0 = (a / 2 + s0, 1) := by dsimp only [p0]; rw [hd00, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
    have hdiff : vsub p0 (-(a / 2), 1) = vsmul (a + s0) (1, 0) := by
      rw [hp0']; apply Prod.ext
      · change (a / 2 + s0) - -(a / 2) = (a + s0) * 1
        rw [R.mul_one, R.sub_eq_add_neg, R.neg_neg, R.add_comm (a / 2) s0, R.add_assoc, R.half_add_half, R.add_comm]
      · change 1 - 1 = (a + s0) * 0; rw [R.sub_self, R.mul_zero]
    have hmid_ge : 1 ≤ N'.val (vhalf (vadd p0 (-(a / 2), 1))) := by
      rw [hp0']
      change 1 ≤ N'.val (((a / 2 + s0) + -(a / 2)) / 2, (1 + 1) / 2)
      have h := habs_snd ((a / 2 + s0 + -(a / 2)) / 2) ((1 + 1) / 2)
      have e : ((1 : R) + 1) / 2 = 1 := by change (1 + 1) * R.inv 2 = 1; rw [R.one_add_one]; exact R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)
      rw [e, R.abs_of_nonneg R.zero_lt_one.1] at h; rw [e]; exact h
    have hle2 : a + s0 ≤ 2 := by
      have h1 : N'.val (vsub p0 (-(a / 2), 1)) = a + s0 := by
        rw [hdiff, N'.smul, R.abs_of_nonneg (R.add_le_add ha0.1 hs0_pos.1 |> fun t => by rw [R.add_zero] at t; exact t), h10, R.mul_one]
      rw [← h1]
      have e : vsub p0 (-(a / 2), 1) = vadd p0 (vneg (-(a / 2), 1)) := by
        unfold vsub vadd vneg; apply Prod.ext <;> exact R.sub_eq_add_neg _ _
      rw [e]
      calc N'.val (vadd p0 (vneg (-(a / 2), 1))) ≤ N'.val p0 + N'.val (vneg (-(a / 2), 1)) := N'.triangle _ _
        _ = N'.val p0 + N'.val (-(a / 2), 1) := by rw [val_neg]
        _ ≤ 1 + 1 := R.add_le_add hp0_le1 hya
        _ = 2 := R.one_add_one
    have hdel0 : delta N' (a + s0) = 0 := by
      apply R.le_antisymm _ (delta_nonneg N' hle2)
      have h1 := delta_le N' hp0_le1 hya (by
        rw [hdiff, N'.smul, R.abs_of_nonneg (R.add_le_add ha0.1 hs0_pos.1 |> fun t => by rw [R.add_zero] at t; exact t), h10, R.mul_one]
        exact R.le_refl _)
      have h2 : 1 - N'.val (vhalf (vadd p0 (-(a / 2), 1))) ≤ 0 := by
        have := R.add_le_add_left (R.neg_le_neg hmid_ge) 1; rw [R.add_neg_cancel] at this; exact this
      exact R.le_trans h1 h2
    have hle_a : a + s0 ≤ a := by
      have hnn : 0 ≤ a + s0 := R.add_le_add ha0.1 hs0_pos.1 |> fun t => by rw [R.add_zero] at t; exact t
      have hsup := le_eps0_of_delta_zero N' hnn hle2 hdel0
      rw [hE] at hsup; exact hsup
    exact R.not_lt_of_le hle_a (by have := R.add_lt_add_left hs0_pos a; rw [R.add_zero] at this; exact this)
  let eta : R := s0 + d0 * L
  have heta_pos : 0 < eta := R.add_lt_add hs0_pos (R.mul_pos hd0_pos hLpos) |> fun t => by rw [R.add_zero] at t; exact t
  let c : R := d0 / eta
  have hc_lt : c < 1 / (2 - a) := by
    dsimp only [c]
    rw [R.div_lt_iff heta_pos]
    have h1 : 1 / (2 - a) * eta = eta / (2 - a) := by
      change (1 * R.inv (2 - a)) * eta = eta * R.inv (2 - a); rw [R.one_mul, R.mul_comm]
    rw [h1, R.lt_div_iff h2a]
    have h2L : 2 - a = L + L := by rw [hL_eq]; exact (R.half_add_half (2 - a)).symm
    rw [h2L, R.left_distrib]
    have hlt_s0 : d0 * L < s0 := R.mul_lt_mul_of_pos_right hd0_lt_t0 hLpos
    dsimp only [eta]
    rw [R.add_comm s0 (d0 * L)]
    exact R.add_lt_add_left hlt_s0 (d0 * L)
  refine ⟨c, eta, hc_lt, heta_pos, fun eps he_lo he_hi => ?_⟩
  let t : R := (eps - a) / eta
  have ht0 : 0 ≤ t := R.div_nonneg (R.sub_nonneg_of_le he_lo) heta_pos
  have ht1 : t ≤ 1 := by
    dsimp only [t]; rw [R.div_le_iff heta_pos, R.one_mul]
    have := R.add_le_add_right he_hi (-a)
    rw [R.add_comm a eta, R.add_assoc, R.add_neg_cancel, R.add_zero] at this; exact this
  have htd0_0 : 0 ≤ t * d0 := R.mul_nonneg ht0 hd0_pos.1
  have htd0_1 : t * d0 ≤ 1 := by
    calc t * d0 ≤ 1 * d0 := R.mul_le_mul_of_nonneg_right ht1 hd0_pos.1
      _ = d0 := R.one_mul d0
      _ ≤ 1 := R.le_of_lt (R.lt_trans hd0_lt_t0 ht0_lt1)
  let pt : Vec2 := vadd (vsmul (1 - t) (a / 2, 1)) (vsmul t p0)
  let qt : Vec2 := vadd (vsmul (1 - t * d0) (-(a / 2), 1)) (vsmul (t * d0) (-1, 0))
  have hpt : N'.val pt ≤ 1 := val_convex_le N' hxa hp0_le1 ht0 ht1
  have hqt : N'.val qt ≤ 1 := val_convex_le N' hya (by
    have e : ((-1 : R), (0 : R)) = vneg (1, 0) := by unfold vneg; rw [R.neg_zero]
    rw [e, val_neg, h10]; exact R.le_refl 1) htd0_0 htd0_1
  have hpt_eq : pt = (a / 2 + t * s0, 1 - t * d0) := by
    apply Prod.ext
    · change (1 - t) * (a / 2) + t * (a / 2 + s0) = a / 2 + t * s0
      rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul, R.left_distrib,
          R.add_assoc (a / 2), ← R.add_assoc (-(t * (a / 2))), R.neg_add_cancel, R.zero_add]
    · change (1 - t) * 1 + t * (1 - d0) = 1 - t * d0
      rw [R.mul_one, R.sub_eq_add_neg 1 d0, R.left_distrib, R.mul_one, R.mul_neg,
          R.sub_eq_add_neg 1 t, R.add_assoc 1, ← R.add_assoc (-t), R.neg_add_cancel, R.zero_add, R.sub_eq_add_neg]
  have hqt_eq : qt = (-(a / 2) - (t * d0) * L, 1 - t * d0) := by
    apply Prod.ext
    · change (1 - t * d0) * (-(a / 2)) + (t * d0) * (-1) = -(a / 2) - (t * d0) * (1 - a / 2)
      rw [R.sub_eq_add_neg 1 (t * d0), R.right_distrib, R.one_mul, R.neg_mul, R.mul_neg, R.neg_neg,
          R.mul_neg, R.mul_one, R.sub_eq_add_neg 1 (a / 2), R.left_distrib, R.mul_one, R.mul_neg,
          R.sub_eq_add_neg (-(a / 2)), R.neg_add, R.neg_neg, R.add_assoc (-(a / 2)), R.add_comm ((t * d0) * (a / 2))]
    · change (1 - t * d0) * 1 + (t * d0) * 0 = 1 - t * d0; rw [R.mul_one, R.mul_zero, R.add_zero]
  have hdiff : vsub pt qt = vsmul eps (1, 0) := by
    rw [hpt_eq, hqt_eq]; apply Prod.ext
    · change (a / 2 + t * s0) - (-(a / 2) - (t * d0) * L) = eps * 1
      rw [R.mul_one, R.sub_eq_add_neg, R.sub_eq_add_neg (-(a / 2)), R.neg_add, R.neg_neg, R.neg_neg]
      have h1 : (a / 2 + t * s0) + (a / 2 + (t * d0) * L) = a + t * eta := by
        dsimp only [eta]; rw [R.left_distrib, ← R.mul_assoc t d0 L]
        rw [R.add_assoc (a / 2), ← R.add_assoc (t * s0), R.add_comm (t * s0) (a / 2),
            R.add_assoc (a / 2), ← R.add_assoc (a / 2), R.half_add_half]
      rw [h1]
      dsimp only [t]
      rw [R.div_mul_cancel (fun e => heta_pos.2 e.symm), R.sub_eq_add_neg, R.add_comm eps, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    · change (1 - t * d0) - (1 - t * d0) = eps * 0; rw [R.sub_self, R.mul_zero]
  have hdn : N'.val (vsub pt qt) = eps := by
    rw [hdiff, N'.smul, R.abs_of_nonneg (R.le_trans ha0.1 he_lo), h10, R.mul_one]
  have hmn_ge : 1 - t * d0 ≤ N'.val (vhalf (vadd pt qt)) := by
    rw [hpt_eq, hqt_eq]
    change 1 - t * d0 ≤ N'.val (((a / 2 + t * s0) + (-(a / 2) - (t * d0) * L)) / 2, ((1 - t * d0) + (1 - t * d0)) / 2)
    have h := habs_snd (((a / 2 + t * s0) + (-(a / 2) - (t * d0) * L)) / 2) (((1 - t * d0) + (1 - t * d0)) / 2)
    have e : ((1 - t * d0) + (1 - t * d0)) / 2 = 1 - t * d0 := by
      change ((1 - t * d0) + (1 - t * d0)) * R.inv 2 = 1 - t * d0
      rw [R.right_distrib]; exact R.half_add_half _
    rw [e, R.abs_of_nonneg (R.sub_nonneg_of_le htd0_1)] at h; rw [e]; exact h
  have hle := delta_le N' hpt hqt (by rw [hdn]; exact R.le_refl eps)
  have htd_eq : t * d0 = c * (eps - a) := by
    dsimp only [t, c]
    change ((eps - a) * R.inv eta) * d0 = (d0 * R.inv eta) * (eps - a)
    rw [R.mul_assoc, R.mul_comm (R.inv eta) d0, ← R.mul_assoc, R.mul_comm (eps - a) d0, R.mul_assoc, R.mul_comm (eps - a), ← R.mul_assoc]
  have hbound : 1 - N'.val (vhalf (vadd pt qt)) ≤ c * (eps - a) := by
    rw [← htd_eq]
    have t1 := R.add_le_add_left (R.neg_le_neg hmn_ge) 1
    rw [R.sub_eq_add_neg 1 (t * d0), R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at t1
    exact t1
  exact R.le_trans hle hbound

/-- Theorem A (Strict Slope Gap): For EVERY `a ∈ (0, 2)` and EVERY two-dimensional Banach space
`N ∈ E_a`, there exist `c < 1 / (2 - a)` and `η > 0` such that `δ_N(ε) ≤ c (ε - a)` for all
`ε ∈ [a, a + η]`. -/
theorem strict_slope_gap (N : Norm2D) {a : R} (ha0 : 0 < a) (ha2 : a < 2) (hE : InClassE a N) :
    ∃ c eta : R, c < 1 / (2 - a) ∧ 0 < eta ∧
      ∀ eps : R, a ≤ eps → eps ≤ a + eta → delta N eps ≤ c * (eps - a) := by
  rcases normalized_coords N ha0 ha2 hE with ⟨N', hdel, hE', h10, h01, hxa, hya, habs_snd⟩
  suffices h : ∃ c eta : R, c < 1 / (2 - a) ∧ 0 < eta ∧
      ∀ eps : R, a ≤ eps → eps ≤ a + eta → delta N' eps ≤ c * (eps - a) by
    rcases h with ⟨c, eta, hc, heta, hle⟩
    exact ⟨c, eta, hc, heta, fun eps h1 h2 => by rw [← hdel eps]; exact hle eps h1 h2⟩
  by_cases hcase1 : ∃ t0 : R, 0 < t0 ∧ t0 < 1 ∧
      N'.val (vadd (vsmul (1 - t0) (a / 2, 1)) (vsmul t0 (1, 0))) < 1
  · rcases hcase1 with ⟨t0, ht0_pos, ht0_lt1, hstrict⟩
    exact case1_right N' ha0 ha2 hE' h10 h01 hxa hya habs_snd ht0_pos ht0_lt1 hstrict
  · by_cases hcase1L : ∃ t0 : R, 0 < t0 ∧ t0 < 1 ∧
        N'.val (vadd (vsmul (1 - t0) (-(a / 2), 1)) (vsmul t0 (-1, 0))) < 1
    · -- Reflect u ↦ -u to reduce to case1_right!
      rcases hcase1L with ⟨t0, ht0_pos, ht0_lt1, hstrict⟩
      have hind_ref : ∀ p : Vec2, basisMap (-1, 0) (0, 1) p = (0, 0) → p = (0, 0) := by
        intro p hp
        have h1 : p.1 * (-1) + p.2 * 0 = 0 := congrArg Prod.fst hp
        have h2 : p.1 * 0 + p.2 * 1 = 0 := congrArg Prod.snd hp
        rw [R.mul_zero, R.add_zero, R.mul_neg, R.mul_one] at h1
        rw [R.mul_zero, R.zero_add, R.mul_one] at h2
        have h1' : p.1 = 0 := by have := congrArg Neg.neg h1; rw [R.neg_neg, R.neg_zero] at this; exact this
        exact Prod.ext h1' h2
      let N'' := pullbackNorm N' (-1, 0) (0, 1) hind_ref
      have href : ∀ u v : R, basisMap (-1, 0) (0, 1) (u, v) = (-u, v) := fun u v => by
        apply Prod.ext
        · change u * (-1) + v * 0 = -u; rw [R.mul_zero, R.add_zero, R.mul_neg, R.mul_one]
        · change u * 0 + v * 1 = v; rw [R.mul_zero, R.zero_add, R.mul_one]
      have h10'' : N''.val (1, 0) = 1 := by
        change N'.val (basisMap (-1, 0) (0, 1) (1, 0)) = 1
        rw [href]; have e : ((-1 : R), (0 : R)) = vneg (1, 0) := by unfold vneg; rw [R.neg_zero]
        rw [e, val_neg]; exact h10
      have h01'' : N''.val (0, 1) = 1 := by
        change N'.val (basisMap (-1, 0) (0, 1) (0, 1)) = 1; rw [href, R.neg_zero]; exact h01
      have hxa'' : N''.val (a / 2, 1) ≤ 1 := by
        change N'.val (basisMap (-1, 0) (0, 1) (a / 2, 1)) ≤ 1; rw [href]; exact hya
      have hya'' : N''.val (-(a / 2), 1) ≤ 1 := by
        change N'.val (basisMap (-1, 0) (0, 1) (-(a / 2), 1)) ≤ 1; rw [href, R.neg_neg]; exact hxa
      have habs'' : ∀ u v : R, R.abs v ≤ N''.val (u, v) := fun u v => by
        change R.abs v ≤ N'.val (basisMap (-1, 0) (0, 1) (u, v)); rw [href]; exact habs_snd (-u) v
      have hstrict'' : N''.val (vadd (vsmul (1 - t0) (a / 2, 1)) (vsmul t0 (1, 0))) < 1 := by
        change N'.val (basisMap (-1, 0) (0, 1) (vadd (vsmul (1 - t0) (a / 2, 1)) (vsmul t0 (1, 0)))) < 1
        rw [basisMap_add, basisMap_smul, basisMap_smul, href, href]; exact hstrict
      rcases case1_right N'' ha0 ha2 (by rw [eps0_pullback, hE']) h10'' h01'' hxa'' hya'' habs'' ht0_pos ht0_lt1 hstrict'' with ⟨c, eta, hc, heta, hle⟩
      exact ⟨c, eta, hc, heta, fun eps h1 h2 => by rw [← delta_pullback N' (-1, 0) (0, 1) hind_ref eps]; exact hle eps h1 h2⟩
    · -- Case 2: Both slanted segments lie ENTIRELY on the unit sphere of N'!
      -- Hence N'(u, v) = max(|v|, |u| + (1 - a/2)|v|) =: H_a(u, v) identically!
      let L : R := 1 - a / 2
      have h2a : 0 < 2 - a := R.sub_pos_of_lt ha2
      have hL_eq : L = (2 - a) / 2 := by
        dsimp only [L]
        have h2 : (2 : R) * R.inv 2 = 1 := R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)
        change 1 - a / 2 = (2 - a) * R.inv 2
        rw [R.sub_eq_add_neg 2 a, R.right_distrib, R.neg_mul, h2]; rfl
      have hLpos : 0 < L := by rw [hL_eq]; exact R.half_pos h2a
      have hsegR : ∀ t : R, 0 ≤ t → t ≤ 1 → N'.val (vadd (vsmul (1 - t) (a / 2, 1)) (vsmul t (1, 0))) = 1 := by
        intro t ht0 ht1
        apply R.le_antisymm (val_convex_le N' hxa (by rw [h10]; exact R.le_refl 1) ht0 ht1)
        by_cases h0 : t = 0
        · rw [h0, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          have e : vadd (vsmul 1 (a / 2, 1)) (vsmul 0 (1, 0)) = (a / 2, 1) := by
            apply Prod.ext
            · change 1 * (a / 2) + 0 * 1 = a / 2; rw [R.one_mul, R.zero_mul, R.add_zero]
            · change 1 * 1 + 0 * 0 = 1; rw [R.one_mul, R.zero_mul, R.add_zero]
          rw [e]; have := habs_snd (a / 2) 1; rw [R.abs_of_nonneg R.zero_lt_one.1] at this; exact this
        · by_cases h1 : t = 1
          · rw [h1, R.sub_self]
            have e : vadd (vsmul 0 (a / 2, 1)) (vsmul 1 (1, 0)) = (1, 0) := by
              apply Prod.ext
              · change 0 * (a / 2) + 1 * 1 = 1; rw [R.zero_mul, R.one_mul, R.zero_add]
              · change 0 * 1 + 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]
            rw [e, h10]; exact R.le_refl 1
          · exact R.le_of_not_lt (fun hlt => hcase1 ⟨t, ⟨ht0, fun e => h0 e.symm⟩, ⟨ht1, h1⟩, hlt⟩)
      have hsegL : ∀ t : R, 0 ≤ t → t ≤ 1 → N'.val (vadd (vsmul (1 - t) (-(a / 2), 1)) (vsmul t (-1, 0))) = 1 := by
        intro t ht0 ht1
        have hm10 : N'.val (-1, 0) = 1 := by
          have e : ((-1 : R), (0 : R)) = vneg (1, 0) := by unfold vneg; rw [R.neg_zero]
          rw [e, val_neg, h10]
        apply R.le_antisymm (val_convex_le N' hya (by rw [hm10]; exact R.le_refl 1) ht0 ht1)
        by_cases h0 : t = 0
        · rw [h0, R.sub_eq_add_neg, R.neg_zero, R.add_zero]
          have e : vadd (vsmul 1 (-(a / 2), 1)) (vsmul 0 (-1, 0)) = (-(a / 2), 1) := by
            apply Prod.ext
            · change 1 * (-(a / 2)) + 0 * (-1) = -(a / 2); rw [R.one_mul, R.zero_mul, R.add_zero]
            · change 1 * 1 + 0 * 0 = 1; rw [R.one_mul, R.zero_mul, R.add_zero]
          rw [e]; have := habs_snd (-(a / 2)) 1; rw [R.abs_of_nonneg R.zero_lt_one.1] at this; exact this
        · by_cases h1 : t = 1
          · rw [h1, R.sub_self]
            have e : vadd (vsmul 0 (-(a / 2), 1)) (vsmul 1 (-1, 0)) = (-1, 0) := by
              apply Prod.ext
              · change 0 * (-(a / 2)) + 1 * (-1) = -1; rw [R.zero_mul, R.one_mul, R.zero_add]
              · change 0 * 1 + 1 * 0 = 0; rw [R.zero_mul, R.mul_zero, R.add_zero]
            rw [e, hm10]; exact R.le_refl 1
          · exact R.le_of_not_lt (fun hlt => hcase1L ⟨t, ⟨ht0, fun e => h0 e.symm⟩, ⟨ht1, h1⟩, hlt⟩)
      -- Prove N'(u, v) = R.abs u + L * R.abs v whenever R.abs u ≥ (a/2) * R.abs v!
      have hhex_slant : ∀ u v : R, (a / 2) * R.abs v ≤ R.abs u → N'.val (u, v) = R.abs u + L * R.abs v := by
        intro u v huv
        let s : R := R.abs u + L * R.abs v
        by_cases hs0 : s = 0
        · have hu0 : R.abs u = 0 := R.le_antisymm (by
            have := R.add_le_add_left (R.mul_nonneg hLpos.1 (R.abs_nonneg v)) (R.abs u)
            rw [R.add_zero] at this
            have hs_le : R.abs u + L * R.abs v ≤ 0 := by change s ≤ 0; rw [hs0]; exact R.le_refl 0
            exact R.le_trans this hs_le) (R.abs_nonneg u)
          have hv0 : R.abs v = 0 := by
            have hLv : L * R.abs v = 0 := by
              have : L * R.abs v = s := by dsimp only [s]; rw [hu0, R.zero_add]
              rw [this, hs0]
            apply R.le_antisymm _ (R.abs_nonneg v)
            have t := R.mul_le_mul_of_nonneg_left (by rw [hLv]; exact R.le_refl 0 : L * R.abs v ≤ 0) (R.inv_pos hLpos).1
            rw [R.mul_zero, ← R.mul_assoc, R.mul_comm (R.inv L) L, R.mul_inv_cancel (fun e => hLpos.2 e.symm), R.one_mul] at t
            exact t
          rw [(R.abs_eq_zero_iff u).mp hu0, (R.abs_eq_zero_iff v).mp hv0, val_zero, R.abs_of_nonneg (R.le_refl 0), R.mul_zero, R.add_zero]
        · have hspos : 0 < s := ⟨R.add_le_add (R.abs_nonneg u) (R.mul_nonneg hLpos.1 (R.abs_nonneg v)) |> fun t => by rw [R.add_zero] at t; exact t, fun e => hs0 e.symm⟩
          -- Let t := 1 - |v| / s ∈ [0, 1]!
          let t : R := 1 - R.abs v / s
          have hv_le_s : R.abs v ≤ s := by
            dsimp only [s]
            calc R.abs v = (a / 2) * R.abs v + L * R.abs v := by
                  rw [← R.right_distrib]; dsimp only [L]
                  rw [R.sub_eq_add_neg, R.add_comm 1, ← R.add_assoc, R.add_neg_cancel, R.zero_add, R.one_mul]
              _ ≤ R.abs u + L * R.abs v := R.add_le_add_right huv _
          have ht0 : 0 ≤ t := R.sub_nonneg_of_le (by rw [R.div_le_iff hspos, R.one_mul]; exact hv_le_s)
          have ht1 : t ≤ 1 := by
            have := R.add_le_add_left (R.neg_le_neg (R.div_nonneg (R.abs_nonneg v) hspos)) 1
            rw [R.neg_zero, R.add_zero] at this; exact this
          have h1mt : 1 - t = R.abs v / s := by
            dsimp only [t]; rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          -- Check (|u|/s, |v|/s) = (1-t)(a/2, 1) + t(1, 0)!
          have hcoord : (R.abs u / s, R.abs v / s) = vadd (vsmul (1 - t) (a / 2, 1)) (vsmul t (1, 0)) := by
            apply Prod.ext
            · change R.abs u / s = (1 - t) * (a / 2) + t * 1
              rw [h1mt, R.mul_one]
              dsimp only [t]
              have e1 : (R.abs v / s) * (a / 2) + (1 - R.abs v / s) = 1 - L * (R.abs v / s) := by
                dsimp only [L]
                rw [R.sub_eq_add_neg 1 (a / 2), R.right_distrib, R.one_mul, R.neg_mul,
                    R.sub_eq_add_neg 1 (R.abs v / s), R.sub_eq_add_neg 1, R.neg_add, R.neg_neg,
                    R.mul_comm (R.abs v / s) (a / 2), R.add_comm ((a / 2) * (R.abs v / s)), R.add_assoc 1, R.add_comm (-(R.abs v / s))]
              rw [e1]
              have e2 : L * (R.abs v / s) = (L * R.abs v) / s := by
                change L * (R.abs v * R.inv s) = (L * R.abs v) * R.inv s; exact (R.mul_assoc _ _ _).symm
              rw [e2]
              have e3 : R.abs u / s + (L * R.abs v) / s = 1 := by
                change R.abs u * R.inv s + (L * R.abs v) * R.inv s = 1
                rw [← R.right_distrib]; exact R.mul_inv_cancel hs0
              have t1 := congrArg (fun z => z - (L * R.abs v) / s) e3
              rw [R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero] at t1; exact t1
            · change R.abs v / s = (1 - t) * 1 + t * 0; rw [h1mt, R.mul_one, R.mul_zero, R.add_zero]
          have hcoordL : (-(R.abs u / s), R.abs v / s) = vadd (vsmul (1 - t) (-(a / 2), 1)) (vsmul t (-1, 0)) := by
            have h1 := congrArg Prod.fst hcoord
            have h2 := congrArg Prod.snd hcoord
            apply Prod.ext
            · change -(R.abs u / s) = (1 - t) * (-(a / 2)) + t * (-1)
              rw [R.mul_neg, R.mul_neg, ← R.neg_add]; exact congrArg Neg.neg h1
            · exact h2
          -- Now relate (u, v) to (±|u|/s, |v|/s) via scaling by ±s!
          have hunit : N'.val (u / s, v / s) = 1 := by
            by_cases hu : 0 ≤ u <;> by_cases hv : 0 ≤ v
            · rw [← R.abs_of_nonneg hu, ← R.abs_of_nonneg hv, hcoord]; exact hsegR t ht0 ht1
            · have hvn : v ≤ 0 := R.le_of_lt (R.lt_of_not_le hv)
              have e : (u / s, v / s) = vneg (-(R.abs u / s), R.abs v / s) := by
                unfold vneg; rw [R.neg_neg, R.abs_of_nonneg hu, R.abs_of_nonpos hvn]
                apply Prod.ext; rfl; change v * R.inv s = -((-v) * R.inv s); rw [R.neg_mul, R.neg_neg]
              rw [e, val_neg, hcoordL]; exact hsegL t ht0 ht1
            · have hun : u ≤ 0 := R.le_of_lt (R.lt_of_not_le hu)
              have e : (u / s, v / s) = (-(R.abs u / s), R.abs v / s) := by
                rw [R.abs_of_nonpos hun, R.abs_of_nonneg hv]
                apply Prod.ext; change u * R.inv s = -((-u) * R.inv s); rw [R.neg_mul, R.neg_neg]; rfl
              rw [e, hcoordL]; exact hsegL t ht0 ht1
            · have hun : u ≤ 0 := R.le_of_lt (R.lt_of_not_le hu)
              have hvn : v ≤ 0 := R.le_of_lt (R.lt_of_not_le hv)
              have e : (u / s, v / s) = vneg (R.abs u / s, R.abs v / s) := by
                unfold vneg; rw [R.abs_of_nonpos hun, R.abs_of_nonpos hvn]
                apply Prod.ext <;> (change _ * R.inv s = -((-_ ) * R.inv s); rw [R.neg_mul, R.neg_neg])
              rw [e, val_neg, hcoord]; exact hsegR t ht0 ht1
          have hscale : (u, v) = vsmul s (u / s, v / s) := by
            apply Prod.ext <;> (change _ = s * (_ * R.inv s); rw [R.mul_comm _ (R.inv s), ← R.mul_assoc, R.mul_inv_cancel hs0, R.one_mul])
          rw [hscale, N'.smul, R.abs_of_nonneg hspos.1, hunit, R.mul_one]
      -- Now split on a < 1 vs 1 ≤ a!
      by_cases ha1 : a < 1
      · -- Contradiction: segment [(a/2, 1), (1, 0)] has length 2 - a > a!
        have hlen : N'.val (vsub (1, 0) (a / 2, 1)) = 2 - a := by
          have e : vsub (1, 0) (a / 2, 1) = (L, -1) := by
            apply Prod.ext; rfl; change 0 - 1 = -1; rw [R.sub_eq_add_neg, R.zero_add]
          rw [e]
          have hcond : (a / 2) * R.abs (-1) ≤ R.abs L := by
            rw [R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.mul_one, R.abs_of_nonneg hLpos.1]
            dsimp only [L]
            have h1 : a / 2 + a / 2 ≤ 1 := by rw [R.half_add_half]; exact ha1.1
            have t := R.add_le_add_right h1 (-(a / 2))
            rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at t; exact t
          rw [hhex_slant L (-1) hcond, R.abs_of_nonneg hLpos.1, R.abs_neg, R.abs_of_nonneg R.zero_lt_one.1, R.mul_one]
          rw [hL_eq]; exact R.half_add_half (2 - a)
        have hmid1 : N'.val (vhalf (vadd (1, 0) (a / 2, 1))) = 1 := by
          have e : vhalf (vadd (1, 0) (a / 2, 1)) = vadd (vsmul (1 - (1 / 2)) (a / 2, 1)) (vsmul (1 / 2) (1, 0)) := by
            have h1m : (1 : R) - 1 / 2 = 1 / 2 := by
              have := congrArg (fun z => z - 1 / 2) (R.half_add_half (1 : R))
              rw [R.sub_eq_add_neg, R.add_assoc, R.add_neg_cancel, R.add_zero] at this; exact this.symm
            rw [h1m]; apply Prod.ext
            · change (1 + a / 2) * R.inv 2 = (1 * R.inv 2) * (a / 2) + (1 * R.inv 2) * 1
              rw [R.one_mul, R.mul_one, R.right_distrib, R.one_mul, R.mul_comm (R.inv 2), R.add_comm]
            · change (0 + 1) * R.inv 2 = (1 * R.inv 2) * 1 + (1 * R.inv 2) * 0
              rw [R.zero_add, R.one_mul, R.mul_one, R.mul_zero, R.add_zero]
          rw [e]; exact hsegR (1 / 2) (R.half_pos R.zero_lt_one).1 (by
            have := R.add_le_add_left (R.half_pos R.zero_lt_one).1 (1 / 2); rw [R.add_zero, R.half_add_half] at this; exact this)
        have h2a_le2 : 2 - a ≤ 2 := by
          have := R.add_le_add_left (R.neg_le_neg ha0.1) 2; rw [R.neg_zero, R.add_zero] at this; exact this
        have hdel0 : delta N' (2 - a) = 0 := by
          apply R.le_antisymm _ (delta_nonneg N' h2a_le2)
          have h1 := delta_le N' (by rw [h10]; exact R.le_refl 1) hxa (by rw [hlen]; exact R.le_refl _)
          rw [hmid1, R.sub_self] at h1; exact h1
        have hle_a : 2 - a ≤ a := by
          have hsup := le_eps0_of_delta_zero N' h2a.1 h2a_le2 hdel0
          rw [hE'] at hsup; exact hsup
        have ha_gt : a < 2 - a := by
          have h1 := R.add_lt_add ha1 ha1; rw [R.one_add_one] at h1
          have h2 := R.add_lt_add_right h1 (-a)
          rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at h2; exact h2
        exact False.elim (R.not_lt_of_le hle_a ha_gt)
      · -- 1 ≤ a: take c = 1 / (2 * (2 - a)) < 1 / (2 - a) and eta = 2 - a > 0!
        let c : R := 1 / (2 * (2 - a))
        have h22a : 0 < 2 * (2 - a) := R.mul_pos R.zero_lt_two h2a
        have hc_lt : c < 1 / (2 - a) := by
          dsimp only [c]; rw [R.div_lt_iff h22a]
          have h1 : 1 / (2 - a) * (2 * (2 - a)) = 2 := by
            change (1 * R.inv (2 - a)) * (2 * (2 - a)) = 2
            rw [R.one_mul, R.mul_comm 2 (2 - a), ← R.mul_assoc, R.mul_comm (R.inv (2 - a)),
                R.mul_inv_cancel (fun e => h2a.2 e.symm), R.one_mul]
          rw [h1]
          have := R.add_lt_add_left R.zero_lt_one (1 : R); rw [R.add_zero, R.one_add_one] at this; exact this
        refine ⟨c, 2 - a, hc_lt, h2a, fun eps he_lo he_hi => ?_⟩
        let t : R := (eps - a) / (2 - a)
        have ht0 : 0 ≤ t := R.div_nonneg (R.sub_nonneg_of_le he_lo) h2a
        have ht1 : t ≤ 1 := by
          dsimp only [t]; rw [R.div_le_iff h2a, R.one_mul]
          have := R.add_le_add_right he_hi (-a)
          rw [R.add_comm a (2 - a), R.add_assoc, R.add_neg_cancel, R.add_zero] at this; exact this
        let p : Vec2 := (a / 2, 1)
        let q : Vec2 := vadd (vsmul (1 - t) (-(a / 2), 1)) (vsmul t (-1, 0))
        have hq : N'.val q ≤ 1 := by rw [hsegL t ht0 ht1]; exact R.le_refl 1
        have hq_eq : q = (-(a / 2) - t * L, 1 - t) := by
          apply Prod.ext
          · change (1 - t) * (-(a / 2)) + t * (-1) = -(a / 2) - t * (1 - a / 2)
            rw [R.sub_eq_add_neg 1 t, R.right_distrib, R.one_mul, R.neg_mul, R.mul_neg, R.neg_neg,
                R.mul_neg, R.mul_one, R.sub_eq_add_neg 1 (a / 2), R.left_distrib, R.mul_one, R.mul_neg,
                R.sub_eq_add_neg (-(a / 2)), R.neg_add, R.neg_neg, R.add_assoc (-(a / 2)), R.add_comm (t * (a / 2))]
          · change (1 - t) * 1 + t * 0 = 1 - t; rw [R.mul_one, R.mul_zero, R.add_zero]
        have hdiff_eq : vsub p q = (a + t * L, t) := by
          rw [hq_eq]; apply Prod.ext
          · change a / 2 - (-(a / 2) - t * L) = a + t * L
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg (-(a / 2)), R.neg_add, R.neg_neg, R.neg_neg, ← R.add_assoc, R.half_add_half]
          · change 1 - (1 - t) = t
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have hcond : (a / 2) * R.abs t ≤ R.abs (a + t * L) := by
          rw [R.abs_of_nonneg ht0, R.abs_of_nonneg (R.add_le_add ha0.1 (R.mul_nonneg ht0 hLpos.1) |> fun s => by rw [R.add_zero] at s; exact s)]
          calc (a / 2) * t ≤ (a / 2) * 1 := R.mul_le_mul_of_nonneg_left ht1 (R.half_pos ha0).1
            _ = a / 2 := R.mul_one _
            _ ≤ a := by have := R.add_le_add_left (R.half_pos ha0).1 (a / 2); rw [R.add_zero, R.half_add_half] at this; exact this
            _ ≤ a + t * L := by have := R.add_le_add_left (R.mul_nonneg ht0 hLpos.1) a; rw [R.add_zero] at this; exact this
        have hdn : N'.val (vsub p q) = eps := by
          rw [hdiff_eq, hhex_slant (a + t * L) t hcond, R.abs_of_nonneg ht0,
              R.abs_of_nonneg (R.add_le_add ha0.1 (R.mul_nonneg ht0 hLpos.1) |> fun s => by rw [R.add_zero] at s; exact s)]
          rw [R.add_assoc a, R.mul_comm L t, ← R.left_distrib]
          have h2L : L + L = 2 - a := by rw [hL_eq]; exact R.half_add_half (2 - a)
          rw [h2L]
          dsimp only [t]
          rw [R.div_mul_cancel (fun e => h2a.2 e.symm), R.sub_eq_add_neg, R.add_comm eps, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have hmn_ge : 1 - t / 2 ≤ N'.val (vhalf (vadd p q)) := by
          rw [hq_eq]
          change 1 - t / 2 ≤ N'.val ((a / 2 + (-(a / 2) - t * L)) / 2, (1 + (1 - t)) / 2)
          have h := habs_snd ((a / 2 + (-(a / 2) - t * L)) / 2) ((1 + (1 - t)) / 2)
          have e : (1 + (1 - t)) / 2 = 1 - t / 2 := by
            change (1 + (1 - t)) * R.inv 2 = 1 - t * R.inv 2
            rw [R.sub_eq_add_neg 1 t, ← R.add_assoc, R.right_distrib, R.neg_mul, R.one_add_one,
                R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), ← R.sub_eq_add_neg]
          have h1mt2 : 0 ≤ 1 - t / 2 := R.sub_nonneg_of_le (R.le_trans (R.mul_le_mul_of_nonneg_right ht1 (R.inv_pos R.zero_lt_two).1) (by
            have := R.add_le_add_left (R.half_pos R.zero_lt_one).1 (1 / 2); rw [R.add_zero, R.half_add_half] at this; exact this))
          rw [e, R.abs_of_nonneg h1mt2] at h; rw [e]; exact h
        have hle := delta_le N' hxa hq (by rw [hdn]; exact R.le_refl eps)
        have hbound : 1 - N'.val (vhalf (vadd p q)) ≤ t / 2 := by
          have t1 := R.add_le_add_left (R.neg_le_neg hmn_ge) 1
          rw [R.sub_eq_add_neg 1 (t / 2), R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at t1
          exact t1
        have hteq : t / 2 = c * (eps - a) := by
          dsimp only [t, c]
          change ((eps - a) * R.inv (2 - a)) * R.inv 2 = (1 * R.inv (2 * (2 - a))) * (eps - a)
          rw [R.one_mul, R.mul_comm (R.inv (2 * (2 - a))), R.mul_assoc]
          congr 1
          have hinv_prod : R.inv (2 - a) * R.inv 2 = R.inv (2 * (2 - a)) := by
            have h1 : (2 * (2 - a)) * (R.inv (2 - a) * R.inv 2) = 1 := by
              rw [R.mul_assoc 2, ← R.mul_assoc (2 - a), R.mul_inv_cancel (fun e => h2a.2 e.symm),
                  R.one_mul, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)]
            calc R.inv (2 - a) * R.inv 2 = (R.inv (2 - a) * R.inv 2) * ((2 * (2 - a)) * R.inv (2 * (2 - a))) := by
                    rw [R.mul_inv_cancel (fun e => h22a.2 e.symm), R.mul_one]
              _ = ((2 * (2 - a)) * (R.inv (2 - a) * R.inv 2)) * R.inv (2 * (2 - a)) := by
                    rw [← R.mul_assoc, R.mul_comm (R.inv (2 - a) * R.inv 2) (2 * (2 - a))]
              _ = R.inv (2 * (2 - a)) := by rw [h1, R.one_mul]
          exact hinv_prod
        rw [← hteq]; exact R.le_trans hle hbound

end TheoremA

/-! ## Section 5: Theorem B — Explicit Polyhedral Family in `E_a` Approaching Slope `1 / (2 - a)` -/

namespace TheoremB

open Norm2D

/-- Finite maximum of `|u|`, `|v|`, and `k` slanted linear functionals `nx j * |u| + ny j * |v|`. -/
noncomputable def maxSlanted (nx ny : Nat → R) (u v : R) : Nat → R
  | 0 => R.max (R.abs u) (R.abs v)
  | j + 1 => R.max (maxSlanted nx ny u v j) (nx j * R.abs u + ny j * R.abs v)

theorem abs_fst_le_maxSlanted (nx ny : Nat → R) (u v : R) : ∀ k : Nat, R.abs u ≤ maxSlanted nx ny u v k := by
  intro k; induction k with
  | zero => exact R.le_max_left _ _
  | succ j ih => exact R.le_trans ih (R.le_max_left _ _)

theorem abs_snd_le_maxSlanted (nx ny : Nat → R) (u v : R) : ∀ k : Nat, R.abs v ≤ maxSlanted nx ny u v k := by
  intro k; induction k with
  | zero => exact R.le_max_right _ _
  | succ j ih => exact R.le_trans ih (R.le_max_left _ _)

theorem slanted_le_maxSlanted (nx ny : Nat → R) (u v : R) :
    ∀ k j : Nat, j < k → nx j * R.abs u + ny j * R.abs v ≤ maxSlanted nx ny u v k := by
  intro k
  induction k with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    by_cases hjm : j < m
    · exact R.le_trans (ih j hjm) (R.le_max_left _ _)
    · have heq : j = m := by omega
      rw [heq]; exact R.le_max_right _ _

theorem maxSlanted_le_iff (nx ny : Nat → R) (u v B : R) :
    ∀ k : Nat, maxSlanted nx ny u v k ≤ B ↔
      (R.abs u ≤ B ∧ R.abs v ≤ B ∧ ∀ j : Nat, j < k → nx j * R.abs u + ny j * R.abs v ≤ B) := by
  intro k; induction k with
  | zero =>
    constructor
    · intro h; exact ⟨R.le_trans (R.le_max_left _ _) h, R.le_trans (R.le_max_right _ _) h, fun _ hj => by omega⟩
    · intro ⟨hu, hv, _⟩; exact R.max_le hu hv
  | succ m ih =>
    constructor
    · intro h
      have h1 := (ih).mp (R.le_trans (R.le_max_left _ _) h)
      have h2 := R.le_trans (R.le_max_right _ _) h
      refine ⟨h1.1, h1.2.1, fun j hj => ?_⟩
      by_cases hjm : j < m
      · exact h1.2.2 j hjm
      · have heq : j = m := by omega
        rw [heq]; exact h2
    · intro ⟨hu, hv, hall⟩
      exact R.max_le ((ih).mpr ⟨hu, hv, fun j hj => hall j (Nat.lt_succ_of_lt hj)⟩) (hall m (Nat.lt_succ_self m))

theorem maxSlanted_smul (nx ny : Nat → R) (c u v : R) :
    ∀ k : Nat, maxSlanted nx ny (c * u) (c * v) k = R.abs c * maxSlanted nx ny u v k := by
  intro k; induction k with
  | zero =>
    unfold maxSlanted
    rw [R.abs_mul, R.abs_mul]
    apply R.le_antisymm
    · exact R.max_le (R.mul_le_mul_of_nonneg_left (R.le_max_left _ _) (R.abs_nonneg c))
                     (R.mul_le_mul_of_nonneg_left (R.le_max_right _ _) (R.abs_nonneg c))
    · by_cases h : R.abs u ≤ R.abs v
      · have hm : R.max (R.abs u) (R.abs v) = R.abs v := by unfold R.max; simp [h]
        rw [hm]; exact R.le_max_right _ _
      · have hm : R.max (R.abs u) (R.abs v) = R.abs u := by unfold R.max; simp [h]
        rw [hm]; exact R.le_max_left _ _
  | succ j ih =>
    unfold maxSlanted
    rw [ih, R.abs_mul, R.abs_mul]
    have hlin : nx j * (R.abs c * R.abs u) + ny j * (R.abs c * R.abs v) =
                R.abs c * (nx j * R.abs u + ny j * R.abs v) := by
      rw [R.left_distrib]
      congr 1 <;> (rw [← R.mul_assoc, R.mul_comm _ (R.abs c), R.mul_assoc])
    rw [hlin]
    apply R.le_antisymm
    · exact R.max_le (R.mul_le_mul_of_nonneg_left (R.le_max_left _ _) (R.abs_nonneg c))
                     (R.mul_le_mul_of_nonneg_left (R.le_max_right _ _) (R.abs_nonneg c))
    · by_cases h : maxSlanted nx ny u v j ≤ nx j * R.abs u + ny j * R.abs v
      · have hm : R.max (maxSlanted nx ny u v j) (nx j * R.abs u + ny j * R.abs v) = nx j * R.abs u + ny j * R.abs v := by
          unfold R.max; simp [h]
        rw [hm]; exact R.le_max_right _ _
      · have hm : R.max (maxSlanted nx ny u v j) (nx j * R.abs u + ny j * R.abs v) = maxSlanted nx ny u v j := by
          unfold R.max; simp [h]
        rw [hm]; exact R.le_max_left _ _

theorem maxSlanted_triangle (nx ny : Nat → R) (hnx : ∀ j, 0 ≤ nx j) (hny : ∀ j, 0 ≤ ny j)
    (u1 v1 u2 v2 : R) (k : Nat) :
    maxSlanted nx ny (u1 + u2) (v1 + v2) k ≤ maxSlanted nx ny u1 v1 k + maxSlanted nx ny u2 v2 k := by
  rw [maxSlanted_le_iff]
  refine ⟨R.le_trans (R.abs_add_le u1 u2) (R.add_le_add (abs_fst_le_maxSlanted nx ny u1 v1 k) (abs_fst_le_maxSlanted nx ny u2 v2 k)),
          R.le_trans (R.abs_add_le v1 v2) (R.add_le_add (abs_snd_le_maxSlanted nx ny u1 v1 k) (abs_snd_le_maxSlanted nx ny u2 v2 k)),
          fun j hj => ?_⟩
  have h1 := R.mul_le_mul_of_nonneg_left (R.abs_add_le u1 u2) (hnx j)
  have h2 := R.mul_le_mul_of_nonneg_left (R.abs_add_le v1 v2) (hny j)
  have h3 := R.add_le_add h1 h2
  rw [R.left_distrib, R.left_distrib] at h3
  have e : (nx j * R.abs u1 + nx j * R.abs u2) + (ny j * R.abs v1 + ny j * R.abs v2) =
           (nx j * R.abs u1 + ny j * R.abs v1) + (nx j * R.abs u2 + ny j * R.abs v2) := by
    rw [R.add_assoc (nx j * R.abs u1), ← R.add_assoc (nx j * R.abs u2),
        R.add_comm (nx j * R.abs u2) (ny j * R.abs v1), R.add_assoc (ny j * R.abs v1), ← R.add_assoc]
  rw [e] at h3
  exact R.le_trans h3 (R.add_le_add (slanted_le_maxSlanted nx ny u1 v1 k j hj) (slanted_le_maxSlanted nx ny u2 v2 k j hj))

noncomputable def mkPolyNorm (M : Nat) (nx ny : Nat → R)
    (hnx : ∀ j, 0 ≤ nx j) (hny : ∀ j, 0 ≤ ny j) : Norm2D where
  val := fun p => maxSlanted nx ny p.1 p.2 M
  nonneg := fun p => R.le_trans (R.abs_nonneg p.1) (abs_fst_le_maxSlanted nx ny p.1 p.2 M)
  eq_zero_iff := fun p => by
    constructor
    · intro h
      have h1 : R.abs p.1 = 0 := R.le_antisymm (R.le_trans (abs_fst_le_maxSlanted nx ny p.1 p.2 M) (by rw [h]; exact R.le_refl 0)) (R.abs_nonneg p.1)
      have h2 : R.abs p.2 = 0 := R.le_antisymm (R.le_trans (abs_snd_le_maxSlanted nx ny p.1 p.2 M) (by rw [h]; exact R.le_refl 0)) (R.abs_nonneg p.2)
      exact Prod.ext ((R.abs_eq_zero_iff p.1).mp h1) ((R.abs_eq_zero_iff p.2).mp h2)
    · intro h; rw [h]
      apply R.le_antisymm _ (R.le_trans (R.abs_nonneg 0) (abs_fst_le_maxSlanted nx ny 0 0 M))
      rw [maxSlanted_le_iff]
      refine ⟨by rw [R.abs_of_nonneg (R.le_refl 0)]; exact R.le_refl 0,
              by rw [R.abs_of_nonneg (R.le_refl 0)]; exact R.le_refl 0, fun j _ => ?_⟩
      rw [R.abs_of_nonneg (R.le_refl 0), R.mul_zero, R.mul_zero, R.add_zero]; exact R.le_refl 0
  smul := fun c p => maxSlanted_smul nx ny c p.1 p.2 M
  triangle := fun p q => maxSlanted_triangle nx ny hnx hny p.1 p.2 q.1 q.2 M

/-- Theorem B: For EVERY `a ∈ (0, 2)` and EVERY `c < 1 / (2 - a)`, there exist a two-dimensional
Banach space `E ∈ E_a` and `η > 0` such that `δ_E(ε) ≥ c (ε - a)` for all `ε ∈ [a, a + η]`. -/
theorem polyhedral_family_sharp_slope {a c0 : R} (ha0 : 0 < a) (ha2 : a < 2) (hc0 : c0 < 1 / (2 - a)) :
    ∃ (E : Norm2D) (eta : R), InClassE a E ∧ 0 < eta ∧
      ∀ eps : R, a ≤ eps → eps ≤ a + eta → c0 * (eps - a) ≤ delta E eps := by
  have h2a : 0 < 2 - a := R.sub_pos_of_lt ha2
  -- WLOG work with positive c ∈ (0, 1/(2-a)) with c0 ≤ c
  let c : R := R.max c0 (1 / (2 * (2 - a)))
  have h22a : 0 < 2 * (2 - a) := R.mul_pos R.zero_lt_two h2a
  have hc_pos : 0 < c := R.lt_of_lt_of_le (R.div_pos R.zero_lt_one h22a) (R.le_max_right _ _)
  have hc0_le_c : c0 ≤ c := R.le_max_left _ _
  have hc_lt : c < 1 / (2 - a) := by
    dsimp only [c]; unfold R.max
    by_cases h : c0 ≤ 1 / (2 * (2 - a))
    · simp only [h, ite_true]
      rw [R.div_lt_iff h22a]
      have e : 1 / (2 - a) * (2 * (2 - a)) = 2 := by
        change (1 * R.inv (2 - a)) * (2 * (2 - a)) = 2
        rw [R.one_mul, R.mul_comm 2 (2 - a), ← R.mul_assoc, R.mul_comm (R.inv (2 - a)),
            R.mul_inv_cancel (fun e => h2a.2 e.symm), R.one_mul]
      rw [e]; have := R.add_lt_add_left R.zero_lt_one (1 : R); rw [R.add_zero, R.one_add_one] at this; exact this
    · simp only [h, ite_false]; exact hc0
  -- Choose explicit parameters L, gap, y0, H, lam, M
  let L : R := 1 - a / 2
  have hL_eq : L = (2 - a) / 2 := by
    dsimp only [L]
    have h2 : (2 : R) * R.inv 2 = 1 := R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)
    change 1 - a / 2 = (2 - a) * R.inv 2
    rw [R.sub_eq_add_neg 2 a, R.right_distrib, R.neg_mul, h2]; rfl
  have hLpos : 0 < L := by rw [hL_eq]; exact R.half_pos h2a
  have h2L : L + L = 2 - a := by rw [hL_eq]; exact R.half_add_half (2 - a)
  have h2c_lt : 2 * c < 2 / (2 - a) := by
    have t := R.mul_lt_mul_of_pos_left hc_lt R.zero_lt_two
    have e : 2 * (1 / (2 - a)) = 2 / (2 - a) := by
      change 2 * (1 * R.inv (2 - a)) = 2 * R.inv (2 - a); rw [R.one_mul]
    rw [e] at t; exact t
  let gap : R := 2 / (2 - a) - 2 * c
  have hgap : 0 < gap := R.sub_pos_of_lt h2c_lt
  have h4pos : (0 : R) < 4 := R.ofNat_pos (by decide)
  have h8pos : (0 : R) < 8 := R.ofNat_pos (by decide)
  let y0 : R := R.min (a / 4) (R.min (gap * (2 - a) / 8) (1 / 4))
  have hy0_pos : 0 < y0 :=
    R.min_pos (R.div_pos ha0 h4pos) (R.min_pos (R.div_pos (R.mul_pos hgap h2a) h8pos) (R.div_pos R.zero_lt_one h4pos))
  have hy0_le_a4 : y0 ≤ a / 4 := R.min_le_left _ _
  have hy0_le_gap : y0 ≤ gap * (2 - a) / 8 := R.le_trans (R.min_le_right _ _) (R.min_le_left _ _)
  have hy0_le_q : y0 ≤ 1 / 4 := R.le_trans (R.min_le_right _ _) (R.min_le_right _ _)
  have h2y0_le_a2 : 2 * y0 ≤ a / 2 := by
    have h1 := R.mul_le_mul_of_nonneg_left hy0_le_a4 R.zero_lt_two.1
    have e : 2 * (a / 4) = a / 2 := by
      have h4eq : (4 : R) = 2 * 2 := by
        change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
        rw [← R.ofQ_mul]; congr 1
      change 2 * (a * R.inv 4) = a * R.inv 2
      have hinv4 : 2 * R.inv 4 = R.inv 2 := by
        have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
        have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
        have h1' : (2 * R.inv 4) * 2 = 1 := by
          rw [R.mul_comm (2 * R.inv 4) 2, ← R.mul_assoc, ← h4eq, R.mul_inv_cancel h40]
        calc 2 * R.inv 4 = (2 * R.inv 4) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
          _ = ((2 * R.inv 4) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
          _ = R.inv 2 := by rw [h1', R.one_mul]
      rw [R.mul_comm a (R.inv 4), ← R.mul_assoc, hinv4, R.mul_comm]
    rw [e] at h1; exact h1
  have h2y0_lt_a : 2 * y0 < a := R.lt_of_le_of_lt h2y0_le_a2 (by
    have := R.add_lt_add_left (R.half_pos ha0) (a / 2); rw [R.add_zero, R.half_add_half] at this; exact this)
  let H : R := 1 - y0
  have hH_ge : 1 / 2 ≤ H := by
    have h14_lt : (1 : R) / 4 ≤ 1 / 2 := by
      rw [R.div_le_iff h4pos]
      have e : (1 / 2 : R) * 4 = 2 := by
        have h4eq : (4 : R) = 2 * 2 := by
          change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
          rw [← R.ofQ_mul]; congr 1
        change (1 * R.inv 2) * 4 = 2
        rw [R.one_mul, h4eq, ← R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.one_mul]
      rw [e]; exact R.le_of_lt (by have := R.add_lt_add_left R.zero_lt_one (1 : R); rw [R.add_zero, R.one_add_one] at this; exact this)
    have h1 : y0 ≤ 1 / 2 := R.le_trans hy0_le_q h14_lt
    have t := R.add_le_add_left (R.neg_le_neg h1) 1
    have e : 1 + -(1 / 2) = (1 : R) / 2 := by
      conv => lhs; lhs; rw [← R.half_add_half (1 : R)]
      rw [R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [e] at t; exact t
  have hH_pos : 0 < H := R.lt_of_lt_of_le (R.half_pos R.zero_lt_one) hH_ge
  let lam : R := R.min (gap / (4 * L)) (H / (2 * (L * L)))
  have hlam_pos : 0 < lam :=
    R.min_pos (R.div_pos hgap (R.mul_pos h4pos hLpos)) (R.div_pos hH_pos (R.mul_pos R.zero_lt_two (R.mul_pos hLpos hLpos)))
  have hlamL_le : lam * L ≤ gap / 4 := by
    have h1 : lam ≤ gap / (4 * L) := R.min_le_left _ _
    have h2 := R.mul_le_mul_of_nonneg_right h1 hLpos.1
    have e : gap / (4 * L) * L = gap / 4 := by
      change (gap * R.inv (4 * L)) * L = gap * R.inv 4
      have h4L0 : 4 * L ≠ 0 := fun e => (R.mul_pos h4pos hLpos).2 e.symm
      have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
      have hinv : R.inv (4 * L) * L = R.inv 4 := by
        have h1' : (R.inv (4 * L) * L) * 4 = 1 := by
          rw [R.mul_assoc, R.mul_comm L 4, R.mul_comm (R.inv (4 * L)), R.mul_inv_cancel h4L0]
        calc R.inv (4 * L) * L = (R.inv (4 * L) * L) * (4 * R.inv 4) := by rw [R.mul_inv_cancel h40, R.mul_one]
          _ = ((R.inv (4 * L) * L) * 4) * R.inv 4 := (R.mul_assoc _ _ _).symm
          _ = R.inv 4 := by rw [h1', R.one_mul]
      rw [R.mul_assoc, hinv]
    rw [e] at h2; exact h2
  have hlamL2_le : lam * (L * L) ≤ H / 2 := by
    have h1 : lam ≤ H / (2 * (L * L)) := R.min_le_right _ _
    have h2 := R.mul_le_mul_of_nonneg_right h1 (R.mul_pos hLpos hLpos).1
    have e : H / (2 * (L * L)) * (L * L) = H / 2 := by
      change (H * R.inv (2 * (L * L))) * (L * L) = H * R.inv 2
      have h2L2 : 2 * (L * L) ≠ 0 := fun e => (R.mul_pos R.zero_lt_two (R.mul_pos hLpos hLpos)).2 e.symm
      have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
      have hinv : R.inv (2 * (L * L)) * (L * L) = R.inv 2 := by
        have h1' : (R.inv (2 * (L * L)) * (L * L)) * 2 = 1 := by
          rw [R.mul_assoc, R.mul_comm (L * L) 2, R.mul_comm (R.inv _), R.mul_inv_cancel h2L2]
        calc R.inv (2 * (L * L)) * (L * L) = (R.inv (2 * (L * L)) * (L * L)) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
          _ = ((R.inv (2 * (L * L)) * (L * L)) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
          _ = R.inv 2 := by rw [h1', R.one_mul]
      rw [R.mul_assoc, hinv]
    rw [e] at h2; exact h2
  -- Choose M : Nat with M ≥ 2 and 2 * L * (1 + (H / L + lam * L)) / a < M
  let kmax : R := H / L + lam * L
  have hkmax_pos : 0 < kmax := R.add_lt_add (R.div_pos hH_pos hLpos) (R.mul_pos hlam_pos hLpos) |> fun t => by rw [R.add_zero] at t; exact t
  rcases R.exists_nat_gt (2 * L * (1 + kmax) / a) with ⟨M0, hM0⟩
  let M : Nat := Nat.max 2 M0
  have hM2 : 2 ≤ M := Nat.le_max_left 2 M0
  have hMpos : (0 : R) < R.ofNat M := R.ofNat_pos (by omega)
  have hMne : R.ofNat M ≠ 0 := fun e => hMpos.2 e.symm
  have hstep_le_a2 : L * (1 + kmax) / R.ofNat M ≤ a / 2 := by
    have hM0_le : R.ofNat M0 ≤ R.ofNat M := R.ofNat_le_ofNat (Nat.le_max_right 2 M0)
    have hlt : 2 * L * (1 + kmax) / a < R.ofNat M := R.lt_of_lt_of_le hM0 hM0_le
    rw [R.div_lt_iff ha0] at hlt
    rw [R.div_le_iff hMpos]
    have hmul := R.mul_le_mul_of_nonneg_right hlt.1 (R.inv_pos R.zero_lt_two).1
    have e1 : 2 * L * (1 + kmax) * R.inv 2 = L * (1 + kmax) := by
      rw [R.mul_assoc 2, R.mul_comm 2, R.mul_assoc, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.mul_one]
    have e2 : R.ofNat M * a * R.inv 2 = (a / 2) * R.ofNat M := by
      change R.ofNat M * a * R.inv 2 = (a * R.inv 2) * R.ofNat M; ac_rfl
    rw [e1, e2] at hmul; exact hmul
  -- Define vertices P_j = (xPt j, yPt j), slopes kSlope j, intercepts bInt j, normals nx j, ny j!
  let sPt : Nat → R := fun j => R.ofNat j / R.ofNat M
  let xPt : Nat → R := fun j => a / 2 + L * sPt j
  let yPt : Nat → R := fun j => 1 - H * sPt j + lam * (L * L) * sPt j * (1 - sPt j)
  let kSlope : Nat → R := fun j => H / L - lam * L * (1 - (2 * R.ofNat j + 1) / R.ofNat M)
  let bInt : Nat → R := fun j => kSlope j * xPt j + yPt j
  let nx : Nat → R := fun j => kSlope j / bInt j
  let ny : Nat → R := fun j => 1 / bInt j
  -- Helper: R.ofNat (j + 1) = R.ofNat j + 1
  have hofNat_succ : ∀ j : Nat, R.ofNat (j + 1) = R.ofNat j + 1 := fun j => by
    change R.ofQ (Q.ofNat (j + 1)) = R.ofQ (Q.ofNat j) + R.ofQ (Q.ofNat 1)
    rw [← R.ofQ_add]; congr 1
    apply Quotient.sound; change PreQ.eqv _ _; unfold PreQ.eqv PreQ.add PreQ.ofInt; simp
  -- Step in sPt: sPt (j + 1) - sPt j = 1 / M
  have hsPt_step : ∀ j : Nat, sPt (j + 1) - sPt j = 1 / R.ofNat M := fun j => by
    dsimp only [sPt]; rw [hofNat_succ]
    change (R.ofNat j + 1) * R.inv (R.ofNat M) - R.ofNat j * R.inv (R.ofNat M) = 1 * R.inv (R.ofNat M)
    rw [R.right_distrib, R.sub_eq_add_neg, R.add_comm (R.ofNat j * R.inv (R.ofNat M)), R.add_assoc, R.add_neg_cancel, R.add_zero]
  -- Step in kSlope: kSlope (j + 1) - kSlope j = 2 * lam * L / M > 0
  have hk_step : ∀ j : Nat, kSlope (j + 1) - kSlope j = 2 * lam * L / R.ofNat M := fun j => by
    dsimp only [kSlope]
    have hdiff : (2 * R.ofNat (j + 1) + 1) / R.ofNat M - (2 * R.ofNat j + 1) / R.ofNat M = 2 / R.ofNat M := by
      rw [hofNat_succ, R.left_distrib, R.mul_one]
      change ((2 * R.ofNat j + 2) + 1) * R.inv (R.ofNat M) - (2 * R.ofNat j + 1) * R.inv (R.ofNat M) = 2 * R.inv (R.ofNat M)
      rw [R.sub_eq_add_neg, ← R.neg_mul, ← R.right_distrib, R.neg_add]
      congr 1
      calc (2 * R.ofNat j + 2) + 1 + (-(2 * R.ofNat j) + -1)
          = 2 + (2 * R.ofNat j + -(2 * R.ofNat j)) + ((1 : R) + -1) := by ac_rfl
        _ = 2 := by rw [R.add_neg_cancel, R.add_neg_cancel, R.add_zero, R.add_zero]
    have e1 : (H / L - lam * L * (1 - (2 * R.ofNat (j + 1) + 1) / R.ofNat M)) -
              (H / L - lam * L * (1 - (2 * R.ofNat j + 1) / R.ofNat M)) =
              lam * L * ((2 * R.ofNat (j + 1) + 1) / R.ofNat M - (2 * R.ofNat j + 1) / R.ofNat M) := by
      simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.left_distrib, R.mul_neg, R.mul_one]
      calc H / L + (-(lam * L) + lam * L * ((2 * R.ofNat (j + 1) + 1) / R.ofNat M)) +
           (-(H / L) + (lam * L + -(lam * L * ((2 * R.ofNat j + 1) / R.ofNat M))))
          = (H / L + -(H / L)) + (-(lam * L) + lam * L) +
            (lam * L * ((2 * R.ofNat (j + 1) + 1) / R.ofNat M) + -(lam * L * ((2 * R.ofNat j + 1) / R.ofNat M))) := by ac_rfl
        _ = lam * L * ((2 * R.ofNat (j + 1) + 1) / R.ofNat M) + -(lam * L * ((2 * R.ofNat j + 1) / R.ofNat M)) := by
            rw [R.add_neg_cancel, R.neg_add_cancel, R.add_zero, R.zero_add]
    rw [e1, hdiff]
    change (lam * L) * (2 * R.inv (R.ofNat M)) = (2 * lam * L) * R.inv (R.ofNat M); ac_rfl
  -- Key identity: kSlope j * xPt (j + 1) + yPt (j + 1) = bInt j
  have hbInt_eq_next : ∀ j : Nat, kSlope j * xPt (j + 1) + yPt (j + 1) = bInt j := by
    intro j
    have hdx : xPt (j + 1) - xPt j = L / R.ofNat M := by
      dsimp only [xPt]
      calc a / 2 + L * sPt (j + 1) - (a / 2 + L * sPt j)
          = (a / 2 + -(a / 2)) + (L * sPt (j + 1) + -(L * sPt j)) := by
              rw [R.sub_eq_add_neg, R.neg_add]; ac_rfl
        _ = L * (sPt (j + 1) - sPt j) := by
              rw [R.add_neg_cancel, R.zero_add, ← R.mul_neg, ← R.left_distrib, ← R.sub_eq_add_neg]
        _ = L * (1 / R.ofNat M) := by rw [hsPt_step]
        _ = L / R.ofNat M := by change L * (1 * R.inv (R.ofNat M)) = L * R.inv (R.ofNat M); rw [R.one_mul]
    have hsum_s : sPt (j + 1) + sPt j = (2 * R.ofNat j + 1) / R.ofNat M := by
      dsimp only [sPt]; rw [hofNat_succ]
      change (R.ofNat j + 1) * R.inv (R.ofNat M) + R.ofNat j * R.inv (R.ofNat M) = (2 * R.ofNat j + 1) * R.inv (R.ofNat M)
      rw [← R.right_distrib]; congr 1
      rw [← R.one_add_one, R.right_distrib, R.one_mul]; ac_rfl
    have hdy : yPt j - yPt (j + 1) = kSlope j * (L / R.ofNat M) := by
      have hquad : sPt (j + 1) * (1 - sPt (j + 1)) - sPt j * (1 - sPt j) =
                   (sPt (j + 1) - sPt j) * (1 - (sPt (j + 1) + sPt j)) := by
        simp only [R.sub_eq_add_neg, R.left_distrib, R.right_distrib, R.mul_one, R.mul_neg, R.neg_mul, R.neg_add, R.neg_neg]
        have hcomm : -(sPt (j + 1) * sPt j) + sPt j * sPt (j + 1) = 0 := by
          rw [R.mul_comm (sPt j), R.neg_add_cancel]
        rw [← R.add_zero (sPt (j + 1) + -(sPt (j + 1) * sPt (j + 1)) + (-sPt j + sPt j * sPt j)), ← hcomm]
        ac_rfl
      have hdy1 : yPt j - yPt (j + 1) = H * (sPt (j + 1) - sPt j) - lam * (L * L) * (sPt (j + 1) * (1 - sPt (j + 1)) - sPt j * (1 - sPt j)) := by
        dsimp only [yPt]
        have e1 : lam * (L * L) * sPt j * (1 - sPt j) = lam * (L * L) * (sPt j * (1 - sPt j)) := R.mul_assoc _ _ _
        have e2 : lam * (L * L) * sPt (j + 1) * (1 - sPt (j + 1)) = lam * (L * L) * (sPt (j + 1) * (1 - sPt (j + 1))) := R.mul_assoc _ _ _
        rw [e1, e2]
        simp only [R.sub_eq_add_neg]
        rw [R.neg_add, R.neg_add, R.neg_neg, R.left_distrib H, R.mul_neg H,
            R.left_distrib (lam * (L * L)), R.mul_neg (lam * (L * L)), R.neg_add, R.neg_neg]
        calc 1 + -(H * sPt j) + lam * (L * L) * (sPt j * (1 + -sPt j)) +
             (-1 + H * sPt (j + 1) + -(lam * (L * L) * (sPt (j + 1) * (1 + -sPt (j + 1)))))
            = ((1 : R) + -1) + (H * sPt (j + 1) + -(H * sPt j)) +
              (-(lam * (L * L) * (sPt (j + 1) * (1 + -sPt (j + 1)))) + lam * (L * L) * (sPt j * (1 + -sPt j))) := by ac_rfl
          _ = (H * sPt (j + 1) + -(H * sPt j)) +
              (-(lam * (L * L) * (sPt (j + 1) * (1 + -sPt (j + 1)))) + lam * (L * L) * (sPt j * (1 + -sPt j))) := by
                rw [R.add_neg_cancel, R.zero_add]
      rw [hdy1, hquad, hsPt_step, hsum_s]
      dsimp only [kSlope]
      rw [R.sub_eq_add_neg (H * _), R.sub_eq_add_neg (H / L), R.right_distrib, R.neg_mul]
      congr 1
      · change H * (1 * R.inv (R.ofNat M)) = (H * R.inv L) * (L * R.inv (R.ofNat M))
        rw [R.one_mul, R.mul_assoc H, ← R.mul_assoc (R.inv L) L, R.mul_comm (R.inv L) L,
            R.mul_inv_cancel (fun e => hLpos.2 e.symm), R.one_mul]
      · congr 1
        change lam * (L * L) * ((1 * R.inv (R.ofNat M)) * (1 - (2 * R.ofNat j + 1) / R.ofNat M)) =
               lam * L * (1 - (2 * R.ofNat j + 1) / R.ofNat M) * (L * R.inv (R.ofNat M))
        rw [R.one_mul]; ac_rfl
    have hx_eq : xPt (j + 1) = xPt j + L / R.ofNat M := by
      have t := congrArg (fun z => z + xPt j) hdx
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at t; exact t
    have hy_eq : yPt j = yPt (j + 1) + kSlope j * (L / R.ofNat M) := by
      have t := congrArg (fun z => z + yPt (j + 1)) hdy
      rw [R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero, R.add_comm] at t; exact t
    dsimp only [bInt]; rw [hx_eq, hy_eq, R.left_distrib]; ac_rfl
  -- Step in bInt: bInt (j + 1) - bInt j = (kSlope (j + 1) - kSlope j) * xPt (j + 1)
  have hbInt_step : ∀ j : Nat, bInt (j + 1) - bInt j = (kSlope (j + 1) - kSlope j) * xPt (j + 1) := fun j => by
    rw [← hbInt_eq_next j]
    dsimp only [bInt]
    rw [R.sub_eq_add_neg, R.neg_add, R.add_assoc (kSlope (j + 1) * xPt (j + 1)),
        ← R.add_assoc (yPt (j + 1)), R.add_comm (yPt (j + 1)) (-(kSlope j * xPt (j + 1))),
        R.add_assoc (-(kSlope j * xPt (j + 1))), R.add_neg_cancel, R.add_zero, ← R.neg_mul, ← R.right_distrib, ← R.sub_eq_add_neg]
  -- Bounds on kSlope j for j < M: 2 * c < kSlope 0 ≤ kSlope j ≤ kmax
  have hk0_gt : 2 * c < kSlope 0 := by
    dsimp only [kSlope]
    have h0 : (2 * R.ofNat 0 + 1) / R.ofNat M > 0 := by
      change 0 < (2 * 0 + 1) / R.ofNat M; rw [R.mul_zero, R.zero_add]; exact R.div_pos R.zero_lt_one hMpos
    have h1 : H / L - lam * L < H / L - lam * L * (1 - (2 * R.ofNat 0 + 1) / R.ofNat M) := by
      have ht : 1 - (2 * R.ofNat 0 + 1) / R.ofNat M < 1 := by
        have := R.add_lt_add_left h0 (1 - (2 * R.ofNat 0 + 1) / R.ofNat M)
        rw [R.add_zero, R.sub_eq_add_neg, R.add_assoc, R.neg_add_cancel, R.add_zero] at this; exact this
      have hm := R.mul_lt_mul_of_pos_left ht (R.mul_pos hlam_pos hLpos)
      rw [R.mul_one] at hm
      have hneg := R.lt_of_sub_pos (by
        have := R.sub_pos_of_lt hm
        have e : -(lam * L * (1 - (2 * R.ofNat 0 + 1) / R.ofNat M)) - -(lam * L) = lam * L - lam * L * (1 - (2 * R.ofNat 0 + 1) / R.ofNat M) := by
          rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
        rw [e]; exact this)
      exact R.add_lt_add_left hneg (H / L)
    -- Show 2 * c ≤ H / L - lam * L!
    -- H / L = 2 * (1 - y0) / (2 - a) = 2 / (2 - a) - 2 * y0 / (2 - a) ≥ 2 / (2 - a) - gap / 4
    -- lam * L ≤ gap / 4
    -- So H / L - lam * L ≥ 2 / (2 - a) - gap / 2 = 2 * c + gap / 2 > 2 * c!
    have hHL : H / L = 2 / (2 - a) - 2 * y0 / (2 - a) := by
      dsimp only [H]; rw [hL_eq]
      have hinvL : R.inv ((2 - a) / 2) = 2 * R.inv (2 - a) := by
        have h1' : ((2 - a) / 2) * (2 * R.inv (2 - a)) = 1 := by
          change ((2 - a) * R.inv 2) * (2 * R.inv (2 - a)) = 1
          rw [R.mul_assoc, ← R.mul_assoc (R.inv 2) 2, R.mul_comm (R.inv 2) 2,
              R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.one_mul,
              R.mul_inv_cancel (fun e => h2a.2 e.symm)]
        have hL0 : (2 - a) / 2 ≠ 0 := fun e => (R.half_pos h2a).2 e.symm
        calc R.inv ((2 - a) / 2) = R.inv ((2 - a) / 2) * (((2 - a) / 2) * (2 * R.inv (2 - a))) := by rw [h1', R.mul_one]
          _ = (R.inv ((2 - a) / 2) * ((2 - a) / 2)) * (2 * R.inv (2 - a)) := (R.mul_assoc _ _ _).symm
          _ = 2 * R.inv (2 - a) := by rw [R.mul_comm (R.inv _), R.mul_inv_cancel hL0, R.one_mul]
      change (1 - y0) * R.inv ((2 - a) / 2) = 2 * R.inv (2 - a) - (2 * y0) * R.inv (2 - a)
      rw [hinvL, R.sub_eq_add_neg 1 y0, R.right_distrib, R.one_mul, R.neg_mul, ← R.mul_assoc y0 2, R.mul_comm y0 2]; rfl
    have hy0_term : 2 * y0 / (2 - a) ≤ gap / 4 := by
      rw [R.div_le_iff h2a]
      have h1 := R.mul_le_mul_of_nonneg_left hy0_le_gap R.zero_lt_two.1
      have e : 2 * (gap * (2 - a) / 8) = gap / 4 * (2 - a) := by
        have h8eq : (8 : R) = 2 * 4 := by
          change R.ofQ (Q.ofNat 8) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 4)
          rw [← R.ofQ_mul]; congr 1
        have hinv8 : 2 * R.inv 8 = R.inv 4 := by
          have h80 : (8 : R) ≠ 0 := fun e => h8pos.2 e.symm
          have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
          have h1' : (2 * R.inv 8) * 4 = 1 := by
            rw [R.mul_comm (2 * R.inv 8) 4, ← R.mul_assoc, R.mul_comm 4 2, ← h8eq, R.mul_inv_cancel h80]
          calc 2 * R.inv 8 = (2 * R.inv 8) * (4 * R.inv 4) := by rw [R.mul_inv_cancel h40, R.mul_one]
            _ = ((2 * R.inv 8) * 4) * R.inv 4 := (R.mul_assoc _ _ _).symm
            _ = R.inv 4 := by rw [h1', R.one_mul]
        change 2 * ((gap * (2 - a)) * R.inv 8) = (gap * R.inv 4) * (2 - a)
        calc 2 * ((gap * (2 - a)) * R.inv 8) = (2 * R.inv 8) * (gap * (2 - a)) := by ac_rfl
          _ = R.inv 4 * (gap * (2 - a)) := by rw [hinv8]
          _ = (gap * R.inv 4) * (2 - a) := by ac_rfl
      rw [e] at h1; exact h1
    have hge_2c : 2 * c ≤ H / L - lam * L := by
      rw [hHL]
      have hsum : 2 * y0 / (2 - a) + lam * L ≤ gap := by
        have h1 : 2 * y0 / (2 - a) + lam * L ≤ gap / 4 + gap / 4 := R.add_le_add hy0_term hlamL_le
        have h2 : gap / 4 + gap / 4 = gap / 2 := by
          have h4eq : (4 : R) = 2 * 2 := by
            change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
            rw [← R.ofQ_mul]; congr 1
          have hinv4 : 2 * R.inv 4 = R.inv 2 := by
            have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
            have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
            have h1' : (2 * R.inv 4) * 2 = 1 := by
              rw [R.mul_comm (2 * R.inv 4) 2, ← R.mul_assoc, ← h4eq, R.mul_inv_cancel h40]
            calc 2 * R.inv 4 = (2 * R.inv 4) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
              _ = ((2 * R.inv 4) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
              _ = R.inv 2 := by rw [h1', R.one_mul]
          change gap * R.inv 4 + gap * R.inv 4 = gap * R.inv 2
          rw [← R.left_distrib, ← R.one_mul (R.inv 4), ← R.right_distrib, R.one_add_one, hinv4]
        have h3 : gap / 2 ≤ gap := by
          have := R.add_le_add_left (R.half_pos hgap).1 (gap / 2); rw [R.add_zero, R.half_add_half] at this; exact this
        exact R.le_trans h1 (R.le_trans (by rw [h2]; exact R.le_refl _) h3)
      have h4 := R.add_le_add_left (R.neg_le_neg hsum) (2 / (2 - a))
      have e1 : 2 / (2 - a) + -gap = 2 * c := by
        dsimp only [gap]; rw [R.sub_eq_add_neg (2 / (2 - a)), R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      have e2 : 2 / (2 - a) + -(2 * y0 / (2 - a) + lam * L) = 2 / (2 - a) - 2 * y0 / (2 - a) - lam * L := by
        rw [R.neg_add, ← R.add_assoc]; rfl
      rw [e1, e2] at h4; exact h4
    exact R.lt_of_le_of_lt hge_2c h1
  have hk_mono : ∀ i j : Nat, i ≤ j → kSlope i ≤ kSlope j := by
    intro i j hij
    induction hij with
    | refl => exact R.le_refl _
    | @step m _ ih =>
      have hstep : 0 ≤ kSlope (m + 1) - kSlope m := by
        rw [hk_step]; exact R.div_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hlam_pos.1) hLpos.1) hMpos
      exact R.le_trans ih (R.le_of_sub_nonneg hstep)
  have hk_pos : ∀ j : Nat, 0 < kSlope j := fun j =>
    R.lt_of_lt_of_le (R.lt_trans (R.mul_pos R.zero_lt_two hc_pos) hk0_gt) (hk_mono 0 j (Nat.zero_le j))
  have hk_le_kmax : ∀ j : Nat, j < M → kSlope j ≤ kmax := by
    intro j hj
    dsimp only [kSlope, kmax]
    have h2j1 : (2 * R.ofNat j + 1) / R.ofNat M ≤ 2 := by
      rw [R.div_le_iff hMpos]
      have hle_nat : 2 * j + 1 ≤ 2 * M := by omega
      have hle_R := R.ofNat_le_ofNat hle_nat
      have e1 : R.ofNat (2 * j + 1) = 2 * R.ofNat j + 1 := by
        rw [hofNat_succ]; congr 1
      have e2 : R.ofNat (2 * M) = 2 * R.ofNat M := by
        change R.ofQ (Q.ofNat (2 * M)) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat M)
        rw [← R.ofQ_mul]; congr 1
      rw [e1, e2] at hle_R; exact hle_R
    have hneg1 : -1 ≤ 1 - (2 * R.ofNat j + 1) / R.ofNat M := by
      have t := R.add_le_add_left (R.neg_le_neg h2j1) (1 : R)
      have e : (1 : R) + -2 = -1 := by
        rw [← R.one_add_one, R.neg_add, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [e] at t; exact t
    have hm := R.mul_le_mul_of_nonneg_left hneg1 (R.mul_pos hlam_pos hLpos).1
    rw [R.mul_neg, R.mul_one] at hm
    have hn := R.neg_le_neg hm; rw [R.neg_neg] at hn
    exact R.add_le_add_left hn (H / L)
  -- Bounds on bInt j: 1 < bInt 0 ≤ bInt j, and kSlope j + y0 ≤ bInt j (so nx j < 1 and ny j < 1)!
  have hb0_eq : bInt 0 = kSlope 0 * (a / 2) + 1 := by
    dsimp only [bInt, xPt, yPt, sPt]
    have h0 : R.ofNat 0 / R.ofNat M = 0 := by change 0 * R.inv (R.ofNat M) = 0; exact R.zero_mul _
    rw [h0, R.mul_zero, R.add_zero, R.mul_zero, R.sub_eq_add_neg 1 0, R.neg_zero, R.add_zero, R.mul_zero, R.zero_mul, R.add_zero]
  have hb_mono : ∀ i j : Nat, i ≤ j → bInt i ≤ bInt j := by
    intro i j hij
    induction hij with
    | refl => exact R.le_refl _
    | @step m _ ih =>
      have hxpos : 0 ≤ xPt (m + 1) := by
        dsimp only [xPt, sPt]
        exact R.add_le_add (R.half_pos ha0).1 (R.mul_nonneg hLpos.1 (R.div_nonneg (R.ofNat_le_ofNat (Nat.zero_le _)) hMpos)) |> fun t => by rw [R.add_zero] at t; exact t
      have hstep : 0 ≤ bInt (m + 1) - bInt m := by
        rw [hbInt_step, hk_step]
        exact R.mul_nonneg (R.div_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hlam_pos.1) hLpos.1) hMpos) hxpos
      exact R.le_trans ih (R.le_of_sub_nonneg hstep)
  have hb_gt1 : ∀ j : Nat, 1 < bInt j := fun j =>
    R.lt_of_lt_of_le (by
      rw [hb0_eq]; have := R.add_lt_add_right (R.mul_pos (hk_pos 0) (R.half_pos ha0)) 1
      rw [R.zero_add] at this; exact this) (hb_mono 0 j (Nat.zero_le j))
  have hb_pos : ∀ j : Nat, 0 < bInt j := fun j => R.lt_trans R.zero_lt_one (hb_gt1 j)
  -- Supporting property: for ALL j < M, kSlope j * (a / 2) + 1 ≤ bInt j!
  have htop_le_b : ∀ j : Nat, kSlope j * (a / 2) + 1 ≤ bInt j := by
    intro j; induction j with
    | zero => rw [hb0_eq]; exact R.le_refl _
    | succ m ih =>
      have hx_ge : a / 2 ≤ xPt (m + 1) := by
        dsimp only [xPt, sPt]
        have := R.add_le_add_left (R.mul_nonneg hLpos.1 (R.div_nonneg (R.ofNat_le_ofNat (Nat.zero_le (m + 1))) hMpos)) (a / 2)
        rw [R.add_zero] at this; exact this
      have hk_diff_nn : 0 ≤ kSlope (m + 1) - kSlope m := by
        rw [hk_step]; exact R.div_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hlam_pos.1) hLpos.1) hMpos
      have h1 : (kSlope (m + 1) - kSlope m) * (a / 2) ≤ bInt (m + 1) - bInt m := by
        rw [hbInt_step]; exact R.mul_le_mul_of_nonneg_left hx_ge hk_diff_nn
      have h2 := R.add_le_add ih h1
      have e1 : (kSlope m * (a / 2) + 1) + (kSlope (m + 1) - kSlope m) * (a / 2) = kSlope (m + 1) * (a / 2) + 1 := by
        rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul]
        calc (kSlope m * (a / 2) + 1) + (kSlope (m + 1) * (a / 2) + -(kSlope m * (a / 2)))
            = (kSlope m * (a / 2) + -(kSlope m * (a / 2))) + (kSlope (m + 1) * (a / 2) + 1) := by ac_rfl
          _ = kSlope (m + 1) * (a / 2) + 1 := by rw [R.add_neg_cancel, R.zero_add]
      have e2 : bInt m + (bInt (m + 1) - bInt m) = bInt (m + 1) := by
        rw [R.sub_eq_add_neg, R.add_comm (bInt (m + 1)), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
      rw [e1, e2] at h2; exact h2
  have hxM_eq : xPt M = 1 := by
    dsimp only [xPt, sPt, L]
    have hMM : R.ofNat M / R.ofNat M = 1 := R.mul_inv_cancel hMne
    rw [hMM, R.mul_one, R.sub_eq_add_neg, R.add_comm (1 : R), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hyM_eq : yPt M = y0 := by
    dsimp only [yPt, sPt, H]
    have hMM : R.ofNat M / R.ofNat M = 1 := R.mul_inv_cancel hMne
    rw [hMM, R.mul_one, R.sub_self, R.mul_zero, R.add_zero]
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
  have hright_le_b : ∀ j : Nat, j < M → kSlope j + y0 ≤ bInt j := by
    have hdown : ∀ d : Nat, d ≤ M - 1 → kSlope (M - 1 - d) + y0 ≤ bInt (M - 1 - d) := by
      intro d; induction d with
      | zero =>
        intro _
        have hM1 : M - 1 + 1 = M := by omega
        have h1 := hbInt_eq_next (M - 1)
        rw [hM1, hxM_eq, hyM_eq, R.mul_one] at h1
        change kSlope (M - 1) + y0 ≤ bInt (M - 1)
        rw [h1]; exact R.le_refl _
      | succ r ih =>
        intro hr
        have hr' : r ≤ M - 1 := by omega
        have ih' := ih hr'
        let j := M - 1 - (r + 1)
        have hj1 : j + 1 = M - 1 - r := by omega
        have hx_le1 : xPt (j + 1) ≤ 1 := by
          dsimp only [xPt, sPt]
          have hs_le1 : R.ofNat (j + 1) / R.ofNat M ≤ 1 := by
            rw [R.div_le_iff hMpos, R.one_mul]; exact R.ofNat_le_ofNat (by omega)
          have t := R.add_le_add_left (R.mul_le_mul_of_nonneg_left hs_le1 hLpos.1) (a / 2)
          have eL : a / 2 + L * 1 = 1 := by
            dsimp only [L]; rw [R.mul_one, R.sub_eq_add_neg, R.add_comm (1 : R), ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rw [eL] at t; exact t
        have hk_diff_nn : 0 ≤ kSlope (j + 1) - kSlope j := by
          rw [hk_step]; exact R.div_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hlam_pos.1) hLpos.1) hMpos
        have h1 : bInt (j + 1) - bInt j ≤ (kSlope (j + 1) - kSlope j) * 1 := by
          rw [hbInt_step]; exact R.mul_le_mul_of_nonneg_left hx_le1 hk_diff_nn
        rw [R.mul_one] at h1
        rw [← hj1] at ih'
        have h2 := R.add_le_add ih' (R.neg_le_neg h1)
        have e1 : (kSlope (j + 1) + y0) + -(kSlope (j + 1) - kSlope j) = kSlope j + y0 := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
          calc (kSlope (j + 1) + y0) + (-(kSlope (j + 1)) + kSlope j)
              = (kSlope (j + 1) + -(kSlope (j + 1))) + (kSlope j + y0) := by ac_rfl
            _ = kSlope j + y0 := by rw [R.add_neg_cancel, R.zero_add]
        have e2 : bInt (j + 1) + -(bInt (j + 1) - bInt j) = bInt j := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        rw [e1, e2] at h2; exact h2
    intro j hj
    have h1 := hdown (M - 1 - j) (by omega)
    have h2 : M - 1 - (M - 1 - j) = j := by omega
    rw [h2] at h1; exact h1
  have hnx_nn : ∀ j, 0 ≤ nx j := fun j => R.div_nonneg (hk_pos j).1 (hb_pos j)
  have hny_nn : ∀ j, 0 ≤ ny j := fun j => R.div_nonneg R.zero_lt_one.1 (hb_pos j)
  let nxMax : R := kmax / (kmax + y0)
  have hkm_y0_pos : 0 < kmax + y0 := R.add_lt_add hkmax_pos hy0_pos |> fun t => by rw [R.add_zero] at t; exact t
  have hnxMax_lt1 : nxMax < 1 := by
    dsimp only [nxMax]; rw [R.div_lt_iff hkm_y0_pos, R.one_mul]
    have := R.add_lt_add_left hy0_pos kmax; rw [R.add_zero] at this; exact this
  have hnx_le_max : ∀ j : Nat, j < M → nx j ≤ nxMax := by
    intro j hj
    dsimp only [nx, nxMax]
    rw [R.div_le_iff (hb_pos j)]
    have h1 := hright_le_b j hj
    have h2 := hk_le_kmax j hj
    have h3 : kSlope j * (kmax + y0) ≤ kmax * (kSlope j + y0) := by
      rw [R.left_distrib (kSlope j) kmax y0, R.left_distrib kmax (kSlope j) y0, R.mul_comm (kSlope j) kmax]
      exact R.add_le_add_left (R.mul_le_mul_of_nonneg_right h2 hy0_pos.1) _
    have h4 := R.le_trans h3 (R.mul_le_mul_of_nonneg_left h1 hkmax_pos.1)
    have h5 := R.mul_le_mul_of_nonneg_right h4 (R.inv_pos hkm_y0_pos).1
    rw [R.mul_assoc, R.mul_inv_cancel (fun e => hkm_y0_pos.2 e.symm), R.mul_one] at h5
    have e : kmax * bInt j * R.inv (kmax + y0) = (kmax * R.inv (kmax + y0)) * bInt j := by ac_rfl
    rw [e] at h5; exact h5
  have hny_lt1 : ∀ j : Nat, ny j < 1 := fun j => by
    dsimp only [ny]; rw [R.div_lt_iff (hb_pos j), R.one_mul]; exact hb_gt1 j
  -- Build the polyhedral Norm2D!
  let E : Norm2D := mkPolyNorm M nx ny hnx_nn hny_nn
  -- Trivial bound: E.val (u, v) ≤ |u| + |v|!
  have hE_le_l1 : ∀ u v : R, E.val (u, v) ≤ R.abs u + R.abs v := by
    intro u v
    change maxSlanted nx ny u v M ≤ R.abs u + R.abs v
    rw [maxSlanted_le_iff]
    refine ⟨by have := R.add_le_add_left (R.abs_nonneg v) (R.abs u); rw [R.add_zero] at this; exact this,
            by have := R.add_le_add_right (R.abs_nonneg u) (R.abs v); rw [R.zero_add] at this; exact this,
            fun j hj => ?_⟩
    have hnx1 : nx j ≤ 1 := R.le_trans (hnx_le_max j hj) hnxMax_lt1.1
    have hny1 : ny j ≤ 1 := (hny_lt1 j).1
    calc nx j * R.abs u + ny j * R.abs v ≤ 1 * R.abs u + 1 * R.abs v :=
            R.add_le_add (R.mul_le_mul_of_nonneg_right hnx1 (R.abs_nonneg u))
                         (R.mul_le_mul_of_nonneg_right hny1 (R.abs_nonneg v))
      _ = R.abs u + R.abs v := by rw [R.one_mul, R.one_mul]
  -- Explicit eta > 0 for Types 1, 2, 3!
  let slopeStep : R := 2 * lam * L / R.ofNat M
  have hslopeStep_pos : 0 < slopeStep := R.div_pos (R.mul_pos (R.mul_pos R.zero_lt_two hlam_pos) hLpos) hMpos
  let gamma : R := R.min (kSlope 0) slopeStep
  have hgamma_pos : 0 < gamma := R.min_pos (hk_pos 0) hslopeStep_pos
  let bMax : R := bInt (M - 1)
  have hbMax_pos : 0 < bMax := hb_pos (M - 1)
  have hb_le_bMax : ∀ j : Nat, j < M → bInt j ≤ bMax := fun j hj => hb_mono j (M - 1) (by omega)
  let eta1 : R := R.min (a / (4 * c)) (a * (1 - nxMax) / (2 * (nxMax + 2 * c)))
  have hnxMax_nn : 0 ≤ nxMax := R.div_nonneg hkmax_pos.1 hkm_y0_pos
  have heta1_pos : 0 < eta1 :=
    R.min_pos (R.div_pos ha0 (R.mul_pos h4pos hc_pos))
              (R.div_pos (R.mul_pos ha0 (R.sub_pos_of_lt hnxMax_lt1))
                         (R.mul_pos R.zero_lt_two (R.lt_of_le_of_lt hnxMax_nn (by have := R.add_lt_add_left (R.mul_pos R.zero_lt_two hc_pos) nxMax; rw [R.add_zero] at this; exact this))))
  let eta2 : R := (a - 2 * y0) / (4 * (1 + kmax) * c)
  have h1kmax_pos : 0 < 1 + kmax := R.lt_trans R.zero_lt_one (by have := R.add_lt_add_left hkmax_pos (1 : R); rw [R.add_zero] at this; exact this)
  have heta2_pos : 0 < eta2 := R.div_pos (R.sub_pos_of_lt h2y0_lt_a) (R.mul_pos (R.mul_pos h4pos h1kmax_pos) hc_pos)
  let coeff3 : R := (1 + kmax) * (4 * bMax * c / gamma) + 2 * bMax * c
  have hcoeff3_pos : 0 < coeff3 :=
    R.add_lt_add (R.mul_pos h1kmax_pos (R.div_pos (R.mul_pos (R.mul_pos h4pos hbMax_pos) hc_pos) hgamma_pos))
                 (R.mul_pos (R.mul_pos R.zero_lt_two hbMax_pos) hc_pos) |> fun t => by rw [R.add_zero] at t; exact t
  let eta3 : R := a / (4 * coeff3)
  have heta3_pos : 0 < eta3 := R.div_pos ha0 (R.mul_pos h4pos hcoeff3_pos)
  let eta : R := R.min eta1 (R.min eta2 (R.min eta3 (2 - a)))
  have heta_pos : 0 < eta := R.min_pos heta1_pos (R.min_pos heta2_pos (R.min_pos heta3_pos h2a))
  -- Core 3-type lemma: for any d ∈ [0, eta] and p, q ∈ B_E with E(p - q) ≥ a + d, E((p + q)/2) ≤ 1 - c * d!
  have hcore : ∀ (d : R), 0 ≤ d → d ≤ eta → ∀ p q : Vec2,
      E.val p ≤ 1 → E.val q ≤ 1 → a + d ≤ E.val (vsub p q) → E.val (vhalf (vadd p q)) ≤ 1 - c * d := by
    intro d hd0 hd_eta p q hp hq hpq
    -- Helper: 4-way symmetry of E.val
    have hsym_u : ∀ x : Vec2, E.val (-x.1, x.2) = E.val x := fun x => by
      change maxSlanted nx ny (-x.1) x.2 M = maxSlanted nx ny x.1 x.2 M
      have aux : ∀ k, maxSlanted nx ny (-x.1) x.2 k = maxSlanted nx ny x.1 x.2 k := by
        intro k; induction k with
        | zero => unfold maxSlanted; rw [R.abs_neg]
        | succ m ih => unfold maxSlanted; rw [ih, R.abs_neg]
      exact aux M
    have hsym_v : ∀ x : Vec2, E.val (x.1, -x.2) = E.val x := fun x => by
      change maxSlanted nx ny x.1 (-x.2) M = maxSlanted nx ny x.1 x.2 M
      have aux : ∀ k, maxSlanted nx ny x.1 (-x.2) k = maxSlanted nx ny x.1 x.2 k := by
        intro k; induction k with
        | zero => unfold maxSlanted; rw [R.abs_neg]
        | succ m ih => unfold maxSlanted; rw [ih, R.abs_neg]
      exact aux M
    -- Type 1 (positive sign): (p.2 + q.2)/2 ≤ 1 - c*d for any p, q ∈ B_E with E(p-q) ≥ a+d
    have htype1 : ∀ p' q' : Vec2, E.val p' ≤ 1 → E.val q' ≤ 1 → a + d ≤ E.val (vsub p' q') →
        (p'.2 + q'.2) / 2 ≤ 1 - c * d := by
      intro p' q' hp' hq' hpq'
      apply R.le_of_not_lt; intro hgt
      -- (1 - p'.2) + (1 - q'.2) < 2 * c * d
      have hsum_v : (1 - p'.2) + (1 - q'.2) < 2 * c * d := by
        have h1 := R.mul_lt_mul_of_pos_left hgt R.zero_lt_two
        have e1 : 2 * ((p'.2 + q'.2) / 2) = p'.2 + q'.2 := by
          change 2 * ((p'.2 + q'.2) * R.inv 2) = p'.2 + q'.2
          rw [R.mul_comm 2, R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.mul_one]
        have e2 : 2 * (1 - c * d) = 2 - 2 * c * d := by
          rw [R.sub_eq_add_neg, R.left_distrib, R.mul_one, R.mul_neg, ← R.mul_assoc]; rfl
        rw [e1, e2] at h1
        have h2 := R.add_lt_add_left (R.lt_of_sub_pos (by
          have := R.sub_pos_of_lt h1
          have e : -(2 - 2 * c * d) - -(p'.2 + q'.2) = (p'.2 + q'.2) - (2 - 2 * c * d) := by
            rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
          rw [e]; exact this)) (2 : R)
        have e3 : 2 + -(2 - 2 * c * d) = 2 * c * d := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have e4 : 2 + -(p'.2 + q'.2) = (1 - p'.2) + (1 - q'.2) := by
          rw [← R.one_add_one, R.neg_add, R.add_assoc 1, ← R.add_assoc 1 (-p'.2), R.add_comm 1 (-p'.2),
              R.add_assoc (-p'.2), ← R.add_assoc 1]; rfl
        rw [e3, e4] at h2; exact h2
      have hu_bound : ∀ x : Vec2, E.val x ≤ 1 → kSlope 0 * R.abs x.1 ≤ kSlope 0 * (a / 2) + (1 - x.2) := by
        intro x hx
        have h1 : nx 0 * R.abs x.1 + ny 0 * R.abs x.2 ≤ 1 :=
          R.le_trans (slanted_le_maxSlanted nx ny x.1 x.2 M 0 (by omega)) hx
        have h3 : kSlope 0 * R.abs x.1 + R.abs x.2 ≤ bInt 0 := by
          have hb0ne : bInt 0 ≠ 0 := fun e => (hb_pos 0).2 e.symm
          have t := R.mul_le_mul_of_nonneg_right h1 (hb_pos 0).1
          have e1 : (nx 0 * R.abs x.1 + ny 0 * R.abs x.2) * bInt 0 = kSlope 0 * R.abs x.1 + R.abs x.2 := by
            dsimp only [nx, ny]; rw [R.right_distrib]
            congr 1
            · change (kSlope 0 * R.inv (bInt 0)) * R.abs x.1 * bInt 0 = kSlope 0 * R.abs x.1
              calc (kSlope 0 * R.inv (bInt 0)) * R.abs x.1 * bInt 0
                  = (kSlope 0 * R.abs x.1) * (bInt 0 * R.inv (bInt 0)) := by ac_rfl
                _ = kSlope 0 * R.abs x.1 := by rw [R.mul_inv_cancel hb0ne, R.mul_one]
            · change (1 * R.inv (bInt 0)) * R.abs x.2 * bInt 0 = R.abs x.2
              calc (1 * R.inv (bInt 0)) * R.abs x.2 * bInt 0
                  = R.abs x.2 * (bInt 0 * R.inv (bInt 0)) := by rw [R.one_mul]; ac_rfl
                _ = R.abs x.2 := by rw [R.mul_inv_cancel hb0ne, R.mul_one]
          rw [e1, R.one_mul] at t; exact t
        have h4 : kSlope 0 * R.abs x.1 + x.2 ≤ kSlope 0 * (a / 2) + 1 := by
          rw [← hb0_eq]; exact R.le_trans (R.add_le_add_left (R.le_abs_self x.2) _) h3
        have t := R.add_le_add_right h4 (-x.2)
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero, R.add_assoc] at t; exact t
      have hu1 := hu_bound p' hp'
      have hu2 := hu_bound q' hq'
      have hdu_lt : R.abs (p'.1 - q'.1) < a + d := by
        have h1 : kSlope 0 * R.abs (p'.1 - q'.1) ≤ kSlope 0 * R.abs p'.1 + kSlope 0 * R.abs q'.1 := by
          rw [← R.left_distrib]
          have htri : R.abs (p'.1 - q'.1) ≤ R.abs p'.1 + R.abs q'.1 := by
            rw [R.sub_eq_add_neg]; exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
          exact R.mul_le_mul_of_nonneg_left htri (hk_pos 0).1
        have h2 : kSlope 0 * R.abs p'.1 + kSlope 0 * R.abs q'.1 < kSlope 0 * a + 2 * c * d := by
          have ha_half : kSlope 0 * (a / 2) + kSlope 0 * (a / 2) = kSlope 0 * a := by
            rw [← R.left_distrib, R.half_add_half]
          have hs := R.add_le_add hu1 hu2
          have e : (kSlope 0 * (a / 2) + (1 - p'.2)) + (kSlope 0 * (a / 2) + (1 - q'.2)) =
                   kSlope 0 * a + ((1 - p'.2) + (1 - q'.2)) := by
            calc (kSlope 0 * (a / 2) + (1 - p'.2)) + (kSlope 0 * (a / 2) + (1 - q'.2))
                = (kSlope 0 * (a / 2) + kSlope 0 * (a / 2)) + ((1 - p'.2) + (1 - q'.2)) := by ac_rfl
              _ = kSlope 0 * a + ((1 - p'.2) + (1 - q'.2)) := by rw [ha_half]
          rw [e] at hs
          exact R.lt_of_le_of_lt hs (R.add_lt_add_left hsum_v _)
        have h3 : kSlope 0 * a + 2 * c * d ≤ kSlope 0 * (a + d) := by
          rw [R.left_distrib]
          exact R.add_le_add_left (R.mul_le_mul_of_nonneg_right hk0_gt.1 hd0) _
        have h4 := R.lt_of_lt_of_le (R.lt_of_le_of_lt h1 h2) h3
        have h5 := R.mul_lt_mul_of_pos_left h4 (R.inv_pos (hk_pos 0))
        rw [← R.mul_assoc, ← R.mul_assoc, R.mul_comm (R.inv (kSlope 0)), R.mul_inv_cancel (fun e => (hk_pos 0).2 e.symm), R.one_mul, R.one_mul] at h5
        exact h5
      have hp'2_le : p'.2 ≤ 1 := R.le_trans (R.le_abs_self p'.2) (R.le_trans (abs_snd_le_maxSlanted nx ny p'.1 p'.2 M) hp')
      have hq'2_le : q'.2 ≤ 1 := R.le_trans (R.le_abs_self q'.2) (R.le_trans (abs_snd_le_maxSlanted nx ny q'.1 q'.2 M) hq')
      have hdv_lt : R.abs (p'.2 - q'.2) < 2 * c * d := by
        have htri : R.abs (p'.2 - q'.2) ≤ (1 - p'.2) + (1 - q'.2) := by
          have e : p'.2 - q'.2 = (1 - q'.2) - (1 - p'.2) := by
            simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            calc p'.2 + -q'.2 = ((1 : R) + -1) + (p'.2 + -q'.2) := by rw [R.add_neg_cancel, R.zero_add]
              _ = 1 + -q'.2 + (-1 + p'.2) := by ac_rfl
          rw [e, R.sub_eq_add_neg]
          exact R.le_trans (R.abs_add_le _ _) (by
            rw [R.abs_neg, R.abs_of_nonneg (R.sub_nonneg_of_le hq'2_le), R.abs_of_nonneg (R.sub_nonneg_of_le hp'2_le), R.add_comm]
            exact R.le_refl _)
        exact R.lt_of_le_of_lt htri hsum_v
      have hd_eta1 : d ≤ eta1 := R.le_trans hd_eta (R.min_le_left _ _)
      have h2cd_lt_a : 2 * c * d < a := by
        have h1 : d ≤ a / (4 * c) := R.le_trans hd_eta1 (R.min_le_left _ _)
        have h2 := R.mul_le_mul_of_nonneg_left h1 (R.mul_pos R.zero_lt_two hc_pos).1
        have e : (2 * c) * (a / (4 * c)) = a / 2 := by
          have h4c0 : 4 * c ≠ 0 := fun e => (R.mul_pos h4pos hc_pos).2 e.symm
          have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
          have h4eq : (4 : R) = 2 * 2 := by
            change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
            rw [← R.ofQ_mul]; congr 1
          have hinv : (2 * c) * R.inv (4 * c) = R.inv 2 := by
            have h1' : ((2 * c) * R.inv (4 * c)) * 2 = 1 := by
              rw [R.mul_comm ((2 * c) * R.inv (4 * c)) 2, ← R.mul_assoc, ← R.mul_assoc 2 2 c, ← h4eq, R.mul_inv_cancel h4c0]
            calc (2 * c) * R.inv (4 * c) = ((2 * c) * R.inv (4 * c)) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
              _ = (((2 * c) * R.inv (4 * c)) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
              _ = R.inv 2 := by rw [h1', R.one_mul]
          change (2 * c) * (a * R.inv (4 * c)) = a * R.inv 2
          calc (2 * c) * (a * R.inv (4 * c)) = a * ((2 * c) * R.inv (4 * c)) := by ac_rfl
            _ = a * R.inv 2 := by rw [hinv]
        rw [e] at h2
        exact R.lt_of_le_of_lt h2 (by have := R.add_lt_add_left (R.half_pos ha0) (a / 2); rw [R.add_zero, R.half_add_half] at this; exact this)
      -- Now show E.val (vsub p' q') < a + d, contradicting hpq'!
      have hcontra : E.val (vsub p' q') < a + d := by
        -- Show every component of maxSlanted is < a + d
        have hcomp : ∀ k : Nat, k ≤ M → maxSlanted nx ny (p'.1 - q'.1) (p'.2 - q'.2) k < a + d := by
          intro k hk
          induction k with
          | zero =>
            unfold maxSlanted; unfold R.max; split
            · exact R.lt_of_lt_of_le (R.lt_trans hdv_lt h2cd_lt_a) (by have := R.add_le_add_left hd0 a; rw [R.add_zero] at this; exact this)
            · exact hdu_lt
          | succ m ih =>
            unfold maxSlanted; unfold R.max; split
            · have hmM : m < M := by omega
              have h1 : nx m * R.abs (p'.1 - q'.1) + ny m * R.abs (p'.2 - q'.2) < nxMax * (a + d) + 2 * c * d := by
                have ha1 : nx m * R.abs (p'.1 - q'.1) ≤ nxMax * (a + d) :=
                  R.le_trans (R.mul_le_mul_of_nonneg_right (hnx_le_max m hmM) (R.abs_nonneg _))
                             (R.mul_le_mul_of_nonneg_left hdu_lt.1 hnxMax_nn)
                have ha2 : ny m * R.abs (p'.2 - q'.2) < 2 * c * d :=
                  R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_right (hny_lt1 m).1 (R.abs_nonneg _)) (by rw [R.one_mul]; exact hdv_lt)
                exact R.lt_of_le_of_lt (R.add_le_add_right ha1 _) (R.add_lt_add_left ha2 _)
              have h2 : nxMax * (a + d) + 2 * c * d < a := by
                -- Equivalent to (nxMax + 2*c) * d < a * (1 - nxMax)
                have hd_le : d ≤ a * (1 - nxMax) / (2 * (nxMax + 2 * c)) := R.le_trans hd_eta1 (R.min_le_right _ _)
                have hden : 0 < nxMax + 2 * c :=
                  R.lt_of_le_of_lt hnxMax_nn (by have := R.add_lt_add_left (R.mul_pos R.zero_lt_two hc_pos) nxMax; rw [R.add_zero] at this; exact this)
                have h3 := R.mul_le_mul_of_nonneg_left hd_le hden.1
                have e : (nxMax + 2 * c) * (a * (1 - nxMax) / (2 * (nxMax + 2 * c))) = a * (1 - nxMax) / 2 := by
                  have h2d0 : 2 * (nxMax + 2 * c) ≠ 0 := fun e => (R.mul_pos R.zero_lt_two hden).2 e.symm
                  have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
                  have hinv : (nxMax + 2 * c) * R.inv (2 * (nxMax + 2 * c)) = R.inv 2 := by
                    have h1' : ((nxMax + 2 * c) * R.inv (2 * (nxMax + 2 * c))) * 2 = 1 := by
                      rw [R.mul_comm (_ * _) 2, ← R.mul_assoc, R.mul_inv_cancel h2d0]
                    calc (nxMax + 2 * c) * R.inv (2 * (nxMax + 2 * c))
                        = ((nxMax + 2 * c) * R.inv (2 * (nxMax + 2 * c))) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
                      _ = (((nxMax + 2 * c) * R.inv (2 * (nxMax + 2 * c))) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
                      _ = R.inv 2 := by rw [h1', R.one_mul]
                  change (nxMax + 2 * c) * ((a * (1 - nxMax)) * R.inv (2 * (nxMax + 2 * c))) = (a * (1 - nxMax)) * R.inv 2
                  rw [R.mul_comm (a * (1 - nxMax)), ← R.mul_assoc, hinv, R.mul_comm]
                rw [e] at h3
                have hlt_a1 : (nxMax + 2 * c) * d < a * (1 - nxMax) :=
                  R.lt_of_le_of_lt h3 (by
                    have hpos := R.mul_pos ha0 (R.sub_pos_of_lt hnxMax_lt1)
                    have := R.add_lt_add_left (R.half_pos hpos) (a * (1 - nxMax) / 2)
                    rw [R.add_zero, R.half_add_half] at this; exact this)
                have hadd := R.add_lt_add_left hlt_a1 (nxMax * a)
                have el : nxMax * a + (nxMax + 2 * c) * d = nxMax * (a + d) + 2 * c * d := by
                  rw [R.right_distrib, R.left_distrib, R.add_assoc]
                have er : nxMax * a + a * (1 - nxMax) = a := by
                  rw [R.sub_eq_add_neg, R.left_distrib, R.mul_one, R.mul_neg, R.mul_comm a nxMax,
                      R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
                rw [el, er] at hadd; exact hadd
              exact R.lt_of_lt_of_le (R.lt_trans h1 h2) (by have := R.add_le_add_left hd0 a; rw [R.add_zero] at this; exact this)
            · exact ih (by omega)
        exact hcomp M (Nat.le_refl M)
      exact R.not_lt_of_le hpq' hcontra
    -- Type 2 (positive sign): (p.1 + q.1)/2 ≤ 1 - c*d
    have htype2 : ∀ p' q' : Vec2, E.val p' ≤ 1 → E.val q' ≤ 1 → a + d ≤ E.val (vsub p' q') →
        (p'.1 + q'.1) / 2 ≤ 1 - c * d := by
      intro p' q' hp' hq' hpq'
      apply R.le_of_not_lt; intro hgt
      have hsum_u : (1 - p'.1) + (1 - q'.1) < 2 * c * d := by
        have h1 := R.mul_lt_mul_of_pos_left hgt R.zero_lt_two
        have e1 : 2 * ((p'.1 + q'.1) / 2) = p'.1 + q'.1 := by
          change 2 * ((p'.1 + q'.1) * R.inv 2) = p'.1 + q'.1
          rw [R.mul_comm 2, R.mul_assoc, R.mul_comm (R.inv 2) 2, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.mul_one]
        have e2 : 2 * (1 - c * d) = 2 - 2 * c * d := by
          rw [R.sub_eq_add_neg, R.left_distrib, R.mul_one, R.mul_neg, ← R.mul_assoc]; rfl
        rw [e1, e2] at h1
        have h2 := R.add_lt_add_left (R.lt_of_sub_pos (by
          have := R.sub_pos_of_lt h1
          have e : -(2 - 2 * c * d) - -(p'.1 + q'.1) = (p'.1 + q'.1) - (2 - 2 * c * d) := by
            rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
          rw [e]; exact this)) (2 : R)
        have e3 : 2 + -(2 - 2 * c * d) = 2 * c * d := by
          rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
        have e4 : 2 + -(p'.1 + q'.1) = (1 - p'.1) + (1 - q'.1) := by
          rw [← R.one_add_one, R.neg_add, R.add_assoc 1, ← R.add_assoc 1 (-p'.1), R.add_comm 1 (-p'.1),
              R.add_assoc (-p'.1), ← R.add_assoc 1]; rfl
        rw [e3, e4] at h2; exact h2
      -- From last slanted normal (M - 1): kSlope (M-1) * u + |v| ≤ bInt (M-1) = kSlope (M-1) + y0
      have hbM1_eq : bInt (M - 1) = kSlope (M - 1) + y0 := by
        have h1 := hbInt_eq_next (M - 1)
        have hM1 : M - 1 + 1 = M := by omega
        rw [hM1, hxM_eq, hyM_eq, R.mul_one] at h1; exact h1.symm
      have hv_bound : ∀ x : Vec2, E.val x ≤ 1 → R.abs x.2 ≤ y0 + kSlope (M - 1) * (1 - x.1) := by
        intro x hx
        have h1 : nx (M - 1) * R.abs x.1 + ny (M - 1) * R.abs x.2 ≤ 1 :=
          R.le_trans (slanted_le_maxSlanted nx ny x.1 x.2 M (M - 1) (by omega)) hx
        have hbne : bInt (M - 1) ≠ 0 := fun e => (hb_pos (M - 1)).2 e.symm
        have h3 : kSlope (M - 1) * R.abs x.1 + R.abs x.2 ≤ bInt (M - 1) := by
          have t := R.mul_le_mul_of_nonneg_right h1 (hb_pos (M - 1)).1
          have e1 : (nx (M - 1) * R.abs x.1 + ny (M - 1) * R.abs x.2) * bInt (M - 1) = kSlope (M - 1) * R.abs x.1 + R.abs x.2 := by
            dsimp only [nx, ny]; rw [R.right_distrib]
            congr 1
            · change (kSlope (M - 1) * R.inv (bInt (M - 1))) * R.abs x.1 * bInt (M - 1) = kSlope (M - 1) * R.abs x.1
              calc (kSlope (M - 1) * R.inv (bInt (M - 1))) * R.abs x.1 * bInt (M - 1)
                  = (kSlope (M - 1) * R.abs x.1) * (bInt (M - 1) * R.inv (bInt (M - 1))) := by ac_rfl
                _ = kSlope (M - 1) * R.abs x.1 := by rw [R.mul_inv_cancel hbne, R.mul_one]
            · change (1 * R.inv (bInt (M - 1))) * R.abs x.2 * bInt (M - 1) = R.abs x.2
              calc (1 * R.inv (bInt (M - 1))) * R.abs x.2 * bInt (M - 1)
                  = R.abs x.2 * (bInt (M - 1) * R.inv (bInt (M - 1))) := by rw [R.one_mul]; ac_rfl
                _ = R.abs x.2 := by rw [R.mul_inv_cancel hbne, R.mul_one]
          rw [e1, R.one_mul] at t; exact t
        have h4 : kSlope (M - 1) * x.1 + R.abs x.2 ≤ kSlope (M - 1) + y0 := by
          rw [← hbM1_eq]; exact R.le_trans (R.add_le_add_right (R.mul_le_mul_of_nonneg_left (R.le_abs_self x.1) (hk_pos (M - 1)).1) _) h3
        have t := R.add_le_add_right h4 (-(kSlope (M - 1) * x.1))
        rw [R.add_comm (kSlope (M - 1) * x.1), R.add_assoc (R.abs x.2), R.add_neg_cancel, R.add_zero] at t
        have er : (kSlope (M - 1) + y0) + -(kSlope (M - 1) * x.1) = y0 + kSlope (M - 1) * (1 - x.1) := by
          rw [R.sub_eq_add_neg, R.left_distrib, R.mul_one, R.mul_neg]; ac_rfl
        rw [er] at t; exact t
      have hp'1_le : p'.1 ≤ 1 := R.le_trans (R.le_abs_self p'.1) (R.le_trans (abs_fst_le_maxSlanted nx ny p'.1 p'.2 M) hp')
      have hq'1_le : q'.1 ≤ 1 := R.le_trans (R.le_abs_self q'.1) (R.le_trans (abs_fst_le_maxSlanted nx ny q'.1 q'.2 M) hq')
      have hdu_lt : R.abs (p'.1 - q'.1) < 2 * c * d := by
        have htri : R.abs (p'.1 - q'.1) ≤ (1 - p'.1) + (1 - q'.1) := by
          have e : p'.1 - q'.1 = (1 - q'.1) - (1 - p'.1) := by
            simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            calc p'.1 + -q'.1 = ((1 : R) + -1) + (p'.1 + -q'.1) := by rw [R.add_neg_cancel, R.zero_add]
              _ = 1 + -q'.1 + (-1 + p'.1) := by ac_rfl
          rw [e, R.sub_eq_add_neg]
          exact R.le_trans (R.abs_add_le _ _) (by
            rw [R.abs_neg, R.abs_of_nonneg (R.sub_nonneg_of_le hq'1_le), R.abs_of_nonneg (R.sub_nonneg_of_le hp'1_le), R.add_comm]
            exact R.le_refl _)
        exact R.lt_of_le_of_lt htri hsum_u
      have hdv_lt : R.abs (p'.2 - q'.2) < 2 * y0 + kmax * (2 * c * d) := by
        have htri : R.abs (p'.2 - q'.2) ≤ R.abs p'.2 + R.abs q'.2 := by
          rw [R.sub_eq_add_neg]; exact R.le_trans (R.abs_add_le _ _) (by rw [R.abs_neg]; exact R.le_refl _)
        have hsum_v : R.abs p'.2 + R.abs q'.2 ≤ 2 * y0 + kSlope (M - 1) * ((1 - p'.1) + (1 - q'.1)) := by
          have h := R.add_le_add (hv_bound p' hp') (hv_bound q' hq')
          have e : (y0 + kSlope (M - 1) * (1 - p'.1)) + (y0 + kSlope (M - 1) * (1 - q'.1)) =
                   2 * y0 + kSlope (M - 1) * ((1 - p'.1) + (1 - q'.1)) := by
            rw [R.left_distrib, ← R.one_add_one, R.right_distrib, R.one_mul]; ac_rfl
          rw [e] at h; exact h
        have hlt_k : kSlope (M - 1) * ((1 - p'.1) + (1 - q'.1)) < kmax * (2 * c * d) :=
          R.lt_of_le_of_lt (R.mul_le_mul_of_nonneg_right (hk_le_kmax (M - 1) (by omega))
                             (R.add_le_add (R.sub_nonneg_of_le hp'1_le) (R.sub_nonneg_of_le hq'1_le) |> fun t => by rw [R.add_zero] at t; exact t))
                           (R.mul_lt_mul_of_pos_left hsum_u hkmax_pos)
        exact R.lt_of_le_of_lt (R.le_trans htri hsum_v) (R.add_lt_add_left hlt_k (2 * y0))
      have hd_eta2 : d ≤ eta2 := R.le_trans hd_eta (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _))
      have htot_lt : R.abs (p'.1 - q'.1) + R.abs (p'.2 - q'.2) < a := by
        have h1 := R.add_lt_add hdu_lt hdv_lt
        have e : 2 * c * d + (2 * y0 + kmax * (2 * c * d)) = 2 * y0 + (1 + kmax) * (2 * c * d) := by
          rw [R.right_distrib 1 kmax (2 * c * d), R.one_mul]; ac_rfl
        rw [e] at h1
        have h2 : (1 + kmax) * (2 * c * d) ≤ (a - 2 * y0) / 2 := by
          have hm := R.mul_le_mul_of_nonneg_left hd_eta2 (R.mul_pos h1kmax_pos (R.mul_pos R.zero_lt_two hc_pos)).1
          have e2 : (1 + kmax) * (2 * c) * eta2 = (a - 2 * y0) / 2 := by
            dsimp only [eta2]
            have h4eq : (4 : R) = 2 * 2 := by
              change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
              rw [← R.ofQ_mul]; congr 1
            have hden0 : 4 * (1 + kmax) * c ≠ 0 := fun e => (R.mul_pos (R.mul_pos h4pos h1kmax_pos) hc_pos).2 e.symm
            have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
            have hinv : ((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c) = R.inv 2 := by
              have h1' : (((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c)) * 2 = 1 := by
                have e3 : 2 * ((1 + kmax) * (2 * c)) = 4 * (1 + kmax) * c := by rw [h4eq]; ac_rfl
                rw [R.mul_comm (_ * _) 2, ← R.mul_assoc, e3, R.mul_inv_cancel hden0]
              calc ((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c)
                  = (((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c)) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
                _ = ((((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c)) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
                _ = R.inv 2 := by rw [h1', R.one_mul]
            change ((1 + kmax) * (2 * c)) * ((a - 2 * y0) * R.inv (4 * (1 + kmax) * c)) = (a - 2 * y0) * R.inv 2
            calc ((1 + kmax) * (2 * c)) * ((a - 2 * y0) * R.inv (4 * (1 + kmax) * c))
                = (a - 2 * y0) * (((1 + kmax) * (2 * c)) * R.inv (4 * (1 + kmax) * c)) := by ac_rfl
              _ = (a - 2 * y0) * R.inv 2 := by rw [hinv]
          rw [e2, R.mul_assoc (1 + kmax) (2 * c) d] at hm; exact hm
        have h3 : 2 * y0 + (1 + kmax) * (2 * c * d) ≤ a := by
          have hhalf : (a - 2 * y0) / 2 ≤ a - 2 * y0 := by
            have := R.add_le_add_left (R.half_pos (R.sub_pos_of_lt h2y0_lt_a)).1 ((a - 2 * y0) / 2)
            rw [R.add_zero, R.half_add_half] at this; exact this
          have h := R.add_le_add_left (R.le_trans h2 hhalf) (2 * y0)
          have e3 : 2 * y0 + (a - 2 * y0) = a := by
            rw [R.sub_eq_add_neg, R.add_comm a, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
          rw [e3] at h; exact h
        exact R.lt_of_lt_of_le h1 h3
      exact R.not_lt_of_le hpq' (R.lt_of_le_of_lt (hE_le_l1 (p'.1 - q'.1) (p'.2 - q'.2))
        (R.lt_of_lt_of_le htot_lt (by have := R.add_le_add_left hd0 a; rw [R.add_zero] at this; exact this)))
    -- Type 3 (positive quadrant): for every j < M, nx j * (p'.1 + q'.1)/2 + ny j * (p'.2 + q'.2)/2 ≤ 1 - c*d
    have htype3 : ∀ j : Nat, j < M → ∀ p' q' : Vec2, E.val p' ≤ 1 → E.val q' ≤ 1 → a + d ≤ E.val (vsub p' q') →
        nx j * ((p'.1 + q'.1) / 2) + ny j * ((p'.2 + q'.2) / 2) ≤ 1 - c * d := by
      intro j hj p' q' hp' hq' hpq'
      apply R.le_of_not_lt; intro hgt
      have hbj_pos := hb_pos j
      have hbj_ne : bInt j ≠ 0 := fun e => hbj_pos.2 e.symm
      -- Helper: kSlope i * x.1 + x.2 ≤ bInt i for all i < M and E.val x ≤ 1
      have hsupp : ∀ (i : Nat), i < M → ∀ x : Vec2, E.val x ≤ 1 → kSlope i * x.1 + x.2 ≤ bInt i := by
        intro i hi x hx
        have h1 : nx i * R.abs x.1 + ny i * R.abs x.2 ≤ 1 :=
          R.le_trans (slanted_le_maxSlanted nx ny x.1 x.2 M i hi) hx
        have hbi_ne : bInt i ≠ 0 := fun e => (hb_pos i).2 e.symm
        have h3 : kSlope i * R.abs x.1 + R.abs x.2 ≤ bInt i := by
          have t := R.mul_le_mul_of_nonneg_right h1 (hb_pos i).1
          have e1 : (nx i * R.abs x.1 + ny i * R.abs x.2) * bInt i = kSlope i * R.abs x.1 + R.abs x.2 := by
            dsimp only [nx, ny]; rw [R.right_distrib]
            congr 1
            · change (kSlope i * R.inv (bInt i)) * R.abs x.1 * bInt i = kSlope i * R.abs x.1
              calc (kSlope i * R.inv (bInt i)) * R.abs x.1 * bInt i
                  = (kSlope i * R.abs x.1) * (bInt i * R.inv (bInt i)) := by ac_rfl
                _ = kSlope i * R.abs x.1 := by rw [R.mul_inv_cancel hbi_ne, R.mul_one]
            · change (1 * R.inv (bInt i)) * R.abs x.2 * bInt i = R.abs x.2
              calc (1 * R.inv (bInt i)) * R.abs x.2 * bInt i
                  = R.abs x.2 * (bInt i * R.inv (bInt i)) := by rw [R.one_mul]; ac_rfl
                _ = R.abs x.2 := by rw [R.mul_inv_cancel hbi_ne, R.mul_one]
          rw [e1, R.one_mul] at t; exact t
        exact R.le_trans (R.add_le_add (R.mul_le_mul_of_nonneg_left (R.le_abs_self x.1) (hk_pos i).1) (R.le_abs_self x.2)) h3
      have hsum_lin : 2 * bInt j - 2 * bInt j * c * d < (kSlope j * p'.1 + p'.2) + (kSlope j * q'.1 + q'.2) := by
        have h1 := R.mul_lt_mul_of_pos_right hgt (R.mul_pos R.zero_lt_two hbj_pos)
        have el : (nx j * ((p'.1 + q'.1) / 2) + ny j * ((p'.2 + q'.2) / 2)) * (2 * bInt j) =
                  (kSlope j * p'.1 + p'.2) + (kSlope j * q'.1 + q'.2) := by
          dsimp only [nx, ny]; rw [R.right_distrib]
          have t1 : (kSlope j * R.inv (bInt j)) * ((p'.1 + q'.1) * R.inv 2) * (2 * bInt j) = kSlope j * (p'.1 + q'.1) := by
            calc (kSlope j * R.inv (bInt j)) * ((p'.1 + q'.1) * R.inv 2) * (2 * bInt j)
                = (kSlope j * (p'.1 + q'.1)) * ((bInt j * R.inv (bInt j)) * (2 * R.inv 2)) := by ac_rfl
              _ = kSlope j * (p'.1 + q'.1) := by
                  rw [R.mul_inv_cancel hbj_ne, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.mul_one, R.mul_one]
          have t2 : (1 * R.inv (bInt j)) * ((p'.2 + q'.2) * R.inv 2) * (2 * bInt j) = p'.2 + q'.2 := by
            calc (1 * R.inv (bInt j)) * ((p'.2 + q'.2) * R.inv 2) * (2 * bInt j)
                = (p'.2 + q'.2) * ((bInt j * R.inv (bInt j)) * (2 * R.inv 2)) := by rw [R.one_mul]; ac_rfl
              _ = p'.2 + q'.2 := by
                  rw [R.mul_inv_cancel hbj_ne, R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm), R.mul_one, R.mul_one]
          change (kSlope j * R.inv (bInt j)) * ((p'.1 + q'.1) * R.inv 2) * (2 * bInt j) +
                 (1 * R.inv (bInt j)) * ((p'.2 + q'.2) * R.inv 2) * (2 * bInt j) = _
          rw [t1, t2, R.left_distrib]; ac_rfl
        have er : (1 - c * d) * (2 * bInt j) = 2 * bInt j - 2 * bInt j * c * d := by
          rw [R.sub_eq_add_neg, R.right_distrib, R.one_mul, R.neg_mul]; congr 1; congr 1; ac_rfl
        rw [el, er] at h1; exact h1
      have hlin_p : bInt j - 2 * bInt j * c * d < kSlope j * p'.1 + p'.2 := by
        have hq_le := hsupp j hj q' hq'
        have h1 := R.add_lt_add_right hsum_lin (-(kSlope j * q'.1 + q'.2))
        rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at h1
        have h2 : bInt j - 2 * bInt j * c * d ≤ (2 * bInt j - 2 * bInt j * c * d) + -(kSlope j * q'.1 + q'.2) := by
          have t := R.add_le_add_left (R.neg_le_neg hq_le) (2 * bInt j - 2 * bInt j * c * d)
          have e : (2 * bInt j - 2 * bInt j * c * d) + -(bInt j) = bInt j - 2 * bInt j * c * d := by
            have h2b : 2 * bInt j + -(bInt j) = bInt j := by
              rw [← R.one_add_one, R.right_distrib, R.one_mul, R.add_assoc, R.add_neg_cancel, R.add_zero]
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg]
            calc 2 * bInt j + -(2 * bInt j * c * d) + -(bInt j)
                = (2 * bInt j + -(bInt j)) + -(2 * bInt j * c * d) := by ac_rfl
              _ = bInt j + -(2 * bInt j * c * d) := by rw [h2b]
          rw [e] at t; exact t
        exact R.lt_of_le_of_lt h2 h1
      have hlin_q : bInt j - 2 * bInt j * c * d < kSlope j * q'.1 + q'.2 := by
        have hp_le := hsupp j hj p' hp'
        have h1 := R.add_lt_add_left hsum_lin (-(kSlope j * p'.1 + p'.2))
        rw [← R.add_assoc, R.neg_add_cancel, R.zero_add] at h1
        have h2 : bInt j - 2 * bInt j * c * d ≤ -(kSlope j * p'.1 + p'.2) + (2 * bInt j - 2 * bInt j * c * d) := by
          rw [R.add_comm]
          have t := R.add_le_add_left (R.neg_le_neg hp_le) (2 * bInt j - 2 * bInt j * c * d)
          have e : (2 * bInt j - 2 * bInt j * c * d) + -(bInt j) = bInt j - 2 * bInt j * c * d := by
            have h2b : 2 * bInt j + -(bInt j) = bInt j := by
              rw [← R.one_add_one, R.right_distrib, R.one_mul, R.add_assoc, R.add_neg_cancel, R.add_zero]
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg]
            calc 2 * bInt j + -(2 * bInt j * c * d) + -(bInt j)
                = (2 * bInt j + -(bInt j)) + -(2 * bInt j * c * d) := by ac_rfl
              _ = bInt j + -(2 * bInt j * c * d) := by rw [h2b]
          rw [e] at t; exact t
        exact R.lt_of_le_of_lt h2 h1
      have hu_interval : ∀ x : Vec2, E.val x ≤ 1 → bInt j - 2 * bInt j * c * d < kSlope j * x.1 + x.2 →
          xPt j - 2 * bMax * c * d / gamma < x.1 ∧ x.1 < xPt (j + 1) + 2 * bMax * c * d / gamma := by
        intro x hx hlin
        have hb_le : 2 * bInt j * c * d ≤ 2 * bMax * c * d :=
          R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left (hb_le_bMax j hj) R.zero_lt_two.1) hc_pos.1) hd0
        constructor
        · cases hj0 : j with
          | zero =>
            rw [hj0] at hlin
            have hx2_le1 : x.2 ≤ 1 := R.le_trans (R.le_abs_self x.2) (R.le_trans (abs_snd_le_maxSlanted nx ny x.1 x.2 M) hx)
            have h1 : kSlope 0 * (a / 2) - 2 * bInt 0 * c * d < kSlope 0 * x.1 := by
              have hlin' : kSlope 0 * (a / 2) + 1 - 2 * bInt 0 * c * d < kSlope 0 * x.1 + x.2 := by
                have e0 : kSlope 0 * (a / 2) + 1 - 2 * bInt 0 * c * d = bInt 0 - 2 * bInt 0 * c * d := by
                  congr 1; exact hb0_eq.symm
                rw [e0]; exact hlin
              have t := R.add_lt_add_right hlin' (-x.2)
              rw [R.add_assoc, R.add_neg_cancel, R.add_zero] at t
              have t2 : kSlope 0 * (a / 2) - 2 * bInt 0 * c * d ≤ (kSlope 0 * (a / 2) + 1 - 2 * bInt 0 * c * d) + -x.2 := by
                have h := R.add_le_add_left (R.neg_le_neg hx2_le1) (kSlope 0 * (a / 2) + 1 - 2 * bInt 0 * c * d)
                have e : (kSlope 0 * (a / 2) + 1 - 2 * bInt 0 * c * d) + -1 = kSlope 0 * (a / 2) - 2 * bInt 0 * c * d := by
                  rw [R.sub_eq_add_neg, R.sub_eq_add_neg]
                  calc kSlope 0 * (a / 2) + 1 + -(2 * bInt 0 * c * d) + -1
                      = ((1 : R) + -1) + (kSlope 0 * (a / 2) + -(2 * bInt 0 * c * d)) := by ac_rfl
                    _ = kSlope 0 * (a / 2) + -(2 * bInt 0 * c * d) := by rw [R.add_neg_cancel, R.zero_add]
                rw [e] at h; exact h
              exact R.lt_of_le_of_lt t2 t
            have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos (hk_pos 0))
            rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul,
                R.mul_comm (kSlope 0) (a / 2), R.mul_assoc (a / 2), R.mul_inv_cancel (fun e => (hk_pos 0).2 e.symm), R.mul_one,
                R.mul_comm (kSlope 0) x.1, R.mul_assoc x.1, R.mul_inv_cancel (fun e => (hk_pos 0).2 e.symm), R.mul_one] at h2
            have hx0_eq : xPt 0 = a / 2 := by
              dsimp only [xPt, sPt]; have h0 : R.ofNat 0 / R.ofNat M = 0 := by change 0 * R.inv _ = 0; exact R.zero_mul _
              rw [h0, R.mul_zero, R.add_zero]
            rw [hx0_eq]
            have hgam : gamma ≤ kSlope 0 := R.min_le_left _ _
            have hinv_le : R.inv (kSlope 0) ≤ R.inv gamma := by
              have t := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hgam (R.inv_pos hgamma_pos).1) (R.inv_pos (hk_pos 0)).1
              rw [R.mul_comm (R.inv gamma), R.mul_inv_cancel (fun e => hgamma_pos.2 e.symm), R.one_mul,
                  R.mul_assoc, R.mul_inv_cancel (fun e => (hk_pos 0).2 e.symm), R.mul_one] at t; exact t
            have hterm : 2 * bInt 0 * c * d * R.inv (kSlope 0) ≤ 2 * bMax * c * d / gamma := by
              have hb0_le : 2 * bInt 0 * c * d ≤ 2 * bMax * c * d := by rw [← hj0]; exact hb_le
              exact R.le_trans (R.mul_le_mul_of_nonneg_right hb0_le (R.inv_pos (hk_pos 0)).1)
                               (R.mul_le_mul_of_nonneg_left hinv_le (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hbMax_pos.1) hc_pos.1) hd0))
            exact R.lt_of_le_of_lt (R.add_le_add_left (R.neg_le_neg hterm) (a / 2)) h2
          | succ m =>
            rw [hj0] at hlin
            have hmM : m < M := by omega
            have hprev := hsupp m hmM x hx
            -- Subtract: (kSlope (m+1) - kSlope m) * x.1 > (bInt (m+1) - bInt m) - 2 * bInt (m+1) * c * d
            have h1 : (bInt (m + 1) - bInt m) - 2 * bInt (m + 1) * c * d < (kSlope (m + 1) - kSlope m) * x.1 := by
              have t := R.add_lt_add_right hlin (-(kSlope m * x.1 + x.2))
              have er : (kSlope (m + 1) * x.1 + x.2) + -(kSlope m * x.1 + x.2) = (kSlope (m + 1) - kSlope m) * x.1 := by
                rw [R.neg_add, R.add_assoc (kSlope (m + 1) * x.1), ← R.add_assoc x.2, R.add_comm x.2 (-(kSlope m * x.1)),
                    R.add_assoc (-(kSlope m * x.1)), R.add_neg_cancel, R.add_zero, ← R.neg_mul, ← R.right_distrib, ← R.sub_eq_add_neg]
              rw [er] at t
              have tl : (bInt (m + 1) - bInt m) - 2 * bInt (m + 1) * c * d ≤ (bInt (m + 1) - 2 * bInt (m + 1) * c * d) + -(kSlope m * x.1 + x.2) := by
                have h := R.add_le_add_left (R.neg_le_neg hprev) (bInt (m + 1) - 2 * bInt (m + 1) * c * d)
                have e : (bInt (m + 1) - 2 * bInt (m + 1) * c * d) + -(bInt m) = (bInt (m + 1) - bInt m) - 2 * bInt (m + 1) * c * d := by
                  simp only [R.sub_eq_add_neg]; rw [R.add_assoc (bInt (m + 1)), R.add_comm (-(2 * bInt (m + 1) * c * d)), ← R.add_assoc]
                rw [e] at h; exact h
              exact R.lt_of_le_of_lt tl t
            rw [hbInt_step m, hk_step m] at h1
            have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos hslopeStep_pos)
            rw [R.sub_eq_add_neg, R.right_distrib, R.neg_mul,
                R.mul_comm slopeStep (xPt (m + 1)), R.mul_assoc (xPt (m + 1)), R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one,
                R.mul_comm slopeStep x.1, R.mul_assoc x.1, R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one] at h2
            have hgam : gamma ≤ slopeStep := R.min_le_right _ _
            have hinv_le : R.inv slopeStep ≤ R.inv gamma := by
              have t := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hgam (R.inv_pos hgamma_pos).1) (R.inv_pos hslopeStep_pos).1
              rw [R.mul_comm (R.inv gamma), R.mul_inv_cancel (fun e => hgamma_pos.2 e.symm), R.one_mul,
                  R.mul_assoc, R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one] at t; exact t
            have hterm : 2 * bInt (m + 1) * c * d * R.inv slopeStep ≤ 2 * bMax * c * d / gamma := by
              have hb1_le : 2 * bInt (m + 1) * c * d ≤ 2 * bMax * c * d := by rw [← hj0]; exact hb_le
              exact R.le_trans (R.mul_le_mul_of_nonneg_right hb1_le (R.inv_pos hslopeStep_pos).1)
                               (R.mul_le_mul_of_nonneg_left hinv_le (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hbMax_pos.1) hc_pos.1) hd0))
            exact R.lt_of_le_of_lt (R.add_le_add_left (R.neg_le_neg hterm) (xPt (m + 1))) h2
        · -- Upper bound on x.1 using (j + 1)-th normal (or u ≤ 1 if j + 1 = M)
          by_cases hjlast : j + 1 < M
          · have hnext := hsupp (j + 1) hjlast x hx
            have h1 : (kSlope (j + 1) - kSlope j) * x.1 < (bInt (j + 1) - bInt j) + 2 * bInt j * c * d := by
              have t := R.add_lt_add_left (R.lt_of_sub_pos (by
                have := R.sub_pos_of_lt hlin
                have e : -(bInt j - 2 * bInt j * c * d) - -(kSlope j * x.1 + x.2) = (kSlope j * x.1 + x.2) - (bInt j - 2 * bInt j * c * d) := by
                  rw [R.sub_eq_add_neg, R.neg_neg, R.add_comm, ← R.sub_eq_add_neg]
                rw [e]; exact this)) (kSlope (j + 1) * x.1 + x.2)
              have el : (kSlope (j + 1) * x.1 + x.2) + -(kSlope j * x.1 + x.2) = (kSlope (j + 1) - kSlope j) * x.1 := by
                rw [R.neg_add, R.add_assoc (kSlope (j + 1) * x.1), ← R.add_assoc x.2, R.add_comm x.2 (-(kSlope j * x.1)),
                    R.add_assoc (-(kSlope j * x.1)), R.add_neg_cancel, R.add_zero, ← R.neg_mul, ← R.right_distrib, ← R.sub_eq_add_neg]
              rw [el] at t
              have tr : (kSlope (j + 1) * x.1 + x.2) + -(bInt j - 2 * bInt j * c * d) ≤ (bInt (j + 1) - bInt j) + 2 * bInt j * c * d := by
                have h := R.add_le_add_right hnext (-(bInt j - 2 * bInt j * c * d))
                have e : bInt (j + 1) + -(bInt j - 2 * bInt j * c * d) = (bInt (j + 1) - bInt j) + 2 * bInt j * c * d := by
                  rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc]; rfl
                rw [e] at h; exact h
              exact R.lt_of_lt_of_le t tr
            rw [hbInt_step j, hk_step j] at h1
            have h2 := R.mul_lt_mul_of_pos_right h1 (R.inv_pos hslopeStep_pos)
            rw [R.right_distrib,
                R.mul_comm slopeStep (xPt (j + 1)), R.mul_assoc (xPt (j + 1)), R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one,
                R.mul_comm slopeStep x.1, R.mul_assoc x.1, R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one] at h2
            have hgam : gamma ≤ slopeStep := R.min_le_right _ _
            have hinv_le : R.inv slopeStep ≤ R.inv gamma := by
              have t := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left hgam (R.inv_pos hgamma_pos).1) (R.inv_pos hslopeStep_pos).1
              rw [R.mul_comm (R.inv gamma), R.mul_inv_cancel (fun e => hgamma_pos.2 e.symm), R.one_mul,
                  R.mul_assoc, R.mul_inv_cancel (fun e => hslopeStep_pos.2 e.symm), R.mul_one] at t; exact t
            have hterm : 2 * bInt j * c * d * R.inv slopeStep ≤ 2 * bMax * c * d / gamma :=
              R.le_trans (R.mul_le_mul_of_nonneg_right hb_le (R.inv_pos hslopeStep_pos).1)
                         (R.mul_le_mul_of_nonneg_left hinv_le (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg R.zero_lt_two.1 hbMax_pos.1) hc_pos.1) hd0))
            exact R.lt_of_lt_of_le h2 (R.add_le_add_left hterm (xPt (j + 1)))
          · have hjM : j + 1 = M := by omega
            rw [hjM, hxM_eq]
            have hx1_le1 : x.1 ≤ 1 := R.le_trans (R.le_abs_self x.1) (R.le_trans (abs_fst_le_maxSlanted nx ny x.1 x.2 M) hx)
            by_cases hd_zero : d = 0
            · -- If d = 0, then x.1 ≤ 1 is not strict; actually we only need ≤ in hu_interval!
              -- Wait: if d = 0, then hgt says nx j * ((p'.1+q'.1)/2) + ny j * ((p'.2+q'.2)/2) > 1, impossible since E((p'+q')/2) ≤ 1!
              have hmid1 : E.val (vhalf (vadd p' q')) ≤ 1 := val_vhalf_vadd_le E hp' hq'
              have hle1 : nx j * ((p'.1 + q'.1) / 2) + ny j * ((p'.2 + q'.2) / 2) ≤ 1 :=
                R.le_trans (R.add_le_add (R.mul_le_mul_of_nonneg_left (R.le_abs_self _) (hnx_nn j))
                                        (R.mul_le_mul_of_nonneg_left (R.le_abs_self _) (hny_nn j)))
                           (R.le_trans (slanted_le_maxSlanted nx ny _ _ M j hj) hmid1)
              rw [hd_zero, R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero] at hgt
              exact False.elim (R.not_lt_of_le hle1 hgt)
            · have hd_pos : 0 < d := ⟨hd0, fun e => hd_zero e.symm⟩
              have hpos : 0 < 2 * bMax * c * d / gamma :=
                R.div_pos (R.mul_pos (R.mul_pos (R.mul_pos R.zero_lt_two hbMax_pos) hc_pos) hd_pos) hgamma_pos
              exact R.lt_of_le_of_lt hx1_le1 (by have := R.add_lt_add_left hpos (1 : R); rw [R.add_zero] at this; exact this)
      have hip := hu_interval p' hp' hlin_p
      have hiq := hu_interval q' hq' hlin_q
      have hdx_eq : xPt (j + 1) - xPt j = L / R.ofNat M := by
        dsimp only [xPt]
        calc a / 2 + L * sPt (j + 1) - (a / 2 + L * sPt j)
            = (a / 2 + -(a / 2)) + (L * sPt (j + 1) + -(L * sPt j)) := by
                rw [R.sub_eq_add_neg, R.neg_add]; ac_rfl
          _ = L * (sPt (j + 1) - sPt j) := by
                rw [R.add_neg_cancel, R.zero_add, ← R.mul_neg, ← R.left_distrib, ← R.sub_eq_add_neg]
          _ = L * (1 / R.ofNat M) := by rw [hsPt_step]
          _ = L / R.ofNat M := by change L * (1 * R.inv (R.ofNat M)) = L * R.inv (R.ofNat M); rw [R.one_mul]
      have hdu_lt : R.abs (p'.1 - q'.1) ≤ L / R.ofNat M + 4 * bMax * c / gamma * d := by
        have h4 : 2 * bMax * c * d / gamma + 2 * bMax * c * d / gamma = 4 * bMax * c / gamma * d := by
          have h4eq : (2 : R) + 2 = 4 := by
            change R.ofQ (Q.ofNat 2) + R.ofQ (Q.ofNat 2) = R.ofQ (Q.ofNat 4)
            rw [← R.ofQ_add]; congr 1
          change (2 * bMax * c * d) * R.inv gamma + (2 * bMax * c * d) * R.inv gamma = (4 * bMax * c * R.inv gamma) * d
          rw [← R.right_distrib, ← R.right_distrib, ← R.right_distrib, ← R.right_distrib, h4eq]; ac_rfl
        rw [R.abs_le]
        refine ⟨?_, ?_⟩
        · have t := R.add_le_add hip.1.1 (R.neg_le_neg hiq.2.1)
          have e : (xPt j - 2 * bMax * c * d / gamma) + -(xPt (j + 1) + 2 * bMax * c * d / gamma) =
                   -(L / R.ofNat M + 4 * bMax * c / gamma * d) := by
            rw [← h4, ← hdx_eq]; simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]; ac_rfl
          rw [e] at t; exact t
        · have t := R.add_le_add hip.2.1 (R.neg_le_neg hiq.1.1)
          have e : (xPt (j + 1) + 2 * bMax * c * d / gamma) + -(xPt j - 2 * bMax * c * d / gamma) =
                   L / R.ofNat M + 4 * bMax * c / gamma * d := by
            rw [← h4, ← hdx_eq]; simp only [R.sub_eq_add_neg, R.neg_add, R.neg_neg]; ac_rfl
          rw [e] at t; exact t
      have hdv_le : R.abs (p'.2 - q'.2) ≤ kmax * R.abs (p'.1 - q'.1) + 2 * bMax * c * d := by
        let lp := kSlope j * p'.1 + p'.2
        let lq := kSlope j * q'.1 + q'.2
        have hlp_hi : lp ≤ bInt j := hsupp j hj p' hp'
        have hlq_hi : lq ≤ bInt j := hsupp j hj q' hq'
        have hdiff_l : R.abs (lp - lq) ≤ 2 * bMax * c * d := by
          have hb_le : 2 * bInt j * c * d ≤ 2 * bMax * c * d :=
            R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left (hb_le_bMax j hj) R.zero_lt_two.1) hc_pos.1) hd0
          rw [R.abs_le]; refine ⟨?_, ?_⟩
          · have t := R.add_le_add hlin_p.1 (R.neg_le_neg hlq_hi)
            have e : (bInt j - 2 * bInt j * c * d) + -(bInt j) = -(2 * bInt j * c * d) := by
              rw [R.sub_eq_add_neg, R.add_comm (bInt j), R.add_assoc, R.add_neg_cancel, R.add_zero]
            rw [e] at t; exact R.le_trans (R.neg_le_neg hb_le) t
          · have t := R.add_le_add hlp_hi (R.neg_le_neg hlin_q.1)
            have e : bInt j + -(bInt j - 2 * bInt j * c * d) = 2 * bInt j * c * d := by
              rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
            rw [e] at t; exact R.le_trans t hb_le
        have hv_eq : p'.2 - q'.2 = (lp - lq) - kSlope j * (p'.1 - q'.1) := by
          dsimp only [lp, lq]
          simp only [R.sub_eq_add_neg, R.neg_add, R.left_distrib, R.mul_neg, R.neg_neg]
          calc p'.2 + -q'.2
              = (kSlope j * p'.1 + -(kSlope j * p'.1)) + (-(kSlope j * q'.1) + kSlope j * q'.1) + (p'.2 + -q'.2) := by
                  rw [R.add_neg_cancel, R.neg_add_cancel, R.add_zero, R.zero_add]
            _ = kSlope j * p'.1 + p'.2 + (-(kSlope j * q'.1) + -q'.2) + (-(kSlope j * p'.1) + kSlope j * q'.1) := by ac_rfl
        rw [hv_eq, R.sub_eq_add_neg]
        calc R.abs ((lp - lq) + -(kSlope j * (p'.1 - q'.1)))
            ≤ R.abs (lp - lq) + R.abs (-(kSlope j * (p'.1 - q'.1))) := R.abs_add_le _ _
          _ = R.abs (lp - lq) + kSlope j * R.abs (p'.1 - q'.1) := by
              rw [R.abs_neg, R.abs_mul, R.abs_of_nonneg (hk_pos j).1]
          _ ≤ 2 * bMax * c * d + kmax * R.abs (p'.1 - q'.1) :=
              R.add_le_add hdiff_l (R.mul_le_mul_of_nonneg_right (hk_le_kmax j hj) (R.abs_nonneg _))
          _ = kmax * R.abs (p'.1 - q'.1) + 2 * bMax * c * d := R.add_comm _ _
      have hd_eta3 : d ≤ eta3 := R.le_trans hd_eta (R.le_trans (R.min_le_right _ _) (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _)))
      have htot_lt : R.abs (p'.1 - q'.1) + R.abs (p'.2 - q'.2) < a := by
        have h1 : R.abs (p'.1 - q'.1) + R.abs (p'.2 - q'.2) ≤ (1 + kmax) * R.abs (p'.1 - q'.1) + 2 * bMax * c * d := by
          rw [R.right_distrib, R.one_mul, R.add_assoc]
          exact R.add_le_add_left hdv_le _
        have h2 : (1 + kmax) * R.abs (p'.1 - q'.1) + 2 * bMax * c * d ≤
                  L * (1 + kmax) / R.ofNat M + coeff3 * d := by
          have hm := R.mul_le_mul_of_nonneg_left hdu_lt h1kmax_pos.1
          rw [R.left_distrib] at hm
          have hadd := R.add_le_add_right hm (2 * bMax * c * d)
          have e1 : (1 + kmax) * (L / R.ofNat M) = L * (1 + kmax) / R.ofNat M := by
            change (1 + kmax) * (L * R.inv (R.ofNat M)) = (L * (1 + kmax)) * R.inv (R.ofNat M); ac_rfl
          have e2 : (1 + kmax) * (4 * bMax * c / gamma * d) + 2 * bMax * c * d = coeff3 * d := by
            dsimp only [coeff3]; rw [R.right_distrib ((1 + kmax) * (4 * bMax * c / gamma)) (2 * bMax * c) d, R.mul_assoc (1 + kmax)]
          rw [e1, R.add_assoc, e2] at hadd; exact hadd
        have h3 : coeff3 * d ≤ a / 4 := by
          have hm := R.mul_le_mul_of_nonneg_left hd_eta3 hcoeff3_pos.1
          have e : coeff3 * eta3 = a / 4 := by
            dsimp only [eta3]
            have h4c0 : 4 * coeff3 ≠ 0 := fun e => (R.mul_pos h4pos hcoeff3_pos).2 e.symm
            have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
            have hinv : coeff3 * R.inv (4 * coeff3) = R.inv 4 := by
              have h1' : (coeff3 * R.inv (4 * coeff3)) * 4 = 1 := by
                rw [R.mul_comm (_ * _) 4, ← R.mul_assoc, R.mul_inv_cancel h4c0]
              calc coeff3 * R.inv (4 * coeff3) = (coeff3 * R.inv (4 * coeff3)) * (4 * R.inv 4) := by rw [R.mul_inv_cancel h40, R.mul_one]
                _ = ((coeff3 * R.inv (4 * coeff3)) * 4) * R.inv 4 := (R.mul_assoc _ _ _).symm
                _ = R.inv 4 := by rw [h1', R.one_mul]
            change coeff3 * (a * R.inv (4 * coeff3)) = a * R.inv 4
            calc coeff3 * (a * R.inv (4 * coeff3)) = a * (coeff3 * R.inv (4 * coeff3)) := by ac_rfl
              _ = a * R.inv 4 := by rw [hinv]
          rw [e] at hm; exact hm
        have h4 : a / 2 + a / 4 < a := by
          have hq : a / 4 < a / 2 := by
            have h1 : a / 4 + a / 4 = a / 2 := by
              have h4eq : (4 : R) = 2 * 2 := by
                change R.ofQ (Q.ofNat 4) = R.ofQ (Q.ofNat 2) * R.ofQ (Q.ofNat 2)
                rw [← R.ofQ_mul]; congr 1
              have hinv4 : 2 * R.inv 4 = R.inv 2 := by
                have h40 : (4 : R) ≠ 0 := fun e => h4pos.2 e.symm
                have h20 : (2 : R) ≠ 0 := fun e => R.zero_lt_two.2 e.symm
                have h1' : (2 * R.inv 4) * 2 = 1 := by
                  rw [R.mul_comm (2 * R.inv 4) 2, ← R.mul_assoc, ← h4eq, R.mul_inv_cancel h40]
                calc 2 * R.inv 4 = (2 * R.inv 4) * (2 * R.inv 2) := by rw [R.mul_inv_cancel h20, R.mul_one]
                  _ = ((2 * R.inv 4) * 2) * R.inv 2 := (R.mul_assoc _ _ _).symm
                  _ = R.inv 2 := by rw [h1', R.one_mul]
              change a * R.inv 4 + a * R.inv 4 = a * R.inv 2
              rw [← R.left_distrib, ← R.one_mul (R.inv 4), ← R.right_distrib, R.one_add_one, hinv4]
            have := R.add_lt_add_left (R.div_pos ha0 h4pos) (a / 4)
            rw [R.add_zero, h1] at this; exact this
          have := R.add_lt_add_left hq (a / 2); rw [R.half_add_half] at this; exact this
        exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans h2 (R.add_le_add hstep_le_a2 h3))) h4
      exact R.not_lt_of_le hpq' (R.lt_of_le_of_lt (hE_le_l1 (p'.1 - q'.1) (p'.2 - q'.2))
        (R.lt_of_lt_of_le htot_lt (by have := R.add_le_add_left hd0 a; rw [R.add_zero] at this; exact this)))
    -- Combine Types 1, 2, 3 using 4-way symmetry of E!
    change maxSlanted nx ny ((p.1 + q.1) / 2) ((p.2 + q.2) / 2) M ≤ 1 - c * d
    rw [maxSlanted_le_iff]
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · by_cases hsign : 0 ≤ (p.1 + q.1) / 2
      · rw [R.abs_of_nonneg hsign]; exact htype2 p q hp hq hpq
      · rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le hsign))]
        have hp' : E.val (-p.1, p.2) ≤ 1 := by rw [hsym_u]; exact hp
        have hq' : E.val (-q.1, q.2) ≤ 1 := by rw [hsym_u]; exact hq
        have hpq' : a + d ≤ E.val (vsub (-p.1, p.2) (-q.1, q.2)) := by
          have e : vsub (-p.1, p.2) (-q.1, q.2) = (-(p.1 - q.1), p.2 - q.2) := by
            apply Prod.ext
            · change -p.1 - -q.1 = -(p.1 - q.1)
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            · rfl
          rw [e, hsym_u (p.1 - q.1, p.2 - q.2)]; exact hpq
        have h := htype2 (-p.1, p.2) (-q.1, q.2) hp' hq' hpq'
        have e : ((-p.1) + (-q.1)) / 2 = -((p.1 + q.1) / 2) := by
          change (-p.1 + -q.1) * R.inv 2 = -((p.1 + q.1) * R.inv 2)
          rw [← R.neg_add, R.neg_mul]
        rw [e] at h; exact h
    · by_cases hsign : 0 ≤ (p.2 + q.2) / 2
      · rw [R.abs_of_nonneg hsign]; exact htype1 p q hp hq hpq
      · rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le hsign))]
        have hp' : E.val (p.1, -p.2) ≤ 1 := by rw [hsym_v]; exact hp
        have hq' : E.val (q.1, -q.2) ≤ 1 := by rw [hsym_v]; exact hq
        have hpq' : a + d ≤ E.val (vsub (p.1, -p.2) (q.1, -q.2)) := by
          have e : vsub (p.1, -p.2) (q.1, -q.2) = (p.1 - q.1, -(p.2 - q.2)) := by
            apply Prod.ext
            · rfl
            · change -p.2 - -q.2 = -(p.2 - q.2)
              rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
          rw [e, hsym_v (p.1 - q.1, p.2 - q.2)]; exact hpq
        have h := htype1 (p.1, -p.2) (q.1, -q.2) hp' hq' hpq'
        have e : ((-p.2) + (-q.2)) / 2 = -((p.2 + q.2) / 2) := by
          change (-p.2 + -q.2) * R.inv 2 = -((p.2 + q.2) * R.inv 2)
          rw [← R.neg_add, R.neg_mul]
        rw [e] at h; exact h
    · open Classical in
      let su : R := if 0 ≤ (p.1 + q.1) / 2 then 1 else -1
      open Classical in
      let sv : R := if 0 ≤ (p.2 + q.2) / 2 then 1 else -1
      let p' : Vec2 := (su * p.1, sv * p.2)
      let q' : Vec2 := (su * q.1, sv * q.2)
      have hsym_pair : ∀ x : Vec2, E.val (su * x.1, sv * x.2) = E.val x := fun x => by
        dsimp only [su, sv]
        by_cases h1 : 0 ≤ (p.1 + q.1) / 2 <;> by_cases h2 : 0 ≤ (p.2 + q.2) / 2
        · simp only [h1, h2, ite_true, R.one_mul]
        · simp only [h1, h2, ite_true, ite_false, R.one_mul, R.neg_mul]; exact hsym_v x
        · simp only [h1, h2, ite_true, ite_false, R.one_mul, R.neg_mul]; exact hsym_u x
        · simp only [h1, h2, ite_false, R.neg_mul, R.one_mul]
          rw [hsym_u (x.1, -x.2), hsym_v x]
      have hp' : E.val p' ≤ 1 := by rw [hsym_pair]; exact hp
      have hq' : E.val q' ≤ 1 := by rw [hsym_pair]; exact hq
      have hpq' : a + d ≤ E.val (vsub p' q') := by
        have e : vsub p' q' = (su * (p.1 - q.1), sv * (p.2 - q.2)) := by
          apply Prod.ext <;> (change _ * _ - _ * _ = _ * (_ - _); rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg])
        rw [e, hsym_pair (p.1 - q.1, p.2 - q.2)]; exact hpq
      have h3 := htype3 j hj p' q' hp' hq' hpq'
      have e1 : (p'.1 + q'.1) / 2 = R.abs ((p.1 + q.1) / 2) := by
        dsimp only [p', q', su]
        by_cases h1 : 0 ≤ (p.1 + q.1) / 2
        · simp only [h1, ite_true, R.one_mul]; exact (R.abs_of_nonneg h1).symm
        · simp only [h1, ite_false, R.neg_mul, R.one_mul]
          rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h1))]
          change (-p.1 + -q.1) * R.inv 2 = -((p.1 + q.1) * R.inv 2); rw [← R.neg_add, R.neg_mul]
      have e2 : (p'.2 + q'.2) / 2 = R.abs ((p.2 + q.2) / 2) := by
        dsimp only [p', q', sv]
        by_cases h2 : 0 ≤ (p.2 + q.2) / 2
        · simp only [h2, ite_true, R.one_mul]; exact (R.abs_of_nonneg h2).symm
        · simp only [h2, ite_false, R.neg_mul, R.one_mul]
          rw [R.abs_of_nonpos (R.le_of_lt (R.lt_of_not_le h2))]
          change (-p.2 + -q.2) * R.inv 2 = -((p.2 + q.2) * R.inv 2); rw [← R.neg_add, R.neg_mul]
      rw [e1, e2] at h3; exact h3
  have hdelta_ge : ∀ eps : R, a ≤ eps → eps ≤ a + eta → c * (eps - a) ≤ delta E eps := by
    intro eps he_lo he_hi
    have he2 : eps ≤ 2 := by
      have h1 : eta ≤ 2 - a := R.le_trans (R.min_le_right _ _) (R.le_trans (R.min_le_right _ _) (R.min_le_right _ _))
      have h2 := R.add_le_add_left h1 a
      rw [R.sub_eq_add_neg, R.add_comm (2 : R), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at h2
      exact R.le_trans he_hi h2
    apply le_delta E he2
    intro p q hp hq hpq
    have hd0 : 0 ≤ eps - a := R.sub_nonneg_of_le he_lo
    have hd_eta : eps - a ≤ eta := by
      have t := R.add_le_add_right he_hi (-a)
      rw [R.add_comm a eta, R.add_assoc, R.add_neg_cancel, R.add_zero] at t; exact t
    have heq : a + (eps - a) = eps := by
      rw [R.sub_eq_add_neg, R.add_comm eps, ← R.add_assoc, R.add_neg_cancel, R.zero_add]
    have hmid := hcore (eps - a) hd0 hd_eta p q hp hq (by rw [heq]; exact hpq)
    have t := R.add_le_add_left (R.neg_le_neg hmid) (1 : R)
    rw [R.sub_eq_add_neg 1 (c * (eps - a)), R.neg_add, R.neg_neg, ← R.add_assoc, R.add_neg_cancel, R.zero_add] at t
    exact t
  have hInE : InClassE a E := by
    unfold InClassE
    apply R.le_antisymm
    · apply eps0_le_of_pos_above E
      intro eps he_gt he2
      by_cases hle : eps ≤ a + eta
      · exact R.lt_of_lt_of_le (R.mul_pos hc_pos (R.sub_pos_of_lt he_gt)) (hdelta_ge eps he_gt.1 hle)
      · have hgt : a + eta < eps := R.lt_of_not_le hle
        have h1 : 0 < c * eta := R.mul_pos hc_pos heta_pos
        have h2 : c * eta ≤ delta E (a + eta) := by
          have h := hdelta_ge (a + eta) (by have := R.add_le_add_left heta_pos.1 a; rw [R.add_zero] at this; exact this) (R.le_refl _)
          have e : (a + eta) - a = eta := by rw [R.sub_eq_add_neg, R.add_comm a eta, R.add_assoc, R.add_neg_cancel, R.add_zero]
          rw [e] at h; exact h
        exact R.lt_of_lt_of_le h1 (R.le_trans h2 (delta_mono E hgt.1 he2))
    · -- delta E a = 0, witnessed by p = (a/2, 1), q = (-(a/2), 1)
      have hp : E.val (a / 2, 1) ≤ 1 := by
        change maxSlanted nx ny (a / 2) 1 M ≤ 1
        rw [maxSlanted_le_iff]
        refine ⟨by rw [R.abs_of_nonneg (R.half_pos ha0).1, R.div_le_iff R.zero_lt_two, R.one_mul]; exact ha2.1,
                by rw [R.abs_of_nonneg R.zero_lt_one.1]; exact R.le_refl 1, fun j _ => ?_⟩
        rw [R.abs_of_nonneg (R.half_pos ha0).1, R.abs_of_nonneg R.zero_lt_one.1, R.mul_one]
        dsimp only [nx, ny]
        have e : (kSlope j / bInt j) * (a / 2) + 1 / bInt j = (kSlope j * (a / 2) + 1) / bInt j := by
          change (kSlope j * R.inv (bInt j)) * (a / 2) + 1 * R.inv (bInt j) = (kSlope j * (a / 2) + 1) * R.inv (bInt j)
          rw [R.right_distrib, R.mul_assoc (kSlope j), R.mul_comm (R.inv _) (a / 2), ← R.mul_assoc]
        rw [e, R.div_le_iff (hb_pos j), R.one_mul]; exact htop_le_b j
      have hq : E.val (-(a / 2), 1) ≤ 1 := by
        change maxSlanted nx ny (-(a / 2)) 1 M ≤ 1
        have aux : ∀ k, maxSlanted nx ny (-(a / 2)) 1 k = maxSlanted nx ny (a / 2) 1 k := by
          intro k; induction k with
          | zero => unfold maxSlanted; rw [R.abs_neg]
          | succ m ih => unfold maxSlanted; rw [ih, R.abs_neg]
        rw [aux M]; exact hp
      have hdiff_ge : a ≤ E.val (vsub (a / 2, 1) (-(a / 2), 1)) := by
        have h1 : R.abs (a / 2 - -(a / 2)) ≤ E.val (vsub (a / 2, 1) (-(a / 2), 1)) :=
          abs_fst_le_maxSlanted nx ny _ _ M
        have e : a / 2 - -(a / 2) = a := by rw [R.sub_eq_add_neg, R.neg_neg, R.half_add_half]
        rw [e, R.abs_of_nonneg ha0.1] at h1; exact h1
      have hmid_ge : 1 ≤ E.val (vhalf (vadd (a / 2, 1) (-(a / 2), 1))) := by
        have h1 : R.abs ((1 + 1) / 2) ≤ E.val (vhalf (vadd (a / 2, 1) (-(a / 2), 1))) :=
          abs_snd_le_maxSlanted nx ny _ _ M
        have e : ((1 : R) + 1) / 2 = 1 := by
          change (1 + 1) * R.inv 2 = 1; rw [R.one_add_one]; exact R.mul_inv_cancel (fun e => R.zero_lt_two.2 e.symm)
        rw [e, R.abs_of_nonneg R.zero_lt_one.1] at h1; exact h1
      have hd0 : delta E a = 0 := by
        apply R.le_antisymm _ (delta_nonneg E ha2.1)
        have h1 := delta_le E hp hq hdiff_ge
        have h2 : 1 - E.val (vhalf (vadd (a / 2, 1) (-(a / 2), 1))) ≤ 0 := by
          have := R.add_le_add_left (R.neg_le_neg hmid_ge) (1 : R); rw [R.add_neg_cancel] at this; exact this
        exact R.le_trans h1 h2
      exact le_eps0_of_delta_zero E ha0.1 ha2.1 hd0
  exact ⟨E, eta, hInE, heta_pos, fun eps h1 h2 =>
    R.le_trans (R.mul_le_mul_of_nonneg_right hc0_le_c (R.sub_nonneg_of_le h1)) (hdelta_ge eps h1 h2)⟩

end TheoremB

/-! ## Section 6: Main Theorems — Complete Resolution of Goebel's Questions 5 & 6 -/

open Norm2D

/-- **Resolution of Goebel's Question 5 (FORM-20500, Q5):**
For EVERY `a ∈ (0, 2)`, there does **NOT** exist a two-dimensional Banach space `E_a ∈ E_a`
such that `δ_E(ε) ≤ δ_{E_a}(ε)` for all `E ∈ E_a` and all `ε ∈ [a, 2)`. -/
theorem goebel_question_5_negative (a : R) (ha0 : 0 < a) (ha2 : a < 2) :
    ¬ ∃ E_a : Norm2D, InClassE a E_a ∧
      ∀ E : Norm2D, InClassE a E →
        ∀ eps : R, a ≤ eps → eps < 2 → delta E eps ≤ delta E_a eps := by
  rintro ⟨E_a, hEa_in, hmax⟩
  -- Step 1 (Theorem A): E_a has strict slope gap c1 < 1 / (2 - a) on [a, a + eta1]
  rcases TheoremA.strict_slope_gap E_a ha0 ha2 hEa_in with ⟨c1, eta1, hc1_lt, heta1_pos, hEa_ub⟩
  -- Step 2: Pick c2 strictly between c1 and 1 / (2 - a)
  let c2 : R := (c1 + 1 / (2 - a)) / 2
  have hc1_lt_c2 : c1 < c2 := by
    have t := R.mul_lt_mul_of_pos_right (R.add_lt_add_left hc1_lt c1) (R.inv_pos R.zero_lt_two)
    rw [R.right_distrib] at t
    change c1 / 2 + c1 / 2 < c2 at t
    rw [R.half_add_half] at t; exact t
  have hc2_lt : c2 < 1 / (2 - a) := by
    have t := R.mul_lt_mul_of_pos_right (R.add_lt_add_right hc1_lt (1 / (2 - a))) (R.inv_pos R.zero_lt_two)
    rw [R.right_distrib (1 / (2 - a)) (1 / (2 - a))] at t
    change c2 < (1 / (2 - a)) / 2 + (1 / (2 - a)) / 2 at t
    rw [R.half_add_half] at t; exact t
  -- Step 3 (Theorem B): Construct E ∈ E_a with δ_E(ε) ≥ c2 * (ε - a) on [a, a + eta2]
  rcases TheoremB.polyhedral_family_sharp_slope ha0 ha2 hc2_lt with ⟨E, eta2, hE_in, heta2_pos, hE_lb⟩
  -- Step 4: Evaluate at ε = a + min(eta1, min(eta2, (2 - a)/2)) ∈ (a, 2)
  have h2a : 0 < 2 - a := R.sub_pos_of_lt ha2
  let d : R := R.min eta1 (R.min eta2 ((2 - a) / 2))
  have hd_pos : 0 < d := R.min_pos heta1_pos (R.min_pos heta2_pos (R.half_pos h2a))
  let eps : R := a + d
  have he_lo : a ≤ eps := by have := R.add_le_add_left hd_pos.1 a; rw [R.add_zero] at this; exact this
  have he_lt2 : eps < 2 := by
    have hd_lt : d < 2 - a := R.lt_of_le_of_lt (R.le_trans (R.min_le_right _ _) (R.min_le_right _ _)) (by
      have := R.add_lt_add_left (R.half_pos h2a) ((2 - a) / 2); rw [R.add_zero, R.half_add_half] at this; exact this)
    have t := R.add_lt_add_left hd_lt a
    rw [R.sub_eq_add_neg, R.add_comm (2 : R), ← R.add_assoc, R.add_neg_cancel, R.zero_add] at t; exact t
  have he_eta1 : eps ≤ a + eta1 := R.add_le_add_left (R.min_le_left _ _) a
  have he_eta2 : eps ≤ a + eta2 := R.add_le_add_left (R.le_trans (R.min_le_right _ _) (R.min_le_left _ _)) a
  have h1 : delta E_a eps ≤ c1 * d := by
    have h := hEa_ub eps he_lo he_eta1
    have e : eps - a = d := by dsimp only [eps]; rw [R.sub_eq_add_neg, R.add_comm a d, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [e] at h; exact h
  have h2 : c2 * d ≤ delta E eps := by
    have h := hE_lb eps he_lo he_eta2
    have e : eps - a = d := by dsimp only [eps]; rw [R.sub_eq_add_neg, R.add_comm a d, R.add_assoc, R.add_neg_cancel, R.add_zero]
    rw [e] at h; exact h
  have h3 : delta E eps ≤ delta E_a eps := hmax E hE_in eps he_lo he_lt2
  have h4 : c2 * d ≤ c1 * d := R.le_trans h2 (R.le_trans h3 h1)
  exact R.not_lt_of_le h4 (R.mul_lt_mul_of_pos_right hc1_lt_c2 hd_pos)

/-- **Resolution of Goebel's Question 6 (FORM-20500, Q6):**
For every `a ∈ (0, 2)`, the premise of Question 6 (existence of a maximally rotund space `E_a ∈ E_a`)
is false; hence no such space exists (and uniqueness is resolved negatively/vacuously). -/
theorem goebel_question_6_no_extremal (a : R) (ha0 : 0 < a) (ha2 : a < 2) (E_a : Norm2D) (hEa : InClassE a E_a) :
    ∃ (E : Norm2D) (eps : R), InClassE a E ∧ a ≤ eps ∧ eps < 2 ∧ delta E_a eps < delta E eps := by
  apply Classical.byContradiction
  intro hnot
  apply goebel_question_5_negative a ha0 ha2
  refine ⟨E_a, hEa, fun E hE eps he_lo he_lt2 => ?_⟩
  exact R.le_of_not_lt (fun hlt => hnot ⟨E, eps, hE, he_lo, he_lt2, hlt⟩)

/-- **Sharp Asymptotic Slope for Goebel's Question 4 (FORM-20500, Q4 partial progress):**
For every `a ∈ (0, 2)`, the supremum `S_a(ε) = sup { δ_E(ε) : E ∈ E_a }` satisfies:
1. `δ_E(ε) ≤ (ε - a) / (2 - a)` for all `E ∈ E_a` and all `ε ∈ [a, 2]`, and
2. for every `c < 1 / (2 - a)`, there exist `E ∈ E_a` and `η > 0` such that
   `δ_E(ε) ≥ c (ε - a)` for all `ε ∈ [a, a + η]`. -/
theorem goebel_question_4_asymptotic_slope (a : R) (ha0 : 0 < a) (ha2 : a < 2) :
    (∀ (E : Norm2D), InClassE a E → ∀ eps : R, a ≤ eps → eps ≤ 2 → delta E eps ≤ (eps - a) / (2 - a)) ∧
    (∀ c : R, c < 1 / (2 - a) → ∃ (E : Norm2D) (eta : R), InClassE a E ∧ 0 < eta ∧
      ∀ eps : R, a ≤ eps → eps ≤ a + eta → c * (eps - a) ≤ delta E eps) :=
  ⟨fun E hE _ h1 h2 => TheoremA.universal_upper_bound E ha0 ha2 hE h1 h2,
   fun _ hc => TheoremB.polyhedral_family_sharp_slope ha0 ha2 hc⟩

#print axioms goebel_question_5_negative
#print axioms goebel_question_6_no_extremal
#print axioms goebel_question_4_asymptotic_slope

end GoebelRotundity

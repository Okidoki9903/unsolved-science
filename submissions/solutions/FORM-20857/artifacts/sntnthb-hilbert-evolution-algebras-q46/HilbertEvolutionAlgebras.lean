/-
  HilbertEvolutionAlgebras.lean
  Standalone pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms)
  Resolution of Question 46 (Hilbert evolution algebras) from:
    I. Kaygorodov, C. Martin Gonzalez, A. Viruel,
    "Evolution algebras: a survey of results and a list of open problems",
    arXiv:2610.22248 (October 2026).

  Contents:
    Section 1. Exact rationals (Q) from first principles
    Section 2. Cauchy reals (R) as a complete Archimedean ordered field
    Section 3. Absolute summability and infinite series on R
    Section 4. The real Hilbert space ell2(N, R) (inner product, Cauchy-Schwarz, completeness)
    Section 5. Hilbert evolution algebras and the multiplication-envelope operator
    Section 6. Negative resolution of Question 46 (Part 1): contractive, Hilbert-Schmidt,
               non-degenerate counterexample with dense square and an uncountable O(2)
               family of inequivalent natural orthonormal bases (including a rational
               Pythagorean basis)
    Section 7. Positive uniqueness theorem (ell1-independence => unique natural orthonormal basis)
    Section 8. Bounded automorphisms and bounded derivations (Question 46, Part 2):
               monomiality of bounded automorphisms, diagonality of bounded derivations,
               and vanishing along infinite directed paths
-/

namespace HilbertEvolution

/-! ## Section 1: Exact Rationals (`Q`) from first principles -/

structure PreQ where
  num : Int
  den : Int
  den_pos : 0 < den

def PreQ.equiv (a b : PreQ) : Prop :=
  a.num * b.den = b.num * a.den

theorem PreQ.equiv_refl (a : PreQ) : PreQ.equiv a a := rfl

theorem PreQ.equiv_symm {a b : PreQ} (h : PreQ.equiv a b) : PreQ.equiv b a := h.symm

theorem PreQ.equiv_trans {a b c : PreQ} (h1 : PreQ.equiv a b) (h2 : PreQ.equiv b c) :
    PreQ.equiv a c := by
  unfold PreQ.equiv at *
  have hb : b.den ≠ 0 := Int.ne_of_gt b.den_pos
  have hmul : (a.num * c.den) * b.den = (c.num * a.den) * b.den := by
    calc (a.num * c.den) * b.den
        = (a.num * b.den) * c.den := by grind
      _ = (b.num * a.den) * c.den := by rw [h1]
      _ = (b.num * c.den) * a.den := by grind
      _ = (c.num * b.den) * a.den := by rw [h2]
      _ = (c.num * a.den) * b.den := by grind
  exact Int.eq_of_mul_eq_mul_right hb hmul

instance PreQ.setoid : Setoid PreQ where
  r := PreQ.equiv
  iseqv := ⟨PreQ.equiv_refl, PreQ.equiv_symm, PreQ.equiv_trans⟩

abbrev Q : Type := Quotient PreQ.setoid

def Q.mk (n d : Int) (hd : 0 < d) : Q := Quotient.mk PreQ.setoid ⟨n, d, hd⟩

def Q.ofInt (n : Int) : Q := Q.mk n 1 (by decide)

def Q.ofNat (n : Nat) : Q := Q.ofInt (n : Int)

instance : OfNat Q n where ofNat := Q.ofNat n

def PreQ.add (a b : PreQ) : PreQ :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def PreQ.neg (a : PreQ) : PreQ :=
  ⟨-a.num, a.den, a.den_pos⟩

def PreQ.mul (a b : PreQ) : PreQ :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.den_pos b.den_pos⟩

def PreQ.le (a b : PreQ) : Prop :=
  a.num * b.den ≤ b.num * a.den

theorem PreQ.add_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.equiv (PreQ.add a1 b1) (PreQ.add a2 b2) := by
  unfold PreQ.equiv PreQ.add at *; dsimp only
  have h1 : (a1.num * b1.den + b1.num * a1.den) * (a2.den * b2.den) =
      (a1.num * a2.den) * (b1.den * b2.den) + (b1.num * b2.den) * (a1.den * a2.den) := by grind
  have h2 : (a2.num * b2.den + b2.num * a2.den) * (a1.den * b1.den) =
      (a2.num * a1.den) * (b1.den * b2.den) + (b2.num * b1.den) * (a1.den * a2.den) := by grind
  rw [h1, h2, ha, hb]

theorem PreQ.neg_resp {a1 a2 : PreQ} (ha : PreQ.equiv a1 a2) :
    PreQ.equiv (PreQ.neg a1) (PreQ.neg a2) := by
  unfold PreQ.equiv PreQ.neg at *; dsimp only; grind

theorem PreQ.mul_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.equiv (PreQ.mul a1 b1) (PreQ.mul a2 b2) := by
  unfold PreQ.equiv PreQ.mul at *; dsimp only
  have h1 : (a1.num * b1.num) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.num * b2.den) := by grind
  have h2 : (a2.num * b2.num) * (a1.den * b1.den) = (a2.num * a1.den) * (b2.num * b1.den) := by grind
  rw [h1, h2, ha, hb]

theorem PreQ.le_resp {a1 a2 b1 b2 : PreQ} (ha : PreQ.equiv a1 a2) (hb : PreQ.equiv b1 b2) :
    PreQ.le a1 b1 = PreQ.le a2 b2 := by
  apply propext; unfold PreQ.le PreQ.equiv at *
  have hpos1 : 0 < a2.den * b2.den := Int.mul_pos a2.den_pos b2.den_pos
  have hpos2 : 0 < a1.den * b1.den := Int.mul_pos a1.den_pos b1.den_pos
  constructor
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos1)
    have h1 : (a1.num * b1.den) * (a2.den * b2.den) = (a1.num * a2.den) * (b1.den * b2.den) := by grind
    have h2 : (b1.num * a1.den) * (a2.den * b2.den) = (b1.num * b2.den) * (a1.den * a2.den) := by grind
    rw [h1, h2, ha, hb] at hmul
    have h3 : (a2.num * a1.den) * (b1.den * b2.den) = (a2.num * b2.den) * (a1.den * b1.den) := by grind
    have h4 : (b2.num * b1.den) * (a1.den * a2.den) = (b2.num * a2.den) * (a1.den * b1.den) := by grind
    rw [h3, h4] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos2
  · intro h
    have hmul := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hpos2)
    have h1 : (a2.num * b2.den) * (a1.den * b1.den) = (a2.num * a1.den) * (b2.den * b1.den) := by grind
    have h2 : (b2.num * a2.den) * (a1.den * b1.den) = (b2.num * b1.den) * (a2.den * a1.den) := by grind
    rw [h1, h2, ← ha, ← hb] at hmul
    have h3 : (a1.num * a2.den) * (b2.den * b1.den) = (a1.num * b1.den) * (a2.den * b2.den) := by grind
    have h4 : (b1.num * b2.den) * (a2.den * a1.den) = (b1.num * a1.den) * (a2.den * b2.den) := by grind
    rw [h3, h4] at hmul
    exact Int.le_of_mul_le_mul_right hmul hpos1

def Q.add : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk PreQ.setoid (PreQ.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.add_resp ha hb))

def Q.neg : Q → Q :=
  Quotient.lift (fun a => Quotient.mk PreQ.setoid (PreQ.neg a))
    (fun _ _ ha => Quotient.sound (PreQ.neg_resp ha))

def Q.mul : Q → Q → Q :=
  Quotient.lift₂ (fun a b => Quotient.mk PreQ.setoid (PreQ.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreQ.mul_resp ha hb))

def Q.le : Q → Q → Prop :=
  Quotient.lift₂ PreQ.le (fun _ _ _ _ ha hb => PreQ.le_resp ha hb)

def Q.lt (a b : Q) : Prop := Q.le a b ∧ a ≠ b

instance : Add Q := ⟨Q.add⟩
instance : Neg Q := ⟨Q.neg⟩
instance : Sub Q := ⟨fun a b => Q.add a (Q.neg b)⟩
instance : Mul Q := ⟨Q.mul⟩
instance : LE Q := ⟨Q.le⟩
instance : LT Q := ⟨Q.lt⟩

def PreQ.inv (a : PreQ) : PreQ :=
  if h : 0 < a.num then ⟨a.den, a.num, h⟩
  else if h2 : a.num < 0 then ⟨-a.den, -a.num, by omega⟩
  else ⟨0, 1, by decide⟩

theorem PreQ.inv_resp {a b : PreQ} (h : PreQ.equiv a b) : PreQ.equiv (PreQ.inv a) (PreQ.inv b) := by
  unfold PreQ.equiv PreQ.inv at *
  have ha := a.den_pos; have hb := b.den_pos
  by_cases ha1 : 0 < a.num
  · have hb1 : 0 < b.num := Classical.byContradiction fun hnb => by
      have h1 : 0 < a.num * b.den := Int.mul_pos ha1 hb
      have h2 : b.num * a.den ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.le_of_lt ha)
      omega
    simp only [ha1, hb1, ↓reduceDIte]; grind
  · by_cases ha2 : a.num < 0
    · have hb1 : ¬ (0 < b.num) := fun hb1 => by
        have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb
        have h2 : 0 < b.num * a.den := Int.mul_pos hb1 ha
        omega
      have hb2 : b.num < 0 := Classical.byContradiction fun hnb => by
        have hb0 : b.num = 0 := by omega
        have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hb
        rw [hb0] at h; omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]; grind
    · have ha0 : a.num = 0 := by omega
      have hb0 : b.num = 0 := by
        rw [ha0, Int.zero_mul] at h
        rcases Int.mul_eq_zero.mp h.symm with h0 | h0
        · exact h0
        · omega
      have hb1 : ¬ (0 < b.num) := by omega
      have hb2 : ¬ (b.num < 0) := by omega
      simp only [ha1, ha2, hb1, hb2, ↓reduceDIte]

def Q.inv : Q → Q :=
  Quotient.lift (fun a => Quotient.mk PreQ.setoid (PreQ.inv a))
    (fun _ _ ha => Quotient.sound (PreQ.inv_resp ha))

def Q.div (a b : Q) : Q := a * Q.inv b
instance : Div Q := ⟨Q.div⟩

def PreQ.abs (a : PreQ) : PreQ :=
  if 0 ≤ a.num then a else PreQ.neg a

theorem PreQ.abs_resp {a b : PreQ} (h : PreQ.equiv a b) : PreQ.equiv (PreQ.abs a) (PreQ.abs b) := by
  unfold PreQ.equiv PreQ.abs PreQ.neg at *
  have ha := a.den_pos; have hb := b.den_pos
  by_cases ha1 : 0 ≤ a.num <;> by_cases hb1 : 0 ≤ b.num <;> simp only [ha1, hb1, ↓reduceIte]
  · exact h
  · have h1 : 0 ≤ a.num * b.den := Int.mul_nonneg ha1 (Int.le_of_lt hb)
    have h2 : b.num * a.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) ha
    omega
  · have h1 : a.num * b.den < 0 := Int.mul_neg_of_neg_of_pos (by omega) hb
    have h2 : 0 ≤ b.num * a.den := Int.mul_nonneg hb1 (Int.le_of_lt ha)
    omega
  · grind

def Q.abs : Q → Q :=
  Quotient.lift (fun a => Quotient.mk PreQ.setoid (PreQ.abs a))
    (fun _ _ ha => Quotient.sound (PreQ.abs_resp ha))

-- Ordered field axioms for Q
theorem Q.add_comm (a b : Q) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; dsimp; grind)

theorem Q.add_assoc (a b c : Q) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; dsimp; grind)

theorem Q.add_zero (a : Q) : a + 0 = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; dsimp; grind)

theorem Q.zero_add (a : Q) : 0 + a = a := by rw [Q.add_comm, Q.add_zero]

theorem Q.add_neg_cancel (a : Q) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add PreQ.neg; dsimp; grind)

theorem Q.sub_eq_add_neg (a b : Q) : a - b = a + (-b) := rfl

theorem Q.sub_self (a : Q) : a - a = 0 := Q.add_neg_cancel a

theorem Q.neg_neg (a : Q) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.neg; dsimp; grind)

theorem Q.neg_zero : -(0 : Q) = 0 :=
  Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.neg; decide)

theorem Q.mul_comm (a b : Q) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul; dsimp; grind)

theorem Q.mul_assoc (a b c : Q) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul; dsimp; grind)

theorem Q.mul_one (a : Q) : a * 1 = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul; dsimp; grind)

theorem Q.one_mul (a : Q) : 1 * a = a := by rw [Q.mul_comm, Q.mul_one]

theorem Q.mul_zero (a : Q) : a * 0 = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul; dsimp; grind)

theorem Q.zero_mul (a : Q) : 0 * a = 0 := by rw [Q.mul_comm, Q.mul_zero]

theorem Q.left_distrib (a b c : Q) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add PreQ.mul; dsimp; grind)

theorem Q.right_distrib (a b c : Q) : (a + b) * c = a * c + b * c := by
  rw [Q.mul_comm, Q.left_distrib, Q.mul_comm c a, Q.mul_comm c b]

theorem Q.neg_mul (a b : Q) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul PreQ.neg; dsimp; grind)

theorem Q.mul_neg (a b : Q) : a * (-b) = -(a * b) := by
  rw [Q.mul_comm, Q.neg_mul, Q.mul_comm]

theorem Q.neg_add (a b : Q) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add PreQ.neg; dsimp; grind)

theorem Q.mul_inv_cancel {a : Q} (ha : a ≠ 0) : a * Q.inv a = 1 := by
  induction a using Quotient.ind with | _ x =>
  have hnum : x.num ≠ 0 := by
    intro h0
    apply ha
    exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv; dsimp; rw [h0]; simp)
  apply Quotient.sound
  change PreQ.equiv _ _; unfold PreQ.equiv PreQ.mul PreQ.inv
  by_cases h1 : 0 < x.num
  · simp only [h1, ↓reduceDIte]; grind
  · have h2 : x.num < 0 := by omega
    simp only [h1, h2, ↓reduceDIte]; grind

theorem Q.inv_mul_cancel {a : Q} (ha : a ≠ 0) : Q.inv a * a = 1 := by
  rw [Q.mul_comm, Q.mul_inv_cancel ha]

theorem Q.le_refl (a : Q) : a ≤ a := by
  induction a using Quotient.ind with | _ x => exact Int.le_refl (x.num * x.den)

theorem Q.le_trans {a b c : Q} : a ≤ b → b ≤ c → a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  intro h1 h2
  change x.num * y.den ≤ y.num * x.den at h1
  change y.num * z.den ≤ z.num * y.den at h2
  change x.num * z.den ≤ z.num * x.den
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt z.den_pos)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt x.den_pos)
  have e1 : (x.num * y.den) * z.den = (x.num * z.den) * y.den := by grind
  have e2 : (y.num * x.den) * z.den = (y.num * z.den) * x.den := by grind
  have e3 : (z.num * y.den) * x.den = (z.num * x.den) * y.den := by grind
  rw [e1, e2] at m1; rw [e3] at m2
  exact Int.le_of_mul_le_mul_right (Int.le_trans m1 m2) y.den_pos

theorem Q.le_antisymm {a b : Q} : a ≤ b → b ≤ a → a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  intro h1 h2
  exact Quotient.sound (Int.le_antisymm h1 h2)

theorem Q.le_total (a b : Q) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Int.le_total (x.num * y.den) (y.num * x.den)

theorem Q.lt_iff_le_not_le {a b : Q} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (Q.le_antisymm h1 h3)⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (h3 ▸ Q.le_refl a)⟩

theorem Q.le_of_lt {a b : Q} (h : a < b) : a ≤ b := h.1

theorem Q.ne_of_lt {a b : Q} (h : a < b) : a ≠ b := h.2

theorem Q.lt_trans {a b c : Q} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨Q.le_trans h1.1 h2.1, fun heq => h1.2 (Q.le_antisymm h1.1 (heq ▸ h2.1))⟩

theorem Q.lt_of_le_of_lt {a b c : Q} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨Q.le_trans h1 h2.1, fun heq => h2.2 (Q.le_antisymm h2.1 (heq ▸ h1))⟩

theorem Q.lt_of_lt_of_le {a b c : Q} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨Q.le_trans h1.1 h2, fun heq => h1.2 (Q.le_antisymm h1.1 (heq ▸ h2))⟩

theorem Q.not_lt_of_ge {a b : Q} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => hlt.2 (Q.le_antisymm hlt.1 h)

theorem Q.add_le_add_right {a b : Q} (h : a ≤ b) (c : Q) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  change x.num * y.den ≤ y.num * x.den at h
  change (x.num * z.den + z.num * x.den) * (y.den * z.den) ≤
         (y.num * z.den + z.num * y.den) * (x.den * z.den)
  have hpos : 0 ≤ z.den * z.den := Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos)
  have hm := Int.mul_le_mul_of_nonneg_right h hpos
  have e1 : (x.num * z.den + z.num * x.den) * (y.den * z.den) =
      (x.num * y.den) * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  have e2 : (y.num * z.den + z.num * y.den) * (x.den * z.den) =
      (y.num * x.den) * (z.den * z.den) + z.num * x.den * y.den * z.den := by grind
  rw [e1, e2]; omega

theorem Q.add_le_add_left {a b : Q} (h : a ≤ b) (c : Q) : c + a ≤ c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_le_add_right h c

theorem Q.add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Q.le_trans (Q.add_le_add_right h1 c) (Q.add_le_add_left h2 b)

theorem Q.add_lt_add_right {a b : Q} (h : a < b) (c : Q) : a + c < b + c := by
  refine ⟨Q.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (· + (-c)) heq
  simpa only [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] using this

theorem Q.add_lt_add_left {a b : Q} (h : a < b) (c : Q) : c + a < c + b := by
  rw [Q.add_comm c a, Q.add_comm c b]; exact Q.add_lt_add_right h c

theorem Q.add_lt_add {a b c d : Q} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  Q.lt_trans (Q.add_lt_add_right h1 c) (Q.add_lt_add_left h2 b)

theorem Q.neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  have := Q.add_le_add_right (Q.add_le_add_left h (-a)) (-b)
  rw [Q.add_comm (-a) a, Q.add_neg_cancel, Q.zero_add, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
  exact this

theorem Q.mul_nonneg {a b : Q} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  change 0 * x.den ≤ x.num * 1 at ha
  change 0 * y.den ≤ y.num * 1 at hb
  change 0 * (x.den * y.den) ≤ (x.num * y.num) * 1
  have hx : 0 ≤ x.num := by omega
  have hy : 0 ≤ y.num := by omega
  have hxy := Int.mul_nonneg hx hy
  omega

theorem Q.mul_pos {a b : Q} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨Q.mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 : (a * b) * Q.inv b = 0 * Q.inv b := congrArg (· * Q.inv b) heq.symm
  rw [Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hb.2), Q.mul_one, Q.zero_mul] at h1
  exact ha.2 h1.symm

theorem Q.mul_le_mul_of_nonneg_left {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := by
    have := Q.add_le_add_right h (-a)
    rwa [Q.add_neg_cancel] at this
  have hmul : 0 ≤ c * (b - a) := Q.mul_nonneg hc hsub
  have := Q.add_le_add_right hmul (c * a)
  rw [Q.zero_add, Q.sub_eq_add_neg, Q.left_distrib, Q.mul_neg, Q.add_assoc,
      Q.add_comm (-(c * a)), Q.add_neg_cancel, Q.add_zero] at this
  exact this

theorem Q.mul_le_mul_of_nonneg_right {a b c : Q} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [Q.mul_comm a c, Q.mul_comm b c]; exact Q.mul_le_mul_of_nonneg_left h hc

theorem Q.mul_lt_mul_of_pos_left {a b c : Q} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨Q.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have := congrArg (Q.inv c * ·) heq
  simpa only [← Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hc.2), Q.one_mul] using this

theorem Q.zero_lt_one : (0 : Q) < 1 :=
  ⟨by change (0 : Int) * 1 ≤ 1 * 1; decide, fun h => by
    have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩

theorem Q.zero_lt_two : (0 : Q) < 2 :=
  ⟨by change (0 : Int) * 1 ≤ 2 * 1; decide, fun h => by
    have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩

theorem Q.inv_pos {a : Q} (ha : 0 < a) : 0 < Q.inv a := by
  rcases Q.le_total (Q.inv a) 0 with hle | hge
  · exfalso
    have h1 : 0 ≤ (-Q.inv a) := by
      have := Q.neg_le_neg hle
      rwa [Q.neg_zero] at this
    have h2 := Q.mul_nonneg ha.1 h1
    rw [Q.mul_neg, Q.mul_inv_cancel (Ne.symm ha.2)] at h2
    have h4 : (1 : Q) ≤ 0 := by
      have := Q.add_le_add_right h2 1
      rwa [Q.zero_add, Q.add_comm (-1) 1, Q.add_neg_cancel] at this
    exact Q.zero_lt_one.2 (Q.le_antisymm Q.zero_lt_one.1 h4)
  · refine ⟨hge, fun heq => ?_⟩
    have h1 := Q.mul_inv_cancel (Ne.symm ha.2)
    rw [← heq, Q.mul_zero] at h1
    exact Q.zero_lt_one.2 h1

theorem Q.half_pos {ε : Q} (h : 0 < ε) : 0 < ε * Q.inv 2 :=
  Q.mul_pos h (Q.inv_pos Q.zero_lt_two)

theorem Q.half_add_half (ε : Q) : ε * Q.inv 2 + ε * Q.inv 2 = ε := by
  have h1 : (1 : Q) + 1 = 2 := Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide)
  calc ε * Q.inv 2 + ε * Q.inv 2
      = ε * (1 * Q.inv 2) + ε * (1 * Q.inv 2) := by rw [Q.one_mul]
    _ = ε * ((1 + 1) * Q.inv 2) := by rw [Q.right_distrib, Q.left_distrib]
    _ = ε * (2 * Q.inv 2) := by rw [h1]
    _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm Q.zero_lt_two.2)]
    _ = ε := Q.mul_one ε

theorem Q.abs_nonneg (a : Q) : 0 ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change 0 * (PreQ.abs x).den ≤ (PreQ.abs x).num * 1
  unfold PreQ.abs PreQ.neg
  by_cases h : 0 ≤ x.num <;> simp only [h, ↓reduceIte] <;> omega

theorem Q.le_abs_self (a : Q) : a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change x.num * (PreQ.abs x).den ≤ (PreQ.abs x).num * x.den
  unfold PreQ.abs PreQ.neg
  by_cases h : 0 ≤ x.num <;> simp only [h, ↓reduceIte]
  · exact Int.le_refl _
  · exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt x.den_pos)

theorem Q.neg_le_abs_self (a : Q) : -a ≤ Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  change (-x.num) * (PreQ.abs x).den ≤ (PreQ.abs x).num * x.den
  unfold PreQ.abs PreQ.neg
  by_cases h : 0 ≤ x.num <;> simp only [h, ↓reduceIte]
  · exact Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt x.den_pos)
  · exact Int.le_refl _

theorem Q.abs_neg (a : Q) : Q.abs (-a) = Q.abs a := by
  induction a using Quotient.ind with | _ x =>
  apply Quotient.sound
  change PreQ.equiv _ _; unfold PreQ.equiv PreQ.abs PreQ.neg
  by_cases h1 : 0 ≤ -x.num <;> by_cases h2 : 0 ≤ x.num <;> simp only [h1, h2, ↓reduceIte]
  · have : x.num = 0 := by omega
    rw [this]; simp
  · grind
  · grind

theorem Q.abs_sub_comm (a b : Q) : Q.abs (a - b) = Q.abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [Q.sub_eq_add_neg, Q.neg_add, Q.neg_neg, Q.add_comm, Q.sub_eq_add_neg]
  rw [← h, Q.abs_neg]

theorem Q.abs_eq_self_or_neg (a : Q) : Q.abs a = a ∨ Q.abs a = -a := by
  induction a using Quotient.ind with | _ x =>
  change Quotient.mk PreQ.setoid (PreQ.abs x) = Quotient.mk PreQ.setoid x ∨
         Quotient.mk PreQ.setoid (PreQ.abs x) = Quotient.mk PreQ.setoid (PreQ.neg x)
  unfold PreQ.abs
  by_cases h : 0 ≤ x.num
  · exact Or.inl (by simp [h])
  · exact Or.inr (by simp [h])

theorem Q.abs_le {a b : Q} : Q.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, Q.le_trans (Q.le_abs_self a) h⟩
    have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs_self a) h)
    rwa [Q.neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases Q.abs_eq_self_or_neg a with hc | hc
    · rwa [hc]
    · rw [hc]
      have h3 := Q.neg_le_neg h1
      rwa [Q.neg_neg] at h3

theorem Q.abs_lt {a b : Q} : Q.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, Q.lt_of_le_of_lt (Q.le_abs_self a) h⟩
    have h1 := Q.lt_of_le_of_lt (Q.neg_le_abs_self a) h
    refine ⟨by have := Q.neg_le_neg h1.1; rwa [Q.neg_neg] at this, fun heq => h1.2 ?_⟩
    rw [← heq, Q.neg_neg]
  · intro ⟨h1, h2⟩
    have hle : Q.abs a ≤ b := Q.abs_le.mpr ⟨h1.1, h2.1⟩
    refine ⟨hle, fun heq => ?_⟩
    rcases Q.abs_eq_self_or_neg a with hc | hc
    · rw [hc] at heq; exact h2.2 heq
    · rw [hc] at heq
      have := congrArg (- ·) heq
      rw [Q.neg_neg] at this
      exact h1.2 this.symm

theorem Q.abs_add (a b : Q) : Q.abs (a + b) ≤ Q.abs a + Q.abs b := by
  apply Q.abs_le.mpr
  refine ⟨?_, Q.add_le_add (Q.le_abs_self a) (Q.le_abs_self b)⟩
  rw [Q.neg_add]
  have ha : -Q.abs a ≤ a := by have := Q.neg_le_neg (Q.neg_le_abs_self a); rwa [Q.neg_neg] at this
  have hb : -Q.abs b ≤ b := by have := Q.neg_le_neg (Q.neg_le_abs_self b); rwa [Q.neg_neg] at this
  exact Q.add_le_add ha hb

theorem Q.abs_mul (a b : Q) : Q.abs (a * b) = Q.abs a * Q.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  apply Quotient.sound
  change PreQ.equiv _ _; unfold PreQ.equiv PreQ.abs PreQ.mul PreQ.neg
  by_cases h2 : 0 ≤ x.num
  · by_cases h3 : 0 ≤ y.num
    · have h1 : 0 ≤ x.num * y.num := Int.mul_nonneg h2 h3
      simp only [h1, h2, h3, ↓reduceIte]
    · by_cases h1 : 0 ≤ x.num * y.num
      · have hle : x.num * y.num ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos h2 (by omega)
        have h0 : x.num * y.num = 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; grind
      · simp only [h1, h2, h3, ↓reduceIte]; grind
  · by_cases h3 : 0 ≤ y.num
    · by_cases h1 : 0 ≤ x.num * y.num
      · have hle : x.num * y.num ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg (by omega) h3
        have h0 : x.num * y.num = 0 := by omega
        simp only [h1, h2, h3, ↓reduceIte]; grind
      · simp only [h1, h2, h3, ↓reduceIte]; grind
    · have h1 : 0 ≤ x.num * y.num := Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      simp only [h1, h2, h3, ↓reduceIte]; grind

theorem Q.abs_zero : Q.abs 0 = 0 :=
  Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.abs; decide)

theorem Q.abs_eq_zero {a : Q} : Q.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := Q.abs_le.mp (h ▸ Q.le_refl 0)
    rw [h, Q.neg_zero] at h1
    exact Q.le_antisymm h1.2 h1.1
  · intro h; rw [h, Q.abs_zero]

theorem Q.ofNat_add (m n : Nat) : Q.ofNat (m + n) = Q.ofNat m + Q.ofNat n :=
  Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; dsimp; omega)

theorem Q.ofNat_pos {n : Nat} (hn : 0 < n) : (0 : Q) < Q.ofNat n := by
  refine ⟨by change (0 : Int) * 1 ≤ (n : Int) * 1; omega, fun h => ?_⟩
  have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; dsimp at this; omega

theorem Q.archimedean (a : Q) : ∃ N : Nat, a < Q.ofNat N := by
  induction a using Quotient.ind with | _ x =>
  refine ⟨x.num.natAbs + 1, ?_, ?_⟩
  · change x.num * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * x.den
    have hd := x.den_pos
    have h1 : x.num ≤ ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * x.den :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · intro h
    have heq := Quotient.exact h; change PreQ.equiv _ _ at heq; unfold PreQ.equiv at heq; dsimp at heq
    have hd := x.den_pos
    have h1 : x.num < ((x.num.natAbs + 1 : Nat) : Int) := by omega
    have h2 : ((x.num.natAbs + 1 : Nat) : Int) * 1 ≤ ((x.num.natAbs + 1 : Nat) : Int) * x.den :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h3 : x.num * 1 < ((x.num.natAbs + 1 : Nat) : Int) * x.den := by omega
    exact Int.ne_of_lt h3 heq

theorem Q.exists_inv_nat_lt {ε : Q} (hε : 0 < ε) : ∃ N : Nat, 0 < N ∧ Q.inv (Q.ofNat N) < ε := by
  obtain ⟨N, hN⟩ := Q.archimedean (Q.inv ε)
  have hNpos : 0 < N := by
    cases N with
    | zero =>
      have := Q.lt_trans (Q.inv_pos hε) hN
      exact absurd rfl this.2
    | succ k => exact Nat.succ_pos k
  refine ⟨N, hNpos, ?_⟩
  have hN' : (0 : Q) < Q.ofNat N := Q.ofNat_pos hNpos
  have hmul := Q.mul_lt_mul_of_pos_left hN (Q.mul_pos hε (Q.inv_pos hN'))
  have lhs : (ε * Q.inv (Q.ofNat N)) * Q.inv ε = Q.inv (Q.ofNat N) := by
    rw [Q.mul_comm ε, Q.mul_assoc, Q.mul_inv_cancel (Ne.symm hε.2), Q.mul_one]
  have rhs : (ε * Q.inv (Q.ofNat N)) * Q.ofNat N = ε := by
    rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hN'.2), Q.mul_one]
  rwa [lhs, rhs] at hmul

theorem Q.zero_lt_three : (0 : Q) < 3 :=
  ⟨by change (0 : Int) * 1 ≤ 3 * 1; decide, fun h => by
    have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩

theorem Q.zero_lt_four : (0 : Q) < 4 :=
  ⟨by change (0 : Int) * 1 ≤ 4 * 1; decide, fun h => by
    have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩

theorem Q.lt_mul_of_lt_mul_inv {a b c : Q} (h : a < b * Q.inv c) (hc : 0 < c) : a * c < b := by
  have h1 := Q.mul_lt_mul_of_pos_left h hc
  rw [Q.mul_comm c a, Q.mul_comm c (b * Q.inv c), Q.mul_assoc,
      Q.inv_mul_cancel (Ne.symm hc.2), Q.mul_one] at h1
  exact h1

theorem Q.mul_sub_mul (a1 b1 a2 b2 : Q) : a1 * b1 - a2 * b2 = (a1 - a2) * b1 + a2 * (b1 - b2) := by
  rw [Q.sub_eq_add_neg a1 a2, Q.right_distrib, Q.neg_mul,
      Q.sub_eq_add_neg b1 b2, Q.left_distrib, Q.mul_neg,
      Q.add_assoc, ← Q.add_assoc (-(a2 * b1)), Q.add_comm (-(a2 * b1)) (a2 * b1),
      Q.add_neg_cancel, Q.zero_add, ← Q.sub_eq_add_neg]

theorem Q.abs_sub_abs_le (x y : Q) : Q.abs (Q.abs x - Q.abs y) ≤ Q.abs (x - y) := by
  apply Q.abs_le.mpr
  constructor
  · have h1 : y = (y - x) + x := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-x), Q.add_neg_cancel, Q.add_zero]
    have h2 : Q.abs y ≤ Q.abs (x - y) + Q.abs x := by
      have := Q.abs_add (y - x) x
      rw [← h1, Q.abs_sub_comm y x] at this
      exact this
    have h3 := Q.add_le_add_right (Q.add_le_add_right h2 (-Q.abs (x - y))) (-Q.abs y)
    have e1 : (Q.abs y + -Q.abs (x - y)) + -Q.abs y = -Q.abs (x - y) := by
      rw [Q.add_comm (Q.abs y), Q.add_assoc, Q.add_neg_cancel, Q.add_zero]
    have e2 : ((Q.abs (x - y) + Q.abs x) + -Q.abs (x - y)) + -Q.abs y = Q.abs x - Q.abs y := by
      rw [Q.add_comm (Q.abs (x - y)) (Q.abs x), Q.add_assoc (Q.abs x), Q.add_neg_cancel,
          Q.add_zero, Q.sub_eq_add_neg]
    rwa [e1, e2] at h3
  · have h1 : x = (x - y) + y := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-y), Q.add_neg_cancel, Q.add_zero]
    have h2 : Q.abs x ≤ Q.abs (x - y) + Q.abs y := by
      have := Q.abs_add (x - y) y
      rwa [← h1] at this
    have h3 := Q.add_le_add_right h2 (-Q.abs y)
    rw [Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at h3
    exact h3

/-! ## Section 2: Cauchy Reals (`R`) as a Complete Archimedean Ordered Field -/

def IsCauchyQ (f : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Q.abs (f m - f n) < ε

def CauchyEquiv (f g : Nat → Q) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (f n - g n) < ε

structure PreR where
  seq : Nat → Q
  cauchy : IsCauchyQ seq

theorem PreR.equiv_refl (a : PreR) : CauchyEquiv a.seq a.seq := fun ε hε =>
  ⟨0, fun n _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem PreR.equiv_symm {a b : PreR} (h : CauchyEquiv a.seq b.seq) : CauchyEquiv b.seq a.seq :=
  fun ε hε => by
    obtain ⟨N, hN⟩ := h ε hε
    exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem PreR.equiv_trans {a b c : PreR} (h1 : CauchyEquiv a.seq b.seq)
    (h2 : CauchyEquiv b.seq c.seq) : CauchyEquiv a.seq c.seq := fun ε hε => by
  obtain ⟨N1, hN1⟩ := h1 (ε * Q.inv 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε * Q.inv 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsub : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.add_assoc,
        ← Q.add_assoc (-b.seq n), Q.add_comm (-b.seq n) (b.seq n), Q.add_neg_cancel, Q.zero_add]
  rw [hsub]
  have htri := Q.abs_add (a.seq n - b.seq n) (b.seq n - c.seq n)
  have hlt := Q.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                           (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Q.half_add_half] at hlt
  exact Q.lt_of_le_of_lt htri hlt

instance PreR.setoid : Setoid PreR where
  r a b := CauchyEquiv a.seq b.seq
  iseqv := ⟨PreR.equiv_refl, PreR.equiv_symm, PreR.equiv_trans⟩

abbrev R : Type := Quotient PreR.setoid

def PreR.const (q : Q) : PreR :=
  ⟨fun _ => q, fun ε hε => ⟨0, fun _ _ _ _ => by rw [Q.sub_self, Q.abs_zero]; exact hε⟩⟩

def R.ofQ (q : Q) : R := Quotient.mk PreR.setoid (PreR.const q)

def R.ofNat (n : Nat) : R := R.ofQ (Q.ofNat n)

instance : OfNat R n where ofNat := R.ofNat n

theorem PreR.bounded (a : PreR) : ∃ B : Q, 0 < B ∧ ∀ n : Nat, Q.abs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 1 Q.zero_lt_one
  -- bound finite prefix 0..N
  suffices hfin : ∀ k : Nat, ∃ M : Q, 0 < M ∧ ∀ n ≤ k, Q.abs (a.seq n) ≤ M by
    obtain ⟨M, hMpos, hM⟩ := hfin N
    refine ⟨M + 1, Q.add_lt_add hMpos Q.zero_lt_one |> fun h => by rw [Q.add_zero] at h; exact h, fun n => ?_⟩
    by_cases hn : n ≤ N
    · exact Q.le_trans (hM n hn) (by
        have := Q.add_le_add_left Q.zero_lt_one.1 M; rwa [Q.add_zero] at this)
    · have hge : N ≤ n := by omega
      have hdiff := (hN n N hge (Nat.le_refl N)).1
      have hsub : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq N), Q.add_neg_cancel, Q.add_zero]
      rw [hsub]
      exact Q.le_trans (Q.abs_add _ _) (by
        rw [Q.add_comm]
        exact Q.add_le_add (hM N (Nat.le_refl N)) hdiff)
  intro k
  induction k with
  | zero =>
    refine ⟨Q.abs (a.seq 0) + 1, ?_, fun n hn => ?_⟩
    · have h1 := Q.add_lt_add_left Q.zero_lt_one (Q.abs (a.seq 0))
      rw [Q.add_zero] at h1
      exact Q.lt_of_le_of_lt (Q.abs_nonneg _) h1
    · have : n = 0 := by omega
      rw [this]
      have := Q.add_le_add_left Q.zero_lt_one.1 (Q.abs (a.seq 0))
      rwa [Q.add_zero] at this
  | succ k ih =>
    obtain ⟨M, hMpos, hM⟩ := ih
    refine ⟨M + Q.abs (a.seq (k + 1)), ?_, fun n hn => ?_⟩
    · have h1 := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M
      rw [Q.add_zero] at h1
      exact Q.lt_of_lt_of_le hMpos h1
    · by_cases hnk : n ≤ k
      · have h1 := Q.add_le_add_left (Q.abs_nonneg (a.seq (k + 1))) M
        rw [Q.add_zero] at h1
        exact Q.le_trans (hM n hnk) h1
      · have heq : n = k + 1 := by omega
        rw [heq]
        have h1 := Q.add_le_add_right hMpos.1 (Q.abs (a.seq (k + 1)))
        rwa [Q.zero_add] at h1

def PreR.add (a b : PreR) : PreR where
  seq n := a.seq n + b.seq n
  cauchy ε hε := by
    obtain ⟨N1, hN1⟩ := a.cauchy (ε * Q.inv 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := b.cauchy (ε * Q.inv 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hre : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
        (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (b.seq m), Q.add_comm (b.seq m) (-a.seq n),
          Q.add_assoc (-a.seq n), ← Q.add_assoc]
    rw [hre]
    have hlt := Q.add_lt_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at hlt
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hlt

def PreR.neg (a : PreR) : PreR where
  seq n := -a.seq n
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have hre : (-a.seq m) - (-a.seq n) = -(a.seq m - a.seq n) := by
      rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
    rw [hre, Q.abs_neg]
    exact hN m n hm hn

def PreR.mul (a b : PreR) : PreR where
  seq n := a.seq n * b.seq n
  cauchy ε hε := by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    have hε1 : 0 < (ε * Q.inv 2) * Q.inv Bb := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBb_pos)
    have hε2 : 0 < (ε * Q.inv 2) * Q.inv Ba := Q.mul_pos (Q.half_pos hε) (Q.inv_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy _ hε1
    obtain ⟨N2, hN2⟩ := b.cauchy _ hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    rw [Q.mul_sub_mul]
    have h1 : Q.abs ((a.seq m - a.seq n) * b.seq m) < ε * Q.inv 2 := by
      rw [Q.abs_mul]
      have ha := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (hBb m) (Q.abs_nonneg (a.seq m - a.seq n)))
        (Q.lt_mul_of_lt_mul_inv ha hBb_pos)
    have h2 : Q.abs (a.seq n * (b.seq m - b.seq n)) < ε * Q.inv 2 := by
      rw [Q.abs_mul]
      have hb := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
      have hlt := Q.lt_mul_of_lt_mul_inv hb hBa_pos
      rw [Q.mul_comm _ Ba] at hlt
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right (hBa n) (Q.abs_nonneg (b.seq m - b.seq n))) hlt
    have hsum := Q.add_lt_add h1 h2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

def PreR.abs (a : PreR) : PreR where
  seq n := Q.abs (a.seq n)
  cauchy ε hε := by
    obtain ⟨N, hN⟩ := a.cauchy ε hε
    exact ⟨N, fun m n hm hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN m n hm hn)⟩

theorem PreR.add_resp {a1 a2 b1 b2 : PreR} (ha : CauchyEquiv a1.seq a2.seq)
    (hb : CauchyEquiv b1.seq b2.seq) : CauchyEquiv (PreR.add a1 b1).seq (PreR.add a2 b2).seq :=
  fun ε hε => by
    obtain ⟨N1, hN1⟩ := ha (ε * Q.inv 2) (Q.half_pos hε)
    obtain ⟨N2, hN2⟩ := hb (ε * Q.inv 2) (Q.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    change Q.abs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) < ε
    have hre : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
        (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
      rw [Q.sub_eq_add_neg, Q.neg_add, Q.sub_eq_add_neg, Q.sub_eq_add_neg]
      rw [Q.add_assoc, ← Q.add_assoc (b1.seq n), Q.add_comm (b1.seq n) (-a2.seq n),
          Q.add_assoc (-a2.seq n), ← Q.add_assoc]
    rw [hre]
    have hlt := Q.add_lt_add
      (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [Q.half_add_half] at hlt
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hlt

theorem PreR.neg_resp {a1 a2 : PreR} (ha : CauchyEquiv a1.seq a2.seq) :
    CauchyEquiv (PreR.neg a1).seq (PreR.neg a2).seq := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs ((-a1.seq n) - (-a2.seq n)) < ε
  have hre : (-a1.seq n) - (-a2.seq n) = -(a1.seq n - a2.seq n) := by
    rw [Q.sub_eq_add_neg, Q.sub_eq_add_neg, Q.neg_add]
  rw [hre, Q.abs_neg]
  exact hN n hn

theorem PreR.mul_resp {a1 a2 b1 b2 : PreR} (ha : CauchyEquiv a1.seq a2.seq)
    (hb : CauchyEquiv b1.seq b2.seq) : CauchyEquiv (PreR.mul a1 b1).seq (PreR.mul a2 b2).seq :=
  fun ε hε => by
    obtain ⟨B1, hB1_pos, hB1⟩ := b1.bounded
    obtain ⟨A2, hA2_pos, hA2⟩ := a2.bounded
    obtain ⟨N1, hN1⟩ := ha ((ε * Q.inv 2) * Q.inv B1) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hB1_pos))
    obtain ⟨N2, hN2⟩ := hb ((ε * Q.inv 2) * Q.inv A2) (Q.mul_pos (Q.half_pos hε) (Q.inv_pos hA2_pos))
    refine ⟨max N1 N2, fun n hn => ?_⟩
    unfold PreR.mul; dsimp only
    rw [Q.mul_sub_mul]
    have h1 : Q.abs ((a1.seq n - a2.seq n) * b1.seq n) < ε * Q.inv 2 := by
      rw [Q.abs_mul]
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left (hB1 n) (Q.abs_nonneg (a1.seq n - a2.seq n)))
        (Q.lt_mul_of_lt_mul_inv (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) hB1_pos)
    have h2 : Q.abs (a2.seq n * (b1.seq n - b2.seq n)) < ε * Q.inv 2 := by
      rw [Q.abs_mul]
      have hlt := Q.lt_mul_of_lt_mul_inv (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)) hA2_pos
      rw [Q.mul_comm _ A2] at hlt
      exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_right (hA2 n) (Q.abs_nonneg (b1.seq n - b2.seq n))) hlt
    have hsum := Q.add_lt_add h1 h2
    rw [Q.half_add_half] at hsum
    exact Q.lt_of_le_of_lt (Q.abs_add _ _) hsum

theorem PreR.abs_resp {a1 a2 : PreR} (ha : CauchyEquiv a1.seq a2.seq) :
    CauchyEquiv (PreR.abs a1).seq (PreR.abs a2).seq := fun ε hε => by
  obtain ⟨N, hN⟩ := ha ε hε
  exact ⟨N, fun n hn => Q.lt_of_le_of_lt (Q.abs_sub_abs_le _ _) (hN n hn)⟩

def PreR.le (a b : PreR) : Prop :=
  ∀ ε : Q, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n ≤ b.seq n + ε

theorem PreR.le_resp_one {a1 a2 b1 b2 : PreR} (ha : CauchyEquiv a1.seq a2.seq)
    (hb : CauchyEquiv b1.seq b2.seq) (h : PreR.le a1 b1) : PreR.le a2 b2 := fun ε hε => by
  have h3 : (0 : Q) < ε * Q.inv 3 := Q.mul_pos hε (Q.inv_pos Q.zero_lt_three)
  have hsum3 : ε * Q.inv 3 + ε * Q.inv 3 + ε * Q.inv 3 = ε := by
    have h1 : (1 : Q) + 1 + 1 = 3 := Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide)
    calc ε * Q.inv 3 + ε * Q.inv 3 + ε * Q.inv 3
        = ε * ((1 + 1 + 1) * Q.inv 3) := by rw [Q.right_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.one_mul]
      _ = ε * (3 * Q.inv 3) := by rw [h1]
      _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm Q.zero_lt_three.2)]
      _ = ε := Q.mul_one ε
  obtain ⟨N1, hN1⟩ := ha _ h3
  obtain ⟨N2, hN2⟩ := hb _ h3
  obtain ⟨N3, hN3⟩ := h _ h3
  refine ⟨max (max N1 N2) N3, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn
  have hn3 : N3 ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have ha' : a2.seq n - a1.seq n ≤ ε * Q.inv 3 := by
    have := (Q.abs_lt.mp (by rw [Q.abs_sub_comm]; exact hN1 n hn1)).2; exact this.1
  have hb' : b1.seq n - b2.seq n ≤ ε * Q.inv 3 := (Q.abs_lt.mp (hN2 n hn2)).2.1
  have hab : a1.seq n ≤ b1.seq n + ε * Q.inv 3 := hN3 n hn3
  have step1 : a2.seq n ≤ a1.seq n + ε * Q.inv 3 := by
    have := Q.add_le_add_right ha' (a1.seq n)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a1.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
  have step2 : b1.seq n ≤ b2.seq n + ε * Q.inv 3 := by
    have := Q.add_le_add_right hb' (b2.seq n)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b2.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
  have step3 : a2.seq n ≤ b2.seq n + (ε * Q.inv 3 + ε * Q.inv 3 + ε * Q.inv 3) := by
    have t1 := Q.le_trans step1 (Q.add_le_add_right hab (ε * Q.inv 3))
    have t2 := Q.le_trans t1 (Q.add_le_add_right (Q.add_le_add_right step2 (ε * Q.inv 3)) (ε * Q.inv 3))
    simpa only [Q.add_assoc] using t2
  rwa [hsum3] at step3

theorem PreR.le_resp {a1 a2 b1 b2 : PreR} (ha : CauchyEquiv a1.seq a2.seq)
    (hb : CauchyEquiv b1.seq b2.seq) : PreR.le a1 b1 = PreR.le a2 b2 :=
  propext ⟨PreR.le_resp_one ha hb, PreR.le_resp_one (PreR.equiv_symm ha) (PreR.equiv_symm hb)⟩

def R.add : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk PreR.setoid (PreR.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreR.add_resp ha hb))

def R.neg : R → R :=
  Quotient.lift (fun a => Quotient.mk PreR.setoid (PreR.neg a))
    (fun _ _ ha => Quotient.sound (PreR.neg_resp ha))

def R.mul : R → R → R :=
  Quotient.lift₂ (fun a b => Quotient.mk PreR.setoid (PreR.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (PreR.mul_resp ha hb))

def R.abs : R → R :=
  Quotient.lift (fun a => Quotient.mk PreR.setoid (PreR.abs a))
    (fun _ _ ha => Quotient.sound (PreR.abs_resp ha))

def R.le : R → R → Prop :=
  Quotient.lift₂ PreR.le (fun _ _ _ _ ha hb => PreR.le_resp ha hb)

def R.lt (a b : R) : Prop := R.le a b ∧ a ≠ b

instance : Add R := ⟨R.add⟩
instance : Neg R := ⟨R.neg⟩
instance : Sub R := ⟨fun a b => R.add a (R.neg b)⟩
instance : Mul R := ⟨R.mul⟩
instance : LE R := ⟨R.le⟩
instance : LT R := ⟨R.lt⟩

-- Ring axioms for R
theorem R.add_comm (a b : R) : a + b = b + a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((x.seq n + y.seq n) - (y.seq n + x.seq n)) < ε
    rw [Q.add_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.add_assoc (a b c : R) : (a + b) + c = a + (b + c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (((x.seq n + y.seq n) + z.seq n) - (x.seq n + (y.seq n + z.seq n))) < ε
    rw [Q.add_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.add_zero (a : R) : a + 0 = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((x.seq n + 0) - x.seq n) < ε
    rw [Q.add_zero, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.zero_add (a : R) : 0 + a = a := by rw [R.add_comm, R.add_zero]

theorem R.add_neg_cancel (a : R) : a + (-a) = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((x.seq n + -x.seq n) - 0) < ε
    rw [Q.add_neg_cancel, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.sub_eq_add_neg (a b : R) : a - b = a + (-b) := rfl
theorem R.sub_self (a : R) : a - a = 0 := R.add_neg_cancel a

theorem R.neg_neg (a : R) : -(-a) = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((-(-x.seq n)) - x.seq n) < ε
    rw [Q.neg_neg, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.neg_zero : -(0 : R) = 0 :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs (-(0 : Q) - 0) < ε
    rw [Q.neg_zero, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.neg_add (a b : R) : -(a + b) = (-a) + (-b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (-(x.seq n + y.seq n) - (-x.seq n + -y.seq n)) < ε
    rw [Q.neg_add, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.mul_comm (a b : R) : a * b = b * a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (x.seq n * y.seq n - y.seq n * x.seq n) < ε
    rw [Q.mul_comm (x.seq n), Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.mul_assoc (a b c : R) : (a * b) * c = a * (b * c) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((x.seq n * y.seq n) * z.seq n - x.seq n * (y.seq n * z.seq n)) < ε
    rw [Q.mul_assoc, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.mul_one (a : R) : a * 1 = a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (x.seq n * 1 - x.seq n) < ε
    rw [Q.mul_one, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.one_mul (a : R) : 1 * a = a := by rw [R.mul_comm, R.mul_one]

theorem R.mul_zero (a : R) : a * 0 = 0 := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (x.seq n * 0 - 0) < ε
    rw [Q.mul_zero, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.zero_mul (a : R) : 0 * a = 0 := by rw [R.mul_comm, R.mul_zero]

theorem R.left_distrib (a b c : R) : a * (b + c) = a * b + a * c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (x.seq n * (y.seq n + z.seq n) - (x.seq n * y.seq n + x.seq n * z.seq n)) < ε
    rw [Q.left_distrib, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.right_distrib (a b c : R) : (a + b) * c = a * c + b * c := by
  rw [R.mul_comm, R.left_distrib, R.mul_comm c a, R.mul_comm c b]

theorem R.neg_mul (a b : R) : (-a) * b = -(a * b) := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs ((-x.seq n) * y.seq n - -(x.seq n * y.seq n)) < ε
    rw [Q.neg_mul, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.mul_neg (a b : R) : a * (-b) = -(a * b) := by
  rw [R.mul_comm, R.neg_mul, R.mul_comm]

theorem R.ofQ_add (p q : Q) : R.ofQ (p + q) = R.ofQ p + R.ofQ q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((p + q) - (p + q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.ofQ_neg (p : Q) : R.ofQ (-p) = -R.ofQ p :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((-p) - (-p)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.ofQ_mul (p q : Q) : R.ofQ (p * q) = R.ofQ p * R.ofQ q :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs ((p * q) - (p * q)) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.ofQ_abs (p : Q) : R.ofQ (Q.abs p) = R.abs (R.ofQ p) :=
  Quotient.sound fun ε hε => ⟨0, fun _ _ => by
    change Q.abs (Q.abs p - Q.abs p) < ε; rw [Q.sub_self, Q.abs_zero]; exact hε⟩

-- Order axioms for R
theorem R.le_refl (a : R) : a ≤ a := by
  induction a using Quotient.ind with | _ x =>
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  have := Q.add_le_add_left hε.1 (x.seq n)
  rwa [Q.add_zero] at this

theorem R.le_trans {a b c : R} : a ≤ b → b ≤ c → a ≤ c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  intro h1 h2 ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε * Q.inv 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε * Q.inv 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have s3 := Q.le_trans s1 (Q.add_le_add_right s2 (ε * Q.inv 2))
  rwa [Q.add_assoc, Q.half_add_half] at s3

theorem R.le_antisymm {a b : R} : a ≤ b → b ≤ a → a = b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  intro h1 h2
  apply Quotient.sound
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (ε * Q.inv 2) (Q.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (ε * Q.inv 2) (Q.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have s1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have s2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hhalf_lt : ε * Q.inv 2 < ε := by
    have := Q.add_lt_add_left (Q.half_pos hε) (ε * Q.inv 2)
    rw [Q.add_zero, Q.half_add_half] at this
    exact this
  apply Q.abs_lt.mpr
  constructor
  · have t1 : -(ε * Q.inv 2) ≤ x.seq n - y.seq n := by
      have t := Q.add_le_add_right (Q.add_le_add_right s2 (-y.seq n)) (-(ε * Q.inv 2))
      have e1 : (y.seq n + -y.seq n) + -(ε * Q.inv 2) = -(ε * Q.inv 2) := by
        rw [Q.add_neg_cancel, Q.zero_add]
      have e2 : ((x.seq n + ε * Q.inv 2) + -y.seq n) + -(ε * Q.inv 2) = x.seq n - y.seq n := by
        rw [Q.add_assoc (x.seq n) (ε * Q.inv 2), Q.add_assoc (x.seq n),
            Q.add_comm (ε * Q.inv 2) (-y.seq n), Q.add_assoc (-y.seq n),
            Q.add_neg_cancel, Q.add_zero, Q.sub_eq_add_neg]
      rwa [e1, e2] at t
    have t2 : -ε < -(ε * Q.inv 2) := by
      refine ⟨Q.neg_le_neg hhalf_lt.1, fun heq => hhalf_lt.2 ?_⟩
      have := congrArg (- ·) heq; rw [Q.neg_neg, Q.neg_neg] at this; exact this.symm
    exact Q.lt_of_lt_of_le t2 t1
  · have t1 : x.seq n - y.seq n ≤ ε * Q.inv 2 := by
      have t := Q.add_le_add_right s1 (-y.seq n)
      rw [Q.add_comm (y.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at t
      exact t
    exact Q.lt_of_le_of_lt t1 hhalf_lt

theorem PreR.lt_witness {a b : PreR} (h : ¬ PreR.le b a) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → a.seq n + δ ≤ b.seq n := by
  -- From ¬ PreR.le b a, there is ε > 0 such that ∀ N, ∃ n ≥ N, b.seq n > a.seq n + ε
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (b.seq n ≤ a.seq n + ε) := by
    apply Classical.byContradiction
    intro hno
    apply h
    intro ε hε
    apply Classical.byContradiction
    intro hnoN
    apply hno
    refine ⟨ε, hε, fun N => Classical.byContradiction fun hnon => hnoN ⟨N, fun n hn => ?_⟩⟩
    exact Classical.byContradiction fun hle => hnon ⟨n, hn, hle⟩
  obtain ⟨ε, hε, hinf⟩ := hex
  have h4 : (0 : Q) < ε * Q.inv 4 := Q.mul_pos hε (Q.inv_pos Q.zero_lt_four)
  have hsum4 : ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4 = ε := by
    have h4eq : (1 : Q) + 1 + 1 + 1 = 4 :=
      Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide)
    calc ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4
        = ε * ((1 + 1 + 1 + 1) * Q.inv 4) := by
          rw [Q.right_distrib, Q.right_distrib, Q.right_distrib,
              Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.one_mul]
      _ = ε * (4 * Q.inv 4) := by rw [h4eq]
      _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm Q.zero_lt_four.2)]
      _ = ε := Q.mul_one ε
  obtain ⟨Na, hNa⟩ := a.cauchy _ h4
  obtain ⟨Nb, hNb⟩ := b.cauchy _ h4
  let M := max Na Nb
  obtain ⟨k, hk, hbk⟩ := hinf M
  have hba : a.seq k + ε ≤ b.seq k := by
    rcases Q.le_total (b.seq k) (a.seq k + ε) with hle | hge
    · exact absurd hle hbk
    · exact hge
  refine ⟨ε * Q.inv 4, h4, M, fun n hn => ?_⟩
  have ha1 : a.seq n - a.seq k ≤ ε * Q.inv 4 :=
    (Q.abs_lt.mp (hNa n k (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_left _ _) hk))).2.1
  have hb1 : b.seq k - b.seq n ≤ ε * Q.inv 4 :=
    (Q.abs_lt.mp (hNb k n (Nat.le_trans (Nat.le_max_right _ _) hk) (Nat.le_trans (Nat.le_max_right _ _) hn))).2.1
  have hstep1 : a.seq n ≤ a.seq k + ε * Q.inv 4 := by
    have := Q.add_le_add_right ha1 (a.seq k)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq k), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
  have hstep2 : b.seq k ≤ b.seq n + ε * Q.inv 4 := by
    have := Q.add_le_add_right hb1 (b.seq n)
    rwa [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-b.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at this
  have t1 : a.seq n + (ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4) ≤ b.seq n + ε * Q.inv 4 := by
    have s1 := Q.add_le_add_right hstep1 (ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4)
    have s2 : a.seq k + ε * Q.inv 4 + (ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4) = a.seq k + ε := by
      have s2' : ε * Q.inv 4 + (ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4) = ε := by
        rw [← Q.add_assoc, ← Q.add_assoc, hsum4]
      rw [Q.add_assoc, s2']
    rw [s2] at s1
    exact Q.le_trans s1 (Q.le_trans hba hstep2)
  have t2 := Q.add_le_add_right t1 (-(ε * Q.inv 4))
  rw [Q.add_assoc (b.seq n), Q.add_neg_cancel, Q.add_zero] at t2
  have t3 : a.seq n + (ε * Q.inv 4 + ε * Q.inv 4 + ε * Q.inv 4) + -(ε * Q.inv 4) =
      (a.seq n + ε * Q.inv 4) + ε * Q.inv 4 := by
    rw [Q.add_assoc, Q.add_assoc (ε * Q.inv 4 + ε * Q.inv 4), Q.add_neg_cancel, Q.add_zero, Q.add_assoc]
  rw [t3] at t2
  have t4 : a.seq n + ε * Q.inv 4 ≤ (a.seq n + ε * Q.inv 4) + ε * Q.inv 4 := by
    have := Q.add_le_add_left h4.1 (a.seq n + ε * Q.inv 4)
    rwa [Q.add_zero] at this
  exact Q.le_trans t4 t2

theorem R.le_total (a b : R) : a ≤ b ∨ b ≤ a := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  by_cases h : PreR.le y x
  · exact Or.inr h
  · left
    obtain ⟨δ, hδ, N, hN⟩ := PreR.lt_witness h
    intro ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 : x.seq n ≤ x.seq n + δ := by
      have := Q.add_le_add_left hδ.1 (x.seq n); rwa [Q.add_zero] at this
    have h2 : y.seq n ≤ y.seq n + ε := by
      have := Q.add_le_add_left hε.1 (y.seq n); rwa [Q.add_zero] at this
    exact Q.le_trans h1 (Q.le_trans (hN n hn) h2)

theorem R.lt_iff_le_not_le {a b : R} : a < b ↔ a ≤ b ∧ ¬ (b ≤ a) := by
  constructor
  · intro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (R.le_antisymm h1 h3)⟩
  · intro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (h3 ▸ R.le_refl a)⟩

theorem R.lt_of_not_le {a b : R} (h : ¬ b ≤ a) : a < b := by
  rcases R.le_total a b with h1 | h2
  · exact R.lt_iff_le_not_le.mpr ⟨h1, h⟩
  · exact absurd h2 h

theorem R.le_of_lt {a b : R} (h : a < b) : a ≤ b := h.1
theorem R.ne_of_lt {a b : R} (h : a < b) : a ≠ b := h.2
theorem R.lt_trans {a b c : R} (h1 : a < b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1.1 h2.1, fun heq => h1.2 (R.le_antisymm h1.1 (heq ▸ h2.1))⟩
theorem R.lt_of_le_of_lt {a b c : R} (h1 : a ≤ b) (h2 : b < c) : a < c :=
  ⟨R.le_trans h1 h2.1, fun heq => h2.2 (R.le_antisymm h2.1 (heq ▸ h1))⟩
theorem R.lt_of_lt_of_le {a b c : R} (h1 : a < b) (h2 : b ≤ c) : a < c :=
  ⟨R.le_trans h1.1 h2, fun heq => h1.2 (R.le_antisymm h1.1 (heq ▸ h2))⟩
theorem R.not_lt_of_ge {a b : R} (h : b ≤ a) : ¬ (a < b) :=
  fun hlt => hlt.2 (R.le_antisymm hlt.1 h)

theorem R.add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  induction c using Quotient.ind with | _ z =>
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  change x.seq n + z.seq n ≤ (y.seq n + z.seq n) + ε
  have := Q.add_le_add_right (hN n hn) (z.seq n)
  rwa [Q.add_assoc, Q.add_comm ε (z.seq n), ← Q.add_assoc] at this

theorem R.add_le_add_left {a b : R} (h : a ≤ b) (c : R) : c + a ≤ c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_le_add_right h c

theorem R.add_le_add {a b c d : R} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  R.le_trans (R.add_le_add_right h1 c) (R.add_le_add_left h2 b)

theorem R.add_lt_add_right {a b : R} (h : a < b) (c : R) : a + c < b + c := by
  refine ⟨R.add_le_add_right h.1 c, fun heq => h.2 ?_⟩
  have := congrArg (· + (-c)) heq
  simpa only [R.add_assoc, R.add_neg_cancel, R.add_zero] using this

theorem R.add_lt_add_left {a b : R} (h : a < b) (c : R) : c + a < c + b := by
  rw [R.add_comm c a, R.add_comm c b]; exact R.add_lt_add_right h c

theorem R.add_lt_add {a b c d : R} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  R.lt_trans (R.add_lt_add_right h1 c) (R.add_lt_add_left h2 b)

theorem R.neg_le_neg {a b : R} (h : a ≤ b) : -b ≤ -a := by
  have := R.add_le_add_right (R.add_le_add_left h (-a)) (-b)
  rw [R.add_comm (-a) a, R.add_neg_cancel, R.zero_add, R.add_assoc, R.add_neg_cancel, R.add_zero] at this
  exact this

theorem R.mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  intro ε hε
  obtain ⟨Bx, hBx_pos, hBx⟩ := x.bounded
  obtain ⟨By, hBy_pos, hBy⟩ := y.bounded
  -- Choose δ > 0 small enough that δ * (Bx + By + δ) ≤ ε
  have hBpos : 0 < Bx + By + 1 := by
    have h1 := Q.add_lt_add hBx_pos hBy_pos
    rw [Q.add_zero] at h1
    have h2 := Q.add_lt_add h1 Q.zero_lt_one
    rwa [Q.add_zero] at h2
  -- Choose δ > 0 with δ ≤ 1 and δ ≤ δ1
  let δ1 := ε * Q.inv (Bx + By + 1)
  have hδ1 : 0 < δ1 := Q.mul_pos hε (Q.inv_pos hBpos)
  have hexδ : ∃ δ : Q, 0 < δ ∧ δ ≤ 1 ∧ δ ≤ δ1 := by
    rcases Q.le_total δ1 1 with h1 | h2
    · exact ⟨δ1, hδ1, h1, Q.le_refl _⟩
    · exact ⟨1, Q.zero_lt_one, Q.le_refl _, h2⟩
  obtain ⟨δ, hδ_pos, hδ_le1, hδ_le_δ1⟩ := hexδ
  obtain ⟨N1, hN1⟩ := ha δ hδ_pos
  obtain ⟨N2, hN2⟩ := hb δ hδ_pos
  refine ⟨max N1 N2, fun n hn => ?_⟩
  change (0 : Q) ≤ x.seq n * y.seq n + ε
  have hx : 0 ≤ x.seq n + δ := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have hy : 0 ≤ y.seq n + δ := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hprod : 0 ≤ (x.seq n + δ) * (y.seq n + δ) := Q.mul_nonneg hx hy
  have hexp : (x.seq n + δ) * (y.seq n + δ) = x.seq n * y.seq n + δ * (x.seq n + y.seq n + δ) := by
    rw [Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib, Q.left_distrib,
        Q.mul_comm (x.seq n) δ, Q.add_assoc, Q.add_assoc]
  have hbound : δ * (x.seq n + y.seq n + δ) ≤ ε := by
    have hxy : x.seq n + y.seq n + δ ≤ Bx + By + 1 :=
      Q.add_le_add (Q.add_le_add (Q.le_trans (Q.le_abs_self _) (hBx n))
                                 (Q.le_trans (Q.le_abs_self _) (hBy n))) hδ_le1
    have h1 := Q.mul_le_mul_of_nonneg_left hxy hδ_pos.1
    have h2 := Q.mul_le_mul_of_nonneg_right hδ_le_δ1 hBpos.1
    have h3 : δ1 * (Bx + By + 1) = ε := by
      dsimp [δ1]; rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hBpos.2), Q.mul_one]
    rw [h3] at h2
    exact Q.le_trans h1 h2
  rw [hexp] at hprod
  exact Q.le_trans hprod (Q.add_le_add_left hbound (x.seq n * y.seq n))

theorem R.mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hsub : 0 ≤ b - a := by
    have := R.add_le_add_right h (-a); rwa [R.add_neg_cancel] at this
  have hmul : 0 ≤ c * (b - a) := R.mul_nonneg hc hsub
  have := R.add_le_add_right hmul (c * a)
  rw [R.zero_add, R.sub_eq_add_neg, R.left_distrib, R.mul_neg, R.add_assoc,
      R.add_comm (-(c * a)), R.add_neg_cancel, R.add_zero] at this
  exact this

theorem R.mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [R.mul_comm a c, R.mul_comm b c]; exact R.mul_le_mul_of_nonneg_left h hc

theorem R.sq_nonneg (a : R) : 0 ≤ a * a := by
  rcases R.le_total 0 a with h | h
  · exact R.mul_nonneg h h
  · have hn : 0 ≤ -a := by have := R.neg_le_neg h; rwa [R.neg_zero] at this
    have := R.mul_nonneg hn hn
    rwa [R.neg_mul, R.mul_neg, R.neg_neg] at this

theorem R.ofQ_le {p q : Q} : R.ofQ p ≤ R.ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    rcases Q.le_total p q with hle | hge
    · exact hle
    · by_cases heq : p = q
      · rw [heq]; exact Q.le_refl q
      · exfalso
        have hpos : 0 < p - q := by
          have := Q.add_lt_add_right ⟨hge, Ne.symm heq⟩ (-q)
          rwa [Q.add_neg_cancel] at this
        obtain ⟨N, hN⟩ := h ((p - q) * Q.inv 2) (Q.half_pos hpos)
        have hle' : p ≤ q + (p - q) * Q.inv 2 := hN N (Nat.le_refl N)
        have hsub : p - q ≤ (p - q) * Q.inv 2 := by
          have := Q.add_le_add_right hle' (-q)
          rwa [Q.add_comm q, Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
        have hlt : (p - q) * Q.inv 2 < p - q := by
          have := Q.add_lt_add_left (Q.half_pos hpos) ((p - q) * Q.inv 2)
          rwa [Q.add_zero, Q.half_add_half] at this
        exact hlt.2 (Q.le_antisymm hlt.1 hsub)
  · intro h ε hε
    refine ⟨0, fun _ _ => ?_⟩
    have := Q.add_le_add_left hε.1 q; rw [Q.add_zero] at this
    exact Q.le_trans h this

theorem R.ofQ_lt {p q : Q} : R.ofQ p < R.ofQ q ↔ p < q := by
  rw [R.lt_iff_le_not_le, Q.lt_iff_le_not_le, R.ofQ_le, R.ofQ_le]

theorem R.zero_lt_one : (0 : R) < 1 := R.ofQ_lt.mpr Q.zero_lt_one
theorem R.zero_lt_two : (0 : R) < 2 := R.ofQ_lt.mpr Q.zero_lt_two

theorem PreR.nonzero_bound {a : PreR} (ha : ¬ CauchyEquiv a.seq (PreR.const 0).seq) :
    ∃ δ : Q, 0 < δ ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → δ ≤ Q.abs (a.seq n) := by
  have hex : ∃ ε : Q, 0 < ε ∧ ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ ¬ (Q.abs (a.seq n) < ε) := by
    apply Classical.byContradiction
    intro hno
    apply ha
    intro ε hε
    apply Classical.byContradiction
    intro hnoN
    apply hno
    refine ⟨ε, hε, fun N => Classical.byContradiction fun hnon => hnoN ⟨N, fun n hn => ?_⟩⟩
    have h0 : a.seq n - (PreR.const 0).seq n = a.seq n := by
      change a.seq n - 0 = a.seq n; rw [Q.sub_eq_add_neg, Q.neg_zero, Q.add_zero]
    rw [h0]
    exact Classical.byContradiction fun hlt => hnon ⟨n, hn, hlt⟩
  obtain ⟨ε, hε, hinf⟩ := hex
  obtain ⟨N, hN⟩ := a.cauchy (ε * Q.inv 2) (Q.half_pos hε)
  obtain ⟨k, hk, hge⟩ := hinf N
  have hge' : ε ≤ Q.abs (a.seq k) := by
    rcases Q.le_total ε (Q.abs (a.seq k)) with h1 | h2
    · exact h1
    · by_cases heq : Q.abs (a.seq k) = ε
      · rw [heq]; exact Q.le_refl ε
      · exact absurd ⟨h2, heq⟩ hge
  refine ⟨ε * Q.inv 2, Q.half_pos hε, N, fun n hn => ?_⟩
  have hdiff : Q.abs (a.seq k - a.seq n) < ε * Q.inv 2 := hN k n hk hn
  have htri : Q.abs (a.seq k) ≤ Q.abs (a.seq k - a.seq n) + Q.abs (a.seq n) := by
    have h1 : a.seq k = (a.seq k - a.seq n) + a.seq n := by
      rw [Q.sub_eq_add_neg, Q.add_assoc, Q.add_comm (-a.seq n), Q.add_neg_cancel, Q.add_zero]
    have := Q.abs_add (a.seq k - a.seq n) (a.seq n)
    rwa [← h1] at this
  have h1 : ε ≤ ε * Q.inv 2 + Q.abs (a.seq n) :=
    Q.le_trans hge' (Q.le_trans htri (Q.add_le_add_right hdiff.1 _))
  have h2 := Q.add_le_add_left h1 (-(ε * Q.inv 2))
  rw [← Q.add_assoc, Q.add_comm (-(ε * Q.inv 2)) (ε * Q.inv 2), Q.add_neg_cancel, Q.zero_add] at h2
  have h3 : -(ε * Q.inv 2) + ε = ε * Q.inv 2 := by
    calc -(ε * Q.inv 2) + ε
        = -(ε * Q.inv 2) + (ε * Q.inv 2 + ε * Q.inv 2) := by rw [Q.half_add_half]
      _ = (-(ε * Q.inv 2) + ε * Q.inv 2) + ε * Q.inv 2 := by rw [← Q.add_assoc]
      _ = ε * Q.inv 2 := by rw [Q.add_comm (-(ε * Q.inv 2)), Q.add_neg_cancel, Q.zero_add]
  rwa [h3] at h2

-- Multiplicative inverse on R
noncomputable def R.inv (x : R) : R :=
  letI : Decidable (x = 0) := Classical.propDecidable _
  if hx : x = 0 then 0
  else
    let a : PreR := Classical.choose (Quotient.exists_rep x)
    have ha_rep : Quotient.mk PreR.setoid a = x := Classical.choose_spec (Quotient.exists_rep x)
    have ha_nz : ¬ CauchyEquiv a.seq (PreR.const 0).seq := fun heq => hx (ha_rep ▸ Quotient.sound heq)
    let hbd := PreR.nonzero_bound ha_nz
    let δ : Q := Classical.choose hbd
    let hδ_spec := Classical.choose_spec hbd
    let N0 : Nat := Classical.choose hδ_spec.2
    have hN0 : ∀ n, N0 ≤ n → δ ≤ Q.abs (a.seq n) := Classical.choose_spec hδ_spec.2
    have hδ_pos : 0 < δ := hδ_spec.1
    Quotient.mk PreR.setoid ⟨fun n => Q.inv (a.seq (max n N0)), fun ε hε => by
      have hε' : 0 < ε * (δ * δ) := Q.mul_pos hε (Q.mul_pos hδ_pos hδ_pos)
      obtain ⟨N1, hN1⟩ := a.cauchy _ hε'
      refine ⟨max N0 N1, fun m n hm hn => ?_⟩
      have hm0 : N0 ≤ max m N0 := Nat.le_max_right m N0
      have hn0 : N0 ≤ max n N0 := Nat.le_max_right n N0
      have hm1 : N1 ≤ max m N0 := Nat.le_trans (Nat.le_trans (Nat.le_max_right N0 N1) hm) (Nat.le_max_left m N0)
      have hn1 : N1 ≤ max n N0 := Nat.le_trans (Nat.le_trans (Nat.le_max_right N0 N1) hn) (Nat.le_max_left n N0)
      have ham_ge : δ ≤ Q.abs (a.seq (max m N0)) := hN0 _ hm0
      have han_ge : δ ≤ Q.abs (a.seq (max n N0)) := hN0 _ hn0
      have ham_nz : a.seq (max m N0) ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at ham_ge; exact hδ_pos.2 (Q.le_antisymm hδ_pos.1 ham_ge)
      have han_nz : a.seq (max n N0) ≠ 0 := fun h0 => by
        rw [h0, Q.abs_zero] at han_ge; exact hδ_pos.2 (Q.le_antisymm hδ_pos.1 han_ge)
      have hdiff : Q.inv (a.seq (max m N0)) - Q.inv (a.seq (max n N0)) =
          (a.seq (max n N0) - a.seq (max m N0)) * (Q.inv (a.seq (max m N0)) * Q.inv (a.seq (max n N0))) := by
        rw [Q.sub_eq_add_neg (a.seq (max n N0)), Q.right_distrib, Q.neg_mul]
        have t1 : a.seq (max n N0) * (Q.inv (a.seq (max m N0)) * Q.inv (a.seq (max n N0))) =
            Q.inv (a.seq (max m N0)) := by
          rw [Q.mul_comm (Q.inv (a.seq (max m N0))), ← Q.mul_assoc, Q.mul_inv_cancel han_nz, Q.one_mul]
        have t2 : a.seq (max m N0) * (Q.inv (a.seq (max m N0)) * Q.inv (a.seq (max n N0))) =
            Q.inv (a.seq (max n N0)) := by
          rw [← Q.mul_assoc, Q.mul_inv_cancel ham_nz, Q.one_mul]
        rw [t1, t2, ← Q.sub_eq_add_neg]
      rw [hdiff, Q.abs_mul, Q.abs_mul]
      have habs_inv : ∀ q : Q, q ≠ 0 → Q.abs (Q.inv q) = Q.inv (Q.abs q) := fun q hq => by
        have h1 : Q.abs q * Q.abs (Q.inv q) = 1 := by
          rw [← Q.abs_mul, Q.mul_inv_cancel hq]
          exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.abs; decide)
        have hqabs : Q.abs q ≠ 0 := fun h0 => hq (Q.abs_eq_zero.mp h0)
        have h2 := congrArg (Q.inv (Q.abs q) * ·) h1
        simpa only [← Q.mul_assoc, Q.inv_mul_cancel hqabs, Q.one_mul, Q.mul_one] using h2
      rw [habs_inv _ ham_nz, habs_inv _ han_nz]
      have hinv_le : ∀ q : Q, δ ≤ q → Q.inv q ≤ Q.inv δ := fun q hq => by
        have hq_pos : 0 < q := Q.lt_of_lt_of_le hδ_pos hq
        have h1 := Q.mul_le_mul_of_nonneg_left hq (Q.mul_pos (Q.inv_pos hq_pos) (Q.inv_pos hδ_pos)).1
        have lhs : (Q.inv q * Q.inv δ) * δ = Q.inv q := by
          rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hδ_pos.2), Q.mul_one]
        have rhs : (Q.inv q * Q.inv δ) * q = Q.inv δ := by
          rw [Q.mul_comm (Q.inv q), Q.mul_assoc, Q.inv_mul_cancel (Ne.symm hq_pos.2), Q.mul_one]
        rwa [lhs, rhs] at h1
      have hprod_le : Q.inv (Q.abs (a.seq (max m N0))) * Q.inv (Q.abs (a.seq (max n N0))) ≤
          Q.inv δ * Q.inv δ := by
        have h1 := Q.mul_le_mul_of_nonneg_right (hinv_le _ ham_ge) (Q.inv_pos (Q.lt_of_lt_of_le hδ_pos han_ge)).1
        have h2 := Q.mul_le_mul_of_nonneg_left (hinv_le _ han_ge) (Q.inv_pos hδ_pos).1
        exact Q.le_trans h1 h2
      have hlt1 := hN1 (max n N0) (max m N0) hn1 hm1
      have hle1 := Q.mul_le_mul_of_nonneg_left hprod_le (Q.abs_nonneg (a.seq (max n N0) - a.seq (max m N0)))
      have hlt2 := Q.mul_lt_mul_of_pos_left hlt1 (Q.mul_pos (Q.inv_pos hδ_pos) (Q.inv_pos hδ_pos))
      have hcancel : (Q.inv δ * Q.inv δ) * (ε * (δ * δ)) = ε := by
        calc (Q.inv δ * Q.inv δ) * (ε * (δ * δ))
            = ε * ((Q.inv δ * δ) * (Q.inv δ * δ)) := by
              rw [Q.mul_comm (Q.inv δ * Q.inv δ), Q.mul_assoc, Q.mul_comm (δ * δ),
                  Q.mul_assoc (Q.inv δ), ← Q.mul_assoc (Q.inv δ) δ δ,
                  Q.mul_comm (Q.inv δ * δ) δ, ← Q.mul_assoc (Q.inv δ) δ,
                  Q.mul_comm (Q.inv δ * δ)]
          _ = ε * (1 * 1) := by rw [Q.inv_mul_cancel (Ne.symm hδ_pos.2)]
          _ = ε := by rw [Q.mul_one, Q.mul_one]
      rw [hcancel, Q.mul_comm (Q.inv δ * Q.inv δ)] at hlt2
      exact Q.lt_of_le_of_lt hle1 hlt2⟩

theorem R.mul_inv_cancel {x : R} (hx : x ≠ 0) : x * R.inv x = 1 := by
  unfold R.inv
  simp only [hx, ↓reduceDIte]
  let a : PreR := Classical.choose (Quotient.exists_rep x)
  have ha_rep : Quotient.mk PreR.setoid a = x := Classical.choose_spec (Quotient.exists_rep x)
  have ha_nz : ¬ CauchyEquiv a.seq (PreR.const 0).seq := fun heq => hx (ha_rep ▸ Quotient.sound heq)
  let hbd := PreR.nonzero_bound ha_nz
  let δ : Q := Classical.choose hbd
  let hδ_spec := Classical.choose_spec hbd
  let N0 : Nat := Classical.choose hδ_spec.2
  have hN0 : ∀ n, N0 ≤ n → δ ≤ Q.abs (a.seq n) := Classical.choose_spec hδ_spec.2
  have hδ_pos : 0 < δ := hδ_spec.1
  conv => lhs; arg 1; rw [← ha_rep]
  apply Quotient.sound
  intro ε hε
  refine ⟨N0, fun n hn => ?_⟩
  change Q.abs (a.seq n * Q.inv (a.seq (max n N0)) - 1) < ε
  have hmax : max n N0 = n := Nat.max_eq_left hn
  rw [hmax]
  have han_ge : δ ≤ Q.abs (a.seq n) := hN0 n hn
  have han_nz : a.seq n ≠ 0 := fun h0 => by
    rw [h0, Q.abs_zero] at han_ge; exact hδ_pos.2 (Q.le_antisymm hδ_pos.1 han_ge)
  rw [Q.mul_inv_cancel han_nz, Q.sub_self, Q.abs_zero]
  exact hε

theorem R.inv_mul_cancel {x : R} (hx : x ≠ 0) : R.inv x * x = 1 := by
  rw [R.mul_comm, R.mul_inv_cancel hx]

theorem R.mul_pos {a b : R} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine ⟨R.mul_nonneg ha.1 hb.1, fun heq => ?_⟩
  have h1 := congrArg (· * R.inv b) heq.symm
  rw [R.mul_assoc, R.mul_inv_cancel (Ne.symm hb.2), R.mul_one, R.zero_mul] at h1
  exact ha.2 h1.symm

theorem R.mul_eq_zero {a b : R} : a * b = 0 ↔ a = 0 ∨ b = 0 := by
  constructor
  · intro h
    by_cases ha : a = 0
    · exact Or.inl ha
    · right
      have := congrArg (R.inv a * ·) h
      simpa only [← R.mul_assoc, R.inv_mul_cancel ha, R.one_mul, R.mul_zero] using this
  · rintro (rfl | rfl)
    · exact R.zero_mul b
    · exact R.mul_zero a

theorem R.mul_lt_mul_of_pos_left {a b c : R} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  refine ⟨R.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have := congrArg (R.inv c * ·) heq
  simpa only [← R.mul_assoc, R.inv_mul_cancel (Ne.symm hc.2), R.one_mul] using this

theorem R.inv_pos {a : R} (ha : 0 < a) : 0 < R.inv a := by
  rcases R.le_total (R.inv a) 0 with hle | hge
  · exfalso
    have h1 : 0 ≤ -R.inv a := by have := R.neg_le_neg hle; rwa [R.neg_zero] at this
    have h2 := R.mul_nonneg ha.1 h1
    rw [R.mul_neg, R.mul_inv_cancel (Ne.symm ha.2)] at h2
    have h4 : (1 : R) ≤ 0 := by
      have := R.add_le_add_right h2 1
      rwa [R.zero_add, R.add_comm (-1) 1, R.add_neg_cancel] at this
    exact R.zero_lt_one.2 (R.le_antisymm R.zero_lt_one.1 h4)
  · refine ⟨hge, fun heq => ?_⟩
    have h1 := R.mul_inv_cancel (Ne.symm ha.2)
    rw [← heq, R.mul_zero] at h1
    exact R.zero_lt_one.2 h1

theorem R.half_pos {ε : R} (h : 0 < ε) : 0 < ε * R.inv 2 :=
  R.mul_pos h (R.inv_pos R.zero_lt_two)

theorem R.half_add_half (ε : R) : ε * R.inv 2 + ε * R.inv 2 = ε := by
  have h1 : (1 : R) + 1 = 2 := by
    change R.ofQ 1 + R.ofQ 1 = R.ofQ 2
    rw [← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide))
  calc ε * R.inv 2 + ε * R.inv 2
      = ε * (1 * R.inv 2) + ε * (1 * R.inv 2) := by rw [R.one_mul]
    _ = ε * ((1 + 1) * R.inv 2) := by rw [R.right_distrib, R.left_distrib]
    _ = ε * (2 * R.inv 2) := by rw [h1]
    _ = ε * 1 := by rw [R.mul_inv_cancel (Ne.symm R.zero_lt_two.2)]
    _ = ε := R.mul_one ε

-- R.abs properties
theorem R.abs_nonneg (a : R) : 0 ≤ R.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change (0 : Q) ≤ Q.abs (x.seq n) + ε
  have := Q.add_le_add (Q.abs_nonneg (x.seq n)) hε.1
  rwa [Q.add_zero] at this

theorem R.le_abs_self (a : R) : a ≤ R.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change x.seq n ≤ Q.abs (x.seq n) + ε
  have := Q.add_le_add_left hε.1 (Q.abs (x.seq n)); rw [Q.add_zero] at this
  exact Q.le_trans (Q.le_abs_self (x.seq n)) this

theorem R.neg_le_abs_self (a : R) : -a ≤ R.abs a := by
  induction a using Quotient.ind with | _ x =>
  intro ε hε
  refine ⟨0, fun n _ => ?_⟩
  change -x.seq n ≤ Q.abs (x.seq n) + ε
  have := Q.add_le_add_left hε.1 (Q.abs (x.seq n)); rw [Q.add_zero] at this
  exact Q.le_trans (Q.neg_le_abs_self (x.seq n)) this

theorem R.abs_neg (a : R) : R.abs (-a) = R.abs a := by
  induction a using Quotient.ind with | _ x =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (Q.abs (-x.seq n) - Q.abs (x.seq n)) < ε
    rw [Q.abs_neg, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.abs_sub_comm (a b : R) : R.abs (a - b) = R.abs (b - a) := by
  have h : -(a - b) = b - a := by
    rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm, R.sub_eq_add_neg]
  rw [← h, R.abs_neg]

theorem R.abs_of_nonneg {a : R} (ha : 0 ≤ a) : R.abs a = a := by
  apply R.le_antisymm _ (R.le_abs_self a)
  induction a using Quotient.ind with | _ x =>
  intro ε hε
  obtain ⟨N, hN⟩ := ha (ε * Q.inv 2) (Q.half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  change Q.abs (x.seq n) ≤ x.seq n + ε
  have hx : 0 ≤ x.seq n + ε * Q.inv 2 := hN n hn
  rcases Q.abs_eq_self_or_neg (x.seq n) with hpos | hneg
  · rw [hpos]
    have := Q.add_le_add_left hε.1 (x.seq n); rwa [Q.add_zero] at this
  · rw [hneg]
    have h1 : -(x.seq n) ≤ ε * Q.inv 2 := by
      have := Q.add_le_add_right hx (-x.seq n)
      rwa [Q.zero_add, Q.add_comm (x.seq n), Q.add_assoc, Q.add_neg_cancel, Q.add_zero] at this
    have h2 : -(x.seq n) + -(x.seq n) ≤ ε := by
      have := Q.add_le_add h1 h1; rwa [Q.half_add_half] at this
    have h3 := Q.add_le_add_right h2 (x.seq n)
    rwa [Q.add_assoc, Q.add_comm (-x.seq n) (x.seq n), Q.add_neg_cancel, Q.add_zero, Q.add_comm] at h3

theorem R.abs_of_nonpos {a : R} (ha : a ≤ 0) : R.abs a = -a := by
  rw [← R.abs_neg]
  exact R.abs_of_nonneg (by have := R.neg_le_neg ha; rwa [R.neg_zero] at this)

theorem R.abs_eq_self_or_neg (a : R) : R.abs a = a ∨ R.abs a = -a := by
  rcases R.le_total 0 a with h | h
  · exact Or.inl (R.abs_of_nonneg h)
  · exact Or.inr (R.abs_of_nonpos h)

theorem R.abs_le {a b : R} : R.abs a ≤ b ↔ -b ≤ a ∧ a ≤ b := by
  constructor
  · intro h
    refine ⟨?_, R.le_trans (R.le_abs_self a) h⟩
    have := R.neg_le_neg (R.le_trans (R.neg_le_abs_self a) h)
    rwa [R.neg_neg] at this
  · intro ⟨h1, h2⟩
    rcases R.abs_eq_self_or_neg a with hc | hc
    · rwa [hc]
    · rw [hc]; have := R.neg_le_neg h1; rwa [R.neg_neg] at this

theorem R.abs_lt {a b : R} : R.abs a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    refine ⟨?_, R.lt_of_le_of_lt (R.le_abs_self a) h⟩
    have h1 := R.lt_of_le_of_lt (R.neg_le_abs_self a) h
    refine ⟨by have := R.neg_le_neg h1.1; rwa [R.neg_neg] at this, fun heq => h1.2 ?_⟩
    rw [← heq, R.neg_neg]
  · intro ⟨h1, h2⟩
    refine ⟨R.abs_le.mpr ⟨h1.1, h2.1⟩, fun heq => ?_⟩
    rcases R.abs_eq_self_or_neg a with hc | hc
    · rw [hc] at heq; exact h2.2 heq
    · rw [hc] at heq
      have := congrArg (- ·) heq; rw [R.neg_neg] at this
      exact h1.2 this.symm

theorem R.abs_add (a b : R) : R.abs (a + b) ≤ R.abs a + R.abs b := by
  apply R.abs_le.mpr
  refine ⟨?_, R.add_le_add (R.le_abs_self a) (R.le_abs_self b)⟩
  rw [R.neg_add]
  have ha : -R.abs a ≤ a := by have := R.neg_le_neg (R.neg_le_abs_self a); rwa [R.neg_neg] at this
  have hb : -R.abs b ≤ b := by have := R.neg_le_neg (R.neg_le_abs_self b); rwa [R.neg_neg] at this
  exact R.add_le_add ha hb

theorem R.abs_mul (a b : R) : R.abs (a * b) = R.abs a * R.abs b := by
  induction a using Quotient.ind with | _ x =>
  induction b using Quotient.ind with | _ y =>
  exact Quotient.sound fun ε hε => ⟨0, fun n _ => by
    change Q.abs (Q.abs (x.seq n * y.seq n) - Q.abs (x.seq n) * Q.abs (y.seq n)) < ε
    rw [Q.abs_mul, Q.sub_self, Q.abs_zero]; exact hε⟩

theorem R.abs_zero : R.abs 0 = 0 := R.abs_of_nonneg (R.le_refl 0)

theorem R.abs_eq_zero {a : R} : R.abs a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h1 := R.abs_le.mp (h ▸ R.le_refl 0)
    rw [h, R.neg_zero] at h1
    exact R.le_antisymm h1.2 h1.1
  · intro h; rw [h, R.abs_zero]

-- Archimedean & rational approximation
theorem R.exists_pos_Q_lt {ε : R} (hε : 0 < ε) : ∃ q : Q, 0 < q ∧ R.ofQ q < ε := by
  induction ε using Quotient.ind with | _ x =>
  have hnot : ¬ PreR.le x (PreR.const 0) := (R.lt_iff_le_not_le.mp hε).2
  obtain ⟨δ, hδ, N, hN⟩ := PreR.lt_witness hnot
  refine ⟨δ * Q.inv 2, Q.half_pos hδ, ?_⟩
  apply R.lt_of_not_le
  intro hle
  obtain ⟨N2, hN2⟩ := hle (δ * Q.inv 4) (Q.mul_pos hδ (Q.inv_pos Q.zero_lt_four))
  let n := max N N2
  have h1 : (0 : Q) + δ ≤ x.seq n := hN n (Nat.le_max_left _ _)
  rw [Q.zero_add] at h1
  have h2 : x.seq n ≤ δ * Q.inv 2 + δ * Q.inv 4 := hN2 n (Nat.le_max_right _ _)
  have h3 : δ ≤ δ * Q.inv 2 + δ * Q.inv 4 := Q.le_trans h1 h2
  have h4 : δ * Q.inv 2 + δ * Q.inv 4 < δ := by
    have hq : δ * Q.inv 4 < δ * Q.inv 2 := by
      have h24 : Q.inv 4 < Q.inv 2 := by
        have hlt : (2 : Q) < 4 := ⟨by change (2 : Int) * 1 ≤ 4 * 1; decide, fun h => by
          have := Quotient.exact h; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩
        have hm := Q.mul_lt_mul_of_pos_left hlt (Q.mul_pos (Q.inv_pos Q.zero_lt_two) (Q.inv_pos Q.zero_lt_four))
        have lhs : (Q.inv 2 * Q.inv 4) * 2 = Q.inv 4 := by
          rw [Q.mul_comm (Q.inv 2), Q.mul_assoc, Q.inv_mul_cancel (Ne.symm Q.zero_lt_two.2), Q.mul_one]
        have rhs : (Q.inv 2 * Q.inv 4) * 4 = Q.inv 2 := by
          rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm Q.zero_lt_four.2), Q.mul_one]
        rwa [lhs, rhs] at hm
      exact Q.mul_lt_mul_of_pos_left h24 hδ
    have := Q.add_lt_add_left hq (δ * Q.inv 2)
    rwa [Q.half_add_half] at this
  exact h4.2 (Q.le_antisymm h4.1 h3)

theorem R.exists_Q_approx (x : R) {ε : Q} (hε : 0 < ε) : ∃ q : Q, R.abs (x - R.ofQ q) < R.ofQ ε := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨N, hN⟩ := a.cauchy (ε * Q.inv 2) (Q.half_pos hε)
  refine ⟨a.seq N, ?_⟩
  have hle : R.abs (Quotient.mk PreR.setoid a - R.ofQ (a.seq N)) ≤ R.ofQ (ε * Q.inv 2) := by
    intro δ hδ
    refine ⟨N, fun n hn => ?_⟩
    change Q.abs (a.seq n - a.seq N) ≤ ε * Q.inv 2 + δ
    have h1 := (hN n N hn (Nat.le_refl N)).1
    have h2 := Q.add_le_add_left hδ.1 (ε * Q.inv 2); rw [Q.add_zero] at h2
    exact Q.le_trans h1 h2
  have hlt : R.ofQ (ε * Q.inv 2) < R.ofQ ε := by
    apply R.ofQ_lt.mpr
    have := Q.add_lt_add_left (Q.half_pos hε) (ε * Q.inv 2)
    rwa [Q.add_zero, Q.half_add_half] at this
  exact R.lt_of_le_of_lt hle hlt

theorem R.archimedean (x : R) : ∃ N : Nat, x < R.ofNat N := by
  induction x using Quotient.ind with | _ a =>
  obtain ⟨B, _, hB⟩ := a.bounded
  obtain ⟨N, hN⟩ := Q.archimedean B
  refine ⟨N, ?_⟩
  have hle : Quotient.mk PreR.setoid a ≤ R.ofQ B := fun ε hε => ⟨0, fun n _ => by
    have h1 := Q.le_trans (Q.le_abs_self (a.seq n)) (hB n)
    have h2 := Q.add_le_add_left hε.1 B; rw [Q.add_zero] at h2
    exact Q.le_trans h1 h2⟩
  exact R.lt_of_le_of_lt hle (R.ofQ_lt.mpr hN)

-- Cauchy completeness of R
def IsCauchyR (s : Nat → R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → R.abs (s m - s n) < ε

def TendstoR (s : Nat → R) (L : R) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → R.abs (s n - L) < ε

theorem R.cauchy_complete {s : Nat → R} (hs : IsCauchyR s) : ∃ L : R, TendstoR s L := by
  -- For each k, choose q k : Q with |s k - ofQ (q k)| < ofQ (1 / (k + 1))
  have happrox : ∀ k : Nat, ∃ q : Q, R.abs (s k - R.ofQ q) < R.ofQ (Q.inv (Q.ofNat (k + 1))) :=
    fun k => R.exists_Q_approx (s k) (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos k)))
  let q : Nat → Q := fun k => Classical.choose (happrox k)
  have hq : ∀ k : Nat, R.abs (s k - R.ofQ (q k)) < R.ofQ (Q.inv (Q.ofNat (k + 1))) :=
    fun k => Classical.choose_spec (happrox k)
  have hq_cauchy : IsCauchyQ q := fun ε hε => by
    have h3 : (0 : Q) < ε * Q.inv 3 := Q.mul_pos hε (Q.inv_pos Q.zero_lt_three)
    obtain ⟨N1, hN1⟩ := hs (R.ofQ (ε * Q.inv 3)) (R.ofQ_lt.mpr h3)
    obtain ⟨K, hKpos, hK⟩ := Q.exists_inv_nat_lt h3
    refine ⟨max N1 K, fun m n hm hn => ?_⟩
    have hm1 : N1 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm
    have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
    have hK_le : ∀ j : Nat, K ≤ j → Q.inv (Q.ofNat (j + 1)) < ε * Q.inv 3 := fun j hj => by
      have hj1 : Q.ofNat K ≤ Q.ofNat (j + 1) := by
        change (K : Int) * 1 ≤ ((j + 1 : Nat) : Int) * 1; omega
      have hinv : Q.inv (Q.ofNat (j + 1)) ≤ Q.inv (Q.ofNat K) := by
        have h1 := Q.mul_le_mul_of_nonneg_left hj1
          (Q.mul_pos (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos j))) (Q.inv_pos (Q.ofNat_pos hKpos))).1
        have lhs : (Q.inv (Q.ofNat (j + 1)) * Q.inv (Q.ofNat K)) * Q.ofNat K = Q.inv (Q.ofNat (j + 1)) := by
          rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm (Q.ofNat_pos hKpos).2), Q.mul_one]
        have rhs : (Q.inv (Q.ofNat (j + 1)) * Q.inv (Q.ofNat K)) * Q.ofNat (j + 1) = Q.inv (Q.ofNat K) := by
          rw [Q.mul_comm (Q.inv (Q.ofNat (j + 1))), Q.mul_assoc,
              Q.inv_mul_cancel (Ne.symm (Q.ofNat_pos (Nat.succ_pos j)).2), Q.mul_one]
        rwa [lhs, rhs] at h1
      exact Q.lt_of_le_of_lt hinv hK
    have hm2 := R.lt_trans (hq m) (R.ofQ_lt.mpr (hK_le m (Nat.le_trans (Nat.le_max_right _ _) hm)))
    have hn2 := R.lt_trans (hq n) (R.ofQ_lt.mpr (hK_le n (Nat.le_trans (Nat.le_max_right _ _) hn)))
    have hmn := hN1 m n hm1 hn1
    apply R.ofQ_lt.mp
    rw [R.ofQ_abs, Q.sub_eq_add_neg, R.ofQ_add, R.ofQ_neg, ← R.sub_eq_add_neg]
    have hsplit : R.ofQ (q m) - R.ofQ (q n) =
        (R.ofQ (q m) - s m) + ((s m - s n) + (s n - R.ofQ (q n))) := by
      calc R.ofQ (q m) - R.ofQ (q n)
          = (R.ofQ (q m) - s m) + (s m - R.ofQ (q n)) := by
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
                ← R.add_assoc (-s m), R.add_comm (-s m) (s m), R.add_neg_cancel, R.zero_add]
        _ = (R.ofQ (q m) - s m) + ((s m - s n) + (s n - R.ofQ (q n))) := by
            congr 1
            rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
                ← R.add_assoc (-s n), R.add_comm (-s n) (s n), R.add_neg_cancel, R.zero_add]
    rw [hsplit]
    have htri := R.le_trans (R.abs_add (R.ofQ (q m) - s m) ((s m - s n) + (s n - R.ofQ (q n))))
      (R.add_le_add_left (R.abs_add (s m - s n) (s n - R.ofQ (q n))) (R.abs (R.ofQ (q m) - s m)))
    have hsum3 : R.ofQ (ε * Q.inv 3) + (R.ofQ (ε * Q.inv 3) + R.ofQ (ε * Q.inv 3)) = R.ofQ ε := by
      rw [← R.ofQ_add, ← R.ofQ_add, ← Q.add_assoc]
      congr 1
      have h1 : (1 : Q) + 1 + 1 = 3 := Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide)
      calc ε * Q.inv 3 + ε * Q.inv 3 + ε * Q.inv 3
          = ε * ((1 + 1 + 1) * Q.inv 3) := by
            rw [Q.right_distrib, Q.right_distrib, Q.left_distrib, Q.left_distrib, Q.one_mul]
        _ = ε * (3 * Q.inv 3) := by rw [h1]
        _ = ε * 1 := by rw [Q.mul_inv_cancel (Ne.symm Q.zero_lt_three.2)]
        _ = ε := Q.mul_one ε
    rw [R.abs_sub_comm (R.ofQ (q m)) (s m)] at htri
    have hlt := R.add_lt_add hm2 (R.add_lt_add hmn hn2)
    rw [hsum3] at hlt
    exact R.lt_of_le_of_lt htri hlt
  let L : R := Quotient.mk PreR.setoid ⟨q, hq_cauchy⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := R.exists_pos_Q_lt hε
  have hδ2 : 0 < δ * Q.inv 2 := Q.half_pos hδ_pos
  have hδ4 : 0 < δ * Q.inv 4 := Q.mul_pos hδ_pos (Q.inv_pos Q.zero_lt_four)
  obtain ⟨N1, hN1⟩ := hq_cauchy _ hδ4
  obtain ⟨K, hKpos, hK⟩ := Q.exists_inv_nat_lt hδ2
  refine ⟨max N1 K, fun n hn => ?_⟩
  have h1 : R.abs (s n - R.ofQ (q n)) < R.ofQ (δ * Q.inv 2) := by
    have hj1 : Q.ofNat K ≤ Q.ofNat (n + 1) := by
      have : K ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
      change (K : Int) * 1 ≤ ((n + 1 : Nat) : Int) * 1; omega
    have hinv : Q.inv (Q.ofNat (n + 1)) ≤ Q.inv (Q.ofNat K) := by
      have hm := Q.mul_le_mul_of_nonneg_left hj1
        (Q.mul_pos (Q.inv_pos (Q.ofNat_pos (Nat.succ_pos n))) (Q.inv_pos (Q.ofNat_pos hKpos))).1
      have lhs : (Q.inv (Q.ofNat (n + 1)) * Q.inv (Q.ofNat K)) * Q.ofNat K = Q.inv (Q.ofNat (n + 1)) := by
        rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm (Q.ofNat_pos hKpos).2), Q.mul_one]
      have rhs : (Q.inv (Q.ofNat (n + 1)) * Q.inv (Q.ofNat K)) * Q.ofNat (n + 1) = Q.inv (Q.ofNat K) := by
        rw [Q.mul_comm (Q.inv (Q.ofNat (n + 1))), Q.mul_assoc,
            Q.inv_mul_cancel (Ne.symm (Q.ofNat_pos (Nat.succ_pos n)).2), Q.mul_one]
      rwa [lhs, rhs] at hm
    exact R.lt_trans (hq n) (R.ofQ_lt.mpr (Q.lt_of_le_of_lt hinv hK))
  have h2 : R.abs (R.ofQ (q n) - L) ≤ R.ofQ (δ * Q.inv 2) := by
    intro γ hγ
    refine ⟨N1, fun m hm => ?_⟩
    change Q.abs (q n - q m) ≤ δ * Q.inv 2 + γ
    have hnm := (hN1 n m (Nat.le_trans (Nat.le_max_left _ _) hn) hm).1
    have h42 : δ * Q.inv 4 ≤ δ * Q.inv 2 := by
      have h24 : Q.inv 4 ≤ Q.inv 2 := by
        have hle24 : (2 : Q) ≤ 4 := by change (2 : Int) * 1 ≤ 4 * 1; decide
        have hm := Q.mul_le_mul_of_nonneg_left hle24
          (Q.mul_pos (Q.inv_pos Q.zero_lt_two) (Q.inv_pos Q.zero_lt_four)).1
        have lhs : (Q.inv 2 * Q.inv 4) * 2 = Q.inv 4 := by
          rw [Q.mul_comm (Q.inv 2), Q.mul_assoc, Q.inv_mul_cancel (Ne.symm Q.zero_lt_two.2), Q.mul_one]
        have rhs : (Q.inv 2 * Q.inv 4) * 4 = Q.inv 2 := by
          rw [Q.mul_assoc, Q.inv_mul_cancel (Ne.symm Q.zero_lt_four.2), Q.mul_one]
        rwa [lhs, rhs] at hm
      exact Q.mul_le_mul_of_nonneg_left h24 hδ_pos.1
    have hg : δ * Q.inv 2 ≤ δ * Q.inv 2 + γ := by
      have := Q.add_le_add_left hγ.1 (δ * Q.inv 2); rwa [Q.add_zero] at this
    exact Q.le_trans hnm (Q.le_trans h42 hg)
  have hsplit : s n - L = (s n - R.ofQ (q n)) + (R.ofQ (q n) - L) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-R.ofQ (q n)), R.add_comm (-R.ofQ (q n)), R.add_neg_cancel, R.zero_add]
  rw [hsplit]
  have hsum : R.ofQ (δ * Q.inv 2) + R.ofQ (δ * Q.inv 2) = R.ofQ δ := by
    rw [← R.ofQ_add, Q.half_add_half]
  have hlt := R.lt_of_le_of_lt (R.abs_add _ _) (R.lt_of_lt_of_le (R.add_lt_add_right h1 _) (R.add_le_add_left h2 _))
  rw [hsum] at hlt
  exact R.lt_trans hlt hδ_lt

-- Limit uniqueness & order preservation
theorem R.tendsto_unique {s : Nat → R} {L1 L2 : R} (h1 : TendstoR s L1) (h2 : TendstoR s L2) :
    L1 = L2 := by
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < R.abs (L1 - L2) := by
    refine ⟨R.abs_nonneg _, fun h0 => hne ?_⟩
    have hsub := R.abs_eq_zero.mp h0.symm
    have := congrArg (· + L2) hsub
    simpa only [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-L2) L2, R.add_neg_cancel,
                R.add_zero, R.zero_add] using this
  obtain ⟨N1, hN1⟩ := h1 (R.abs (L1 - L2) * R.inv 2) (R.half_pos hpos)
  obtain ⟨N2, hN2⟩ := h2 (R.abs (L1 - L2) * R.inv 2) (R.half_pos hpos)
  let n := max N1 N2
  have hlt1 := hN1 n (Nat.le_max_left _ _)
  have hlt2 := hN2 n (Nat.le_max_right _ _)
  have hsplit : L1 - L2 = (L1 - s n) + (s n - L2) := by
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-s n), R.add_comm (-s n), R.add_neg_cancel, R.zero_add]
  have hlt : R.abs (L1 - L2) < R.abs (L1 - L2) := by
    have htri := R.abs_add (L1 - s n) (s n - L2)
    rw [← hsplit, R.abs_sub_comm L1 (s n)] at htri
    have hsum := R.add_lt_add hlt1 hlt2
    rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt htri hsum
  exact hlt.2 rfl

theorem R.tendsto_le_of_le {s : Nat → R} {L B : R} (hs : TendstoR s L)
    (hB : ∀ n, s n ≤ B) : L ≤ B := by
  apply Classical.byContradiction
  intro hnot
  have hlt : B < L := R.lt_of_not_le hnot
  have hpos : 0 < L - B := by
    have := R.add_lt_add_right hlt (-B); rwa [R.add_neg_cancel] at this
  obtain ⟨N, hN⟩ := hs (L - B) hpos
  have h1 := (R.abs_lt.mp (hN N (Nat.le_refl N))).1
  -- -(L - B) < s N - L, i.e., B - L < s N - L => B < s N
  have h2 : B < s N := by
    have t := R.add_lt_add_right h1 L
    have lhs : -(L - B) + L = B := by
      rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-L) B, R.add_assoc,
          R.add_comm (-L) L, R.add_neg_cancel, R.add_zero]
    have rhs : (s N - L) + L = s N := by
      rw [R.sub_eq_add_neg, R.add_assoc, R.add_comm (-L) L, R.add_neg_cancel, R.add_zero]
    rwa [lhs, rhs] at t
  exact R.not_lt_of_ge (hB N) h2

theorem R.le_tendsto_of_le {s : Nat → R} {L B : R} (hs : TendstoR s L)
    (hB : ∀ n, B ≤ s n) : B ≤ L := by
  have hs' : TendstoR (fun n => -s n) (-L) := fun ε hε => by
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun n hn => ?_⟩
    have : (-s n) - (-L) = -(s n - L) := by rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add]
    rw [this, R.abs_neg]; exact hN n hn
  have := R.tendsto_le_of_le hs' (fun n => R.neg_le_neg (hB n))
  have h2 := R.neg_le_neg this
  rwa [R.neg_neg, R.neg_neg] at h2

-- Monotone Convergence Theorem on R
theorem R.monotone_converge {a : Nat → R} (hmono : ∀ n, a n ≤ a (n + 1))
    {B : R} (hB : ∀ n, a n ≤ B) : ∃ L : R, TendstoR a L ∧ (∀ n, a n ≤ L) ∧ L ≤ B := by
  have hmono_le : ∀ m n, m ≤ n → a m ≤ a n := by
    intro m n hmn
    induction hmn with
    | refl => exact R.le_refl _
    | step _ ih => exact R.le_trans ih (hmono _)
  have hcauchy : IsCauchyR a := fun ε hε => by
    apply Classical.byContradiction
    intro hno
    -- If not Cauchy, ∀ N, ∃ m n ≥ N, a n - a m ≥ ε (without loss of generality m ≤ n)
    have hstep : ∀ N : Nat, ∃ k : Nat, N ≤ k ∧ a N + ε ≤ a k := fun N => by
      have hex : ∃ m n : Nat, N ≤ m ∧ N ≤ n ∧ ¬ (R.abs (a m - a n) < ε) := by
        apply Classical.byContradiction
        intro hno2
        apply hno
        refine ⟨N, fun m n hm hn => Classical.byContradiction fun hlt => hno2 ⟨m, n, hm, hn, hlt⟩⟩
      obtain ⟨m, n, hm, hn, hge⟩ := hex
      have hge' : ε ≤ R.abs (a m - a n) := by
        rcases R.le_total ε (R.abs (a m - a n)) with h1 | h2
        · exact h1
        · by_cases heq : R.abs (a m - a n) = ε
          · rw [heq]; exact R.le_refl ε
          · exact absurd ⟨h2, heq⟩ hge
      by_cases hmn : m ≤ n
      · refine ⟨n, hn, ?_⟩
        have hnonneg : 0 ≤ a n - a m := by
          have := R.add_le_add_right (hmono_le m n hmn) (-a m); rwa [R.add_neg_cancel] at this
        rw [R.abs_sub_comm, R.abs_of_nonneg hnonneg] at hge'
        have h1 := R.add_le_add_left hge' (a m)
        rw [R.add_comm (a m) (a n - a m), R.sub_eq_add_neg, R.add_assoc,
            R.add_comm (-a m) (a m), R.add_neg_cancel, R.add_zero] at h1
        exact R.le_trans (R.add_le_add_right (hmono_le N m hm) ε) h1
      · refine ⟨m, hm, ?_⟩
        have hnm : n ≤ m := by omega
        have hnonneg : 0 ≤ a m - a n := by
          have := R.add_le_add_right (hmono_le n m hnm) (-a n); rwa [R.add_neg_cancel] at this
        rw [R.abs_of_nonneg hnonneg] at hge'
        have h1 := R.add_le_add_left hge' (a n)
        rw [R.add_comm (a n) (a m - a n), R.sub_eq_add_neg, R.add_assoc,
            R.add_comm (-a n) (a n), R.add_neg_cancel, R.add_zero] at h1
        exact R.le_trans (R.add_le_add_right (hmono_le N n hn) ε) h1
    let idx : Nat → Nat := Nat.rec 0 (fun _ prev => Classical.choose (hstep prev))
    have hidx : ∀ k : Nat, a (idx 0) + R.ofNat k * ε ≤ a (idx k) := by
      intro k
      induction k with
      | zero =>
        change a (idx 0) + 0 * ε ≤ a (idx 0)
        rw [R.zero_mul, R.add_zero]; exact R.le_refl _
      | succ k ih =>
        have hsp : a (idx k) + ε ≤ a (idx (k + 1)) := (Classical.choose_spec (hstep (idx k))).2
        have hofNat : R.ofNat (k + 1) = R.ofNat k + 1 := by
          change R.ofQ (Q.ofNat (k + 1)) = R.ofQ (Q.ofNat k) + R.ofQ (Q.ofNat 1)
          rw [← R.ofQ_add, Q.ofNat_add]
        rw [hofNat, R.right_distrib, R.one_mul, ← R.add_assoc]
        exact R.le_trans (R.add_le_add_right ih ε) hsp
    -- Now contradict upper bound B via Archimedean property
    obtain ⟨K, hK⟩ := R.archimedean ((B - a (idx 0)) * R.inv ε)
    have hmul := R.mul_lt_mul_of_pos_left hK hε
    rw [R.mul_comm ε, R.mul_assoc, R.inv_mul_cancel (Ne.symm hε.2), R.mul_one, R.mul_comm ε] at hmul
    have hlt : B < a (idx 0) + R.ofNat K * ε := by
      have := R.add_lt_add_left hmul (a (idx 0))
      rwa [R.sub_eq_add_neg, R.add_comm (a (idx 0)) (B + -a (idx 0)), R.add_assoc,
           R.add_comm (-a (idx 0)), R.add_neg_cancel, R.add_zero] at this
    exact R.not_lt_of_ge (R.le_trans (hidx K) (hB (idx K))) hlt
  obtain ⟨L, hL⟩ := R.cauchy_complete hcauchy
  refine ⟨L, hL, fun n => ?_, R.tendsto_le_of_le hL hB⟩
  -- For any n, a n ≤ L because shifted sequence m ↦ a (m + n) is ≥ a n and converges to L
  have hshift : TendstoR (fun m => a (m + n)) L := fun ε hε => by
    obtain ⟨N, hN⟩ := hL ε hε
    exact ⟨N, fun m hm => hN (m + n) (Nat.le_trans hm (Nat.le_add_right m n))⟩
  exact R.le_tendsto_of_le hshift (fun m => hmono_le n (m + n) (Nat.le_add_left n m))

/-! ## Section 3: Absolute Summability and Infinite Series on `R` -/

def partialSum (a : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => partialSum a n + a n

theorem partialSum_add (a b : Nat → R) (N : Nat) :
    partialSum (fun n => a n + b n) N = partialSum a N + partialSum b N := by
  induction N with
  | zero => simp only [partialSum, R.add_zero]
  | succ n ih =>
    simp only [partialSum, ih]
    rw [R.add_assoc, ← R.add_assoc (partialSum b n), R.add_comm (partialSum b n) (a n),
        R.add_assoc (a n), ← R.add_assoc]

theorem partialSum_smul (c : R) (a : Nat → R) (N : Nat) :
    partialSum (fun n => c * a n) N = c * partialSum a N := by
  induction N with
  | zero => simp only [partialSum, R.mul_zero]
  | succ n ih => simp only [partialSum, ih, R.left_distrib]

theorem partialSum_neg (a : Nat → R) (N : Nat) :
    partialSum (fun n => -a n) N = -partialSum a N := by
  induction N with
  | zero => simp only [partialSum, R.neg_zero]
  | succ n ih => simp only [partialSum, ih, R.neg_add]

theorem partialSum_zero (N : Nat) : partialSum (fun _ => (0 : R)) N = 0 := by
  induction N with
  | zero => rfl
  | succ n ih => simp only [partialSum, ih, R.add_zero]

theorem partialSum_le_of_le {a b : Nat → R} (h : ∀ n, a n ≤ b n) (N : Nat) :
    partialSum a N ≤ partialSum b N := by
  induction N with
  | zero => exact R.le_refl 0
  | succ n ih => exact R.add_le_add ih (h n)

theorem partialSum_nonneg {a : Nat → R} (h : ∀ n, 0 ≤ a n) (N : Nat) : 0 ≤ partialSum a N := by
  rw [← partialSum_zero N]; exact partialSum_le_of_le h N

theorem partialSum_mono_of_nonneg {a : Nat → R} (h : ∀ n, 0 ≤ a n) (n : Nat) :
    partialSum a n ≤ partialSum a (n + 1) := by
  simp only [partialSum]
  have := R.add_le_add_left (h n) (partialSum a n); rwa [R.add_zero] at this

theorem partialSum_mono_le {a : Nat → R} (h : ∀ n, 0 ≤ a n) {m n : Nat} (hmn : m ≤ n) :
    partialSum a m ≤ partialSum a n := by
  induction hmn with
  | refl => exact R.le_refl _
  | step _ ih => exact R.le_trans ih (partialSum_mono_of_nonneg h _)

theorem partialSum_sub_abs_le (a : Nat → R) {m n : Nat} (hmn : m ≤ n) :
    R.abs (partialSum a n - partialSum a m) ≤
      partialSum (fun k => R.abs (a k)) n - partialSum (fun k => R.abs (a k)) m := by
  induction hmn with
  | refl => rw [R.sub_self, R.sub_self, R.abs_zero]; exact R.le_refl 0
  | @step k _ ih =>
    simp only [partialSum]
    have hsplit : (partialSum a k + a k) - partialSum a m = (partialSum a k - partialSum a m) + a k := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (a k) (-partialSum a m), ← R.add_assoc]
    have hsplit2 : (partialSum (fun i => R.abs (a i)) k + R.abs (a k)) - partialSum (fun i => R.abs (a i)) m =
        (partialSum (fun i => R.abs (a i)) k - partialSum (fun i => R.abs (a i)) m) + R.abs (a k) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc, R.add_comm (R.abs (a k)), ← R.add_assoc]
    rw [hsplit, hsplit2]
    exact R.le_trans (R.abs_add _ _) (R.add_le_add_right ih (R.abs (a k)))

theorem partialSum_single (k : Nat) (v : R) (N : Nat) :
    partialSum (fun n => if n = k then v else 0) N = if k < N then v else 0 := by
  induction N with
  | zero => simp only [partialSum, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
    simp only [partialSum, ih]
    by_cases hkn : k < n
    · have hne : n ≠ k := by omega
      have hkn1 : k < n + 1 := by omega
      simp only [hkn, hne, hkn1, ↓reduceIte, R.add_zero]
    · by_cases heq : n = k
      · subst heq
        have hlt1 : n < n + 1 := Nat.lt_succ_self n
        simp only [Nat.lt_irrefl, hlt1, ↓reduceIte, R.zero_add]
      · have hkn1 : ¬ (k < n + 1) := by omega
        simp only [hkn, heq, hkn1, ↓reduceIte, R.add_zero]

theorem partialSum_shift (a : Nat → R) (N : Nat) :
    partialSum a (N + 1) = a 0 + partialSum (fun n => a (n + 1)) N := by
  induction N with
  | zero => simp only [partialSum, R.zero_add, R.add_zero]
  | succ n ih =>
    change partialSum a (n + 1) + a (n + 1) = a 0 + (partialSum (fun k => a (k + 1)) n + a (n + 1))
    rw [ih, R.add_assoc]

theorem partialSum_fin_const {a : Nat → R} {K : Nat} (hzero : ∀ n, K ≤ n → a n = 0)
    {N : Nat} (hN : K ≤ N) : partialSum a N = partialSum a K := by
  induction hN with
  | refl => rfl
  | @step m hm ih => simp only [partialSum, ih, hzero m hm, R.add_zero]

def NonnegSummable (a : Nat → R) : Prop :=
  (∀ n, 0 ≤ a n) ∧ ∃ B : R, ∀ N : Nat, partialSum a N ≤ B

def AbsSummable (a : Nat → R) : Prop :=
  NonnegSummable (fun n => R.abs (a n))

theorem NonnegSummable.absSummable {a : Nat → R} (h : NonnegSummable a) : AbsSummable a := by
  refine ⟨fun n => R.abs_nonneg (a n), ?_⟩
  obtain ⟨hnn, B, hB⟩ := h
  refine ⟨B, fun N => ?_⟩
  have heq : (fun n => R.abs (a n)) = a := funext fun n => R.abs_of_nonneg (hnn n)
  rw [heq]; exact hB N

theorem NonnegSummable.of_le {a b : Nat → R} (ha : ∀ n, 0 ≤ a n) (hle : ∀ n, a n ≤ b n)
    (hb : NonnegSummable b) : NonnegSummable a := by
  obtain ⟨_, B, hB⟩ := hb
  exact ⟨ha, B, fun N => R.le_trans (partialSum_le_of_le hle N) (hB N)⟩

theorem NonnegSummable.add {a b : Nat → R} (ha : NonnegSummable a) (hb : NonnegSummable b) :
    NonnegSummable (fun n => a n + b n) := by
  obtain ⟨hann, Ba, hBa⟩ := ha
  obtain ⟨hbnn, Bb, hBb⟩ := hb
  refine ⟨fun n => by have := R.add_le_add (hann n) (hbnn n); rwa [R.add_zero] at this, Ba + Bb, fun N => ?_⟩
  rw [partialSum_add]; exact R.add_le_add (hBa N) (hBb N)

theorem NonnegSummable.smul {c : R} (hc : 0 ≤ c) {a : Nat → R} (ha : NonnegSummable a) :
    NonnegSummable (fun n => c * a n) := by
  obtain ⟨hann, B, hB⟩ := ha
  refine ⟨fun n => R.mul_nonneg hc (hann n), c * B, fun N => ?_⟩
  rw [partialSum_smul]; exact R.mul_le_mul_of_nonneg_left (hB N) hc

theorem AbsSummable.add {a b : Nat → R} (ha : AbsSummable a) (hb : AbsSummable b) :
    AbsSummable (fun n => a n + b n) :=
  NonnegSummable.of_le (fun _ => R.abs_nonneg _) (fun n => R.abs_add (a n) (b n))
    (NonnegSummable.add ha hb)

theorem AbsSummable.smul (c : R) {a : Nat → R} (ha : AbsSummable a) :
    AbsSummable (fun n => c * a n) := by
  have heq : (fun n => R.abs (c * a n)) = (fun n => R.abs c * R.abs (a n)) :=
    funext fun n => R.abs_mul c (a n)
  unfold AbsSummable; rw [heq]
  exact NonnegSummable.smul (R.abs_nonneg c) ha

theorem AbsSummable.neg {a : Nat → R} (ha : AbsSummable a) : AbsSummable (fun n => -a n) := by
  have heq : (fun n => R.abs (-a n)) = (fun n => R.abs (a n)) := funext fun n => R.abs_neg (a n)
  unfold AbsSummable; rw [heq]; exact ha

theorem NonnegSummable.of_fin_support {a : Nat → R} (ha : ∀ n, 0 ≤ a n) {K : Nat}
    (hzero : ∀ n, K ≤ n → a n = 0) : NonnegSummable a := by
  refine ⟨ha, partialSum a K, fun N => ?_⟩
  by_cases h : N ≤ K
  · exact partialSum_mono_le ha h
  · rw [partialSum_fin_const hzero (by omega)]; exact R.le_refl _

theorem AbsSummable.cauchy {a : Nat → R} (ha : AbsSummable a) : IsCauchyR (partialSum a) := by
  obtain ⟨hnn, B, hB⟩ := ha
  obtain ⟨L, hL, _, _⟩ := R.monotone_converge (partialSum_mono_of_nonneg hnn) hB
  intro ε hε
  obtain ⟨N, hN⟩ := hL (ε * R.inv 2) (R.half_pos hε)
  refine ⟨N, fun m n hm hn => ?_⟩
  have habs_diff : R.abs (partialSum (fun k => R.abs (a k)) n - partialSum (fun k => R.abs (a k)) m) < ε := by
    have hsplit : partialSum (fun k => R.abs (a k)) n - partialSum (fun k => R.abs (a k)) m =
        (partialSum (fun k => R.abs (a k)) n - L) + (L - partialSum (fun k => R.abs (a k)) m) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
          ← R.add_assoc (-L), R.add_comm (-L) L, R.add_neg_cancel, R.zero_add]
    rw [hsplit]
    have htri := R.abs_add (partialSum (fun k => R.abs (a k)) n - L) (L - partialSum (fun k => R.abs (a k)) m)
    rw [R.abs_sub_comm L] at htri
    have hsum := R.add_lt_add (hN n hn) (hN m hm)
    rw [R.half_add_half] at hsum
    exact R.lt_of_le_of_lt htri hsum
  by_cases hmn : m ≤ n
  · rw [R.abs_sub_comm]
    have h1 := partialSum_sub_abs_le a hmn
    have h2 : 0 ≤ partialSum (fun k => R.abs (a k)) n - partialSum (fun k => R.abs (a k)) m := by
      have := R.add_le_add_right (partialSum_mono_le hnn hmn) (-partialSum (fun k => R.abs (a k)) m)
      rwa [R.add_neg_cancel] at this
    rw [R.abs_of_nonneg h2] at habs_diff
    exact R.lt_of_le_of_lt h1 habs_diff
  · have hnm : n ≤ m := by omega
    have h1 := partialSum_sub_abs_le a hnm
    have h2 : 0 ≤ partialSum (fun k => R.abs (a k)) m - partialSum (fun k => R.abs (a k)) n := by
      have := R.add_le_add_right (partialSum_mono_le hnn hnm) (-partialSum (fun k => R.abs (a k)) n)
      rwa [R.add_neg_cancel] at this
    rw [R.abs_sub_comm, R.abs_of_nonneg h2] at habs_diff
    exact R.lt_of_le_of_lt h1 habs_diff

noncomputable def tsum (a : Nat → R) : R :=
  letI : Decidable (∃ L : R, TendstoR (partialSum a) L) := Classical.propDecidable _
  if h : ∃ L : R, TendstoR (partialSum a) L then Classical.choose h else 0

theorem tsum_eq_of_tendsto {a : Nat → R} {L : R} (h : TendstoR (partialSum a) L) : tsum a = L := by
  unfold tsum
  have hex : ∃ L' : R, TendstoR (partialSum a) L' := ⟨L, h⟩
  simp only [hex, ↓reduceDIte]
  exact R.tendsto_unique (Classical.choose_spec hex) h

theorem AbsSummable.tendsto_tsum {a : Nat → R} (ha : AbsSummable a) :
    TendstoR (partialSum a) (tsum a) := by
  obtain ⟨L, hL⟩ := R.cauchy_complete ha.cauchy
  rwa [tsum_eq_of_tendsto hL]

theorem tendsto_add {s t : Nat → R} {Ls Lt : R} (hs : TendstoR s Ls) (ht : TendstoR t Lt) :
    TendstoR (fun n => s n + t n) (Ls + Lt) := fun ε hε => by
  obtain ⟨N1, hN1⟩ := hs (ε * R.inv 2) (R.half_pos hε)
  obtain ⟨N2, hN2⟩ := ht (ε * R.inv 2) (R.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hre : (s n + t n) - (Ls + Lt) = (s n - Ls) + (t n - Lt) := by
    rw [R.sub_eq_add_neg, R.neg_add, R.sub_eq_add_neg, R.sub_eq_add_neg,
        R.add_assoc, ← R.add_assoc (t n), R.add_comm (t n) (-Ls), R.add_assoc (-Ls), ← R.add_assoc]
  rw [hre]
  have hsum := R.add_lt_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                            (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [R.half_add_half] at hsum
  exact R.lt_of_le_of_lt (R.abs_add _ _) hsum

theorem tendsto_smul (c : R) {s : Nat → R} {L : R} (hs : TendstoR s L) :
    TendstoR (fun n => c * s n) (c * L) := fun ε hε => by
  by_cases hc : c = 0
  · refine ⟨0, fun n _ => ?_⟩
    dsimp only; rw [hc, R.zero_mul, R.zero_mul, R.sub_self, R.abs_zero]; exact hε
  · have hcpos : 0 < R.abs c := ⟨R.abs_nonneg c, fun h0 => hc (R.abs_eq_zero.mp h0.symm)⟩
    obtain ⟨N, hN⟩ := hs (ε * R.inv (R.abs c)) (R.mul_pos hε (R.inv_pos hcpos))
    refine ⟨N, fun n hn => ?_⟩
    have hre : c * s n - c * L = c * (s n - L) := by
      rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.left_distrib, R.mul_neg]
    rw [hre, R.abs_mul]
    have hlt := R.mul_lt_mul_of_pos_left (hN n hn) hcpos
    rw [R.mul_comm (R.abs c) (ε * R.inv (R.abs c)), R.mul_assoc,
        R.inv_mul_cancel (Ne.symm hcpos.2), R.mul_one] at hlt
    exact hlt

theorem tsum_add {a b : Nat → R} (ha : AbsSummable a) (hb : AbsSummable b) :
    tsum (fun n => a n + b n) = tsum a + tsum b := by
  apply tsum_eq_of_tendsto
  have heq : partialSum (fun n => a n + b n) = fun N => partialSum a N + partialSum b N :=
    funext (partialSum_add a b)
  rw [heq]
  exact tendsto_add ha.tendsto_tsum hb.tendsto_tsum

theorem tsum_smul (c : R) {a : Nat → R} (ha : AbsSummable a) :
    tsum (fun n => c * a n) = c * tsum a := by
  apply tsum_eq_of_tendsto
  have heq : partialSum (fun n => c * a n) = fun N => c * partialSum a N :=
    funext (partialSum_smul c a)
  rw [heq]
  exact tendsto_smul c ha.tendsto_tsum

theorem tsum_neg {a : Nat → R} (ha : AbsSummable a) : tsum (fun n => -a n) = -tsum a := by
  have heq : (fun n => -a n) = fun n => (-1 : R) * a n :=
    funext fun n => by rw [R.neg_mul, R.one_mul]
  rw [heq, tsum_smul (-1) ha, R.neg_mul, R.one_mul]

theorem tsum_sub {a b : Nat → R} (ha : AbsSummable a) (hb : AbsSummable b) :
    tsum (fun n => a n - b n) = tsum a - tsum b := by
  have heq : (fun n => a n - b n) = fun n => a n + (-b n) := funext fun _ => R.sub_eq_add_neg _ _
  rw [heq, tsum_add ha hb.neg, tsum_neg hb, ← R.sub_eq_add_neg]

theorem tsum_zero : tsum (fun _ => (0 : R)) = 0 :=
  tsum_eq_of_tendsto fun ε hε => ⟨0, fun n _ => by rw [partialSum_zero, R.sub_self, R.abs_zero]; exact hε⟩

theorem tsum_single (k : Nat) (v : R) : tsum (fun n => if n = k then v else 0) = v :=
  tsum_eq_of_tendsto fun ε hε => ⟨k + 1, fun n hn => by
    rw [partialSum_single]
    have hlt : k < n := by omega
    simp only [hlt, ↓reduceIte, R.sub_self, R.abs_zero]
    exact hε⟩

theorem tsum_fin_support {a : Nat → R} {K : Nat} (hzero : ∀ n, K ≤ n → a n = 0) :
    tsum a = partialSum a K :=
  tsum_eq_of_tendsto fun ε hε => ⟨K, fun n hn => by
    rw [partialSum_fin_const hzero hn, R.sub_self, R.abs_zero]; exact hε⟩

theorem tsum_shift {a : Nat → R} (ha : AbsSummable a) :
    tsum a = a 0 + tsum (fun n => a (n + 1)) := by
  have ht := ha.tendsto_tsum
  have hshift : TendstoR (fun N => partialSum a (N + 1)) (tsum a) := fun ε hε => by
    obtain ⟨M, hM⟩ := ht ε hε
    exact ⟨M, fun n hn => hM (n + 1) (Nat.le_trans hn (Nat.le_succ n))⟩
  have hsub : TendstoR (fun N => partialSum (fun n => a (n + 1)) N) (tsum a - a 0) := fun ε hε => by
    obtain ⟨M, hM⟩ := hshift ε hε
    refine ⟨M, fun n hn => ?_⟩
    have heq : partialSum (fun k => a (k + 1)) n - (tsum a - a 0) = partialSum a (n + 1) - tsum a := by
      rw [partialSum_shift, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg,
          R.sub_eq_add_neg, R.add_comm (a 0) (partialSum _ n), R.add_assoc,
          R.add_comm (-tsum a) (a 0), ← R.add_assoc (partialSum _ n)]
    rw [heq]; exact hM n hn
  rw [tsum_eq_of_tendsto hsub, R.sub_eq_add_neg, R.add_comm (tsum a), ← R.add_assoc,
      R.add_neg_cancel, R.zero_add]

theorem NonnegSummable.partialSum_le_tsum {a : Nat → R} (ha : NonnegSummable a) (N : Nat) :
    partialSum a N ≤ tsum a := by
  obtain ⟨hnn, B, hB⟩ := ha
  obtain ⟨L, hL, hle, _⟩ := R.monotone_converge (partialSum_mono_of_nonneg hnn) hB
  rw [tsum_eq_of_tendsto hL]; exact hle N

theorem NonnegSummable.term_le_tsum {a : Nat → R} (ha : NonnegSummable a) (k : Nat) :
    a k ≤ tsum a := by
  have h1 : a k ≤ partialSum a (k + 1) := by
    simp only [partialSum]
    have := R.add_le_add_right (partialSum_nonneg ha.1 k) (a k)
    rwa [R.zero_add] at this
  exact R.le_trans h1 (ha.partialSum_le_tsum (k + 1))

theorem NonnegSummable.tsum_nonneg {a : Nat → R} (ha : NonnegSummable a) : 0 ≤ tsum a :=
  R.le_trans (R.le_refl 0) (ha.partialSum_le_tsum 0)

theorem NonnegSummable.tsum_le {a : Nat → R} (ha : NonnegSummable a) {B : R}
    (hB : ∀ N, partialSum a N ≤ B) : tsum a ≤ B :=
  R.tendsto_le_of_le ha.absSummable.tendsto_tsum hB

theorem tsum_le_tsum {a b : Nat → R} (ha : AbsSummable a) (hb : AbsSummable b)
    (hle : ∀ n, a n ≤ b n) : tsum a ≤ tsum b := by
  have hsub : TendstoR (fun N => partialSum b N - partialSum a N) (tsum b - tsum a) := by
    have := tendsto_add hb.tendsto_tsum (tendsto_smul (-1) ha.tendsto_tsum)
    have h1 : (fun N => partialSum b N + (-1) * partialSum a N) = fun N => partialSum b N - partialSum a N :=
      funext fun N => by rw [R.neg_mul, R.one_mul, ← R.sub_eq_add_neg]
    have h2 : tsum b + (-1) * tsum a = tsum b - tsum a := by rw [R.neg_mul, R.one_mul, ← R.sub_eq_add_neg]
    rwa [h1, h2] at this
  have hnn : 0 ≤ tsum b - tsum a := R.le_tendsto_of_le hsub fun N => by
    have := R.add_le_add_right (partialSum_le_of_le hle N) (-partialSum a N)
    rwa [R.add_neg_cancel] at this
  have := R.add_le_add_right hnn (tsum a)
  rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-tsum a), R.add_neg_cancel, R.add_zero] at this

theorem NonnegSummable.eq_zero_of_tsum_eq_zero {a : Nat → R} (ha : NonnegSummable a)
    (h0 : tsum a = 0) (k : Nat) : a k = 0 :=
  R.le_antisymm (h0 ▸ ha.term_le_tsum k) (ha.1 k)

/-! ## Section 4: The Real Hilbert Space `Ell2` = ℓ²(ℕ, ℝ) -/

theorem R.two_mul_le_sq_add_sq (a b : R) : 2 * (a * b) ≤ a * a + b * b := by
  have hsq : 0 ≤ (a - b) * (a - b) := R.sq_nonneg (a - b)
  have hexp : (a - b) * (a - b) = (a * a + b * b) - 2 * (a * b) := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofQ 2 = R.ofQ 1 + R.ofQ 1
      rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide))
    calc (a - b) * (a - b)
        = (a * a + -(a * b)) + (-(a * b) + b * b) := by
          rw [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.left_distrib,
              R.neg_mul, R.mul_neg, R.mul_neg, R.neg_mul, R.neg_neg, R.mul_comm b a]
      _ = (a * a + b * b) + (-(a * b) + -(a * b)) := by
          rw [R.add_assoc (a * a), ← R.add_assoc (-(a * b)) (-(a * b)) (b * b),
              R.add_comm (-(a * b) + -(a * b)) (b * b), ← R.add_assoc]
      _ = (a * a + b * b) - 2 * (a * b) := by
          rw [h2, R.right_distrib, R.one_mul, R.sub_eq_add_neg, R.neg_add]
  rw [hexp] at hsq
  have := R.add_le_add_right hsq (2 * (a * b))
  rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(2 * (a * b))),
       R.add_neg_cancel, R.add_zero] at this

theorem R.add_sq_le_two_sq (a b : R) : (a + b) * (a + b) ≤ 2 * (a * a + b * b) := by
  have h1 := R.two_mul_le_sq_add_sq a b
  have h2 : (2 : R) = 1 + 1 := by
    change R.ofQ 2 = R.ofQ 1 + R.ofQ 1
    rw [← R.ofQ_add]
    exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide))
  have hlhs : (a + b) * (a + b) = (a * a + b * b) + 2 * (a * b) := by
    calc (a + b) * (a + b)
        = (a * a + a * b) + (a * b + b * b) := by
          rw [R.right_distrib, R.left_distrib, R.left_distrib, R.mul_comm b a]
      _ = (a * a + b * b) + (a * b + a * b) := by
          rw [R.add_assoc (a * a), ← R.add_assoc (a * b) (a * b) (b * b),
              R.add_comm (a * b + a * b) (b * b), ← R.add_assoc]
      _ = (a * a + b * b) + 2 * (a * b) := by
          rw [h2, R.right_distrib, R.one_mul]
  have hrhs : 2 * (a * a + b * b) = (a * a + b * b) + (a * a + b * b) := by
    rw [h2, R.right_distrib, R.one_mul]
  rw [hlhs, hrhs]
  exact R.add_le_add_left h1 (a * a + b * b)

structure Ell2 where
  val : Nat → R
  sq_summable : NonnegSummable (fun n => val n * val n)

theorem Ell2.ext {x y : Ell2} (h : ∀ n, x.val n = y.val n) : x = y := by
  cases x; cases y; congr; exact funext h

def Ell2.zero : Ell2 where
  val _ := 0
  sq_summable := ⟨fun _ => by rw [R.mul_zero]; exact R.le_refl 0,
    0, fun N => by
      have : (fun _ : Nat => (0 : R) * 0) = fun _ => 0 := funext fun _ => R.mul_zero 0
      rw [this, partialSum_zero]; exact R.le_refl 0⟩

instance : OfNat Ell2 0 where ofNat := Ell2.zero

def Ell2.add (x y : Ell2) : Ell2 where
  val n := x.val n + y.val n
  sq_summable := NonnegSummable.of_le (fun _ => R.sq_nonneg _)
    (fun n => R.add_sq_le_two_sq (x.val n) (y.val n))
    (NonnegSummable.smul R.zero_lt_two.1 (NonnegSummable.add x.sq_summable y.sq_summable))

def Ell2.neg (x : Ell2) : Ell2 where
  val n := -x.val n
  sq_summable := by
    have heq : (fun n => (-x.val n) * (-x.val n)) = fun n => x.val n * x.val n :=
      funext fun n => by rw [R.neg_mul, R.mul_neg, R.neg_neg]
    rw [heq]; exact x.sq_summable

def Ell2.smul (c : R) (x : Ell2) : Ell2 where
  val n := c * x.val n
  sq_summable := by
    have heq : (fun n => (c * x.val n) * (c * x.val n)) = fun n => (c * c) * (x.val n * x.val n) :=
      funext fun n => by rw [R.mul_assoc, ← R.mul_assoc (x.val n) c, R.mul_comm (x.val n) c,
                             R.mul_assoc c (x.val n), ← R.mul_assoc]
    rw [heq]; exact NonnegSummable.smul (R.sq_nonneg c) x.sq_summable

instance : Add Ell2 := ⟨Ell2.add⟩
instance : Neg Ell2 := ⟨Ell2.neg⟩
instance : Sub Ell2 := ⟨fun x y => Ell2.add x (Ell2.neg y)⟩

theorem Ell2.mul_absSummable (x y : Ell2) : AbsSummable (fun n => x.val n * y.val n) := by
  apply NonnegSummable.of_le (fun n => R.abs_nonneg _)
  · intro n
    have h1 := R.two_mul_le_sq_add_sq (R.abs (x.val n)) (R.abs (y.val n))
    have h2 : R.abs (x.val n) * R.abs (x.val n) = x.val n * x.val n := by
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
    have h3 : R.abs (y.val n) * R.abs (y.val n) = y.val n * y.val n := by
      rw [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)]
    rw [← R.abs_mul, h2, h3] at h1
    have h4 := R.mul_le_mul_of_nonneg_left h1 (R.inv_pos R.zero_lt_two).1
    rw [← R.mul_assoc, R.inv_mul_cancel (Ne.symm R.zero_lt_two.2), R.one_mul] at h4
    exact h4
  · exact NonnegSummable.smul (R.inv_pos R.zero_lt_two).1
      (NonnegSummable.add x.sq_summable y.sq_summable)

noncomputable def Ell2.inner (x y : Ell2) : R :=
  tsum (fun n => x.val n * y.val n)

noncomputable def Ell2.normSq (x : Ell2) : R :=
  Ell2.inner x x

theorem Ell2.inner_comm (x y : Ell2) : Ell2.inner x y = Ell2.inner y x := by
  unfold Ell2.inner
  congr 1; exact funext fun n => R.mul_comm (x.val n) (y.val n)

theorem Ell2.inner_add_left (x y z : Ell2) :
    Ell2.inner (x + y) z = Ell2.inner x z + Ell2.inner y z := by
  unfold Ell2.inner
  have heq : (fun n => (x + y).val n * z.val n) = fun n => x.val n * z.val n + y.val n * z.val n :=
    funext fun n => R.right_distrib (x.val n) (y.val n) (z.val n)
  rw [heq, tsum_add (Ell2.mul_absSummable x z) (Ell2.mul_absSummable y z)]

theorem Ell2.inner_add_right (x y z : Ell2) :
    Ell2.inner x (y + z) = Ell2.inner x y + Ell2.inner x z := by
  rw [Ell2.inner_comm, Ell2.inner_add_left, Ell2.inner_comm y x, Ell2.inner_comm z x]

theorem Ell2.inner_smul_left (c : R) (x y : Ell2) :
    Ell2.inner (Ell2.smul c x) y = c * Ell2.inner x y := by
  unfold Ell2.inner
  have heq : (fun n => (Ell2.smul c x).val n * y.val n) = fun n => c * (x.val n * y.val n) :=
    funext fun n => R.mul_assoc c (x.val n) (y.val n)
  rw [heq, tsum_smul c (Ell2.mul_absSummable x y)]

theorem Ell2.inner_smul_right (c : R) (x y : Ell2) :
    Ell2.inner x (Ell2.smul c y) = c * Ell2.inner x y := by
  rw [Ell2.inner_comm, Ell2.inner_smul_left, Ell2.inner_comm]

theorem Ell2.inner_neg_left (x y : Ell2) : Ell2.inner (-x) y = -Ell2.inner x y := by
  have heq : -x = Ell2.smul (-1) x := Ell2.ext fun n => by
    change -x.val n = (-1) * x.val n; rw [R.neg_mul, R.one_mul]
  rw [heq, Ell2.inner_smul_left, R.neg_mul, R.one_mul]

theorem Ell2.inner_sub_left (x y z : Ell2) :
    Ell2.inner (x - y) z = Ell2.inner x z - Ell2.inner y z := by
  change Ell2.inner (x + (-y)) z = _
  rw [Ell2.inner_add_left, Ell2.inner_neg_left, ← R.sub_eq_add_neg]

theorem Ell2.inner_zero_left (x : Ell2) : Ell2.inner 0 x = 0 := by
  unfold Ell2.inner
  have heq : (fun n => (0 : Ell2).val n * x.val n) = fun _ => 0 := funext fun n => R.zero_mul (x.val n)
  rw [heq, tsum_zero]

theorem Ell2.inner_zero_right (x : Ell2) : Ell2.inner x 0 = 0 := by
  rw [Ell2.inner_comm, Ell2.inner_zero_left]

theorem Ell2.normSq_nonneg (x : Ell2) : 0 ≤ Ell2.normSq x :=
  x.sq_summable.tsum_nonneg

theorem Ell2.coord_sq_le_normSq (x : Ell2) (k : Nat) : x.val k * x.val k ≤ Ell2.normSq x :=
  x.sq_summable.term_le_tsum k

theorem Ell2.normSq_eq_zero {x : Ell2} : Ell2.normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    apply Ell2.ext
    intro k
    have hsq : x.val k * x.val k = 0 := x.sq_summable.eq_zero_of_tsum_eq_zero h k
    rcases R.mul_eq_zero.mp hsq with h0 | h0 <;> exact h0
  · intro h; rw [h]; exact Ell2.inner_zero_left 0

theorem Ell2.normSq_smul (c : R) (x : Ell2) : Ell2.normSq (Ell2.smul c x) = (c * c) * Ell2.normSq x := by
  unfold Ell2.normSq
  rw [Ell2.inner_smul_left, Ell2.inner_smul_right, R.mul_assoc]

-- Cauchy-Schwarz inequality on Ell2
theorem Ell2.cauchy_schwarz (x y : Ell2) :
    Ell2.inner x y * Ell2.inner x y ≤ Ell2.normSq x * Ell2.normSq y := by
  -- Evaluate 0 ≤ normSq (normSq y • x - inner x y • y)
  -- = (normSq y) * (normSq x * normSq y - (inner x y)^2)
  by_cases hy : Ell2.normSq y = 0
  · have hy0 : y = 0 := Ell2.normSq_eq_zero.mp hy
    rw [hy, hy0, Ell2.inner_zero_right, R.mul_zero, R.mul_zero]; exact R.le_refl 0
  · have hy_pos : 0 < Ell2.normSq y := ⟨Ell2.normSq_nonneg y, Ne.symm hy⟩
    let a := Ell2.normSq y
    let b := Ell2.inner x y
    let v := Ell2.smul a x - Ell2.smul b y
    have hv : 0 ≤ Ell2.normSq v := Ell2.normSq_nonneg v
    have hexp : Ell2.normSq v = a * (Ell2.normSq x * a - b * b) := by
      unfold Ell2.normSq
      change Ell2.inner (Ell2.smul a x + (-(Ell2.smul b y))) (Ell2.smul a x + (-(Ell2.smul b y))) = _
      rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
          Ell2.inner_neg_left, Ell2.inner_comm (Ell2.smul a x) (-(Ell2.smul b y)),
          Ell2.inner_neg_left, Ell2.inner_comm (-(Ell2.smul b y)) (-(Ell2.smul b y)),
          Ell2.inner_neg_left, Ell2.inner_comm (Ell2.smul b y) (-(Ell2.smul b y)),
          Ell2.inner_neg_left, R.neg_neg,
          Ell2.inner_smul_left, Ell2.inner_smul_right,
          Ell2.inner_smul_left, Ell2.inner_smul_right,
          Ell2.inner_smul_left, Ell2.inner_smul_right]
      have hcomm : Ell2.inner y x = b := Ell2.inner_comm y x
      rw [hcomm]
      change a * (a * Ell2.normSq x) + -(b * (a * b)) + (-(b * (a * b)) + b * (b * a)) =
             a * (Ell2.normSq x * a - b * b)
      have h1 : b * (b * a) = b * (a * b) := by rw [R.mul_comm b a]
      rw [h1, R.add_comm (-(b * (a * b))) (b * (a * b)), R.add_neg_cancel, R.add_zero,
          R.sub_eq_add_neg, R.left_distrib, R.mul_neg, R.mul_comm (Ell2.normSq x) a]
      have h2 : a * (b * b) = b * (a * b) := by rw [← R.mul_assoc, R.mul_comm a b, R.mul_assoc, R.mul_comm b a]
      rw [h2]
    rw [hexp] at hv
    have hmul := R.mul_le_mul_of_nonneg_left hv (R.inv_pos hy_pos).1
    rw [R.mul_zero, ← R.mul_assoc, R.inv_mul_cancel (Ne.symm hy_pos.2), R.one_mul] at hmul
    have := R.add_le_add_right hmul (b * b)
    rwa [R.zero_add, R.sub_eq_add_neg, R.add_assoc, R.add_comm (-(b * b)), R.add_neg_cancel, R.add_zero] at this

-- Completeness of Ell2 (Hilbert space axiom!)
def Ell2Cauchy (s : Nat → Ell2) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → Ell2.normSq (s m - s n) < ε

def Ell2Tendsto (s : Nat → Ell2) (L : Ell2) : Prop :=
  ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → Ell2.normSq (s n - L) < ε

theorem Ell2.cauchy_complete {s : Nat → Ell2} (hs : Ell2Cauchy s) :
    ∃ L : Ell2, Ell2Tendsto s L := by
  -- Step 1: Each coordinate k is Cauchy in R
  have hcoord : ∀ k : Nat, IsCauchyR (fun n => (s n).val k) := fun k ε hε => by
    obtain ⟨N, hN⟩ := hs (ε * ε) (R.mul_pos hε hε)
    refine ⟨N, fun m n hm hn => ?_⟩
    have hsq : ((s m).val k - (s n).val k) * ((s m).val k - (s n).val k) < ε * ε :=
      R.lt_of_le_of_lt (Ell2.coord_sq_le_normSq (s m - s n) k) (hN m n hm hn)
    apply Classical.byContradiction
    intro hnot
    have hge : ε ≤ R.abs ((s m).val k - (s n).val k) := by
      rcases R.le_total ε (R.abs ((s m).val k - (s n).val k)) with h1 | h2
      · exact h1
      · by_cases heq : R.abs ((s m).val k - (s n).val k) = ε
        · rw [heq]; exact R.le_refl ε
        · exact absurd ⟨h2, heq⟩ hnot
    have hsq_ge : ε * ε ≤ ((s m).val k - (s n).val k) * ((s m).val k - (s n).val k) := by
      have h1 := R.mul_le_mul_of_nonneg_right hge hε.1
      have h2 := R.mul_le_mul_of_nonneg_left hge (R.abs_nonneg ((s m).val k - (s n).val k))
      have h3 := R.le_trans h1 h2
      rwa [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)] at h3
    exact R.not_lt_of_ge hsq_ge hsq
  let Lval : Nat → R := fun k => Classical.choose (R.cauchy_complete (hcoord k))
  have hLval : ∀ k : Nat, TendstoR (fun n => (s n).val k) (Lval k) :=
    fun k => Classical.choose_spec (R.cauchy_complete (hcoord k))
  -- Helper: finite sum of squares of differences is ≤ ε for m ≥ N
  have hfin_bound : ∀ ε : R, 0 < ε → ∃ N : Nat, ∀ m : Nat, N ≤ m → ∀ K : Nat,
      partialSum (fun k => ((s m).val k - Lval k) * ((s m).val k - Lval k)) K ≤ ε := fun ε hε => by
    obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m hm K => ?_⟩
    -- As n → ∞, partialSum_{k<K} ((s m)_k - (s n)_k)^2 → partialSum_{k<K} ((s m)_k - Lval k)^2
    have hlim_k : ∀ k : Nat, TendstoR (fun n => ((s m).val k - (s n).val k) * ((s m).val k - (s n).val k))
        (((s m).val k - Lval k) * ((s m).val k - Lval k)) := fun k => by
      -- Prove f n → a ⇒ f n * f n → a * a
      have hdiff : TendstoR (fun n => (s m).val k - (s n).val k) ((s m).val k - Lval k) := fun δ hδ => by
        obtain ⟨M, hM⟩ := hLval k δ hδ
        refine ⟨M, fun n hn => ?_⟩
        have heq : ((s m).val k - (s n).val k) - ((s m).val k - Lval k) = Lval k - (s n).val k := by
          calc ((s m).val k - (s n).val k) - ((s m).val k - Lval k)
              = ((s m).val k + -(s n).val k) + (-(s m).val k + Lval k) := by
                rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg]
            _ = ((s m).val k + -(s m).val k) + (Lval k + -(s n).val k) := by
                rw [R.add_assoc ((s m).val k), ← R.add_assoc (-(s n).val k),
                    R.add_comm (-(s n).val k) (-(s m).val k), R.add_assoc (-(s m).val k),
                    R.add_comm (-(s n).val k) (Lval k), ← R.add_assoc]
            _ = Lval k - (s n).val k := by rw [R.add_neg_cancel, R.zero_add, ← R.sub_eq_add_neg]
        rw [heq, R.abs_sub_comm]; exact hM n hn
      intro δ hδ
      let a := (s m).val k - Lval k
      have hdenom : 0 < 2 * R.abs a + 1 := by
        have h1 : 0 ≤ 2 * R.abs a := R.mul_nonneg R.zero_lt_two.1 (R.abs_nonneg a)
        have h2 := R.add_lt_add_left R.zero_lt_one (2 * R.abs a)
        rw [R.add_zero] at h2
        exact R.lt_of_le_of_lt h1 h2
      have hη1 : 0 < δ * R.inv (2 * R.abs a + 1) := R.mul_pos hδ (R.inv_pos hdenom)
      have hexη : ∃ η : R, 0 < η ∧ η ≤ 1 ∧ η ≤ δ * R.inv (2 * R.abs a + 1) := by
        rcases R.le_total (δ * R.inv (2 * R.abs a + 1)) 1 with h1 | h2
        · exact ⟨_, hη1, h1, R.le_refl _⟩
        · exact ⟨1, R.zero_lt_one, R.le_refl _, h2⟩
      obtain ⟨η, hη_pos, hη_le1, hη_le⟩ := hexη
      obtain ⟨M, hM⟩ := hdiff η hη_pos
      refine ⟨M, fun n hn => ?_⟩
      let u := (s m).val k - (s n).val k
      have hfact : u * u - a * a = (u - a) * (u - a + 2 * a) := by
        have h2 : (2 : R) = 1 + 1 := by
          change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
          exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide))
        have hsum : (u - a) + 2 * a = u + a := by
          rw [h2, R.right_distrib, R.one_mul, R.sub_eq_add_neg, R.add_assoc,
              ← R.add_assoc (-a), R.add_comm (-a) a, R.add_neg_cancel, R.zero_add]
        rw [hsum]
        calc u * u - a * a
            = (u * u + (u * a + -(u * a))) + -(a * a) := by
              rw [R.add_neg_cancel, R.add_zero, R.sub_eq_add_neg]
          _ = (u * u + u * a) + (-(a * u) + -(a * a)) := by
              rw [R.mul_comm a u, ← R.add_assoc (u * u) (u * a) (-(u * a)),
                  R.add_assoc (u * u + u * a) (-(u * a)) (-(a * a))]
          _ = (u - a) * (u + a) := by
              rw [R.sub_eq_add_neg, R.right_distrib, R.left_distrib, R.neg_mul, R.left_distrib, R.neg_add]
      rw [hfact, R.abs_mul]
      have hu : R.abs (u - a) < η := hM n hn
      have h2a : R.abs (u - a + 2 * a) ≤ 2 * R.abs a + 1 := by
        have htri := R.abs_add (u - a) (2 * a)
        rw [R.abs_mul, R.abs_of_nonneg R.zero_lt_two.1, R.add_comm (R.abs (u - a))] at htri
        exact R.le_trans htri (R.add_le_add_left (R.le_trans hu.1 hη_le1) (2 * R.abs a))
      have h1 := R.mul_le_mul_of_nonneg_left h2a (R.abs_nonneg (u - a))
      have h2 := R.mul_lt_mul_of_pos_left hu hdenom
      rw [R.mul_comm (2 * R.abs a + 1) (R.abs (u - a))] at h2
      have h3 : (2 * R.abs a + 1) * η ≤ δ := by
        have hm' := R.mul_le_mul_of_nonneg_left hη_le hdenom.1
        rw [R.mul_comm (2 * R.abs a + 1) (δ * R.inv (2 * R.abs a + 1)), R.mul_assoc,
            R.inv_mul_cancel (Ne.symm hdenom.2), R.mul_one] at hm'
        exact hm'
      exact R.lt_of_le_of_lt h1 (R.lt_of_lt_of_le h2 h3)
    have hlim_sum : TendstoR (fun n => partialSum (fun k => ((s m).val k - (s n).val k) * ((s m).val k - (s n).val k)) K)
        (partialSum (fun k => ((s m).val k - Lval k) * ((s m).val k - Lval k)) K) := by
      induction K with
      | zero => exact fun δ hδ => ⟨0, fun _ _ => by simp only [partialSum, R.sub_self, R.abs_zero]; exact hδ⟩
      | succ K' ih => exact tendsto_add ih (hlim_k K')
    have hlim_shift : TendstoR (fun n => partialSum (fun k => ((s m).val k - (s (n + N)).val k) * ((s m).val k - (s (n + N)).val k)) K)
        (partialSum (fun k => ((s m).val k - Lval k) * ((s m).val k - Lval k)) K) := fun δ hδ => by
      obtain ⟨M, hM⟩ := hlim_sum δ hδ
      exact ⟨M, fun n hn => hM (n + N) (Nat.le_trans hn (Nat.le_add_right n N))⟩
    exact R.tendsto_le_of_le hlim_shift fun n => by
      have h1 := (s m - s (n + N)).sq_summable.partialSum_le_tsum K
      have h2 := (hN m (n + N) hm (Nat.le_add_left N n)).1
      exact R.le_trans h1 h2
  -- Step 2: L ∈ Ell2 (using ε = 1, pick M0, then L = s M0 - (s M0 - L))
  obtain ⟨M0, hM0⟩ := hfin_bound 1 R.zero_lt_one
  have hdiff_summable : NonnegSummable (fun k => ((s M0).val k - Lval k) * ((s M0).val k - Lval k)) :=
    ⟨fun k => R.sq_nonneg _, 1, hM0 M0 (Nat.le_refl M0)⟩
  have hL_summable : NonnegSummable (fun k => Lval k * Lval k) := by
    apply NonnegSummable.of_le (fun k => R.sq_nonneg _)
    · intro k
      have heq : Lval k = (s M0).val k + (-((s M0).val k - Lval k)) := by
        rw [R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm (-(s M0).val k),
            ← R.add_assoc, R.add_comm ((s M0).val k) (Lval k), R.add_assoc,
            R.add_neg_cancel, R.add_zero]
      rw [heq]
      have h1 := R.add_sq_le_two_sq ((s M0).val k) (-((s M0).val k - Lval k))
      rw [R.neg_mul, R.mul_neg, R.neg_neg] at h1
      exact h1
    · exact NonnegSummable.smul R.zero_lt_two.1 (NonnegSummable.add (s M0).sq_summable hdiff_summable)
  let L : Ell2 := ⟨Lval, hL_summable⟩
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hfin_bound (ε * R.inv 2) (R.half_pos hε)
  refine ⟨N, fun m hm => ?_⟩
  have hle : Ell2.normSq (s m - L) ≤ ε * R.inv 2 :=
    (s m - L).sq_summable.tsum_le (hN m hm)
  have hlt : ε * R.inv 2 < ε := by
    have := R.add_lt_add_left (R.half_pos hε) (ε * R.inv 2)
    rwa [R.add_zero, R.half_add_half] at this
  exact R.lt_of_le_of_lt hle hlt

-- Standard orthonormal basis and finite truncations
def stdBasis (k : Nat) : Ell2 where
  val n := if n = k then 1 else 0
  sq_summable := NonnegSummable.of_fin_support (fun _ => R.sq_nonneg _) (K := k + 1) fun n hn => by
    have hne : n ≠ k := by omega
    simp only [hne, ↓reduceIte, R.mul_zero]

theorem Ell2.inner_stdBasis_right (x : Ell2) (k : Nat) : Ell2.inner x (stdBasis k) = x.val k := by
  unfold Ell2.inner stdBasis; dsimp only
  have heq : (fun n => x.val n * (if n = k then (1 : R) else 0)) = fun n => if n = k then x.val k else 0 :=
    funext fun n => by
      by_cases h : n = k
      · subst h; simp only [↓reduceIte, R.mul_one]
      · simp only [h, ↓reduceIte, R.mul_zero]
  rw [heq, tsum_single]

theorem Ell2.inner_stdBasis_left (x : Ell2) (k : Nat) : Ell2.inner (stdBasis k) x = x.val k := by
  rw [Ell2.inner_comm, Ell2.inner_stdBasis_right]

theorem stdBasis_orthonormal (i j : Nat) :
    Ell2.inner (stdBasis i) (stdBasis j) = if i = j then 1 else 0 := by
  rw [Ell2.inner_stdBasis_right]
  change (if j = i then (1 : R) else 0) = if i = j then 1 else 0
  by_cases h : i = j
  · subst h; simp only [↓reduceIte]
  · have hji : j ≠ i := Ne.symm h
    simp only [h, hji, ↓reduceIte]

theorem stdBasis_complete (x : Ell2) (h : ∀ k, Ell2.inner x (stdBasis k) = 0) : x = 0 := by
  apply Ell2.ext; intro k
  rw [← Ell2.inner_stdBasis_right x k]; exact h k

def Ell2.trunc (x : Ell2) (N : Nat) : Ell2 where
  val n := if n < N then x.val n else 0
  sq_summable := NonnegSummable.of_fin_support (fun _ => R.sq_nonneg _) (K := N) fun n hn => by
    have hnot : ¬ (n < N) := by omega
    simp only [hnot, ↓reduceIte, R.mul_zero]

theorem Ell2.trunc_tendsto (x : Ell2) : Ell2Tendsto (Ell2.trunc x) x := fun ε hε => by
  have ht := x.sq_summable.absSummable.tendsto_tsum
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N, fun n hn => ?_⟩
  -- normSq (trunc x n - x) = normSq x - partialSum (fun k => x_k^2) n
  have hval : ∀ k : Nat, (Ell2.trunc x n - x).val k * (Ell2.trunc x n - x).val k =
      x.val k * x.val k - (if k < n then x.val k * x.val k else 0) := fun k => by
    change ((if k < n then x.val k else 0) - x.val k) * ((if k < n then x.val k else 0) - x.val k) = _
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte, R.sub_self, R.mul_zero]
    · simp only [hkn, ↓reduceIte, R.sub_eq_add_neg, R.zero_add, R.neg_mul, R.mul_neg, R.neg_neg,
                 R.neg_zero, R.add_zero]
  have hfin_sq : AbsSummable (fun k => if k < n then x.val k * x.val k else 0) :=
    (NonnegSummable.of_fin_support
      (fun k => by by_cases h : k < n; simp only [h, ↓reduceIte]; exact R.sq_nonneg _; simp only [h, ↓reduceIte]; exact R.le_refl 0)
      (K := n) fun k hk => by
        have hnot : ¬ (k < n) := by omega
        exact ite_eq_right_iff.mpr (fun h => absurd h hnot)).absSummable
  have hfin_tsum : tsum (fun k => if k < n then x.val k * x.val k else 0) =
      partialSum (fun k => x.val k * x.val k) n := by
    rw [tsum_fin_support (K := n) (fun k hk => by
      have hnot : ¬ (k < n) := by omega
      exact ite_eq_right_iff.mpr (fun h => absurd h hnot))]
    have hps : ∀ m, m ≤ n → partialSum (fun k => if k < n then x.val k * x.val k else 0) m =
        partialSum (fun k => x.val k * x.val k) m := by
      intro m hm
      induction m with
      | zero => rfl
      | succ m' ih =>
        simp only [partialSum, ih (by omega)]
        have hlt : m' < n := by omega
        simp only [hlt, ↓reduceIte]
    exact hps n (Nat.le_refl n)
  have hnorm : Ell2.normSq (Ell2.trunc x n - x) = Ell2.normSq x - partialSum (fun k => x.val k * x.val k) n := by
    unfold Ell2.normSq Ell2.inner
    rw [funext hval, tsum_sub x.sq_summable.absSummable hfin_sq, hfin_tsum]
  rw [hnorm]
  have hnn : 0 ≤ Ell2.normSq x - partialSum (fun k => x.val k * x.val k) n := by
    have := R.add_le_add_right (x.sq_summable.partialSum_le_tsum n) (-partialSum (fun k => x.val k * x.val k) n)
    rwa [R.add_neg_cancel] at this
  have hlt : R.abs (Ell2.normSq x - partialSum (fun k => x.val k * x.val k) n) < ε := by
    rw [R.abs_sub_comm]; exact hN n hn
  rwa [R.abs_of_nonneg hnn] at hlt

/-! ## Section 5: Hilbert Evolution Algebras on `Ell2` -/

structure HilbertEvolutionAlgebra where
  mul : Ell2 → Ell2 → Ell2
  mul_comm : ∀ x y : Ell2, mul x y = mul y x
  mul_add_left : ∀ x y z : Ell2, mul (x + y) z = mul x z + mul y z
  mul_smul_left : ∀ c : R, ∀ x y : Ell2, mul (Ell2.smul c x) y = Ell2.smul c (mul x y)
  mul_bounded : ∃ C : R, 0 ≤ C ∧ ∀ x y : Ell2, Ell2.normSq (mul x y) ≤ C * Ell2.normSq x * Ell2.normSq y
  natBasis : Nat → Ell2
  natBasis_orthonormal : ∀ i j : Nat, Ell2.inner (natBasis i) (natBasis j) = if i = j then 1 else 0
  natBasis_complete : ∀ x : Ell2, (∀ i : Nat, Ell2.inner x (natBasis i) = 0) → x = 0
  natBasis_natural : ∀ i j : Nat, i ≠ j → mul (natBasis i) (natBasis j) = 0

theorem HilbertEvolutionAlgebra.mul_add_right (A : HilbertEvolutionAlgebra) (x y z : Ell2) :
    A.mul x (y + z) = A.mul x y + A.mul x z := by
  rw [A.mul_comm, A.mul_add_left, A.mul_comm y x, A.mul_comm z x]

theorem HilbertEvolutionAlgebra.mul_smul_right (A : HilbertEvolutionAlgebra) (c : R) (x y : Ell2) :
    A.mul x (Ell2.smul c y) = Ell2.smul c (A.mul x y) := by
  rw [A.mul_comm, A.mul_smul_left, A.mul_comm]

theorem HilbertEvolutionAlgebra.mul_zero_left (A : HilbertEvolutionAlgebra) (x : Ell2) :
    A.mul 0 x = 0 := by
  have h0 : (0 : Ell2) = Ell2.smul 0 0 := Ell2.ext fun _ => (R.zero_mul 0).symm
  have h1 := A.mul_smul_left 0 0 x
  rw [← h0] at h1
  rw [h1]
  exact Ell2.ext fun n => R.zero_mul _

theorem HilbertEvolutionAlgebra.mul_zero_right (A : HilbertEvolutionAlgebra) (x : Ell2) :
    A.mul x 0 = 0 := by
  rw [A.mul_comm]; exact A.mul_zero_left x

def IsNaturalOrthonormalBasis (A : HilbertEvolutionAlgebra) (f : Nat → Ell2) : Prop :=
  (∀ i j : Nat, Ell2.inner (f i) (f j) = if i = j then 1 else 0) ∧
  (∀ x : Ell2, (∀ i : Nat, Ell2.inner x (f i) = 0) → x = 0) ∧
  (∀ i j : Nat, i ≠ j → A.mul (f i) (f j) = 0)

def Bijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y, f x = f y → x = y) ∧ (∀ y, ∃ x, f x = y)

def BasisEquiv (e f : Nat → Ell2) : Prop :=
  ∃ π : Nat → Nat, Bijective π ∧ ∀ k : Nat, ∃ ε : R, ε * ε = 1 ∧ f k = Ell2.smul ε (e (π k))

/-- Strong density of the square: even the set of single products {x * y : x, y ∈ H} is dense in H. -/
def DenseSquare (A : HilbertEvolutionAlgebra) : Prop :=
  ∀ z : Ell2, ∀ ε : R, 0 < ε → ∃ x y : Ell2, Ell2.normSq (z - A.mul x y) < ε

/-! ## Section 6: Negative Resolution of Question 46 (Part 1) -/

-- Explicit dyadic weights 2^n on Q and R
def Q.pow2 : Nat → Q
  | 0 => 1
  | n + 1 => 2 * Q.pow2 n

theorem Q.pow2_pos (n : Nat) : (0 : Q) < Q.pow2 n := by
  induction n with
  | zero => exact Q.zero_lt_one
  | succ k ih => exact Q.mul_pos Q.zero_lt_two ih

theorem Q.one_le_pow2 (n : Nat) : (1 : Q) ≤ Q.pow2 n := by
  induction n with
  | zero => exact Q.le_refl 1
  | succ k ih =>
    have h12 : (1 : Q) ≤ 2 := by change (1 : Int) * 1 ≤ 2 * 1; decide
    have hm := Q.mul_le_mul_of_nonneg_left ih Q.zero_lt_two.1
    rw [Q.mul_one] at hm
    exact Q.le_trans h12 hm

def R.pow2 (n : Nat) : R := R.ofQ (Q.pow2 n)
def R.invPow2 (n : Nat) : R := R.ofQ (Q.inv (Q.pow2 n))

theorem R.pow2_pos (n : Nat) : (0 : R) < R.pow2 n := R.ofQ_lt.mpr (Q.pow2_pos n)

theorem R.invPow2_pos (n : Nat) : (0 : R) < R.invPow2 n :=
  R.ofQ_lt.mpr (Q.inv_pos (Q.pow2_pos n))

theorem R.pow2_mul_invPow2 (n : Nat) : R.pow2 n * R.invPow2 n = 1 := by
  unfold R.pow2 R.invPow2
  rw [← R.ofQ_mul, Q.mul_inv_cancel (Ne.symm (Q.pow2_pos n).2)]
  rfl

theorem R.invPow2_le_one (n : Nat) : R.invPow2 n ≤ 1 := by
  apply R.ofQ_le.mpr
  have h1 := Q.mul_le_mul_of_nonneg_left (Q.one_le_pow2 n) (Q.inv_pos (Q.pow2_pos n)).1
  rw [Q.mul_one, Q.inv_mul_cancel (Ne.symm (Q.pow2_pos n).2)] at h1
  exact h1

-- Counterexample multiplication on Ell2:
--   (x * y)_0 = (1/2) * (x_0 y_0 + x_1 y_1)
--   (x * y)_{k+1} = (1 / 2^(k+2)) * (x_{k+2} y_{k+2})
def cexMulVal (x y : Ell2) : Nat → R
  | 0 => R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1)
  | k + 1 => R.invPow2 (k + 2) * (x.val (k + 2) * y.val (k + 2))

theorem cexMulVal_sq_le (x y : Ell2) :
    ∀ N : Nat, partialSum (fun k => cexMulVal x y k * cexMulVal x y k) N ≤
      Ell2.normSq x * Ell2.normSq y := by
  -- Helper: (x_n y_n)^2 = x_n^2 * y_n^2 ≤ normSq x * y_n^2
  have hterm : ∀ n : Nat, (x.val n * y.val n) * (x.val n * y.val n) ≤ Ell2.normSq x * (y.val n * y.val n) := fun n => by
    have heq : (x.val n * y.val n) * (x.val n * y.val n) = (x.val n * x.val n) * (y.val n * y.val n) := by
      rw [R.mul_assoc, ← R.mul_assoc (y.val n) (x.val n), R.mul_comm (y.val n) (x.val n),
          R.mul_assoc (x.val n) (y.val n), ← R.mul_assoc]
    rw [heq]
    exact R.mul_le_mul_of_nonneg_right (Ell2.coord_sq_le_normSq x n) (R.sq_nonneg _)
  -- Helper: (1/2)^2 * (a + b)^2 ≤ (1/2) * (a^2 + b^2) ≤ a^2 + b^2
  have h0 : cexMulVal x y 0 * cexMulVal x y 0 ≤
      Ell2.normSq x * (y.val 0 * y.val 0 + y.val 1 * y.val 1) := by
    unfold cexMulVal
    have hre : (R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1)) *
        (R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1)) =
        (R.invPow2 1 * R.invPow2 1) * ((x.val 0 * y.val 0 + x.val 1 * y.val 1) *
                                       (x.val 0 * y.val 0 + x.val 1 * y.val 1)) := by
      rw [R.mul_assoc, ← R.mul_assoc _ (R.invPow2 1), R.mul_comm _ (R.invPow2 1),
          R.mul_assoc (R.invPow2 1), ← R.mul_assoc]
    rw [hre]
    have hsq2 := R.add_sq_le_two_sq (x.val 0 * y.val 0) (x.val 1 * y.val 1)
    have h1 := R.mul_le_mul_of_nonneg_left hsq2 (R.sq_nonneg (R.invPow2 1))
    -- (1/2 * 1/2) * 2 = 1/2 ≤ 1
    have hhalf : (R.invPow2 1 * R.invPow2 1) * 2 = R.invPow2 1 := by
      rw [R.mul_assoc]
      have h21 : R.invPow2 1 * 2 = 1 := by
        have h2eq : (2 : R) = R.pow2 1 := by
          unfold R.pow2 Q.pow2; exact congrArg R.ofQ (Q.mul_one 2).symm
        rw [h2eq, R.mul_comm, R.pow2_mul_invPow2 1]
      rw [h21, R.mul_one]
    rw [← R.mul_assoc (R.invPow2 1 * R.invPow2 1) 2, hhalf] at h1
    have h2 : R.invPow2 1 * ((x.val 0 * y.val 0) * (x.val 0 * y.val 0) +
                             (x.val 1 * y.val 1) * (x.val 1 * y.val 1)) ≤
        1 * ((x.val 0 * y.val 0) * (x.val 0 * y.val 0) +
             (x.val 1 * y.val 1) * (x.val 1 * y.val 1)) :=
      R.mul_le_mul_of_nonneg_right (R.invPow2_le_one 1)
        (by have := R.add_le_add (R.sq_nonneg (x.val 0 * y.val 0)) (R.sq_nonneg (x.val 1 * y.val 1)); rwa [R.add_zero] at this)
    rw [R.one_mul] at h2
    have h3 : (x.val 0 * y.val 0) * (x.val 0 * y.val 0) + (x.val 1 * y.val 1) * (x.val 1 * y.val 1) ≤
        Ell2.normSq x * (y.val 0 * y.val 0 + y.val 1 * y.val 1) := by
      rw [R.left_distrib]; exact R.add_le_add (hterm 0) (hterm 1)
    exact R.le_trans h1 (R.le_trans h2 h3)
  have hk : ∀ k : Nat, cexMulVal x y (k + 1) * cexMulVal x y (k + 1) ≤
      Ell2.normSq x * (y.val (k + 2) * y.val (k + 2)) := fun k => by
    unfold cexMulVal
    have hre : (R.invPow2 (k + 2) * (x.val (k + 2) * y.val (k + 2))) *
        (R.invPow2 (k + 2) * (x.val (k + 2) * y.val (k + 2))) =
        (R.invPow2 (k + 2) * R.invPow2 (k + 2)) * ((x.val (k + 2) * y.val (k + 2)) *
                                                   (x.val (k + 2) * y.val (k + 2))) := by
      rw [R.mul_assoc, ← R.mul_assoc _ (R.invPow2 (k + 2)), R.mul_comm _ (R.invPow2 (k + 2)),
          R.mul_assoc (R.invPow2 (k + 2)), ← R.mul_assoc]
    rw [hre]
    have hle1 : R.invPow2 (k + 2) * R.invPow2 (k + 2) ≤ 1 := by
      have h1 := R.mul_le_mul_of_nonneg_right (R.invPow2_le_one (k + 2)) (R.invPow2_pos (k + 2)).1
      rw [R.one_mul] at h1
      exact R.le_trans h1 (R.invPow2_le_one (k + 2))
    have h1 := R.mul_le_mul_of_nonneg_right hle1 (R.sq_nonneg (x.val (k + 2) * y.val (k + 2)))
    rw [R.one_mul] at h1
    exact R.le_trans h1 (hterm (k + 2))
  -- Induct on N: partialSum ≤ normSq x * partialSum (y^2) (N + 1)
  suffices hps : ∀ N : Nat, partialSum (fun k => cexMulVal x y k * cexMulVal x y k) N ≤
      Ell2.normSq x * partialSum (fun n => y.val n * y.val n) (N + 1) by
    intro N
    exact R.le_trans (hps N)
      (R.mul_le_mul_of_nonneg_left (y.sq_summable.partialSum_le_tsum (N + 1)) (Ell2.normSq_nonneg x))
  intro N
  cases N with
  | zero =>
    simp only [partialSum, R.zero_add]
    exact R.mul_nonneg (Ell2.normSq_nonneg x) (R.sq_nonneg (y.val 0))
  | succ M =>
    induction M with
    | zero =>
      simp only [partialSum, R.zero_add]
      exact h0
    | succ m ih =>
      simp only [partialSum]
      rw [R.left_distrib]
      exact R.add_le_add ih (hk m)

def cexMul (x y : Ell2) : Ell2 where
  val := cexMulVal x y
  sq_summable := ⟨fun _ => R.sq_nonneg _, Ell2.normSq x * Ell2.normSq y, cexMulVal_sq_le x y⟩

theorem cexMul_contractive (x y : Ell2) :
    Ell2.normSq (cexMul x y) ≤ Ell2.normSq x * Ell2.normSq y :=
  (cexMul x y).sq_summable.tsum_le (cexMulVal_sq_le x y)

def counterexampleAlgebra : HilbertEvolutionAlgebra where
  mul := cexMul
  mul_comm x y := Ell2.ext fun n => by
    cases n with
    | zero =>
      change R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1) =
             R.invPow2 1 * (y.val 0 * x.val 0 + y.val 1 * x.val 1)
      rw [R.mul_comm (x.val 0), R.mul_comm (x.val 1)]
    | succ k =>
      change R.invPow2 (k + 2) * (x.val (k + 2) * y.val (k + 2)) =
             R.invPow2 (k + 2) * (y.val (k + 2) * x.val (k + 2))
      rw [R.mul_comm (x.val (k + 2))]
  mul_add_left x y z := Ell2.ext fun n => by
    cases n with
    | zero =>
      change R.invPow2 1 * ((x.val 0 + y.val 0) * z.val 0 + (x.val 1 + y.val 1) * z.val 1) =
             R.invPow2 1 * (x.val 0 * z.val 0 + x.val 1 * z.val 1) +
             R.invPow2 1 * (y.val 0 * z.val 0 + y.val 1 * z.val 1)
      rw [R.right_distrib, R.right_distrib, ← R.left_distrib]
      congr 1
      rw [R.add_assoc (x.val 0 * z.val 0), ← R.add_assoc (y.val 0 * z.val 0),
          R.add_comm (y.val 0 * z.val 0) (x.val 1 * z.val 1), R.add_assoc (x.val 1 * z.val 1),
          ← R.add_assoc]
    | succ k =>
      change R.invPow2 (k + 2) * ((x.val (k + 2) + y.val (k + 2)) * z.val (k + 2)) =
             R.invPow2 (k + 2) * (x.val (k + 2) * z.val (k + 2)) +
             R.invPow2 (k + 2) * (y.val (k + 2) * z.val (k + 2))
      rw [R.right_distrib, R.left_distrib]
  mul_smul_left c x y := Ell2.ext fun n => by
    cases n with
    | zero =>
      change R.invPow2 1 * ((c * x.val 0) * y.val 0 + (c * x.val 1) * y.val 1) =
             c * (R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1))
      rw [R.mul_assoc c, R.mul_assoc c, ← R.left_distrib c, ← R.mul_assoc,
          R.mul_comm (R.invPow2 1) c, R.mul_assoc]
    | succ k =>
      change R.invPow2 (k + 2) * ((c * x.val (k + 2)) * y.val (k + 2)) =
             c * (R.invPow2 (k + 2) * (x.val (k + 2) * y.val (k + 2)))
      rw [R.mul_assoc c, ← R.mul_assoc, R.mul_comm (R.invPow2 (k + 2)) c, R.mul_assoc]
  mul_bounded := ⟨1, R.zero_lt_one.1, fun x y => by
    rw [R.one_mul]; exact cexMul_contractive x y⟩
  natBasis := stdBasis
  natBasis_orthonormal := stdBasis_orthonormal
  natBasis_complete := stdBasis_complete
  natBasis_natural i j hij := Ell2.ext fun n => by
    cases n with
    | zero =>
      change R.invPow2 1 * ((if 0 = i then (1 : R) else 0) * (if 0 = j then 1 else 0) +
                            (if 1 = i then 1 else 0) * (if 1 = j then 1 else 0)) = 0
      have h0 : (if 0 = i then (1 : R) else 0) * (if 0 = j then 1 else 0) = 0 := by
        by_cases hi : 0 = i
        · subst hi
          have hj : 0 ≠ j := hij
          simp only [hj, ↓reduceIte, R.mul_zero]
        · simp only [hi, ↓reduceIte, R.zero_mul]
      have h1 : (if 1 = i then (1 : R) else 0) * (if 1 = j then 1 else 0) = 0 := by
        by_cases hi : 1 = i
        · subst hi
          have hj : 1 ≠ j := hij
          simp only [hj, ↓reduceIte, R.mul_zero]
        · simp only [hi, ↓reduceIte, R.zero_mul]
      rw [h0, h1, R.add_zero, R.mul_zero]
    | succ k =>
      change R.invPow2 (k + 2) * ((if k + 2 = i then (1 : R) else 0) * (if k + 2 = j then 1 else 0)) = 0
      by_cases hi : k + 2 = i
      · subst hi
        have hj : k + 2 ≠ j := hij
        simp only [hj, ↓reduceIte, R.mul_zero]
      · simp only [hi, ↓reduceIte, R.zero_mul, R.mul_zero]

-- Non-degeneracy of counterexampleAlgebra: e_n^2 ≠ 0 and Ann(A) = {0}
theorem counterexample_sq_nonzero (n : Nat) :
    counterexampleAlgebra.mul (stdBasis n) (stdBasis n) ≠ 0 := by
  intro h0
  cases n with
  | zero =>
    have hval := congrArg (fun v : Ell2 => v.val 0) h0
    change R.invPow2 1 * (1 * 1 + 0 * 0) = 0 at hval
    rw [R.mul_one, R.mul_zero, R.add_zero, R.mul_one] at hval
    exact (Ne.symm (R.invPow2_pos 1).2) hval
  | succ m =>
    cases m with
    | zero =>
      have hval := congrArg (fun v : Ell2 => v.val 0) h0
      change R.invPow2 1 * (0 * 0 + 1 * 1) = 0 at hval
      rw [R.mul_zero, R.mul_one, R.zero_add, R.mul_one] at hval
      exact (Ne.symm (R.invPow2_pos 1).2) hval
    | succ k =>
      have hval := congrArg (fun v : Ell2 => v.val (k + 1)) h0
      change R.invPow2 (k + 2) * ((if k + 2 = k + 2 then (1 : R) else 0) * (if k + 2 = k + 2 then 1 else 0)) = 0 at hval
      simp only [↓reduceIte, R.mul_one] at hval
      exact (Ne.symm (R.invPow2_pos (k + 2)).2) hval

theorem counterexample_annihilator_zero (x : Ell2)
    (h : ∀ y : Ell2, counterexampleAlgebra.mul x y = 0) : x = 0 := by
  apply Ell2.ext; intro n
  cases n with
  | zero =>
    have h0 := congrArg (fun v : Ell2 => v.val 0) (h (stdBasis 0))
    change R.invPow2 1 * (x.val 0 * 1 + x.val 1 * 0) = 0 at h0
    rw [R.mul_one, R.mul_zero, R.add_zero] at h0
    rcases R.mul_eq_zero.mp h0 with hpos | hx0
    · exact absurd hpos (Ne.symm (R.invPow2_pos 1).2)
    · exact hx0
  | succ m =>
    cases m with
    | zero =>
      have h0 := congrArg (fun v : Ell2 => v.val 0) (h (stdBasis 1))
      change R.invPow2 1 * (x.val 0 * 0 + x.val 1 * 1) = 0 at h0
      rw [R.mul_zero, R.mul_one, R.zero_add] at h0
      rcases R.mul_eq_zero.mp h0 with hpos | hx1
      · exact absurd hpos (Ne.symm (R.invPow2_pos 1).2)
      · exact hx1
    | succ k =>
      have h0 := congrArg (fun v : Ell2 => v.val (k + 1)) (h (stdBasis (k + 2)))
      change R.invPow2 (k + 2) * (x.val (k + 2) * (if k + 2 = k + 2 then (1 : R) else 0)) = 0 at h0
      simp only [↓reduceIte, R.mul_one] at h0
      rcases R.mul_eq_zero.mp h0 with hpos | hxk
      · exact absurd hpos (Ne.symm (R.invPow2_pos (k + 2)).2)
      · exact hxk

-- Hilbert-Schmidt property: ∑_n ‖e_n^2‖^2 ≤ 1
theorem counterexample_hilbert_schmidt :
    NonnegSummable (fun n => Ell2.normSq (counterexampleAlgebra.mul (stdBasis n) (stdBasis n))) ∧
    tsum (fun n => Ell2.normSq (counterexampleAlgebra.mul (stdBasis n) (stdBasis n))) ≤ 1 := by
  have hnorm_n : ∀ n : Nat,
      Ell2.normSq (counterexampleAlgebra.mul (stdBasis n) (stdBasis n)) ≤ R.invPow2 (n + 1) := fun n => by
    -- Actually normSq(e_0^2) = 1/4 ≤ 1/2, normSq(e_1^2) = 1/4 ≤ 1/4, normSq(e_{k+2}^2) = 1/4^(k+2) ≤ 1/2^(k+3)
    have hval_sq : ∀ m : Nat, R.invPow2 m * R.invPow2 m ≤ R.invPow2 m := fun m => by
      have := R.mul_le_mul_of_nonneg_left (R.invPow2_le_one m) (R.invPow2_pos m).1
      rwa [R.mul_one] at this
    have hinv_succ : ∀ m : Nat, R.invPow2 (m + 1) * R.invPow2 (m + 1) ≤ R.invPow2 (m + 2) := fun m => by
      -- (1 / 2^(m+1))^2 = 1 / 2^(2m+2) ≤ 1 / 2^(m+2) since 2^(m+2) ≤ 2^(2m+2) = 2^(m+1) * 2^(m+1)
      unfold R.invPow2
      rw [← R.ofQ_mul]
      apply R.ofQ_le.mpr
      have hge : Q.pow2 (m + 2) ≤ Q.pow2 (m + 1) * Q.pow2 (m + 1) := by
        change 2 * Q.pow2 (m + 1) ≤ Q.pow2 (m + 1) * Q.pow2 (m + 1)
        have h2le : (2 : Q) ≤ Q.pow2 (m + 1) := by
          change 2 ≤ 2 * Q.pow2 m
          have := Q.mul_le_mul_of_nonneg_left (Q.one_le_pow2 m) Q.zero_lt_two.1
          rwa [Q.mul_one] at this
        exact Q.mul_le_mul_of_nonneg_right h2le (Q.pow2_pos (m + 1)).1
      have hprod_pos : (0 : Q) < Q.pow2 (m + 1) * Q.pow2 (m + 1) :=
        Q.mul_pos (Q.pow2_pos (m + 1)) (Q.pow2_pos (m + 1))
      have hm := Q.mul_le_mul_of_nonneg_left hge
        (Q.mul_pos (Q.inv_pos (Q.pow2_pos (m + 2))) (Q.mul_pos (Q.inv_pos (Q.pow2_pos (m + 1))) (Q.inv_pos (Q.pow2_pos (m + 1))))).1
      have lhs : (Q.inv (Q.pow2 (m + 2)) * (Q.inv (Q.pow2 (m + 1)) * Q.inv (Q.pow2 (m + 1)))) * Q.pow2 (m + 2) =
          Q.inv (Q.pow2 (m + 1)) * Q.inv (Q.pow2 (m + 1)) := by
        rw [Q.mul_comm (Q.inv (Q.pow2 (m + 2))), Q.mul_assoc,
            Q.inv_mul_cancel (Ne.symm (Q.pow2_pos (m + 2)).2), Q.mul_one]
      have rhs : (Q.inv (Q.pow2 (m + 2)) * (Q.inv (Q.pow2 (m + 1)) * Q.inv (Q.pow2 (m + 1)))) * (Q.pow2 (m + 1) * Q.pow2 (m + 1)) =
          Q.inv (Q.pow2 (m + 2)) := by
        have hcancel : (Q.inv (Q.pow2 (m + 1)) * Q.inv (Q.pow2 (m + 1))) * (Q.pow2 (m + 1) * Q.pow2 (m + 1)) = 1 := by
          rw [Q.mul_assoc (Q.inv (Q.pow2 (m + 1))), ← Q.mul_assoc (Q.inv (Q.pow2 (m + 1))) (Q.pow2 (m + 1)),
              Q.inv_mul_cancel (Ne.symm (Q.pow2_pos (m + 1)).2), Q.one_mul,
              Q.inv_mul_cancel (Ne.symm (Q.pow2_pos (m + 1)).2)]
        rw [Q.mul_assoc, hcancel, Q.mul_one]
      rwa [lhs, rhs] at hm
    cases n with
    | zero =>
      have heq : counterexampleAlgebra.mul (stdBasis 0) (stdBasis 0) = Ell2.smul (R.invPow2 1) (stdBasis 0) :=
        Ell2.ext fun k => by
          cases k with
          | zero =>
            change R.invPow2 1 * (1 * 1 + 0 * 0) = R.invPow2 1 * 1
            rw [R.mul_one, R.mul_zero, R.add_zero]
          | succ m =>
            change R.invPow2 (m + 2) * ((if m + 2 = 0 then (1 : R) else 0) * (if m + 2 = 0 then 1 else 0)) =
                   R.invPow2 1 * (if m + 1 = 0 then 1 else 0)
            have h1 : m + 2 ≠ 0 := by omega
            have h2 : m + 1 ≠ 0 := by omega
            simp only [h1, h2, ↓reduceIte, R.mul_zero]
      rw [heq, Ell2.normSq_smul]
      have hstd0 : Ell2.normSq (stdBasis 0) = 1 := stdBasis_orthonormal 0 0
      rw [hstd0, R.mul_one]
      exact hval_sq 1
    | succ m =>
      cases m with
      | zero =>
        have heq : counterexampleAlgebra.mul (stdBasis 1) (stdBasis 1) = Ell2.smul (R.invPow2 1) (stdBasis 0) :=
          Ell2.ext fun k => by
            cases k with
            | zero =>
              change R.invPow2 1 * (0 * 0 + 1 * 1) = R.invPow2 1 * 1
              rw [R.mul_zero, R.mul_one, R.zero_add]
            | succ j =>
              change R.invPow2 (j + 2) * ((if j + 2 = 1 then (1 : R) else 0) * (if j + 2 = 1 then 1 else 0)) =
                     R.invPow2 1 * (if j + 1 = 0 then 1 else 0)
              have h1 : j + 2 ≠ 1 := by omega
              have h2 : j + 1 ≠ 0 := by omega
              simp only [h1, h2, ↓reduceIte, R.mul_zero]
        rw [heq, Ell2.normSq_smul]
        have hstd0 : Ell2.normSq (stdBasis 0) = 1 := stdBasis_orthonormal 0 0
        rw [hstd0, R.mul_one]
        exact hinv_succ 0
      | succ k =>
        have heq : counterexampleAlgebra.mul (stdBasis (k + 2)) (stdBasis (k + 2)) =
            Ell2.smul (R.invPow2 (k + 2)) (stdBasis (k + 1)) :=
          Ell2.ext fun j => by
            cases j with
            | zero =>
              change R.invPow2 1 * ((if 0 = k + 2 then (1 : R) else 0) * (if 0 = k + 2 then 1 else 0) +
                                    (if 1 = k + 2 then 1 else 0) * (if 1 = k + 2 then 1 else 0)) =
                     R.invPow2 (k + 2) * (if 0 = k + 1 then 1 else 0)
              have h1 : 0 ≠ k + 2 := by omega
              have h2 : 1 ≠ k + 2 := by omega
              have h3 : 0 ≠ k + 1 := by omega
              simp only [h1, h2, h3, ↓reduceIte, R.mul_zero, R.add_zero]
            | succ j' =>
              change R.invPow2 (j' + 2) * ((if j' + 2 = k + 2 then (1 : R) else 0) * (if j' + 2 = k + 2 then 1 else 0)) =
                     R.invPow2 (k + 2) * (if j' + 1 = k + 1 then 1 else 0)
              by_cases hjk : j' = k
              · subst hjk; simp only [↓reduceIte, R.mul_one]
              · have h1 : j' + 2 ≠ k + 2 := by omega
                have h2 : j' + 1 ≠ k + 1 := by omega
                simp only [h1, h2, ↓reduceIte, R.mul_zero]
        rw [heq, Ell2.normSq_smul]
        have hstd : Ell2.normSq (stdBasis (k + 1)) = 1 := by
          unfold Ell2.normSq; rw [stdBasis_orthonormal]; simp only [↓reduceIte]
        rw [hstd, R.mul_one]
        exact hinv_succ (k + 1)
  -- Geometric series bound: partialSum (fun n => R.invPow2 (n + 1)) N = 1 - R.invPow2 N ≤ 1
  have hgeom : ∀ N : Nat, partialSum (fun n => R.invPow2 (n + 1)) N + R.invPow2 N = 1 := by
    intro N
    induction N with
    | zero =>
      simp only [partialSum, R.zero_add]; unfold R.invPow2 Q.pow2
      exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.inv; decide))
    | succ n ih =>
      simp only [partialSum]
      have hhalf : R.invPow2 (n + 1) + R.invPow2 (n + 1) = R.invPow2 n := by
        unfold R.invPow2
        rw [← R.ofQ_add]
        congr 1
        have h2eq : Q.pow2 (n + 1) = 2 * Q.pow2 n := rfl
        have hinv : Q.inv (Q.pow2 (n + 1)) = Q.inv (Q.pow2 n) * Q.inv 2 := by
          have h1 : Q.pow2 (n + 1) * (Q.inv (Q.pow2 n) * Q.inv 2) = 1 := by
            rw [h2eq, Q.mul_comm 2, Q.mul_assoc, ← Q.mul_assoc 2, Q.mul_comm 2 (Q.inv (Q.pow2 n)),
                Q.mul_assoc (Q.inv (Q.pow2 n)), Q.mul_inv_cancel (Ne.symm Q.zero_lt_two.2), Q.mul_one,
                Q.mul_inv_cancel (Ne.symm (Q.pow2_pos n).2)]
          have h2 := congrArg (Q.inv (Q.pow2 (n + 1)) * ·) h1
          simpa only [← Q.mul_assoc, Q.inv_mul_cancel (Ne.symm (Q.pow2_pos (n + 1)).2), Q.one_mul, Q.mul_one] using h2.symm
        rw [hinv, Q.half_add_half]
      rw [R.add_assoc, hhalf, ih]
  have hgeom_le : ∀ N : Nat, partialSum (fun n => R.invPow2 (n + 1)) N ≤ 1 := fun N => by
    rw [← hgeom N]
    have := R.add_le_add_left (R.invPow2_pos N).1 (partialSum (fun n => R.invPow2 (n + 1)) N)
    rwa [R.add_zero] at this
  have hsumm : NonnegSummable (fun n => Ell2.normSq (counterexampleAlgebra.mul (stdBasis n) (stdBasis n))) :=
    NonnegSummable.of_le (fun _ => Ell2.normSq_nonneg _) hnorm_n
      ⟨fun n => (R.invPow2_pos (n + 1)).1, 1, hgeom_le⟩
  exact ⟨hsumm, hsumm.tsum_le fun N => R.le_trans (partialSum_le_of_le hnorm_n N) (hgeom_le N)⟩

-- Dense square of counterexampleAlgebra: EVERY finitely supported vector z is a single product x * y!
theorem counterexample_dense_square : DenseSquare counterexampleAlgebra := by
  intro z ε hε
  obtain ⟨N, hN⟩ := Ell2.trunc_tendsto z ε hε
  -- Construct x, y with finite support such that cexMul x y = trunc z N
  let x : Ell2 := {
    val := fun n =>
      if n = 0 then (if 0 < N then R.pow2 1 * z.val 0 else 0)
      else if n = 1 then 0
      else if n - 1 < N then R.pow2 n * z.val (n - 1) else 0
    sq_summable := NonnegSummable.of_fin_support (fun _ => R.sq_nonneg _) (K := N + 2) fun n hn => by
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : ¬ (n - 1 < N) := by omega
      simp only [h0, h1, h2, ↓reduceIte, R.mul_zero]
  }
  let y : Ell2 := {
    val := fun n => if n < N + 2 then 1 else 0
    sq_summable := NonnegSummable.of_fin_support (fun _ => R.sq_nonneg _) (K := N + 2) fun n hn => by
      have hnot : ¬ (n < N + 2) := by omega
      simp only [hnot, ↓reduceIte, R.mul_zero]
  }
  have hprod : counterexampleAlgebra.mul x y = Ell2.trunc z N := by
    apply Ell2.ext; intro k
    cases k with
    | zero =>
      change R.invPow2 1 * (x.val 0 * y.val 0 + x.val 1 * y.val 1) = if 0 < N then z.val 0 else 0
      have hx1 : x.val 1 = 0 := rfl
      have hy0 : y.val 0 = 1 := by
        change (if 0 < N + 2 then (1 : R) else 0) = 1
        have hlt : 0 < N + 2 := by omega
        exact ite_eq_left_iff.mpr (fun h => absurd hlt h)
      rw [hx1, R.zero_mul, R.add_zero, hy0, R.mul_one]
      change R.invPow2 1 * (if 0 < N then R.pow2 1 * z.val 0 else 0) = if 0 < N then z.val 0 else 0
      by_cases h0N : 0 < N
      · simp only [h0N, ↓reduceIte]
        rw [← R.mul_assoc, R.mul_comm (R.invPow2 1) (R.pow2 1), R.pow2_mul_invPow2 1, R.one_mul]
      · simp only [h0N, ↓reduceIte, R.mul_zero]
    | succ m =>
      change R.invPow2 (m + 2) * (x.val (m + 2) * y.val (m + 2)) = if m + 1 < N then z.val (m + 1) else 0
      have hx : x.val (m + 2) = if m + 1 < N then R.pow2 (m + 2) * z.val (m + 1) else 0 := by
        dsimp only [x]
        have h0 : m + 2 ≠ 0 := by omega
        have h1 : m + 2 ≠ 1 := by omega
        have hsub : m + 2 - 1 = m + 1 := by omega
        simp only [h0, h1, hsub, ↓reduceIte]
      rw [hx]
      by_cases hmN : m + 1 < N
      · have hy : y.val (m + 2) = 1 := by
          change (if m + 2 < N + 2 then (1 : R) else 0) = 1
          have hlt : m + 2 < N + 2 := by omega
          exact ite_eq_left_iff.mpr (fun h => absurd hlt h)
        simp only [hmN, ↓reduceIte]
        rw [hy, R.mul_one, ← R.mul_assoc, R.mul_comm (R.invPow2 (m + 2)) (R.pow2 (m + 2)),
            R.pow2_mul_invPow2 (m + 2), R.one_mul]
      · simp only [hmN, ↓reduceIte, R.zero_mul, R.mul_zero]
  refine ⟨x, y, ?_⟩
  rw [hprod]
  have hsymm : Ell2.normSq (z - Ell2.trunc z N) = Ell2.normSq (Ell2.trunc z N - z) := by
    unfold Ell2.normSq Ell2.inner
    congr 1; exact funext fun n => by
      change (z.val n - (Ell2.trunc z N).val n) * (z.val n - (Ell2.trunc z N).val n) =
             ((Ell2.trunc z N).val n - z.val n) * ((Ell2.trunc z N).val n - z.val n)
      have hneg : z.val n - (Ell2.trunc z N).val n = -((Ell2.trunc z N).val n - z.val n) := by
        rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.neg_add, R.neg_neg, R.add_comm]
      rw [hneg, R.neg_mul, R.mul_neg, R.neg_neg]
  rw [hsymm]
  exact hN N (Nat.le_refl N)

-- O(2) rotated natural orthonormal basis family:
--   f_0 = a e_0 + b e_1,  f_1 = -b e_0 + a e_1,  f_n = e_n (n ≥ 2),  for a^2 + b^2 = 1.
def rotBasis (a b : R) : Nat → Ell2
  | 0 => Ell2.smul a (stdBasis 0) + Ell2.smul b (stdBasis 1)
  | 1 => Ell2.smul (-b) (stdBasis 0) + Ell2.smul a (stdBasis 1)
  | n + 2 => stdBasis (n + 2)

theorem rotBasis_is_natural_orthonormal {a b : R} (hab : a * a + b * b = 1) :
    IsNaturalOrthonormalBasis counterexampleAlgebra (rotBasis a b) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Orthonormality
    intro i j
    cases i with
    | zero =>
      cases j with
      | zero =>
        simp only [rotBasis, ↓reduceIte]
        rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right,
            Ell2.inner_smul_left, Ell2.inner_smul_right,
            stdBasis_orthonormal 0 0, stdBasis_orthonormal 0 1,
            stdBasis_orthonormal 1 0, stdBasis_orthonormal 1 1]
        simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, R.mul_one, R.mul_zero, R.add_zero, R.zero_add]
        exact hab
      | succ j1 =>
        cases j1 with
        | zero =>
          have hne01 : (0 : Nat) ≠ 0 + 1 := by omega
          simp only [rotBasis, hne01, ↓reduceIte]
          rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              stdBasis_orthonormal 0 0, stdBasis_orthonormal 0 1,
              stdBasis_orthonormal 1 0, stdBasis_orthonormal 1 1]
          simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, R.mul_one, R.mul_zero, R.add_zero, R.zero_add]
          rw [R.mul_neg, R.mul_comm b a, R.add_comm (-(a * b)), R.add_neg_cancel]
        | succ j2 =>
          have hne : (0 : Nat) ≠ j2 + 2 := by omega
          simp only [rotBasis, hne, ↓reduceIte]
          rw [Ell2.inner_add_left, Ell2.inner_smul_left, Ell2.inner_smul_left,
              stdBasis_orthonormal 0 (j2 + 2), stdBasis_orthonormal 1 (j2 + 2)]
          have h0 : (0 : Nat) ≠ j2 + 2 := by omega
          have h1 : (1 : Nat) ≠ j2 + 2 := by omega
          simp only [h0, h1, ↓reduceIte, R.mul_zero, R.add_zero]
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero =>
          have hne10 : (0 + 1 : Nat) ≠ 0 := by omega
          simp only [rotBasis, hne10, ↓reduceIte]
          rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              Ell2.inner_smul_left, Ell2.inner_smul_right,
              stdBasis_orthonormal 0 0, stdBasis_orthonormal 0 1,
              stdBasis_orthonormal 1 0, stdBasis_orthonormal 1 1]
          simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, R.mul_one, R.mul_zero, R.add_zero, R.zero_add]
          rw [R.neg_mul, R.mul_comm b a, R.add_comm (-(a * b)), R.add_neg_cancel]
        | succ j1 =>
          cases j1 with
          | zero =>
            simp only [rotBasis, ↓reduceIte]
            rw [Ell2.inner_add_left, Ell2.inner_add_right, Ell2.inner_add_right,
                Ell2.inner_smul_left, Ell2.inner_smul_right,
                Ell2.inner_smul_left, Ell2.inner_smul_right,
                Ell2.inner_smul_left, Ell2.inner_smul_right,
                Ell2.inner_smul_left, Ell2.inner_smul_right,
                stdBasis_orthonormal 0 0, stdBasis_orthonormal 0 1,
                stdBasis_orthonormal 1 0, stdBasis_orthonormal 1 1]
            simp only [↓reduceIte, Nat.zero_ne_one, Nat.one_ne_zero, R.mul_one, R.mul_zero, R.add_zero, R.zero_add]
            rw [R.neg_mul, R.mul_neg, R.neg_neg, R.add_comm, hab]
          | succ j2 =>
            have hne : (1 : Nat) ≠ j2 + 2 := by omega
            simp only [rotBasis, hne, ↓reduceIte]
            rw [Ell2.inner_add_left, Ell2.inner_smul_left, Ell2.inner_smul_left,
                stdBasis_orthonormal 0 (j2 + 2), stdBasis_orthonormal 1 (j2 + 2)]
            have h0 : (0 : Nat) ≠ j2 + 2 := by omega
            have h1 : (1 : Nat) ≠ j2 + 2 := by omega
            simp only [h0, h1, ↓reduceIte, R.mul_zero, R.add_zero]
      | succ i2 =>
        cases j with
        | zero =>
          have hne : i2 + 2 ≠ 0 := by omega
          simp only [rotBasis, hne, ↓reduceIte]
          rw [Ell2.inner_add_right, Ell2.inner_smul_right, Ell2.inner_smul_right,
              stdBasis_orthonormal (i2 + 2) 0, stdBasis_orthonormal (i2 + 2) 1]
          have h0 : i2 + 2 ≠ 0 := by omega
          have h1 : i2 + 2 ≠ 1 := by omega
          simp only [h0, h1, ↓reduceIte, R.mul_zero, R.add_zero]
        | succ j1 =>
          cases j1 with
          | zero =>
            have hne : i2 + 2 ≠ 1 := by omega
            simp only [rotBasis, hne, ↓reduceIte]
            rw [Ell2.inner_add_right, Ell2.inner_smul_right, Ell2.inner_smul_right,
                stdBasis_orthonormal (i2 + 2) 0, stdBasis_orthonormal (i2 + 2) 1]
            have h0 : i2 + 2 ≠ 0 := by omega
            have h1 : i2 + 2 ≠ 1 := by omega
            simp only [h0, h1, ↓reduceIte, R.mul_zero, R.add_zero]
          | succ j2 =>
            exact stdBasis_orthonormal (i2 + 2) (j2 + 2)
  · -- Completeness
    intro x hx
    apply stdBasis_complete
    intro k
    have h0 : a * x.val 0 + b * x.val 1 = 0 := by
      have := hx 0
      simp only [rotBasis, Ell2.inner_add_right, Ell2.inner_smul_right,
                 Ell2.inner_stdBasis_right] at this
      exact this
    have h1 : (-b) * x.val 0 + a * x.val 1 = 0 := by
      have := hx 1
      simp only [rotBasis, Ell2.inner_add_right, Ell2.inner_smul_right,
                 Ell2.inner_stdBasis_right] at this
      exact this
    cases k with
    | zero =>
      rw [Ell2.inner_stdBasis_right]
      -- a * h0 - b * h1 = (a^2 + b^2) * x_0 = x_0
      have hcomb : a * (a * x.val 0 + b * x.val 1) + (-b) * ((-b) * x.val 0 + a * x.val 1) = 0 := by
        rw [h0, h1, R.mul_zero, R.mul_zero, R.add_zero]
      have hlhs : a * (a * x.val 0 + b * x.val 1) + (-b) * ((-b) * x.val 0 + a * x.val 1) =
          (a * a + b * b) * x.val 0 := by
        rw [R.left_distrib, R.left_distrib,
            ← R.mul_assoc a a, ← R.mul_assoc a b, ← R.mul_assoc (-b) (-b), ← R.mul_assoc (-b) a,
            R.neg_mul b (-b), R.mul_neg b b, R.neg_neg, R.neg_mul b a, R.mul_comm b a,
            R.neg_mul (a * b),
            R.add_assoc (a * a * x.val 0), ← R.add_assoc (a * b * x.val 1) (b * b * x.val 0),
            R.add_comm (a * b * x.val 1) (b * b * x.val 0),
            R.add_assoc (b * b * x.val 0), R.add_neg_cancel, R.add_zero,
            ← R.right_distrib]
      rw [hlhs, hab, R.one_mul] at hcomb
      exact hcomb
    | succ k1 =>
      cases k1 with
      | zero =>
        rw [Ell2.inner_stdBasis_right]
        have hcomb : b * (a * x.val 0 + b * x.val 1) + a * ((-b) * x.val 0 + a * x.val 1) = 0 := by
          rw [h0, h1, R.mul_zero, R.mul_zero, R.add_zero]
        have hlhs : b * (a * x.val 0 + b * x.val 1) + a * ((-b) * x.val 0 + a * x.val 1) =
            (a * a + b * b) * x.val 1 := by
          rw [R.left_distrib, R.left_distrib,
              ← R.mul_assoc b a, ← R.mul_assoc b b, ← R.mul_assoc a (-b), ← R.mul_assoc a a,
              R.mul_neg a b, R.mul_comm b a, R.neg_mul (a * b),
              R.add_comm (a * b * x.val 0) (b * b * x.val 1),
              R.add_assoc (b * b * x.val 1), ← R.add_assoc (a * b * x.val 0) (-(a * b * x.val 0)),
              R.add_neg_cancel, R.zero_add, ← R.right_distrib, R.add_comm (b * b)]
        rw [hlhs, hab, R.one_mul] at hcomb
        exact hcomb
      | succ k2 =>
        exact hx (k2 + 2)
  · -- Naturality: f_i * f_j = 0 for i ≠ j
    intro i j hij
    have hnat : ∀ p q : Nat, p ≠ q → counterexampleAlgebra.mul (stdBasis p) (stdBasis q) = 0 :=
      counterexampleAlgebra.natBasis_natural
    have hmul01 : counterexampleAlgebra.mul (rotBasis a b 0) (rotBasis a b 1) = 0 := by
      apply Ell2.ext; intro m
      cases m with
      | zero =>
        change R.invPow2 1 * ((a * 1 + b * 0) * ((-b) * 1 + a * 0) + (a * 0 + b * 1) * ((-b) * 0 + a * 1)) = 0
        simp only [R.mul_one, R.mul_zero, R.add_zero, R.zero_add]
        rw [R.mul_neg, R.mul_comm b a, R.add_comm (-(a * b)), R.add_neg_cancel, R.mul_zero]
      | succ m' =>
        change R.invPow2 (m' + 2) *
          ((a * (if m' + 2 = 0 then 1 else 0) + b * (if m' + 2 = 1 then 1 else 0)) *
           ((-b) * (if m' + 2 = 0 then 1 else 0) + a * (if m' + 2 = 1 then 1 else 0))) = 0
        have h0 : m' + 2 ≠ 0 := by omega
        have h1 : m' + 2 ≠ 1 := by omega
        simp only [h0, h1, ↓reduceIte, R.mul_zero, R.add_zero]
    have hmul0k : ∀ k : Nat, counterexampleAlgebra.mul (rotBasis a b 0) (stdBasis (k + 2)) = 0 := fun k => by
      simp only [rotBasis]
      rw [counterexampleAlgebra.mul_add_left, counterexampleAlgebra.mul_smul_left,
          counterexampleAlgebra.mul_smul_left, hnat 0 (k + 2) (by omega), hnat 1 (k + 2) (by omega)]
      exact Ell2.ext fun _ => by change a * 0 + b * 0 = 0; rw [R.mul_zero, R.mul_zero, R.add_zero]
    have hmul1k : ∀ k : Nat, counterexampleAlgebra.mul (rotBasis a b 1) (stdBasis (k + 2)) = 0 := fun k => by
      simp only [rotBasis]
      rw [counterexampleAlgebra.mul_add_left, counterexampleAlgebra.mul_smul_left,
          counterexampleAlgebra.mul_smul_left, hnat 0 (k + 2) (by omega), hnat 1 (k + 2) (by omega)]
      exact Ell2.ext fun _ => by change (-b) * 0 + a * 0 = 0; rw [R.mul_zero, R.mul_zero, R.add_zero]
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hij
      | succ j1 =>
        cases j1 with
        | zero => exact hmul01
        | succ j2 => exact hmul0k j2
    | succ i1 =>
      cases i1 with
      | zero =>
        cases j with
        | zero => rw [counterexampleAlgebra.mul_comm]; exact hmul01
        | succ j1 =>
          cases j1 with
          | zero => exact absurd rfl hij
          | succ j2 => exact hmul1k j2
      | succ i2 =>
        cases j with
        | zero => rw [counterexampleAlgebra.mul_comm]; exact hmul0k i2
        | succ j1 =>
          cases j1 with
          | zero => rw [counterexampleAlgebra.mul_comm]; exact hmul1k i2
          | succ j2 => exact hnat (i2 + 2) (j2 + 2) hij

theorem rotBasis_not_equiv_std {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    ¬ BasisEquiv stdBasis (rotBasis a b) := by
  rintro ⟨π, _, hπ⟩
  obtain ⟨ε, _, h0⟩ := hπ 0
  have hv0 := congrArg (fun v : Ell2 => v.val 0) h0
  have hv1 := congrArg (fun v : Ell2 => v.val 1) h0
  change a * 1 + b * 0 = ε * (if 0 = π 0 then 1 else 0) at hv0
  change a * 0 + b * 1 = ε * (if 1 = π 0 then 1 else 0) at hv1
  rw [R.mul_one, R.mul_zero, R.add_zero] at hv0
  rw [R.mul_zero, R.mul_one, R.zero_add] at hv1
  by_cases hpi : 0 = π 0
  · have hpi1 : 1 ≠ π 0 := by omega
    simp only [hpi1, ↓reduceIte, R.mul_zero] at hv1
    exact hb hv1
  · simp only [hpi, ↓reduceIte, R.mul_zero] at hv0
    exact ha hv0

-- Explicit rational Pythagorean basis: a = 3/5, b = 4/5
def qThreeFifths : Q := Q.mk 3 5 (by decide)
def qFourFifths : Q := Q.mk 4 5 (by decide)

def pythagBasis : Nat → Ell2 := rotBasis (R.ofQ qThreeFifths) (R.ofQ qFourFifths)

theorem pythagBasis_sq_sum :
    R.ofQ qThreeFifths * R.ofQ qThreeFifths + R.ofQ qFourFifths * R.ofQ qFourFifths = 1 := by
  rw [← R.ofQ_mul, ← R.ofQ_mul, ← R.ofQ_add]
  congr 1
  exact Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add PreQ.mul; decide)

theorem pythagBasis_is_natural_orthonormal :
    IsNaturalOrthonormalBasis counterexampleAlgebra pythagBasis :=
  rotBasis_is_natural_orthonormal pythagBasis_sq_sum

theorem pythagBasis_not_equiv :
    ¬ BasisEquiv counterexampleAlgebra.natBasis pythagBasis := by
  apply rotBasis_not_equiv_std
  · intro h
    have hlt : (0 : Q) < qThreeFifths :=
      ⟨by change (0 : Int) * 5 ≤ 3 * 1; decide, fun heq => by
        have := Quotient.exact heq; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩
    exact (R.ofQ_lt.mpr hlt).2 h.symm
  · intro h
    have hlt : (0 : Q) < qFourFifths :=
      ⟨by change (0 : Int) * 5 ≤ 4 * 1; decide, fun heq => by
        have := Quotient.exact heq; change PreQ.equiv _ _ at this; unfold PreQ.equiv at this; revert this; decide⟩
    exact (R.ofQ_lt.mpr hlt).2 h.symm

/-- Complete negative resolution of Question 46 (Part 1) of arXiv:2610.22248. -/
theorem question46_part1_negative :
    ∃ A : HilbertEvolutionAlgebra,
      DenseSquare A ∧
      (∀ x : Ell2, (∀ y : Ell2, A.mul x y = 0) → x = 0) ∧
      ∃ f : Nat → Ell2, IsNaturalOrthonormalBasis A f ∧ ¬ BasisEquiv A.natBasis f :=
  ⟨counterexampleAlgebra, counterexample_dense_square, counterexample_annihilator_zero,
   pythagBasis, pythagBasis_is_natural_orthonormal, pythagBasis_not_equiv⟩

/-! ## Section 7: Positive Uniqueness Theorem (`L1Independent` ⇒ Unique Natural Orthonormal Basis) -/

/-- Exact ℓ¹-linear independence of {e_n²} (injectivity of the multiplication-envelope operator T : ℓ¹ → ℓ²). -/
def L1Independent (A : HilbertEvolutionAlgebra) : Prop :=
  ∀ a : Nat → R, AbsSummable a →
    (∀ k : Nat, tsum (fun n => a n * (A.mul (stdBasis n) (stdBasis n)).val k) = 0) →
    ∀ n : Nat, a n = 0

theorem Ell2.trunc_zero (x : Ell2) : Ell2.trunc x 0 = 0 :=
  Ell2.ext fun _ => by simp only [Ell2.trunc, Nat.not_lt_zero, ↓reduceIte]; rfl

theorem Ell2.trunc_succ (x : Ell2) (N : Nat) :
    Ell2.trunc x (N + 1) = Ell2.trunc x N + Ell2.smul (x.val N) (stdBasis N) := by
  apply Ell2.ext; intro n
  change (if n < N + 1 then x.val n else 0) = (if n < N then x.val n else 0) + x.val N * (if n = N then 1 else 0)
  by_cases hn : n < N
  · have hn1 : n < N + 1 := by omega
    have hne : n ≠ N := by omega
    simp only [hn, hn1, hne, ↓reduceIte, R.mul_zero, R.add_zero]
  · by_cases heq : n = N
    · subst heq
      have hlt : n < n + 1 := Nat.lt_succ_self n
      simp only [Nat.lt_irrefl, hlt, ↓reduceIte, R.mul_one, R.zero_add]
    · have hnot : ¬ (n < N + 1) := by omega
      simp only [hn, heq, hnot, ↓reduceIte, R.mul_zero, R.add_zero]

theorem Ell2.trunc_normSq_le (x : Ell2) (N : Nat) : Ell2.normSq (Ell2.trunc x N) ≤ Ell2.normSq x := by
  apply tsum_le_tsum (Ell2.trunc x N).sq_summable.absSummable x.sq_summable.absSummable
  intro n
  change (if n < N then x.val n else 0) * (if n < N then x.val n else 0) ≤ x.val n * x.val n
  by_cases h : n < N
  · simp only [h, ↓reduceIte]; exact R.le_refl _
  · simp only [h, ↓reduceIte, R.mul_zero]; exact R.sq_nonneg _

theorem mul_trunc_stdBasis_zero (A : HilbertEvolutionAlgebra) (hstd : A.natBasis = stdBasis)
    (x : Ell2) (N : Nat) : A.mul (Ell2.trunc x N) (stdBasis N) = 0 := by
  have hnat : ∀ i j, i ≠ j → A.mul (stdBasis i) (stdBasis j) = 0 := by
    intro i j hij; rw [← hstd]; exact A.natBasis_natural i j hij
  suffices h : ∀ M : Nat, M ≤ N → A.mul (Ell2.trunc x M) (stdBasis N) = 0 from h N (Nat.le_refl N)
  intro M hMN
  induction M with
  | zero => rw [Ell2.trunc_zero, A.mul_zero_left]
  | succ m ih =>
    rw [Ell2.trunc_succ, A.mul_add_left, ih (by omega), A.mul_smul_left, hnat m N (by omega)]
    exact Ell2.ext fun _ => by change 0 + x.val m * 0 = 0; rw [R.mul_zero, R.add_zero]

theorem mul_trunc_eq_partialSum (A : HilbertEvolutionAlgebra) (hstd : A.natBasis = stdBasis)
    (x y : Ell2) (N k : Nat) :
    (A.mul (Ell2.trunc x N) (Ell2.trunc y N)).val k =
      partialSum (fun n => (x.val n * y.val n) * (A.mul (stdBasis n) (stdBasis n)).val k) N := by
  induction N with
  | zero =>
    rw [Ell2.trunc_zero, A.mul_zero_left]; rfl
  | succ m ih =>
    rw [Ell2.trunc_succ x m, Ell2.trunc_succ y m, A.mul_add_left, A.mul_add_right, A.mul_add_right]
    have h1 : A.mul (Ell2.trunc x m) (Ell2.smul (y.val m) (stdBasis m)) = 0 := by
      rw [A.mul_smul_right, mul_trunc_stdBasis_zero A hstd x m]
      exact Ell2.ext fun _ => R.mul_zero _
    have h2 : A.mul (Ell2.smul (x.val m) (stdBasis m)) (Ell2.trunc y m) = 0 := by
      rw [A.mul_comm, A.mul_smul_right, mul_trunc_stdBasis_zero A hstd y m]
      exact Ell2.ext fun _ => R.mul_zero _
    rw [h1, h2, A.mul_smul_left, A.mul_smul_right]
    change ((A.mul (Ell2.trunc x m) (Ell2.trunc y m)).val k + 0) +
           (0 + x.val m * (y.val m * (A.mul (stdBasis m) (stdBasis m)).val k)) =
           partialSum (fun n => (x.val n * y.val n) * (A.mul (stdBasis n) (stdBasis n)).val k) m +
           (x.val m * y.val m) * (A.mul (stdBasis m) (stdBasis m)).val k
    rw [R.add_zero, R.zero_add, ← R.mul_assoc, ih]

theorem Ell2.tendsto_coord {s : Nat → Ell2} {L : Ell2} (hs : Ell2Tendsto s L) (k : Nat) :
    TendstoR (fun n => (s n).val k) (L.val k) := fun ε hε => by
  obtain ⟨N, hN⟩ := hs (ε * ε) (R.mul_pos hε hε)
  refine ⟨N, fun n hn => ?_⟩
  have hsq : ((s n).val k - L.val k) * ((s n).val k - L.val k) < ε * ε :=
    R.lt_of_le_of_lt (Ell2.coord_sq_le_normSq (s n - L) k) (hN n hn)
  apply Classical.byContradiction
  intro hnot
  have hge : ε ≤ R.abs ((s n).val k - L.val k) := by
    rcases R.le_total ε (R.abs ((s n).val k - L.val k)) with h1 | h2
    · exact h1
    · by_cases heq : R.abs ((s n).val k - L.val k) = ε
      · rw [heq]; exact R.le_refl ε
      · exact absurd ⟨h2, heq⟩ hnot
  have hsq_ge : ε * ε ≤ ((s n).val k - L.val k) * ((s n).val k - L.val k) := by
    have h1 := R.mul_le_mul_of_nonneg_right hge hε.1
    have h2 := R.mul_le_mul_of_nonneg_left hge (R.abs_nonneg ((s n).val k - L.val k))
    have h3 := R.le_trans h1 h2
    rwa [← R.abs_mul, R.abs_of_nonneg (R.sq_nonneg _)] at h3
  exact R.not_lt_of_ge hsq_ge hsq

theorem Ell2.normSq_add_le (x y : Ell2) :
    Ell2.normSq (x + y) ≤ 2 * (Ell2.normSq x + Ell2.normSq y) := by
  have hts : tsum (fun n => (x.val n + y.val n) * (x.val n + y.val n)) ≤
      tsum (fun n => 2 * (x.val n * x.val n + y.val n * y.val n)) :=
    tsum_le_tsum (x + y).sq_summable.absSummable
      (NonnegSummable.smul R.zero_lt_two.1 (NonnegSummable.add x.sq_summable y.sq_summable)).absSummable
      (fun n => R.add_sq_le_two_sq (x.val n) (y.val n))
  rw [tsum_smul 2 (NonnegSummable.add x.sq_summable y.sq_summable).absSummable,
      tsum_add x.sq_summable.absSummable y.sq_summable.absSummable] at hts
  exact hts

theorem HilbertEvolutionAlgebra.mul_sub_left (A : HilbertEvolutionAlgebra) (x y z : Ell2) :
    A.mul (x - y) z = A.mul x z - A.mul y z := by
  have hneg : -y = Ell2.smul (-1) y := Ell2.ext fun n => by
    change -y.val n = (-1) * y.val n; rw [R.neg_mul, R.one_mul]
  change A.mul (x + (-y)) z = A.mul x z + (-(A.mul y z))
  rw [A.mul_add_left, hneg, A.mul_smul_left]
  congr 1; apply Ell2.ext; intro n
  change (-1) * (A.mul y z).val n = -(A.mul y z).val n; rw [R.neg_mul, R.one_mul]

theorem HilbertEvolutionAlgebra.mul_sub_right (A : HilbertEvolutionAlgebra) (x y z : Ell2) :
    A.mul x (y - z) = A.mul x y - A.mul x z := by
  rw [A.mul_comm, A.mul_sub_left, A.mul_comm y x, A.mul_comm z x]

/-- Fundamental coordinate expansion: (x * y)_k = ∑_n (x_n y_n) (e_n²)_k. -/
theorem mul_coord_eq_tsum (A : HilbertEvolutionAlgebra) (hstd : A.natBasis = stdBasis)
    (x y : Ell2) (k : Nat) :
    (A.mul x y).val k =
      tsum (fun n => (x.val n * y.val n) * (A.mul (stdBasis n) (stdBasis n)).val k) := by
  symm; apply tsum_eq_of_tendsto
  have hps : partialSum (fun n => (x.val n * y.val n) * (A.mul (stdBasis n) (stdBasis n)).val k) =
      fun N => (A.mul (Ell2.trunc x N) (Ell2.trunc y N)).val k :=
    funext fun N => (mul_trunc_eq_partialSum A hstd x y N k).symm
  rw [hps]
  apply Ell2.tendsto_coord (L := A.mul x y)
  intro ε hε
  obtain ⟨C, hCnn, hC⟩ := A.mul_bounded
  -- Bound normSq (mul (trunc x N) (trunc y N) - mul x y)
  -- = normSq (mul (trunc x N - x) (trunc y N) + mul x (trunc y N - y))
  -- ≤ 2 * (C * normSq (trunc x N - x) * normSq y + C * normSq x * normSq (trunc y N - y))
  let M : R := 2 * (C * (Ell2.normSq x + Ell2.normSq y)) + 1
  have hMpos : 0 < M := by
    have hnn : 0 ≤ 2 * (C * (Ell2.normSq x + Ell2.normSq y)) :=
      R.mul_nonneg R.zero_lt_two.1 (R.mul_nonneg hCnn
        (by have := R.add_le_add (Ell2.normSq_nonneg x) (Ell2.normSq_nonneg y); rwa [R.add_zero] at this))
    have h1 := R.add_lt_add_left R.zero_lt_one (2 * (C * (Ell2.normSq x + Ell2.normSq y)))
    rw [R.add_zero] at h1
    exact R.lt_of_le_of_lt hnn h1
  let δ : R := (ε * R.inv 2) * R.inv M
  have hδpos : 0 < δ := R.mul_pos (R.half_pos hε) (R.inv_pos hMpos)
  obtain ⟨N1, hN1⟩ := Ell2.trunc_tendsto x δ hδpos
  obtain ⟨N2, hN2⟩ := Ell2.trunc_tendsto y δ hδpos
  refine ⟨max N1 N2, fun N hN => ?_⟩
  have hsplit : A.mul (Ell2.trunc x N) (Ell2.trunc y N) - A.mul x y =
      A.mul (Ell2.trunc x N - x) (Ell2.trunc y N) + A.mul x (Ell2.trunc y N - y) := by
    rw [A.mul_sub_left, A.mul_sub_right]
    apply Ell2.ext; intro j
    change (A.mul (Ell2.trunc x N) (Ell2.trunc y N)).val j - (A.mul x y).val j =
           ((A.mul (Ell2.trunc x N) (Ell2.trunc y N)).val j - (A.mul x (Ell2.trunc y N)).val j) +
           ((A.mul x (Ell2.trunc y N)).val j - (A.mul x y).val j)
    rw [R.sub_eq_add_neg, R.sub_eq_add_neg, R.sub_eq_add_neg, R.add_assoc,
        ← R.add_assoc (-(A.mul x (Ell2.trunc y N)).val j),
        R.add_comm (-(A.mul x (Ell2.trunc y N)).val j), R.add_neg_cancel, R.zero_add]
  rw [hsplit]
  have h1 := Ell2.normSq_add_le (A.mul (Ell2.trunc x N - x) (Ell2.trunc y N)) (A.mul x (Ell2.trunc y N - y))
  have h2 := hC (Ell2.trunc x N - x) (Ell2.trunc y N)
  have h3 := hC x (Ell2.trunc y N - y)
  have htx : Ell2.normSq (Ell2.trunc x N - x) ≤ δ := (hN1 N (Nat.le_trans (Nat.le_max_left _ _) hN)).1
  have hty : Ell2.normSq (Ell2.trunc y N - y) ≤ δ := (hN2 N (Nat.le_trans (Nat.le_max_right _ _) hN)).1
  have h2' : C * Ell2.normSq (Ell2.trunc x N - x) * Ell2.normSq (Ell2.trunc y N) ≤
      (C * Ell2.normSq y) * δ := by
    have s1 := R.mul_le_mul_of_nonneg_left (Ell2.trunc_normSq_le y N)
      (R.mul_nonneg hCnn (Ell2.normSq_nonneg (Ell2.trunc x N - x)))
    have s2 := R.mul_le_mul_of_nonneg_right (R.mul_le_mul_of_nonneg_left htx hCnn) (Ell2.normSq_nonneg y)
    have s3 : C * δ * Ell2.normSq y = (C * Ell2.normSq y) * δ := by
      rw [R.mul_assoc, R.mul_comm δ (Ell2.normSq y), ← R.mul_assoc]
    rw [s3] at s2
    exact R.le_trans s1 s2
  have h3' : C * Ell2.normSq x * Ell2.normSq (Ell2.trunc y N - y) ≤ (C * Ell2.normSq x) * δ :=
    R.mul_le_mul_of_nonneg_left hty (R.mul_nonneg hCnn (Ell2.normSq_nonneg x))
  have hsum : Ell2.normSq (A.mul (Ell2.trunc x N - x) (Ell2.trunc y N)) +
              Ell2.normSq (A.mul x (Ell2.trunc y N - y)) ≤
      (C * (Ell2.normSq x + Ell2.normSq y)) * δ := by
    have s := R.add_le_add (R.le_trans h2 h2') (R.le_trans h3 h3')
    rw [← R.right_distrib, ← R.left_distrib, R.add_comm (Ell2.normSq y)] at s
    exact s
  have hmul2 := R.mul_le_mul_of_nonneg_left hsum R.zero_lt_two.1
  rw [← R.mul_assoc] at hmul2
  have hleM : (2 * (C * (Ell2.normSq x + Ell2.normSq y))) * δ ≤ M * δ := by
    have hltM : 2 * (C * (Ell2.normSq x + Ell2.normSq y)) ≤ M := by
      have := R.add_le_add_left R.zero_lt_one.1 (2 * (C * (Ell2.normSq x + Ell2.normSq y)))
      rwa [R.add_zero] at this
    exact R.mul_le_mul_of_nonneg_right hltM hδpos.1
  have hMδ : M * δ = ε * R.inv 2 := by
    dsimp [δ]; rw [R.mul_comm M, R.mul_assoc, R.inv_mul_cancel (Ne.symm hMpos.2), R.mul_one]
  have hhalf_lt : ε * R.inv 2 < ε := by
    have := R.add_lt_add_left (R.half_pos hε) (ε * R.inv 2)
    rwa [R.add_zero, R.half_add_half] at this
  exact R.lt_of_le_of_lt (R.le_trans h1 (R.le_trans hmul2 (hMδ ▸ hleM))) hhalf_lt

/-- Sharp Positive Uniqueness Theorem: if {e_n²} is ℓ¹-linearly independent (T : ℓ¹ → ℓ² injective),
    then the natural orthonormal basis is unique up to permutation and unimodular (±1) scalars. -/
theorem unique_natural_basis_of_L1Independent (A : HilbertEvolutionAlgebra)
    (hstd : A.natBasis = stdBasis) (hind : L1Independent A)
    (f : Nat → Ell2) (hf : IsNaturalOrthonormalBasis A f) :
    BasisEquiv stdBasis f := by
  obtain ⟨hortho, hcomp, hnat⟩ := hf
  -- Step 1: Disjoint supports: for i ≠ j and all n, (f i).val n * (f j).val n = 0
  have hdisj : ∀ i j : Nat, i ≠ j → ∀ n : Nat, (f i).val n * (f j).val n = 0 := by
    intro i j hij
    apply hind (fun n => (f i).val n * (f j).val n) (Ell2.mul_absSummable (f i) (f j))
    intro k
    rw [← mul_coord_eq_tsum A hstd (f i) (f j) k, hnat i j hij]
    rfl
  -- Step 2: Every f i has a nonzero coordinate
  have hex_nz : ∀ i : Nat, ∃ n : Nat, (f i).val n ≠ 0 := fun i => by
    apply Classical.byContradiction
    intro hno
    have hf0 : f i = 0 := Ell2.ext fun n => Classical.byContradiction fun hne => hno ⟨n, hne⟩
    have h1 : Ell2.inner (f i) (f i) = 1 := by rw [hortho i i]; simp only [↓reduceIte]
    rw [hf0, Ell2.inner_zero_left] at h1
    exact R.zero_lt_one.2 h1
  -- Step 3: Uniqueness of nonzero coordinate of f i
  have huniq : ∀ i a b : Nat, (f i).val a ≠ 0 → (f i).val b ≠ 0 → a = b := by
    intro i a b ha hb
    apply Classical.byContradiction
    intro hab
    -- Define v = (f i)_b • e_a - (f i)_a • e_b
    let v : Ell2 := Ell2.smul ((f i).val b) (stdBasis a) - Ell2.smul ((f i).val a) (stdBasis b)
    have hv_ortho : ∀ j : Nat, Ell2.inner v (f j) = 0 := fun j => by
      change Ell2.inner (Ell2.smul ((f i).val b) (stdBasis a) - Ell2.smul ((f i).val a) (stdBasis b)) (f j) = 0
      rw [Ell2.inner_sub_left, Ell2.inner_smul_left, Ell2.inner_smul_left,
          Ell2.inner_stdBasis_left, Ell2.inner_stdBasis_left]
      by_cases hji : j = i
      · subst hji; rw [R.mul_comm ((f j).val b), R.sub_self]
      · have hja : (f j).val a = 0 := by
          rcases R.mul_eq_zero.mp (hdisj i j (Ne.symm hji) a) with h0 | h0
          · exact absurd h0 ha
          · exact h0
        have hjb : (f j).val b = 0 := by
          rcases R.mul_eq_zero.mp (hdisj i j (Ne.symm hji) b) with h0 | h0
          · exact absurd h0 hb
          · exact h0
        rw [hja, hjb, R.mul_zero, R.mul_zero, R.sub_self]
    have hv0 : v = 0 := hcomp v hv_ortho
    have hva := congrArg (fun u : Ell2 => u.val a) hv0
    change (f i).val b * (if a = a then (1 : R) else 0) - (f i).val a * (if a = b then 1 else 0) = 0 at hva
    simp only [hab, ↓reduceIte, R.mul_one, R.mul_zero, R.sub_eq_add_neg, R.neg_zero, R.add_zero] at hva
    exact hb hva
  -- Step 4: Define π(i) as the unique nonzero coordinate of f i
  let π : Nat → Nat := fun i => Classical.choose (hex_nz i)
  have hπ_nz : ∀ i : Nat, (f i).val (π i) ≠ 0 := fun i => Classical.choose_spec (hex_nz i)
  have hf_eq : ∀ i : Nat, f i = Ell2.smul ((f i).val (π i)) (stdBasis (π i)) := fun i => by
    apply Ell2.ext; intro n
    change (f i).val n = (f i).val (π i) * (if n = π i then 1 else 0)
    by_cases hn : n = π i
    · subst hn; simp only [↓reduceIte, R.mul_one]
    · simp only [hn, ↓reduceIte, R.mul_zero]
      exact Classical.byContradiction fun hne => hn (huniq i n (π i) hne (hπ_nz i))
  refine ⟨π, ⟨?_, ?_⟩, fun i => ⟨(f i).val (π i), ?_, hf_eq i⟩⟩
  · -- Injectivity of π
    intro i j hij
    apply Classical.byContradiction
    intro hne
    have h0 := hdisj i j hne (π i)
    rw [hij] at h0
    rcases R.mul_eq_zero.mp h0 with hi0 | hj0
    · exact hπ_nz i (hij ▸ hi0)
    · exact hπ_nz j hj0
  · -- Surjectivity of π
    intro n
    apply Classical.byContradiction
    intro hno
    have horth : ∀ i : Nat, Ell2.inner (stdBasis n) (f i) = 0 := fun i => by
      rw [Ell2.inner_stdBasis_left]
      exact Classical.byContradiction fun hne => hno ⟨i, (huniq i n (π i) hne (hπ_nz i)).symm⟩
    have h0 : stdBasis n = 0 := hcomp (stdBasis n) horth
    have hn1 := congrArg (fun u : Ell2 => u.val n) h0
    change (if n = n then (1 : R) else 0) = 0 at hn1
    simp only [↓reduceIte] at hn1
    exact R.zero_lt_one.2 hn1.symm
  · -- Unimodular scalar: ((f i).val (π i))^2 = 1
    have h1 : Ell2.normSq (f i) = 1 := by unfold Ell2.normSq; rw [hortho i i]; simp only [↓reduceIte]
    rw [hf_eq i, Ell2.normSq_smul] at h1
    have hstd1 : Ell2.normSq (stdBasis (π i)) = 1 := by
      unfold Ell2.normSq; rw [stdBasis_orthonormal]; simp only [↓reduceIte]
    rwa [hstd1, R.mul_one] at h1

/-! ## Section 8: Question 46 (Part 2) — Bounded Automorphisms & Bounded Derivations -/

structure BoundedLinear where
  toFun : Ell2 → Ell2
  map_add : ∀ x y : Ell2, toFun (x + y) = toFun x + toFun y
  map_smul : ∀ c : R, ∀ x : Ell2, toFun (Ell2.smul c x) = Ell2.smul c (toFun x)
  bounded : ∃ M : R, 0 ≤ M ∧ ∀ x : Ell2, Ell2.normSq (toFun x) ≤ M * Ell2.normSq x

theorem BoundedLinear.map_zero (L : BoundedLinear) : L.toFun 0 = 0 := by
  have h0 : (0 : Ell2) = Ell2.smul 0 0 := Ell2.ext fun _ => (R.zero_mul 0).symm
  have h1 := L.map_smul 0 0
  rw [← h0] at h1
  rw [h1]; exact Ell2.ext fun _ => R.zero_mul _

theorem BoundedLinear.map_sub (L : BoundedLinear) (x y : Ell2) :
    L.toFun (x - y) = L.toFun x - L.toFun y := by
  have hneg : -y = Ell2.smul (-1) y := Ell2.ext fun n => by
    change -y.val n = (-1) * y.val n; rw [R.neg_mul, R.one_mul]
  change L.toFun (x + (-y)) = L.toFun x + (-(L.toFun y))
  rw [L.map_add, hneg, L.map_smul]
  congr 1; apply Ell2.ext; intro n
  change (-1) * (L.toFun y).val n = -(L.toFun y).val n; rw [R.neg_mul, R.one_mul]

theorem BoundedLinear.trunc_tendsto (L : BoundedLinear) (x : Ell2) :
    Ell2Tendsto (fun N => L.toFun (Ell2.trunc x N)) (L.toFun x) := fun ε hε => by
  obtain ⟨M, hMnn, hM⟩ := L.bounded
  have hM1 : 0 < M + 1 := by
    have := R.add_lt_add_left R.zero_lt_one M; rw [R.add_zero] at this
    exact R.lt_of_le_of_lt hMnn this
  obtain ⟨N, hN⟩ := Ell2.trunc_tendsto x (ε * R.inv (M + 1)) (R.mul_pos hε (R.inv_pos hM1))
  refine ⟨N, fun n hn => ?_⟩
  rw [← L.map_sub]
  have h1 := hM (Ell2.trunc x n - x)
  have hle : M ≤ M + 1 := by have := R.add_le_add_left R.zero_lt_one.1 M; rwa [R.add_zero] at this
  have h2 := R.mul_le_mul_of_nonneg_right hle (Ell2.normSq_nonneg (Ell2.trunc x n - x))
  have h3 := R.mul_lt_mul_of_pos_left (hN n hn) hM1
  rw [R.mul_comm (M + 1) (ε * R.inv (M + 1)), R.mul_assoc,
      R.inv_mul_cancel (Ne.symm hM1.2), R.mul_one] at h3
  exact R.lt_of_le_of_lt (R.le_trans h1 h2) h3

theorem BoundedLinear.trunc_coord_eq_partialSum (L : BoundedLinear) (x : Ell2) (N k : Nat) :
    (L.toFun (Ell2.trunc x N)).val k = partialSum (fun n => x.val n * (L.toFun (stdBasis n)).val k) N := by
  induction N with
  | zero => rw [Ell2.trunc_zero, L.map_zero]; rfl
  | succ m ih =>
    rw [Ell2.trunc_succ, L.map_add, L.map_smul]
    change (L.toFun (Ell2.trunc x m)).val k + x.val m * (L.toFun (stdBasis m)).val k =
           partialSum (fun n => x.val n * (L.toFun (stdBasis n)).val k) m + x.val m * (L.toFun (stdBasis m)).val k
    rw [ih]

theorem BoundedLinear.coord_zero_of_basis_coord_zero (L : BoundedLinear) (k : Nat)
    (h : ∀ n : Nat, (L.toFun (stdBasis n)).val k = 0) (x : Ell2) :
    (L.toFun x).val k = 0 := by
  have ht := Ell2.tendsto_coord (L.trunc_tendsto x) k
  have hzero : (fun N => (L.toFun (Ell2.trunc x N)).val k) = fun _ => 0 := by
    funext N
    rw [L.trunc_coord_eq_partialSum]
    have hf : (fun n => x.val n * (L.toFun (stdBasis n)).val k) = fun _ => 0 :=
      funext fun n => by rw [h n, R.mul_zero]
    rw [hf, partialSum_zero]
  rw [hzero] at ht
  exact R.tendsto_unique ht (fun ε hε => ⟨0, fun _ _ => by rw [R.sub_self, R.abs_zero]; exact hε⟩)

structure BoundedAuto (A : HilbertEvolutionAlgebra) extends BoundedLinear where
  bijective : Bijective toFun
  map_mul : ∀ x y : Ell2, toFun (A.mul x y) = A.mul (toFun x) (toFun y)

/-- Question 46 (Part 2): Every bounded algebra automorphism of an ℓ¹-independent Hilbert evolution algebra is monomial. -/
theorem bounded_automorphism_monomial (A : HilbertEvolutionAlgebra)
    (hstd : A.natBasis = stdBasis) (hind : L1Independent A) (φ : BoundedAuto A) :
    ∃ σ : Nat → Nat, Bijective σ ∧
      ∀ n : Nat, ∃ c : R, c ≠ 0 ∧ φ.toFun (stdBasis n) = Ell2.smul c (stdBasis (σ n)) := by
  have hnat : ∀ i j, i ≠ j → A.mul (stdBasis i) (stdBasis j) = 0 := by
    intro i j hij; rw [← hstd]; exact A.natBasis_natural i j hij
  -- Step 1: Disjoint supports of φ(e_i)
  have hdisj : ∀ i j : Nat, i ≠ j → ∀ k : Nat, (φ.toFun (stdBasis i)).val k * (φ.toFun (stdBasis j)).val k = 0 := by
    intro i j hij
    apply hind (fun k => (φ.toFun (stdBasis i)).val k * (φ.toFun (stdBasis j)).val k)
      (Ell2.mul_absSummable _ _)
    intro m
    rw [← mul_coord_eq_tsum A hstd _ _ m, ← φ.map_mul, hnat i j hij, φ.toBoundedLinear.map_zero]
    rfl
  -- Step 2: Each φ(e_i) is nonzero
  have hex_nz : ∀ i : Nat, ∃ k : Nat, (φ.toFun (stdBasis i)).val k ≠ 0 := fun i => by
    apply Classical.byContradiction
    intro hno
    have h0 : φ.toFun (stdBasis i) = 0 := Ell2.ext fun k => Classical.byContradiction fun hne => hno ⟨k, hne⟩
    have hinj := φ.bijective.1 (stdBasis i) 0 (by rw [h0, φ.toBoundedLinear.map_zero])
    have hi1 := congrArg (fun u : Ell2 => u.val i) hinj
    change (if i = i then (1 : R) else 0) = 0 at hi1
    simp only [↓reduceIte] at hi1
    exact R.zero_lt_one.2 hi1.symm
  -- Step 3: Each φ(e_i) has a unique nonzero coordinate
  have huniq : ∀ i a b : Nat, (φ.toFun (stdBasis i)).val a ≠ 0 → (φ.toFun (stdBasis i)).val b ≠ 0 → a = b := by
    intro i a b ha hb
    apply Classical.byContradiction
    intro hab
    -- For every j ≠ i, (φ e_j)_a = 0 and (φ e_j)_b = 0
    have hja : ∀ j : Nat, j ≠ i → (φ.toFun (stdBasis j)).val a = 0 := fun j hji => by
      rcases R.mul_eq_zero.mp (hdisj i j (Ne.symm hji) a) with h0 | h0
      · exact absurd h0 ha
      · exact h0
    have hjb : ∀ j : Nat, j ≠ i → (φ.toFun (stdBasis j)).val b = 0 := fun j hji => by
      rcases R.mul_eq_zero.mp (hdisj i j (Ne.symm hji) b) with h0 | h0
      · exact absurd h0 hb
      · exact h0
    -- For every x ∈ Ell2, (φ x)_a = x_i * (φ e_i)_a and (φ x)_b = x_i * (φ e_i)_b
    have hcoord_eq : ∀ (x : Ell2) (c : Nat), (∀ j, j ≠ i → (φ.toFun (stdBasis j)).val c = 0) →
        (φ.toFun x).val c = x.val i * (φ.toFun (stdBasis i)).val c := fun x c hc => by
      have ht := Ell2.tendsto_coord (φ.toBoundedLinear.trunc_tendsto x) c
      have hconst : TendstoR (fun N => (φ.toFun (Ell2.trunc x N)).val c)
          (x.val i * (φ.toFun (stdBasis i)).val c) := fun ε hε => by
        refine ⟨i + 1, fun N hN => ?_⟩
        dsimp only
        rw [φ.toBoundedLinear.trunc_coord_eq_partialSum]
        have hf : (fun n => x.val n * (φ.toFun (stdBasis n)).val c) =
            fun n => if n = i then x.val i * (φ.toFun (stdBasis i)).val c else 0 :=
          funext fun n => by
            by_cases hni : n = i
            · subst hni; simp only [↓reduceIte]
            · simp only [hni, ↓reduceIte, hc n hni, R.mul_zero]
        rw [hf, partialSum_single]
        have hlt : i < N := by omega
        simp only [hlt, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε
      exact R.tendsto_unique ht hconst
    -- Pick x with φ x = stdBasis a (by surjectivity of φ)
    obtain ⟨x, hx⟩ := φ.bijective.2 (stdBasis a)
    have hxa : (stdBasis a).val a = x.val i * (φ.toFun (stdBasis i)).val a := by
      rw [← hx]; exact hcoord_eq x a hja
    have hxb : (stdBasis a).val b = x.val i * (φ.toFun (stdBasis i)).val b := by
      rw [← hx]; exact hcoord_eq x b hjb
    have h1 : (1 : R) = x.val i * (φ.toFun (stdBasis i)).val a := by
      simpa only [stdBasis, ↓reduceIte] using hxa
    have h0 : (0 : R) = x.val i * (φ.toFun (stdBasis i)).val b := by
      have hba : b ≠ a := Ne.symm hab
      simpa only [stdBasis, hba, ↓reduceIte] using hxb
    rcases R.mul_eq_zero.mp h0.symm with hxi0 | hfb0
    · rw [hxi0, R.zero_mul] at h1; exact R.zero_lt_one.2 h1.symm
    · exact hb hfb0
  let σ : Nat → Nat := fun i => Classical.choose (hex_nz i)
  have hσ_nz : ∀ i : Nat, (φ.toFun (stdBasis i)).val (σ i) ≠ 0 := fun i => Classical.choose_spec (hex_nz i)
  have hφ_eq : ∀ i : Nat, φ.toFun (stdBasis i) = Ell2.smul ((φ.toFun (stdBasis i)).val (σ i)) (stdBasis (σ i)) :=
    fun i => Ell2.ext fun k => by
      change (φ.toFun (stdBasis i)).val k = (φ.toFun (stdBasis i)).val (σ i) * (if k = σ i then 1 else 0)
      by_cases hk : k = σ i
      · subst hk; simp only [↓reduceIte, R.mul_one]
      · simp only [hk, ↓reduceIte, R.mul_zero]
        exact Classical.byContradiction fun hne => hk (huniq i k (σ i) hne (hσ_nz i))
  refine ⟨σ, ⟨?_, ?_⟩, fun i => ⟨(φ.toFun (stdBasis i)).val (σ i), hσ_nz i, hφ_eq i⟩⟩
  · intro i j hij
    apply Classical.byContradiction; intro hne
    have h0 := hdisj i j hne (σ i)
    rw [hij] at h0
    rcases R.mul_eq_zero.mp h0 with hi0 | hj0
    · exact hσ_nz i (hij ▸ hi0)
    · exact hσ_nz j hj0
  · intro k
    apply Classical.byContradiction; intro hno
    have hcol : ∀ i : Nat, (φ.toFun (stdBasis i)).val k = 0 := fun i =>
      Classical.byContradiction fun hne => hno ⟨i, (huniq i k (σ i) hne (hσ_nz i)).symm⟩
    obtain ⟨x, hx⟩ := φ.bijective.2 (stdBasis k)
    have h0 := φ.toBoundedLinear.coord_zero_of_basis_coord_zero k hcol x
    rw [hx] at h0
    change (if k = k then (1 : R) else 0) = 0 at h0
    simp only [↓reduceIte] at h0
    exact R.zero_lt_one.2 h0.symm

structure BoundedDeriv (A : HilbertEvolutionAlgebra) extends BoundedLinear where
  leibniz : ∀ x y : Ell2, toFun (A.mul x y) = A.mul (toFun x) y + A.mul x (toFun y)

/-- Question 46 (Part 2): Every bounded derivation of an ℓ¹-independent Hilbert evolution algebra
    is diagonal and obeys the graph scaling law d_k = 2 d_n along every directed edge n → k. -/
theorem bounded_derivation_diagonal (A : HilbertEvolutionAlgebra)
    (hstd : A.natBasis = stdBasis) (hind : L1Independent A) (D : BoundedDeriv A) :
    (∀ n : Nat, D.toFun (stdBasis n) = Ell2.smul ((D.toFun (stdBasis n)).val n) (stdBasis n)) ∧
    (∀ n k : Nat, (A.mul (stdBasis n) (stdBasis n)).val k ≠ 0 →
      (D.toFun (stdBasis k)).val k = 2 * (D.toFun (stdBasis n)).val n) := by
  have hnat : ∀ i j, i ≠ j → A.mul (stdBasis i) (stdBasis j) = 0 := by
    intro i j hij; rw [← hstd]; exact A.natBasis_natural i j hij
  -- Step 1: (D e_i)_j = 0 for all i ≠ j
  have hoff : ∀ i j : Nat, i ≠ j → (D.toFun (stdBasis i)).val j = 0 := by
    intro i j hij
    -- 0 = D(e_i * e_j) = (D e_i) * e_j + e_i * (D e_j)
    have h0 : A.mul (D.toFun (stdBasis i)) (stdBasis j) + A.mul (stdBasis i) (D.toFun (stdBasis j)) = 0 := by
      rw [← D.leibniz, hnat i j hij, D.toBoundedLinear.map_zero]
    let a : Nat → R := fun m =>
      if m = j then (D.toFun (stdBasis i)).val j
      else if m = i then (D.toFun (stdBasis j)).val i
      else 0
    have ha_summ : AbsSummable a :=
      NonnegSummable.of_fin_support (fun _ => R.abs_nonneg _) (K := max i j + 1) fun m hm => by
        have hmj : m ≠ j := by omega
        have hmi : m ≠ i := by omega
        change R.abs (if m = j then _ else if m = i then _ else 0) = 0
        simp only [hmj, hmi, ↓reduceIte, R.abs_zero]
    have ha_zero : ∀ k : Nat, tsum (fun m => a m * (A.mul (stdBasis m) (stdBasis m)).val k) = 0 := fun k => by
      have hterm1 : (A.mul (D.toFun (stdBasis i)) (stdBasis j)).val k =
          (D.toFun (stdBasis i)).val j * (A.mul (stdBasis j) (stdBasis j)).val k := by
        rw [mul_coord_eq_tsum A hstd]
        have hf : (fun m => ((D.toFun (stdBasis i)).val m * (stdBasis j).val m) * (A.mul (stdBasis m) (stdBasis m)).val k) =
            fun m => if m = j then (D.toFun (stdBasis i)).val j * (A.mul (stdBasis j) (stdBasis j)).val k else 0 :=
          funext fun m => by
            by_cases hmj : m = j
            · subst hmj; simp only [stdBasis, ↓reduceIte, R.mul_one]
            · simp only [stdBasis, hmj, ↓reduceIte, R.mul_zero, R.zero_mul]
        rw [hf, tsum_single]
      have hterm2 : (A.mul (stdBasis i) (D.toFun (stdBasis j))).val k =
          (D.toFun (stdBasis j)).val i * (A.mul (stdBasis i) (stdBasis i)).val k := by
        rw [mul_coord_eq_tsum A hstd]
        have hf : (fun m => ((stdBasis i).val m * (D.toFun (stdBasis j)).val m) * (A.mul (stdBasis m) (stdBasis m)).val k) =
            fun m => if m = i then (D.toFun (stdBasis j)).val i * (A.mul (stdBasis i) (stdBasis i)).val k else 0 :=
          funext fun m => by
            by_cases hmi : m = i
            · subst hmi; simp only [stdBasis, ↓reduceIte, R.one_mul]
            · simp only [stdBasis, hmi, ↓reduceIte, R.zero_mul]
        rw [hf, tsum_single]
      have hsplit : (fun m => a m * (A.mul (stdBasis m) (stdBasis m)).val k) =
          fun m => (if m = j then (D.toFun (stdBasis i)).val j * (A.mul (stdBasis j) (stdBasis j)).val k else 0) +
                   (if m = i then (D.toFun (stdBasis j)).val i * (A.mul (stdBasis i) (stdBasis i)).val k else 0) :=
        funext fun m => by
          dsimp only [a]
          by_cases hmj : m = j
          · subst hmj
            have hji : m ≠ i := Ne.symm hij
            simp only [hji, ↓reduceIte, R.add_zero]
          · by_cases hmi : m = i
            · subst hmi; simp only [hmj, ↓reduceIte, R.zero_add]
            · simp only [hmj, hmi, ↓reduceIte, R.zero_mul, R.add_zero]
      have hs1 : AbsSummable (fun m => if m = j then (D.toFun (stdBasis i)).val j * (A.mul (stdBasis j) (stdBasis j)).val k else 0) :=
        NonnegSummable.of_fin_support (fun _ => R.abs_nonneg _) (K := j + 1) fun m hm => by
          have hne : m ≠ j := by omega
          simp only [hne, ↓reduceIte, R.abs_zero]
      have hs2 : AbsSummable (fun m => if m = i then (D.toFun (stdBasis j)).val i * (A.mul (stdBasis i) (stdBasis i)).val k else 0) :=
        NonnegSummable.of_fin_support (fun _ => R.abs_nonneg _) (K := i + 1) fun m hm => by
          have hne : m ≠ i := by omega
          simp only [hne, ↓reduceIte, R.abs_zero]
      rw [hsplit, tsum_add hs1 hs2, tsum_single, tsum_single, ← hterm1, ← hterm2]
      exact congrArg (fun u : Ell2 => u.val k) h0
    have haj := hind a ha_summ ha_zero j
    simpa only [a, ↓reduceIte] using haj
  have hdiag : ∀ n : Nat, D.toFun (stdBasis n) = Ell2.smul ((D.toFun (stdBasis n)).val n) (stdBasis n) :=
    fun n => Ell2.ext fun k => by
      change (D.toFun (stdBasis n)).val k = (D.toFun (stdBasis n)).val n * (if k = n then 1 else 0)
      by_cases hkn : k = n
      · subst hkn; simp only [↓reduceIte, R.mul_one]
      · simp only [hkn, ↓reduceIte, R.mul_zero]; exact hoff n k (Ne.symm hkn)
  refine ⟨hdiag, fun n k hnk => ?_⟩
  -- For any y ∈ Ell2, (D y)_k = d_k * y_k
  have hD_coord : ∀ y : Ell2, (D.toFun y).val k = (D.toFun (stdBasis k)).val k * y.val k := fun y => by
    have ht := Ell2.tendsto_coord (D.toBoundedLinear.trunc_tendsto y) k
    have hconst : TendstoR (fun N => (D.toFun (Ell2.trunc y N)).val k)
        ((D.toFun (stdBasis k)).val k * y.val k) := fun ε hε => by
      refine ⟨k + 1, fun N hN => ?_⟩
      dsimp only
      rw [D.toBoundedLinear.trunc_coord_eq_partialSum]
      have hf : (fun m => y.val m * (D.toFun (stdBasis m)).val k) =
          fun m => if m = k then (D.toFun (stdBasis k)).val k * y.val k else 0 :=
        funext fun m => by
          by_cases hmk : m = k
          · subst hmk; simp only [↓reduceIte, R.mul_comm]
          · simp only [hmk, ↓reduceIte, hoff m k hmk, R.mul_zero]
      rw [hf, partialSum_single]
      have hlt : k < N := by omega
      simp only [hlt, ↓reduceIte, R.sub_self, R.abs_zero]; exact hε
    exact R.tendsto_unique ht hconst
  have hleib := congrArg (fun u : Ell2 => u.val k) (D.leibniz (stdBasis n) (stdBasis n))
  rw [hD_coord (A.mul (stdBasis n) (stdBasis n)), hdiag n, A.mul_smul_left, A.mul_smul_right] at hleib
  change (D.toFun (stdBasis k)).val k * (A.mul (stdBasis n) (stdBasis n)).val k =
         (D.toFun (stdBasis n)).val n * (A.mul (stdBasis n) (stdBasis n)).val k +
         (D.toFun (stdBasis n)).val n * (A.mul (stdBasis n) (stdBasis n)).val k at hleib
  have h2eq : (D.toFun (stdBasis n)).val n * (A.mul (stdBasis n) (stdBasis n)).val k +
              (D.toFun (stdBasis n)).val n * (A.mul (stdBasis n) (stdBasis n)).val k =
              (2 * (D.toFun (stdBasis n)).val n) * (A.mul (stdBasis n) (stdBasis n)).val k := by
    have h2 : (2 : R) = 1 + 1 := by
      change R.ofQ 2 = R.ofQ 1 + R.ofQ 1; rw [← R.ofQ_add]
      exact congrArg R.ofQ (Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide))
    rw [h2, R.right_distrib, R.one_mul, R.right_distrib]
  rw [h2eq] at hleib
  have hmul := congrArg (· * R.inv ((A.mul (stdBasis n) (stdBasis n)).val k)) hleib
  simpa only [R.mul_assoc, R.mul_inv_cancel hnk, R.mul_one] using hmul

/-- Infinite-path vanishing theorem: any bounded derivation of an ℓ¹-independent Hilbert evolution
    algebra vanishes at every vertex that initiates an infinite directed path in its digraph. -/
theorem bounded_derivation_vanishes_on_infinite_path (A : HilbertEvolutionAlgebra)
    (hstd : A.natBasis = stdBasis) (hind : L1Independent A) (D : BoundedDeriv A)
    (n : Nat) (p : Nat → Nat) (hp0 : p 0 = n)
    (hpath : ∀ m : Nat, (A.mul (stdBasis (p m)) (stdBasis (p m))).val (p (m + 1)) ≠ 0) :
    D.toFun (stdBasis n) = 0 := by
  obtain ⟨hdiag, hscale⟩ := bounded_derivation_diagonal A hstd hind D
  let d : Nat → R := fun k => (D.toFun (stdBasis k)).val k
  have hpow : ∀ m : Nat, d (p m) = R.pow2 m * d n := by
    intro m
    induction m with
    | zero =>
      rw [hp0]; change d n = 1 * d n; rw [R.one_mul]
    | succ k ih =>
      dsimp only [d]
      rw [hscale (p k) (p (k + 1)) (hpath k)]
      change 2 * d (p k) = R.pow2 (k + 1) * d n
      rw [ih]
      change 2 * (R.pow2 k * d n) = (2 * R.pow2 k) * d n
      rw [← R.mul_assoc]
  -- If d n ≠ 0, then (2^m * d n)^2 ≤ M contradicts Archimedean property
  have hdn0 : d n = 0 := by
    apply Classical.byContradiction
    intro hne
    obtain ⟨M, _, hM⟩ := D.bounded
    have hdn2_pos : 0 < d n * d n := ⟨R.sq_nonneg _, fun h0 => by
      rcases R.mul_eq_zero.mp h0.symm with h | h <;> exact hne h⟩
    obtain ⟨K, hK⟩ := R.archimedean (M * R.inv (d n * d n))
    -- Note: R.ofNat K ≤ R.pow2 K ≤ R.pow2 K * R.pow2 K
    have hnat_le_pow2 : ∀ k : Nat, R.ofNat k ≤ R.pow2 k := by
      intro k
      induction k with
      | zero => exact R.zero_lt_one.1
      | succ j ih =>
        have hofNat : R.ofNat (j + 1) = R.ofNat j + 1 := by
          change R.ofQ (Q.ofNat (j + 1)) = R.ofQ (Q.ofNat j) + R.ofQ (Q.ofNat 1)
          rw [← R.ofQ_add, Q.ofNat_add]
        have hpow_succ : R.pow2 (j + 1) = R.pow2 j + R.pow2 j := by
          change R.ofQ (2 * Q.pow2 j) = R.ofQ (Q.pow2 j) + R.ofQ (Q.pow2 j)
          rw [← R.ofQ_add]
          congr 1
          have h2 : (2 : Q) = 1 + 1 := Quotient.sound (by change PreQ.equiv _ _; unfold PreQ.equiv PreQ.add; decide)
          rw [h2, Q.right_distrib, Q.one_mul]
        rw [hofNat, hpow_succ]
        exact R.add_le_add ih (R.ofQ_le.mpr (Q.one_le_pow2 j))
    have hpow_sq : R.pow2 K ≤ R.pow2 K * R.pow2 K := by
      have h1le : (1 : R) ≤ R.pow2 K := R.ofQ_le.mpr (Q.one_le_pow2 K)
      have := R.mul_le_mul_of_nonneg_left h1le (R.pow2_pos K).1
      rwa [R.mul_one] at this
    have hlt : M < (R.pow2 K * R.pow2 K) * (d n * d n) := by
      have h1 := R.lt_of_lt_of_le hK (R.le_trans (hnat_le_pow2 K) hpow_sq)
      have h2 := R.mul_lt_mul_of_pos_left h1 hdn2_pos
      rw [R.mul_comm (d n * d n) (M * R.inv (d n * d n)), R.mul_assoc,
          R.inv_mul_cancel (Ne.symm hdn2_pos.2), R.mul_one, R.mul_comm (d n * d n)] at h2
      exact h2
    have hle : (R.pow2 K * R.pow2 K) * (d n * d n) ≤ M := by
      have h1 := hM (stdBasis (p K))
      have hstd1 : Ell2.normSq (stdBasis (p K)) = 1 := by
        unfold Ell2.normSq; rw [stdBasis_orthonormal]; simp only [↓reduceIte]
      rw [hdiag (p K), Ell2.normSq_smul, hstd1, R.mul_one, R.mul_one] at h1
      change d (p K) * d (p K) ≤ M at h1
      rw [hpow K] at h1
      have hre : (R.pow2 K * d n) * (R.pow2 K * d n) = (R.pow2 K * R.pow2 K) * (d n * d n) := by
        rw [R.mul_assoc, ← R.mul_assoc (d n) (R.pow2 K), R.mul_comm (d n) (R.pow2 K),
            R.mul_assoc (R.pow2 K) (d n), ← R.mul_assoc]
      rwa [hre] at h1
    exact R.not_lt_of_ge hle hlt
  rw [hdiag n]
  change Ell2.smul (d n) (stdBasis n) = 0
  rw [hdn0]
  exact Ell2.ext fun _ => R.zero_mul _

end HilbertEvolution

-- Axiom audit for all main theorems (must print only standard axioms)
#print axioms HilbertEvolution.Ell2.cauchy_complete
#print axioms HilbertEvolution.counterexample_hilbert_schmidt
#print axioms HilbertEvolution.counterexample_dense_square
#print axioms HilbertEvolution.question46_part1_negative
#print axioms HilbertEvolution.unique_natural_basis_of_L1Independent
#print axioms HilbertEvolution.bounded_automorphism_monomial
#print axioms HilbertEvolution.bounded_derivation_diagonal
#print axioms HilbertEvolution.bounded_derivation_vanishes_on_infinite_path

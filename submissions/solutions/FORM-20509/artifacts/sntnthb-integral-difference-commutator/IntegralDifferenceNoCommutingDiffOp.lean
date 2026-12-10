/-
  FORM-20509: Non-Existence of Commuting Linear Differential Operators
  for Non-Constant Integral-Difference Operators K_φ

  Resolves the commuting differential operator open problem from:
    Yuri B. Melnikov, "Spectral analysis for a class of integral-difference
    operators: known facts, new results, and open problems",
    Discrete Dynamics in Nature and Society 2004:1 (2004), 221-249.
    DOI: 10.1155/S1026022604401022.

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports,
  complete kernel-checked proofs using only standard Lean axioms).
-/

namespace IntegralDifference

-- ============================================================================
-- 1. Ordered Field Typeclass and Derived Algebraic / Order Lemmas
-- ============================================================================

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  sub : F → F → F
  mul : F → F → F
  inv : F → F
  div : F → F → F
  lt : F → F → Prop
  le : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  sub_eq_add_neg : ∀ a b : F, sub a b = add a (neg b)
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  div_eq_mul_inv : ∀ a b : F, div a b = mul a (inv b)
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  le_iff_lt_or_eq : ∀ a b : F, le a b ↔ lt a b ∨ a = b
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

section FieldOps

variable {F : Type} [OF : OrderedField F]

instance : Zero F := ⟨OF.zero⟩
instance : One F := ⟨OF.one⟩
instance : Add F := ⟨OF.add⟩
instance : Neg F := ⟨OF.neg⟩
instance : Sub F := ⟨OF.sub⟩
instance : Mul F := ⟨OF.mul⟩
instance : Div F := ⟨OF.div⟩
instance : LT F := ⟨OF.lt⟩
instance : LE F := ⟨OF.le⟩

def invF (a : F) : F := OF.inv a

def natCast : Nat → F
  | 0 => 0
  | n + 1 => natCast n + 1

def powF (a : F) : Nat → F
  | 0 => 1
  | n + 1 => powF a n * a

def signPow : Nat → F
  | 0 => 1
  | n + 1 => -(signPow n)

def natFact : Nat → F
  | 0 => 1
  | n + 1 => natCast (n + 1) * natFact n

def natChooseVal : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChooseVal n k + natChooseVal n (k + 1)

def natChoose (n k : Nat) : F := natCast (natChooseVal n k)

def finSum : Nat → (Nat → F) → F
  | 0, _ => 0
  | n + 1, f => finSum n f + f n

noncomputable def absF (a : F) : F :=
  letI := Classical.propDecidable (0 ≤ a)
  if 0 ≤ a then a else -a

noncomputable def minF (a b : F) : F :=
  letI := Classical.propDecidable (a ≤ b)
  if a ≤ b then a else b

-- Basic ring identities
theorem add_assocF (a b c : F) : (a + b) + c = a + (b + c) := OF.add_assoc a b c
theorem add_commF (a b : F) : a + b = b + a := OF.add_comm a b
theorem zero_addF (a : F) : 0 + a = a := OF.zero_add a
theorem add_zeroF (a : F) : a + 0 = a := by rw [add_commF, zero_addF]
theorem add_left_negF (a : F) : -a + a = 0 := OF.add_left_neg a
theorem add_right_negF (a : F) : a + -a = 0 := by rw [add_commF, add_left_negF]
theorem sub_eq_add_negF (a b : F) : a - b = a + -b := OF.sub_eq_add_neg a b
theorem mul_assocF (a b c : F) : (a * b) * c = a * (b * c) := OF.mul_assoc a b c
theorem mul_commF (a b : F) : a * b = b * a := OF.mul_comm a b
theorem one_mulF (a : F) : 1 * a = a := OF.one_mul a
theorem mul_oneF (a : F) : a * 1 = a := by rw [mul_commF, one_mulF]
theorem left_distribF (a b c : F) : a * (b + c) = a * b + a * c := OF.left_distrib a b c
theorem right_distribF (a b c : F) : (a + b) * c = a * c + b * c := by
  rw [mul_commF, left_distribF, mul_commF c a, mul_commF c b]
theorem div_eq_mul_invF (a b : F) : a / b = a * invF b := OF.div_eq_mul_inv a b

theorem add_left_cancelF {a b c : F} (h : a + b = a + c) : b = c := by
  have h1 : -a + (a + b) = -a + (a + c) := congrArg (fun t => -a + t) h
  rw [← add_assocF, ← add_assocF, add_left_negF, zero_addF, zero_addF] at h1
  exact h1

theorem add_right_cancelF {a b c : F} (h : a + c = b + c) : a = b := by
  rw [add_commF a c, add_commF b c] at h
  exact add_left_cancelF h

theorem neg_eq_of_add_eq_zero {a b : F} (h : a + b = 0) : -a = b := by
  apply add_left_cancelF (a := a)
  rw [add_right_negF, h]

theorem neg_negF (a : F) : -(-a) = a := neg_eq_of_add_eq_zero (add_left_negF a)
theorem neg_zeroF : -(0 : F) = 0 := neg_eq_of_add_eq_zero (zero_addF 0)

theorem neg_addF (a b : F) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  calc (a + b) + (-a + -b) = (a + -a) + (b + -b) := by
        rw [add_assocF, ← add_assocF b (-a), add_commF b (-a), add_assocF (-a), ← add_assocF]
    _ = 0 + 0 := by rw [add_right_negF, add_right_negF]
    _ = 0 := zero_addF 0

theorem sub_selfF (a : F) : a - a = 0 := by rw [sub_eq_add_negF, add_right_negF]
theorem sub_zeroF (a : F) : a - 0 = a := by rw [sub_eq_add_negF, neg_zeroF, add_zeroF]
theorem zero_subF (a : F) : 0 - a = -a := by rw [sub_eq_add_negF, zero_addF]
theorem neg_subF (a b : F) : -(a - b) = b - a := by
  rw [sub_eq_add_negF, neg_addF, neg_negF, add_commF, ← sub_eq_add_negF]

theorem sub_eq_zero_iff (a b : F) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 : (a - b) + b = 0 + b := congrArg (fun t => t + b) h
    rw [sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF, zero_addF] at h1
    exact h1
  · intro h; rw [h, sub_selfF]

theorem mul_zeroF (a : F) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← left_distribF, zero_addF, add_zeroF]
  exact add_left_cancelF h

theorem zero_mulF (a : F) : 0 * a = 0 := by rw [mul_commF, mul_zeroF]

theorem mul_negF (a b : F) : a * (-b) = -(a * b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← left_distribF, add_right_negF, mul_zeroF]

theorem neg_mulF (a b : F) : (-a) * b = -(a * b) := by
  rw [mul_commF, mul_negF, mul_commF]

theorem neg_mul_negF (a b : F) : (-a) * (-b) = a * b := by
  rw [neg_mulF, mul_negF, neg_negF]

theorem left_distrib_sub (a b c : F) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_negF, left_distribF, mul_negF, ← sub_eq_add_negF]

theorem right_distrib_sub (a b c : F) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_negF, right_distribF, neg_mulF, ← sub_eq_add_negF]

theorem mul_inv_cancelF {a : F} (h : a ≠ 0) : a * invF a = 1 := OF.mul_inv_cancel a h
theorem inv_mul_cancelF {a : F} (h : a ≠ 0) : invF a * a = 1 := by
  rw [mul_commF]; exact mul_inv_cancelF h

theorem div_selfF {a : F} (h : a ≠ 0) : a / a = 1 := by
  rw [div_eq_mul_invF]; exact mul_inv_cancelF h

theorem mul_div_cancelF (a : F) {b : F} (h : b ≠ 0) : a * b / b = a := by
  rw [div_eq_mul_invF, mul_assocF, mul_inv_cancelF h, mul_oneF]

theorem div_mul_cancelF (a : F) {b : F} (h : b ≠ 0) : (a / b) * b = a := by
  rw [div_eq_mul_invF, mul_assocF, inv_mul_cancelF h, mul_oneF]

theorem eq_zero_of_mul_eq_zero {a b : F} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 : invF a * (a * b) = invF a * 0 := congrArg (fun t => invF a * t) h
    rw [← mul_assocF, inv_mul_cancelF ha, one_mulF, mul_zeroF] at h1
    exact h1

theorem mul_ne_zeroF {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  rcases eq_zero_of_mul_eq_zero h with h1 | h2
  · exact ha h1
  · exact hb h2

theorem inv_ne_zeroF {a : F} (ha : a ≠ 0) : invF a ≠ 0 := by
  intro h
  have h1 := mul_inv_cancelF ha
  rw [h, mul_zeroF] at h1
  exact OF.zero_ne_one h1

theorem div_add_div_same (a b c : F) : a / c + b / c = (a + b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, right_distribF]

theorem div_sub_div_same (a b c : F) : a / c - b / c = (a - b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, right_distrib_sub]

theorem mul_div_assocF (a b c : F) : a * (b / c) = (a * b) / c := by
  rw [div_eq_mul_invF, div_eq_mul_invF, mul_assocF]

theorem div_mul_div (a b c d : F) (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := mul_ne_zeroF hb hd
  have hinv : invF b * invF d = invF (b * d) := by
    have h1 : (b * d) * (invF b * invF d) = 1 := by
      calc (b * d) * (invF b * invF d) = (b * invF b) * (d * invF d) := by
            rw [mul_assocF, ← mul_assocF d, mul_commF d (invF b), mul_assocF (invF b), ← mul_assocF]
        _ = 1 * 1 := by rw [mul_inv_cancelF hb, mul_inv_cancelF hd]
        _ = 1 := one_mulF 1
    have h2 : (b * d) * invF (b * d) = 1 := mul_inv_cancelF hbd
    have h3 : invF (b * d) * ((b * d) * (invF b * invF d)) = invF (b * d) * 1 := congrArg (fun t => invF (b * d) * t) h1
    rw [← mul_assocF, inv_mul_cancelF hbd, one_mulF, mul_oneF] at h3
    exact h3
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, ← hinv]
  rw [mul_assocF, ← mul_assocF (invF b), mul_commF (invF b) c, mul_assocF c, ← mul_assocF]

theorem neg_divF (a b : F) : -(a / b) = (-a) / b := by
  rw [div_eq_mul_invF, div_eq_mul_invF, neg_mulF]

-- Order lemmas
theorem lt_irreflF (a : F) : ¬ (a < a) := OF.lt_irrefl a
theorem lt_transF {a b c : F} : a < b → b < c → a < c := OF.lt_trans a b c
theorem lt_asymmF {a b : F} (h : a < b) : ¬ (b < a) := fun h2 => lt_irreflF a (lt_transF h h2)
theorem ne_of_ltF {a b : F} (h : a < b) : a ≠ b := fun heq => lt_irreflF a (heq ▸ h)
theorem ne_of_gtF {a b : F} (h : b < a) : a ≠ b := fun heq => lt_irreflF a (heq ▸ h)
theorem le_reflF (a : F) : a ≤ a := (OF.le_iff_lt_or_eq a a).mpr (Or.inr rfl)
theorem le_of_ltF {a b : F} (h : a < b) : a ≤ b := (OF.le_iff_lt_or_eq a b).mpr (Or.inl h)
theorem le_transF {a b c : F} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  rcases (OF.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · rcases (OF.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
    · exact le_of_ltF (lt_transF h1 h2)
    · exact le_of_ltF h1
  · exact h2
theorem lt_of_le_of_ltF {a b c : F} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rcases (OF.le_iff_lt_or_eq a b).mp h1 with h1 | rfl
  · exact lt_transF h1 h2
  · exact h2
theorem lt_of_lt_of_leF {a b c : F} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rcases (OF.le_iff_lt_or_eq b c).mp h2 with h2 | rfl
  · exact lt_transF h1 h2
  · exact h1
theorem not_lt_of_leF {a b : F} (h : a ≤ b) : ¬ (b < a) := by
  rcases (OF.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact lt_asymmF h
  · exact lt_irreflF a
theorem lt_of_not_leF {a b : F} (h : ¬ (a ≤ b)) : b < a := by
  rcases OF.lt_trichotomy a b with h1 | h2 | h3
  · exact absurd (le_of_ltF h1) h
  · exact absurd (h2 ▸ le_reflF a) h
  · exact h3
theorem le_of_not_ltF {a b : F} (h : ¬ (a < b)) : b ≤ a := by
  rcases OF.lt_trichotomy a b with h1 | h2 | h3
  · exact absurd h1 h
  · exact h2 ▸ le_reflF a
  · exact le_of_ltF h3

theorem add_lt_add_leftF {a b : F} (h : a < b) (c : F) : c + a < c + b := OF.add_lt_add_left a b c h
theorem add_lt_add_rightF {a b : F} (h : a < b) (c : F) : a + c < b + c := by
  rw [add_commF a c, add_commF b c]; exact add_lt_add_leftF h c
theorem add_lt_addF {a b c d : F} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_transF (add_lt_add_rightF h1 c) (add_lt_add_leftF h2 b)
theorem add_le_add_leftF {a b : F} (h : a ≤ b) (c : F) : c + a ≤ c + b := by
  rcases (OF.le_iff_lt_or_eq a b).mp h with h | rfl
  · exact le_of_ltF (add_lt_add_leftF h c)
  · exact le_reflF _
theorem add_le_addF {a b c d : F} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have h1' : a + c ≤ b + c := by rw [add_commF a c, add_commF b c]; exact add_le_add_leftF h1 c
  exact le_transF h1' (add_le_add_leftF h2 b)

theorem sub_pos_iff {a b : F} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_rightF h b
    rw [zero_addF, sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_rightF h (-b)
    rw [add_right_negF, ← sub_eq_add_negF] at h1
    exact h1

theorem neg_pos_iff {a : F} : 0 < -a ↔ a < 0 := by
  have h := @sub_pos_iff F OF 0 a
  rw [zero_subF] at h
  exact h

theorem neg_lt_neg_iff {a b : F} : -a < -b ↔ b < a := by
  constructor
  · intro h
    have h1 := add_lt_add_leftF h (a + b)
    rw [add_assocF, add_commF b (-a), ← add_assocF, add_right_negF, zero_addF] at h1
    rw [add_assocF, add_right_negF, add_zeroF] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_leftF h (-a + -b)
    rw [add_assocF, add_left_negF, add_zeroF] at h1
    rw [add_commF (-a) (-b), add_assocF, add_left_negF, add_zeroF] at h1
    exact h1

theorem zero_lt_oneF : (0 : F) < 1 := by
  rcases OF.lt_trichotomy (0 : F) 1 with h | h | h
  · exact h
  · exact absurd h OF.zero_ne_one
  · have hneg : (0 : F) < -(1 : F) := neg_pos_iff.mpr h
    have hmul : (0 : F) < (-1 : F) * (-1 : F) := OF.mul_pos _ _ hneg hneg
    rw [neg_mul_negF, one_mulF] at hmul
    exact absurd hmul (lt_asymmF h)

theorem mul_posF {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := OF.mul_pos a b ha hb

theorem mul_nonnegF {a b : F} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by
  rcases (OF.le_iff_lt_or_eq 0 a).mp ha with ha | rfl
  · rcases (OF.le_iff_lt_or_eq 0 b).mp hb with hb | rfl
    · exact le_of_ltF (mul_posF ha hb)
    · rw [mul_zeroF]; exact le_reflF 0
  · rw [zero_mulF]; exact le_reflF 0

theorem mul_lt_mul_of_pos_left {a b c : F} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  have hsub : 0 < b - a := sub_pos_iff.mpr h
  have hm : 0 < c * (b - a) := mul_posF hc hsub
  rw [left_distrib_sub] at hm
  exact sub_pos_iff.mp hm

theorem mul_lt_mul_of_pos_right {a b c : F} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_commF a c, mul_commF b c]; exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : F} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  rcases (OF.le_iff_lt_or_eq a b).mp h with h | rfl
  · rcases (OF.le_iff_lt_or_eq 0 c).mp hc with hc | rfl
    · exact le_of_ltF (mul_lt_mul_of_pos_left h hc)
    · rw [zero_mulF, zero_mulF]; exact le_reflF 0
  · exact le_reflF _

theorem inv_posF {a : F} (ha : 0 < a) : 0 < invF a := by
  rcases OF.lt_trichotomy (0 : F) (invF a) with h | h | h
  · exact h
  · have h1 := mul_inv_cancelF (ne_of_gtF ha)
    rw [← h, mul_zeroF] at h1
    exact absurd h1 OF.zero_ne_one
  · have hneg : 0 < -invF a := neg_pos_iff.mpr h
    have hm : 0 < a * (-invF a) := mul_posF ha hneg
    rw [mul_negF, mul_inv_cancelF (ne_of_gtF ha)] at hm
    have h1 : (1 : F) < 0 := neg_pos_iff.mp hm
    exact absurd zero_lt_oneF (lt_asymmF h1)

theorem div_posF {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [div_eq_mul_invF]; exact mul_posF ha (inv_posF hb)

theorem natCast_pos {n : Nat} (hn : 0 < n) : (0 : F) < natCast n := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      change (0 : F) < 0 + 1
      rw [zero_addF]
      exact zero_lt_oneF
    | succ m =>
      have hm : 0 < m + 1 := Nat.zero_lt_succ m
      have h1 : (0 : F) < natCast (m + 1) := ih hm
      change (0 : F) < natCast (m + 1) + 1
      exact lt_transF zero_lt_oneF (by
        have h2 := add_lt_add_rightF h1 (1 : F)
        rw [zero_addF] at h2
        exact h2)

theorem natCast_ne_zero {n : Nat} (hn : 0 < n) : (natCast n : F) ≠ 0 :=
  ne_of_gtF (natCast_pos hn)

theorem natCast_add (m n : Nat) : (natCast (m + n) : F) = natCast m + natCast n := by
  induction n with
  | zero => change (natCast m : F) = natCast m + 0; rw [add_zeroF]
  | succ k ih =>
    change (natCast ((m + k) + 1) : F) = natCast m + (natCast k + 1)
    change (natCast (m + k) : F) + 1 = natCast m + (natCast k + 1)
    rw [ih, add_assocF]

theorem natFact_pos (n : Nat) : (0 : F) < natFact n := by
  induction n with
  | zero => exact zero_lt_oneF
  | succ k ih => exact mul_posF (natCast_pos (Nat.zero_lt_succ k)) ih

theorem natFact_ne_zero (n : Nat) : (natFact n : F) ≠ 0 := ne_of_gtF (natFact_pos n)

theorem signPow_ne_zero (n : Nat) : (signPow n : F) ≠ 0 := by
  induction n with
  | zero => exact fun h => OF.zero_ne_one h.symm
  | succ k ih =>
    intro h
    apply ih
    have h1 := congrArg Neg.neg h
    simp only [signPow] at h1
    rw [neg_negF, neg_zeroF] at h1
    exact h1

theorem powF_pos {a : F} (ha : 0 < a) (n : Nat) : 0 < powF a n := by
  induction n with
  | zero => exact zero_lt_oneF
  | succ k ih => exact mul_posF ih ha

theorem powF_ne_zero {a : F} (ha : a ≠ 0) (n : Nat) : powF a n ≠ 0 := by
  induction n with
  | zero => exact fun h => OF.zero_ne_one h.symm
  | succ k ih => exact mul_ne_zeroF ih ha

theorem powF_add (a : F) (m n : Nat) : powF a (m + n) = powF a m * powF a n := by
  induction n with
  | zero => change powF a m = powF a m * 1; rw [mul_oneF]
  | succ k ih =>
    change powF a ((m + k) + 1) = powF a m * (powF a k * a)
    change powF a (m + k) * a = powF a m * (powF a k * a)
    rw [ih, mul_assocF]

theorem powF_one (a : F) : powF a 1 = a := one_mulF a

-- Absolute value and min lemmas
theorem absF_of_nonneg {a : F} (h : 0 ≤ a) : absF a = a := by
  unfold absF; split
  · rfl
  · rename_i hne; exact absurd h hne

theorem absF_of_neg {a : F} (h : a < 0) : absF a = -a := by
  unfold absF; split
  · rename_i hle; exact absurd h (not_lt_of_leF hle)
  · rfl

theorem absF_nonneg (a : F) : 0 ≤ absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; exact h
  · have hlt : a < 0 := lt_of_not_leF h
    rw [absF_of_neg hlt]; exact le_of_ltF (neg_pos_iff.mpr hlt)

theorem absF_zero : absF (0 : F) = 0 := absF_of_nonneg (le_reflF 0)

theorem absF_neg (a : F) : absF (-a) = absF a := by
  by_cases h : 0 ≤ a
  · rcases (OF.le_iff_lt_or_eq 0 a).mp h with hlt | rfl
    · rw [absF_of_nonneg h]
      have hneg : -a < 0 := by
        have := neg_lt_neg_iff.mpr hlt
        rw [neg_zeroF] at this; exact this
      rw [absF_of_neg hneg, neg_negF]
    · rw [neg_zeroF]
  · have hlt : a < 0 := lt_of_not_leF h
    rw [absF_of_neg hlt, absF_of_nonneg (le_of_ltF (neg_pos_iff.mpr hlt))]

theorem absF_sub_comm (a b : F) : absF (a - b) = absF (b - a) := by
  rw [← neg_subF a b, absF_neg]

theorem le_absF_self (a : F) : a ≤ absF a := by
  by_cases h : 0 ≤ a
  · rw [absF_of_nonneg h]; exact le_reflF a
  · have hlt : a < 0 := lt_of_not_leF h
    rw [absF_of_neg hlt]
    exact le_of_ltF (lt_transF hlt (neg_pos_iff.mpr hlt))

theorem neg_le_absF_self (a : F) : -a ≤ absF a := by
  rw [← absF_neg a]; exact le_absF_self (-a)

theorem absF_lt_iff {a b : F} : absF a < b ↔ -b < a ∧ a < b := by
  constructor
  · intro h
    constructor
    · have h1 := lt_of_le_of_ltF (neg_le_absF_self a) h
      have h2 := neg_lt_neg_iff.mpr h1
      rw [neg_negF] at h2
      exact h2
    · exact lt_of_le_of_ltF (le_absF_self a) h
  · intro ⟨h1, h2⟩
    by_cases h : 0 ≤ a
    · rw [absF_of_nonneg h]; exact h2
    · rw [absF_of_neg (lt_of_not_leF h)]
      have := neg_lt_neg_iff.mpr h1
      rw [neg_negF] at this; exact this

theorem absF_add_le (a b : F) : absF (a + b) ≤ absF a + absF b := by
  by_cases h : 0 ≤ a + b
  · rw [absF_of_nonneg h]; exact add_le_addF (le_absF_self a) (le_absF_self b)
  · rw [absF_of_neg (lt_of_not_leF h), neg_addF]
    exact add_le_addF (neg_le_absF_self a) (neg_le_absF_self b)

theorem absF_mul (a b : F) : absF (a * b) = absF a * absF b := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · rw [absF_of_nonneg ha, absF_of_nonneg hb, absF_of_nonneg (mul_nonnegF ha hb)]
  · have hbn : b < 0 := lt_of_not_leF hb
    rw [absF_of_nonneg ha, absF_of_neg hbn]
    rcases (OF.le_iff_lt_or_eq 0 a).mp ha with hap | rfl
    · have hab : a * b < 0 := by
        have := mul_posF hap (neg_pos_iff.mpr hbn)
        rw [mul_negF] at this; exact neg_pos_iff.mp this
      rw [absF_of_neg hab, mul_negF]
    · rw [zero_mulF, zero_mulF, absF_zero]
  · have han : a < 0 := lt_of_not_leF ha
    rw [absF_of_neg han, absF_of_nonneg hb]
    rcases (OF.le_iff_lt_or_eq 0 b).mp hb with hbp | rfl
    · have hab : a * b < 0 := by
        have := mul_posF (neg_pos_iff.mpr han) hbp
        rw [neg_mulF] at this; exact neg_pos_iff.mp this
      rw [absF_of_neg hab, neg_mulF]
    · rw [mul_zeroF, mul_zeroF, absF_zero]
  · have han : a < 0 := lt_of_not_leF ha
    have hbn : b < 0 := lt_of_not_leF hb
    rw [absF_of_neg han, absF_of_neg hbn]
    have hab : 0 < a * b := by
      have := mul_posF (neg_pos_iff.mpr han) (neg_pos_iff.mpr hbn)
      rw [neg_mul_negF] at this; exact this
    rw [absF_of_nonneg (le_of_ltF hab), neg_mul_negF]

theorem absF_eq_zero_iff {a : F} : absF a = 0 ↔ a = 0 := by
  constructor
  · intro h
    by_cases h0 : 0 ≤ a
    · rw [absF_of_nonneg h0] at h; exact h
    · rw [absF_of_neg (lt_of_not_leF h0)] at h
      have h1 := congrArg Neg.neg h
      rw [neg_negF, neg_zeroF] at h1; exact h1
  · intro rfl; exact absF_zero

theorem absF_pos_of_ne_zero {a : F} (h : a ≠ 0) : 0 < absF a := by
  rcases (OF.le_iff_lt_or_eq 0 (absF a)).mp (absF_nonneg a) with hlt | heq
  · exact hlt
  · exact absurd (absF_eq_zero_iff.mp heq.symm) h

theorem absF_inv {a : F} (ha : a ≠ 0) : absF (invF a) = invF (absF a) := by
  have h1 : absF a * absF (invF a) = 1 := by
    rw [← absF_mul, mul_inv_cancelF ha, absF_of_nonneg (le_of_ltF zero_lt_oneF)]
  have ha' : absF a ≠ 0 := ne_of_gtF (absF_pos_of_ne_zero ha)
  have h2 : invF (absF a) * (absF a * absF (invF a)) = invF (absF a) * 1 :=
    congrArg (fun t => invF (absF a) * t) h1
  rw [← mul_assocF, inv_mul_cancelF ha', one_mulF, mul_oneF] at h2
  exact h2

theorem absF_div (a : F) {b : F} (hb : b ≠ 0) : absF (a / b) = absF a / absF b := by
  rw [div_eq_mul_invF, absF_mul, absF_inv hb, ← div_eq_mul_invF]

theorem minF_le_left (a b : F) : minF a b ≤ a := by
  unfold minF
  split
  · exact le_reflF a
  · rename_i h; exact le_of_ltF (lt_of_not_leF h)

theorem minF_le_right (a b : F) : minF a b ≤ b := by
  unfold minF
  split
  · rename_i h; exact h
  · exact le_reflF b

theorem minF_pos {a b : F} (ha : 0 < a) (hb : 0 < b) : 0 < minF a b := by
  unfold minF
  split
  · exact ha
  · exact hb

theorem two_pos : (0 : F) < 1 + 1 := lt_transF zero_lt_oneF (by
  have := add_lt_add_leftF zero_lt_oneF (1 : F)
  rw [add_zeroF] at this; exact this)

theorem half_pos {a : F} (ha : 0 < a) : 0 < a / (1 + 1) := div_posF ha two_pos

theorem half_add_half (a : F) : a / (1 + 1) + a / (1 + 1) = a := by
  rw [div_add_div_same]
  have h2 : (1 + 1 : F) ≠ 0 := ne_of_gtF two_pos
  have haa : a + a = a * (1 + 1) := by
    calc a + a = a * 1 + a * 1 := by rw [mul_oneF]
      _ = a * (1 + 1) := (left_distribF a 1 1).symm
  rw [haa, mul_div_cancelF a h2]

-- finSum lemmas
theorem finSum_zero (f : Nat → F) : finSum 0 f = 0 := rfl
theorem finSum_succ (n : Nat) (f : Nat → F) : finSum (n + 1) f = finSum n f + f n := rfl

theorem finSum_add (n : Nat) (f g : Nat → F) :
    finSum n (fun k => f k + g k) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum]; rw [zero_addF]
  | succ k ih =>
    simp only [finSum]
    rw [ih]
    calc (finSum k f + finSum k g) + (f k + g k)
        = finSum k f + (finSum k g + (f k + g k)) := add_assocF _ _ _
      _ = finSum k f + ((finSum k g + f k) + g k) := by rw [add_assocF]
      _ = finSum k f + ((f k + finSum k g) + g k) := by rw [add_commF (finSum k g) (f k)]
      _ = finSum k f + (f k + (finSum k g + g k)) := by rw [add_assocF]
      _ = (finSum k f + f k) + (finSum k g + g k) := (add_assocF _ _ _).symm

theorem finSum_sub (n : Nat) (f g : Nat → F) :
    finSum n (fun k => f k - g k) = finSum n f - finSum n g := by
  induction n with
  | zero => simp only [finSum]; rw [sub_selfF]
  | succ k ih =>
    simp only [finSum]
    rw [ih, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
    calc (finSum k f + -finSum k g) + (f k + -g k)
        = finSum k f + (-finSum k g + (f k + -g k)) := add_assocF _ _ _
      _ = finSum k f + ((-finSum k g + f k) + -g k) := by rw [add_assocF]
      _ = finSum k f + ((f k + -finSum k g) + -g k) := by rw [add_commF (-finSum k g) (f k)]
      _ = finSum k f + (f k + (-finSum k g + -g k)) := by rw [add_assocF]
      _ = (finSum k f + f k) + (-finSum k g + -g k) := (add_assocF _ _ _).symm

theorem finSum_mul_left (n : Nat) (c : F) (f : Nat → F) :
    finSum n (fun k => c * f k) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum]; rw [mul_zeroF]
  | succ k ih => simp only [finSum]; rw [ih, left_distribF]

theorem finSum_congr {n : Nat} {f g : Nat → F} (h : ∀ k < n, f k = g k) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k)]

theorem finSum_eq_zero {n : Nat} {f : Nat → F} (h : ∀ k < n, f k = 0) :
    finSum n f = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [finSum]
    rw [ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h k (Nat.lt_succ_self k), zero_addF]

-- ============================================================================
-- 2. ε-δ Calculus from Scratch (Limits, Continuity, Derivatives, Leibniz Rule)
-- ============================================================================

def HasLeftLimitAt (f : F → F) (x₀ L : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ s : F, s < x₀ → x₀ - s < δ → absF (f s - L) < ε

def HasLimitAt (f : F → F) (x₀ L : F) : Prop :=
  ∀ ε : F, 0 < ε → ∃ δ : F, 0 < δ ∧
    ∀ s : F, s ≠ x₀ → absF (s - x₀) < δ → absF (f s - L) < ε

def ContinuousAt (f : F → F) (x₀ : F) : Prop :=
  HasLimitAt f x₀ (f x₀)

def HasDerivAt (f : F → F) (x₀ d : F) : Prop :=
  HasLimitAt (fun s => (f s - f x₀) / (s - x₀)) x₀ d

def HasIterDerivOn (p q : F) (n : Nat) (d : Nat → F → F) : Prop :=
  ∀ k < n, ∀ x : F, p < x → x < q → HasDerivAt (d k) x (d (k + 1) x)

theorem HasLimitAt.toLeft {f : F → F} {x₀ L : F} (h : HasLimitAt f x₀ L) :
    HasLeftLimitAt f x₀ L := by
  intro ε hε
  rcases h ε hε with ⟨δ, hδ, hspec⟩
  refine ⟨δ, hδ, fun s hslt hdist => ?_⟩
  have hne : s ≠ x₀ := ne_of_ltF hslt
  have habs : absF (s - x₀) = x₀ - s := by
    rw [absF_sub_comm, absF_of_nonneg (le_of_ltF (sub_pos_iff.mpr hslt))]
  exact hspec s hne (habs ▸ hdist)

theorem HasLeftLimitAt.unique {f : F → F} {x₀ L₁ L₂ : F}
    (h1 : HasLeftLimitAt f x₀ L₁) (h2 : HasLeftLimitAt f x₀ L₂) : L₁ = L₂ := by
  apply Classical.byContradiction
  intro hne
  have hd : L₁ - L₂ ≠ 0 := fun h => hne ((sub_eq_zero_iff L₁ L₂).mp h)
  have hpos : 0 < absF (L₁ - L₂) := absF_pos_of_ne_zero hd
  have heps : 0 < absF (L₁ - L₂) / (1 + 1) := half_pos hpos
  rcases h1 _ heps with ⟨δ₁, hδ₁, hs1⟩
  rcases h2 _ heps with ⟨δ₂, hδ₂, hs2⟩
  let δ := minF δ₁ δ₂
  have hδ : 0 < δ := minF_pos hδ₁ hδ₂
  let s := x₀ - δ / (1 + 1)
  have hhalf : 0 < δ / (1 + 1) := half_pos hδ
  have hdist_eq : x₀ - s = δ / (1 + 1) := by
    show x₀ - (x₀ - δ / (1 + 1)) = δ / (1 + 1)
    rw [sub_eq_add_negF, neg_subF, sub_eq_add_negF, add_commF (δ / (1 + 1)) (-x₀),
        ← add_assocF, add_right_negF, zero_addF]
  have hslt : s < x₀ := sub_pos_iff.mp (hdist_eq ▸ hhalf)
  have hhalf_lt : δ / (1 + 1) < δ := by
    have hsum := half_add_half δ
    have := add_lt_add_leftF hhalf (δ / (1 + 1))
    rw [add_zeroF, hsum] at this
    exact this
  have h1s := hs1 s hslt (hdist_eq ▸ lt_of_lt_of_leF hhalf_lt (minF_le_left δ₁ δ₂))
  have h2s := hs2 s hslt (hdist_eq ▸ lt_of_lt_of_leF hhalf_lt (minF_le_right δ₁ δ₂))
  have htri : absF (L₁ - L₂) ≤ absF (L₁ - f s) + absF (f s - L₂) := by
    have heq : L₁ - L₂ = (L₁ - f s) + (f s - L₂) := by
      rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, add_assocF,
          ← add_assocF (-f s), add_left_negF, zero_addF]
    rw [heq]; exact absF_add_le _ _
  rw [absF_sub_comm L₁ (f s)] at htri
  have hlt : absF (f s - L₁) + absF (f s - L₂) < absF (L₁ - L₂) := by
    have := add_lt_addF h1s h2s
    rw [half_add_half] at this
    exact this
  exact lt_irreflF _ (lt_of_le_of_ltF htri hlt)

theorem HasLeftLimitAt.const (c x₀ : F) : HasLeftLimitAt (fun _ => c) x₀ c := by
  intro ε hε
  refine ⟨1, zero_lt_oneF, fun _ _ _ => ?_⟩
  rw [sub_selfF, absF_zero]; exact hε

theorem HasLeftLimitAt.congr_local {f g : F → F} {x₀ L : F}
    (hf : HasLeftLimitAt f x₀ L)
    (heq : ∃ δ₀ : F, 0 < δ₀ ∧ ∀ s : F, s < x₀ → x₀ - s < δ₀ → f s = g s) :
    HasLeftLimitAt g x₀ L := by
  rcases heq with ⟨δ₀, hδ₀, hfg⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hs1⟩
  refine ⟨minF δ₀ δ₁, minF_pos hδ₀ hδ₁, fun s hslt hdist => ?_⟩
  have h0 := hfg s hslt (lt_of_lt_of_leF hdist (minF_le_left δ₀ δ₁))
  rw [← h0]
  exact hs1 s hslt (lt_of_lt_of_leF hdist (minF_le_right δ₀ δ₁))

theorem HasLeftLimitAt.id_sub (x₀ : F) : HasLeftLimitAt (fun s => x₀ - s) x₀ 0 := by
  intro ε hε
  refine ⟨ε, hε, fun s hslt hdist => ?_⟩
  rw [sub_zeroF, absF_of_nonneg (le_of_ltF (sub_pos_iff.mpr hslt))]
  exact hdist

theorem HasLeftLimitAt.add {f g : F → F} {x₀ L₁ L₂ : F}
    (hf : HasLeftLimitAt f x₀ L₁) (hg : HasLeftLimitAt g x₀ L₂) :
    HasLeftLimitAt (fun s => f s + g s) x₀ (L₁ + L₂) := by
  intro ε hε
  rcases hf (ε / (1 + 1)) (half_pos hε) with ⟨δ₁, hδ₁, hs1⟩
  rcases hg (ε / (1 + 1)) (half_pos hε) with ⟨δ₂, hδ₂, hs2⟩
  refine ⟨minF δ₁ δ₂, minF_pos hδ₁ hδ₂, fun s hslt hdist => ?_⟩
  have h1 := hs1 s hslt (lt_of_lt_of_leF hdist (minF_le_left δ₁ δ₂))
  have h2 := hs2 s hslt (lt_of_lt_of_leF hdist (minF_le_right δ₁ δ₂))
  have heq : (f s + g s) - (L₁ + L₂) = (f s - L₁) + (g s - L₂) := by
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
    calc (f s + g s) + (-L₁ + -L₂) = f s + (g s + (-L₁ + -L₂)) := add_assocF _ _ _
      _ = f s + ((g s + -L₁) + -L₂) := by rw [add_assocF]
      _ = f s + ((-L₁ + g s) + -L₂) := by rw [add_commF (g s) (-L₁)]
      _ = f s + (-L₁ + (g s + -L₂)) := by rw [add_assocF]
      _ = (f s + -L₁) + (g s + -L₂) := (add_assocF _ _ _).symm
  rw [heq]
  have hlt := add_lt_addF h1 h2
  rw [half_add_half] at hlt
  exact lt_of_le_of_ltF (absF_add_le _ _) hlt

theorem HasLeftLimitAt.neg {f : F → F} {x₀ L : F}
    (hf : HasLeftLimitAt f x₀ L) :
    HasLeftLimitAt (fun s => -f s) x₀ (-L) := by
  intro ε hε
  rcases hf ε hε with ⟨δ, hδ, hs⟩
  refine ⟨δ, hδ, fun s hslt hdist => ?_⟩
  have heq : -f s - -L = -(f s - L) := by
    rw [sub_eq_add_negF, sub_eq_add_negF, neg_addF]
  rw [heq, absF_neg]
  exact hs s hslt hdist

theorem HasLeftLimitAt.sub {f g : F → F} {x₀ L₁ L₂ : F}
    (hf : HasLeftLimitAt f x₀ L₁) (hg : HasLeftLimitAt g x₀ L₂) :
    HasLeftLimitAt (fun s => f s - g s) x₀ (L₁ - L₂) := by
  have h := hf.add hg.neg
  refine h.congr_local ⟨1, zero_lt_oneF, fun s _ _ => (sub_eq_add_negF _ _).symm⟩ |> fun h' => ?_
  rwa [← sub_eq_add_negF] at h'

theorem HasLeftLimitAt.mul {f g : F → F} {x₀ L₁ L₂ : F}
    (hf : HasLeftLimitAt f x₀ L₁) (hg : HasLeftLimitAt g x₀ L₂) :
    HasLeftLimitAt (fun s => f s * g s) x₀ (L₁ * L₂) := by
  intro ε hε
  have hM1 : 0 < absF L₁ + 1 := lt_of_le_of_ltF (absF_nonneg L₁) (by
    have := add_lt_add_leftF zero_lt_oneF (absF L₁); rw [add_zeroF] at this; exact this)
  have hM2 : 0 < absF L₂ + 1 := lt_of_le_of_ltF (absF_nonneg L₂) (by
    have := add_lt_add_leftF zero_lt_oneF (absF L₂); rw [add_zeroF] at this; exact this)
  have he1 : 0 < (ε / (1 + 1)) / (absF L₂ + 1) := div_posF (half_pos hε) hM2
  have he2 : 0 < (ε / (1 + 1)) / (absF L₁ + 1) := div_posF (half_pos hε) hM1
  rcases hf (minF 1 ((ε / (1 + 1)) / (absF L₂ + 1))) (minF_pos zero_lt_oneF he1) with ⟨δ₁, hδ₁, hs1⟩
  rcases hg ((ε / (1 + 1)) / (absF L₁ + 1)) he2 with ⟨δ₂, hδ₂, hs2⟩
  refine ⟨minF δ₁ δ₂, minF_pos hδ₁ hδ₂, fun s hslt hdist => ?_⟩
  have h1 := hs1 s hslt (lt_of_lt_of_leF hdist (minF_le_left δ₁ δ₂))
  have h2 := hs2 s hslt (lt_of_lt_of_leF hdist (minF_le_right δ₁ δ₂))
  have h1a : absF (f s - L₁) < 1 := lt_of_lt_of_leF h1 (minF_le_left _ _)
  have h1b : absF (f s - L₁) < (ε / (1 + 1)) / (absF L₂ + 1) := lt_of_lt_of_leF h1 (minF_le_right _ _)
  have hfs_bd : absF (f s) < absF L₁ + 1 := by
    have heq : f s = L₁ + (f s - L₁) := by
      rw [sub_eq_add_negF, add_commF (f s) (-L₁), ← add_assocF, add_right_negF, zero_addF]
    have htri : absF (f s) ≤ absF L₁ + absF (f s - L₁) := by
      conv => lhs; rw [heq]
      exact absF_add_le L₁ (f s - L₁)
    exact lt_of_le_of_ltF htri (add_lt_add_leftF h1a (absF L₁))
  have hsplit : f s * g s - L₁ * L₂ = f s * (g s - L₂) + (f s - L₁) * L₂ := by
    rw [left_distrib_sub, right_distrib_sub, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF,
        add_assocF, ← add_assocF (-(f s * L₂)), add_left_negF, zero_addF]
  rw [hsplit]
  have ht1 : absF (f s * (g s - L₂)) < ε / (1 + 1) := by
    rw [absF_mul]
    have hstep1 : absF (f s) * absF (g s - L₂) ≤ (absF L₁ + 1) * absF (g s - L₂) := by
      rw [mul_commF (absF (f s)), mul_commF (absF L₁ + 1)]
      exact mul_le_mul_of_nonneg_left (le_of_ltF hfs_bd) (absF_nonneg _)
    have hstep2 : (absF L₁ + 1) * absF (g s - L₂) < (absF L₁ + 1) * ((ε / (1 + 1)) / (absF L₁ + 1)) :=
      mul_lt_mul_of_pos_left h2 hM1
    rw [mul_commF (absF L₁ + 1) ((ε / (1 + 1)) / (absF L₁ + 1)), div_mul_cancelF _ (ne_of_gtF hM1)] at hstep2
    exact lt_of_le_of_ltF hstep1 hstep2
  have ht2 : absF ((f s - L₁) * L₂) < ε / (1 + 1) := by
    rw [absF_mul]
    have hL2_lt : absF L₂ < absF L₂ + 1 := by
      have := add_lt_add_leftF zero_lt_oneF (absF L₂); rw [add_zeroF] at this; exact this
    have hstep1 : absF (f s - L₁) * absF L₂ ≤ absF (f s - L₁) * (absF L₂ + 1) :=
      mul_le_mul_of_nonneg_left (le_of_ltF hL2_lt) (absF_nonneg _)
    have hstep2 : absF (f s - L₁) * (absF L₂ + 1) < ((ε / (1 + 1)) / (absF L₂ + 1)) * (absF L₂ + 1) :=
      mul_lt_mul_of_pos_right h1b hM2
    rw [div_mul_cancelF _ (ne_of_gtF hM2)] at hstep2
    exact lt_of_le_of_ltF hstep1 hstep2
  have hsum := add_lt_addF ht1 ht2
  rw [half_add_half] at hsum
  exact lt_of_le_of_ltF (absF_add_le _ _) hsum

theorem HasLeftLimitAt.pow_id_sub (x₀ : F) : ∀ k : Nat, 1 ≤ k →
    HasLeftLimitAt (fun s => powF (x₀ - s) k) x₀ 0 := by
  intro k hk
  induction k with
  | zero => exact absurd hk (Nat.not_succ_le_zero 0)
  | succ m ih =>
    cases m with
    | zero =>
      have h := HasLeftLimitAt.id_sub x₀
      exact h.congr_local ⟨1, zero_lt_oneF, fun s _ _ => (powF_one (x₀ - s)).symm⟩
    | succ r =>
      have h1 := ih (Nat.succ_le_succ (Nat.zero_le r))
      have h2 := HasLeftLimitAt.id_sub x₀
      have h3 := h1.mul h2
      rw [mul_zeroF] at h3
      exact h3

theorem HasLeftLimitAt.finSum_lim (n : Nat) (f : Nat → F → F) (L : Nat → F) (x₀ : F)
    (h : ∀ k < n, HasLeftLimitAt (f k) x₀ (L k)) :
    HasLeftLimitAt (fun s => finSum n (fun k => f k s)) x₀ (finSum n L) := by
  induction n with
  | zero => exact HasLeftLimitAt.const 0 x₀
  | succ m ih =>
    have h1 := ih (fun k hk => h k (Nat.lt_succ_of_lt hk))
    have h2 := h m (Nat.lt_succ_self m)
    exact h1.add h2

theorem HasLimitAt.const (c x₀ : F) : HasLimitAt (fun _ => c) x₀ c := by
  intro ε hε
  refine ⟨1, zero_lt_oneF, fun _ _ _ => ?_⟩
  rw [sub_selfF, absF_zero]; exact hε

theorem HasLimitAt.id (x₀ : F) : HasLimitAt (fun s => s) x₀ x₀ := by
  intro ε hε
  exact ⟨ε, hε, fun _ _ hdist => hdist⟩

theorem HasLimitAt.unique {f : F → F} {x₀ L₁ L₂ : F}
    (h1 : HasLimitAt f x₀ L₁) (h2 : HasLimitAt f x₀ L₂) : L₁ = L₂ :=
  h1.toLeft.unique h2.toLeft

theorem HasLimitAt.congr_local {f g : F → F} {x₀ L : F}
    (hf : HasLimitAt f x₀ L)
    (heq : ∃ δ₀ : F, 0 < δ₀ ∧ ∀ s : F, s ≠ x₀ → absF (s - x₀) < δ₀ → f s = g s) :
    HasLimitAt g x₀ L := by
  rcases heq with ⟨δ₀, hδ₀, hfg⟩
  intro ε hε
  rcases hf ε hε with ⟨δ₁, hδ₁, hs1⟩
  refine ⟨minF δ₀ δ₁, minF_pos hδ₀ hδ₁, fun s hne hdist => ?_⟩
  rw [← hfg s hne (lt_of_lt_of_leF hdist (minF_le_left δ₀ δ₁))]
  exact hs1 s hne (lt_of_lt_of_leF hdist (minF_le_right δ₀ δ₁))

theorem HasLimitAt.add {f g : F → F} {x₀ L₁ L₂ : F}
    (hf : HasLimitAt f x₀ L₁) (hg : HasLimitAt g x₀ L₂) :
    HasLimitAt (fun s => f s + g s) x₀ (L₁ + L₂) := by
  intro ε hε
  rcases hf (ε / (1 + 1)) (half_pos hε) with ⟨δ₁, hδ₁, hs1⟩
  rcases hg (ε / (1 + 1)) (half_pos hε) with ⟨δ₂, hδ₂, hs2⟩
  refine ⟨minF δ₁ δ₂, minF_pos hδ₁ hδ₂, fun s hne hdist => ?_⟩
  have h1 := hs1 s hne (lt_of_lt_of_leF hdist (minF_le_left δ₁ δ₂))
  have h2 := hs2 s hne (lt_of_lt_of_leF hdist (minF_le_right δ₁ δ₂))
  have heq : (f s + g s) - (L₁ + L₂) = (f s - L₁) + (g s - L₂) := by
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
    calc (f s + g s) + (-L₁ + -L₂) = f s + (g s + (-L₁ + -L₂)) := add_assocF _ _ _
      _ = f s + ((g s + -L₁) + -L₂) := by rw [add_assocF]
      _ = f s + ((-L₁ + g s) + -L₂) := by rw [add_commF (g s) (-L₁)]
      _ = f s + (-L₁ + (g s + -L₂)) := by rw [add_assocF]
      _ = (f s + -L₁) + (g s + -L₂) := (add_assocF _ _ _).symm
  rw [heq]
  have hlt := add_lt_addF h1 h2
  rw [half_add_half] at hlt
  exact lt_of_le_of_ltF (absF_add_le _ _) hlt

theorem HasLimitAt.mul {f g : F → F} {x₀ L₁ L₂ : F}
    (hf : HasLimitAt f x₀ L₁) (hg : HasLimitAt g x₀ L₂) :
    HasLimitAt (fun s => f s * g s) x₀ (L₁ * L₂) := by
  intro ε hε
  have hM1 : 0 < absF L₁ + 1 := lt_of_le_of_ltF (absF_nonneg L₁) (by
    have := add_lt_add_leftF zero_lt_oneF (absF L₁); rw [add_zeroF] at this; exact this)
  have hM2 : 0 < absF L₂ + 1 := lt_of_le_of_ltF (absF_nonneg L₂) (by
    have := add_lt_add_leftF zero_lt_oneF (absF L₂); rw [add_zeroF] at this; exact this)
  have he1 : 0 < (ε / (1 + 1)) / (absF L₂ + 1) := div_posF (half_pos hε) hM2
  have he2 : 0 < (ε / (1 + 1)) / (absF L₁ + 1) := div_posF (half_pos hε) hM1
  rcases hf (minF 1 ((ε / (1 + 1)) / (absF L₂ + 1))) (minF_pos zero_lt_oneF he1) with ⟨δ₁, hδ₁, hs1⟩
  rcases hg ((ε / (1 + 1)) / (absF L₁ + 1)) he2 with ⟨δ₂, hδ₂, hs2⟩
  refine ⟨minF δ₁ δ₂, minF_pos hδ₁ hδ₂, fun s hne hdist => ?_⟩
  have h1 := hs1 s hne (lt_of_lt_of_leF hdist (minF_le_left δ₁ δ₂))
  have h2 := hs2 s hne (lt_of_lt_of_leF hdist (minF_le_right δ₁ δ₂))
  have h1a : absF (f s - L₁) < 1 := lt_of_lt_of_leF h1 (minF_le_left _ _)
  have h1b : absF (f s - L₁) < (ε / (1 + 1)) / (absF L₂ + 1) := lt_of_lt_of_leF h1 (minF_le_right _ _)
  have hfs_bd : absF (f s) < absF L₁ + 1 := by
    have heq : f s = L₁ + (f s - L₁) := by
      rw [sub_eq_add_negF, add_commF (f s) (-L₁), ← add_assocF, add_right_negF, zero_addF]
    have htri : absF (f s) ≤ absF L₁ + absF (f s - L₁) := by
      conv => lhs; rw [heq]
      exact absF_add_le L₁ (f s - L₁)
    exact lt_of_le_of_ltF htri (add_lt_add_leftF h1a (absF L₁))
  have hsplit : f s * g s - L₁ * L₂ = f s * (g s - L₂) + (f s - L₁) * L₂ := by
    rw [left_distrib_sub, right_distrib_sub, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF,
        add_assocF, ← add_assocF (-(f s * L₂)), add_left_negF, zero_addF]
  rw [hsplit]
  have ht1 : absF (f s * (g s - L₂)) < ε / (1 + 1) := by
    rw [absF_mul]
    have hstep1 : absF (f s) * absF (g s - L₂) ≤ (absF L₁ + 1) * absF (g s - L₂) := by
      rw [mul_commF (absF (f s)), mul_commF (absF L₁ + 1)]
      exact mul_le_mul_of_nonneg_left (le_of_ltF hfs_bd) (absF_nonneg _)
    have hstep2 : (absF L₁ + 1) * absF (g s - L₂) < (absF L₁ + 1) * ((ε / (1 + 1)) / (absF L₁ + 1)) :=
      mul_lt_mul_of_pos_left h2 hM1
    rw [mul_commF (absF L₁ + 1) ((ε / (1 + 1)) / (absF L₁ + 1)), div_mul_cancelF _ (ne_of_gtF hM1)] at hstep2
    exact lt_of_le_of_ltF hstep1 hstep2
  have ht2 : absF ((f s - L₁) * L₂) < ε / (1 + 1) := by
    rw [absF_mul]
    have hL2_lt : absF L₂ < absF L₂ + 1 := by
      have := add_lt_add_leftF zero_lt_oneF (absF L₂); rw [add_zeroF] at this; exact this
    have hstep1 : absF (f s - L₁) * absF L₂ ≤ absF (f s - L₁) * (absF L₂ + 1) :=
      mul_le_mul_of_nonneg_left (le_of_ltF hL2_lt) (absF_nonneg _)
    have hstep2 : absF (f s - L₁) * (absF L₂ + 1) < ((ε / (1 + 1)) / (absF L₂ + 1)) * (absF L₂ + 1) :=
      mul_lt_mul_of_pos_right h1b hM2
    rw [div_mul_cancelF _ (ne_of_gtF hM2)] at hstep2
    exact lt_of_le_of_ltF hstep1 hstep2
  have hsum := add_lt_addF ht1 ht2
  rw [half_add_half] at hsum
  exact lt_of_le_of_ltF (absF_add_le _ _) hsum

theorem HasLimitAt.inv {f : F → F} {x₀ L : F} (hf : HasLimitAt f x₀ L) (hL : L ≠ 0) :
    HasLimitAt (fun s => invF (f s)) x₀ (invF L) := by
  intro ε hε
  have haL : 0 < absF L := absF_pos_of_ne_zero hL
  have haL2 : 0 < absF L / (1 + 1) := half_pos haL
  have hbound : 0 < ε * (absF L * (absF L / (1 + 1))) := mul_posF hε (mul_posF haL haL2)
  rcases hf (minF (absF L / (1 + 1)) (ε * (absF L * (absF L / (1 + 1)))))
    (minF_pos haL2 hbound) with ⟨δ, hδ, hs⟩
  refine ⟨δ, hδ, fun s hne hdist => ?_⟩
  have h1 := hs s hne hdist
  have h1a : absF (f s - L) < absF L / (1 + 1) := lt_of_lt_of_leF h1 (minF_le_left _ _)
  have h1b : absF (f s - L) < ε * (absF L * (absF L / (1 + 1))) := lt_of_lt_of_leF h1 (minF_le_right _ _)
  have hfs_lb : absF L / (1 + 1) < absF (f s) := by
    have heq : L = f s + (L - f s) := by
      rw [sub_eq_add_negF, add_commF L (-f s), ← add_assocF, add_right_negF, zero_addF]
    have htri : absF L ≤ absF (f s) + absF (L - f s) := by
      conv => lhs; rw [heq]
      exact absF_add_le (f s) (L - f s)
    rw [absF_sub_comm L (f s)] at htri
    have hlt : absF L / (1 + 1) + absF L / (1 + 1) < absF (f s) + absF L / (1 + 1) := by
      rw [half_add_half]
      exact lt_of_le_of_ltF htri (add_lt_add_leftF h1a (absF (f s)))
    have hsub := add_lt_add_rightF hlt (-(absF L / (1 + 1)))
    rw [add_assocF, add_right_negF, add_zeroF, add_assocF, add_right_negF, add_zeroF] at hsub
    exact hsub
  have hfs_ne : f s ≠ 0 := by
    intro h0; rw [h0, absF_zero] at hfs_lb; exact lt_asymmF haL2 hfs_lb
  have hdiff : invF (f s) - invF L = (L - f s) / (f s * L) := by
    have hmul : (invF (f s) - invF L) * (f s * L) = L - f s := by
      rw [right_distrib_sub]
      have t1 : invF (f s) * (f s * L) = L := by
        rw [← mul_assocF, inv_mul_cancelF hfs_ne, one_mulF]
      have t2 : invF L * (f s * L) = f s := by
        rw [mul_commF (f s) L, ← mul_assocF, inv_mul_cancelF hL, one_mulF]
      rw [t1, t2]
    rw [← hmul, mul_div_cancelF _ (mul_ne_zeroF hfs_ne hL)]
  rw [hdiff, absF_div _ (mul_ne_zeroF hfs_ne hL), absF_sub_comm L (f s), absF_mul]
  have hden_pos : 0 < absF (f s) * absF L := mul_posF (lt_transF haL2 hfs_lb) haL
  have hden_lb : absF L * (absF L / (1 + 1)) < absF (f s) * absF L := by
    rw [mul_commF (absF L) (absF L / (1 + 1))]
    exact mul_lt_mul_of_pos_right hfs_lb haL
  have hstep : absF (f s - L) < ε * (absF (f s) * absF L) :=
    lt_transF h1b (mul_lt_mul_of_pos_left hden_lb hε)
  have hfinal := mul_lt_mul_of_pos_right hstep (inv_posF hden_pos)
  rw [mul_assocF, mul_inv_cancelF (ne_of_gtF hden_pos), mul_oneF, ← div_eq_mul_invF] at hfinal
  exact hfinal

theorem HasDerivAt.continuousAt {f : F → F} {x₀ d : F} (h : HasDerivAt f x₀ d) :
    ContinuousAt f x₀ := by
  have hmul := h.mul (HasLimitAt.id x₀ |>.add (HasLimitAt.const (-x₀) x₀))
  have hlim0 : d * (x₀ + -x₀) = 0 := by rw [add_right_negF, mul_zeroF]
  rw [hlim0] at hmul
  have hfx : HasLimitAt (fun s => f s - f x₀) x₀ 0 := by
    refine hmul.congr_local ⟨1, zero_lt_oneF, fun s hne _ => ?_⟩
    rw [← sub_eq_add_negF]
    exact div_mul_cancelF (f s - f x₀) (fun heq => hne ((sub_eq_zero_iff s x₀).mp heq))
  have hadd := hfx.add (HasLimitAt.const (f x₀) x₀)
  rw [zero_addF] at hadd
  refine hadd.congr_local ⟨1, zero_lt_oneF, fun s _ _ => ?_⟩
  rw [sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF]

theorem HasDerivAt.const (c x₀ : F) : HasDerivAt (fun _ => c) x₀ 0 := by
  refine (HasLimitAt.const 0 x₀).congr_local ⟨1, zero_lt_oneF, fun s _ _ => ?_⟩
  rw [sub_selfF, div_eq_mul_invF, zero_mulF]

theorem HasDerivAt.id (x₀ : F) : HasDerivAt (fun s => s) x₀ 1 := by
  refine (HasLimitAt.const 1 x₀).congr_local ⟨1, zero_lt_oneF, fun s hne _ => ?_⟩
  exact (div_selfF (fun h => hne ((sub_eq_zero_iff s x₀).mp h))).symm

theorem HasDerivAt.add {f g : F → F} {x₀ df dg : F}
    (hf : HasDerivAt f x₀ df) (hg : HasDerivAt g x₀ dg) :
    HasDerivAt (fun s => f s + g s) x₀ (df + dg) := by
  refine (HasLimitAt.add hf hg).congr_local ⟨1, zero_lt_oneF, fun s _ _ => ?_⟩
  rw [div_add_div_same]
  congr 1
  rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF]
  calc (f s + -f x₀) + (g s + -g x₀) = f s + (-f x₀ + (g s + -g x₀)) := add_assocF _ _ _
    _ = f s + ((-f x₀ + g s) + -g x₀) := by rw [add_assocF]
    _ = f s + ((g s + -f x₀) + -g x₀) := by rw [add_commF (-f x₀) (g s)]
    _ = f s + (g s + (-f x₀ + -g x₀)) := by rw [add_assocF]
    _ = (f s + g s) + (-f x₀ + -g x₀) := (add_assocF _ _ _).symm

theorem HasDerivAt.mul {f g : F → F} {x₀ df dg : F}
    (hf : HasDerivAt f x₀ df) (hg : HasDerivAt g x₀ dg) :
    HasDerivAt (fun s => f s * g s) x₀ (df * g x₀ + f x₀ * dg) := by
  have h1 := HasLimitAt.mul hf (HasLimitAt.const (g x₀) x₀)
  have h2 := HasLimitAt.mul hf.continuousAt hg
  refine (HasLimitAt.add h1 h2).congr_local ⟨1, zero_lt_oneF, fun s _ _ => ?_⟩
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF]
  calc (f s - f x₀) * invF (s - x₀) * g x₀ + f s * ((g s - g x₀) * invF (s - x₀))
      = ((f s - f x₀) * g x₀ + f s * (g s - g x₀)) * invF (s - x₀) := by
        rw [right_distribF, mul_assocF (f s) (g s - g x₀),
            mul_assocF (f s - f x₀) (invF (s - x₀)) (g x₀),
            mul_commF (invF (s - x₀)) (g x₀), ← mul_assocF (f s - f x₀)]
    _ = (f s * g s - f x₀ * g x₀) * invF (s - x₀) := by
        congr 1
        rw [right_distrib_sub, left_distrib_sub, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF]
        calc (f s * g x₀ + -(f x₀ * g x₀)) + (f s * g s + -(f s * g x₀))
            = (f s * g s + -(f s * g x₀)) + (f s * g x₀ + -(f x₀ * g x₀)) := add_commF _ _
          _ = f s * g s + (-(f s * g x₀) + (f s * g x₀ + -(f x₀ * g x₀))) := add_assocF _ _ _
          _ = f s * g s + ((-(f s * g x₀) + f s * g x₀) + -(f x₀ * g x₀)) := by rw [add_assocF]
          _ = f s * g s + -(f x₀ * g x₀) := by rw [add_left_negF, zero_addF]

theorem inv_mul_invF {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    invF a * invF b = invF (a * b) := by
  have h1 := div_mul_div (1 : F) a 1 b ha hb
  rw [div_eq_mul_invF, div_eq_mul_invF, div_eq_mul_invF, one_mulF, one_mulF, one_mulF, one_mulF] at h1
  exact h1

theorem HasDerivAt.inv_sub_left {x₀ s : F} (hne : x₀ ≠ s) :
    HasDerivAt (fun t => invF (t - s)) x₀ (-(invF (powF (x₀ - s) 2))) := by
  have hxs : x₀ - s ≠ 0 := fun h => hne ((sub_eq_zero_iff x₀ s).mp h)
  have hlim : HasLimitAt (fun t => t - s) x₀ (x₀ - s) := by
    have h := (HasLimitAt.id x₀).add (HasLimitAt.const (-s) x₀)
    rw [← sub_eq_add_negF] at h
    exact h.congr_local ⟨1, zero_lt_oneF, fun t _ _ => (sub_eq_add_negF t s).symm⟩
  have hinv := (hlim.inv hxs).mul (HasLimitAt.const (-(invF (x₀ - s))) x₀)
  have hres : invF (x₀ - s) * -(invF (x₀ - s)) = -(invF (powF (x₀ - s) 2)) := by
    rw [mul_negF]
    congr 1
    have h2 : powF (x₀ - s) 2 = (x₀ - s) * (x₀ - s) := by
      show (1 * (x₀ - s)) * (x₀ - s) = _; rw [one_mulF]
    rw [h2]
    exact inv_mul_invF hxs hxs
  rw [hres] at hinv
  refine hinv.congr_local ⟨absF (x₀ - s), absF_pos_of_ne_zero hxs, fun t htne hdist => ?_⟩
  have hts : t - s ≠ 0 := by
    intro h0
    have hts_eq : t = s := (sub_eq_zero_iff t s).mp h0
    rw [hts_eq, absF_sub_comm] at hdist
    exact lt_irreflF _ hdist
  have htx : t - x₀ ≠ 0 := fun h => htne ((sub_eq_zero_iff t x₀).mp h)
  have hnum : invF (t - s) - invF (x₀ - s) = -(t - x₀) * (invF (t - s) * invF (x₀ - s)) := by
    have hmul : (invF (t - s) - invF (x₀ - s)) * ((t - s) * (x₀ - s)) = -(t - x₀) := by
      rw [right_distrib_sub]
      have a1 : invF (t - s) * ((t - s) * (x₀ - s)) = x₀ - s := by
        rw [← mul_assocF, inv_mul_cancelF hts, one_mulF]
      have a2 : invF (x₀ - s) * ((t - s) * (x₀ - s)) = t - s := by
        rw [mul_commF (t - s), ← mul_assocF, inv_mul_cancelF hxs, one_mulF]
      rw [a1, a2, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF, neg_negF]
      calc (x₀ + -s) + (-t + s) = (x₀ + -t) + (-s + s) := by
            rw [add_assocF, ← add_assocF (-s), add_commF (-s) (-t), add_assocF (-t), ← add_assocF]
        _ = x₀ + -t := by rw [add_left_negF, add_zeroF]
        _ = -(t - x₀) := by rw [neg_subF, sub_eq_add_negF]
    rw [inv_mul_invF hts hxs, ← hmul, mul_assocF, mul_inv_cancelF (mul_ne_zeroF hts hxs), mul_oneF]
  rw [hnum, div_eq_mul_invF, neg_mulF, neg_mulF, mul_assocF, mul_commF (invF (t - s) * invF (x₀ - s)),
      ← mul_assocF, mul_inv_cancelF htx, one_mulF, mul_negF]

theorem HasDerivAt.inv_sub_right {x s₀ : F} (hne : x ≠ s₀) :
    HasDerivAt (fun t => invF (x - t)) s₀ (invF (powF (x - s₀) 2)) := by
  have hxs : x - s₀ ≠ 0 := fun h => hne ((sub_eq_zero_iff x s₀).mp h)
  have hlim : HasLimitAt (fun t => x - t) s₀ (x - s₀) := by
    have hneg : HasLimitAt (fun t => -t) s₀ (-s₀) := by
      have hm := (HasLimitAt.const (-1 : F) s₀).mul (HasLimitAt.id s₀)
      rw [neg_mulF, one_mulF] at hm
      exact hm.congr_local ⟨1, zero_lt_oneF, fun t _ _ => by rw [neg_mulF, one_mulF]⟩
    have h := (HasLimitAt.const x s₀).add hneg
    rw [← sub_eq_add_negF] at h
    exact h.congr_local ⟨1, zero_lt_oneF, fun t _ _ => (sub_eq_add_negF x t).symm⟩
  have hinv := (hlim.inv hxs).mul (HasLimitAt.const (invF (x - s₀)) s₀)
  have hres : invF (x - s₀) * invF (x - s₀) = invF (powF (x - s₀) 2) := by
    have h2 : powF (x - s₀) 2 = (x - s₀) * (x - s₀) := by
      show (1 * (x - s₀)) * (x - s₀) = _; rw [one_mulF]
    rw [h2]
    exact inv_mul_invF hxs hxs
  rw [hres] at hinv
  refine hinv.congr_local ⟨absF (x - s₀), absF_pos_of_ne_zero hxs, fun t htne hdist => ?_⟩
  have hxt : x - t ≠ 0 := by
    intro h0
    have hxt_eq : t = x := ((sub_eq_zero_iff x t).mp h0).symm
    rw [hxt_eq] at hdist
    exact lt_irreflF _ hdist
  have hts : t - s₀ ≠ 0 := fun h => htne ((sub_eq_zero_iff t s₀).mp h)
  have hnum : invF (x - t) - invF (x - s₀) = (t - s₀) * (invF (x - t) * invF (x - s₀)) := by
    have hmul : (invF (x - t) - invF (x - s₀)) * ((x - t) * (x - s₀)) = t - s₀ := by
      rw [right_distrib_sub]
      have a1 : invF (x - t) * ((x - t) * (x - s₀)) = x - s₀ := by
        rw [← mul_assocF, inv_mul_cancelF hxt, one_mulF]
      have a2 : invF (x - s₀) * ((x - t) * (x - s₀)) = x - t := by
        rw [mul_commF (x - t), ← mul_assocF, inv_mul_cancelF hxs, one_mulF]
      rw [a1, a2, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF, neg_negF]
      calc (x + -s₀) + (-x + t) = (x + -x) + (t + -s₀) := by
            rw [add_assocF, ← add_assocF (-s₀), add_commF (-s₀) (-x), add_assocF (-x),
                add_commF (-s₀) t, ← add_assocF]
        _ = t + -s₀ := by rw [add_right_negF, zero_addF]
        _ = t - s₀ := (sub_eq_add_negF t s₀).symm
    rw [inv_mul_invF hxt hxs, ← hmul, mul_assocF, mul_inv_cancelF (mul_ne_zeroF hxt hxs), mul_oneF]
  rw [hnum, div_eq_mul_invF, mul_assocF, mul_commF (invF (x - t) * invF (x - s₀)),
      ← mul_assocF, mul_inv_cancelF hts, one_mulF]

theorem deriv_eq_zero_of_const_zero {f : F → F} {p q x d : F}
    (hpx : p < x) (hxq : x < q)
    (hf : ∀ t : F, p < t → t < q → f t = 0)
    (hd : HasDerivAt f x d) : d = 0 := by
  have h0 : HasDerivAt f x 0 := by
    have hpx' : 0 < x - p := sub_pos_iff.mpr hpx
    have hxq' : 0 < q - x := sub_pos_iff.mpr hxq
    refine (HasLimitAt.const 0 x).congr_local ⟨minF (x - p) (q - x), minF_pos hpx' hxq', fun s _ hdist => ?_⟩
    have h1 := absF_lt_iff.mp (lt_of_lt_of_leF hdist (minF_le_left _ _))
    have h2 := absF_lt_iff.mp (lt_of_lt_of_leF hdist (minF_le_right _ _))
    have hps : p < s := by
      have := add_lt_add_rightF h1.1 x
      rw [neg_subF, sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF,
          sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF] at this
      exact this
    have hsq : s < q := by
      have := add_lt_add_rightF h2.2 x
      rw [sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF,
          sub_eq_add_negF, add_assocF, add_left_negF, add_zeroF] at this
      exact this
    rw [hf s hps hsq, hf x hpx hxq, sub_selfF, div_eq_mul_invF, zero_mulF]
  exact hd.unique h0

-- ============================================================================
-- 3. Exact Leibniz Formulas for ∂_x^j (φ(x)/(x-s)) and ∂_s^j (a(s)/(x-s))
-- ============================================================================

theorem HasDerivAt.const_mul {f : F → F} {c x₀ d : F} (hf : HasDerivAt f x₀ d) :
    HasDerivAt (fun t => c * f t) x₀ (c * d) := by
  have h := (HasDerivAt.const c x₀).mul hf
  rw [zero_mulF, zero_addF] at h
  exact h

theorem HasDerivAt.finSum_deriv (n : Nat) (f : Nat → F → F) (df : Nat → F) (x₀ : F)
    (h : ∀ k < n, HasDerivAt (f k) x₀ (df k)) :
    HasDerivAt (fun t => finSum n (fun k => f k t)) x₀ (finSum n df) := by
  induction n with
  | zero => exact HasDerivAt.const 0 x₀
  | succ m ih =>
    exact (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))).add (h m (Nat.lt_succ_self m))

theorem inv_pow_succ {a : F} (ha : a ≠ 0) (k : Nat) :
    invF (powF a (k + 1)) = invF (powF a k) * invF a := by
  exact (inv_mul_invF (powF_ne_zero ha k) ha).symm

theorem HasDerivAt.inv_sub_pow_left {x₀ s : F} (hne : x₀ ≠ s) :
    ∀ k : Nat, HasDerivAt (fun t => invF (powF (t - s) (k + 1))) x₀
      (-(natCast (k + 1)) * invF (powF (x₀ - s) (k + 2))) := by
  intro k
  have hxs : x₀ - s ≠ 0 := fun h => hne ((sub_eq_zero_iff x₀ s).mp h)
  induction k with
  | zero =>
    have h0 := HasDerivAt.inv_sub_left hne
    have hc : -(natCast 1 : F) * invF (powF (x₀ - s) 2) = -(invF (powF (x₀ - s) 2)) := by
      change -(0 + 1 : F) * invF (powF (x₀ - s) 2) = _
      rw [zero_addF, neg_mulF, one_mulF]
    rw [hc]
    exact h0.congr_local ⟨absF (x₀ - s), absF_pos_of_ne_zero hxs, fun t _ _ => by
      dsimp only
      rw [powF_one (t - s), powF_one (x₀ - s)]⟩
  | succ m ih =>
    have h1 := ih.mul (HasDerivAt.inv_sub_left hne)
    have hderiv_eq :
        (-(natCast (m + 1) : F) * invF (powF (x₀ - s) (m + 2))) * invF (x₀ - s) +
        invF (powF (x₀ - s) (m + 1)) * -(invF (powF (x₀ - s) 2))
        = -(natCast (m + 2) : F) * invF (powF (x₀ - s) (m + 3)) := by
      have ha : invF (powF (x₀ - s) (m + 2)) * invF (x₀ - s) = invF (powF (x₀ - s) (m + 3)) :=
        (inv_pow_succ hxs (m + 2)).symm
      have hb : invF (powF (x₀ - s) (m + 1)) * invF (powF (x₀ - s) 2) = invF (powF (x₀ - s) (m + 3)) := by
        rw [inv_mul_invF (powF_ne_zero hxs (m + 1)) (powF_ne_zero hxs 2), ← powF_add]
      rw [mul_assocF, ha, mul_negF, hb, neg_mulF, ← neg_addF]
      have hcast : (natCast (m + 2) : F) = natCast (m + 1) + 1 := rfl
      rw [hcast, neg_mulF, right_distribF, one_mulF]
    rw [hderiv_eq] at h1
    refine h1.congr_local ⟨absF (x₀ - s), absF_pos_of_ne_zero hxs, fun t _ hdist => ?_⟩
    have hts : t - s ≠ 0 := by
      intro h0
      have hts_eq : t = s := (sub_eq_zero_iff t s).mp h0
      rw [hts_eq, absF_sub_comm] at hdist
      exact lt_irreflF _ hdist
    dsimp only
    rw [inv_pow_succ hts (m + 1), inv_pow_succ hxs (m + 1)]

theorem HasDerivAt.inv_sub_pow_right {x s₀ : F} (hne : x ≠ s₀) :
    ∀ k : Nat, HasDerivAt (fun t => invF (powF (x - t) (k + 1))) s₀
      (natCast (k + 1) * invF (powF (x - s₀) (k + 2))) := by
  intro k
  have hxs : x - s₀ ≠ 0 := fun h => hne ((sub_eq_zero_iff x s₀).mp h)
  induction k with
  | zero =>
    have h0 := HasDerivAt.inv_sub_right hne
    have hc : (natCast 1 : F) * invF (powF (x - s₀) 2) = invF (powF (x - s₀) 2) := by
      change (0 + 1 : F) * invF (powF (x - s₀) 2) = _
      rw [zero_addF, one_mulF]
    rw [hc]
    exact h0.congr_local ⟨absF (x - s₀), absF_pos_of_ne_zero hxs, fun t _ _ => by
      dsimp only
      rw [powF_one (x - t), powF_one (x - s₀)]⟩
  | succ m ih =>
    have h1 := ih.mul (HasDerivAt.inv_sub_right hne)
    have hderiv_eq :
        (natCast (m + 1) : F) * invF (powF (x - s₀) (m + 2)) * invF (x - s₀) +
        invF (powF (x - s₀) (m + 1)) * invF (powF (x - s₀) 2)
        = (natCast (m + 2) : F) * invF (powF (x - s₀) (m + 3)) := by
      have ha : invF (powF (x - s₀) (m + 2)) * invF (x - s₀) = invF (powF (x - s₀) (m + 3)) :=
        (inv_pow_succ hxs (m + 2)).symm
      have hb : invF (powF (x - s₀) (m + 1)) * invF (powF (x - s₀) 2) = invF (powF (x - s₀) (m + 3)) := by
        rw [inv_mul_invF (powF_ne_zero hxs (m + 1)) (powF_ne_zero hxs 2), ← powF_add]
      rw [mul_assocF, ha, hb]
      have hcast : (natCast (m + 2) : F) = natCast (m + 1) + 1 := rfl
      rw [hcast, right_distribF, one_mulF]
    rw [hderiv_eq] at h1
    refine h1.congr_local ⟨absF (x - s₀), absF_pos_of_ne_zero hxs, fun t _ hdist => ?_⟩
    have hxt : x - t ≠ 0 := by
      intro h0
      have hxt_eq : t = x := ((sub_eq_zero_iff x t).mp h0).symm
      rw [hxt_eq] at hdist
      exact lt_irreflF _ hdist
    dsimp only
    rw [inv_pow_succ hxt (m + 1), inv_pow_succ hxs (m + 1)]

def leftKernelDeriv (j : Nat) (φd : Nat → F → F) (x s : F) : F :=
  finSum (j + 1) (fun r =>
    natChoose j r * φd r x * signPow (j - r) * natFact (j - r) * invF (powF (x - s) (j - r + 1)))

def rightKernelDeriv (j : Nat) (ad : Nat → F → F) (x s : F) : F :=
  finSum (j + 1) (fun r =>
    natChoose j r * ad r s * natFact (j - r) * invF (powF (x - s) (j - r + 1)))

theorem leftKernelDeriv_zero (φd : Nat → F → F) (x s : F) :
    leftKernelDeriv 0 φd x s = φd 0 x * invF (x - s) := by
  unfold leftKernelDeriv
  change 0 + (natChoose 0 0 * φd 0 x * signPow 0 * natFact 0 * invF (powF (x - s) 1)) = _
  rw [zero_addF]
  have hc : (natChoose 0 0 : F) = 1 := by
    unfold natChoose natChooseVal; change (0 + 1 : F) = 1; rw [zero_addF]
  rw [hc, one_mulF]
  change φd 0 x * 1 * 1 * invF (powF (x - s) 1) = _
  rw [mul_oneF, mul_oneF, powF_one]

theorem rightKernelDeriv_zero (ad : Nat → F → F) (x s : F) :
    rightKernelDeriv 0 ad x s = ad 0 s * invF (x - s) := by
  unfold rightKernelDeriv
  change 0 + (natChoose 0 0 * ad 0 s * natFact 0 * invF (powF (x - s) 1)) = _
  rw [zero_addF]
  have hc : (natChoose 0 0 : F) = 1 := by
    unfold natChoose natChooseVal; change (0 + 1 : F) = 1; rw [zero_addF]
  rw [hc, one_mulF]
  change ad 0 s * 1 * invF (powF (x - s) 1) = _
  rw [mul_oneF, powF_one]

theorem natChoose_self (n : Nat) : (natChoose n n : F) = 1 := by
  unfold natChoose
  have h : natChooseVal n n = 1 := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have hgt : ∀ a b, a < b → natChooseVal a b = 0 := by
        intro a
        induction a with
        | zero => intro b hb; cases b with | zero => omega | succ _ => rfl
        | succ a' iha =>
          intro b hb
          cases b with
          | zero => omega
          | succ b' =>
            change natChooseVal a' b' + natChooseVal a' (b' + 1) = 0
            rw [iha b' (by omega), iha (b' + 1) (by omega)]
      change natChooseVal k k + natChooseVal k (k + 1) = 1
      rw [ih, hgt k (k + 1) (by omega)]
  rw [h]; change (0 + 1 : F) = 1; rw [zero_addF]

theorem natChoose_zero (n : Nat) : (natChoose n 0 : F) = 1 := by
  unfold natChoose natChooseVal; change (0 + 1 : F) = 1; rw [zero_addF]

theorem natChoose_succ_succ (n k : Nat) :
    (natChoose (n + 1) (k + 1) : F) = natChoose n k + natChoose n (k + 1) := by
  change (natCast (natChooseVal n k + natChooseVal n (k + 1)) : F) =
    natCast (natChooseVal n k) + natCast (natChooseVal n (k + 1))
  exact natCast_add (natChooseVal n k) (natChooseVal n (k + 1))

theorem finSum_shift (n : Nat) (f : Nat → F) :
    finSum (n + 1) f = f 0 + finSum n (fun k => f (k + 1)) := by
  induction n with
  | zero => simp only [finSum]; rw [zero_addF, add_zeroF]
  | succ m ih =>
    rw [finSum_succ (m + 1) f, ih, finSum_succ m (fun k => f (k + 1)), add_assocF]

theorem leftKernelDeriv_hasDeriv (j : Nat) (φd : Nat → F → F) (x s : F)
    (hne : x ≠ s)
    (hφ : ∀ r ≤ j, HasDerivAt (φd r) x (φd (r + 1) x)) :
    HasDerivAt (fun t => leftKernelDeriv j φd t s) x (leftKernelDeriv (j + 1) φd x s) := by
  -- Differentiate each term of the sum for r = 0..j
  have hterm : ∀ r < j + 1,
      HasDerivAt
        (fun t => natChoose j r * φd r t * signPow (j - r) * natFact (j - r) *
          invF (powF (t - s) (j - r + 1)))
        x
        (natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
          invF (powF (x - s) (j - r + 1)) +
         natChoose j r * φd r x * signPow (j + 1 - r) * natFact (j + 1 - r) *
          invF (powF (x - s) (j + 1 - r + 1))) := by
    intro r hr
    have hrle : r ≤ j := Nat.lt_succ_iff.mp hr
    have h1 : HasDerivAt (fun t => φd r t * invF (powF (t - s) (j - r + 1))) x
        (φd (r + 1) x * invF (powF (x - s) (j - r + 1)) +
         φd r x * (-(natCast (j - r + 1)) * invF (powF (x - s) (j - r + 2)))) :=
      (hφ r hrle).mul (HasDerivAt.inv_sub_pow_left hne (j - r))
    have hc := HasDerivAt.const_mul (c := natChoose j r * signPow (j - r) * natFact (j - r)) h1
    have hfeq : ∀ t, (natChoose j r * signPow (j - r) * natFact (j - r)) *
        (φd r t * invF (powF (t - s) (j - r + 1))) =
        natChoose j r * φd r t * signPow (j - r) * natFact (j - r) *
        invF (powF (t - s) (j - r + 1)) := by
      intro t
      calc (natChoose j r * signPow (j - r) * natFact (j - r)) *
            (φd r t * invF (powF (t - s) (j - r + 1)))
          = ((natChoose j r * signPow (j - r) * natFact (j - r)) * φd r t) *
            invF (powF (t - s) (j - r + 1)) := (mul_assocF _ _ _).symm
        _ = (natChoose j r * φd r t * signPow (j - r) * natFact (j - r)) *
            invF (powF (t - s) (j - r + 1)) := by
            congr 1
            rw [mul_assocF (natChoose j r) (signPow (j - r)),
                mul_assocF (natChoose j r),
                mul_commF (signPow (j - r) * natFact (j - r)) (φd r t),
                ← mul_assocF (natChoose j r) (φd r t),
                ← mul_assocF (natChoose j r * φd r t)]
    have hsub1 : j + 1 - r = (j - r) + 1 := by omega
    have hdeq : (natChoose j r * signPow (j - r) * natFact (j - r)) *
        (φd (r + 1) x * invF (powF (x - s) (j - r + 1)) +
         φd r x * (-(natCast (j - r + 1)) * invF (powF (x - s) (j - r + 2)))) =
        natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
          invF (powF (x - s) (j - r + 1)) +
        natChoose j r * φd r x * signPow (j + 1 - r) * natFact (j + 1 - r) *
          invF (powF (x - s) (j + 1 - r + 1)) := by
      rw [left_distribF, hsub1]
      congr 1
      · calc (natChoose j r * signPow (j - r) * natFact (j - r)) *
              (φd (r + 1) x * invF (powF (x - s) (j - r + 1)))
            = ((natChoose j r * signPow (j - r) * natFact (j - r)) * φd (r + 1) x) *
              invF (powF (x - s) (j - r + 1)) := (mul_assocF _ _ _).symm
          _ = natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
              invF (powF (x - s) (j - r + 1)) := by
              congr 1
              rw [mul_assocF (natChoose j r) (signPow (j - r)),
                  mul_assocF (natChoose j r),
                  mul_commF (signPow (j - r) * natFact (j - r)) (φd (r + 1) x),
                  ← mul_assocF (natChoose j r) (φd (r + 1) x),
                  ← mul_assocF (natChoose j r * φd (r + 1) x)]
      · show (natChoose j r * signPow (j - r) * natFact (j - r)) *
              (φd r x * (-(natCast (j - r + 1)) * invF (powF (x - s) (j - r + 2)))) =
            natChoose j r * φd r x * (-signPow (j - r)) * (natCast (j - r + 1) * natFact (j - r)) *
              invF (powF (x - s) (j - r + 2))
        rw [neg_mulF, mul_negF, mul_negF, mul_negF, neg_mulF, neg_mulF]
        congr 1
        -- Rearrange positive factors
        calc (natChoose j r * signPow (j - r) * natFact (j - r)) *
              (φd r x * (natCast (j - r + 1) * invF (powF (x - s) (j - r + 2))))
            = ((natChoose j r * signPow (j - r) * natFact (j - r)) *
               (φd r x * natCast (j - r + 1))) * invF (powF (x - s) (j - r + 2)) := by
                rw [← mul_assocF (φd r x), ← mul_assocF]
          _ = natChoose j r * φd r x * signPow (j - r) * (natCast (j - r + 1) * natFact (j - r)) *
              invF (powF (x - s) (j - r + 2)) := by
              congr 1
              calc (natChoose j r * signPow (j - r) * natFact (j - r)) * (φd r x * natCast (j - r + 1))
                  = natChoose j r * ((signPow (j - r) * natFact (j - r)) * (φd r x * natCast (j - r + 1))) := by
                      rw [mul_assocF (natChoose j r), mul_assocF (natChoose j r)]
                _ = natChoose j r * (φd r x * (signPow (j - r) * (natCast (j - r + 1) * natFact (j - r)))) := by
                      congr 1
                      calc (signPow (j - r) * natFact (j - r)) * (φd r x * natCast (j - r + 1))
                          = φd r x * ((signPow (j - r) * natFact (j - r)) * natCast (j - r + 1)) := by
                              rw [mul_commF (φd r x), ← mul_assocF, mul_commF _ (φd r x)]
                        _ = φd r x * (signPow (j - r) * (natCast (j - r + 1) * natFact (j - r))) := by
                              congr 1; rw [mul_assocF, mul_commF (natFact (j - r))]
                _ = natChoose j r * φd r x * signPow (j - r) * (natCast (j - r + 1) * natFact (j - r)) := by
                      rw [← mul_assocF, ← mul_assocF]
    rw [hdeq] at hc
    exact hc.congr_local ⟨1, zero_lt_oneF, fun t _ _ => by
      dsimp only
      rw [hfeq t, hfeq x]⟩
  have hsum := HasDerivAt.finSum_deriv (j + 1) _ _ x hterm
  -- Now show the summed derivative equals leftKernelDeriv (j + 1) φd x s via Pascal's rule
  have hpascal :
      finSum (j + 1) (fun r =>
        natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
          invF (powF (x - s) (j - r + 1)) +
        natChoose j r * φd r x * signPow (j + 1 - r) * natFact (j + 1 - r) *
          invF (powF (x - s) (j + 1 - r + 1)))
      = leftKernelDeriv (j + 1) φd x s := by
    rw [finSum_add]
    have hA : finSum (j + 1) (fun r =>
        natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
          invF (powF (x - s) (j - r + 1)))
        = finSum j (fun r =>
            natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
              invF (powF (x - s) (j - r + 1))) +
          natChoose (j + 1) (j + 1) * φd (j + 1) x * signPow ((j + 1) - (j + 1)) *
            natFact ((j + 1) - (j + 1)) * invF (powF (x - s) ((j + 1) - (j + 1) + 1)) := by
      rw [finSum_succ]
      congr 1
      rw [natChoose_self j, natChoose_self (j + 1), Nat.sub_self, Nat.sub_self]
    have hB : finSum (j + 1) (fun r =>
        natChoose j r * φd r x * signPow (j + 1 - r) * natFact (j + 1 - r) *
          invF (powF (x - s) (j + 1 - r + 1)))
        = natChoose (j + 1) 0 * φd 0 x * signPow (j + 1 - 0) * natFact (j + 1 - 0) *
            invF (powF (x - s) (j + 1 - 0 + 1)) +
          finSum j (fun r =>
            natChoose j (r + 1) * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
              invF (powF (x - s) (j - r + 1))) := by
      rw [finSum_shift]
      congr 1
      · rw [natChoose_zero j, natChoose_zero (j + 1)]
      · apply finSum_congr
        intro r _
        have hsub : j + 1 - (r + 1) = j - r := by omega
        rw [hsub]
    unfold leftKernelDeriv
    rw [hA, hB, finSum_succ (j + 1), finSum_shift j]
    have hcomb :
        finSum j (fun r =>
          natChoose j r * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
            invF (powF (x - s) (j - r + 1))) +
        finSum j (fun r =>
          natChoose j (r + 1) * φd (r + 1) x * signPow (j - r) * natFact (j - r) *
            invF (powF (x - s) (j - r + 1))) =
        finSum j (fun r =>
          natChoose (j + 1) (r + 1) * φd (r + 1) x * signPow (j + 1 - (r + 1)) *
            natFact (j + 1 - (r + 1)) * invF (powF (x - s) (j + 1 - (r + 1) + 1))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro r _
      have hsub : j + 1 - (r + 1) = j - r := by omega
      rw [hsub, natChoose_succ_succ, right_distribF, right_distribF, right_distribF, right_distribF]
    rw [← hcomb]
    have hrearr : ∀ S1 S2 first last : F,
        (S1 + last) + (first + S2) = (first + (S1 + S2)) + last := by
      intro S1 S2 first last
      calc (S1 + last) + (first + S2)
          = (S1 + (first + S2)) + last := by
              rw [add_assocF, add_commF last (first + S2), ← add_assocF]
        _ = (first + (S1 + S2)) + last := by
              congr 1; rw [← add_assocF, add_commF S1 first, add_assocF]
    exact hrearr _ _ _ _
  rw [hpascal] at hsum
  exact hsum

theorem rightKernelDeriv_hasDeriv (j : Nat) (ad : Nat → F → F) (x s : F)
    (hne : x ≠ s)
    (ha : ∀ r ≤ j, HasDerivAt (ad r) s (ad (r + 1) s)) :
    HasDerivAt (fun t => rightKernelDeriv j ad x t) s (rightKernelDeriv (j + 1) ad x s) := by
  have hterm : ∀ r < j + 1,
      HasDerivAt
        (fun t => natChoose j r * ad r t * natFact (j - r) *
          invF (powF (x - t) (j - r + 1)))
        s
        (natChoose j r * ad (r + 1) s * natFact (j - r) *
          invF (powF (x - s) (j - r + 1)) +
         natChoose j r * ad r s * natFact (j + 1 - r) *
          invF (powF (x - s) (j + 1 - r + 1))) := by
    intro r hr
    have hrle : r ≤ j := Nat.lt_succ_iff.mp hr
    have h1 : HasDerivAt (fun t => ad r t * invF (powF (x - t) (j - r + 1))) s
        (ad (r + 1) s * invF (powF (x - s) (j - r + 1)) +
         ad r s * (natCast (j - r + 1) * invF (powF (x - s) (j - r + 2)))) :=
      (ha r hrle).mul (HasDerivAt.inv_sub_pow_right hne (j - r))
    have hc := HasDerivAt.const_mul (c := natChoose j r * natFact (j - r)) h1
    have hfeq : ∀ t, (natChoose j r * natFact (j - r)) *
        (ad r t * invF (powF (x - t) (j - r + 1))) =
        natChoose j r * ad r t * natFact (j - r) * invF (powF (x - t) (j - r + 1)) := by
      intro t
      calc (natChoose j r * natFact (j - r)) * (ad r t * invF (powF (x - t) (j - r + 1)))
          = ((natChoose j r * natFact (j - r)) * ad r t) * invF (powF (x - t) (j - r + 1)) :=
              (mul_assocF _ _ _).symm
        _ = natChoose j r * ad r t * natFact (j - r) * invF (powF (x - t) (j - r + 1)) := by
              congr 1; rw [mul_assocF, mul_commF (natFact (j - r)) (ad r t), ← mul_assocF]
    have hsub1 : j + 1 - r = (j - r) + 1 := by omega
    have hdeq : (natChoose j r * natFact (j - r)) *
        (ad (r + 1) s * invF (powF (x - s) (j - r + 1)) +
         ad r s * (natCast (j - r + 1) * invF (powF (x - s) (j - r + 2)))) =
        natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1)) +
        natChoose j r * ad r s * natFact (j + 1 - r) * invF (powF (x - s) (j + 1 - r + 1)) := by
      rw [left_distribF, hsub1]
      congr 1
      · calc (natChoose j r * natFact (j - r)) * (ad (r + 1) s * invF (powF (x - s) (j - r + 1)))
            = ((natChoose j r * natFact (j - r)) * ad (r + 1) s) * invF (powF (x - s) (j - r + 1)) :=
                (mul_assocF _ _ _).symm
          _ = natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1)) := by
                congr 1; rw [mul_assocF, mul_commF (natFact (j - r)) (ad (r + 1) s), ← mul_assocF]
      · show (natChoose j r * natFact (j - r)) *
              (ad r s * (natCast (j - r + 1) * invF (powF (x - s) (j - r + 2)))) =
            natChoose j r * ad r s * (natCast (j - r + 1) * natFact (j - r)) *
              invF (powF (x - s) (j - r + 2))
        calc (natChoose j r * natFact (j - r)) *
              (ad r s * (natCast (j - r + 1) * invF (powF (x - s) (j - r + 2))))
            = ((natChoose j r * natFact (j - r)) * (ad r s * natCast (j - r + 1))) *
              invF (powF (x - s) (j - r + 2)) := by rw [← mul_assocF (ad r s), ← mul_assocF]
          _ = natChoose j r * ad r s * (natCast (j - r + 1) * natFact (j - r)) *
              invF (powF (x - s) (j - r + 2)) := by
              congr 1
              calc (natChoose j r * natFact (j - r)) * (ad r s * natCast (j - r + 1))
                  = natChoose j r * (natFact (j - r) * (ad r s * natCast (j - r + 1))) := mul_assocF _ _ _
                _ = natChoose j r * (ad r s * (natCast (j - r + 1) * natFact (j - r))) := by
                    congr 1
                    rw [← mul_assocF, mul_commF (natFact (j - r)) (ad r s),
                        mul_assocF (ad r s), mul_commF (natFact (j - r))]
                _ = natChoose j r * ad r s * (natCast (j - r + 1) * natFact (j - r)) :=
                    (mul_assocF _ _ _).symm
    rw [hdeq] at hc
    exact hc.congr_local ⟨1, zero_lt_oneF, fun t _ _ => by dsimp only; rw [hfeq t, hfeq s]⟩
  have hsum := HasDerivAt.finSum_deriv (j + 1) _ _ s hterm
  have hpascal :
      finSum (j + 1) (fun r =>
        natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1)) +
        natChoose j r * ad r s * natFact (j + 1 - r) * invF (powF (x - s) (j + 1 - r + 1)))
      = rightKernelDeriv (j + 1) ad x s := by
    rw [finSum_add]
    have hA : finSum (j + 1) (fun r =>
        natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1)))
        = finSum j (fun r =>
            natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1))) +
          natChoose (j + 1) (j + 1) * ad (j + 1) s * natFact ((j + 1) - (j + 1)) *
            invF (powF (x - s) ((j + 1) - (j + 1) + 1)) := by
      rw [finSum_succ]
      congr 1
      rw [natChoose_self j, natChoose_self (j + 1), Nat.sub_self, Nat.sub_self]
    have hB : finSum (j + 1) (fun r =>
        natChoose j r * ad r s * natFact (j + 1 - r) * invF (powF (x - s) (j + 1 - r + 1)))
        = natChoose (j + 1) 0 * ad 0 s * natFact (j + 1 - 0) *
            invF (powF (x - s) (j + 1 - 0 + 1)) +
          finSum j (fun r =>
            natChoose j (r + 1) * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1))) := by
      rw [finSum_shift]
      congr 1
      · rw [natChoose_zero j, natChoose_zero (j + 1)]
      · apply finSum_congr
        intro r _
        have hsub : j + 1 - (r + 1) = j - r := by omega
        rw [hsub]
    unfold rightKernelDeriv
    rw [hA, hB, finSum_succ (j + 1), finSum_shift j]
    have hcomb :
        finSum j (fun r => natChoose j r * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1))) +
        finSum j (fun r => natChoose j (r + 1) * ad (r + 1) s * natFact (j - r) * invF (powF (x - s) (j - r + 1))) =
        finSum j (fun r => natChoose (j + 1) (r + 1) * ad (r + 1) s * natFact (j + 1 - (r + 1)) *
            invF (powF (x - s) (j + 1 - (r + 1) + 1))) := by
      rw [← finSum_add]
      apply finSum_congr
      intro r _
      have hsub : j + 1 - (r + 1) = j - r := by omega
      rw [hsub, natChoose_succ_succ, right_distribF, right_distribF, right_distribF]
    rw [← hcomb]
    have hrearr : ∀ S1 S2 first last : F,
        (S1 + last) + (first + S2) = (first + (S1 + S2)) + last := by
      intro S1 S2 first last
      calc (S1 + last) + (first + S2)
          = (S1 + (first + S2)) + last := by
              rw [add_assocF, add_commF last (first + S2), ← add_assocF]
        _ = (first + (S1 + S2)) + last := by
              congr 1; rw [← add_assocF, add_commF S1 first, add_assocF]
    exact hrearr _ _ _ _
  rw [hpascal] at hsum
  exact hsum

-- ============================================================================
-- 4. Off-Diagonal Commutator Kernel and Main Rigidity Theorems
-- ============================================================================

def diffOpLeftKernel (m : Nat) (a : Nat → F → F) (φd : Nat → F → F) (x s : F) : F :=
  finSum (m + 1) (fun j => a j x * leftKernelDeriv j φd x s)

def adjDiffOpRightKernel (m : Nat) (ad : Nat → Nat → F → F) (x s : F) : F :=
  finSum (m + 1) (fun j => signPow j * rightKernelDeriv j (ad j) x s)

def commutatorKernel (m : Nat) (a : Nat → F → F) (ad : Nat → Nat → F → F)
    (φd : Nat → F → F) (x s : F) : F :=
  diffOpLeftKernel m a φd x s - φd 0 x * adjDiffOpRightKernel m ad x s

theorem powF_mul_inv_powF_le {u : F} (hu : u ≠ 0) {m k : Nat} (hkm : k ≤ m) :
    powF u m * invF (powF u k) = powF u (m - k) := by
  have hm : m = (m - k) + k := by omega
  conv => lhs; rw [hm]
  rw [powF_add, mul_assocF, mul_inv_cancelF (powF_ne_zero hu k), mul_oneF]

theorem powF_mul_inv_powF_succ {u : F} (hu : u ≠ 0) (m : Nat) :
    powF u m * invF (powF u (m + 1)) = invF u := by
  rw [inv_pow_succ hu m, ← mul_assocF, mul_inv_cancelF (powF_ne_zero hu m), one_mulF]

theorem natChoose_one (n : Nat) : (natChoose n 1 : F) = natCast n := by
  unfold natChoose
  have h : natChooseVal n 1 = n := by
    induction n with
    | zero => rfl
    | succ k ih =>
      have h0 : natChooseVal k 0 = 1 := by cases k <;> rfl
      change natChooseVal k 0 + natChooseVal k 1 = k + 1
      rw [h0, ih]; omega
  rw [h]

theorem natCast_mul_natFact_pred {m : Nat} (hm : 1 ≤ m) :
    (natCast m : F) * natFact (m - 1) = natFact m := by
  cases m with
  | zero => omega
  | succ k => rfl

-- Helper: for j < m - 1, (x - s)^m * (a_j(x) * leftKernelDeriv j - φ(x) * (-1)^j * rightKernelDeriv j) -> 0
theorem term_lt_pred_limit {m j : Nat} (hj : j + 2 ≤ m)
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F) (x : F)
    (hcont : ∀ r ≤ j, ContinuousAt (ad j r) x) :
    HasLeftLimitAt
      (fun s => powF (x - s) m *
        (a j x * leftKernelDeriv j φd x s - φd 0 x * (signPow j * rightKernelDeriv j (ad j) x s)))
      x 0 := by
  have hL : HasLeftLimitAt (fun s => powF (x - s) m * (a j x * leftKernelDeriv j φd x s)) x 0 := by
    have hsum : HasLeftLimitAt
        (fun s => finSum (j + 1) (fun r =>
          (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))) *
            powF (x - s) (m - (j - r + 1))))
        x (finSum (j + 1) (fun _ => (0 : F))) := by
      apply HasLeftLimitAt.finSum_lim
      intro r hr
      have hge : 1 ≤ m - (j - r + 1) := by omega
      have h := (HasLeftLimitAt.const (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))) x).mul
        (HasLeftLimitAt.pow_id_sub x (m - (j - r + 1)) hge)
      rw [mul_zeroF] at h
      exact h
    rw [finSum_eq_zero (fun _ _ => rfl)] at hsum
    refine hsum.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
    have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
    unfold leftKernelDeriv
    rw [← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr
    intro r hr
    have hle : j - r + 1 ≤ m := by omega
    calc (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))) * powF (x - s) (m - (j - r + 1))
        = (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))) *
            (powF (x - s) m * invF (powF (x - s) (j - r + 1))) := by
              rw [powF_mul_inv_powF_le hxs hle]
      _ = powF (x - s) m * (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r) *
            invF (powF (x - s) (j - r + 1)))) := by
            rw [← mul_assocF (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))),
                mul_commF (a j x * (natChoose j r * φd r x * signPow (j - r) * natFact (j - r))) (powF (x - s) m),
                mul_assocF (powF (x - s) m), mul_assocF (a j x)]
  have hR : HasLeftLimitAt
      (fun s => powF (x - s) m * (φd 0 x * (signPow j * rightKernelDeriv j (ad j) x s))) x 0 := by
    have hsum : HasLeftLimitAt
        (fun s => finSum (j + 1) (fun r =>
          (φd 0 x * signPow j * natChoose j r * natFact (j - r)) *
            (ad j r s * powF (x - s) (m - (j - r + 1)))))
        x (finSum (j + 1) (fun _ => (0 : F))) := by
      apply HasLeftLimitAt.finSum_lim
      intro r hr
      have hrle : r ≤ j := Nat.lt_succ_iff.mp hr
      have hge : 1 ≤ m - (j - r + 1) := by omega
      have hprod := (hcont r hrle).toLeft.mul (HasLeftLimitAt.pow_id_sub x (m - (j - r + 1)) hge)
      rw [mul_zeroF] at hprod
      have h := (HasLeftLimitAt.const (φd 0 x * signPow j * natChoose j r * natFact (j - r)) x).mul hprod
      rw [mul_zeroF] at h
      exact h
    rw [finSum_eq_zero (fun _ _ => rfl)] at hsum
    refine hsum.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
    have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
    unfold rightKernelDeriv
    rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
    apply finSum_congr
    intro r hr
    have hle : j - r + 1 ≤ m := by omega
    rw [← powF_mul_inv_powF_le hxs hle]
    calc (φd 0 x * signPow j * natChoose j r * natFact (j - r)) *
          (ad j r s * (powF (x - s) m * invF (powF (x - s) (j - r + 1))))
        = powF (x - s) m *
          ((φd 0 x * signPow j * natChoose j r * natFact (j - r)) *
            (ad j r s * invF (powF (x - s) (j - r + 1)))) := by
          rw [← mul_assocF (ad j r s), mul_commF (ad j r s) (powF (x - s) m),
              mul_assocF (powF (x - s) m), ← mul_assocF, mul_commF _ (powF (x - s) m), mul_assocF]
      _ = powF (x - s) m * (φd 0 x * (signPow j *
            (natChoose j r * ad j r s * natFact (j - r) * invF (powF (x - s) (j - r + 1))))) := by
          congr 1
          rw [mul_assocF (φd 0 x), mul_assocF (φd 0 x), mul_assocF (φd 0 x)]
          congr 1
          rw [mul_assocF (signPow j), mul_assocF (signPow j)]
          congr 1
          rw [mul_assocF (natChoose j r), ← mul_assocF (natFact (j - r)),
              mul_commF (natFact (j - r)) (ad j r s), mul_assocF (ad j r s),
              ← mul_assocF (natChoose j r), ← mul_assocF (natChoose j r * ad j r s)]
  have hsub := hL.sub hR
  rw [sub_selfF] at hsub
  exact hsub.congr_local ⟨1, zero_lt_oneF, fun s _ _ => (left_distrib_sub _ _ _).symm⟩

-- Helper: for j = m - 1, (x - s)^m * (a_{m-1}(x)*L_{m-1} - φ(x)*(-1)^{m-1}*R_{m-1}) -> 0
theorem term_pred_limit {m : Nat} (hm : 1 ≤ m)
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F) (x : F)
    (had0 : ad (m - 1) 0 = a (m - 1))
    (hcont : ∀ r ≤ m - 1, ContinuousAt (ad (m - 1) r) x) :
    HasLeftLimitAt
      (fun s => powF (x - s) m *
        (a (m - 1) x * leftKernelDeriv (m - 1) φd x s -
         φd 0 x * (signPow (m - 1) * rightKernelDeriv (m - 1) (ad (m - 1)) x s)))
      x 0 := by
  let j := m - 1
  have hjm : j + 1 = m := by omega
  have hL : HasLeftLimitAt
      (fun s => powF (x - s) m * (a j x * leftKernelDeriv j φd x s))
      x (a j x * φd 0 x * signPow j * natFact j) := by
    have hr0 : HasLeftLimitAt
        (fun _ => a j x * φd 0 x * signPow j * natFact j)
        x (a j x * φd 0 x * signPow j * natFact j) := HasLeftLimitAt.const _ x
    have hrest : HasLeftLimitAt
        (fun s => finSum j (fun k =>
          (a j x * (natChoose j (k + 1) * φd (k + 1) x * signPow (j - (k + 1)) * natFact (j - (k + 1)))) *
            powF (x - s) (k + 1)))
        x (finSum j (fun _ => (0 : F))) := by
      apply HasLeftLimitAt.finSum_lim
      intro k _
      have h := (HasLeftLimitAt.const (a j x * (natChoose j (k + 1) * φd (k + 1) x * signPow (j - (k + 1)) * natFact (j - (k + 1)))) x).mul
        (HasLeftLimitAt.pow_id_sub x (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
      rw [mul_zeroF] at h
      exact h
    rw [finSum_eq_zero (fun _ _ => rfl)] at hrest
    have hadd := hr0.add hrest
    rw [add_zeroF] at hadd
    refine hadd.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
    have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
    unfold leftKernelDeriv
    rw [finSum_shift j, left_distribF, left_distribF]
    congr 1
    · rw [natChoose_zero, one_mulF, Nat.sub_zero, hjm]
      calc a j x * φd 0 x * signPow j * natFact j
          = (a j x * (φd 0 x * signPow j * natFact j)) * 1 := by
              rw [mul_oneF, mul_assocF (a j x), mul_assocF (a j x)]
        _ = (a j x * (φd 0 x * signPow j * natFact j)) * (powF (x - s) m * invF (powF (x - s) m)) := by
              rw [mul_inv_cancelF (powF_ne_zero hxs m)]
        _ = powF (x - s) m * (a j x * (φd 0 x * signPow j * natFact j * invF (powF (x - s) m))) := by
              rw [← mul_assocF (a j x * _), mul_commF (a j x * _) (powF (x - s) m),
                  mul_assocF (powF (x - s) m), mul_assocF (a j x)]
    · rw [← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr
      intro k hk
      have hsub : m - (j - (k + 1) + 1) = k + 1 := by omega
      have hle : j - (k + 1) + 1 ≤ m := by omega
      have hpow := powF_mul_inv_powF_le hxs hle
      rw [hsub] at hpow
      rw [← hpow]
      rw [← mul_assocF (a j x * (natChoose j (k + 1) * φd (k + 1) x * signPow (j - (k + 1)) * natFact (j - (k + 1)))),
          mul_commF (a j x * (natChoose j (k + 1) * φd (k + 1) x * signPow (j - (k + 1)) * natFact (j - (k + 1)))) (powF (x - s) m),
          mul_assocF (powF (x - s) m), mul_assocF (a j x)]
  have hR : HasLeftLimitAt
      (fun s => powF (x - s) m * (φd 0 x * (signPow j * rightKernelDeriv j (ad j) x s)))
      x (a j x * φd 0 x * signPow j * natFact j) := by
    have hr0 : HasLeftLimitAt
        (fun s => ad j 0 s * (φd 0 x * signPow j * natFact j))
        x (a j x * φd 0 x * signPow j * natFact j) := by
      have h := (hcont 0 (Nat.zero_le j)).toLeft.mul (HasLeftLimitAt.const (φd 0 x * signPow j * natFact j) x)
      have hlim : ad j 0 x * (φd 0 x * signPow j * natFact j) = a j x * φd 0 x * signPow j * natFact j := by
        change ad (m - 1) 0 x * (φd 0 x * signPow j * natFact j) = _
        rw [had0, ← mul_assocF (a j x), ← mul_assocF (a j x)]
      rwa [hlim] at h
    have hrest : HasLeftLimitAt
        (fun s => finSum j (fun k =>
          (φd 0 x * signPow j * natChoose j (k + 1) * natFact (j - (k + 1))) *
            (ad j (k + 1) s * powF (x - s) (k + 1))))
        x (finSum j (fun _ => (0 : F))) := by
      apply HasLeftLimitAt.finSum_lim
      intro k hk
      have hkle : k + 1 ≤ j := by omega
      have hprod := (hcont (k + 1) hkle).toLeft.mul
        (HasLeftLimitAt.pow_id_sub x (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
      rw [mul_zeroF] at hprod
      have h := (HasLeftLimitAt.const (φd 0 x * signPow j * natChoose j (k + 1) * natFact (j - (k + 1))) x).mul hprod
      rw [mul_zeroF] at h
      exact h
    rw [finSum_eq_zero (fun _ _ => rfl)] at hrest
    have hadd := hr0.add hrest
    rw [add_zeroF] at hadd
    refine hadd.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
    have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
    unfold rightKernelDeriv
    rw [finSum_shift j, left_distribF, left_distribF, left_distribF]
    congr 1
    · rw [natChoose_zero, one_mulF, Nat.sub_zero, hjm]
      calc ad j 0 s * (φd 0 x * signPow j * natFact j)
          = (ad j 0 s * (φd 0 x * signPow j * natFact j)) * (powF (x - s) m * invF (powF (x - s) m)) := by
              rw [mul_inv_cancelF (powF_ne_zero hxs m), mul_oneF]
        _ = powF (x - s) m * (φd 0 x * (signPow j * (ad j 0 s * natFact j * invF (powF (x - s) m)))) := by
              rw [← mul_assocF (ad j 0 s * _), mul_commF (ad j 0 s * _) (powF (x - s) m),
                  mul_assocF (powF (x - s) m)]
              congr 1
              rw [mul_commF (ad j 0 s) (φd 0 x * signPow j * natFact j),
                  mul_assocF (φd 0 x), mul_assocF (φd 0 x), mul_assocF (signPow j),
                  mul_commF (natFact j) (ad j 0 s), mul_assocF (φd 0 x), mul_assocF (signPow j)]
    · rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr
      intro k hk
      have hsub : m - (j - (k + 1) + 1) = k + 1 := by omega
      have hle : j - (k + 1) + 1 ≤ m := by omega
      have hpow := powF_mul_inv_powF_le hxs hle
      rw [hsub] at hpow
      rw [← hpow]
      calc (φd 0 x * signPow j * natChoose j (k + 1) * natFact (j - (k + 1))) *
            (ad j (k + 1) s * (powF (x - s) m * invF (powF (x - s) (j - (k + 1) + 1))))
          = powF (x - s) m *
            ((φd 0 x * signPow j * natChoose j (k + 1) * natFact (j - (k + 1))) *
              (ad j (k + 1) s * invF (powF (x - s) (j - (k + 1) + 1)))) := by
            rw [← mul_assocF (ad j (k + 1) s), mul_commF (ad j (k + 1) s) (powF (x - s) m),
                mul_assocF (powF (x - s) m), ← mul_assocF, mul_commF _ (powF (x - s) m), mul_assocF]
        _ = powF (x - s) m * (φd 0 x * (signPow j *
              (natChoose j (k + 1) * ad j (k + 1) s * natFact (j - (k + 1)) *
                invF (powF (x - s) (j - (k + 1) + 1))))) := by
            congr 1
            rw [mul_assocF (φd 0 x), mul_assocF (φd 0 x), mul_assocF (φd 0 x)]
            congr 1
            rw [mul_assocF (signPow j), mul_assocF (signPow j)]
            congr 1
            rw [mul_assocF (natChoose j (k + 1)), ← mul_assocF (natFact (j - (k + 1))),
                mul_commF (natFact (j - (k + 1))) (ad j (k + 1) s), mul_assocF (ad j (k + 1) s),
                ← mul_assocF (natChoose j (k + 1)), ← mul_assocF (natChoose j (k + 1) * ad j (k + 1) s)]
  have hsub := hL.sub hR
  rw [sub_selfF] at hsub
  exact hsub.congr_local ⟨1, zero_lt_oneF, fun s _ _ => (left_distrib_sub _ _ _).symm⟩

-- Helper: for j = m (m ≥ 1), the leading commutator term tends to (-1)^{m-1} * m! * a_m(x) * φ'(x)
theorem term_top_limit {m : Nat} (hm : 1 ≤ m)
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F) (x : F)
    (had0 : ad m 0 = a m)
    (hderiv : HasDerivAt (a m) x (ad m 1 x))
    (hcont : ∀ r ≤ m, ContinuousAt (ad m r) x) :
    HasLeftLimitAt
      (fun s => powF (x - s) m *
        (a m x * leftKernelDeriv m φd x s - φd 0 x * (signPow m * rightKernelDeriv m (ad m) x s)))
      x (signPow (m - 1) * natFact m * a m x * φd 1 x) := by
  -- Separate r = 0, r = 1, and r >= 2 (k = r - 2 in 0 .. m - 2)
  have hm_eq : m = (m - 1) + 1 := by omega
  -- Part A: r = 0 difference -> signPow m * natFact m * φd 0 x * ad m 1 x
  have h0 : HasLeftLimitAt
      (fun s => signPow m * natFact m * φd 0 x * ((a m x - a m s) * invF (x - s)))
      x (signPow m * natFact m * φd 0 x * ad m 1 x) := by
    have hdq : HasLeftLimitAt (fun s => (a m x - a m s) * invF (x - s)) x (ad m 1 x) := by
      refine hderiv.toLeft.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
      have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
      have hsx : s - x ≠ 0 := fun h => hxs (by rw [← neg_subF s x, h, neg_zeroF])
      rw [div_eq_mul_invF]
      have hneg_inv : invF (s - x) = -(invF (x - s)) := by
        have h1 : (s - x) * (-(invF (x - s))) = 1 := by
          rw [mul_negF, ← neg_mulF, neg_subF, mul_inv_cancelF hxs]
        have h2 : invF (s - x) * ((s - x) * (-(invF (x - s)))) = invF (s - x) * 1 :=
          congrArg (fun t => invF (s - x) * t) h1
        rw [← mul_assocF, inv_mul_cancelF hsx, one_mulF, mul_oneF] at h2
        exact h2.symm
      rw [hneg_inv, mul_negF, ← neg_mulF, neg_subF]
    exact (HasLeftLimitAt.const _ x).mul hdq
  -- Part B: r = 1 LHS - r = 1 RHS -> signPow (m-1) * natFact m * a m x * φd 1 x - signPow m * natFact m * φd 0 x * ad m 1 x
  have h1 : HasLeftLimitAt
      (fun s => signPow (m - 1) * natFact m * a m x * φd 1 x -
                signPow m * natFact m * φd 0 x * ad m 1 s)
      x (signPow (m - 1) * natFact m * a m x * φd 1 x -
         signPow m * natFact m * φd 0 x * ad m 1 x) := by
    exact (HasLeftLimitAt.const _ x).sub
      ((HasLeftLimitAt.const _ x).mul (hcont 1 hm).toLeft)
  -- Part C: r >= 2 (only present when m >= 2) -> 0
  have hrestL : HasLeftLimitAt
      (fun s => finSum (m - 1) (fun k =>
        (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))) *
          powF (x - s) (k + 1)))
      x 0 := by
    have h := HasLeftLimitAt.finSum_lim (m - 1)
      (fun k s => (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))) *
        powF (x - s) (k + 1))
      (fun _ => 0) x (fun k _ => by
        have hk := (HasLeftLimitAt.const (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))) x).mul
          (HasLeftLimitAt.pow_id_sub x (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
        rw [mul_zeroF] at hk; exact hk)
    rw [finSum_eq_zero (fun _ _ => rfl)] at h
    exact h
  have hrestR : HasLeftLimitAt
      (fun s => finSum (m - 1) (fun k =>
        (φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) *
          (ad m (k + 2) s * powF (x - s) (k + 1))))
      x 0 := by
    have h := HasLeftLimitAt.finSum_lim (m - 1)
      (fun k s => (φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) *
        (ad m (k + 2) s * powF (x - s) (k + 1)))
      (fun _ => 0) x (fun k hk => by
        have hkle : k + 2 ≤ m := by omega
        have hp := (hcont (k + 2) hkle).toLeft.mul
          (HasLeftLimitAt.pow_id_sub x (k + 1) (Nat.succ_le_succ (Nat.zero_le k)))
        rw [mul_zeroF] at hp
        have hc := (HasLeftLimitAt.const (φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) x).mul hp
        rw [mul_zeroF] at hc; exact hc)
    rw [finSum_eq_zero (fun _ _ => rfl)] at h
    exact h
  have hcomb := (h0.add h1).add (hrestL.sub hrestR)
  have hlim_simp :
      (signPow m * natFact m * φd 0 x * ad m 1 x +
       (signPow (m - 1) * natFact m * a m x * φd 1 x -
        signPow m * natFact m * φd 0 x * ad m 1 x)) + (0 - 0)
      = signPow (m - 1) * natFact m * a m x * φd 1 x := by
    rw [sub_selfF, add_zeroF, sub_eq_add_negF, add_commF (signPow (m - 1) * natFact m * a m x * φd 1 x),
        ← add_assocF, add_right_negF, zero_addF]
  rw [hlim_simp] at hcomb
  refine hcomb.congr_local ⟨1, zero_lt_oneF, fun s hslt _ => ?_⟩
  have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hslt)
  -- Expand leftKernelDeriv m and rightKernelDeriv m by shifting twice
  have hLexp : powF (x - s) m * (a m x * leftKernelDeriv m φd x s) =
      signPow m * natFact m * φd 0 x * (a m x * invF (x - s)) +
      signPow (m - 1) * natFact m * a m x * φd 1 x +
      finSum (m - 1) (fun k =>
        (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))) *
          powF (x - s) (k + 1)) := by
    unfold leftKernelDeriv
    have hshift : finSum (m + 1)
        (fun r => natChoose m r * φd r x * signPow (m - r) * natFact (m - r) * invF (powF (x - s) (m - r + 1))) =
        natChoose m 0 * φd 0 x * signPow (m - 0) * natFact (m - 0) * invF (powF (x - s) (m - 0 + 1)) +
        (natChoose m 1 * φd 1 x * signPow (m - 1) * natFact (m - 1) * invF (powF (x - s) (m - 1 + 1)) +
         finSum (m - 1) (fun k =>
           natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)) *
             invF (powF (x - s) (m - (k + 2) + 1)))) := by
      rw [finSum_shift m]
      congr 1
      have hsh2 := finSum_shift (m - 1) (fun r =>
        natChoose m (r + 1) * φd (r + 1) x * signPow (m - (r + 1)) * natFact (m - (r + 1)) *
          invF (powF (x - s) (m - (r + 1) + 1)))
      rw [← hm_eq] at hsh2
      exact hsh2.trans (by
        congr 1
        rw [← hm_eq])
    rw [hshift, left_distribF, left_distribF, left_distribF, left_distribF, ← add_assocF]
    congr 1
    · congr 1
      · rw [natChoose_zero, one_mulF, Nat.sub_zero]
        calc powF (x - s) m * (a m x * (φd 0 x * signPow m * natFact m * invF (powF (x - s) (m + 1))))
            = (a m x * (φd 0 x * signPow m * natFact m)) * (powF (x - s) m * invF (powF (x - s) (m + 1))) := by
                rw [← mul_assocF (a m x * (φd 0 x * signPow m * natFact m)),
                    mul_commF (a m x * (φd 0 x * signPow m * natFact m)) (powF (x - s) m),
                    mul_assocF (powF (x - s) m), mul_assocF (a m x)]
          _ = (a m x * (φd 0 x * signPow m * natFact m)) * invF (x - s) := by
                rw [powF_mul_inv_powF_succ hxs m]
          _ = signPow m * natFact m * φd 0 x * (a m x * invF (x - s)) := by
                rw [mul_commF (a m x) (φd 0 x * signPow m * natFact m), mul_assocF _ (a m x)]
                congr 1
                rw [mul_commF (φd 0 x) (signPow m), mul_assocF (signPow m),
                    mul_commF (φd 0 x) (natFact m), ← mul_assocF (signPow m)]
      · have hsub1 : m - 1 + 1 = m := by omega
        rw [natChoose_one, hsub1]
        calc powF (x - s) m * (a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1) * invF (powF (x - s) m)))
            = (a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1))) * (powF (x - s) m * invF (powF (x - s) m)) := by
                rw [← mul_assocF (a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1))),
                    mul_commF (a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1))) (powF (x - s) m),
                    mul_assocF (powF (x - s) m), mul_assocF (a m x)]
          _ = a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1)) := by
                rw [mul_inv_cancelF (powF_ne_zero hxs m), mul_oneF]
          _ = signPow (m - 1) * natFact m * a m x * φd 1 x := by
                rw [← natCast_mul_natFact_pred hm]
                calc a m x * (natCast m * φd 1 x * signPow (m - 1) * natFact (m - 1))
                    = a m x * (signPow (m - 1) * (natCast m * natFact (m - 1)) * φd 1 x) := by
                        congr 1
                        rw [mul_assocF (natCast m) (φd 1 x), mul_commF (φd 1 x) (signPow (m - 1)),
                            ← mul_assocF (natCast m), mul_commF (natCast m) (signPow (m - 1)),
                            mul_assocF (signPow (m - 1)), mul_assocF (signPow (m - 1)),
                            mul_assocF (natCast m), mul_commF (φd 1 x) (natFact (m - 1)),
                            ← mul_assocF (natCast m), ← mul_assocF (signPow (m - 1))]
                  _ = signPow (m - 1) * (natCast m * natFact (m - 1)) * a m x * φd 1 x := by
                        rw [← mul_assocF (a m x), mul_commF (a m x) (signPow (m - 1) * (natCast m * natFact (m - 1)))]
    · rw [← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr
      intro k hk
      have hsub : m - (m - (k + 2) + 1) = k + 1 := by omega
      have hle : m - (k + 2) + 1 ≤ m := by omega
      have hpow := powF_mul_inv_powF_le hxs hle
      rw [hsub] at hpow
      rw [← hpow]
      rw [← mul_assocF (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))),
          mul_commF (a m x * (natChoose m (k + 2) * φd (k + 2) x * signPow (m - (k + 2)) * natFact (m - (k + 2)))) (powF (x - s) m),
          mul_assocF (powF (x - s) m), mul_assocF (a m x)]
  have hRexp : powF (x - s) m * (φd 0 x * (signPow m * rightKernelDeriv m (ad m) x s)) =
      signPow m * natFact m * φd 0 x * (a m s * invF (x - s)) +
      signPow m * natFact m * φd 0 x * ad m 1 s +
      finSum (m - 1) (fun k =>
        (φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) *
          (ad m (k + 2) s * powF (x - s) (k + 1))) := by
    unfold rightKernelDeriv
    have hshift : finSum (m + 1)
        (fun r => natChoose m r * ad m r s * natFact (m - r) * invF (powF (x - s) (m - r + 1))) =
        natChoose m 0 * ad m 0 s * natFact (m - 0) * invF (powF (x - s) (m - 0 + 1)) +
        (natChoose m 1 * ad m 1 s * natFact (m - 1) * invF (powF (x - s) (m - 1 + 1)) +
         finSum (m - 1) (fun k =>
           natChoose m (k + 2) * ad m (k + 2) s * natFact (m - (k + 2)) *
             invF (powF (x - s) (m - (k + 2) + 1)))) := by
      rw [finSum_shift m]
      congr 1
      have hsh2 := finSum_shift (m - 1) (fun r =>
        natChoose m (r + 1) * ad m (r + 1) s * natFact (m - (r + 1)) *
          invF (powF (x - s) (m - (r + 1) + 1)))
      rw [← hm_eq] at hsh2
      exact hsh2.trans (by
        congr 1
        rw [← hm_eq])
    rw [hshift, left_distribF, left_distribF, left_distribF, left_distribF, left_distribF, left_distribF, ← add_assocF]
    congr 1
    · congr 1
      · rw [natChoose_zero, one_mulF, Nat.sub_zero, had0]
        calc powF (x - s) m * (φd 0 x * (signPow m * (a m s * natFact m * invF (powF (x - s) (m + 1)))))
            = (φd 0 x * (signPow m * (a m s * natFact m))) * (powF (x - s) m * invF (powF (x - s) (m + 1))) := by
                rw [← mul_assocF (φd 0 x * (signPow m * (a m s * natFact m))),
                    mul_commF (φd 0 x * (signPow m * (a m s * natFact m))) (powF (x - s) m),
                    mul_assocF (powF (x - s) m), mul_assocF (φd 0 x), mul_assocF (signPow m)]
          _ = (φd 0 x * (signPow m * (a m s * natFact m))) * invF (x - s) := by
                rw [powF_mul_inv_powF_succ hxs m]
          _ = signPow m * natFact m * φd 0 x * (a m s * invF (x - s)) := by
                rw [mul_commF (a m s) (natFact m), ← mul_assocF (signPow m), ← mul_assocF (φd 0 x),
                    mul_commF (φd 0 x) (signPow m * natFact m), mul_assocF (signPow m * natFact m * φd 0 x)]
      · have hsub1 : m - 1 + 1 = m := by omega
        rw [natChoose_one, hsub1]
        calc powF (x - s) m * (φd 0 x * (signPow m * (natCast m * ad m 1 s * natFact (m - 1) * invF (powF (x - s) m))))
            = (φd 0 x * (signPow m * (natCast m * ad m 1 s * natFact (m - 1)))) * (powF (x - s) m * invF (powF (x - s) m)) := by
                rw [← mul_assocF (φd 0 x * (signPow m * (natCast m * ad m 1 s * natFact (m - 1)))),
                    mul_commF (φd 0 x * (signPow m * (natCast m * ad m 1 s * natFact (m - 1)))) (powF (x - s) m),
                    mul_assocF (powF (x - s) m), mul_assocF (φd 0 x), mul_assocF (signPow m)]
          _ = φd 0 x * (signPow m * (natCast m * ad m 1 s * natFact (m - 1))) := by
                rw [mul_inv_cancelF (powF_ne_zero hxs m), mul_oneF]
          _ = signPow m * natFact m * φd 0 x * ad m 1 s := by
                rw [← natCast_mul_natFact_pred hm]
                rw [mul_assocF (natCast m), mul_commF (ad m 1 s) (natFact (m - 1)),
                    ← mul_assocF (natCast m), ← mul_assocF (signPow m),
                    ← mul_assocF (φd 0 x), mul_commF (φd 0 x) (signPow m * (natCast m * natFact (m - 1)))]
    · rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_mul_left]
      apply finSum_congr
      intro k hk
      have hsub : m - (m - (k + 2) + 1) = k + 1 := by omega
      have hle : m - (k + 2) + 1 ≤ m := by omega
      have hpow := powF_mul_inv_powF_le hxs hle
      rw [hsub] at hpow
      rw [← hpow]
      symm
      calc (φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) *
            (ad m (k + 2) s * (powF (x - s) m * invF (powF (x - s) (m - (k + 2) + 1))))
          = powF (x - s) m *
            ((φd 0 x * signPow m * natChoose m (k + 2) * natFact (m - (k + 2))) *
              (ad m (k + 2) s * invF (powF (x - s) (m - (k + 2) + 1)))) := by
            rw [← mul_assocF (ad m (k + 2) s), mul_commF (ad m (k + 2) s) (powF (x - s) m),
                mul_assocF (powF (x - s) m), ← mul_assocF, mul_commF _ (powF (x - s) m), mul_assocF]
        _ = powF (x - s) m * (φd 0 x * (signPow m *
              (natChoose m (k + 2) * ad m (k + 2) s * natFact (m - (k + 2)) *
                invF (powF (x - s) (m - (k + 2) + 1))))) := by
            congr 1
            rw [mul_assocF (φd 0 x), mul_assocF (φd 0 x), mul_assocF (φd 0 x)]
            congr 1
            rw [mul_assocF (signPow m), mul_assocF (signPow m)]
            congr 1
            rw [mul_assocF (natChoose m (k + 2)), ← mul_assocF (natFact (m - (k + 2))),
                mul_commF (natFact (m - (k + 2))) (ad m (k + 2) s), mul_assocF (ad m (k + 2) s),
                ← mul_assocF (natChoose m (k + 2)), ← mul_assocF (natChoose m (k + 2) * ad m (k + 2) s)]
  rw [left_distrib_sub, hLexp, hRexp]
  have hsub0 : signPow m * natFact m * φd 0 x * ((a m x - a m s) * invF (x - s)) =
      signPow m * natFact m * φd 0 x * (a m x * invF (x - s)) -
      signPow m * natFact m * φd 0 x * (a m s * invF (x - s)) := by
    rw [right_distrib_sub, left_distrib_sub]
  rw [hsub0]
  have halg : ∀ A B C D E G : F, ((A - D) + (B - E)) + (C - G) = (A + B + C) - (D + E + G) := by
    intro A B C D E G
    rw [sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF, neg_addF, neg_addF]
    calc ((A + -D) + (B + -E)) + (C + -G)
        = (A + B + (-D + -E)) + (C + -G) := by
            congr 1
            rw [add_assocF A (-D), ← add_assocF (-D) B, add_commF (-D) B, add_assocF B (-D), ← add_assocF]
      _ = (A + B + C) + (-D + -E + -G) := by
            rw [add_assocF (A + B), ← add_assocF (-D + -E) C, add_commF (-D + -E) C,
                add_assocF C (-D + -E), ← add_assocF]
  exact halg _ _ _ _ _ _

/-- **Theorem 1 (Exact Leading Asymptotic Limit of the Off-Diagonal Commutator Kernel):**
For any linear differential operator `L = ∑_{j=0}^m a_j(x) ∂_x^j` of order `m ≥ 1`
and any equilibrium distribution `φ`, the scaled off-diagonal commutator kernel
`(x - s)^m * C_m(a, φ)(x, s)` has the exact left limit
`(-1)^(m-1) * m! * a_m(x) * φ'(x)` as `s → x⁻`. -/
theorem commutator_leading_limit {m : Nat} (hm : 1 ≤ m)
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F) (x : F)
    (had0 : ∀ j ≤ m, ad j 0 = a j)
    (hderiv : HasDerivAt (a m) x (ad m 1 x))
    (hcont : ∀ j ≤ m, ∀ r ≤ j, ContinuousAt (ad j r) x) :
    HasLeftLimitAt
      (fun s => powF (x - s) m * commutatorKernel m a ad φd x s)
      x (signPow (m - 1) * natFact m * a m x * φd 1 x) := by
  have hm_eq : m + 1 = ((m - 1) + 1) + 1 := by omega
  have hbelow : HasLeftLimitAt
      (fun s => finSum (m - 1) (fun j =>
        powF (x - s) m * (a j x * leftKernelDeriv j φd x s - φd 0 x * (signPow j * rightKernelDeriv j (ad j) x s))))
      x 0 := by
    have h := HasLeftLimitAt.finSum_lim (m - 1)
      (fun j s => powF (x - s) m * (a j x * leftKernelDeriv j φd x s - φd 0 x * (signPow j * rightKernelDeriv j (ad j) x s)))
      (fun _ => 0) x
      (fun j hj => term_lt_pred_limit (by omega) a ad φd x (fun r hr => hcont j (by omega) r hr))
    rw [finSum_eq_zero (fun _ _ => rfl)] at h
    exact h
  have hpred := term_pred_limit hm a ad φd x (had0 (m - 1) (by omega)) (fun r hr => hcont (m - 1) (by omega) r hr)
  have htop := term_top_limit hm a ad φd x (had0 m (Nat.le_refl m)) hderiv (fun r hr => hcont m (Nat.le_refl m) r hr)
  have htot := (hbelow.add hpred).add htop
  rw [zero_addF, zero_addF] at htot
  refine htot.congr_local ⟨1, zero_lt_oneF, fun s _ _ => ?_⟩
  unfold commutatorKernel diffOpLeftKernel adjDiffOpRightKernel
  rw [← finSum_mul_left (m + 1) (φd 0 x), ← finSum_sub, ← finSum_mul_left (m + 1) (powF (x - s) m)]
  conv => rhs; rw [hm_eq]
  rw [finSum_succ, finSum_succ]
  have hm1 : (m - 1) + 1 = m := by omega
  rw [hm1]

/-- **Theorem 2 (Pointwise Leading-Coefficient Obstruction):**
If a linear differential operator `L = ∑_{j=0}^m a_j(x) ∂_x^j` of order `m ≥ 1`
commutes with `K_φ` (so its off-diagonal commutator kernel vanishes for `s < x`
near `x`), then `a_m(x) * φ'(x) = 0`. -/
theorem commutator_leading_obstruction {m : Nat} (hm : 1 ≤ m)
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F) (x : F)
    (had0 : ∀ j ≤ m, ad j 0 = a j)
    (hderiv : HasDerivAt (a m) x (ad m 1 x))
    (hcont : ∀ j ≤ m, ∀ r ≤ j, ContinuousAt (ad j r) x)
    (hcomm : ∃ δ : F, 0 < δ ∧ ∀ s : F, s < x → x - s < δ → commutatorKernel m a ad φd x s = 0) :
    a m x * φd 1 x = 0 := by
  have hlim := commutator_leading_limit hm a ad φd x had0 hderiv hcont
  rcases hcomm with ⟨δ, hδ, hzero⟩
  have hlim0 : HasLeftLimitAt (fun s => powF (x - s) m * commutatorKernel m a ad φd x s) x 0 :=
    (HasLeftLimitAt.const 0 x).congr_local ⟨δ, hδ, fun s hslt hdist => by
      rw [hzero s hslt hdist, mul_zeroF]⟩
  have heq : signPow (m - 1) * natFact m * a m x * φd 1 x = 0 := hlim.unique hlim0
  rw [mul_assocF (signPow (m - 1) * natFact m)] at heq
  rcases eq_zero_of_mul_eq_zero heq with hc | hres
  · exact absurd hc (mul_ne_zeroF (signPow_ne_zero (m - 1)) (natFact_ne_zero m))
  · exact hres

/-- **Theorem 3 (Order-Zero Rigidity):**
For a zeroth-order operator `L u = a_0(x) u`, vanishing of the off-diagonal
commutator kernel on an open interval `(p, q)` where `φ` does not vanish
forces `a_0` to be constant on `(p, q)`. -/
theorem order_zero_rigidity {p q : F}
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F)
    (had0 : ad 0 0 = a 0)
    (hφne : ∀ x : F, p < x → x < q → φd 0 x ≠ 0)
    (hcomm : ∀ x s : F, p < s → s < x → x < q → commutatorKernel 0 a ad φd x s = 0) :
    ∀ x y : F, p < x → x < q → p < y → y < q → a 0 x = a 0 y := by
  have hpair : ∀ x s : F, p < s → s < x → x < q → a 0 x = a 0 s := by
    intro x s hps hsx hxq
    have hc := hcomm x s hps hsx hxq
    unfold commutatorKernel diffOpLeftKernel adjDiffOpRightKernel at hc
    change (0 + a 0 x * leftKernelDeriv 0 φd x s) -
      φd 0 x * (0 + signPow 0 * rightKernelDeriv 0 (ad 0) x s) = 0 at hc
    rw [zero_addF, zero_addF, leftKernelDeriv_zero, rightKernelDeriv_zero, had0] at hc
    change a 0 x * (φd 0 x * invF (x - s)) - φd 0 x * (1 * (a 0 s * invF (x - s))) = 0 at hc
    rw [one_mulF, ← mul_assocF (a 0 x), mul_commF (a 0 x) (φd 0 x), mul_assocF (φd 0 x),
        ← mul_assocF (φd 0 x), mul_assocF (φd 0 x), ← left_distrib_sub, ← right_distrib_sub] at hc
    have hxs : x - s ≠ 0 := ne_of_gtF (sub_pos_iff.mpr hsx)
    rcases eq_zero_of_mul_eq_zero hc with hφ0 | hrest
    · exact absurd hφ0 (hφne x (lt_transF hps hsx) hxq)
    · rcases eq_zero_of_mul_eq_zero hrest with hdiff | hinv0
      · exact (sub_eq_zero_iff _ _).mp hdiff
      · exact absurd hinv0 (inv_ne_zeroF hxs)
  intro x y hpx hxq hpy hyq
  rcases OF.lt_trichotomy x y with hxy | heq | hyx
  · exact (hpair y x hpx hxy hyq).symm
  · exact congrArg (a 0) heq
  · exact hpair x y hpy hyx hxq

-- Helper: a continuous function vanishing on a dense subset of (p, q) vanishes everywhere on (p, q)
theorem eq_zero_of_dense_zero {f : F → F} {p q : F}
    (hcont : ∀ x : F, p < x → x < q → ContinuousAt f x)
    (hdense : ∀ u v : F, p < u → u < v → v < q → ∃ y : F, u < y ∧ y < v ∧ f y = 0) :
    ∀ x : F, p < x → x < q → f x = 0 := by
  intro x hpx hxq
  apply Classical.byContradiction
  intro hne
  have hpos : 0 < absF (f x) := absF_pos_of_ne_zero hne
  rcases hcont x hpx hxq (absF (f x)) hpos with ⟨δ, hδ, hspec⟩
  let δ' := minF δ (q - x)
  have hδ' : 0 < δ' := minF_pos hδ (sub_pos_iff.mpr hxq)
  let v := x + δ' / (1 + 1)
  have hxv : x < v := by
    have := add_lt_add_leftF (half_pos hδ') x
    rw [add_zeroF] at this; exact this
  have hvq : v < q := by
    have hhalf_lt : δ' / (1 + 1) < δ' := by
      have := add_lt_add_leftF (half_pos hδ') (δ' / (1 + 1))
      rw [add_zeroF, half_add_half] at this; exact this
    have h1 : δ' / (1 + 1) < q - x := lt_of_lt_of_leF hhalf_lt (minF_le_right δ (q - x))
    have h2 := add_lt_add_leftF h1 x
    rw [sub_eq_add_negF, add_commF q (-x), ← add_assocF, add_right_negF, zero_addF] at h2
    exact h2
  rcases hdense x v hpx hxv hvq with ⟨y, hxy, hyv, hfy⟩
  have hyx_pos : 0 < y - x := sub_pos_iff.mpr hxy
  have hyx_lt : y - x < δ := by
    have h1 : y - x < v - x := by
      have := add_lt_add_rightF hyv (-x)
      rwa [← sub_eq_add_negF, ← sub_eq_add_negF] at this
    have hvx : v - x = δ' / (1 + 1) := by
      show (x + δ' / (1 + 1)) - x = _
      rw [sub_eq_add_negF, add_commF x, add_assocF, add_right_negF, add_zeroF]
    have hhalf_lt : δ' / (1 + 1) < δ' := by
      have := add_lt_add_leftF (half_pos hδ') (δ' / (1 + 1))
      rw [add_zeroF, half_add_half] at this; exact this
    exact lt_transF (hvx ▸ h1) (lt_of_lt_of_leF hhalf_lt (minF_le_left δ (q - x)))
  have habs_yx : absF (y - x) < δ := by
    rw [absF_of_nonneg (le_of_ltF hyx_pos)]; exact hyx_lt
  have hclose := hspec y (ne_of_gtF hxy) habs_yx
  rw [hfy, zero_subF, absF_neg] at hclose
  exact lt_irreflF _ hclose

/-- **Theorem 4 (Complete Non-Existence of Non-Trivial Commuting Differential Operators):**
Let `(p, q)` be a non-empty open interval and let `φ` be an equilibrium distribution on `(p, q)`
that is non-vanishing on `(p, q)` and nowhere locally constant (i.e., `φ'` does not vanish on any
non-empty open subinterval of `(p, q)`, which holds for every non-constant real-analytic function,
Gaussian, polynomial, exponential, etc.).
Then for ANY finite order `m ≥ 0`, ANY linear differential operator `L = ∑_{j=0}^m a_j(x) ∂_x^j`
with `C^j` coefficients on `(p, q)` whose off-diagonal commutator kernel with `K_φ` vanishes on
`(p, q)` MUST be a scalar multiple of the identity:
  `a_j(x) = 0` for all `1 ≤ j ≤ m` and `a_0(x) = const` on `(p, q)`. -/
theorem no_nontrivial_commuting_diffop (m : Nat) {p q : F}
    (a : Nat → F → F) (ad : Nat → Nat → F → F) (φd : Nat → F → F)
    (had0 : ∀ j ≤ m, ad j 0 = a j)
    (hiter : ∀ j ≤ m, HasIterDerivOn p q j (ad j))
    (hcont : ∀ j ≤ m, ∀ r ≤ j, ∀ x : F, p < x → x < q → ContinuousAt (ad j r) x)
    (hφne : ∀ x : F, p < x → x < q → φd 0 x ≠ 0)
    (hφdense : ∀ u v : F, p < u → u < v → v < q → ∃ y : F, u < y ∧ y < v ∧ φd 1 y ≠ 0)
    (hcomm : ∀ x s : F, p < s → s < x → x < q → commutatorKernel m a ad φd x s = 0) :
    (∀ j : Nat, 1 ≤ j → j ≤ m → ∀ x : F, p < x → x < q → a j x = 0) ∧
    (∀ x y : F, p < x → x < q → p < y → y < q → a 0 x = a 0 y) := by
  induction m with
  | zero =>
    refine ⟨fun j h1 h0 => by omega, ?_⟩
    exact order_zero_rigidity a ad φd (had0 0 (Nat.le_refl 0)) hφne hcomm
  | succ k ih =>
    -- Step 1: Prove a (k + 1) x = 0 on all of (p, q) using Theorem 2 + density of {φ' ≠ 0}
    have htop_zero : ∀ x : F, p < x → x < q → a (k + 1) x = 0 := by
      apply eq_zero_of_dense_zero (p := p) (q := q)
      · intro x hpx hxq
        have := hcont (k + 1) (Nat.le_refl (k + 1)) 0 (Nat.zero_le _) x hpx hxq
        rwa [had0 (k + 1) (Nat.le_refl (k + 1))] at this
      · intro u v hpu huv hvq
        rcases hφdense u v hpu huv hvq with ⟨y, huy, hyv, hφ'y⟩
        have hpy : p < y := lt_transF hpu huy
        have hyq : y < q := lt_transF hyv hvq
        have hderiv : HasDerivAt (a (k + 1)) y (ad (k + 1) 1 y) := by
          have hd := hiter (k + 1) (Nat.le_refl (k + 1)) 0 (Nat.zero_lt_succ k) y hpy hyq
          rwa [had0 (k + 1) (Nat.le_refl (k + 1))] at hd
        have hcomm_y : ∃ δ : F, 0 < δ ∧ ∀ s : F, s < y → y - s < δ →
            commutatorKernel (k + 1) a ad φd y s = 0 := by
          refine ⟨y - p, sub_pos_iff.mpr hpy, fun s hsy hdist => ?_⟩
          have hps : p < s := by
            have := add_lt_add_leftF hdist (-y)
            rw [sub_eq_add_negF, ← add_assocF, add_left_negF, zero_addF,
                sub_eq_add_negF, ← add_assocF, add_left_negF, zero_addF] at this
            exact neg_lt_neg_iff.mp this
          exact hcomm y s hps hsy hyq
        have hprod0 := commutator_leading_obstruction (Nat.succ_le_succ (Nat.zero_le k))
          a ad φd y had0 hderiv (fun j hj r hr => hcont j hj r hr y hpy hyq) hcomm_y
        rcases eq_zero_of_mul_eq_zero hprod0 with hay0 | hφ'0
        · exact ⟨y, huy, hyv, hay0⟩
        · exact absurd hφ'0 hφ'y
    -- Step 2: All derivatives ad (k + 1) r vanish on (p, q) for r ≤ k + 1
    have had_top_zero : ∀ r ≤ k + 1, ∀ x : F, p < x → x < q → ad (k + 1) r x = 0 := by
      intro r
      induction r with
      | zero =>
        intro _ x hpx hxq
        rw [had0 (k + 1) (Nat.le_refl (k + 1))]
        exact htop_zero x hpx hxq
      | succ r' ihr =>
        intro hr' x hpx hxq
        have hprev := ihr (by omega)
        have hd := hiter (k + 1) (Nat.le_refl (k + 1)) r' (by omega) x hpx hxq
        exact deriv_eq_zero_of_const_zero hpx hxq hprev hd
    -- Step 3: Reduce commutatorKernel (k + 1) to commutatorKernel k on (p, q)
    have hcomm_k : ∀ x s : F, p < s → s < x → x < q → commutatorKernel k a ad φd x s = 0 := by
      intro x s hps hsx hxq
      have hpx : p < x := lt_transF hps hsx
      have hsq : s < q := lt_transF hsx hxq
      have hc := hcomm x s hps hsx hxq
      unfold commutatorKernel diffOpLeftKernel adjDiffOpRightKernel at hc ⊢
      rw [finSum_succ (k + 1), finSum_succ (k + 1)] at hc
      rw [htop_zero x hpx hxq, zero_mulF, add_zeroF] at hc
      have hR0 : rightKernelDeriv (k + 1) (ad (k + 1)) x s = 0 := by
        unfold rightKernelDeriv
        apply finSum_eq_zero
        intro r hr
        rw [had_top_zero r (Nat.lt_succ_iff.mp hr) s hps hsq, mul_zeroF, zero_mulF, zero_mulF]
      rw [hR0, mul_zeroF, add_zeroF] at hc
      exact hc
    -- Step 4: Apply induction hypothesis for order k
    have hrec := ih
      (fun j hj => had0 j (Nat.le_succ_of_le hj))
      (fun j hj => hiter j (Nat.le_succ_of_le hj))
      (fun j hj => hcont j (Nat.le_succ_of_le hj))
      hcomm_k
    refine ⟨fun j h1 hj x hpx hxq => ?_, hrec.2⟩
    by_cases hjk : j ≤ k
    · exact hrec.1 j h1 hjk x hpx hxq
    · have hjeq : j = k + 1 := by omega
      rw [hjeq]
      exact htop_zero x hpx hxq

/-- **Theorem 5 (Sharpness Contrast — Legendre Operator for Constant Equilibrium φ ≡ c):**
When `φ(x) ≡ c` is constant, the Legendre second-order differential operator
`L_Leg = (x^2 - 1) ∂_x^2 + 2x ∂_x` satisfies `commutatorKernel 2 = 0` identically for all `x ≠ s`,
confirming that the non-constancy hypothesis on `φ` in Theorems 2 and 4 is completely sharp. -/
theorem legendre_commutator_vanishes (c x s : F) (hne : x ≠ s) :
    let a : Nat → F → F
      | 0 => fun _ => 0
      | 1 => fun t => (1 + 1) * t
      | 2 => fun t => t * t - 1
      | _ => fun _ => 0
    let ad : Nat → Nat → F → F
      | 0, 0 => fun _ => 0
      | 1, 0 => fun t => (1 + 1) * t
      | 1, 1 => fun _ => 1 + 1
      | 2, 0 => fun t => t * t - 1
      | 2, 1 => fun t => (1 + 1) * t
      | 2, 2 => fun _ => 1 + 1
      | _, _ => fun _ => 0
    let φd : Nat → F → F
      | 0 => fun _ => c
      | _ => fun _ => 0
    commutatorKernel 2 a ad φd x s = 0 := by
  intro a ad φd
  have hxs : x - s ≠ 0 := fun h => hne ((sub_eq_zero_iff x s).mp h)
  have h2 : (natCast 2 : F) = 1 + 1 := by
    change (0 + 1 : F) + 1 = 1 + 1; rw [zero_addF]
  have h1 : (natCast 1 : F) = 1 := by
    change (0 + 1 : F) = 1; rw [zero_addF]
  have hc20 : (natChoose 2 0 : F) = 1 := natChoose_zero 2
  have hc21 : (natChoose 2 1 : F) = 1 + 1 := by rw [natChoose_one, h2]
  have hc22 : (natChoose 2 2 : F) = 1 := natChoose_self 2
  have hc10 : (natChoose 1 0 : F) = 1 := natChoose_zero 1
  have hc11 : (natChoose 1 1 : F) = 1 := natChoose_self 1
  have hf0 : (natFact 0 : F) = 1 := rfl
  have hf1 : (natFact 1 : F) = 1 := by change natCast 1 * 1 = 1; rw [h1, one_mulF]
  have hf2 : (natFact 2 : F) = 1 + 1 := by change natCast 2 * natFact 1 = _; rw [h2, hf1, mul_oneF]
  have hs0 : (signPow 0 : F) = 1 := rfl
  have hs1 : (signPow 1 : F) = -(1 : F) := rfl
  have hs2 : (signPow 2 : F) = 1 := by change -(-(1 : F)) = 1; rw [neg_negF]
  -- Evaluate leftKernelDeriv 0, 1, 2 for constant φ = c
  have hL0 : leftKernelDeriv 0 φd x s = c * invF (x - s) := leftKernelDeriv_zero φd x s
  have hL1 : leftKernelDeriv 1 φd x s = -(c * invF (powF (x - s) 2)) := by
    unfold leftKernelDeriv
    change (0 + natChoose 1 0 * c * signPow 1 * natFact 1 * invF (powF (x - s) 2)) +
      (natChoose 1 1 * 0 * signPow 0 * natFact 0 * invF (powF (x - s) 1)) = _
    rw [zero_addF, hc10, one_mulF, hs1, hf1, mul_oneF, mul_negF, mul_oneF, neg_mulF,
        mul_zeroF, zero_mulF, zero_mulF, zero_mulF, add_zeroF]
  have hL2 : leftKernelDeriv 2 φd x s = (1 + 1) * c * invF (powF (x - s) 3) := by
    unfold leftKernelDeriv
    change ((0 + natChoose 2 0 * c * signPow 2 * natFact 2 * invF (powF (x - s) 3)) +
      (natChoose 2 1 * 0 * signPow 1 * natFact 1 * invF (powF (x - s) 2))) +
      (natChoose 2 2 * 0 * signPow 0 * natFact 0 * invF (powF (x - s) 1)) = _
    rw [zero_addF, hc20, one_mulF, hs2, mul_oneF, hf2, mul_zeroF, zero_mulF, zero_mulF, zero_mulF,
        add_zeroF, mul_zeroF, zero_mulF, zero_mulF, zero_mulF, add_zeroF, mul_commF c (1 + 1)]
  -- Evaluate rightKernelDeriv 0, 1, 2 for ad
  have hR0 : rightKernelDeriv 0 (ad 0) x s = 0 := by
    rw [rightKernelDeriv_zero]; change 0 * invF (x - s) = 0; rw [zero_mulF]
  have hR1 : rightKernelDeriv 1 (ad 1) x s =
      (1 + 1) * s * invF (powF (x - s) 2) + (1 + 1) * invF (x - s) := by
    unfold rightKernelDeriv
    change (0 + natChoose 1 0 * ((1 + 1) * s) * natFact 1 * invF (powF (x - s) 2)) +
      (natChoose 1 1 * (1 + 1) * natFact 0 * invF (powF (x - s) 1)) = _
    rw [zero_addF, hc10, one_mulF, hf1, mul_oneF, hc11, one_mulF, hf0, mul_oneF, powF_one]
  have hR2 : rightKernelDeriv 2 (ad 2) x s =
      (s * s - 1) * (1 + 1) * invF (powF (x - s) 3) +
      (1 + 1) * ((1 + 1) * s) * invF (powF (x - s) 2) +
      (1 + 1) * invF (x - s) := by
    unfold rightKernelDeriv
    change ((0 + natChoose 2 0 * (s * s - 1) * natFact 2 * invF (powF (x - s) 3)) +
      (natChoose 2 1 * ((1 + 1) * s) * natFact 1 * invF (powF (x - s) 2))) +
      (natChoose 2 2 * (1 + 1) * natFact 0 * invF (powF (x - s) 1)) = _
    rw [zero_addF, hc20, one_mulF, hf2, hc21, hf1, mul_oneF, hc22, one_mulF, hf0, mul_oneF, powF_one]
  -- Now simplify commutatorKernel 2 a ad φd x s
  unfold commutatorKernel diffOpLeftKernel adjDiffOpRightKernel
  change (((0 + 0 * leftKernelDeriv 0 φd x s) + ((1 + 1) * x) * leftKernelDeriv 1 φd x s) +
          (x * x - 1) * leftKernelDeriv 2 φd x s) -
         c * (((0 + signPow 0 * rightKernelDeriv 0 (ad 0) x s) +
               signPow 1 * rightKernelDeriv 1 (ad 1) x s) +
              signPow 2 * rightKernelDeriv 2 (ad 2) x s) = 0
  rw [zero_mulF, zero_addF, zero_addF, hL1, hL2, hR0, hR1, hR2, mul_zeroF, zero_addF, zero_addF, hs1, hs2, one_mulF]
  -- Multiply by powF (x - s) 3 ≠ 0 and check polynomial identity
  have hp3 : powF (x - s) 3 ≠ 0 := powF_ne_zero hxs 3
  have hp2 : powF (x - s) 2 = (x - s) * (x - s) := by
    show (1 * (x - s)) * (x - s) = _; rw [one_mulF]
  have hinv2 : invF (powF (x - s) 2) = (x - s) * invF (powF (x - s) 3) := by
    rw [inv_pow_succ hxs 2, mul_commF (invF (powF (x - s) 2)), ← mul_assocF,
        mul_inv_cancelF hxs, one_mulF]
  -- Simplify RHS inner bracket first: -((1+1)s/(x-s)^2 + (1+1)/(x-s)) + ((s^2-1)(1+1)/(x-s)^3 + (1+1)((1+1)s)/(x-s)^2 + (1+1)/(x-s))
  -- Notice -(1+1)/(x-s) cancels +(1+1)/(x-s), and -((1+1)s) + (1+1)((1+1)s) = (1+1)s !
  have hRsimp : -(1 : F) * ((1 + 1) * s * invF (powF (x - s) 2) + (1 + 1) * invF (x - s)) +
      ((s * s - 1) * (1 + 1) * invF (powF (x - s) 3) +
       (1 + 1) * ((1 + 1) * s) * invF (powF (x - s) 2) +
       (1 + 1) * invF (x - s)) =
      (1 + 1) * ((s * s - 1) + s * (x - s)) * invF (powF (x - s) 3) := by
    rw [neg_mulF, one_mulF, neg_addF, hinv2]
    let u := invF (powF (x - s) 3)
    let d := x - s
    let t := (1 + 1 : F) * invF d
    have hcancel : (-((1 + 1) * s * (d * u)) + -t) +
        ((s * s - 1) * (1 + 1) * u + (1 + 1) * ((1 + 1) * s) * (d * u) + t) =
        ((s * s - 1) * (1 + 1) * u + ((1 + 1) * ((1 + 1) * s) * (d * u) + -((1 + 1) * s * (d * u)))) := by
      have h1 : ∀ A B C : F, (-A + -t) + (B + C + t) = B + (C + -A) := by
        intro A B C
        calc (-A + -t) + (B + C + t)
            = (-A + (B + C)) + (-t + t) := by
                rw [add_assocF (-A) (-t), ← add_assocF (-t) (B + C), add_commF (-t) (B + C),
                    add_assocF (B + C) (-t), ← add_assocF]
          _ = -A + (B + C) := by rw [add_left_negF, add_zeroF]
          _ = B + (C + -A) := by rw [add_commF (-A), add_assocF]
      exact h1 ((1 + 1) * s * (d * u)) ((s * s - 1) * (1 + 1) * u) ((1 + 1) * ((1 + 1) * s) * (d * u))
    change (-((1 + 1) * s * (d * u)) + -t) +
        ((s * s - 1) * (1 + 1) * u + (1 + 1) * ((1 + 1) * s) * (d * u) + t) =
      (1 + 1) * (s * s - 1 + s * d) * u
    rw [hcancel]
    have h2s : (1 + 1) * ((1 + 1) * s) * (d * u) + -((1 + 1) * s * (d * u)) =
        (1 + 1) * s * (d * u) := by
      have hdouble : (1 + 1 : F) * ((1 + 1) * s) = (1 + 1) * s + (1 + 1) * s := by
        rw [right_distribF, one_mulF]
      rw [hdouble, right_distribF, add_assocF, add_right_negF, add_zeroF]
    rw [h2s]
    rw [mul_commF (s * s - 1) (1 + 1), ← mul_assocF ((1 + 1) * s) d u, mul_assocF (1 + 1) s d,
        ← right_distribF, ← left_distribF]
  rw [hRsimp, hinv2]
  have hpoly : (x * x - 1) - x * (x - s) = (s * s - 1) + s * (x - s) := by
    rw [left_distrib_sub, left_distrib_sub, sub_eq_add_negF, sub_eq_add_negF, sub_eq_add_negF,
        sub_eq_add_negF, sub_eq_add_negF, neg_addF, neg_negF]
    calc (x * x + -(1 : F)) + (-(x * x) + x * s)
        = (x * x + -(x * x)) + (-(1 : F) + x * s) := by
            rw [add_assocF, ← add_assocF (-(1 : F)), add_commF (-(1 : F)) (-(x * x)),
                add_assocF (-(x * x)), ← add_assocF]
      _ = -(1 : F) + x * s := by rw [add_right_negF, zero_addF]
      _ = (s * s + -(s * s)) + (-(1 : F) + s * x) := by
            rw [add_right_negF, zero_addF, mul_commF x s]
      _ = (s * s + -(1 : F)) + (s * x + -(s * s)) := by
            rw [add_assocF, ← add_assocF (-(s * s)), add_commF (-(s * s)) (-(1 : F)),
                add_assocF (-(1 : F)), add_commF (-(s * s)) (s * x), ← add_assocF]
  have hLsimp : (1 + 1) * x * -(c * ((x - s) * invF (powF (x - s) 3))) +
      (x * x - 1) * ((1 + 1) * c * invF (powF (x - s) 3)) =
      c * ((1 + 1) * ((x * x - 1) - x * (x - s)) * invF (powF (x - s) 3)) := by
    let u := invF (powF (x - s) 3)
    let d := x - s
    change (1 + 1) * x * -(c * (d * u)) + (x * x - 1) * ((1 + 1) * c * u) =
      c * ((1 + 1) * ((x * x - 1) - x * d) * u)
    rw [mul_negF, add_commF]
    have t1 : (x * x - 1) * ((1 + 1) * c * u) = c * ((1 + 1) * (x * x - 1) * u) := by
      rw [← mul_assocF (x * x - 1), ← mul_assocF (x * x - 1), mul_commF (x * x - 1) (1 + 1),
          mul_assocF (1 + 1) (x * x - 1) c, mul_commF (x * x - 1) c, ← mul_assocF (1 + 1) c,
          mul_commF (1 + 1) c, mul_assocF c, mul_assocF c]
    have t2 : (1 + 1) * x * (c * (d * u)) = c * ((1 + 1) * (x * d) * u) := by
      rw [← mul_assocF ((1 + 1) * x) c, mul_commF ((1 + 1) * x) c, mul_assocF c,
          mul_assocF (1 + 1) x (d * u), ← mul_assocF x d u, ← mul_assocF (1 + 1) (x * d) u]
    rw [t1, t2, ← sub_eq_add_negF, ← left_distrib_sub, ← right_distrib_sub, ← left_distrib_sub]
  rw [hLsimp, hpoly, sub_selfF]

end FieldOps

-- ============================================================================
-- 5. Concrete Witness: Exact Rational Numbers RatQ form an OrderedField
-- ============================================================================

structure RatPair where
  num : Int
  den : Nat
  den_pos : 0 < den

def ratEquiv (a b : RatPair) : Prop :=
  a.num * Int.ofNat b.den = b.num * Int.ofNat a.den

theorem ratEquiv_refl (a : RatPair) : ratEquiv a a := rfl
theorem ratEquiv_symm {a b : RatPair} (h : ratEquiv a b) : ratEquiv b a := h.symm
theorem int_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Int) < Int.ofNat n :=
  Int.ofNat_lt.mpr h

theorem ratEquiv_trans {a b c : RatPair} (h1 : ratEquiv a b) (h2 : ratEquiv b c) : ratEquiv a c := by
  unfold ratEquiv at *
  have hb_pos : (0 : Int) < Int.ofNat b.den := int_ofNat_pos b.den_pos
  have hb : (Int.ofNat b.den : Int) ≠ 0 := by omega
  have h3 : (a.num * Int.ofNat c.den) * Int.ofNat b.den = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by
    calc (a.num * Int.ofNat c.den) * Int.ofNat b.den
        = (a.num * Int.ofNat b.den) * Int.ofNat c.den := by rw [Int.mul_assoc, Int.mul_comm (Int.ofNat c.den), ← Int.mul_assoc]
      _ = (b.num * Int.ofNat a.den) * Int.ofNat c.den := by rw [h1]
      _ = (b.num * Int.ofNat c.den) * Int.ofNat a.den := by rw [Int.mul_assoc, Int.mul_comm (Int.ofNat a.den), ← Int.mul_assoc]
      _ = (c.num * Int.ofNat b.den) * Int.ofNat a.den := by rw [h2]
      _ = (c.num * Int.ofNat a.den) * Int.ofNat b.den := by rw [Int.mul_assoc, Int.mul_comm (Int.ofNat b.den), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hb h3

instance ratSetoid : Setoid RatPair where
  r := ratEquiv
  iseqv := ⟨ratEquiv_refl, ratEquiv_symm, ratEquiv_trans⟩

def RatQ : Type := Quotient ratSetoid

def ratMk (n : Int) (d : Nat) (hd : 0 < d) : RatQ := Quotient.mk ratSetoid ⟨n, d, hd⟩

def ratZero : RatQ := ratMk 0 1 (by omega)
def ratOne : RatQ := ratMk 1 1 (by omega)

def ratAddPair (a b : RatPair) : RatPair :=
  ⟨a.num * Int.ofNat b.den + b.num * Int.ofNat a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def ratNegPair (a : RatPair) : RatPair := ⟨-a.num, a.den, a.den_pos⟩

def ratMulPair (a b : RatPair) : RatPair :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def ratInvPair (a : RatPair) : RatPair :=
  if h : a.num > 0 then ⟨Int.ofNat a.den, a.num.natAbs, by omega⟩
  else if h2 : a.num < 0 then ⟨-(Int.ofNat a.den), a.num.natAbs, by omega⟩
  else ⟨0, 1, by omega⟩

def ratAdd : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (ratAddPair a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show (a₁.num * Int.ofNat b₁.den + b₁.num * Int.ofNat a₁.den) * Int.ofNat (a₂.den * b₂.den) =
         (a₂.num * Int.ofNat b₂.den + b₂.num * Int.ofNat a₂.den) * Int.ofNat (a₁.den * b₁.den)
    have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
    have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
    have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun m n => rfl
    rw [hmul, hmul, Int.add_mul, Int.add_mul]
    have t1 : a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
              a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
      calc a₁.num * Int.ofNat b₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den)
          = (a₁.num * Int.ofNat a₂.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by
              rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat b₁.den), Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₂.den),
                  Int.mul_assoc (Int.ofNat a₂.den), ← Int.mul_assoc]
        _ = (a₂.num * Int.ofNat a₁.den) * (Int.ofNat b₁.den * Int.ofNat b₂.den) := by rw [ha']
        _ = a₂.num * Int.ofNat b₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
              rw [Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat b₂.den), Int.mul_assoc,
                  ← Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₂.den),
                  Int.mul_assoc (Int.ofNat b₂.den), ← Int.mul_assoc]
    have t2 : b₁.num * Int.ofNat a₁.den * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
              b₂.num * Int.ofNat a₂.den * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
      have h4 : ∀ p q r s : Int, p * q * (r * s) = (p * r) * (q * s) := by
        intro p q r s
        rw [Int.mul_assoc, ← Int.mul_assoc q, Int.mul_comm q r, Int.mul_assoc r, ← Int.mul_assoc]
      rw [Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₂.den), h4, hb',
          Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat a₂.den), ← h4, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₁.den)]
    rw [t1, t2])

def ratNeg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (ratNegPair a)) (by
    intro a b h
    apply Quotient.sound
    show (-a.num) * Int.ofNat b.den = (-b.num) * Int.ofNat a.den
    have h' : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den := h
    rw [Int.neg_mul, Int.neg_mul, h'])

def ratMul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk ratSetoid (ratMulPair a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    show (a₁.num * b₁.num) * Int.ofNat (a₂.den * b₂.den) = (a₂.num * b₂.num) * Int.ofNat (a₁.den * b₁.den)
    have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
    have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
    have hmul : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun m n => rfl
    rw [hmul, hmul]
    calc a₁.num * b₁.num * (Int.ofNat a₂.den * Int.ofNat b₂.den)
        = (a₁.num * Int.ofNat a₂.den) * (b₁.num * Int.ofNat b₂.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc b₁.num, Int.mul_comm b₁.num (Int.ofNat a₂.den),
                Int.mul_assoc (Int.ofNat a₂.den), ← Int.mul_assoc]
      _ = (a₂.num * Int.ofNat a₁.den) * (b₂.num * Int.ofNat b₁.den) := by rw [ha', hb']
      _ = a₂.num * b₂.num * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
            rw [Int.mul_assoc, ← Int.mul_assoc (Int.ofNat a₁.den), Int.mul_comm (Int.ofNat a₁.den) b₂.num,
                Int.mul_assoc b₂.num, ← Int.mul_assoc])

def ratInv : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk ratSetoid (ratInvPair a)) (by
    intro a b h
    apply Quotient.sound
    have h' : a.num * Int.ofNat b.den = b.num * Int.ofNat a.den := h
    unfold ratInvPair
    have hda : (0 : Int) < Int.ofNat a.den := int_ofNat_pos a.den_pos
    have hdb : (0 : Int) < Int.ofNat b.den := int_ofNat_pos b.den_pos
    split
    · rename_i ha1
      split
      · rename_i hb1
        show Int.ofNat a.den * Int.ofNat b.num.natAbs = Int.ofNat b.den * Int.ofNat a.num.natAbs
        have h1 : Int.ofNat a.num.natAbs = a.num := Int.natAbs_of_nonneg (by omega)
        have h2 : Int.ofNat b.num.natAbs = b.num := Int.natAbs_of_nonneg (by omega)
        rw [h1, h2, Int.mul_comm (Int.ofNat a.den) b.num, Int.mul_comm (Int.ofNat b.den) a.num, h']
      · rename_i hb1; split
        · rename_i hb2
          have : a.num * Int.ofNat b.den > 0 := Int.mul_pos ha1 hdb
          have : b.num * Int.ofNat a.den < 0 := Int.mul_neg_of_neg_of_pos hb2 hda
          omega
        · rename_i hb2
          have hb0 : b.num = 0 := by omega
          rw [hb0, Int.zero_mul] at h'
          have : a.num * Int.ofNat b.den > 0 := Int.mul_pos ha1 hdb
          omega
    · rename_i ha1; split
      · rename_i ha2; split
        · rename_i hb1
          have : a.num * Int.ofNat b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hdb
          have : b.num * Int.ofNat a.den > 0 := Int.mul_pos hb1 hda
          omega
        · rename_i hb1; split
          · rename_i hb2
            show -(Int.ofNat a.den) * Int.ofNat b.num.natAbs = -(Int.ofNat b.den) * Int.ofNat a.num.natAbs
            have h1 : Int.ofNat a.num.natAbs = -a.num := by
              have := Int.natAbs_of_nonneg (show 0 ≤ -a.num by omega)
              rw [Int.natAbs_neg] at this; exact this
            have h2 : Int.ofNat b.num.natAbs = -b.num := by
              have := Int.natAbs_of_nonneg (show 0 ≤ -b.num by omega)
              rw [Int.natAbs_neg] at this; exact this
            rw [h1, h2, Int.neg_mul, Int.neg_mul, Int.mul_neg, Int.mul_neg, Int.neg_neg, Int.neg_neg,
                Int.mul_comm (Int.ofNat a.den) b.num, Int.mul_comm (Int.ofNat b.den) a.num, h']
          · rename_i hb2
            have hb0 : b.num = 0 := by omega
            rw [hb0, Int.zero_mul] at h'
            have : a.num * Int.ofNat b.den < 0 := Int.mul_neg_of_neg_of_pos ha2 hdb
            omega
      · rename_i ha2
        have ha0 : a.num = 0 := by omega
        rw [ha0, Int.zero_mul] at h'
        have hb0 : b.num = 0 := by
          have : (Int.ofNat a.den : Int) ≠ 0 := by omega
          exact Int.eq_of_mul_eq_mul_right this (by rw [Int.zero_mul]; exact h'.symm)
        split
        · omega
        · split
          · omega
          · rfl)

def ratLt : RatQ → RatQ → Prop :=
  Quotient.lift₂ (fun a b => a.num * Int.ofNat b.den < b.num * Int.ofNat a.den) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have ha' : a₁.num * Int.ofNat a₂.den = a₂.num * Int.ofNat a₁.den := ha
    have hb' : b₁.num * Int.ofNat b₂.den = b₂.num * Int.ofNat b₁.den := hb
    apply propext
    have hda1 : (0 : Int) < Int.ofNat a₁.den := int_ofNat_pos a₁.den_pos
    have hdb1 : (0 : Int) < Int.ofNat b₁.den := int_ofNat_pos b₁.den_pos
    have hda2 : (0 : Int) < Int.ofNat a₂.den := int_ofNat_pos a₂.den_pos
    have hdb2 : (0 : Int) < Int.ofNat b₂.den := int_ofNat_pos b₂.den_pos
    have h4 : ∀ p q r s : Int, p * q * (r * s) = (p * r) * (q * s) := by
      intro p q r s
      rw [Int.mul_assoc, ← Int.mul_assoc q, Int.mul_comm q r, Int.mul_assoc r, ← Int.mul_assoc]
    constructor <;> intro hlt
    · have h1 : (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) <
                (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) :=
        Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hda2 hdb2)
      have hL : (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
                (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
        rw [h4, ha', Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat b₂.den), ← h4]
      have hR : (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) =
                (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) := by
        rw [Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat b₂.den), h4, hb',
            Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat a₂.den), ← h4, Int.mul_comm (Int.ofNat b₁.den) (Int.ofNat a₁.den)]
      rw [hL, hR] at h1
      exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (Int.mul_pos hda1 hdb1))
    · have h1 : (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) <
                (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) :=
        Int.mul_lt_mul_of_pos_right hlt (Int.mul_pos hda1 hdb1)
      have hL : (a₂.num * Int.ofNat b₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) =
                (a₁.num * Int.ofNat b₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) := by
        rw [h4, ← ha', Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat b₁.den), ← h4]
      have hR : (b₂.num * Int.ofNat a₂.den) * (Int.ofNat a₁.den * Int.ofNat b₁.den) =
                (b₁.num * Int.ofNat a₁.den) * (Int.ofNat a₂.den * Int.ofNat b₂.den) := by
        rw [Int.mul_comm (Int.ofNat a₁.den) (Int.ofNat b₁.den), h4, ← hb',
            Int.mul_comm (Int.ofNat a₂.den) (Int.ofNat a₁.den), ← h4, Int.mul_comm (Int.ofNat b₂.den) (Int.ofNat a₂.den)]
      rw [hL, hR] at h1
      exact Int.lt_of_mul_lt_mul_right h1 (Int.le_of_lt (Int.mul_pos hda2 hdb2)))

instance : OrderedField RatQ where
  zero := ratZero
  one := ratOne
  add := ratAdd
  neg := ratNeg
  sub := fun a b => ratAdd a (ratNeg b)
  mul := ratMul
  inv := ratInv
  div := fun a b => ratMul a (ratInv b)
  lt := ratLt
  le := fun a b => ratLt a b ∨ a = b
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show ((x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat z.den +
          z.num * Int.ofNat (x.den * y.den)) * Int.ofNat (x.den * (y.den * z.den)) =
         (x.num * Int.ofNat (y.den * z.den) +
          (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den) * Int.ofNat x.den) *
          Int.ofNat ((x.den * y.den) * z.den)
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [Nat.mul_assoc]
    congr 1
    rw [hm, hm, Int.add_mul, Int.add_mul, Int.add_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    congr 1
    congr 1
    · rw [Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den)]
    · rw [Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den), ← Int.mul_assoc])
  add_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply Quotient.sound
    show (x.num * Int.ofNat y.den + y.num * Int.ofNat x.den) * Int.ofNat (y.den * x.den) =
         (y.num * Int.ofNat x.den + x.num * Int.ofNat y.den) * Int.ofNat (x.den * y.den)
    rw [Int.add_comm, Nat.mul_comm])
  zero_add := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show ((0 : Int) * Int.ofNat x.den + x.num * Int.ofNat 1) * Int.ofNat x.den =
         x.num * Int.ofNat (1 * x.den)
    change ((0 : Int) * Int.ofNat x.den + x.num * 1) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.zero_mul, Int.zero_add, Int.mul_one, Nat.one_mul])
  add_left_neg := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show ((-x.num) * Int.ofNat x.den + x.num * Int.ofNat x.den) * Int.ofNat 1 =
         (0 : Int) * Int.ofNat (x.den * x.den)
    rw [Int.neg_mul, Int.add_left_neg, Int.zero_mul, Int.zero_mul])
  sub_eq_add_neg := fun _ _ => rfl
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show (x.num * y.num * z.num) * Int.ofNat (x.den * (y.den * z.den)) =
         (x.num * (y.num * z.num)) * Int.ofNat ((x.den * y.den) * z.den)
    rw [Int.mul_assoc x.num y.num z.num, Nat.mul_assoc])
  mul_comm := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    apply Quotient.sound
    show (x.num * y.num) * Int.ofNat (y.den * x.den) = (y.num * x.num) * Int.ofNat (x.den * y.den)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm])
  one_mul := fun a => Quotient.inductionOn a (fun x => by
    apply Quotient.sound
    show ((1 : Int) * x.num) * Int.ofNat x.den = x.num * Int.ofNat (1 * x.den)
    rw [Int.one_mul, Nat.one_mul])
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c (fun x y z => by
    apply Quotient.sound
    show (x.num * (y.num * Int.ofNat z.den + z.num * Int.ofNat y.den)) * Int.ofNat (x.den * y.den * (x.den * z.den)) =
         (x.num * y.num * Int.ofNat (x.den * z.den) + x.num * z.num * Int.ofNat (x.den * y.den)) *
          Int.ofNat (x.den * (y.den * z.den))
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [Int.mul_add, Int.add_mul, Int.add_mul, hm, hm, hm, hm, hm]
    congr 1
    · let A := x.num * y.num
      let dx := Int.ofNat x.den
      let dy := Int.ofNat y.den
      let dz := Int.ofNat z.den
      rw [← Int.mul_assoc x.num y.num]
      show A * dz * (dx * dy * (dx * dz)) = A * (dx * dz) * (dx * (dy * dz))
      calc A * dz * (dx * dy * (dx * dz))
          = A * (dz * (dx * dy * (dx * dz))) := Int.mul_assoc _ _ _
        _ = A * ((dx * dz) * (dx * (dy * dz))) := by
              congr 1
              calc dz * (dx * dy * (dx * dz))
                  = (dx * dz) * (dz * (dx * dy)) := by
                      rw [Int.mul_comm (dx * dy) (dx * dz), ← Int.mul_assoc, Int.mul_comm dz (dx * dz), Int.mul_assoc]
                _ = (dx * dz) * (dx * (dy * dz)) := by
                      congr 1; rw [Int.mul_comm dz (dx * dy), Int.mul_assoc]
        _ = A * (dx * dz) * (dx * (dy * dz)) := (Int.mul_assoc _ _ _).symm
    · let A := x.num * z.num
      let dx := Int.ofNat x.den
      let dy := Int.ofNat y.den
      let dz := Int.ofNat z.den
      rw [← Int.mul_assoc x.num z.num]
      show A * dy * (dx * dy * (dx * dz)) = A * (dx * dy) * (dx * (dy * dz))
      calc A * dy * (dx * dy * (dx * dz))
          = A * (dy * (dx * dy * (dx * dz))) := Int.mul_assoc _ _ _
        _ = A * ((dx * dy) * (dx * (dy * dz))) := by
              congr 1
              calc dy * (dx * dy * (dx * dz))
                  = (dx * dy) * (dy * (dx * dz)) := by
                      rw [← Int.mul_assoc, Int.mul_comm dy (dx * dy), Int.mul_assoc]
                _ = (dx * dy) * (dx * (dy * dz)) := by
                      congr 1; rw [← Int.mul_assoc, Int.mul_comm dy dx, Int.mul_assoc]
        _ = A * (dx * dy) * (dx * (dy * dz)) := (Int.mul_assoc _ _ _).symm)
  zero_ne_one := by
    intro h
    have h1 : (0 : Int) * 1 = (1 : Int) * 1 := Quotient.exact h
    omega
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => by
    have hxne : x.num ≠ 0 := by
      intro h0
      apply hx
      apply Quotient.sound
      show x.num * Int.ofNat 1 = (0 : Int) * Int.ofNat x.den
      rw [h0, Int.zero_mul, Int.zero_mul]
    apply Quotient.sound
    unfold ratInvPair
    split
    · rename_i hpos
      show (x.num * Int.ofNat x.den) * Int.ofNat 1 = (1 : Int) * Int.ofNat (x.den * x.num.natAbs)
      have h1 : Int.ofNat x.num.natAbs = x.num := Int.natAbs_of_nonneg (by omega)
      have hm : Int.ofNat (x.den * x.num.natAbs) = Int.ofNat x.den * Int.ofNat x.num.natAbs := rfl
      rw [hm, h1]; change (x.num * Int.ofNat x.den) * 1 = 1 * (Int.ofNat x.den * x.num)
      rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · rename_i hnotpos
      split
      · rename_i hneg
        show (x.num * -(Int.ofNat x.den)) * Int.ofNat 1 = (1 : Int) * Int.ofNat (x.den * x.num.natAbs)
        have h1 : Int.ofNat x.num.natAbs = -x.num := by
          have := Int.natAbs_of_nonneg (show 0 ≤ -x.num by omega)
          rw [Int.natAbs_neg] at this; exact this
        have hm : Int.ofNat (x.den * x.num.natAbs) = Int.ofNat x.den * Int.ofNat x.num.natAbs := rfl
        rw [hm, h1]; change (x.num * -(Int.ofNat x.den)) * 1 = 1 * (Int.ofNat x.den * -x.num)
        rw [Int.mul_one, Int.one_mul, Int.mul_neg, Int.mul_neg, Int.mul_comm]
      · rename_i hnotneg
        omega) ha
  div_eq_mul_inv := fun _ _ => rfl
  lt_irrefl := fun a => Quotient.inductionOn a (fun x => Int.lt_irrefl _)
  lt_trans := fun a b c => Quotient.inductionOn₃ a b c (fun x y z h1 h2 => by
    show x.num * Int.ofNat z.den < z.num * Int.ofNat x.den
    have h1' : x.num * Int.ofNat y.den < y.num * Int.ofNat x.den := h1
    have h2' : y.num * Int.ofNat z.den < z.num * Int.ofNat y.den := h2
    have hdx : (0 : Int) < Int.ofNat x.den := int_ofNat_pos x.den_pos
    have hdy : (0 : Int) < Int.ofNat y.den := int_ofNat_pos y.den_pos
    have hdz : (0 : Int) < Int.ofNat z.den := int_ofNat_pos z.den_pos
    have m1 : (x.num * Int.ofNat y.den) * Int.ofNat z.den < (y.num * Int.ofNat x.den) * Int.ofNat z.den :=
      Int.mul_lt_mul_of_pos_right h1' hdz
    have m2 : (y.num * Int.ofNat z.den) * Int.ofNat x.den < (z.num * Int.ofNat y.den) * Int.ofNat x.den :=
      Int.mul_lt_mul_of_pos_right h2' hdx
    have mid : (y.num * Int.ofNat x.den) * Int.ofNat z.den = (y.num * Int.ofNat z.den) * Int.ofNat x.den := by
      rw [Int.mul_assoc, Int.mul_comm (Int.ofNat x.den), ← Int.mul_assoc]
    have h3 : (x.num * Int.ofNat z.den) * Int.ofNat y.den < (z.num * Int.ofNat x.den) * Int.ofNat y.den := by
      calc (x.num * Int.ofNat z.den) * Int.ofNat y.den
          = (x.num * Int.ofNat y.den) * Int.ofNat z.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat z.den), ← Int.mul_assoc]
        _ < (y.num * Int.ofNat x.den) * Int.ofNat z.den := m1
        _ = (y.num * Int.ofNat z.den) * Int.ofNat x.den := mid
        _ < (z.num * Int.ofNat y.den) * Int.ofNat x.den := m2
        _ = (z.num * Int.ofNat x.den) * Int.ofNat y.den := by
              rw [Int.mul_assoc, Int.mul_comm (Int.ofNat y.den), ← Int.mul_assoc]
    exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hdy))
  lt_trichotomy := fun a b => Quotient.inductionOn₂ a b (fun x y => by
    rcases Int.lt_trichotomy (x.num * Int.ofNat y.den) (y.num * Int.ofNat x.den) with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (Quotient.sound h))
    · exact Or.inr (Or.inr h))
  le_iff_lt_or_eq := fun _ _ => Iff.rfl
  add_lt_add_left := fun a b c => Quotient.inductionOn₃ a b c (fun x y z hlt => by
    show (z.num * Int.ofNat x.den + x.num * Int.ofNat z.den) * Int.ofNat (z.den * y.den) <
         (z.num * Int.ofNat y.den + y.num * Int.ofNat z.den) * Int.ofNat (z.den * x.den)
    have hlt' : x.num * Int.ofNat y.den < y.num * Int.ofNat x.den := hlt
    have hdz : (0 : Int) < Int.ofNat z.den := int_ofNat_pos z.den_pos
    have hm : ∀ m n : Nat, Int.ofNat (m * n) = Int.ofNat m * Int.ofNat n := fun _ _ => rfl
    rw [hm, hm, Int.add_mul, Int.add_mul]
    have hsame : z.num * Int.ofNat x.den * (Int.ofNat z.den * Int.ofNat y.den) =
                 z.num * Int.ofNat y.den * (Int.ofNat z.den * Int.ofNat x.den) := by
      rw [Int.mul_assoc z.num, Int.mul_assoc z.num]
      congr 1
      rw [Int.mul_comm (Int.ofNat z.den) (Int.ofNat y.den), ← Int.mul_assoc,
          Int.mul_comm (Int.ofNat x.den) (Int.ofNat y.den), Int.mul_assoc,
          Int.mul_comm (Int.ofNat x.den) (Int.ofNat z.den)]
    rw [hsame]
    apply Int.add_lt_add_left
    have h2 : (x.num * Int.ofNat y.den) * (Int.ofNat z.den * Int.ofNat z.den) <
              (y.num * Int.ofNat x.den) * (Int.ofNat z.den * Int.ofNat z.den) :=
      Int.mul_lt_mul_of_pos_right hlt' (Int.mul_pos hdz hdz)
    have hL : x.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat y.den) =
              (x.num * Int.ofNat y.den) * (Int.ofNat z.den * Int.ofNat z.den) := by
      rw [Int.mul_comm (Int.ofNat z.den) (Int.ofNat y.den), Int.mul_assoc,
          ← Int.mul_assoc (Int.ofNat z.den), Int.mul_comm (Int.ofNat z.den) (Int.ofNat y.den),
          Int.mul_assoc (Int.ofNat y.den), ← Int.mul_assoc]
    have hR : y.num * Int.ofNat z.den * (Int.ofNat z.den * Int.ofNat x.den) =
              (y.num * Int.ofNat x.den) * (Int.ofNat z.den * Int.ofNat z.den) := by
      rw [Int.mul_comm (Int.ofNat z.den) (Int.ofNat x.den), Int.mul_assoc,
          ← Int.mul_assoc (Int.ofNat z.den), Int.mul_comm (Int.ofNat z.den) (Int.ofNat x.den),
          Int.mul_assoc (Int.ofNat x.den), ← Int.mul_assoc]
    rw [hL, hR]
    exact h2)
  mul_pos := fun a b => Quotient.inductionOn₂ a b (fun x y hx hy => by
    show (0 : Int) * Int.ofNat (x.den * y.den) < (x.num * y.num) * 1
    have hx' : (0 : Int) * Int.ofNat x.den < x.num * 1 := hx
    have hy' : (0 : Int) * Int.ofNat y.den < y.num * 1 := hy
    rw [Int.zero_mul, Int.mul_one] at hx' hy' ⊢
    exact Int.mul_pos hx' hy')

end IntegralDifference

#print axioms IntegralDifference.commutator_leading_limit
#print axioms IntegralDifference.commutator_leading_obstruction
#print axioms IntegralDifference.order_zero_rigidity
#print axioms IntegralDifference.no_nontrivial_commuting_diffop
#print axioms IntegralDifference.legendre_commutator_vanishes


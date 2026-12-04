/-
  CantorSetSumDimension.lean
  Complete standalone Init-only Lean 4.36.0 formalization resolving
  Section 4.2, Question 4 of Justin Jacob (arXiv:2012.00813):
    "Denote the Hausdorff dimension of S as dim_H(S).
     Is it true that dim_H(S) = sum_{i=1}^infty dim_H(K_i) generically?
     If not, in what specific cases will this be true?"
-/

section RatHelpers

theorem rat_lt_of_not_le {a b : Rat} : ¬ a ≤ b → b < a := Rat.not_le.mp
theorem rat_le_of_not_lt {a b : Rat} : ¬ a < b → b ≤ a := Rat.not_lt.mp
theorem rat_not_le_of_lt {a b : Rat} : b < a → ¬ a ≤ b := Rat.not_le.mpr
theorem rat_not_lt_of_le {a b : Rat} : b ≤ a → ¬ a < b := Rat.not_lt.mpr

theorem rat_lt_trans {a b c : Rat} (hab : a < b) (hbc : b < c) : a < c :=
  Decidable.byContradiction fun h =>
    rat_not_le_of_lt hab (Rat.le_trans (Rat.le_of_lt hbc) (rat_le_of_not_lt h))

theorem rat_lt_of_le_of_lt {a b c : Rat} (hab : a ≤ b) (hbc : b < c) : a < c :=
  Decidable.byContradiction fun h =>
    rat_not_le_of_lt hbc (Rat.le_trans (rat_le_of_not_lt h) hab)

theorem rat_lt_of_lt_of_le {a b c : Rat} (hab : a < b) (hbc : b ≤ c) : a < c :=
  Decidable.byContradiction fun h =>
    rat_not_le_of_lt hab (Rat.le_trans hbc (rat_le_of_not_lt h))

theorem rat_neg_nonneg_of_nonpos {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  rw [← Rat.neg_zero]
  exact Rat.le_neg_iff.mpr (by rw [Rat.neg_zero]; exact h)

theorem rat_nonpos_of_neg_nonneg {a : Rat} (h : 0 ≤ -a) : a ≤ 0 := by
  have h1 := Rat.le_neg_iff.mp h
  rw [Rat.neg_zero] at h1
  exact h1

theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_le_add_left.mpr hab
  have h2 : b + c ≤ b + d := Rat.add_le_add_left.mpr hcd
  exact Rat.le_trans h1 h2

theorem rat_add_lt_add_of_lt_of_le {a b c d : Rat} (hab : a < b) (hcd : c ≤ d) : a + c < b + d := by
  have h1 : a + c < b + c := by
    rw [Rat.add_comm a c, Rat.add_comm b c]
    exact Rat.add_lt_add_left.mpr hab
  have h2 : b + c ≤ b + d := Rat.add_le_add_left.mpr hcd
  exact rat_lt_of_lt_of_le h1 h2

theorem rat_sub_nonneg_iff {a b : Rat} : 0 ≤ a - b ↔ b ≤ a := by
  rw [Rat.sub_eq_add_neg]
  constructor
  · intro h0
    have h1 : b + 0 ≤ b + (a + -b) := Rat.add_le_add_left.mpr h0
    rw [Rat.add_zero, Rat.add_comm a (-b), ← Rat.add_assoc, Rat.add_comm b (-b),
        Rat.neg_add_cancel, Rat.zero_add] at h1
    exact h1
  · intro hba
    have h1 : -b + b ≤ -b + a := Rat.add_le_add_left.mpr hba
    rw [Rat.neg_add_cancel, Rat.add_comm (-b) a] at h1
    exact h1

theorem rat_sub_pos_iff {a b : Rat} : 0 < a - b ↔ b < a := by
  constructor
  · intro h
    exact Decidable.byContradiction fun hba => by
      have hab : a ≤ b := rat_le_of_not_lt hba
      have hba2 : 0 ≤ b - a := rat_sub_nonneg_iff.mpr hab
      have hle0 : -(b - a) ≤ 0 := Rat.neg_le_iff.mpr (by rw [Rat.neg_zero]; exact hba2)
      have heq : -(b - a) = a - b := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [heq] at hle0
      exact rat_not_le_of_lt h hle0
  · intro hba
    have h1 : -b + b < -b + a := Rat.add_lt_add_left.mpr hba
    rw [Rat.neg_add_cancel, Rat.add_comm (-b) a, ← Rat.sub_eq_add_neg] at h1
    exact h1

theorem rat_abs_nonneg (q : Rat) : 0 ≤ q.abs := by
  by_cases h : 0 ≤ q
  · simp [Rat.abs, h]
  · simp [Rat.abs, h]
    exact rat_neg_nonneg_of_nonpos (Rat.le_of_lt (rat_lt_of_not_le h))

theorem rat_abs_eq_self {q : Rat} (h : 0 ≤ q) : q.abs = q := by
  simp [Rat.abs, h]

theorem rat_abs_neg (q : Rat) : (-q).abs = q.abs := by
  by_cases h : q = 0
  · subst h; decide
  · by_cases h0 : 0 ≤ q
    · have hn : ¬ (0 ≤ -q) := by
        intro hneg
        have : q ≤ 0 := rat_nonpos_of_neg_nonneg hneg
        exact h (Rat.le_antisymm this h0)
      simp [Rat.abs, h0, hn]
    · have hqlt : q < 0 := rat_lt_of_not_le h0
      have hpos : 0 ≤ -q := rat_neg_nonneg_of_nonpos (Rat.le_of_lt hqlt)
      simp [Rat.abs, h0, hpos]

theorem rat_abs_sub_comm (a b : Rat) : (a - b).abs = (b - a).abs := by
  have : a - b = -(b - a) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
  rw [this, rat_abs_neg]

theorem rat_le_abs_self (q : Rat) : q ≤ q.abs := by
  by_cases h : 0 ≤ q
  · simp [Rat.abs, h]
  · simp [Rat.abs, h]
    have hq : q ≤ 0 := Rat.le_of_lt (rat_lt_of_not_le h)
    exact Rat.le_trans hq (rat_neg_nonneg_of_nonpos hq)

theorem rat_neg_le_abs_self (q : Rat) : -q ≤ q.abs := by
  rw [← rat_abs_neg]
  exact rat_le_abs_self (-q)

theorem rat_abs_le_iff {q b : Rat} : q.abs ≤ b ↔ (-b ≤ q ∧ q ≤ b) := by
  constructor
  · intro h
    constructor
    · exact Rat.neg_le_iff.mp (Rat.le_trans (rat_neg_le_abs_self q) h)
    · exact Rat.le_trans (rat_le_abs_self q) h
  · rintro ⟨h1, h2⟩
    by_cases h : 0 ≤ q
    · simp [Rat.abs, h]; exact h2
    · simp [Rat.abs, h]
      exact Rat.neg_le_iff.mp h1

theorem rat_abs_add_le (a b : Rat) : (a + b).abs ≤ a.abs + b.abs := by
  apply rat_abs_le_iff.mpr
  constructor
  · have h1 := rat_neg_le_abs_self a
    have h2 := rat_neg_le_abs_self b
    have h3 : -(a.abs + b.abs) = (-a.abs) + (-b.abs) := by rw [Rat.neg_add]
    rw [h3]
    exact rat_add_le_add (Rat.neg_le_iff.mp h1) (Rat.neg_le_iff.mp h2)
  · exact rat_add_le_add (rat_le_abs_self a) (rat_le_abs_self b)

theorem rat_abs_mul (a b : Rat) : (a * b).abs = a.abs * b.abs := by
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b
  · have hab : 0 ≤ a * b := by
      have := Rat.mul_le_mul_of_nonneg_left hb ha
      rwa [Rat.mul_zero] at this
    simp [Rat.abs, ha, hb, hab]
  · have hnb : b < 0 := rat_lt_of_not_le hb
    have hab : a * b ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hnb) ha
      rwa [Rat.mul_zero] at this
    by_cases h0 : a * b = 0
    · have ha0 : a = 0 := Decidable.byContradiction fun hane => by
        have ha_pos : 0 < a := rat_lt_of_not_le (fun hle => hane (Rat.le_antisymm hle ha))
        have hnb_pos : 0 < -b := rat_lt_of_not_le (fun hle =>
          rat_not_le_of_lt hnb (by
            have h1 := Rat.le_neg_iff.mp (by rw [Rat.neg_zero]; exact hle)
            rw [Rat.neg_neg] at h1; exact h1))
        have hm := Rat.mul_pos ha_pos hnb_pos
        rw [Rat.mul_neg, h0, Rat.neg_zero] at hm
        exact rat_not_le_of_lt hm Rat.le_refl
      subst ha0; simp [Rat.zero_mul]
    · have hnot : ¬ (0 ≤ a * b) := fun h => h0 (Rat.le_antisymm hab h)
      simp [Rat.abs, ha, hb, hnot, Rat.mul_neg]
  · have hna : a < 0 := rat_lt_of_not_le ha
    have hab : a * b ≤ 0 := by
      rw [Rat.mul_comm]
      have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hna) hb
      rwa [Rat.mul_zero] at this
    by_cases h0 : a * b = 0
    · have hb0 : b = 0 := Decidable.byContradiction fun hbne => by
        have hb_pos : 0 < b := rat_lt_of_not_le (fun hle => hbne (Rat.le_antisymm hle hb))
        have hna_pos : 0 < -a := rat_lt_of_not_le (fun hle =>
          rat_not_le_of_lt hna (by
            have h1 := Rat.le_neg_iff.mp (by rw [Rat.neg_zero]; exact hle)
            rw [Rat.neg_neg] at h1; exact h1))
        have hm := Rat.mul_pos hna_pos hb_pos
        rw [Rat.neg_mul, h0, Rat.neg_zero] at hm
        exact rat_not_le_of_lt hm Rat.le_refl
      subst hb0; simp [Rat.mul_zero]
    · have hnot : ¬ (0 ≤ a * b) := fun h => h0 (Rat.le_antisymm hab h)
      simp [Rat.abs, ha, hb, hnot, Rat.neg_mul]
  · have hna : 0 ≤ -a := rat_neg_nonneg_of_nonpos (Rat.le_of_lt (rat_lt_of_not_le ha))
    have hnb : 0 ≤ -b := rat_neg_nonneg_of_nonpos (Rat.le_of_lt (rat_lt_of_not_le hb))
    have hab : 0 ≤ a * b := by
      have h := Rat.mul_le_mul_of_nonneg_left hnb hna
      rw [Rat.mul_zero, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at h
      exact h
    simp [Rat.abs, ha, hb, hab, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]

theorem rat_natCast_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  rw [Rat.lt_iff]
  simp
  omega

theorem rat_pow2_pos (k : Nat) : (0 : Rat) < ((2 ^ k : Nat) : Rat) :=
  rat_natCast_pos (Nat.pow_pos (by decide : 0 < 2))

theorem rat_inv_pos {a : Rat} (ha : 0 < a) : 0 < a⁻¹ :=
  Decidable.byContradiction fun h => by
    have hle : a⁻¹ ≤ 0 := rat_le_of_not_lt h
    have hmul : a * a⁻¹ ≤ 0 := by
      have := Rat.mul_le_mul_of_nonneg_left hle (Rat.le_of_lt ha)
      rwa [Rat.mul_zero] at this
    have hne : a ≠ 0 := fun h0 => by subst h0; exact rat_not_le_of_lt ha Rat.le_refl
    rw [Rat.mul_inv_cancel a hne] at hmul
    exact (by decide : ¬ ((1 : Rat) ≤ 0)) hmul

theorem rat_inv_pow2_pos (k : Nat) : (0 : Rat) < (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
  rw [Rat.div_def, Rat.one_mul]
  exact rat_inv_pos (rat_pow2_pos k)

end RatHelpers

section RealDef

theorem rat_add_sub_cancel (a b : Rat) : a + b - b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_comm b (-b), Rat.neg_add_cancel, Rat.add_zero]

theorem rat_sub_add_cancel (a b : Rat) : a - b + b = a := by
  rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]

theorem rat_sub_sub (a b c : Rat) : a - b - c = a - (b + c) := by
  rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add]

theorem rat_triangle (a b c : Rat) : (a - c).abs ≤ (a - b).abs + (b - c).abs := by
  have h : a - c = (a - b) + (b - c) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    rw [Rat.add_assoc, ← Rat.add_assoc (-b) b (-c), Rat.neg_add_cancel, Rat.zero_add]
  rw [h]
  exact rat_abs_add_le (a - b) (b - c)

theorem rat_div_le_div_of_le_pos {a b : Rat} (ha : 0 < a) (hab : a ≤ b) :
    (1 : Rat) / b ≤ (1 : Rat) / a := by
  have hb : 0 < b := rat_lt_of_lt_of_le ha hab
  have ha0 : a ≠ 0 := fun h => by subst h; exact rat_not_le_of_lt ha Rat.le_refl
  have hb0 : b ≠ 0 := fun h => by subst h; exact rat_not_le_of_lt hb Rat.le_refl
  have h1 : (1 : Rat) / b = a⁻¹ * (a * b⁻¹) := by
    rw [Rat.div_def, Rat.one_mul, ← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha0, Rat.one_mul]
  have h2 : a * b⁻¹ ≤ 1 := by
    have := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (rat_inv_pos hb))
    rw [Rat.mul_comm b⁻¹ a, Rat.mul_comm b⁻¹ b, Rat.mul_inv_cancel b hb0] at this
    exact this
  have h3 := Rat.mul_le_mul_of_nonneg_left h2 (Rat.le_of_lt (rat_inv_pos ha))
  rw [Rat.mul_one, ← h1] at h3
  rw [Rat.div_def, Rat.one_mul] at h3
  rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
  exact h3

theorem rat_natCast_le_natCast {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  rw [Rat.le_iff]
  simp
  omega

theorem rat_inv_pow2_mono {m n : Nat} (h : m ≤ n) :
    (1 : Rat) / ((2 ^ n : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ m : Nat) : Rat) := by
  apply rat_div_le_div_of_le_pos (rat_pow2_pos m)
  exact rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide : 0 < 2) h)

theorem rat_inv_unique {a b : Rat} (ha : a ≠ 0) (hab : a * b = 1) : a⁻¹ = b := by
  have h1 : a⁻¹ * (a * b) = a⁻¹ * 1 := congrArg (a⁻¹ * ·) hab
  rw [← Rat.mul_assoc, Rat.mul_comm a⁻¹ a, Rat.mul_inv_cancel a ha, Rat.one_mul, Rat.mul_one] at h1
  exact h1.symm

theorem rat_one_add_one : (1 : Rat) + 1 = 2 := by
  have h := Rat.natCast_add 1 1
  simpa using h.symm

theorem rat_mul_sub (a b c : Rat) : a * (b - c) = a * b - a * c := by
  rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]

theorem rat_sub_mul (a b c : Rat) : (a - b) * c = a * c - b * c := by
  rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]

theorem rat_inv_pow2_add_half (k : Nat) :
    (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) + (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) =
    (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
  have hne : ((2 ^ (k + 1) : Nat) : Rat) ≠ 0 := by
    intro h; exact rat_not_le_of_lt (rat_pow2_pos (k + 1)) (by rw [h]; exact Rat.le_refl)
  have hnek : ((2 ^ k : Nat) : Rat) ≠ 0 := by
    intro h; exact rat_not_le_of_lt (rat_pow2_pos k) (by rw [h]; exact Rat.le_refl)
  have hp : ((2 ^ (k + 1) : Nat) : Rat) = 2 * ((2 ^ k : Nat) : Rat) := by
    rw [Nat.pow_succ, Nat.mul_comm, Rat.natCast_mul]
    rfl
  have hinv : ((2 ^ (k + 1) : Nat) : Rat)⁻¹ = (1 / 2 : Rat) * ((2 ^ k : Nat) : Rat)⁻¹ := by
    apply rat_inv_unique hne
    rw [hp, Rat.mul_assoc, ← Rat.mul_assoc ((2 ^ k : Nat) : Rat) (1/2) _,
        Rat.mul_comm ((2 ^ k : Nat) : Rat) (1/2), Rat.mul_assoc (1/2) ((2 ^ k : Nat) : Rat) _,
        Rat.mul_inv_cancel _ hnek, Rat.mul_one]
    simp [Rat.div_def, Rat.mul_inv_cancel]
  rw [Rat.div_def, Rat.one_mul, hinv, ← Rat.mul_add]
  have hhalf : ((2 ^ k : Nat) : Rat)⁻¹ + ((2 ^ k : Nat) : Rat)⁻¹ = 2 * ((2 ^ k : Nat) : Rat)⁻¹ := by
    rw [← rat_one_add_one, Rat.add_mul, Rat.one_mul]
  rw [hhalf, ← Rat.mul_assoc]
  have hhalf2 : (1 / 2 : Rat) * 2 = 1 := by simp [Rat.div_def, Rat.mul_comm, Rat.mul_inv_cancel]
  rw [hhalf2, Rat.one_mul, Rat.div_def, Rat.one_mul]

theorem rat_nat_le_pow2 (n : Nat) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have h1 : 1 ≤ 2 ^ k := Nat.pow_pos (by decide : 0 < 2)
    omega

theorem rat_le_num_natAbs (q : Rat) : q.abs ≤ (q.abs.num.natAbs : Rat) := by
  have h0 : 0 ≤ q.abs := rat_abs_nonneg q
  rw [Rat.le_iff]
  have hnum : 0 ≤ q.abs.num := by
    exact Decidable.byContradiction fun hn => by
      have hlt : q.abs < 0 := by rw [Rat.lt_iff]; simp; omega
      exact rat_not_le_of_lt hlt h0
  have hden : 1 ≤ q.abs.den := Nat.succ_le_of_lt (Nat.pos_of_ne_zero q.abs.den_nz)
  simp
  have heq : (q.abs.num.natAbs : Int) = q.abs.num := Int.natAbs_of_nonneg hnum
  rw [heq]
  have h1 : q.abs.num * 1 ≤ q.abs.num * (q.abs.den : Int) :=
    Int.mul_le_mul_of_nonneg_left (by omega) hnum
  simpa using h1

structure RegSeq where
  seq : Nat → Rat
  reg : ∀ m n : Nat, m ≤ n → (seq m - seq n).abs ≤ (1 : Rat) / ((2 ^ m : Nat) : Rat)

namespace RegSeq

theorem sub_abs_le (x : RegSeq) (m n : Nat) :
    (x.seq m - x.seq n).abs ≤ (1 : Rat) / ((2 ^ (min m n) : Nat) : Rat) := by
  by_cases h : m ≤ n
  · have hm : min m n = m := Nat.min_eq_left h
    rw [hm]; exact x.reg m n h
  · have hn : n ≤ m := Nat.le_of_not_le h
    have hmin : min m n = n := Nat.min_eq_right hn
    rw [hmin, rat_abs_sub_comm]
    exact x.reg n m hn

theorem bound_abs (x : RegSeq) (n : Nat) :
    (x.seq n).abs ≤ (x.seq 0).abs + 1 := by
  have h1 : x.seq n = x.seq 0 + (x.seq n - x.seq 0) := by
    rw [Rat.add_comm, rat_sub_add_cancel]
  have h2 := rat_abs_add_le (x.seq 0) (x.seq n - x.seq 0)
  rw [← h1] at h2
  have h3 := x.sub_abs_le n 0
  have h4 : (x.seq n - x.seq 0).abs ≤ 1 := by
    have h3' : (x.seq n - x.seq 0).abs ≤ (1 : Rat) / ((2 ^ 0 : Nat) : Rat) := by
      simpa [Nat.min_zero] using h3
    have h11 : (1 : Rat) / ((2 ^ 0 : Nat) : Rat) = 1 := by
      simp [Rat.div_def]
      exact rat_inv_unique (by decide) (Rat.mul_one 1)
    rwa [h11] at h3'
  exact Rat.le_trans h2 (rat_add_le_add Rat.le_refl h4)

def const (q : Rat) : RegSeq where
  seq := fun _ => q
  reg := fun m _ _ => by
    rw [Rat.sub_eq_add_neg, Rat.add_comm q (-q), Rat.neg_add_cancel]
    have : (0 : Rat).abs = 0 := by decide
    rw [this]
    exact Rat.le_of_lt (rat_inv_pow2_pos m)

def add (x y : RegSeq) : RegSeq where
  seq := fun n => x.seq (n + 1) + y.seq (n + 1)
  reg := fun m n hmn => by
    have heq : x.seq (m + 1) + y.seq (m + 1) - (x.seq (n + 1) + y.seq (n + 1)) =
        (x.seq (m + 1) - x.seq (n + 1)) + (y.seq (m + 1) - y.seq (n + 1)) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc (x.seq (m + 1)) (y.seq (m + 1)),
          ← Rat.add_assoc (y.seq (m + 1)) (-x.seq (n + 1)) (-y.seq (n + 1)),
          Rat.add_comm (y.seq (m + 1)) (-x.seq (n + 1)),
          Rat.add_assoc (-x.seq (n + 1)) (y.seq (m + 1)) (-y.seq (n + 1)),
          ← Rat.add_assoc]
    rw [heq]
    have hx := x.reg (m + 1) (n + 1) (Nat.succ_le_succ hmn)
    have hy := y.reg (m + 1) (n + 1) (Nat.succ_le_succ hmn)
    have htri := rat_abs_add_le (x.seq (m + 1) - x.seq (n + 1)) (y.seq (m + 1) - y.seq (n + 1))
    have hsum := rat_add_le_add hx hy
    rw [rat_inv_pow2_add_half m] at hsum
    exact Rat.le_trans htri hsum

def neg (x : RegSeq) : RegSeq where
  seq := fun n => -x.seq n
  reg := fun m n hmn => by
    have heq : -x.seq m - -x.seq n = -(x.seq m - x.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [heq, rat_abs_neg]
    exact x.reg m n hmn

def mulShift (x y : RegSeq) : Nat :=
  (x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 3

theorem mulShift_bound (x y : RegSeq) (n : Nat) :
    (x.seq n).abs + (y.seq n).abs ≤ ((2 ^ (mulShift x y) : Nat) : Rat) / 2 := by
  have hx := Rat.le_trans (x.bound_abs n) (rat_add_le_add (rat_le_num_natAbs (x.seq 0)) Rat.le_refl)
  have hy := Rat.le_trans (y.bound_abs n) (rat_add_le_add (rat_le_num_natAbs (y.seq 0)) Rat.le_refl)
  have hxy := rat_add_le_add hx hy
  have hnat : (x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 2 ≤
      2 ^ ((x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 2) :=
    rat_nat_le_pow2 _
  have hcast : (((x.seq 0).abs.num.natAbs : Rat) + 1) + (((y.seq 0).abs.num.natAbs : Rat) + 1) =
      (((x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 2 : Nat) : Rat) := by
    have h1 : ((1 : Nat) : Rat) = 1 := by simp
    rw [← h1, ← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_add]
    have : (x.seq 0).abs.num.natAbs + 1 + ((y.seq 0).abs.num.natAbs + 1) =
        (x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 2 := by omega
    rw [this]
  have hp : ((2 ^ (mulShift x y) : Nat) : Rat) / 2 =
      ((2 ^ ((x.seq 0).abs.num.natAbs + (y.seq 0).abs.num.natAbs + 2) : Nat) : Rat) := by
    unfold mulShift
    rw [Nat.pow_succ, Rat.natCast_mul]
    have h2 : ((2 : Nat) : Rat) = 2 := by simp
    rw [h2, Rat.div_def, Rat.mul_assoc]
    have : (2 : Rat) * (2 : Rat)⁻¹ = 1 := Rat.mul_inv_cancel 2 (by decide)
    rw [this, Rat.mul_one]
  rw [hp]
  refine Rat.le_trans hxy ?_
  rw [hcast]
  exact rat_natCast_le_natCast hnat

def mul (x y : RegSeq) : RegSeq where
  seq := fun n => x.seq (n + mulShift x y) * y.seq (n + mulShift x y)
  reg := fun m n hmn => by
    let k := mulShift x y
    have heq : x.seq (m + k) * y.seq (m + k) - x.seq (n + k) * y.seq (n + k) =
        x.seq (m + k) * (y.seq (m + k) - y.seq (n + k)) +
        (x.seq (m + k) - x.seq (n + k)) * y.seq (n + k) := by
      rw [rat_mul_sub, rat_sub_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-(x.seq (m+k) * y.seq (n+k))) (x.seq (m+k) * y.seq (n+k)),
          Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have htri := rat_abs_add_le
      (x.seq (m + k) * (y.seq (m + k) - y.seq (n + k)))
      ((x.seq (m + k) - x.seq (n + k)) * y.seq (n + k))
    rw [rat_abs_mul, rat_abs_mul] at htri
    have hx := x.reg (m + k) (n + k) (Nat.add_le_add_right hmn k)
    have hy := y.reg (m + k) (n + k) (Nat.add_le_add_right hmn k)
    have h1 := Rat.mul_le_mul_of_nonneg_left hy (rat_abs_nonneg (x.seq (m + k)))
    have h2 : (x.seq (m + k) - x.seq (n + k)).abs * (y.seq (n + k)).abs ≤
        ((1 : Rat) / ((2 ^ (m + k) : Nat) : Rat)) * (y.seq (n + k)).abs := by
      rw [Rat.mul_comm _ (y.seq (n + k)).abs, Rat.mul_comm _ (y.seq (n + k)).abs]
      exact Rat.mul_le_mul_of_nonneg_left hx (rat_abs_nonneg (y.seq (n + k)))
    have hsum := rat_add_le_add h1 h2
    have h0x : 0 ≤ (x.seq (n + k)).abs := rat_abs_nonneg _
    have h0y : 0 ≤ (y.seq (m + k)).abs := rat_abs_nonneg _
    have ha : (x.seq (m + k)).abs ≤ ((2 ^ k : Nat) : Rat) / 2 :=
      Rat.le_trans (by
        have hle := rat_add_le_add (Rat.le_refl (a := (x.seq (m + k)).abs)) h0y
        rwa [Rat.add_zero] at hle) (mulShift_bound x y (m + k))
    have hb : (y.seq (n + k)).abs ≤ ((2 ^ k : Nat) : Rat) / 2 :=
      Rat.le_trans (by
        have hle := rat_add_le_add h0x (Rat.le_refl (a := (y.seq (n + k)).abs))
        rwa [Rat.zero_add] at hle) (mulShift_bound x y (n + k))
    have hxyb : (x.seq (m + k)).abs + (y.seq (n + k)).abs ≤ ((2 ^ k : Nat) : Rat) := by
      have hab := rat_add_le_add ha hb
      have h2k : ((2 ^ k : Nat) : Rat) / 2 + ((2 ^ k : Nat) : Rat) / 2 = ((2 ^ k : Nat) : Rat) := by
        rw [Rat.div_def, ← Rat.add_mul]
        have : ((2 ^ k : Nat) : Rat) + ((2 ^ k : Nat) : Rat) = 2 * ((2 ^ k : Nat) : Rat) := by
          rw [← rat_one_add_one, Rat.add_mul, Rat.one_mul]
        rw [this, Rat.mul_comm 2 _, Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one]
      rwa [h2k] at hab
    have hinv_pos : (0 : Rat) ≤ (1 : Rat) / ((2 ^ (m + k) : Nat) : Rat) :=
      Rat.le_of_lt (rat_inv_pow2_pos (m + k))
    have hfactor : (x.seq (m + k)).abs * ((1 : Rat) / ((2 ^ (m + k) : Nat) : Rat)) +
        ((1 : Rat) / ((2 ^ (m + k) : Nat) : Rat)) * (y.seq (n + k)).abs =
        ((1 : Rat) / ((2 ^ (m + k) : Nat) : Rat)) * ((x.seq (m + k)).abs + (y.seq (n + k)).abs) := by
      rw [Rat.mul_comm (x.seq (m + k)).abs _, ← Rat.mul_add]
    rw [hfactor] at hsum
    have hbound := Rat.mul_le_mul_of_nonneg_left hxyb hinv_pos
    have hpow : (1 : Rat) / ((2 ^ (m + k) : Nat) : Rat) * ((2 ^ k : Nat) : Rat) =
        (1 : Rat) / ((2 ^ m : Nat) : Rat) := by
      have hne1 : ((2 ^ m : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt (rat_pow2_pos m) (by rw [h]; exact Rat.le_refl)
      have hne2 : ((2 ^ k : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt (rat_pow2_pos k) (by rw [h]; exact Rat.le_refl)
      have hmul : ((2 ^ (m + k) : Nat) : Rat) = ((2 ^ m : Nat) : Rat) * ((2 ^ k : Nat) : Rat) := by
        rw [Nat.pow_add, Rat.natCast_mul]
      rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
      have hinv : ((2 ^ (m + k) : Nat) : Rat)⁻¹ =
          ((2 ^ m : Nat) : Rat)⁻¹ * ((2 ^ k : Nat) : Rat)⁻¹ := by
        apply rat_inv_unique (by
          rw [hmul]; intro h
          have hp := Rat.mul_pos (rat_pow2_pos m) (rat_pow2_pos k)
          rw [h] at hp; exact rat_not_le_of_lt hp Rat.le_refl)
        rw [hmul, Rat.mul_assoc, ← Rat.mul_assoc ((2 ^ k : Nat) : Rat) ((2 ^ m : Nat) : Rat)⁻¹,
            Rat.mul_comm ((2 ^ k : Nat) : Rat) ((2 ^ m : Nat) : Rat)⁻¹,
            Rat.mul_assoc ((2 ^ m : Nat) : Rat)⁻¹ ((2 ^ k : Nat) : Rat) _,
            Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_inv_cancel _ hne1]
      rw [hinv, Rat.mul_assoc, Rat.mul_comm ((2 ^ k : Nat) : Rat)⁻¹ _, Rat.mul_inv_cancel _ hne2,
          Rat.mul_one]
    exact Rat.le_trans htri (Rat.le_trans hsum (by rwa [hpow] at hbound))

def equiv (x y : RegSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    (x.seq n - y.seq n).abs ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat)

theorem equiv_refl (x : RegSeq) : equiv x x := fun k => ⟨0, fun n _ => by
  rw [Rat.sub_eq_add_neg, Rat.add_comm (x.seq n) _, Rat.neg_add_cancel]
  have h0 : (0 : Rat).abs = 0 := by decide
  rw [h0]
  exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩

theorem equiv_symm {x y : RegSeq} (h : equiv x y) : equiv y x := fun k =>
  let ⟨N, hN⟩ := h k
  ⟨N, fun n hn => by rw [rat_abs_sub_comm]; exact hN n hn⟩

theorem equiv_trans {x y z : RegSeq} (hxy : equiv x y) (hyz : equiv y z) : equiv x z := fun k =>
  let ⟨N1, hN1⟩ := hxy (k + 1)
  let ⟨N2, hN2⟩ := hyz (k + 1)
  ⟨max N1 N2, fun n hn => by
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
    have hsum := rat_add_le_add h1 h2
    rw [rat_inv_pow2_add_half k] at hsum
    exact Rat.le_trans (rat_triangle (x.seq n) (y.seq n) (z.seq n)) hsum⟩

instance instSetoid : Setoid RegSeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

theorem add_respects {x x' y y' : RegSeq} (hx : equiv x x') (hy : equiv y y') :
    equiv (add x y) (add x' y') := fun k =>
  let ⟨N1, hN1⟩ := hx (k + 1)
  let ⟨N2, hN2⟩ := hy (k + 1)
  ⟨max N1 N2, fun n hn => by
    have h1 := hN1 (n + 1) (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_trans hn (Nat.le_succ n)))
    have h2 := hN2 (n + 1) (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_trans hn (Nat.le_succ n)))
    have heq : (add x y).seq n - (add x' y').seq n =
        (x.seq (n + 1) - x'.seq (n + 1)) + (y.seq (n + 1) - y'.seq (n + 1)) := by
      simp [add]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
          Rat.add_assoc, ← Rat.add_assoc (y.seq (n + 1)) (-x'.seq (n + 1)) (-y'.seq (n + 1)),
          Rat.add_comm (y.seq (n + 1)) (-x'.seq (n + 1)),
          Rat.add_assoc (-x'.seq (n + 1)) (y.seq (n + 1)) (-y'.seq (n + 1)),
          ← Rat.add_assoc]
    rw [heq]
    have hsum := rat_add_le_add h1 h2
    rw [rat_inv_pow2_add_half k] at hsum
    exact Rat.le_trans (rat_abs_add_le _ _) hsum⟩

theorem neg_respects {x x' : RegSeq} (hx : equiv x x') : equiv (neg x) (neg x') := fun k =>
  let ⟨N, hN⟩ := hx k
  ⟨N, fun n hn => by
    have heq : (neg x).seq n - (neg x').seq n = -(x.seq n - x'.seq n) := by
      simp [neg]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [heq, rat_abs_neg]
    exact hN n hn⟩

theorem rat_inv_pow2_mul (a b : Nat) :
    ((1 : Rat) / ((2 ^ (a + b) : Nat) : Rat)) * ((2 ^ b : Nat) : Rat) =
    (1 : Rat) / ((2 ^ a : Nat) : Rat) := by
  have hnea : ((2 ^ a : Nat) : Rat) ≠ 0 := fun h =>
    rat_not_le_of_lt (rat_pow2_pos a) (by rw [h]; exact Rat.le_refl)
  have hneb : ((2 ^ b : Nat) : Rat) ≠ 0 := fun h =>
    rat_not_le_of_lt (rat_pow2_pos b) (by rw [h]; exact Rat.le_refl)
  have hmul : ((2 ^ (a + b) : Nat) : Rat) = ((2 ^ a : Nat) : Rat) * ((2 ^ b : Nat) : Rat) := by
    rw [Nat.pow_add, Rat.natCast_mul]
  rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
  have hinv : ((2 ^ (a + b) : Nat) : Rat)⁻¹ =
      ((2 ^ a : Nat) : Rat)⁻¹ * ((2 ^ b : Nat) : Rat)⁻¹ := by
    apply rat_inv_unique (by
      rw [hmul]; intro h
      have hp := Rat.mul_pos (rat_pow2_pos a) (rat_pow2_pos b)
      rw [h] at hp; exact rat_not_le_of_lt hp Rat.le_refl)
    rw [hmul, Rat.mul_assoc, ← Rat.mul_assoc ((2 ^ b : Nat) : Rat) ((2 ^ a : Nat) : Rat)⁻¹,
        Rat.mul_comm ((2 ^ b : Nat) : Rat) ((2 ^ a : Nat) : Rat)⁻¹,
        Rat.mul_assoc ((2 ^ a : Nat) : Rat)⁻¹ ((2 ^ b : Nat) : Rat) _,
        Rat.mul_inv_cancel _ hneb, Rat.mul_one, Rat.mul_inv_cancel _ hnea]
  rw [hinv, Rat.mul_assoc, Rat.mul_comm ((2 ^ b : Nat) : Rat)⁻¹ _, Rat.mul_inv_cancel _ hneb,
      Rat.mul_one]

theorem bound_pow2 (x : RegSeq) :
    ∃ M : Nat, ∀ n : Nat, (x.seq n).abs ≤ ((2 ^ M : Nat) : Rat) := by
  refine ⟨(x.seq 0).abs.num.natAbs + 2, fun n => ?_⟩
  have h1 := x.bound_abs n
  have h2 := rat_add_le_add (rat_le_num_natAbs (x.seq 0)) (Rat.le_refl (a := (1 : Rat)))
  have hcast : ((x.seq 0).abs.num.natAbs : Rat) + 1 =
      (((x.seq 0).abs.num.natAbs + 1 : Nat) : Rat) := by
    rw [Rat.natCast_add]; simp
  have hnat : (x.seq 0).abs.num.natAbs + 1 ≤ 2 ^ ((x.seq 0).abs.num.natAbs + 2) := by
    have := rat_nat_le_pow2 ((x.seq 0).abs.num.natAbs + 2)
    omega
  exact Rat.le_trans h1 (Rat.le_trans h2 (by rw [hcast]; exact rat_natCast_le_natCast hnat))

theorem mul_approx (x y : RegSeq) (k : Nat) :
    ∃ N : Nat, ∀ n m : Nat, N ≤ n → N ≤ m →
      ((mul x y).seq n - x.seq m * y.seq m).abs ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
  obtain ⟨Mx, hMx⟩ := bound_pow2 x
  obtain ⟨My, hMy⟩ := bound_pow2 y
  let M := max Mx My
  refine ⟨k + M + 2, fun n m hn hm => ?_⟩
  let p := n + mulShift x y
  have hmin1 : k + M + 2 ≤ min p m := Nat.le_min.mpr ⟨by omega, hm⟩
  have hmin2 : k + M + 2 ≤ min p m := hmin1
  have heq : (mul x y).seq n - x.seq m * y.seq m =
      x.seq p * (y.seq p - y.seq m) + (x.seq p - x.seq m) * y.seq m := by
    simp [mul]
    rw [rat_mul_sub, rat_sub_mul, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (-(x.seq p * y.seq m)) (x.seq p * y.seq m),
        Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]
  have htri := rat_abs_add_le (x.seq p * (y.seq p - y.seq m)) ((x.seq p - x.seq m) * y.seq m)
  rw [rat_abs_mul, rat_abs_mul] at htri
  have hy := Rat.le_trans (y.sub_abs_le p m) (rat_inv_pow2_mono hmin1)
  have hx := Rat.le_trans (x.sub_abs_le p m) (rat_inv_pow2_mono hmin2)
  have hxb : (x.seq p).abs ≤ ((2 ^ M : Nat) : Rat) :=
    Rat.le_trans (hMx p) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_left Mx My)))
  have hyb : (y.seq m).abs ≤ ((2 ^ M : Nat) : Rat) :=
    Rat.le_trans (hMy m) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_right Mx My)))
  have h1 : (x.seq p).abs * (y.seq p - y.seq m).abs ≤
      ((2 ^ M : Nat) : Rat) * ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) := by
    have ha := Rat.mul_le_mul_of_nonneg_left hy (rat_abs_nonneg (x.seq p))
    have hb := Rat.mul_le_mul_of_nonneg_left hxb (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
    rw [Rat.mul_comm _ (x.seq p).abs, Rat.mul_comm _ ((2 ^ M : Nat) : Rat)] at hb
    exact Rat.le_trans ha hb
  have h2 : (x.seq p - x.seq m).abs * (y.seq m).abs ≤
      ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) * ((2 ^ M : Nat) : Rat) := by
    have ha := Rat.mul_le_mul_of_nonneg_left hx (rat_abs_nonneg (y.seq m))
    rw [Rat.mul_comm (y.seq m).abs _, Rat.mul_comm (y.seq m).abs _] at ha
    have hb := Rat.mul_le_mul_of_nonneg_left hyb (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
    exact Rat.le_trans ha hb
  have hmul : ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) * ((2 ^ M : Nat) : Rat) =
      (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
    have he : k + M + 2 = (k + 2) + M := by omega
    rw [he]
    exact rat_inv_pow2_mul (k + 2) M
  rw [Rat.mul_comm ((2 ^ M : Nat) : Rat) _, hmul] at h1
  rw [hmul] at h2
  have hsum := rat_add_le_add h1 h2
  rw [rat_inv_pow2_add_half (k + 1)] at hsum
  have hmono := rat_inv_pow2_mono (by omega : k ≤ k + 1)
  exact Rat.le_trans htri (Rat.le_trans hsum hmono)

theorem mul_respects {x x' y y' : RegSeq} (hx : equiv x x') (hy : equiv y y') :
    equiv (mul x y) (mul x' y') := by
  intro k
  obtain ⟨Mx, hMx⟩ := bound_pow2 x'
  obtain ⟨My, hMy⟩ := bound_pow2 y
  let M := max Mx My
  obtain ⟨N1, hN1⟩ := mul_approx x y (k + 2)
  obtain ⟨N2, hN2⟩ := mul_approx x' y' (k + 2)
  obtain ⟨Nx, hNx⟩ := hx (k + M + 2)
  obtain ⟨Ny, hNy⟩ := hy (k + M + 2)
  let N := max (max N1 N2) (max Nx Ny)
  refine ⟨N, fun n hn => ?_⟩
  have hn1 := hN1 n N (Nat.le_trans (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ _)) hn)
    (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ _))
  have hn2 := hN2 n N (Nat.le_trans (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ _)) hn)
    (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ _))
  have hxn := hNx N (Nat.le_trans (Nat.le_max_left Nx Ny) (Nat.le_max_right _ _))
  have hyn := hNy N (Nat.le_trans (Nat.le_max_right Nx Ny) (Nat.le_max_right _ _))
  have hmid : (x.seq N * y.seq N - x'.seq N * y'.seq N).abs ≤
      (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
    have heq : x.seq N * y.seq N - x'.seq N * y'.seq N =
        (x.seq N - x'.seq N) * y.seq N + x'.seq N * (y.seq N - y'.seq N) := by
      rw [rat_sub_mul, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc, ← Rat.add_assoc (-(x'.seq N * y.seq N)) (x'.seq N * y.seq N),
          Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have htri := rat_abs_add_le ((x.seq N - x'.seq N) * y.seq N) (x'.seq N * (y.seq N - y'.seq N))
    rw [rat_abs_mul, rat_abs_mul] at htri
    have hxb : (x'.seq N).abs ≤ ((2 ^ M : Nat) : Rat) :=
      Rat.le_trans (hMx N) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_left Mx My)))
    have hyb : (y.seq N).abs ≤ ((2 ^ M : Nat) : Rat) :=
      Rat.le_trans (hMy N) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_right Mx My)))
    have ha : (x.seq N - x'.seq N).abs * (y.seq N).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      have ha1 := Rat.mul_le_mul_of_nonneg_left hxn (rat_abs_nonneg (y.seq N))
      rw [Rat.mul_comm (y.seq N).abs _, Rat.mul_comm (y.seq N).abs _] at ha1
      have ha2 := Rat.mul_le_mul_of_nonneg_left hyb (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
      have hm : (1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat) * ((2 ^ M : Nat) : Rat) =
          (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
        have he : k + M + 2 = (k + 2) + M := by omega
        rw [he]; exact rat_inv_pow2_mul (k + 2) M
      exact Rat.le_trans ha1 (by rwa [hm] at ha2)
    have hb : (x'.seq N).abs * (y.seq N - y'.seq N).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      have hb1 := Rat.mul_le_mul_of_nonneg_left hyn (rat_abs_nonneg (x'.seq N))
      have hb2 := Rat.mul_le_mul_of_nonneg_left hxb (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
      rw [Rat.mul_comm _ (x'.seq N).abs, Rat.mul_comm _ ((2 ^ M : Nat) : Rat)] at hb2
      have hm : ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) * ((2 ^ M : Nat) : Rat) =
          (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
        have he : k + M + 2 = (k + 2) + M := by omega
        rw [he]; exact rat_inv_pow2_mul (k + 2) M
      rw [Rat.mul_comm ((2 ^ M : Nat) : Rat) _] at hb2
      exact Rat.le_trans hb1 (by rwa [hm] at hb2)
    have hsum := rat_add_le_add ha hb
    rw [rat_inv_pow2_add_half (k + 1)] at hsum
    exact Rat.le_trans htri hsum
  have t1 := rat_triangle ((mul x y).seq n) (x.seq N * y.seq N) (x'.seq N * y'.seq N)
  have t2 := rat_triangle ((mul x y).seq n) (x'.seq N * y'.seq N) ((mul x' y').seq n)
  rw [rat_abs_sub_comm (x'.seq N * y'.seq N) ((mul x' y').seq n)] at t2
  have s1 := rat_add_le_add hn1 hmid
  have s2 := rat_add_le_add (Rat.le_trans t1 s1) hn2
  have hcomb : (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) +
      (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) +
      (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) =
      (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
    rw [Rat.add_assoc, Rat.add_comm ((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat)),
        ← Rat.add_assoc, rat_inv_pow2_add_half (k + 1), rat_inv_pow2_add_half k]
  rw [hcomb] at s2
  exact Rat.le_trans t2 s2

def lt (x y : RegSeq) : Prop :=
  ∃ k N : Nat, ∀ n : Nat, N ≤ n →
    (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ y.seq n - x.seq n

theorem lt_respects_left {x x' y : RegSeq} (hx : equiv x x') (hxy : lt x y) : lt x' y := by
  obtain ⟨k, N1, hN1⟩ := hxy
  obtain ⟨N2, hN2⟩ := hx (k + 1)
  refine ⟨k + 1, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have hle : x'.seq n - x.seq n ≤ (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
    rw [rat_abs_sub_comm] at h2
    exact Rat.le_trans (rat_le_abs_self _) h2
  have heq : y.seq n - x'.seq n = (y.seq n - x.seq n) - (x'.seq n - x.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.neg_add, Rat.neg_neg, Rat.add_assoc, ← Rat.add_assoc (-x.seq n),
        Rat.add_comm (-x.seq n) (-x'.seq n), Rat.add_assoc (-x'.seq n) (-x.seq n) (x.seq n),
        Rat.neg_add_cancel, Rat.add_zero]
  rw [heq]
  have hsub : (1 : Rat) / ((2 ^ k : Nat) : Rat) - (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) =
      (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
    rw [← rat_inv_pow2_add_half k, rat_add_sub_cancel]
  rw [← hsub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
  exact rat_add_le_add h1 (Rat.le_neg_iff.mpr (by rw [Rat.neg_neg]; exact hle))

theorem lt_respects_right {x y y' : RegSeq} (hy : equiv y y') (hxy : lt x y) : lt x y' := by
  obtain ⟨k, N1, hN1⟩ := hxy
  obtain ⟨N2, hN2⟩ := hy (k + 1)
  refine ⟨k + 1, max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have hle : -((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat)) ≤ y'.seq n - y.seq n := by
    rw [rat_abs_sub_comm] at h2
    exact (rat_abs_le_iff.mp h2).1
  have heq : y'.seq n - x.seq n = (y.seq n - x.seq n) + (y'.seq n - y.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, Rat.add_comm (-x.seq n) (y'.seq n + -y.seq n),
        ← Rat.add_assoc, ← Rat.add_assoc, Rat.add_comm (y.seq n) (y'.seq n),
        Rat.add_assoc (y'.seq n) (y.seq n) (-y.seq n),
        Rat.add_comm (y.seq n) (-y.seq n), Rat.neg_add_cancel, Rat.add_zero]
  rw [heq]
  have hsub : (1 : Rat) / ((2 ^ k : Nat) : Rat) + -((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat)) =
      (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
    rw [← rat_inv_pow2_add_half k, Rat.add_assoc,
        Rat.add_comm ((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat)) (-((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat))),
        Rat.neg_add_cancel, Rat.add_zero]
  rw [← hsub]
  exact rat_add_le_add h1 hle

theorem lt_respects {x x' y y' : RegSeq} (hx : equiv x x') (hy : equiv y y') :
    lt x y ↔ lt x' y' :=
  ⟨fun h => lt_respects_right hy (lt_respects_left hx h),
   fun h => lt_respects_right (equiv_symm hy) (lt_respects_left (equiv_symm hx) h)⟩

theorem lt_irrefl (x : RegSeq) : ¬ lt x x := by
  rintro ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  rw [Rat.sub_eq_add_neg, Rat.add_comm (x.seq N) _, Rat.neg_add_cancel] at h1
  exact rat_not_le_of_lt (rat_inv_pow2_pos k) h1

theorem lt_trans {x y z : RegSeq} (hxy : lt x y) (hyz : lt y z) : lt x z := by
  obtain ⟨k1, N1, hN1⟩ := hxy
  obtain ⟨k2, N2, hN2⟩ := hyz
  let k := max k1 k2
  refine ⟨k, max N1 N2, fun n hn => ?_⟩
  have h1 := Rat.le_trans (rat_inv_pow2_mono (Nat.le_max_left k1 k2))
    (hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn))
  have h2 := Rat.le_trans (rat_inv_pow2_mono (Nat.le_max_right k1 k2))
    (hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn))
  have hsum := rat_add_le_add h1 h2
  have heq : (y.seq n - x.seq n) + (z.seq n - y.seq n) = z.seq n - x.seq n := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_comm (y.seq n + -x.seq n) (z.seq n + -y.seq n),
        Rat.add_assoc (z.seq n) (-y.seq n), ← Rat.add_assoc (-y.seq n) (y.seq n) (-x.seq n),
        Rat.neg_add_cancel, Rat.zero_add]
  rw [heq] at hsum
  have hpos := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / ((2 ^ k : Nat) : Rat)))
    (Rat.le_of_lt (rat_inv_pow2_pos k))
  rw [Rat.add_zero] at hpos
  exact Rat.le_trans hpos hsum

theorem equiv_of_not_lt {x y : RegSeq} (h1 : ¬ lt x y) (h2 : ¬ lt y x) : equiv x y := by
  intro k
  let m := k + 2
  have hex1 : ∃ n1 : Nat, m ≤ n1 ∧ y.seq n1 - x.seq n1 < (1 : Rat) / ((2 ^ m : Nat) : Rat) := by
    exact Classical.byContradiction fun hn => h1 ⟨m, m, fun n hmn =>
      rat_le_of_not_lt fun hlt => hn ⟨n, hmn, hlt⟩⟩
  have hex2 : ∃ n2 : Nat, m ≤ n2 ∧ x.seq n2 - y.seq n2 < (1 : Rat) / ((2 ^ m : Nat) : Rat) := by
    exact Classical.byContradiction fun hn => h2 ⟨m, m, fun n hmn =>
      rat_le_of_not_lt fun hlt => hn ⟨n, hmn, hlt⟩⟩
  obtain ⟨n1, hm1, hn1⟩ := hex1
  obtain ⟨n2, hm2, hn2⟩ := hex2
  refine ⟨max n1 n2, fun n hn => ?_⟩
  have hn_n1 : m ≤ min n n1 := Nat.le_min.mpr ⟨Nat.le_trans hm1 (Nat.le_trans (Nat.le_max_left n1 n2) hn), hm1⟩
  have hn_n2 : m ≤ min n n2 := Nat.le_min.mpr ⟨Nat.le_trans hm2 (Nat.le_trans (Nat.le_max_right n1 n2) hn), hm2⟩
  have h_inv_m : (1 : Rat) / ((2 ^ m : Nat) : Rat) + (1 : Rat) / ((2 ^ m : Nat) : Rat) +
      (1 : Rat) / ((2 ^ m : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
    have h12 : (1 : Rat) / ((2 ^ m : Nat) : Rat) + (1 : Rat) / ((2 ^ m : Nat) : Rat) =
        (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := rat_inv_pow2_add_half (k + 1)
    have h3 : (1 : Rat) / ((2 ^ m : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) :=
      rat_inv_pow2_mono (by omega : k + 1 ≤ m)
    have hs := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat))) h3
    rw [← h12] at hs
    have hrhs : (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) + (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) =
        (1 : Rat) / ((2 ^ k : Nat) : Rat) := rat_inv_pow2_add_half k
    rw [← h12] at hrhs
    rw [← hrhs]
    exact hs
  apply rat_abs_le_iff.mpr
  constructor
  · apply Rat.neg_le_iff.mp
    have heq : -(x.seq n - y.seq n) = (y.seq n - y.seq n1) + (y.seq n1 - x.seq n1) + (x.seq n1 - x.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm (-x.seq n) (y.seq n)]
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      rw [Rat.add_assoc (y.seq n) (-y.seq n1) (y.seq n1 + -x.seq n1),
          ← Rat.add_assoc (-y.seq n1) (y.seq n1) (-x.seq n1), Rat.neg_add_cancel, Rat.zero_add,
          Rat.add_assoc (y.seq n) (-x.seq n1) (x.seq n1 + -x.seq n),
          ← Rat.add_assoc (-x.seq n1) (x.seq n1) (-x.seq n), Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have ha := Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (y.sub_abs_le n n1) (rat_inv_pow2_mono hn_n1))
    have hb := Rat.le_of_lt hn1
    have hc := Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (x.sub_abs_le n1 n)
      (rat_inv_pow2_mono (by rw [Nat.min_comm]; exact hn_n1)))
    exact Rat.le_trans (rat_add_le_add (rat_add_le_add ha hb) hc) h_inv_m
  · have heq : x.seq n - y.seq n = (x.seq n - x.seq n2) + (x.seq n2 - y.seq n2) + (y.seq n2 - y.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_assoc (x.seq n) (-x.seq n2) (x.seq n2 + -y.seq n2),
          ← Rat.add_assoc (-x.seq n2) (x.seq n2) (-y.seq n2), Rat.neg_add_cancel, Rat.zero_add,
          Rat.add_assoc (x.seq n) (-y.seq n2) (y.seq n2 + -y.seq n),
          ← Rat.add_assoc (-y.seq n2) (y.seq n2) (-y.seq n), Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have ha := Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (x.sub_abs_le n n2) (rat_inv_pow2_mono hn_n2))
    have hb := Rat.le_of_lt hn2
    have hc := Rat.le_trans (rat_le_abs_self _) (Rat.le_trans (y.sub_abs_le n2 n)
      (rat_inv_pow2_mono (by rw [Nat.min_comm]; exact hn_n2)))
    exact Rat.le_trans (rat_add_le_add (rat_add_le_add ha hb) hc) h_inv_m

end RegSeq

def R : Type := Quotient RegSeq.instSetoid

namespace R

def ofRat (q : Rat) : R := Quotient.mk RegSeq.instSetoid (RegSeq.const q)

instance : OfNat R n where ofNat := ofRat (n : Rat)
instance : NatCast R where natCast n := ofRat (n : Rat)
instance : IntCast R where intCast z := ofRat (z : Rat)

def add : R → R → R :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (RegSeq.add x y))
    (fun _ _ _ _ hx hy => Quotient.sound (RegSeq.add_respects hx hy))

def neg : R → R :=
  Quotient.lift (fun x => Quotient.mk _ (RegSeq.neg x))
    (fun _ _ hx => Quotient.sound (RegSeq.neg_respects hx))

def mul : R → R → R :=
  Quotient.lift₂ (fun x y => Quotient.mk _ (RegSeq.mul x y))
    (fun _ _ _ _ hx hy => Quotient.sound (RegSeq.mul_respects hx hy))

instance : Add R := ⟨add⟩
instance : Neg R := ⟨neg⟩
instance : Sub R := ⟨fun x y => add x (neg y)⟩
instance : Mul R := ⟨mul⟩

def lt : R → R → Prop :=
  Quotient.lift₂ RegSeq.lt (fun _ _ _ _ hx hy => propext (RegSeq.lt_respects hx hy))

instance : LT R := ⟨lt⟩
instance : LE R := ⟨fun x y => ¬ lt y x⟩

theorem rat_abs_zero : (0 : Rat).abs = 0 := by decide

theorem rat_sub_self (a : Rat) : a - a = 0 := by
  rw [Rat.sub_eq_add_neg, Rat.add_neg_cancel]

theorem ofRat_add (a b : Rat) : ofRat a + ofRat b = ofRat (a + b) :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by
    dsimp [RegSeq.add, RegSeq.const]
    rw [rat_sub_self, rat_abs_zero]
    exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩)

theorem ofRat_neg (a : Rat) : -ofRat a = ofRat (-a) :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by
    dsimp [RegSeq.neg, RegSeq.const]
    rw [rat_sub_self, rat_abs_zero]
    exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩)

theorem ofRat_mul (a b : Rat) : ofRat a * ofRat b = ofRat (a * b) :=
  Quotient.sound (fun k => ⟨0, fun _ _ => by
    dsimp [RegSeq.mul, RegSeq.const]
    rw [rat_sub_self, rat_abs_zero]
    exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩)

theorem ofRat_lt {a b : Rat} : ofRat a < ofRat b ↔ a < b := by
  change RegSeq.lt (RegSeq.const a) (RegSeq.const b) ↔ a < b
  constructor
  · rintro ⟨k, N, hN⟩
    have h := hN N (Nat.le_refl N)
    dsimp [RegSeq.const] at h
    exact rat_sub_pos_iff.mp (rat_lt_of_lt_of_le (rat_inv_pow2_pos k) h)
  · intro hab
    have hpos : 0 < b - a := rat_sub_pos_iff.mpr hab
    let invba := (b - a)⁻¹
    let k := invba.abs.num.natAbs + 2
    refine ⟨k, 0, fun _ _ => ?_⟩
    dsimp [RegSeq.const]
    have hle : invba ≤ ((2 ^ k : Nat) : Rat) := by
      have h1 := Rat.le_trans (rat_le_abs_self invba) (rat_le_num_natAbs invba)
      have h2 := rat_natCast_le_natCast (by
        have := rat_nat_le_pow2 k
        omega : invba.abs.num.natAbs ≤ 2 ^ k)
      exact Rat.le_trans h1 h2
    have hinv_pos : 0 < invba := rat_inv_pos hpos
    have hdiv := rat_div_le_div_of_le_pos hinv_pos hle
    have hne : b - a ≠ 0 := fun h => rat_not_le_of_lt hpos (by rw [h]; exact Rat.le_refl)
    have heq : (1 : Rat) / invba = b - a := by
      rw [Rat.div_def, Rat.one_mul]
      exact rat_inv_unique (fun h => rat_not_le_of_lt hinv_pos (by rw [h]; exact Rat.le_refl))
        (by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel _ hne)
    rwa [heq] at hdiv

private theorem regSeq_add_comm (x y : RegSeq) : RegSeq.equiv (RegSeq.add x y) (RegSeq.add y x) :=
  fun k => ⟨0, fun n _ => by
    dsimp [RegSeq.add]
    rw [Rat.add_comm (x.seq (n + 1)) (y.seq (n + 1)), rat_sub_self, rat_abs_zero]
    exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩

theorem add_comm (x y : R) : x + y = y + x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound (regSeq_add_comm a b)

theorem add_assoc (x y z : R) : x + y + z = x + (y + z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun k => ⟨k + 3, fun n hn => by
    dsimp [RegSeq.add]
    have h1 := a.sub_abs_le (n + 2) (n + 1)
    have h2 := c.sub_abs_le (n + 1) (n + 2)
    have hmin1 : min (n + 2) (n + 1) = n + 1 := Nat.min_eq_right (by omega)
    have hmin2 : min (n + 1) (n + 2) = n + 1 := Nat.min_eq_left (by omega)
    rw [hmin1] at h1; rw [hmin2] at h2
    have heq : a.seq (n + 2) + b.seq (n + 2) + c.seq (n + 1) -
        (a.seq (n + 1) + (b.seq (n + 2) + c.seq (n + 2))) =
        (a.seq (n + 2) - a.seq (n + 1)) + (c.seq (n + 1) - c.seq (n + 2)) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_add]
      rw [Rat.add_assoc (a.seq (n + 2)) (b.seq (n + 2)) (c.seq (n + 1)),
          Rat.add_assoc (a.seq (n + 2)),
          Rat.add_comm (b.seq (n + 2) + c.seq (n + 1)) _,
          Rat.add_assoc (-a.seq (n + 1)) (-b.seq (n + 2) + -c.seq (n + 2)) _,
          ← Rat.add_assoc (a.seq (n + 2)) (-a.seq (n + 1)) _,
          Rat.add_assoc (-b.seq (n + 2)) (-c.seq (n + 2)) (b.seq (n + 2) + c.seq (n + 1)),
          Rat.add_comm (-c.seq (n + 2)) (b.seq (n + 2) + c.seq (n + 1)),
          ← Rat.add_assoc (-b.seq (n + 2)) (b.seq (n + 2) + c.seq (n + 1)) (-c.seq (n + 2)),
          ← Rat.add_assoc (-b.seq (n + 2)) (b.seq (n + 2)) (c.seq (n + 1)),
          Rat.neg_add_cancel, Rat.zero_add]
    rw [heq]
    have hsum := rat_add_le_add h1 h2
    rw [rat_inv_pow2_add_half n] at hsum
    have hmono := rat_inv_pow2_mono (by omega : k ≤ n)
    exact Rat.le_trans (rat_abs_add_le _ _) (Rat.le_trans hsum hmono)⟩

theorem add_zero (x : R) : x + 0 = x :=
  Quotient.inductionOn x fun a => Quotient.sound fun k => ⟨k + 1, fun n hn => by
    dsimp [RegSeq.add, RegSeq.const]
    rw [Rat.add_zero]
    have h := a.sub_abs_le (n + 1) n
    have hm : min (n + 1) n = n := Nat.min_eq_right (by omega)
    rw [hm] at h
    exact Rat.le_trans h (rat_inv_pow2_mono (by omega : k ≤ n))⟩

theorem zero_add (x : R) : 0 + x = x := by rw [add_comm, add_zero]

theorem neg_add_cancel (x : R) : -x + x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound fun k => ⟨0, fun n _ => by
    dsimp [RegSeq.add, RegSeq.neg, RegSeq.const]
    rw [Rat.neg_add_cancel, rat_sub_self, rat_abs_zero]
    exact Rat.le_of_lt (rat_inv_pow2_pos k)⟩

theorem add_neg_cancel (x : R) : x + -x = 0 := by rw [add_comm, neg_add_cancel]

theorem sub_eq_add_neg (x y : R) : x - y = x + -y := rfl

theorem mul_comm (x y : R) : x * y = y * x :=
  Quotient.inductionOn₂ x y fun a b => Quotient.sound fun k => by
    obtain ⟨N1, hN1⟩ := RegSeq.mul_approx a b (k + 1)
    obtain ⟨N2, hN2⟩ := RegSeq.mul_approx b a (k + 1)
    let N := max N1 N2
    refine ⟨N, fun n hn => ?_⟩
    have ha := hN1 n N (Nat.le_trans (Nat.le_max_left N1 N2) hn) (Nat.le_max_left N1 N2)
    have hb := hN2 n N (Nat.le_trans (Nat.le_max_right N1 N2) hn) (Nat.le_max_right N1 N2)
    rw [Rat.mul_comm (b.seq N) (a.seq N), rat_abs_sub_comm (b.mul a |>.seq n) (a.seq N * b.seq N)] at hb
    have htri := rat_triangle ((RegSeq.mul a b).seq n) (a.seq N * b.seq N) ((RegSeq.mul b a).seq n)
    have hsum := rat_add_le_add ha hb
    rw [rat_inv_pow2_add_half k] at hsum
    exact Rat.le_trans htri hsum

theorem mul_assoc (x y z : R) : x * y * z = x * (y * z) :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun k => by
    obtain ⟨Ma, hMa⟩ := RegSeq.bound_pow2 a
    obtain ⟨Mc, hMc⟩ := RegSeq.bound_pow2 c
    let M := max Ma Mc
    obtain ⟨N1, hN1⟩ := RegSeq.mul_approx (RegSeq.mul a b) c (k + 2)
    obtain ⟨N2, hN2⟩ := RegSeq.mul_approx a (RegSeq.mul b c) (k + 2)
    obtain ⟨N3, hN3⟩ := RegSeq.mul_approx a b (k + M + 2)
    obtain ⟨N4, hN4⟩ := RegSeq.mul_approx b c (k + M + 2)
    let N := max (max N1 N2) (max N3 N4)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN1 n N (Nat.le_trans (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ _)) hn)
      (Nat.le_trans (Nat.le_max_left N1 N2) (Nat.le_max_left _ _))
    have h2 := hN2 n N (Nat.le_trans (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ _)) hn)
      (Nat.le_trans (Nat.le_max_right N1 N2) (Nat.le_max_left _ _))
    have h3 := hN3 N N (Nat.le_trans (Nat.le_max_left N3 N4) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_left N3 N4) (Nat.le_max_right _ _))
    have h4 := hN4 N N (Nat.le_trans (Nat.le_max_right N3 N4) (Nat.le_max_right _ _))
      (Nat.le_trans (Nat.le_max_right N3 N4) (Nat.le_max_right _ _))
    have hm : ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) * ((2 ^ M : Nat) : Rat) =
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      have he : k + M + 2 = (k + 2) + M := by omega
      rw [he]; exact RegSeq.rat_inv_pow2_mul (k + 2) M
    have h3c : ((RegSeq.mul a b).seq N * c.seq N - a.seq N * b.seq N * c.seq N).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      rw [← rat_sub_mul, rat_abs_mul]
      have hcb : (c.seq N).abs ≤ ((2 ^ M : Nat) : Rat) :=
        Rat.le_trans (hMc N) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_right Ma Mc)))
      have ha1 := Rat.mul_le_mul_of_nonneg_left h3 (rat_abs_nonneg (c.seq N))
      rw [Rat.mul_comm (c.seq N).abs _, Rat.mul_comm (c.seq N).abs _] at ha1
      have ha2 := Rat.mul_le_mul_of_nonneg_left hcb (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
      exact Rat.le_trans ha1 (by rwa [hm] at ha2)
    have h4a : (a.seq N * b.seq N * c.seq N - a.seq N * (RegSeq.mul b c).seq N).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      rw [Rat.mul_assoc (a.seq N) (b.seq N) (c.seq N), ← rat_mul_sub, rat_abs_mul]
      rw [rat_abs_sub_comm (b.seq N * c.seq N) ((RegSeq.mul b c).seq N)]
      have hab : (a.seq N).abs ≤ ((2 ^ M : Nat) : Rat) :=
        Rat.le_trans (hMa N) (rat_natCast_le_natCast (Nat.pow_le_pow_right (by decide) (Nat.le_max_left Ma Mc)))
      have hb1 := Rat.mul_le_mul_of_nonneg_left h4 (rat_abs_nonneg (a.seq N))
      have hb2 := Rat.mul_le_mul_of_nonneg_left hab (Rat.le_of_lt (rat_inv_pow2_pos (k + M + 2)))
      rw [Rat.mul_comm ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) (a.seq N).abs] at hb2
      rw [Rat.mul_comm ((1 : Rat) / ((2 ^ (k + M + 2) : Nat) : Rat)) ((2 ^ M : Nat) : Rat)] at hb2
      rw [Rat.mul_comm ((2 ^ M : Nat) : Rat) _] at hb2
      exact Rat.le_trans hb1 (by rwa [hm] at hb2)
    rw [rat_abs_sub_comm ((RegSeq.mul a (RegSeq.mul b c)).seq n) (a.seq N * (RegSeq.mul b c).seq N)] at h2
    have t1 := rat_triangle ((RegSeq.mul (RegSeq.mul a b) c).seq n) ((RegSeq.mul a b).seq N * c.seq N)
      (a.seq N * b.seq N * c.seq N)
    have t2 := rat_triangle ((RegSeq.mul (RegSeq.mul a b) c).seq n) (a.seq N * b.seq N * c.seq N)
      (a.seq N * (RegSeq.mul b c).seq N)
    have t3 := rat_triangle ((RegSeq.mul (RegSeq.mul a b) c).seq n) (a.seq N * (RegSeq.mul b c).seq N)
      ((RegSeq.mul a (RegSeq.mul b c)).seq n)
    have s1 := Rat.le_trans t1 (rat_add_le_add h1 h3c)
    have s2 := Rat.le_trans t2 (rat_add_le_add s1 h4a)
    have s3 := Rat.le_trans t3 (rat_add_le_add s2 h2)
    have h4x : (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) + (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) +
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) + (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) =
        (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
      rw [rat_inv_pow2_add_half (k + 1), Rat.add_assoc,
          rat_inv_pow2_add_half (k + 1), rat_inv_pow2_add_half k]
    rwa [h4x] at s3

theorem mul_one (x : R) : x * 1 = x :=
  Quotient.inductionOn x fun a => Quotient.sound fun k => by
    obtain ⟨N, hN⟩ := RegSeq.mul_approx a (RegSeq.const 1) (k + 1)
    refine ⟨max N (k + 1), fun n hn => ?_⟩
    have h1 := hN n n (Nat.le_trans (Nat.le_max_left N (k + 1)) hn)
      (Nat.le_trans (Nat.le_max_left N (k + 1)) hn)
    dsimp [RegSeq.const] at h1
    rw [Rat.mul_one] at h1
    exact Rat.le_trans h1 (rat_inv_pow2_mono (by omega : k ≤ k + 1))

theorem one_mul (x : R) : 1 * x = x := by rw [mul_comm, mul_one]

theorem zero_mul (x : R) : 0 * x = 0 :=
  Quotient.inductionOn x fun a => Quotient.sound fun k => by
    obtain ⟨N, hN⟩ := RegSeq.mul_approx (RegSeq.const 0) a k
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n n hn hn
    dsimp [RegSeq.const] at h1 ⊢
    rwa [Rat.zero_mul] at h1

theorem mul_zero (x : R) : x * 0 = 0 := by rw [mul_comm, zero_mul]

theorem mul_add (x y z : R) : x * (y + z) = x * y + x * z :=
  Quotient.inductionOn₃ x y z fun a b c => Quotient.sound fun k => by
    obtain ⟨Ma, hMa⟩ := RegSeq.bound_pow2 a
    obtain ⟨N1, hN1⟩ := RegSeq.mul_approx a (RegSeq.add b c) (k + 2)
    obtain ⟨N2, hN2⟩ := RegSeq.mul_approx a b (k + 3)
    obtain ⟨N3, hN3⟩ := RegSeq.mul_approx a c (k + 3)
    let N := max (max N1 (max N2 N3)) (k + Ma + 4)
    refine ⟨N, fun n hn => ?_⟩
    have hN1_le : N1 ≤ N := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hN2_le : N2 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
    have hN3_le : N3 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (Nat.le_max_left _ _)
    have hNMa : k + Ma + 4 ≤ N := Nat.le_max_right _ _
    have h1 := hN1 n N (Nat.le_trans hN1_le hn) hN1_le
    have h2 := hN2 (n + 1) N (Nat.le_trans hN2_le (Nat.le_trans hn (Nat.le_succ n))) hN2_le
    have h3 := hN3 (n + 1) N (Nat.le_trans hN3_le (Nat.le_trans hn (Nat.le_succ n))) hN3_le
    dsimp [RegSeq.add] at h1 ⊢
    -- |a(N)*(b(N+1)+c(N+1)) - (a(N)*b(N)+a(N)*c(N))| ≤ 1/2^(k+2)
    have hbc : (a.seq N * (b.seq (N + 1) + c.seq (N + 1)) - (a.seq N * b.seq N + a.seq N * c.seq N)).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      rw [Rat.mul_add, Rat.sub_eq_add_neg, Rat.neg_add]
      have heq : a.seq N * b.seq (N + 1) + a.seq N * c.seq (N + 1) + (-(a.seq N * b.seq N) + -(a.seq N * c.seq N)) =
          a.seq N * (b.seq (N + 1) - b.seq N) + a.seq N * (c.seq (N + 1) - c.seq N) := by
        rw [rat_mul_sub, rat_mul_sub, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.add_assoc,
            ← Rat.add_assoc (a.seq N * c.seq (N + 1)) (-(a.seq N * b.seq N)) (-(a.seq N * c.seq N)),
            Rat.add_comm (a.seq N * c.seq (N + 1)) (-(a.seq N * b.seq N)),
            Rat.add_assoc (-(a.seq N * b.seq N)) (a.seq N * c.seq (N + 1)) (-(a.seq N * c.seq N)),
            ← Rat.add_assoc]
      rw [heq]
      have htri := rat_abs_add_le (a.seq N * (b.seq (N + 1) - b.seq N)) (a.seq N * (c.seq (N + 1) - c.seq N))
      rw [rat_abs_mul, rat_abs_mul] at htri
      have hminN : min (N + 1) N = N := Nat.min_eq_right (Nat.le_succ N)
      have hb1 := b.sub_abs_le (N + 1) N
      rw [hminN] at hb1
      have hb := Rat.le_trans hb1 (rat_inv_pow2_mono hNMa)
      have hc1 := c.sub_abs_le (N + 1) N
      rw [hminN] at hc1
      have hc := Rat.le_trans hc1 (rat_inv_pow2_mono hNMa)
      have hm : ((1 : Rat) / ((2 ^ (k + Ma + 4) : Nat) : Rat)) * ((2 ^ Ma : Nat) : Rat) =
          (1 : Rat) / ((2 ^ (k + 4) : Nat) : Rat) := by
        have he : k + Ma + 4 = (k + 4) + Ma := by omega
        rw [he]; exact RegSeq.rat_inv_pow2_mul (k + 4) Ma
      have ha1 : (a.seq N).abs * (b.seq (N + 1) - b.seq N).abs ≤ (1 : Rat) / ((2 ^ (k + 4) : Nat) : Rat) := by
        have x1 := Rat.mul_le_mul_of_nonneg_left hb (rat_abs_nonneg (a.seq N))
        have x2 := Rat.mul_le_mul_of_nonneg_left (hMa N) (Rat.le_of_lt (rat_inv_pow2_pos (k + Ma + 4)))
        rw [Rat.mul_comm ((1 : Rat) / ((2 ^ (k + Ma + 4) : Nat) : Rat)) (a.seq N).abs,
            Rat.mul_comm ((1 : Rat) / ((2 ^ (k + Ma + 4) : Nat) : Rat)) ((2 ^ Ma : Nat) : Rat)] at x2
        exact Rat.le_trans x1 (by rwa [Rat.mul_comm ((2 ^ Ma : Nat) : Rat) _, hm] at x2)
      have ha2 : (a.seq N).abs * (c.seq (N + 1) - c.seq N).abs ≤ (1 : Rat) / ((2 ^ (k + 4) : Nat) : Rat) := by
        have x1 := Rat.mul_le_mul_of_nonneg_left hc (rat_abs_nonneg (a.seq N))
        have x2 := Rat.mul_le_mul_of_nonneg_left (hMa N) (Rat.le_of_lt (rat_inv_pow2_pos (k + Ma + 4)))
        rw [Rat.mul_comm ((1 : Rat) / ((2 ^ (k + Ma + 4) : Nat) : Rat)) (a.seq N).abs,
            Rat.mul_comm ((1 : Rat) / ((2 ^ (k + Ma + 4) : Nat) : Rat)) ((2 ^ Ma : Nat) : Rat)] at x2
        exact Rat.le_trans x1 (by rwa [Rat.mul_comm ((2 ^ Ma : Nat) : Rat) _, hm] at x2)
      have hsum := rat_add_le_add ha1 ha2
      rw [rat_inv_pow2_add_half (k + 3)] at hsum
      exact Rat.le_trans htri (Rat.le_trans hsum (rat_inv_pow2_mono (by omega : k + 2 ≤ k + 3)))
    have h23 : (a.seq N * b.seq N + a.seq N * c.seq N -
        ((RegSeq.mul a b).seq (n + 1) + (RegSeq.mul a c).seq (n + 1))).abs ≤
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
      have heq : a.seq N * b.seq N + a.seq N * c.seq N -
          ((RegSeq.mul a b).seq (n + 1) + (RegSeq.mul a c).seq (n + 1)) =
          (a.seq N * b.seq N - (RegSeq.mul a b).seq (n + 1)) +
          (a.seq N * c.seq N - (RegSeq.mul a c).seq (n + 1)) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add,
            Rat.add_assoc, ← Rat.add_assoc (a.seq N * c.seq N) (-(RegSeq.mul a b).seq (n + 1)),
            Rat.add_comm (a.seq N * c.seq N) (-(RegSeq.mul a b).seq (n + 1)),
            Rat.add_assoc (-(RegSeq.mul a b).seq (n + 1)) (a.seq N * c.seq N), ← Rat.add_assoc]
      rw [heq]
      rw [rat_abs_sub_comm ((RegSeq.mul a b).seq (n + 1)) (a.seq N * b.seq N)] at h2
      rw [rat_abs_sub_comm ((RegSeq.mul a c).seq (n + 1)) (a.seq N * c.seq N)] at h3
      have hsum := rat_add_le_add h2 h3
      rw [rat_inv_pow2_add_half (k + 2)] at hsum
      exact Rat.le_trans (rat_abs_add_le _ _) hsum
    have t1 := rat_triangle ((RegSeq.mul a (RegSeq.add b c)).seq n)
      (a.seq N * (b.seq (N + 1) + c.seq (N + 1))) (a.seq N * b.seq N + a.seq N * c.seq N)
    have t2 := rat_triangle ((RegSeq.mul a (RegSeq.add b c)).seq n)
      (a.seq N * b.seq N + a.seq N * c.seq N)
      ((RegSeq.mul a b).seq (n + 1) + (RegSeq.mul a c).seq (n + 1))
    have s1 := Rat.le_trans t1 (rat_add_le_add h1 hbc)
    have s2 := Rat.le_trans t2 (rat_add_le_add s1 h23)
    have hcomb : (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) + (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) +
        (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
      rw [rat_inv_pow2_add_half (k + 1)]
      have hm := rat_inv_pow2_mono (by omega : k + 1 ≤ k + 2)
      have hs := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat))) hm
      rwa [rat_inv_pow2_add_half k] at hs
    exact Rat.le_trans s2 hcomb

theorem add_mul (x y z : R) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, mul_add, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : R) : (-x) * y = -(x * y) := by
  have h : (-x) * y + x * y = 0 := by rw [← add_mul, neg_add_cancel, zero_mul]
  have h2 := congrArg (· + -(x * y)) h
  simpa [add_assoc, add_neg_cancel, add_zero, zero_add] using h2

theorem mul_neg (x y : R) : x * (-y) = -(x * y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem lt_irrefl (x : R) : ¬ (x < x) :=
  Quotient.inductionOn x RegSeq.lt_irrefl

theorem lt_trans {x y z : R} : x < y → y < z → x < z :=
  Quotient.inductionOn₃ x y z fun _ _ _ => RegSeq.lt_trans

theorem not_lt {x y : R} : ¬ (x < y) ↔ y ≤ x := Iff.rfl

theorem not_le {x y : R} : ¬ (x ≤ y) ↔ y < x := by
  change ¬ ¬ (y < x) ↔ y < x
  exact Classical.not_not

theorem le_refl (x : R) : x ≤ x := lt_irrefl x

theorem le_of_lt {x y : R} (h : x < y) : x ≤ y := fun hyx => lt_irrefl x (lt_trans h hyx)

theorem le_antisymm {x y : R} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  Quotient.inductionOn₂ x y (fun _ _ h1 h2 => Quotient.sound (RegSeq.equiv_of_not_lt h2 h1)) hxy hyx

theorem le_total (x y : R) : x ≤ y ∨ y ≤ x := by
  by_cases h : y < x
  · exact Or.inr (le_of_lt h)
  · exact Or.inl h

theorem le_trans {x y z : R} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := fun hzx => by
  by_cases hyx : y < x
  · exact hxy hyx
  · by_cases hzy : z < y
    · exact hyz hzy
    · -- Actually simpler: if z < x then either z < y or y ≤ z -> if y ≤ z & z < x: wait
      -- Using trichotomy: either x < y or x = y
      have h1 : x < y ∨ x = y := by
        by_cases hlt : x < y
        · exact Or.inl hlt
        · exact Or.inr (le_antisymm hxy hlt)
      rcases h1 with hlt | heq
      · exact hyz (lt_trans hzx hlt)
      · subst heq; exact hyz hzx

theorem lt_of_le_of_lt {x y z : R} (hxy : x ≤ y) (hyz : y < z) : x < z := by
  by_cases h : x < y
  · exact lt_trans h hyz
  · have : x = y := le_antisymm hxy h
    rwa [this]

theorem lt_of_lt_of_le {x y z : R} (hxy : x < y) (hyz : y ≤ z) : x < z := by
  by_cases h : y < z
  · exact lt_trans hxy h
  · have : y = z := le_antisymm hyz h
    rwa [← this]

theorem add_lt_add_left {x y : R} (h : x < y) (z : R) : z + x < z + y :=
  Quotient.inductionOn₃ x y z (fun a b c h => by
    obtain ⟨k, N, hN⟩ := h
    refine ⟨k, N, fun n hn => ?_⟩
    dsimp [RegSeq.add]
    have heq : c.seq (n + 1) + b.seq (n + 1) - (c.seq (n + 1) + a.seq (n + 1)) =
        b.seq (n + 1) - a.seq (n + 1) := by
      rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc,
          Rat.add_comm (b.seq (n + 1)) (-c.seq (n + 1) + -a.seq (n + 1)),
          Rat.add_assoc (-c.seq (n + 1)) (-a.seq (n + 1)) (b.seq (n + 1)),
          ← Rat.add_assoc (c.seq (n + 1)) (-c.seq (n + 1)) _,
          Rat.add_comm (c.seq (n + 1)) (-c.seq (n + 1)), Rat.neg_add_cancel, Rat.zero_add,
          Rat.add_comm (-a.seq (n + 1)) (b.seq (n + 1)), ← Rat.sub_eq_add_neg]
    rw [heq]
    exact hN (n + 1) (Nat.le_trans hn (Nat.le_succ n))) h

theorem add_lt_add_right {x y : R} (h : x < y) (z : R) : x + z < y + z := by
  rw [add_comm x z, add_comm y z]
  exact add_lt_add_left h z

theorem add_le_add_left {x y : R} (h : x ≤ y) (z : R) : z + x ≤ z + y := fun hlt => by
  have h1 : z + y + (-z) < z + x + (-z) := add_lt_add_right hlt (-z)
  have heq (w : R) : z + w + (-z) = w := by
    rw [add_comm z w, add_assoc, add_neg_cancel, add_zero]
  rw [heq y, heq x] at h1
  exact h h1

theorem add_le_add {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) : a + c ≤ b + d := by
  have h1 : a + c ≤ b + c := by rw [add_comm a c, add_comm b c]; exact add_le_add_left hab c
  have h2 : b + c ≤ b + d := add_le_add_left hcd b
  exact le_trans h1 h2

theorem neg_lt_neg {x y : R} (h : x < y) : -y < -x := by
  have h1 := add_lt_add_left h (-x + -y)
  have hl : -x + -y + x = -y := by
    rw [add_comm (-x) (-y), add_assoc, neg_add_cancel, add_zero]
  have hr : -x + -y + y = -x := by
    rw [add_assoc, neg_add_cancel, add_zero]
  rwa [hl, hr] at h1

theorem neg_neg (x : R) : - -x = x := by
  have h : -x + - -x = 0 := add_neg_cancel (-x)
  have h1 := congrArg (x + ·) h
  rw [← add_assoc, add_comm x (-x), neg_add_cancel, zero_add, add_zero] at h1
  exact h1

theorem neg_le_neg {x y : R} (h : x ≤ y) : -y ≤ -x := fun hlt =>
  h (by
    change -x < -y at hlt
    have h1 : - -y < - -x := neg_lt_neg hlt
    rw [neg_neg, neg_neg] at h1
    exact h1)

theorem sub_pos {x y : R} : 0 < y - x ↔ x < y := by
  constructor
  · intro h
    have h1 := add_lt_add_right h x
    simpa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using h1
  · intro h
    have h1 := add_lt_add_right h (-x)
    simpa [add_neg_cancel, sub_eq_add_neg] using h1

theorem sub_nonneg {x y : R} : 0 ≤ y - x ↔ x ≤ y := by
  constructor
  · intro h hyx
    change y < x at hyx
    have hlt : y - x < 0 := by
      have := add_lt_add_right hyx (-x)
      simpa [sub_eq_add_neg, add_neg_cancel] using this
    exact h hlt
  · intro h hlt
    change y - x < 0 at hlt
    have : y < x := by
      have := add_lt_add_right hlt x
      simpa [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] using this
    exact h this

theorem mul_pos {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x * y :=
  Quotient.inductionOn₂ x y (fun a b hx hy => by
    obtain ⟨k1, N1, hN1⟩ := hx
    obtain ⟨k2, N2, hN2⟩ := hy
    obtain ⟨N3, hN3⟩ := RegSeq.mul_approx a b (k1 + k2 + 1)
    refine ⟨k1 + k2 + 1, max (max N1 N2) N3, fun n hn => ?_⟩
    dsimp [RegSeq.const] at hN1 hN2 ⊢
    have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)) hn)
    have h3 := hN3 n n (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hn)
    rw [Rat.sub_eq_add_neg, Rat.neg_zero, Rat.add_zero] at h1 h2 ⊢
    have hm : (1 : Rat) / ((2 ^ (k1 + k2) : Nat) : Rat) ≤ a.seq n * b.seq n := by
      have ha_pos : (0 : Rat) ≤ (1 : Rat) / ((2 ^ k1 : Nat) : Rat) := Rat.le_of_lt (rat_inv_pow2_pos k1)
      have hb_pos : (0 : Rat) ≤ b.seq n := Rat.le_trans (Rat.le_of_lt (rat_inv_pow2_pos k2)) h2
      have m1 := Rat.mul_le_mul_of_nonneg_left h1 hb_pos
      have m2 := Rat.mul_le_mul_of_nonneg_left h2 ha_pos
      rw [Rat.mul_comm (b.seq n) _, Rat.mul_comm (b.seq n) _] at m1
      have m12 := Rat.le_trans m2 m1
      have hpow : (1 : Rat) / ((2 ^ k1 : Nat) : Rat) * ((1 : Rat) / ((2 ^ k2 : Nat) : Rat)) =
          (1 : Rat) / ((2 ^ (k1 + k2) : Nat) : Rat) := by
        have hmul : ((2 ^ (k1 + k2) : Nat) : Rat) = ((2 ^ k1 : Nat) : Rat) * ((2 ^ k2 : Nat) : Rat) := by
          rw [Nat.pow_add, Rat.natCast_mul]
        have hne1 : ((2 ^ k1 : Nat) : Rat) ≠ 0 := fun h =>
          rat_not_le_of_lt (rat_pow2_pos k1) (by rw [h]; exact Rat.le_refl)
        have hne2 : ((2 ^ k2 : Nat) : Rat) ≠ 0 := fun h =>
          rat_not_le_of_lt (rat_pow2_pos k2) (by rw [h]; exact Rat.le_refl)
        rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
        apply Eq.symm
        apply rat_inv_unique (by
          rw [hmul]; intro h
          have hp := Rat.mul_pos (rat_pow2_pos k1) (rat_pow2_pos k2)
          rw [h] at hp; exact rat_not_le_of_lt hp Rat.le_refl)
        rw [hmul, Rat.mul_assoc, ← Rat.mul_assoc ((2 ^ k2 : Nat) : Rat) ((2 ^ k1 : Nat) : Rat)⁻¹,
            Rat.mul_comm ((2 ^ k2 : Nat) : Rat) ((2 ^ k1 : Nat) : Rat)⁻¹,
            Rat.mul_assoc ((2 ^ k1 : Nat) : Rat)⁻¹ ((2 ^ k2 : Nat) : Rat) _,
            Rat.mul_inv_cancel _ hne2, Rat.mul_one, Rat.mul_inv_cancel _ hne1]
      rwa [hpow] at m12
    have hdiff : -((1 : Rat) / ((2 ^ (k1 + k2 + 1) : Nat) : Rat)) ≤
        (RegSeq.mul a b).seq n - a.seq n * b.seq n :=
      (rat_abs_le_iff.mp h3).1
    have hsum := rat_add_le_add hm hdiff
    have heq1 : (1 : Rat) / ((2 ^ (k1 + k2) : Nat) : Rat) +
        -((1 : Rat) / ((2 ^ (k1 + k2 + 1) : Nat) : Rat)) =
        (1 : Rat) / ((2 ^ (k1 + k2 + 1) : Nat) : Rat) := by
      rw [← rat_inv_pow2_add_half (k1 + k2), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
    have heq2 : a.seq n * b.seq n + ((RegSeq.mul a b).seq n - a.seq n * b.seq n) =
        (RegSeq.mul a b).seq n := by
      rw [Rat.add_comm, rat_sub_add_cancel]
    rw [heq1, heq2] at hsum
    exact hsum) hx hy

theorem mul_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  by_cases h1 : 0 < x <;> by_cases h2 : 0 < y
  · exact le_of_lt (mul_pos h1 h2)
  · have : y = 0 := le_antisymm (not_lt.mp h2) hy
    rw [this, mul_zero]; exact le_refl 0
  · have : x = 0 := le_antisymm (not_lt.mp h1) hx
    rw [this, zero_mul]; exact le_refl 0
  · have : x = 0 := le_antisymm (not_lt.mp h1) hx
    rw [this, zero_mul]; exact le_refl 0

theorem mul_le_mul_of_nonneg_left {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]
  rw [heq]
  exact mul_nonneg hc (sub_nonneg.mpr hab)

theorem mul_le_mul_of_nonneg_right {a b c : R} (hab : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_le_mul_of_nonneg_left hab hc

theorem mul_lt_mul_of_pos_left {a b c : R} (hab : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  have heq : c * b - c * a = c * (b - a) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]
  rw [heq]
  exact mul_pos hc (sub_pos.mpr hab)

theorem exists_rat_between {x y : R} (hxy : x < y) : ∃ q : Rat, x < ofRat q ∧ ofRat q < y :=
  Quotient.inductionOn₂ x y (fun a b hxy => by
    obtain ⟨k, N, hN⟩ := hxy
    let m := max N (k + 3)
    let q := (a.seq m + b.seq m) * (2 : Rat)⁻¹
    have hhalf_eq : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
      have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
        rw [Rat.add_mul, Rat.one_mul]
      rw [h1, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
    have hhalf_pos : (0 : Rat) ≤ (2 : Rat)⁻¹ :=
      Rat.le_of_lt (rat_inv_pos (by decide : (0 : Rat) < 2))
    have hpow_half : ((1 : Rat) / ((2 ^ k : Nat) : Rat)) * (2 : Rat)⁻¹ =
        (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) := by
      have hpow : ((2 ^ (k + 1) : Nat) : Rat) = ((2 ^ k : Nat) : Rat) * 2 := by
        rw [Nat.pow_succ, Rat.natCast_mul]; rfl
      have hne1 : ((2 ^ k : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt (rat_pow2_pos k) (by rw [h]; exact Rat.le_refl)
      rw [Rat.div_def, Rat.one_mul, Rat.div_def, Rat.one_mul]
      apply Eq.symm
      apply rat_inv_unique (by
        rw [hpow]; intro h
        have hp2 := Rat.mul_pos (rat_pow2_pos k) (by decide : (0 : Rat) < 2)
        rw [h] at hp2; exact rat_not_le_of_lt hp2 Rat.le_refl)
      rw [hpow, Rat.mul_assoc, ← Rat.mul_assoc 2 ((2 ^ k : Nat) : Rat)⁻¹,
          Rat.mul_comm 2 _, Rat.mul_assoc ((2 ^ k : Nat) : Rat)⁻¹ 2 _,
          Rat.mul_inv_cancel 2 (by decide), Rat.mul_one, Rat.mul_inv_cancel _ hne1]
    refine ⟨q, ?_, ?_⟩
    · refine ⟨k + 2, m, fun n hn => ?_⟩
      dsimp [RegSeq.const]
      have hbm : (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ b.seq m - a.seq m :=
        hN m (Nat.le_max_left N (k + 3))
      have ham : (a.seq m - a.seq n).abs ≤ (1 : Rat) / ((2 ^ (k + 3) : Nat) : Rat) :=
        Rat.le_trans (a.sub_abs_le m n) (rat_inv_pow2_mono (by
          rw [Nat.min_eq_left hn]; exact Nat.le_max_right N (k + 3)))
      have h12 : (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) ≤ q - a.seq m := by
        have hq : q - a.seq m = (b.seq m - a.seq m) * (2 : Rat)⁻¹ := by
          dsimp [q]
          have ha1 : a.seq m = a.seq m * (2 : Rat)⁻¹ + a.seq m * (2 : Rat)⁻¹ := by
            rw [← Rat.mul_add, hhalf_eq, Rat.mul_one]
          rw [Rat.add_mul, rat_sub_mul]
          conv => lhs; rhs; rw [ha1]
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.add_assoc (a.seq m * (2 : Rat)⁻¹),
              Rat.add_comm (b.seq m * (2 : Rat)⁻¹) _,
              Rat.add_assoc (-(a.seq m * (2 : Rat)⁻¹)) (-(a.seq m * (2 : Rat)⁻¹)) _,
              Rat.add_comm (-(a.seq m * (2 : Rat)⁻¹)) (b.seq m * (2 : Rat)⁻¹),
              ← Rat.add_assoc (a.seq m * (2 : Rat)⁻¹) (-(a.seq m * (2 : Rat)⁻¹)) _,
              Rat.add_neg_cancel, Rat.zero_add, Rat.sub_eq_add_neg]
        rw [hq]
        have hm := Rat.mul_le_mul_of_nonneg_left hbm hhalf_pos
        rw [Rat.mul_comm _ (b.seq m - a.seq m), Rat.mul_comm _ ((1 : Rat) / ((2 ^ k : Nat) : Rat))] at hm
        rwa [hpow_half] at hm
      have hle : -((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) ≤ a.seq m - a.seq n :=
        Rat.le_trans (Rat.neg_le_iff.mpr (by
          rw [Rat.neg_neg]; exact rat_inv_pow2_mono (by omega : k + 2 ≤ k + 3)))
          (rat_abs_le_iff.mp ham).1
      have heq : q - a.seq n = (q - a.seq m) + (a.seq m - a.seq n) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, ← Rat.add_assoc (-a.seq m) (a.seq m), Rat.neg_add_cancel, Rat.zero_add]
      rw [heq]
      have hs := rat_add_le_add h12 hle
      have hhalf : (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) + -((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) =
          (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
        rw [← rat_inv_pow2_add_half (k + 1), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rwa [hhalf] at hs
    · refine ⟨k + 2, m, fun n hn => ?_⟩
      dsimp [RegSeq.const]
      have hbm : (1 : Rat) / ((2 ^ k : Nat) : Rat) ≤ b.seq m - a.seq m :=
        hN m (Nat.le_max_left N (k + 3))
      have hbm2 : (b.seq n - b.seq m).abs ≤ (1 : Rat) / ((2 ^ (k + 3) : Nat) : Rat) :=
        Rat.le_trans (b.sub_abs_le n m) (rat_inv_pow2_mono (by
          rw [Nat.min_eq_right hn]; exact Nat.le_max_right N (k + 3)))
      have h12 : (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) ≤ b.seq m - q := by
        have hq : b.seq m - q = (b.seq m - a.seq m) * (2 : Rat)⁻¹ := by
          dsimp [q]
          have hb1 : b.seq m = b.seq m * (2 : Rat)⁻¹ + b.seq m * (2 : Rat)⁻¹ := by
            rw [← Rat.mul_add, hhalf_eq, Rat.mul_one]
          rw [Rat.add_mul, rat_sub_mul, Rat.sub_eq_add_neg, Rat.neg_add]
          conv => lhs; lhs; rw [hb1]
          rw [Rat.add_assoc (b.seq m * (2 : Rat)⁻¹),
              Rat.add_comm (-(a.seq m * (2 : Rat)⁻¹)) (-(b.seq m * (2 : Rat)⁻¹)),
              ← Rat.add_assoc (b.seq m * (2 : Rat)⁻¹) (-(b.seq m * (2 : Rat)⁻¹)) _,
              Rat.add_neg_cancel, Rat.zero_add, Rat.sub_eq_add_neg]
        rw [hq]
        have hm := Rat.mul_le_mul_of_nonneg_left hbm hhalf_pos
        rw [Rat.mul_comm _ (b.seq m - a.seq m), Rat.mul_comm _ ((1 : Rat) / ((2 ^ k : Nat) : Rat))] at hm
        rwa [hpow_half] at hm
      have hle : -((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) ≤ b.seq n - b.seq m :=
        Rat.le_trans (Rat.neg_le_iff.mpr (by
          rw [Rat.neg_neg]; exact rat_inv_pow2_mono (by omega : k + 2 ≤ k + 3)))
          (rat_abs_le_iff.mp hbm2).1
      have heq : b.seq n - q = (b.seq m - q) + (b.seq n - b.seq m) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_comm (b.seq m + -q) (b.seq n + -b.seq m),
            Rat.add_assoc (b.seq n) (-b.seq m), ← Rat.add_assoc (-b.seq m) (b.seq m) (-q),
            Rat.neg_add_cancel, Rat.zero_add]
      rw [heq]
      have hs := rat_add_le_add h12 hle
      have hhalf : (1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat) + -((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) =
          (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) := by
        rw [← rat_inv_pow2_add_half (k + 1), Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
      rwa [hhalf] at hs) hxy

theorem ofRat_le {a b : Rat} : ofRat a ≤ ofRat b ↔ a ≤ b := by
  constructor
  · intro h
    exact rat_le_of_not_lt fun hba => h (ofRat_lt.mpr hba)
  · intro h hlt
    exact rat_not_lt_of_le h (ofRat_lt.mp hlt)

theorem ofRat_natCast (n : Nat) : ofRat (n : Rat) = (n : R) := rfl

theorem ofRat_sub (a b : Rat) : ofRat (a - b) = ofRat a - ofRat b := by
  rw [Rat.sub_eq_add_neg, ← ofRat_add, ← ofRat_neg]; rfl

theorem archimedean (x : R) : ∃ n : Nat, x < (n : R) := by
  refine Quotient.inductionOn x (motive := fun (y : R) => ∃ n : Nat, y < (n : R)) fun a => ?_
  obtain ⟨M, hM⟩ := RegSeq.bound_pow2 a
  refine ⟨2 ^ M + 1, ?_⟩
  refine ⟨0, 0, fun n _ => ?_⟩
  dsimp [RegSeq.const]
  have ha : a.seq n ≤ ((2 ^ M : Nat) : Rat) := Rat.le_trans (rat_le_abs_self _) (hM n)
  have hcast : ((2 ^ M + 1 : Nat) : Rat) = ((2 ^ M : Nat) : Rat) + 1 := by
    rw [Rat.natCast_add]; simp
  have h11' : (1 : Rat) / (1 : Rat) = 1 := by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_unique (by decide) (Rat.mul_one 1)
  rw [h11', hcast]
  have hle : ((2 ^ M : Nat) : Rat) + 1 - ((2 ^ M : Nat) : Rat) ≤
      ((2 ^ M : Nat) : Rat) + 1 - a.seq n := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
    exact Rat.add_le_add_left.mpr (Rat.neg_le_iff.mpr (by rw [Rat.neg_neg]; exact ha))
  have h1eq : ((2 ^ M : Nat) : Rat) + 1 - ((2 ^ M : Nat) : Rat) = 1 := by
    rw [Rat.add_comm, rat_add_sub_cancel]
  rwa [h1eq] at hle

noncomputable def abs (x : R) : R :=
  @ite R (0 ≤ x) (Classical.propDecidable _) x (-x)

theorem abs_of_nonneg {x : R} (h : 0 ≤ x) : abs x = x := by
  dsimp [abs]; split
  · rfl
  · contradiction

theorem abs_of_neg {x : R} (h : ¬ (0 ≤ x)) : abs x = -x := by
  dsimp [abs]; split
  · contradiction
  · rfl

theorem abs_nonneg (x : R) : 0 ≤ abs x := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]; exact h
  · rw [abs_of_neg h]
    have hx : x < 0 := not_le.mp h
    have hneg : 0 < -x := by
      have := neg_lt_neg hx
      simpa [show -(0 : R) = 0 from ofRat_neg 0] using this
    exact le_of_lt hneg

theorem abs_le_iff {x b : R} : abs x ≤ b ↔ (-b ≤ x ∧ x ≤ b) := by
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
    constructor
    · intro hxb
      refine ⟨le_trans (neg_le_neg hxb) ?_, hxb⟩
      have hnb : -x ≤ 0 := by
        have := neg_le_neg h
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this
      exact le_trans hnb h
    · rintro ⟨_, hxb⟩; exact hxb
  · rw [abs_of_neg h]
    have hx : x < 0 := not_le.mp h
    have h0x : 0 ≤ -x := le_of_lt (by
      have := neg_lt_neg hx
      simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
    constructor
    · intro hxb
      refine ⟨?_, le_trans (le_of_lt hx) (le_trans h0x hxb)⟩
      have h1 := neg_le_neg hxb
      rwa [neg_neg] at h1
    · rintro ⟨hbx, _⟩
      have h1 := neg_le_neg hbx
      rwa [neg_neg] at h1

theorem abs_add_le (x y : R) : abs (x + y) ≤ abs x + abs y := by
  apply abs_le_iff.mpr
  have hx := abs_le_iff.mp (le_refl (abs x))
  have hy := abs_le_iff.mp (le_refl (abs y))
  constructor
  · have hneg : -(abs x + abs y) = -abs x + -abs y := by
      have h1 : (abs x + abs y) + (-abs x + -abs y) = 0 := by
        rw [add_assoc, ← add_assoc (abs y) (-abs x) (-abs y),
            add_comm (abs y) (-abs x), add_assoc (-abs x) (abs y) (-abs y),
            add_neg_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(abs x + abs y) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm
    rw [hneg]
    exact add_le_add hx.1 hy.1
  · exact add_le_add hx.2 hy.2

theorem abs_sub_comm (x y : R) : abs (x - y) = abs (y - x) := by
  have heq : x - y = -(y - x) := by
    have h : (x - y) + (y - x) = 0 := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y) y (-x),
          neg_add_cancel, zero_add, add_neg_cancel]
    have h2 := congrArg (· + -(y - x)) h
    simpa [add_assoc, add_neg_cancel, add_zero, zero_add] using h2
  rw [heq]
  by_cases h0 : y - x = 0
  · rw [h0, show -(0 : R) = 0 from ofRat_neg 0]
  · by_cases hpos : 0 ≤ y - x
    · have hlt : 0 < y - x := Classical.byContradiction fun hn =>
        h0 (le_antisymm (not_lt.mp hn) hpos)
      have hneg : ¬ (0 ≤ -(y - x)) := fun hle =>
        lt_irrefl 0 (lt_of_lt_of_le hlt (by
          have := neg_le_neg hle
          simpa [neg_neg, show -(0 : R) = 0 from ofRat_neg 0] using this))
      rw [abs_of_neg hneg, abs_of_nonneg hpos, neg_neg]
    · have hlt : y - x < 0 := not_le.mp hpos
      have hneg : 0 ≤ -(y - x) := le_of_lt (by
        have := neg_lt_neg hlt
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
      rw [abs_of_nonneg hneg, abs_of_neg hpos]

theorem le_abs_self (x : R) : x ≤ abs x := (abs_le_iff.mp (le_refl (abs x))).2

theorem neg_le_abs_self (x : R) : -x ≤ abs x := by
  have h := (abs_le_iff.mp (le_refl (abs x))).1
  have h1 := neg_le_neg h
  rwa [neg_neg] at h1

theorem triangle (a b c : R) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have heq : a - c = (a - b) + (b - c) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc,
        ← add_assoc (-b) b (-c), neg_add_cancel, zero_add]
  rw [heq]; exact abs_add_le _ _

def pow (x : R) : Nat → R
  | 0 => 1
  | n + 1 => pow x n * x

instance : Pow R Nat := ⟨pow⟩

theorem pow_zero (x : R) : x ^ 0 = 1 := rfl
theorem pow_succ (x : R) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

theorem pow_nonneg {x : R} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact ofRat_le.mpr (by decide)
  | succ k ih => exact mul_nonneg ih hx

theorem pow_pos {x : R} (hx : 0 < x) (n : Nat) : 0 < x ^ n := by
  induction n with
  | zero => exact ofRat_lt.mpr (by decide)
  | succ k ih => exact mul_pos ih hx

theorem pow_le_pow_left {x y : R} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact le_refl 1
  | succ k ih =>
    have hy : 0 ≤ y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy k))

def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow q n * q

theorem pow_ofRat (q : Rat) (n : Nat) : (ofRat q) ^ n = ofRat (ratPow q n) := by
  induction n with
  | zero => rfl
  | succ k ih => rw [pow_succ, ih, ofRat_mul]; rfl

theorem pow_add (x : R) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp only [Nat.add_zero, pow_zero, mul_one]
  | succ k ih =>
    change x ^ ((m + k) + 1) = x ^ m * (x ^ k * x)
    rw [pow_succ, ih, mul_assoc]

theorem pow_mul (x : R) (m n : Nat) : x ^ (m * n) = (x ^ m) ^ n := by
  induction n with
  | zero => simp only [Nat.mul_zero, pow_zero]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, pow_succ, ih]

def finSum (f : Nat → R) : Nat → R
  | 0 => 0
  | n + 1 => finSum f n + f n

theorem finSum_zero (f : Nat → R) : finSum f 0 = 0 := rfl
theorem finSum_succ (f : Nat → R) (n : Nat) : finSum f (n + 1) = finSum f n + f n := rfl

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun i => f i + g i) n = finSum f n + finSum g n := by
  induction n with
  | zero => simp [finSum_zero, add_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih]
    rw [add_assoc, add_assoc, ← add_assoc (finSum g k) (f k) (g k),
        add_comm (finSum g k) (f k), add_assoc (f k) (finSum g k) (g k)]

theorem finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    finSum (fun i => c * f i) n = c * finSum f n := by
  induction n with
  | zero => simp [finSum_zero, mul_zero]
  | succ k ih => rw [finSum_succ, finSum_succ, ih, mul_add]

theorem finSum_nonneg {f : Nat → R} (hf : ∀ i, 0 ≤ f i) (n : Nat) : 0 ≤ finSum f n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih =>
    rw [finSum_succ]
    have h1 := add_le_add_left (hf k) (finSum f k)
    rw [add_zero] at h1
    exact le_trans ih h1

theorem finSum_le_finSum {f g : Nat → R} (h : ∀ i, f i ≤ g i) (n : Nat) :
    finSum f n ≤ finSum g n := by
  induction n with
  | zero => exact le_refl 0
  | succ k ih => exact add_le_add ih (h k)

theorem finSum_mono {f : Nat → R} (hf : ∀ i, 0 ≤ f i) {m n : Nat} (hmn : m ≤ n) :
    finSum f m ≤ finSum f n := by
  induction hmn with
  | refl => exact le_refl _
  | @step m' _ ih =>
    rw [finSum_succ]
    have h1 := add_le_add_left (hf m') (finSum f m')
    rw [add_zero] at h1
    exact le_trans ih h1

def Tendsto (x : Nat → R) (L : R) : Prop :=
  ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (x n - L) < eps

def HasSum (f : Nat → R) (L : R) : Prop :=
  Tendsto (finSum f) L

theorem tendsto_unique {x : Nat → R} {L1 L2 : R} (h1 : Tendsto x L1) (h2 : Tendsto x L2) :
    L1 = L2 := by
  refine Classical.byContradiction fun hne => ?_
  have hlt : L1 < L2 ∨ L2 < L1 := by
    by_cases h : L1 < L2
    · exact Or.inl h
    · exact Or.inr (Classical.byContradiction fun h21 => hne (le_antisymm h21 h))
  have hpos : 0 < abs (L1 - L2) := by
    rcases hlt with h | h
    · have := sub_pos.mpr h
      have heq : abs (L1 - L2) = abs (L2 - L1) := abs_sub_comm L1 L2
      rw [heq, abs_of_nonneg (le_of_lt this)]
      exact this
    · have := sub_pos.mpr h
      rw [abs_of_nonneg (le_of_lt this)]
      exact this
  let half := ofRat (2 : Rat)⁻¹ * abs (L1 - L2)
  have hhalf_pos : 0 < half := mul_pos (ofRat_lt.mpr (rat_inv_pos (by decide : (0 : Rat) < 2))) hpos
  obtain ⟨N1, hN1⟩ := h1 half hhalf_pos
  obtain ⟨N2, hN2⟩ := h2 half hhalf_pos
  let n := max N1 N2
  have d1 := hN1 n (Nat.le_max_left N1 N2)
  have d2 := hN2 n (Nat.le_max_right N1 N2)
  have htri := triangle L1 (x n) L2
  rw [abs_sub_comm L1 (x n)] at htri
  have hsum : abs (x n - L1) + abs (x n - L2) < half + half :=
    lt_of_lt_of_le (add_lt_add_right d1 _) (le_of_lt (add_lt_add_left d2 _))
  have h2half : half + half = abs (L1 - L2) := by
    dsimp [half]
    rw [← add_mul, ofRat_add]
    have h12 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
      have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
        rw [Rat.add_mul, Rat.one_mul]
      rw [h1, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
    rw [h12]; exact one_mul _
  rw [h2half] at hsum
  exact lt_irrefl _ (lt_of_le_of_lt htri hsum)

theorem ofRat_abs (q : Rat) : abs (ofRat q) = ofRat q.abs := by
  by_cases h : 0 ≤ q
  · rw [rat_abs_eq_self h, abs_of_nonneg (ofRat_le.mpr h)]
  · have hn : ¬ (0 ≤ ofRat q) := fun h0 => h (ofRat_le.mp h0)
    rw [abs_of_neg hn, ofRat_neg]
    have hqn : q.abs = -q := by
      have : ¬ (0 ≤ q) := h
      simp [Rat.abs, this]
    rw [hqn]

def mkR (a : RegSeq) : R := Quotient.mk RegSeq.instSetoid a

theorem regSeq_approx (a : RegSeq) (k : Nat) :
    abs (ofRat (a.seq k) - mkR a) ≤
    ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) := by
  let L : R := mkR a
  change abs (ofRat (a.seq k) - L) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat))
  apply abs_le_iff.mpr
  constructor
  · intro hlt
    have h' : ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) < L - ofRat (a.seq k) := by
      have := neg_lt_neg hlt
      have heq1 : -(ofRat (a.seq k) - L) = L - ofRat (a.seq k) := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        have h2 : (ofRat (a.seq k) + -L) + (L + -ofRat (a.seq k)) = 0 := by
          rw [add_assoc, ← add_assoc (-L) L _, neg_add_cancel, zero_add, add_neg_cancel]
        have h3 := congrArg (-(ofRat (a.seq k) + -L) + ·) h2
        rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
        exact h3.symm
      rwa [neg_neg, heq1] at this
    have hlt2 : RegSeq.lt (RegSeq.const (a.seq k + (1 : Rat) / ((2 ^ k : Nat) : Rat))) a := by
      have h1 := add_lt_add_right h' (ofRat (a.seq k))
      have heq1 : (L - ofRat (a.seq k)) + ofRat (a.seq k) = L := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rw [heq1, add_comm, ofRat_add] at h1
      exact h1
    obtain ⟨k0, N0, hN0⟩ := hlt2
    let n := max N0 k
    have hn1 := hN0 n (Nat.le_max_left N0 k)
    have hn2 := a.reg k n (Nat.le_max_right N0 k)
    have hle2 : a.seq n - a.seq k ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
      rw [rat_abs_sub_comm] at hn2
      exact (rat_abs_le_iff.mp hn2).2
    dsimp [RegSeq.const] at hn1
    have hpos : (0 : Rat) < a.seq n - (a.seq k + (1 : Rat) / ((2 ^ k : Nat) : Rat)) :=
      rat_lt_of_lt_of_le (rat_inv_pow2_pos k0) hn1
    have hle3 : a.seq n - (a.seq k + (1 : Rat) / ((2 ^ k : Nat) : Rat)) ≤ 0 := by
      rw [← rat_sub_sub]
      exact rat_nonpos_of_neg_nonneg (by
        have : -(a.seq n - a.seq k - (1 : Rat) / ((2 ^ k : Nat) : Rat)) =
            (1 : Rat) / ((2 ^ k : Nat) : Rat) - (a.seq n - a.seq k) := by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
        rw [this]; exact rat_sub_nonneg_iff.mpr hle2)
    exact rat_not_le_of_lt hpos hle3
  · intro hlt
    have h' : ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) + L < ofRat (a.seq k) := by
      have := add_lt_add_right hlt L
      have heq1 : (ofRat (a.seq k) - L) + L = ofRat (a.seq k) := by
        rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      rwa [heq1] at this
    have hlt2 : RegSeq.lt a (RegSeq.const (a.seq k - (1 : Rat) / ((2 ^ k : Nat) : Rat))) := by
      have h1 := add_lt_add_right h' (-ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)))
      have heq1 : (ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) + L) +
          -ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) = L := by
        rw [add_comm (ofRat _) L, add_assoc, add_neg_cancel, add_zero]
      rw [heq1, ← sub_eq_add_neg, ← ofRat_sub] at h1
      exact h1
    obtain ⟨k0, N0, hN0⟩ := hlt2
    let n := max N0 k
    have hn1 := hN0 n (Nat.le_max_left N0 k)
    have hn2 := a.reg k n (Nat.le_max_right N0 k)
    have hle2 : a.seq k - a.seq n ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) :=
      (rat_abs_le_iff.mp hn2).2
    dsimp [RegSeq.const] at hn1
    have hpos : (0 : Rat) < (a.seq k - (1 : Rat) / ((2 ^ k : Nat) : Rat)) - a.seq n :=
      rat_lt_of_lt_of_le (rat_inv_pow2_pos k0) hn1
    have hle3 : (a.seq k - (1 : Rat) / ((2 ^ k : Nat) : Rat)) - a.seq n ≤ 0 := by
      have heq3 : a.seq k - (1 : Rat) / ((2 ^ k : Nat) : Rat) - a.seq n =
          (a.seq k - a.seq n) - (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
            Rat.add_assoc, Rat.add_comm (-((1 : Rat) / ((2 ^ k : Nat) : Rat))) (-a.seq n),
            ← Rat.add_assoc]
      rw [heq3]
      exact rat_nonpos_of_neg_nonneg (by
        have : -((a.seq k - a.seq n) - (1 : Rat) / ((2 ^ k : Nat) : Rat)) =
            (1 : Rat) / ((2 ^ k : Nat) : Rat) - (a.seq k - a.seq n) := by
          rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm, ← Rat.sub_eq_add_neg]
        rw [this]; exact rat_sub_nonneg_iff.mpr hle2)
    exact rat_not_le_of_lt hpos hle3

private def seqMax (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | k + 1 => max (seqMax f k) (f (k + 1))

private theorem seqMax_ge (f : Nat → Nat) (k : Nat) : f k ≤ seqMax f k := by
  cases k with
  | zero => exact Nat.le_refl _
  | succ k => exact Nat.le_max_right _ _

private theorem seqMax_mono (f : Nat → Nat) {m n : Nat} (hmn : m ≤ n) :
    seqMax f m ≤ seqMax f n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_max_left _ _)

private def natIter (f : Nat → Nat) (x0 : Nat) : Nat → Nat
  | 0 => x0
  | j + 1 => f (natIter f x0 j)

theorem cauchy_converges (x : Nat → R)
    (hcauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      abs (x m - x n) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat))) :
    ∃ L : R, Tendsto x L := by
  have hM_ex : ∃ M_of : Nat → Nat,
      (∀ k, ∀ m n, M_of k ≤ m → M_of k ≤ n →
        abs (x m - x n) ≤ ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) ∧
      (∀ m n, m ≤ n → M_of m ≤ M_of n) := by
    let N_of : Nat → Nat := fun k => Classical.choose (hcauchy (k + 2))
    refine ⟨seqMax N_of, fun k m n hm hn => Classical.choose_spec (hcauchy (k + 2)) m n
      (Nat.le_trans (seqMax_ge N_of k) hm) (Nat.le_trans (seqMax_ge N_of k) hn),
      fun m n hmn => seqMax_mono N_of hmn⟩
  obtain ⟨M_of, hM_cauchy, hM_mono⟩ := hM_ex
  have hrat_approx : ∀ k : Nat, ∃ q : Rat,
      abs (ofRat q - x (M_of k)) ≤ ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) := by
    intro k
    let d := ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))
    have hd : 0 < d := ofRat_lt.mpr (rat_inv_pow2_pos (k + 2))
    have hlt : x (M_of k) - d < x (M_of k) + d := by
      have h1 : x (M_of k) - d < x (M_of k) := sub_pos.mp (by
        have heq : x (M_of k) - (x (M_of k) - d) = d := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          have hmul : -(x (M_of k) + -d) = -x (M_of k) + d := by
            have h2 : (x (M_of k) + -d) + (-x (M_of k) + d) = 0 := by
              rw [add_assoc, ← add_assoc (-d) (-x (M_of k)) d, add_comm (-d) (-x (M_of k)),
                  add_assoc (-x (M_of k)) (-d) d, neg_add_cancel, add_zero, add_neg_cancel]
            have h3 := congrArg (-(x (M_of k) + -d) + ·) h2
            rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
            exact h3.symm
          rw [hmul, ← add_assoc, add_neg_cancel, zero_add]
        rwa [heq])
      have h2 : x (M_of k) < x (M_of k) + d := by
        simpa [add_zero] using add_lt_add_left hd (x (M_of k))
      exact lt_trans h1 h2
    obtain ⟨q, hq1, hq2⟩ := exists_rat_between hlt
    refine ⟨q, abs_le_iff.mpr ⟨?_, ?_⟩⟩
    · have h1 := add_lt_add_right hq1 (-x (M_of k))
      have heq : (x (M_of k) - d) + -x (M_of k) = -d := by
        rw [sub_eq_add_neg, add_comm (x (M_of k)) (-d), add_assoc, add_neg_cancel, add_zero]
      rw [heq, ← sub_eq_add_neg] at h1
      exact le_of_lt h1
    · have h2 := add_lt_add_right hq2 (-x (M_of k))
      have heq : (x (M_of k) + d) + -x (M_of k) = d := by
        rw [add_comm (x (M_of k)) d, add_assoc, add_neg_cancel, add_zero]
      rw [heq, ← sub_eq_add_neg] at h2
      exact le_of_lt h2
  have hqseq_ex : ∃ qseq : Nat → Rat,
      (∀ k, abs (ofRat (qseq k) - x (M_of k)) ≤ ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) ∧
      (∀ m n, m ≤ n → (qseq m - qseq n).abs ≤ (1 : Rat) / ((2 ^ m : Nat) : Rat)) := by
    let qseq : Nat → Rat := fun k => Classical.choose (hrat_approx k)
    refine ⟨qseq, fun k => Classical.choose_spec (hrat_approx k), fun m n hmn => ?_⟩
    have hm_approx := Classical.choose_spec (hrat_approx m)
    have hn_approx := Classical.choose_spec (hrat_approx n)
    have hc := hM_cauchy m (M_of m) (M_of n) (Nat.le_refl _) (hM_mono m n hmn)
    have t1 := triangle (ofRat (qseq m)) (x (M_of m)) (x (M_of n))
    have t2 := triangle (ofRat (qseq m)) (x (M_of n)) (ofRat (qseq n))
    rw [abs_sub_comm (x (M_of n)) (ofRat (qseq n))] at t2
    have h12 := add_le_add hm_approx hc
    have hn' := le_trans hn_approx (ofRat_le.mpr (rat_inv_pow2_mono (by omega : m + 2 ≤ n + 2)))
    have h123 := le_trans t2 (add_le_add (le_trans t1 h12) hn')
    have hcomb : (1 : Rat) / ((2 ^ (m + 2) : Nat) : Rat) +
        (1 : Rat) / ((2 ^ (m + 2) : Nat) : Rat) +
        (1 : Rat) / ((2 ^ (m + 2) : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ m : Nat) : Rat) := by
      rw [rat_inv_pow2_add_half (m + 1)]
      have hs := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat)))
        (rat_inv_pow2_mono (by omega : m + 1 ≤ m + 2))
      rwa [rat_inv_pow2_add_half m] at hs
    have h123' : abs (ofRat (qseq m - qseq n)) ≤ ofRat ((1 : Rat) / ((2 ^ m : Nat) : Rat)) := by
      rw [ofRat_sub]
      refine le_trans h123 ?_
      rw [ofRat_add, ofRat_add]
      exact ofRat_le.mpr hcomb
    rw [ofRat_abs] at h123'
    exact ofRat_le.mp h123'
  obtain ⟨qseq, hq_approx, hqreg⟩ := hqseq_ex
  have hL_ex : ∃ L : R, ∀ k, abs (ofRat (qseq k) - L) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) :=
    ⟨mkR ⟨qseq, hqreg⟩, fun k => regSeq_approx ⟨qseq, hqreg⟩ k⟩
  obtain ⟨L, hL_approx_all⟩ := hL_ex
  refine ⟨L, fun eps heps => ?_⟩
  obtain ⟨qeps, hq0, hqeps⟩ := exists_rat_between heps
  have hq0' : 0 < qeps := ofRat_lt.mp hq0
  let k := (qeps⁻¹).abs.num.natAbs + 4
  have hk_lt : ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) < eps := by
    refine lt_of_le_of_lt (ofRat_le.mpr ?_) hqeps
    have hle : qeps⁻¹ ≤ ((2 ^ k : Nat) : Rat) := by
      have h1 := Rat.le_trans (rat_le_abs_self (qeps⁻¹)) (rat_le_num_natAbs (qeps⁻¹))
      have h2 := rat_natCast_le_natCast (by
        have := rat_nat_le_pow2 k
        omega : (qeps⁻¹).abs.num.natAbs ≤ 2 ^ k)
      exact Rat.le_trans h1 h2
    have hdiv := rat_div_le_div_of_le_pos (rat_inv_pos hq0') hle
    have hne : qeps ≠ 0 := fun h => rat_not_le_of_lt hq0' (by rw [h]; exact Rat.le_refl)
    have heq : (1 : Rat) / (qeps⁻¹) = qeps := by
      rw [Rat.div_def, Rat.one_mul]
      exact rat_inv_unique (fun h => rat_not_le_of_lt (rat_inv_pos hq0') (by rw [h]; exact Rat.le_refl))
        (by rw [Rat.mul_comm]; exact Rat.mul_inv_cancel _ hne)
    rwa [heq] at hdiv
  refine ⟨M_of (k + 2), fun n hn => ?_⟩
  have h1 := hM_cauchy (k + 2) n (M_of (k + 2)) hn (Nat.le_refl _)
  have h2 := hq_approx (k + 2)
  rw [abs_sub_comm] at h2
  have hL_approx := hL_approx_all (k + 2)
  have he4 : k + 2 + 2 = k + 4 := by omega
  rw [he4] at h1 h2
  have t1 := triangle (x n) (x (M_of (k + 2))) (ofRat (qseq (k + 2)))
  have t2 := triangle (x n) (ofRat (qseq (k + 2))) L
  have s1 := le_trans t1 (add_le_add h1 h2)
  have s2' := le_trans t2 (add_le_add s1 hL_approx)
  have hcomb : (1 : Rat) / ((2 ^ (k + 4) : Nat) : Rat) +
      (1 : Rat) / ((2 ^ (k + 4) : Nat) : Rat) +
      (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat) ≤ (1 : Rat) / ((2 ^ k : Nat) : Rat) := by
    rw [rat_inv_pow2_add_half (k + 3)]
    have hs := rat_add_le_add (rat_inv_pow2_mono (by omega : k + 2 ≤ k + 3))
      (Rat.le_refl (a := (1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)))
    rw [rat_inv_pow2_add_half (k + 1)] at hs
    exact Rat.le_trans hs (rat_inv_pow2_mono (by omega : k ≤ k + 1))
  have s3 : abs (x n - L) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) := by
    refine le_trans s2' ?_
    rw [ofRat_add, ofRat_add]
    exact ofRat_le.mpr hcomb
  exact lt_of_le_of_lt s3 hk_lt

theorem monotone_bounded_converges (x : Nat → R) (hmono : ∀ n, x n ≤ x (n + 1))
    (B : R) (hB : ∀ n, x n ≤ B) : ∃ L : R, Tendsto x L ∧ ∀ n, x n ≤ L := by
  have hmono_le : ∀ m n : Nat, m ≤ n → x m ≤ x n := fun m n hmn => by
    induction hmn with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (hmono _)
  have hcauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
      abs (x m - x n) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) := by
    intro k
    refine Classical.byContradiction fun hnot => ?_
    let eps := ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat))
    have hstep : ∀ N : Nat, ∃ m : Nat, N ≤ m ∧ eps < x m - x N := fun N => by
      have hex : ∃ m n : Nat, N ≤ m ∧ N ≤ n ∧ eps < abs (x m - x n) :=
        Classical.byContradiction fun h => hnot ⟨N, fun m n hm hn =>
          not_lt.mp fun hlt => h ⟨m, n, hm, hn, hlt⟩⟩
      obtain ⟨m, n, hm, hn, hlt⟩ := hex
      by_cases hmn : m ≤ n
      · have hle : x m ≤ x n := hmono_le m n hmn
        have hNx : x N ≤ x m := hmono_le N m hm
        have h1 : x n - x m ≤ x n - x N := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact add_le_add_left (neg_le_neg hNx) (x n)
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
        exact ⟨n, Nat.le_trans hm hmn, lt_of_lt_of_le hlt h1⟩
      · have hnm : n ≤ m := Nat.le_of_not_le hmn
        have hle : x n ≤ x m := hmono_le n m hnm
        have hNx : x N ≤ x n := hmono_le N n hn
        have h1 : x m - x n ≤ x m - x N := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          exact add_le_add_left (neg_le_neg hNx) (x m)
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hlt
        exact ⟨m, hm, lt_of_lt_of_le hlt h1⟩
    let nextN : Nat → Nat := fun N => Classical.choose (hstep N)
    let Nseq : Nat → Nat := natIter nextN 0
    have hNseq : ∀ j : Nat, x 0 + (j : R) * eps ≤ x (Nseq j) := fun j => by
      induction j with
      | zero =>
        change x 0 + (0 : R) * eps ≤ x 0
        rw [zero_mul, add_zero]; exact le_refl _
      | succ j ih =>
        have hspec := Classical.choose_spec (hstep (Nseq j))
        have hgt : eps < x (Nseq (j + 1)) - x (Nseq j) := hspec.2
        have h1 : x (Nseq j) + eps ≤ x (Nseq (j + 1)) := by
          have := add_lt_add_left hgt (x (Nseq j))
          have heq : x (Nseq j) + (x (Nseq (j + 1)) - x (Nseq j)) = x (Nseq (j + 1)) := by
            rw [sub_eq_add_neg, add_comm (x (Nseq (j + 1))), ← add_assoc, add_neg_cancel, zero_add]
          rw [heq] at this; exact le_of_lt this
        have hcast : ((j + 1 : Nat) : R) = (j : R) + 1 := by
          change ofRat ((j + 1 : Nat) : Rat) = ofRat (j : Rat) + ofRat 1
          rw [Rat.natCast_add, ← ofRat_add]; rfl
        have h2 : x 0 + ((j + 1 : Nat) : R) * eps = (x 0 + (j : R) * eps) + eps := by
          rw [hcast, add_mul, one_mul, add_assoc]
        rw [h2]
        exact le_trans (add_le_add ih (le_refl eps)) h1
    obtain ⟨J, hJ⟩ := archimedean ((B - x 0) * ofRat ((2 ^ k : Nat) : Rat))
    have hJeps : B - x 0 < (J : R) * eps := by
      have h1 : ((J : R) * eps) * ofRat ((2 ^ k : Nat) : Rat) = (J : R) := by
        dsimp [eps]
        rw [mul_assoc, ofRat_mul]
        have hmul1 : ((1 : Rat) / ((2 ^ k : Nat) : Rat)) * ((2 ^ k : Nat) : Rat) = 1 := by
          have hne : ((2 ^ k : Nat) : Rat) ≠ 0 := fun h =>
            rat_not_le_of_lt (rat_pow2_pos k) (by rw [h]; exact Rat.le_refl)
          rw [Rat.div_def, Rat.one_mul, Rat.mul_comm, Rat.mul_inv_cancel _ hne]
        rw [hmul1]; exact mul_one _
      exact Classical.byContradiction fun hnot => by
        have hle : (J : R) * eps ≤ B - x 0 := not_lt.mp hnot
        have hm := mul_le_mul_of_nonneg_right hle (ofRat_le.mpr (Rat.le_of_lt (rat_pow2_pos k)))
        rw [h1] at hm
        exact lt_irrefl _ (lt_of_lt_of_le hJ hm)
    have hcontra : B < x (Nseq J) := by
      have := add_lt_add_left hJeps (x 0)
      have heq : x 0 + (B - x 0) = B := by
        rw [sub_eq_add_neg, add_comm B (-x 0), ← add_assoc, add_neg_cancel, zero_add]
      rw [heq] at this
      exact lt_of_lt_of_le this (hNseq J)
    exact lt_irrefl _ (lt_of_lt_of_le hcontra (hB (Nseq J)))
  obtain ⟨L, hL⟩ := cauchy_converges x hcauchy
  refine ⟨L, hL, fun n => Classical.byContradiction fun hlt => ?_⟩
  have hpos : 0 < x n - L := sub_pos.mpr (not_le.mp hlt)
  obtain ⟨N, hN⟩ := hL (x n - L) hpos
  let m := max n N
  have h1 := hmono_le n m (Nat.le_max_left n N)
  have h2 := hN m (Nat.le_max_right n N)
  have h3 : x n - L ≤ abs (x m - L) := by
    have hle : x n - L ≤ x m - L := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm (x n) (-L), add_comm (x m) (-L)]
      exact add_le_add_left h1 (-L)
    exact le_trans hle (le_abs_self _)
  exact lt_irrefl _ (lt_of_le_of_lt h3 h2)

theorem hasSum_of_le_nonneg {f g : Nat → R} {B : R}
    (hf : ∀ i, 0 ≤ f i) (hfg : ∀ i, f i ≤ g i) (hB : ∀ n, finSum g n ≤ B) :
    ∃ L : R, HasSum f L ∧ L ≤ B ∧ ∀ n, finSum f n ≤ L := by
  have hmono : ∀ n, finSum f n ≤ finSum f (n + 1) := fun n => by
    rw [finSum_succ]
    simpa [add_zero] using add_le_add_left (hf n) (finSum f n)
  have hbound : ∀ n, finSum f n ≤ B := fun n =>
    le_trans (finSum_le_finSum hfg n) (hB n)
  obtain ⟨L, hL, hleL⟩ := monotone_bounded_converges (finSum f) hmono B hbound
  refine ⟨L, hL, ?_, hleL⟩
  exact Classical.byContradiction fun hgt => by
    have hpos : 0 < L - B := sub_pos.mpr (not_le.mp hgt)
    obtain ⟨N, hN⟩ := hL (L - B) hpos
    have h1 := hN N (Nat.le_refl N)
    have h2 : L - finSum f N ≤ abs (finSum f N - L) := by
      rw [abs_sub_comm]; exact le_abs_self _
    have h3 : L - B ≤ L - finSum f N := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add_left (neg_le_neg (hbound N)) L
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans h3 h2) h1)

theorem hasSum_add {f g : Nat → R} {Lf Lg : R} (hf : HasSum f Lf) (hg : HasSum g Lg) :
    HasSum (fun i => f i + g i) (Lf + Lg) := by
  intro eps heps
  let half := ofRat (2 : Rat)⁻¹ * eps
  have hhalf : 0 < half := mul_pos (ofRat_lt.mpr (rat_inv_pos (by decide : (0 : Rat) < 2))) heps
  obtain ⟨N1, hN1⟩ := hf half hhalf
  obtain ⟨N2, hN2⟩ := hg half hhalf
  refine ⟨max N1 N2, fun n hn => ?_⟩
  rw [finSum_add]
  have heq : (finSum f n + finSum g n) - (Lf + Lg) = (finSum f n - Lf) + (finSum g n - Lg) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    have hneg : -(Lf + Lg) = -Lf + -Lg := by
      have h1 : (Lf + Lg) + (-Lf + -Lg) = 0 := by
        rw [add_assoc, ← add_assoc Lg (-Lf) (-Lg), add_comm Lg (-Lf),
            add_assoc (-Lf) Lg (-Lg), add_neg_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(Lf + Lg) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm
    rw [hneg, add_assoc, ← add_assoc (finSum g n) (-Lf) (-Lg),
        add_comm (finSum g n) (-Lf), add_assoc (-Lf) (finSum g n) (-Lg), ← add_assoc]
  rw [heq]
  have d1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have d2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
  have hsum : abs (finSum f n - Lf) + abs (finSum g n - Lg) < half + half :=
    lt_of_lt_of_le (add_lt_add_right d1 _) (le_of_lt (add_lt_add_left d2 _))
  have h2half : half + half = eps := by
    dsimp [half]
    rw [← add_mul, ofRat_add]
    have h12 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
      have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
        rw [Rat.add_mul, Rat.one_mul]
      rw [h1, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
    rw [h12]; exact one_mul _
  rw [← h2half]
  exact lt_of_le_of_lt (abs_add_le _ _) hsum

theorem hasSum_mul_left {c : R} {f : Nat → R} {L : R} (hf : HasSum f L) :
    HasSum (fun i => c * f i) (c * L) := by
  intro eps heps
  obtain ⟨Mc, hMc⟩ := archimedean (abs c)
  have hMc_pos : (0 : Rat) < ((Mc + 1 : Nat) : Rat) := rat_natCast_pos (by omega)
  let eps' := eps * ofRat ((1 : Rat) / ((Mc + 1 : Nat) : Rat))
  have heps' : 0 < eps' := mul_pos heps (ofRat_lt.mpr (by
    rw [Rat.div_def, Rat.one_mul]; exact rat_inv_pos hMc_pos))
  obtain ⟨N, hN⟩ := hf eps' heps'
  refine ⟨N, fun n hn => ?_⟩
  rw [finSum_mul_left]
  have heq : c * finSum f n - c * L = c * (finSum f n - L) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, mul_add, mul_neg]
  rw [heq]
  have habs_mul : ∀ a b : R, abs (a * b) ≤ abs a * abs b := fun a b => by
    have habs_neg : ∀ z : R, abs (-z) = abs z := fun z => by
      have h := abs_sub_comm 0 z
      have h0z : (0 : R) - z = -z := by rw [sub_eq_add_neg, zero_add]
      have hz0 : z - 0 = z := by rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
      rwa [h0z, hz0] at h
    by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
    · rw [abs_of_nonneg ha0, abs_of_nonneg hb0, abs_of_nonneg (mul_nonneg ha0 hb0)]
      exact le_refl _
    · have hb_neg : 0 ≤ -b := le_of_lt (by
        have := neg_lt_neg (not_le.mp hb0)
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
      rw [abs_of_nonneg ha0, abs_of_neg hb0]
      have heq : a * b = -(a * -b) := by rw [mul_neg, neg_neg]
      rw [heq, habs_neg, abs_of_nonneg (mul_nonneg ha0 hb_neg)]
      exact le_refl _
    · have ha_neg : 0 ≤ -a := le_of_lt (by
        have := neg_lt_neg (not_le.mp ha0)
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
      rw [abs_of_neg ha0, abs_of_nonneg hb0]
      have heq : a * b = -(-a * b) := by rw [neg_mul, neg_neg]
      rw [heq, habs_neg, abs_of_nonneg (mul_nonneg ha_neg hb0)]
      exact le_refl _
    · have ha_neg : 0 ≤ -a := le_of_lt (by
        have := neg_lt_neg (not_le.mp ha0)
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
      have hb_neg : 0 ≤ -b := le_of_lt (by
        have := neg_lt_neg (not_le.mp hb0)
        simpa [show -(0 : R) = 0 from ofRat_neg 0] using this)
      rw [abs_of_neg ha0, abs_of_neg hb0]
      have heq : a * b = (-a) * (-b) := by rw [neg_mul, mul_neg, neg_neg]
      rw [heq, abs_of_nonneg (mul_nonneg ha_neg hb_neg)]
      exact le_refl _
  have h1 := habs_mul c (finSum f n - L)
  have h2 : abs c ≤ ((Mc + 1 : Nat) : R) := by
    have : (Mc : R) ≤ ((Mc + 1 : Nat) : R) := ofRat_le.mpr (rat_natCast_le_natCast (by omega))
    exact le_of_lt (lt_of_lt_of_le hMc this)
  have h3 := le_trans h1 (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  have h4 := lt_of_le_of_lt h3 (mul_lt_mul_of_pos_left (hN n hn) (ofRat_lt.mpr hMc_pos))
  have h5 : ((Mc + 1 : Nat) : R) * eps' = eps := by
    dsimp [eps']
    rw [mul_comm eps _, ← mul_assoc]
    change (ofRat ((Mc + 1 : Nat) : Rat) * ofRat ((1 : Rat) / ((Mc + 1 : Nat) : Rat))) * eps = eps
    rw [ofRat_mul]
    have hmul : ((Mc + 1 : Nat) : Rat) * ((1 : Rat) / ((Mc + 1 : Nat) : Rat)) = 1 := by
      have hne : ((Mc + 1 : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt hMc_pos (by rw [h]; exact Rat.le_refl)
      rw [Rat.div_def, Rat.one_mul, Rat.mul_inv_cancel _ hne]
    rw [hmul]; exact one_mul eps
  rwa [h5] at h4

theorem hasSum_nonneg {f : Nat → R} {L : R} (hf : ∀ i, 0 ≤ f i) (hL : HasSum f L) : 0 ≤ L := by
  refine Classical.byContradiction fun hlt => ?_
  have hpos : 0 < -L := by
    have := neg_lt_neg (not_le.mp hlt)
    simpa [show -(0 : R) = 0 from ofRat_neg 0] using this
  obtain ⟨N, hN⟩ := hL (-L) hpos
  have h1 := hN N (Nat.le_refl N)
  have h2 : -L ≤ abs (finSum f N - L) := by
    have hle : -L ≤ finSum f N - L := by
      rw [sub_eq_add_neg]
      have hadd := add_le_add_left (finSum_nonneg hf N) (-L)
      rwa [add_zero, add_comm (-L)] at hadd
    exact le_trans hle (le_abs_self _)
  exact lt_irrefl _ (lt_of_le_of_lt h2 h1)

end R

end RealDef

section CantorAndHausdorff

open R

theorem r_one_sub_add_cancel (a b : R) : (a - b) + b = a := by
  rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]

theorem r_add_sub_cancel (a b : R) : (a + b) - b = a := by
  rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]

theorem r_sub_sub_eq (a b c : R) : a - b - (c - b) = a - c := by
  rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
  have hneg : -(c + -b) = -c + b := by
    have h1 : (c + -b) + (-c + b) = 0 := by
      rw [add_assoc, ← add_assoc (-b) (-c) b, add_comm (-b) (-c),
          add_assoc (-c) (-b) b, neg_add_cancel, add_zero, add_neg_cancel]
    have h2 := congrArg (-(c + -b) + ·) h1
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  rw [hneg, add_assoc, ← add_assoc (-b) (-c) b, add_comm (-b) (-c),
      add_assoc (-c) (-b) b, neg_add_cancel, add_zero]
  exact (sub_eq_add_neg a c).symm

theorem r_abs_sub_le_of_bounds {x y a b : R} (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) :
    abs (x - y) ≤ b - a := by
  apply abs_le_iff.mpr
  constructor
  · have h1 : a - b ≤ x - y := by
      rw [sub_eq_add_neg, sub_eq_add_neg]
      exact add_le_add hx.1 (neg_le_neg hy.2)
    have hneg : -(b - a) = a - b := by
      have h2 : (b - a) + (a - b) = 0 := by
        rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-a) a (-b),
            neg_add_cancel, zero_add, add_neg_cancel]
      have h3 := congrArg (-(b - a) + ·) h2
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
      exact h3.symm
    rwa [hneg]
  · rw [sub_eq_add_neg, sub_eq_add_neg]
    exact add_le_add hx.2 (neg_le_neg hy.1)

theorem r_sub_mul (a b c : R) : (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, add_mul, neg_mul, ← sub_eq_add_neg]

theorem r_mul_sub (a b c : R) : a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, mul_add, mul_neg, ← sub_eq_add_neg]

theorem r_add_le_add_right {a b : R} (h : a ≤ b) (c : R) : a + c ≤ b + c := by
  rw [add_comm a c, add_comm b c]
  exact add_le_add_left h c

theorem ratPow_pos {q : Rat} (hq : 0 < q) (n : Nat) : 0 < ratPow q n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) < 1)
  | succ k ih => exact Rat.mul_pos ih hq

theorem r_pow_lt_of_lt_one {r : R} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∀ eps : R, 0 < eps → ∃ N : Nat, ∀ n : Nat, N ≤ n → r ^ n < eps := by
  intro eps heps
  obtain ⟨q, hqr, hq1⟩ := exists_rat_between hr1
  have hq0 : 0 ≤ q := ofRat_le.mp (le_trans hr0 (le_of_lt hqr))
  have hq1' : q < 1 := ofRat_lt.mp hq1
  have hd_pos : 0 < 1 - q := rat_sub_pos_iff.mpr hq1'
  by_cases hqzero : q = 0
  · subst hqzero
    exact False.elim (lt_irrefl 0 (lt_of_le_of_lt hr0 hqr))
  · have hq_pos : 0 < q := rat_lt_of_not_le fun hle => hqzero (Rat.le_antisymm hle hq0)
    let d : Rat := (1 - q) * q⁻¹
    have hd : 0 < d := Rat.mul_pos hd_pos (rat_inv_pos hq_pos)
    have hq1d : q * (1 + d) = 1 := by
      dsimp [d]
      rw [Rat.mul_add, Rat.mul_one, ← Rat.mul_assoc, Rat.mul_comm q (1 - q),
          Rat.mul_assoc (1 - q) q q⁻¹, Rat.mul_inv_cancel q hqzero, Rat.mul_one,
          Rat.add_comm q (1 - q), rat_sub_add_cancel]
    have hpow_mul : ∀ n : Nat, ratPow q n * ratPow (1 + d) n = 1 := fun n => by
      induction n with
      | zero => exact Rat.mul_one 1
      | succ k ih =>
        change ratPow q k * q * (ratPow (1 + d) k * (1 + d)) = 1
        rw [Rat.mul_assoc, ← Rat.mul_assoc q (ratPow (1 + d) k) (1 + d),
            Rat.mul_comm q (ratPow (1 + d) k), Rat.mul_assoc (ratPow (1 + d) k) q (1 + d),
            hq1d, Rat.mul_one, ih]
    have hbern : ∀ n : Nat, 1 + (n : Rat) * d ≤ ratPow (1 + d) n := by
      intro n
      induction n with
      | zero =>
        change 1 + ((0 : Nat) : Rat) * d ≤ 1
        have h0 : ((0 : Nat) : Rat) = 0 := by decide
        rw [h0, Rat.zero_mul, Rat.add_zero]; exact Rat.le_refl
      | succ k ih =>
        have hcast : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by
          rw [Rat.natCast_add]; rfl
        have h1d_nonneg : 0 ≤ 1 + d := by
          have := rat_add_lt_add_of_lt_of_le (by decide : (0 : Rat) < 1) (Rat.le_of_lt hd)
          rw [Rat.add_zero] at this; exact Rat.le_of_lt this
        have hmul := Rat.mul_le_mul_of_nonneg_left ih h1d_nonneg
        rw [Rat.mul_comm (1 + d) (1 + (k : Rat) * d), Rat.mul_comm (1 + d) (ratPow (1 + d) k)] at hmul
        change _ ≤ ratPow (1 + d) k * (1 + d)
        have hexp : (1 + (k : Rat) * d) * (1 + d) =
            (1 + ((k : Rat) + 1) * d) + (k : Rat) * d * d := by
          rw [Rat.add_mul, Rat.mul_add, Rat.mul_add, Rat.one_mul, Rat.mul_one,
              Rat.add_mul, Rat.one_mul, Rat.mul_assoc (k : Rat) d d]
          rw [Rat.add_assoc 1 d _, ← Rat.add_assoc d ((k : Rat) * d) _,
              Rat.add_comm d ((k : Rat) * d),
              ← Rat.add_assoc 1 ((k : Rat) * d + d) _]
        have hkdd : 0 ≤ (k : Rat) * d * d := by
          have hk0 : 0 ≤ (k : Rat) := rat_natCast_le_natCast (Nat.zero_le k)
          have hkd : 0 ≤ (k : Rat) * d := by
            have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hd) hk0
            rwa [Rat.mul_zero] at this
          have := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt hd) hkd
          rwa [Rat.mul_zero] at this
        have hge : 1 + ((k + 1 : Nat) : Rat) * d ≤ (1 + (k : Rat) * d) * (1 + d) := by
          rw [hcast, hexp]
          have hadd : (1 + ((k : Rat) + 1) * d) + 0 ≤ (1 + ((k : Rat) + 1) * d) + (k : Rat) * d * d :=
            Rat.add_le_add_left.mpr hkdd
          rwa [Rat.add_zero] at hadd
        exact Rat.le_trans hge hmul
    obtain ⟨qeps, hqeps0, hqeps⟩ := exists_rat_between heps
    have hqeps_pos : 0 < qeps := ofRat_lt.mp hqeps0
    let M : Nat := (qeps⁻¹ * d⁻¹).abs.num.natAbs + 2
    refine ⟨M, fun n hn => ?_⟩
    have hM_le : qeps⁻¹ * d⁻¹ < (n : Rat) := by
      have h1 := Rat.le_trans (rat_le_abs_self (qeps⁻¹ * d⁻¹)) (rat_le_num_natAbs (qeps⁻¹ * d⁻¹))
      have h2 : (((qeps⁻¹ * d⁻¹).abs.num.natAbs : Nat) : Rat) < (n : Rat) := by
        rw [Rat.lt_iff]; simp; omega
      exact rat_lt_of_le_of_lt h1 h2
    have hnd : qeps⁻¹ < (n : Rat) * d := by
      have h1 := Rat.mul_lt_mul_of_pos_right hM_le hd
      have h2 : (qeps⁻¹ * d⁻¹) * d = qeps⁻¹ := by
        have hd0 : d ≠ 0 := fun h => rat_not_le_of_lt hd (by rw [h]; exact Rat.le_refl)
        rw [Rat.mul_assoc, Rat.mul_comm d⁻¹ d, Rat.mul_inv_cancel d hd0, Rat.mul_one]
      rwa [h2] at h1
    have hpow_gt : qeps⁻¹ < ratPow (1 + d) n := by
      have h1 : 1 + qeps⁻¹ < 1 + (n : Rat) * d := Rat.add_lt_add_left.mpr hnd
      have h2 : qeps⁻¹ < 1 + qeps⁻¹ := by
        have hlt : qeps⁻¹ + 0 < qeps⁻¹ + 1 := Rat.add_lt_add_left.mpr (by decide : (0 : Rat) < 1)
        rwa [Rat.add_zero, Rat.add_comm] at hlt
      exact rat_lt_of_lt_of_le (rat_lt_trans h2 h1) (hbern n)
    have hqn_lt : ratPow q n < qeps := by
      have hmul1 : ratPow q n * qeps⁻¹ < ratPow q n * ratPow (1 + d) n :=
        Rat.mul_lt_mul_of_pos_left hpow_gt (ratPow_pos hq_pos n)
      rw [hpow_mul n] at hmul1
      have hmul2 := Rat.mul_lt_mul_of_pos_right hmul1 hqeps_pos
      have hne_e : qeps ≠ 0 := fun h => rat_not_le_of_lt hqeps_pos (by rw [h]; exact Rat.le_refl)
      rw [Rat.mul_assoc, Rat.mul_comm qeps⁻¹ qeps, Rat.mul_inv_cancel qeps hne_e, Rat.mul_one, Rat.one_mul] at hmul2
      exact hmul2
    have hrn : r ^ n ≤ (ofRat q) ^ n := pow_le_pow_left hr0 (le_of_lt hqr) n
    rw [pow_ofRat] at hrn
    exact lt_trans (lt_of_le_of_lt hrn (ofRat_lt.mpr hqn_lt)) hqeps

theorem geom_finSum_mul {r : R} (N : Nat) :
    (1 - r) * finSum (fun n => r ^ n) N = 1 - r ^ N := by
  induction N with
  | zero =>
    rw [finSum_zero, pow_zero, mul_zero, sub_eq_add_neg, add_neg_cancel]
  | succ k ih =>
    rw [finSum_succ, mul_add, ih, pow_succ]
    -- (1 - r^k) + (1 - r) * r^k = 1 - r^k * r:
    rw [r_sub_mul, one_mul, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
        add_assoc 1 (-r ^ k) (r ^ k + -(r * r ^ k)),
        ← add_assoc (-r ^ k) (r ^ k) (-(r * r ^ k)),
        neg_add_cancel, zero_add, mul_comm r (r ^ k)]

theorem geom_hasSum_one {r : R} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n => (1 - r) * r ^ n) 1 := by
  intro eps heps
  obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one hr0 hr1 eps heps
  refine ⟨N, fun n hn => ?_⟩
  rw [finSum_mul_left, geom_finSum_mul n]
  have heq : (1 - r ^ n) - 1 = -(r ^ n) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, add_comm 1 (-r ^ n), add_assoc, add_neg_cancel, add_zero]
  rw [heq]
  have hneg : abs (-r ^ n) = r ^ n := by
    have h0 := abs_sub_comm 0 (r ^ n)
    have h0x : (0 : R) - r ^ n = -r ^ n := by rw [sub_eq_add_neg, zero_add]
    have hx0 : r ^ n - 0 = r ^ n := by rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
    rw [h0x, hx0] at h0
    rw [h0, abs_of_nonneg (pow_nonneg hr0 n)]
  rw [hneg]
  exact hN n hn

theorem geom_hasSum {c r : R} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    HasSum (fun n => c * (1 - r) * r ^ n) c := by
  have h := hasSum_mul_left (c := c) (geom_hasSum_one hr0 hr1)
  rw [mul_one] at h
  simpa [mul_assoc] using h

-- Exact definitions matching arXiv:2012.00813 Section 4.2:

def boolToR : Bool → R
  | false => 0
  | true => 1

theorem boolToR_nonneg (b : Bool) : 0 ≤ boolToR b := by
  cases b <;> exact ofRat_le.mpr (by decide)

theorem boolToR_le_one (b : Bool) : boolToR b ≤ 1 := by
  cases b <;> exact ofRat_le.mpr (by decide)

def CantorTerm (lam alpha : R) (eps : Nat → Bool) (n : Nat) : R :=
  lam * (1 - alpha) * boolToR (eps n) * alpha ^ n

def CantorSet (lam alpha : R) (x : R) : Prop :=
  ∃ eps : Nat → Bool, HasSum (CantorTerm lam alpha eps) x

def CantorSetRemoved (lam alpha : R) (x : R) : Prop :=
  CantorSet lam (ofRat (2 : Rat)⁻¹ * (1 - alpha)) x

def AchievementSet (lam : Nat → R) (y : R) : Prop :=
  ∃ eps : Nat → Bool, HasSum (fun i => boolToR (eps i) * lam i) y

def CantorSumSet (alpha lam : Nat → R) (y : R) : Prop :=
  ∃ x : Nat → R, (∀ i, CantorSet (lam i) (alpha i) (x i)) ∧ HasSum x y

theorem zero_hasSum : HasSum (fun _ => (0 : R)) 0 := by
  intro eps heps
  refine ⟨0, fun n _ => ?_⟩
  have h0 : ∀ m : Nat, finSum (fun _ => (0 : R)) m = 0 := fun m => by
    induction m with
    | zero => rfl
    | succ k ih => rw [finSum_succ, ih, add_zero]
  rw [h0 n, sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero, abs_of_nonneg (le_refl 0)]
  exact heps

theorem zero_mem_CantorSet (lam alpha : R) : CantorSet lam alpha 0 := by
  refine ⟨fun _ => false, ?_⟩
  have heq : CantorTerm lam alpha (fun _ => false) = (fun _ => 0) := by
    funext n; simp [CantorTerm, boolToR, mul_zero, zero_mul]
  rw [heq]
  exact zero_hasSum

theorem lam_mem_CantorSet {lam alpha : R} (ha0 : 0 ≤ alpha) (ha1 : alpha < 1) :
    CantorSet lam alpha lam := by
  refine ⟨fun _ => true, ?_⟩
  have heq : CantorTerm lam alpha (fun _ => true) =
      (fun n => lam * (1 - alpha) * alpha ^ n) := by
    funext n; simp [CantorTerm, boolToR, mul_one]
  rw [heq]
  exact geom_hasSum ha0 ha1

theorem CantorSet_bounds {lam alpha x : R} (hlam : 0 ≤ lam) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (hx : CantorSet lam alpha x) : 0 ≤ x ∧ x ≤ lam := by
  obtain ⟨eps, heps⟩ := hx
  have hnonneg : ∀ n, 0 ≤ CantorTerm lam alpha eps n := fun n =>
    mul_nonneg (mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
      (boolToR_nonneg (eps n))) (pow_nonneg ha0 n)
  constructor
  · exact hasSum_nonneg hnonneg heps
  · have hle : ∀ n, CantorTerm lam alpha eps n ≤ lam * (1 - alpha) * alpha ^ n := fun n => by
      dsimp [CantorTerm]
      have h1 : 0 ≤ lam * (1 - alpha) := mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1))
      have h2 := mul_le_mul_of_nonneg_left (boolToR_le_one (eps n)) h1
      rw [mul_one] at h2
      exact mul_le_mul_of_nonneg_right h2 (pow_nonneg ha0 n)
    have hsum_top : HasSum (fun n => lam * (1 - alpha) * alpha ^ n) lam := geom_hasSum ha0 ha1
    refine Classical.byContradiction fun hlt => ?_
    have hpos : 0 < x - lam := sub_pos.mpr (not_le.mp hlt)
    let half := ofRat (2 : Rat)⁻¹ * (x - lam)
    have hhalf : 0 < half := mul_pos (ofRat_lt.mpr (rat_inv_pos (by decide : (0 : Rat) < 2))) hpos
    obtain ⟨N1, hN1⟩ := heps half hhalf
    obtain ⟨N2, hN2⟩ := hsum_top half hhalf
    let N := max N1 N2
    have d1 := hN1 N (Nat.le_max_left N1 N2)
    have d2 := hN2 N (Nat.le_max_right N1 N2)
    have hfin := finSum_le_finSum hle N
    have hx_le : x - finSum (CantorTerm lam alpha eps) N < half := by
      have := le_abs_self (x - finSum (CantorTerm lam alpha eps) N)
      rw [abs_sub_comm] at d1
      exact lt_of_le_of_lt this d1
    have htop_le : finSum (fun n => lam * (1 - alpha) * alpha ^ n) N - lam < half :=
      lt_of_le_of_lt (le_abs_self _) d2
    have hsum1 : x - lam < half + half := by
      let S := finSum (CantorTerm lam alpha eps) N
      let T := finSum (fun n => lam * (1 - alpha) * alpha ^ n) N
      have heq : x - lam = (x - S) + (S - T) + (T - lam) := by
        rw [sub_eq_add_neg x lam, sub_eq_add_neg x S, sub_eq_add_neg S T, sub_eq_add_neg T lam,
            add_assoc x (-S) _, ← add_assoc (-S) S (-T), neg_add_cancel, zero_add,
            add_assoc x (-T) _, ← add_assoc (-T) T (-lam), neg_add_cancel, zero_add]
      have hmid : finSum (CantorTerm lam alpha eps) N -
          finSum (fun n => lam * (1 - alpha) * alpha ^ n) N ≤ 0 := by
        rw [sub_eq_add_neg]
        have := add_le_add_left hfin (-finSum (fun n => lam * (1 - alpha) * alpha ^ n) N)
        rw [add_comm (-finSum (fun n => lam * (1 - alpha) * alpha ^ n) N) (finSum (CantorTerm lam alpha eps) N),
            add_comm (-finSum (fun n => lam * (1 - alpha) * alpha ^ n) N) (finSum (fun n => lam * (1 - alpha) * alpha ^ n) N),
            add_neg_cancel] at this
        exact this
      have hlt_left : (x - finSum (CantorTerm lam alpha eps) N) +
          (finSum (CantorTerm lam alpha eps) N - finSum (fun n => lam * (1 - alpha) * alpha ^ n) N) < half + 0 :=
        lt_of_lt_of_le (add_lt_add_right hx_le _) (add_le_add_left hmid half)
      rw [add_zero] at hlt_left
      have hlt_all := lt_of_lt_of_le (add_lt_add_right hlt_left _) (le_of_lt (add_lt_add_left htop_le half))
      rwa [← heq] at hlt_all
    have h2half : half + half = x - lam := by
      dsimp [half]; rw [← add_mul, ofRat_add]
      have h12 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
        have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
          rw [Rat.add_mul, Rat.one_mul]
        rw [h1, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
      rw [h12]; exact one_mul _
    rw [h2half] at hsum1
    exact lt_irrefl _ hsum1

theorem E_subset_CantorSumSet {alpha lam : Nat → R}
    (ha0 : ∀ i, 0 ≤ alpha i) (ha1 : ∀ i, alpha i < 1) :
    ∀ y, AchievementSet lam y → CantorSumSet alpha lam y := by
  intro y ⟨eps, hy⟩
  refine ⟨fun i => boolToR (eps i) * lam i, fun i => ?_, hy⟩
  cases h : eps i
  · simp [boolToR, h, zero_mul]; exact zero_mem_CantorSet (lam i) (alpha i)
  · simp [boolToR, h, one_mul]; exact lam_mem_CantorSet (ha0 i) (ha1 i)

-- Hausdorff outer measure zero at rational exponent s = p / q (0 < p, 0 < q):
def HausdorffZero (A : R → Prop) (p q : Nat) : Prop :=
  ∀ eps delta : R, 0 < eps → 0 < delta →
    ∃ (a b u : Nat → R) (S : R),
      (∀ n, a n ≤ b n ∧ b n - a n ≤ delta) ∧
      (∀ x, A x → ∃ n, a n ≤ x ∧ x ≤ b n) ∧
      (∀ n, 0 ≤ u n ∧ (b n - a n) ^ p ≤ (u n) ^ q) ∧
      HasSum u S ∧ S < eps

def dimH_le (A : R → Prop) (d : R) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → d < (p : R) * ofRat (q : Rat)⁻¹ → HausdorffZero A p q

def dimH_ge (A : R → Prop) (d : R) : Prop :=
  ∀ p q : Nat, 0 < p → 0 < q → (p : R) * ofRat (q : Rat)⁻¹ < d → ¬ HausdorffZero A p q

def dimH_eq (A : R → Prop) (d : R) : Prop :=
  dimH_le A d ∧ dimH_ge A d

def CantorDim (alpha d : R) : Prop :=
  (∀ p q : Nat, 0 < p → 0 < q → d < (p : R) * ofRat (q : Rat)⁻¹ →
    ((2 ^ q : Nat) : R) * alpha ^ p < 1) ∧
  (∀ p q : Nat, 0 < p → 0 < q → (p : R) * ofRat (q : Rat)⁻¹ < d →
    1 < ((2 ^ q : Nat) : R) * alpha ^ p)

theorem dimH_mono_le {A B : R → Prop} {d : R} (hAB : ∀ x, A x → B x) (hB : dimH_le B d) :
    dimH_le A d := by
  intro p q hp hq hd eps delta heps hdelta
  obtain ⟨a, b, u, S, hab, hcov, hu, hS, hSeps⟩ := hB p q hp hq hd eps delta heps hdelta
  exact ⟨a, b, u, S, hab, fun x hx => hcov x (hAB x hx), hu, hS, hSeps⟩

theorem dimH_mono_ge {A B : R → Prop} {d : R} (hAB : ∀ x, A x → B x) (hA : dimH_ge A d) :
    dimH_ge B d := by
  intro p q hp hq hd hBz
  apply hA p q hp hq hd
  intro eps delta heps hdelta
  obtain ⟨a, b, u, S, hab, hcov, hu, hS, hSeps⟩ := hBz eps delta heps hdelta
  exact ⟨a, b, u, S, hab, fun x hx => hcov x (hAB x hx), hu, hS, hSeps⟩

theorem dimH_le_of_le {A : R → Prop} {d1 d2 : R} (h12 : d1 ≤ d2) (h1 : dimH_le A d1) :
    dimH_le A d2 := fun p q hp hq hd2 => h1 p q hp hq (lt_of_le_of_lt h12 hd2)

-- Compactness of {0, 1}^Nat (König's Lemma) for continuous maps φ : (Nat → Bool) → R:
def ExtendsPrefix (w : List Bool) (s : Nat → Bool) : Prop :=
  ∀ (i : Nat) (hi : i < w.length), s i = w[i]

private noncomputable def badBranch (Bad : List Bool → Prop) : Nat → List Bool
  | 0 => []
  | k + 1 =>
    let w := badBranch Bad k
    @ite (List Bool) (Bad (w ++ [false])) (Classical.propDecidable _) (w ++ [false]) (w ++ [true])

private theorem badBranch_len (Bad : List Bool → Prop) (k : Nat) :
    (badBranch Bad k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    dsimp [badBranch]
    split <;> simp [List.length_append, ih]

private theorem badBranch_spec (Bad : List Bool → Prop)
    (h0 : Bad []) (hstep : ∀ w, Bad w → Bad (w ++ [false]) ∨ Bad (w ++ [true])) (k : Nat) :
    Bad (badBranch Bad k) := by
  induction k with
  | zero => exact h0
  | succ k ih =>
    dsimp [badBranch]
    split
    · assumption
    · rename_i hfalse
      rcases hstep (badBranch Bad k) ih with h | h
      · exact False.elim (hfalse h)
      · exact h

private theorem badBranch_prefix (Bad : List Bool → Prop) (k i : Nat) (hi : i < k) :
    (badBranch Bad (k + 1))[i]'(by rw [badBranch_len]; omega) =
    (badBranch Bad k)[i]'(by rw [badBranch_len]; omega) := by
  dsimp [badBranch]
  have hi' : i < (badBranch Bad k).length := by rw [badBranch_len]; exact hi
  split
  · exact List.getElem_append_left hi'
  · exact List.getElem_append_left hi'

private theorem badBranch_extends (Bad : List Bool → Prop) (k : Nat) :
    ExtendsPrefix (badBranch Bad k)
      (fun j => (badBranch Bad (j + 1))[j]'(by rw [badBranch_len]; omega)) := by
  intro i hi
  have hik : i < k := by rw [badBranch_len] at hi; exact hi
  have hagree : ∀ (m : Nat) (hm : i < m),
      (badBranch Bad m)[i]'(by rw [badBranch_len]; exact hm) =
      (badBranch Bad (i + 1))[i]'(by rw [badBranch_len]; exact Nat.lt_succ_self i) := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases him : i < m
      · rw [badBranch_prefix Bad m i him, ih him]
      · have hmi : m = i := by omega
        subst hmi; rfl
  exact (hagree k hik).symm

theorem compact_cantor_space (φ : (Nat → Bool) → R)
    (hcont : ∀ eps : R, 0 < eps → ∃ M : Nat, ∀ s t : Nat → Bool,
      (∀ i, i < M → s i = t i) → abs (φ s - φ t) < eps)
    (a b : Nat → R)
    (hcov : ∀ s : Nat → Bool, ∃ n : Nat, a n < φ s ∧ φ s < b n) :
    ∃ N : Nat, ∀ s : Nat → Bool, ∃ n : Nat, n < N ∧ a n < φ s ∧ φ s < b n := by
  refine Classical.byContradiction fun hnofin => ?_
  let Bad (w : List Bool) : Prop :=
    ∀ N : Nat, ∃ s : Nat → Bool, ExtendsPrefix w s ∧ ∀ n, n < N → ¬ (a n < φ s ∧ φ s < b n)
  have hbad_nil : Bad [] := fun N => by
    have hnot : ¬ (∀ s, ∃ n, n < N ∧ a n < φ s ∧ φ s < b n) := fun h => hnofin ⟨N, h⟩
    exact Classical.byContradiction fun hex => hnot fun s =>
      Classical.byContradiction fun hn => hex ⟨s, fun _ hi => by simp at hi,
        fun n hnN hcovn => hn ⟨n, hnN, hcovn⟩⟩
  have hbad_step : ∀ w : List Bool, Bad w → Bad (w ++ [false]) ∨ Bad (w ++ [true]) := by
    intro w hw
    by_cases h0 : Bad (w ++ [false])
    · exact Or.inl h0
    · refine Or.inr (Classical.byContradiction fun h1 => ?_)
      have ex0 : ∃ N0, ∀ s, ExtendsPrefix (w ++ [false]) s →
          ∃ n, n < N0 ∧ a n < φ s ∧ φ s < b n :=
        Classical.byContradiction fun h => h0 fun N0 => Classical.byContradiction fun hs =>
          h ⟨N0, fun s hes => Classical.byContradiction fun hn => hs ⟨s, hes, fun n hn0 hcovn => hn ⟨n, hn0, hcovn⟩⟩⟩
      have ex1 : ∃ N1, ∀ s, ExtendsPrefix (w ++ [true]) s →
          ∃ n, n < N1 ∧ a n < φ s ∧ φ s < b n :=
        Classical.byContradiction fun h => h1 fun N1 => Classical.byContradiction fun hs =>
          h ⟨N1, fun s hes => Classical.byContradiction fun hn => hs ⟨s, hes, fun n hn1 hcovn => hn ⟨n, hn1, hcovn⟩⟩⟩
      obtain ⟨N0, hN0⟩ := ex0
      obtain ⟨N1, hN1⟩ := ex1
      obtain ⟨s, hes, hbad_s⟩ := hw (max N0 N1)
      have hext : ExtendsPrefix (w ++ [s w.length]) s := by
        intro i hi
        simp at hi
        by_cases hil : i < w.length
        · have : (w ++ [s w.length])[i] = w[i] := List.getElem_append_left hil
          rw [this]; exact hes i hil
        · have hieq : i = w.length := by omega
          subst hieq
          have : (w ++ [s w.length])[w.length] = s w.length := by simp
          rw [this]
      cases hs_val : s w.length
      · rw [hs_val] at hext
        obtain ⟨n, hn0, hcovn⟩ := hN0 s hext
        exact hbad_s n (Nat.lt_of_lt_of_le hn0 (Nat.le_max_left N0 N1)) hcovn
      · rw [hs_val] at hext
        obtain ⟨n, hn1, hcovn⟩ := hN1 s hext
        exact hbad_s n (Nat.lt_of_lt_of_le hn1 (Nat.le_max_right N0 N1)) hcovn
  let slim : Nat → Bool := fun j => (badBranch Bad (j + 1))[j]'(by rw [badBranch_len]; omega)
  obtain ⟨n0, hn0a, hn0b⟩ := hcov slim
  have ha_pos : 0 < φ slim - a n0 := sub_pos.mpr hn0a
  have hb_pos : 0 < b n0 - φ slim := sub_pos.mpr hn0b
  let eps := @ite R (φ slim - a n0 ≤ b n0 - φ slim) (Classical.propDecidable _)
    (φ slim - a n0) (b n0 - φ slim)
  have heps : 0 < eps := by
    dsimp [eps]; split
    · exact ha_pos
    · exact hb_pos
  have heps_a : eps ≤ φ slim - a n0 := by
    dsimp [eps]; split
    · exact le_refl _
    · rename_i h; exact le_of_lt (not_le.mp h)
  have heps_b : eps ≤ b n0 - φ slim := by
    dsimp [eps]; split
    · assumption
    · exact le_refl _
  obtain ⟨M, hM⟩ := hcont eps heps
  obtain ⟨t, ht_ext, ht_bad⟩ := badBranch_spec Bad hbad_nil hbad_step M (n0 + 1)
  have hagree : ∀ i, i < M → t i = slim i := fun i hi => by
    have h1 := ht_ext i (by rw [badBranch_len]; exact hi)
    have h2 := badBranch_extends Bad M i (by rw [badBranch_len]; exact hi)
    exact h1.trans h2.symm
  have hdiff := hM t slim hagree
  have hle_diff := abs_le_iff.mp (le_of_lt hdiff)
  have hta : a n0 < φ t := by
    have h1 : φ slim - eps < φ t := by
      have h_neg : -eps < φ t - φ slim := by
        have := neg_lt_neg (lt_of_le_of_lt (neg_le_abs_self (φ t - φ slim)) hdiff)
        rwa [neg_neg] at this
      have := add_lt_add_left h_neg (φ slim)
      rwa [add_comm (φ slim) (φ t - φ slim), r_one_sub_add_cancel, ← sub_eq_add_neg] at this
    exact lt_of_le_of_lt (by
      rw [sub_eq_add_neg (φ slim) eps]
      have h := add_le_add_left (neg_le_neg heps_a) (φ slim)
      have heq : φ slim + -(φ slim - a n0) = a n0 := by
        rw [sub_eq_add_neg (φ slim) (a n0)]
        have hmul : -(φ slim + -a n0) = -φ slim + a n0 := by
          have h2 : (φ slim + -a n0) + (-φ slim + a n0) = 0 := by
            rw [add_assoc, ← add_assoc (-a n0) (-φ slim) (a n0), add_comm (-a n0) (-φ slim),
                add_assoc (-φ slim) (-a n0) (a n0), neg_add_cancel, add_zero, add_neg_cancel]
          have h3 := congrArg (-(φ slim + -a n0) + ·) h2
          rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
          exact h3.symm
        rw [hmul, ← add_assoc, add_neg_cancel, zero_add]
      rwa [heq] at h) h1
  have htb : φ t < b n0 := by
    have h1 : φ t < φ slim + eps := by
      have h_pos : φ t - φ slim < eps := lt_of_le_of_lt (le_abs_self _) hdiff
      have h3 := add_lt_add_right h_pos (φ slim)
      rwa [r_one_sub_add_cancel, add_comm eps (φ slim)] at h3
    exact lt_of_lt_of_le h1 (by
      have h2 := add_le_add_left heps_b (φ slim)
      have heq : φ slim + (b n0 - φ slim) = b n0 := by
        rw [add_comm, r_one_sub_add_cancel]
      rwa [heq] at h2)
  exact ht_bad n0 (Nat.lt_succ_self n0) ⟨hta, htb⟩

-- Finite binary counting on {0, 1}^M:
noncomputable def binCount : Nat → ((Nat → Bool) → Prop) → Nat
  | 0, P => @ite Nat (P (fun _ => false)) (Classical.propDecidable _) 1 0
  | m + 1, P =>
      binCount m (fun f => P (fun i => if i = m then false else f i)) +
      binCount m (fun f => P (fun i => if i = m then true else f i))

theorem binCount_true (M : Nat) : binCount M (fun _ => True) = 2 ^ M := by
  induction M with
  | zero => simp [binCount]
  | succ m ih =>
    change binCount m (fun _ => True) + binCount m (fun _ => True) = 2 ^ (m + 1)
    rw [ih, Nat.pow_succ, Nat.mul_two]

theorem binCount_mono {M : Nat} {P Q : (Nat → Bool) → Prop} (h : ∀ f, P f → Q f) :
    binCount M P ≤ binCount M Q := by
  induction M generalizing P Q with
  | zero =>
    dsimp [binCount]
    split <;> split
    · exact Nat.le_refl 1
    · rename_i hp hnq; exact False.elim (hnq (h _ hp))
    · exact Nat.zero_le 1
    · exact Nat.le_refl 0
  | succ m ih =>
    dsimp [binCount]
    exact Nat.add_le_add (ih fun f hf => h _ hf) (ih fun f hf => h _ hf)

theorem binCount_or (M : Nat) (P Q : (Nat → Bool) → Prop) :
    binCount M (fun f => P f ∨ Q f) ≤ binCount M P + binCount M Q := by
  induction M generalizing P Q with
  | zero =>
    dsimp [binCount]
    by_cases hp : P (fun _ => false) <;> by_cases hq : Q (fun _ => false)
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
    · simp [hp, hq]
  | succ m ih =>
    dsimp [binCount]
    have h1 := ih (fun f => P (fun i => if i = m then false else f i))
      (fun f => Q (fun i => if i = m then false else f i))
    have h2 := ih (fun f => P (fun i => if i = m then true else f i))
      (fun f => Q (fun i => if i = m then true else f i))
    omega

def finSumNat (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => finSumNat n f + f n

theorem binCount_exists_lt (M N : Nat) (P : Nat → (Nat → Bool) → Prop) :
    binCount M (fun f => ∃ n, n < N ∧ P n f) ≤ finSumNat N (fun n => binCount M (P n)) := by
  induction N with
  | zero =>
    have h0 : binCount M (fun _ => False) = 0 := by
      induction M with
      | zero => simp [binCount]
      | succ m ih => simp only [binCount, ih]
    have hle : binCount M (fun f => ∃ n, n < 0 ∧ P n f) ≤ binCount M (fun _ => False) :=
      binCount_mono fun f ⟨n, hn, _⟩ => Nat.not_lt_zero n hn
    rw [h0] at hle
    exact hle
  | succ n ih =>
    have hle : binCount M (fun f => ∃ k, k < n + 1 ∧ P k f) ≤
        binCount M (fun f => (∃ k, k < n ∧ P k f) ∨ P n f) := by
      apply binCount_mono
      rintro f ⟨k, hk, hkf⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, hkf⟩
      · have : k = n := by omega
        subst this; exact Or.inr hkf
    have hor := binCount_or M (fun f => ∃ k, k < n ∧ P k f) (P n)
    simp only [finSumNat]
    omega

private theorem binCount_false (M : Nat) : binCount M (fun _ => False) = 0 := by
  induction M with
  | zero => simp [binCount]
  | succ m ih => simp only [binCount, ih]

theorem binCount_eq_one_of_agree (M : Nat) (u : Nat → Bool) :
    binCount M (fun f => ∀ i, i < M → f i = u i) = 1 := by
  induction M generalizing u with
  | zero =>
    dsimp [binCount]
    have h : ∀ i, i < 0 → (fun _ : Nat => false) i = u i := fun i hi => False.elim (Nat.not_lt_zero i hi)
    have _ := h
    simp
  | succ m ih =>
    dsimp [binCount]
    cases hu : u m
    · have h0 : binCount m (fun f => ∀ i, i < m + 1 → (if i = m then false else f i) = u i) =
          binCount m (fun f => ∀ i, i < m → f i = u i) := by
        congr 1; funext f; apply propext; constructor
        · intro h i hi; have hfi := h i (Nat.lt_succ_of_lt hi)
          simp [Nat.ne_of_lt hi] at hfi; exact hfi
        · intro h i hi
          by_cases him : i = m
          · subst him; simp [hu]
          · simp [him]; exact h i (by omega)
      have h1 : binCount m (fun f => ∀ i, i < m + 1 → (if i = m then true else f i) = u i) = 0 := by
        have hfalse : ∀ f : Nat → Bool, ¬ (∀ i, i < m + 1 → (if i = m then true else f i) = u i) := fun f h => by
          have hm := h m (Nat.lt_succ_self m)
          simp [hu] at hm
        have heq : (fun f : Nat → Bool => ∀ i, i < m + 1 → (if i = m then true else f i) = u i) =
            (fun _ => False) := by
          funext f; exact propext ⟨fun h => hfalse f h, False.elim⟩
        rw [heq, binCount_false]
      rw [h0, h1, ih u, Nat.add_zero]
    · have h0 : binCount m (fun f => ∀ i, i < m + 1 → (if i = m then false else f i) = u i) = 0 := by
        have hfalse : ∀ f : Nat → Bool, ¬ (∀ i, i < m + 1 → (if i = m then false else f i) = u i) := fun f h => by
          have hm := h m (Nat.lt_succ_self m)
          simp [hu] at hm
        have heq : (fun f : Nat → Bool => ∀ i, i < m + 1 → (if i = m then false else f i) = u i) =
            (fun _ => False) := by
          funext f; exact propext ⟨fun h => hfalse f h, False.elim⟩
        rw [heq, binCount_false]
      have h1 : binCount m (fun f => ∀ i, i < m + 1 → (if i = m then true else f i) = u i) =
          binCount m (fun f => ∀ i, i < m → f i = u i) := by
        congr 1; funext f; apply propext; constructor
        · intro h i hi; have hfi := h i (Nat.lt_succ_of_lt hi)
          simp [Nat.ne_of_lt hi] at hfi; exact hfi
        · intro h i hi
          by_cases him : i = m
          · subst him; simp [hu]
          · simp [him]; exact h i (by omega)
      rw [h0, h1, ih u, Nat.zero_add]

theorem binCount_split {k M : Nat} (hk : k ≤ M) (P : (Nat → Bool) → Prop)
    (Q : (Nat → Bool) → Prop) (hPQ : ∀ f, P f → Q f)
    (hQdep : ∀ f g, (∀ i, i < k → f i = g i) → Q f → Q g) :
    binCount M P ≤ 2 ^ (M - k) * binCount k Q := by
  have hm : ∃ d, M = k + d := ⟨M - k, (Nat.add_sub_of_le hk).symm⟩
  obtain ⟨d, hd⟩ := hm
  subst hd
  clear hk
  rw [Nat.add_sub_cancel_left]
  induction d generalizing P with
  | zero =>
    rw [Nat.pow_zero, Nat.one_mul, Nat.add_zero]
    exact binCount_mono hPQ
  | succ d ih =>
    have hadd : k + (d + 1) = (k + d) + 1 := Nat.add_assoc k d 1
    rw [hadd]
    dsimp [binCount]
    have h1 := ih (fun f => P (fun i => if i = k + d then false else f i)) (fun f hf => by
      have hf' := hPQ _ hf
      refine hQdep _ f (fun i hi => ?_) hf'
      simp [show i ≠ k + d by omega])
    have h2 := ih (fun f => P (fun i => if i = k + d then true else f i)) (fun f hf => by
      have hf' := hPQ _ hf
      refine hQdep _ f (fun i hi => ?_) hf'
      simp [show i ≠ k + d by omega])
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ d) 2, Nat.mul_assoc, Nat.two_mul]
    exact Nat.add_le_add h1 h2

theorem finSum_eq_of_lt {f g : Nat → R} {N : Nat} (h : ∀ i, i < N → f i = g i) :
    finSum f N = finSum g N := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, finSum_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h k (Nat.lt_succ_self k)]

theorem finSum_delete (f : Nat → R) (N n0 : Nat) (hn0 : n0 < N + 1) :
    finSum (fun i => if i < n0 then f i else f (i + 1)) N + f n0 = finSum f (N + 1) := by
  induction N generalizing n0 f with
  | zero =>
    have : n0 = 0 := by omega
    subst this; simp [finSum_zero, finSum_succ, zero_add]
  | succ m ihm =>
    by_cases hn0m : n0 = m + 1
    · subst hn0m
      have heq : finSum (fun i => if i < m + 1 then f i else f (i + 1)) (m + 1) =
          finSum f (m + 1) :=
        finSum_eq_of_lt (fun i hi => by simp [hi])
      rw [heq]
      symm; exact finSum_succ (f := f) (n := m + 1)
    · have hlt : n0 < m + 1 := by omega
      rw [finSum_succ]
      have hnot : ¬ (m < n0) := by omega
      simp only [hnot, ite_false]
      have hid := ihm f n0 hlt
      rw [add_assoc, add_comm (f (m + 1)) (f n0), ← add_assoc, hid]
      symm; exact finSum_succ (f := f) (n := m + 1)

-- Finite interval cover length lower bound:
theorem finite_cover_interval_length (N : Nat) (L U : R) (a b : Nat → R)
    (hab : ∀ n, a n ≤ b n)
    (hcov : ∀ x : R, L ≤ x → x ≤ U → ∃ n, n < N ∧ a n < x ∧ x < b n) :
    U - L ≤ finSum (fun n => b n - a n) N := by
  induction N generalizing U a b with
  | zero =>
    by_cases hLU : L ≤ U
    · obtain ⟨n, hn, _⟩ := hcov L (le_refl L) hLU
      exact False.elim (Nat.not_lt_zero n hn)
    · rw [finSum_zero]
      have hUL : U < L := not_le.mp hLU
      exact le_of_lt (by
        have := add_lt_add_right hUL (-L)
        rwa [add_neg_cancel, ← sub_eq_add_neg] at this)
  | succ N ih =>
    by_cases hLU : L ≤ U
    · obtain ⟨n0, hn0, ha0, hb0⟩ := hcov U hLU (le_refl U)
      let a' : Nat → R := fun i => if i < n0 then a i else a (i + 1)
      let b' : Nat → R := fun i => if i < n0 then b i else b (i + 1)
      have hab' : ∀ i, a' i ≤ b' i := fun i => by
        dsimp [a', b']; split <;> exact hab _
      have hcov' : ∀ x, L ≤ x → x ≤ a n0 → ∃ i, i < N ∧ a' i < x ∧ x < b' i := fun x hLx hxa => by
        have hxU : x ≤ U := le_trans hxa (le_of_lt ha0)
        obtain ⟨k, hkN, hka, hkb⟩ := hcov x hLx hxU
        have hkne : k ≠ n0 := fun heq => by
          subst heq
          exact lt_irrefl x (lt_of_le_of_lt hxa hka)
        by_cases hkl : k < n0
        · refine ⟨k, by omega, ?_, ?_⟩ <;> simp [a', b', hkl, hka, hkb]
        · refine ⟨k - 1, by omega, ?_, ?_⟩
          · have hnot : ¬ (k - 1 < n0) := by omega
            have heq : k - 1 + 1 = k := by omega
            dsimp [a']; simp [hnot, heq, hka]
          · have hnot : ¬ (k - 1 < n0) := by omega
            have heq : k - 1 + 1 = k := by omega
            dsimp [b']; simp [hnot, heq, hkb]
      have hrec := ih (a n0) a' b' hab' hcov'
      have hsum_eq : finSum (fun i => b' i - a' i) N + (b n0 - a n0) =
          finSum (fun n => b n - a n) (N + 1) := by
        have hfn : (fun i => b' i - a' i) =
            (fun i => if i < n0 then (b i - a i) else (b (i + 1) - a (i + 1))) := by
          funext i; dsimp [a', b']; split <;> rfl
        rw [hfn]
        exact finSum_delete (fun n => b n - a n) N n0 hn0
      have hstep : U - a n0 ≤ b n0 - a n0 := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add_left (le_of_lt hb0) (-a n0) |> fun h => by
          rwa [add_comm (-a n0) U, add_comm (-a n0) (b n0)] at h
      have hcomb := add_le_add hrec hstep
      have heq_UL : (a n0 - L) + (U - a n0) = U - L := by
        rw [add_comm, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            add_assoc, ← add_assoc (-a n0) (a n0) (-L), neg_add_cancel, zero_add]
      rw [heq_UL, hsum_eq] at hcomb
      exact hcomb
    · have hUL : U < L := not_le.mp hLU
      have hle0 : U - L ≤ 0 := le_of_lt (by
        have := add_lt_add_right hUL (-L)
        rwa [add_neg_cancel, ← sub_eq_add_neg] at this)
      exact le_trans hle0 (finSum_nonneg (fun n => sub_nonneg.mpr (hab n)) (N + 1))

end CantorAndHausdorff

section CoreHausdorff

open R

theorem r_pow_mul (a b : R) (n : Nat) : (a * b) ^ n = a ^ n * b ^ n := by
  induction n with
  | zero => simp [pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, pow_succ, pow_succ, ih]
    rw [mul_assoc, ← mul_assoc (b ^ k) a b, mul_comm (b ^ k) a, mul_assoc a (b ^ k) b,
        ← mul_assoc (a ^ k) a (b ^ k * b)]

theorem r_one_pow (n : Nat) : (1 : R) ^ n = 1 := by
  induction n with
  | zero => exact pow_zero 1
  | succ k ih => rw [pow_succ, ih, one_mul]

theorem r_zero_pow_succ (n : Nat) : (0 : R) ^ (n + 1) = 0 := by
  rw [pow_succ, mul_zero]

theorem r_mul_lt_mul_of_pos_right {a b c : R} (hab : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [mul_comm a c, mul_comm b c]
  exact mul_lt_mul_of_pos_left hab hc

theorem r_add_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have := add_le_add ha hb
  rwa [add_zero] at this

theorem r_zero_le_one : (0 : R) ≤ 1 := ofRat_le.mpr (by decide : (0 : Rat) ≤ 1)

theorem r_zero_lt_one : (0 : R) < 1 := ofRat_lt.mpr (by decide : (0 : Rat) < 1)

theorem r_half_pos : (0 : R) < ofRat ((2 : Rat)⁻¹) :=
  ofRat_lt.mpr (rat_inv_pos (by decide : (0 : Rat) < 2))

theorem r_half_nonneg : (0 : R) ≤ ofRat ((2 : Rat)⁻¹) := le_of_lt r_half_pos

theorem rat_half_lt_one : (2 : Rat)⁻¹ < 1 := by
  have h : (2 : Rat)⁻¹ < (2 : Rat)⁻¹ + (2 : Rat)⁻¹ := by
    have hp := rat_inv_pos (by decide : (0 : Rat) < 2)
    have hadd : (2 : Rat)⁻¹ + 0 < (2 : Rat)⁻¹ + (2 : Rat)⁻¹ := Rat.add_lt_add_left.mpr hp
    rwa [Rat.add_zero] at hadd
  have h1 : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
    have : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
      rw [Rat.add_mul, Rat.one_mul]
    rw [this, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
  rwa [h1] at h

theorem r_half_lt_one : ofRat ((2 : Rat)⁻¹) < 1 := ofRat_lt.mpr rat_half_lt_one

theorem r_pow_lt_pow_left {a b : R} (ha : 0 ≤ a) (hab : a < b) :
    ∀ {n : Nat}, 0 < n → a ^ n < b ^ n := by
  intro n hn
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simpa [pow_succ, pow_zero, one_mul] using hab
    · have hkpos : 0 < k := Nat.pos_of_ne_zero hk
      have ihk := ih hkpos
      have hb : 0 < b := lt_of_le_of_lt ha hab
      rw [pow_succ, pow_succ]
      have h1 : a ^ k * a ≤ a ^ k * b := mul_le_mul_of_nonneg_left (le_of_lt hab) (pow_nonneg ha k)
      have h2 : a ^ k * b < b ^ k * b := r_mul_lt_mul_of_pos_right ihk hb
      exact lt_of_le_of_lt h1 h2

theorem r_pow_le_of_pow_le {a b : R} (_ha : 0 ≤ a) (hb : 0 ≤ b) {q : Nat} (hq : 0 < q)
    (hpow : a ^ q ≤ b ^ q) : a ≤ b := by
  refine Classical.byContradiction fun hlt => ?_
  have hba : b < a := not_le.mp hlt
  exact not_le.mpr (r_pow_lt_pow_left hb hba hq) hpow

theorem r_pow_anti {r : R} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    r ^ n ≤ r ^ m := by
  induction hmn with
  | refl => exact le_refl _
  | @step k _ ih =>
    rw [pow_succ]
    have hmul := mul_le_mul_of_nonneg_left hr1 (pow_nonneg hr0 k)
    rw [mul_one] at hmul
    exact le_trans hmul ih

theorem r_pow_le_self_of_one_le {r : R} (hr : 1 ≤ r) {n : Nat} (hn : 0 < n) : r ≤ r ^ n := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; rw [pow_succ, pow_zero, one_mul]; exact le_refl r
    · have ihk := ih (Nat.pos_of_ne_zero hk)
      rw [pow_succ]
      have hr0 : 0 ≤ r := le_trans (ofRat_le.mpr (by decide : (0 : Rat) ≤ 1)) hr
      have h1 : r ≤ r * r := by
        have := mul_le_mul_of_nonneg_left hr hr0
        rwa [mul_one] at this
      exact le_trans h1 (mul_le_mul_of_nonneg_right ihk hr0)

theorem r_natCast_mul (m n : Nat) : ((m * n : Nat) : R) = (m : R) * (n : R) := by
  change ofRat ((m * n : Nat) : Rat) = ofRat (m : Rat) * ofRat (n : Rat)
  rw [Rat.natCast_mul, ofRat_mul]

theorem r_natCast_add (m n : Nat) : ((m + n : Nat) : R) = (m : R) + (n : R) := by
  change ofRat ((m + n : Nat) : Rat) = ofRat (m : Rat) + ofRat (n : Rat)
  rw [Rat.natCast_add, ofRat_add]

theorem r_natCast_pow (m k : Nat) : ((m ^ k : Nat) : R) = (m : R) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.pow_succ, r_natCast_mul, pow_succ, ih]

theorem r_natCast_nonneg (m : Nat) : (0 : R) ≤ (m : R) :=
  ofRat_le.mpr (rat_natCast_le_natCast (Nat.zero_le m))

theorem r_natCast_pos {m : Nat} (hm : 0 < m) : (0 : R) < (m : R) :=
  ofRat_lt.mpr (rat_natCast_pos hm)

theorem r_inv_pow2_eq (k : Nat) :
    ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) = (ofRat ((2 : Rat)⁻¹)) ^ k := by
  have h1 : (1 : Rat) / ((2 ^ k : Nat) : Rat) = ratPow ((2 : Rat)⁻¹) k := by
    induction k with
    | zero =>
      change (1 : Rat) / (1 : Rat) = 1
      rw [Rat.div_def, Rat.one_mul]
      exact rat_inv_unique (by decide) (Rat.mul_one 1)
    | succ k ih =>
      rw [Nat.pow_succ, Rat.natCast_mul]
      change (1 : Rat) / (((2 ^ k : Nat) : Rat) * (2 : Rat)) = ratPow (2 : Rat)⁻¹ k * (2 : Rat)⁻¹
      rw [← ih, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have hne1 : ((2 ^ k : Nat) : Rat) ≠ 0 := by
        have hpos : (0 : Rat) < ((2 ^ k : Nat) : Rat) := rat_natCast_pos (Nat.pow_pos (by omega))
        exact fun h => rat_not_le_of_lt hpos (by rw [h]; exact Rat.le_refl)
      have hne2 : (2 : Rat) ≠ 0 := by decide
      have hne12 : ((2 ^ k : Nat) : Rat) * (2 : Rat) ≠ 0 := fun h => by
        have hpos := Rat.mul_pos (rat_natCast_pos (Nat.pow_pos (by omega) : 0 < 2 ^ k)) (by decide : (0 : Rat) < 2)
        exact rat_not_le_of_lt hpos (by rw [h]; exact Rat.le_refl)
      apply rat_inv_unique hne12
      rw [Rat.mul_assoc ((2 ^ k : Nat) : Rat) 2 _,
          ← Rat.mul_assoc 2 (((2 ^ k : Nat) : Rat)⁻¹) (2 : Rat)⁻¹,
          Rat.mul_comm 2 (((2 ^ k : Nat) : Rat)⁻¹),
          Rat.mul_assoc (((2 ^ k : Nat) : Rat)⁻¹) 2 (2 : Rat)⁻¹,
          Rat.mul_inv_cancel 2 hne2, Rat.mul_one,
          Rat.mul_inv_cancel _ hne1]
  rw [h1, pow_ofRat]

theorem r_two_mul_half_inv : (2 : R) * ofRat ((2 : Rat)⁻¹) = 1 := by
  change ofRat (2 : Rat) * ofRat (2 : Rat)⁻¹ = ofRat 1
  rw [ofRat_mul, Rat.mul_inv_cancel 2 (by decide)]

theorem hasSum_unique {f : Nat → R} {L1 L2 : R} (h1 : HasSum f L1) (h2 : HasSum f L2) : L1 = L2 :=
  tendsto_unique h1 h2

theorem finSum_shift (f : Nat → R) (K n : Nat) :
    finSum (fun k => f (K + k)) n = finSum f (K + n) - finSum f K := by
  induction n with
  | zero =>
    rw [finSum_zero, Nat.add_zero, sub_eq_add_neg, add_neg_cancel]
  | succ k ih =>
    rw [finSum_succ, ih, Nat.add_succ, finSum_succ]
    rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-finSum f K) (f (K + k)), ← add_assoc]

theorem hasSum_shift {f : Nat → R} {L : R} (hL : HasSum f L) (K : Nat) :
    HasSum (fun k => f (K + k)) (L - finSum f K) := by
  intro eps heps
  obtain ⟨N, hN⟩ := hL eps heps
  refine ⟨N, fun n hn => ?_⟩
  rw [finSum_shift]
  have heq : (finSum f (K + n) - finSum f K) - (L - finSum f K) = finSum f (K + n) - L :=
    r_sub_sub_eq _ _ _
  rw [heq]
  exact hN (K + n) (Nat.le_trans hn (Nat.le_add_left n K))

theorem finSum_le_hasSum {f : Nat → R} {L : R} (hf : ∀ i, 0 ≤ f i) (hL : HasSum f L) (K : Nat) :
    finSum f K ≤ L := by
  have hshift := hasSum_shift hL K
  have hnonneg : 0 ≤ L - finSum f K := hasSum_nonneg (fun k => hf (K + k)) hshift
  exact sub_nonneg.mp hnonneg

theorem hasSum_le {f g : Nat → R} {Lf Lg : R} (hfg : ∀ i, f i ≤ g i)
    (hf : HasSum f Lf) (hg : HasSum g Lg) : Lf ≤ Lg := by
  have hneg : HasSum (fun i => (-1 : R) * f i) (-Lf) := by
    have h := hasSum_mul_left (c := (-1 : R)) hf
    rwa [show (-1 : R) * Lf = -Lf by rw [show (-1 : R) = -(1 : R) from rfl, neg_mul, one_mul]] at h
  have hdiff := hasSum_add hg hneg
  have hnonneg : ∀ i, 0 ≤ g i + (-1 : R) * f i := fun i => by
    rw [show (-1 : R) = -(1 : R) from rfl, neg_mul, one_mul, ← sub_eq_add_neg]
    exact sub_nonneg.mpr (hfg i)
  have h0 := hasSum_nonneg hnonneg hdiff
  rw [← sub_eq_add_neg] at h0
  exact sub_nonneg.mp h0

theorem hasSum_eq_of_zero_tail {f : Nat → R} (K : Nat) (hf : ∀ i, K ≤ i → f i = 0) :
    HasSum f (finSum f K) := by
  intro eps heps
  refine ⟨K, fun n hn => ?_⟩
  have heq : finSum f n = finSum f K := by
    induction n with
    | zero =>
      have : K = 0 := Nat.le_zero.mp hn
      subst this; rfl
    | succ m ih =>
      by_cases hm : K ≤ m
      · rw [finSum_succ, hf m hm, add_zero, ih hm]
      · have hmk : m + 1 = K := by omega
        subst hmk; rfl
  rw [heq, sub_eq_add_neg, add_neg_cancel, abs_of_nonneg (le_refl 0)]
  exact heps

theorem hasSum_inv_pow2 (K : Nat) :
    HasSum (fun j => ofRat ((1 : Rat) / ((2 ^ (K + 1 + j) : Nat) : Rat)))
      (ofRat ((1 : Rat) / ((2 ^ K : Nat) : Rat))) := by
  have heq : (fun j => ofRat ((1 : Rat) / ((2 ^ (K + 1 + j) : Nat) : Rat))) =
      (fun j => ofRat ((1 : Rat) / ((2 ^ K : Nat) : Rat)) *
        (1 - ofRat ((2 : Rat)⁻¹)) * (ofRat ((2 : Rat)⁻¹)) ^ j) := by
    funext j
    have h12 : 1 - ofRat ((2 : Rat)⁻¹) = ofRat ((2 : Rat)⁻¹) := by
      have hsum : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
        have : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
          rw [Rat.add_mul, Rat.one_mul]
        rw [this, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
      have h1R : (1 : R) = ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹ := by
        change ofRat 1 = ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹
        rw [ofRat_add, hsum]
      rw [h1R, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
    rw [r_inv_pow2_eq (K + 1 + j), r_inv_pow2_eq K, h12]
    rw [show K + 1 + j = (K + 1) + j from rfl, pow_add, pow_succ, mul_assoc]
  rw [heq]
  exact geom_hasSum r_half_nonneg r_half_lt_one

-- Interval widening without roots: (l + t)^p ≤ l^p + t * ((p : R) + 1) * (l + 1)^p for 0 ≤ t ≤ 1
theorem pow_add_le_lin {l t : R} (hl : 0 ≤ l) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p : Nat) :
    (l + t) ^ p ≤ l ^ p + t * ((p : R) + 1) * (l + 1) ^ p := by
  induction p with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero, mul_one]
    have h0 : 0 ≤ t * (((0 : Nat) : R) + 1) :=
      mul_nonneg ht0 (r_add_nonneg (r_natCast_nonneg 0) r_zero_le_one)
    have := add_le_add_left h0 1
    rwa [add_zero] at this
  | succ k ih =>
    have hlt0 : 0 ≤ l + t := r_add_nonneg hl ht0
    have hl1_pos : 0 ≤ l + 1 := r_add_nonneg hl r_zero_le_one
    have hlt_le : l + t ≤ l + 1 := add_le_add_left ht1 l
    have hmul : (l + t) ^ (k + 1) ≤ (l ^ k + t * ((k : R) + 1) * (l + 1) ^ k) * (l + t) := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right ih hlt0
    rw [add_mul] at hmul
    have h1 : l ^ k * (l + t) ≤ l ^ (k + 1) + t * (l + 1) ^ (k + 1) := by
      rw [mul_add, pow_succ l k]
      have hl_pow : l ^ k ≤ (l + 1) ^ k := pow_le_pow_left hl (by
        have := add_le_add_left r_zero_le_one l
        rwa [add_zero] at this) k
      have h1_le : (l + 1) ^ k ≤ (l + 1) ^ (k + 1) := by
        rw [pow_succ]
        have := mul_le_mul_of_nonneg_left (by
          have := add_le_add_left hl 1
          rwa [add_zero, add_comm] at this) (pow_nonneg hl1_pos k)
        rwa [mul_one] at this
      have hlt_term : l ^ k * t ≤ t * (l + 1) ^ (k + 1) := by
        rw [mul_comm (l ^ k) t]
        exact mul_le_mul_of_nonneg_left (le_trans hl_pow h1_le) ht0
      exact add_le_add_left hlt_term (l ^ (k + 1))
    have h2 : t * ((k : R) + 1) * (l + 1) ^ k * (l + t) ≤ t * ((k : R) + 1) * (l + 1) ^ (k + 1) := by
      have hc : 0 ≤ t * ((k : R) + 1) * (l + 1) ^ k :=
        mul_nonneg (mul_nonneg ht0 (r_add_nonneg (r_natCast_nonneg k) r_zero_le_one))
          (pow_nonneg hl1_pos k)
      have := mul_le_mul_of_nonneg_left hlt_le hc
      rwa [mul_assoc (t * ((k : R) + 1)) ((l + 1) ^ k) (l + 1), ← pow_succ (l + 1) k] at this
    have hcomb := le_trans hmul (add_le_add h1 h2)
    have hrhs : l ^ (k + 1) + t * (l + 1) ^ (k + 1) + t * ((k : R) + 1) * (l + 1) ^ (k + 1) =
        l ^ (k + 1) + t * (((k + 1 : Nat) : R) + 1) * (l + 1) ^ (k + 1) := by
      have hcast : ((k + 1 : Nat) : R) = (k : R) + 1 := r_natCast_add k 1
      rw [hcast, add_assoc]
      apply congrArg (l ^ (k + 1) + ·)
      have hA : t * (l + 1) ^ (k + 1) = (t * 1) * (l + 1) ^ (k + 1) := by rw [mul_one]
      have hB : t * ((k : R) + 1) * (l + 1) ^ (k + 1) =
          (t * ((k : R) + 1)) * (l + 1) ^ (k + 1) := rfl
      rw [hA, hB, ← add_mul, ← mul_add t 1 ((k : R) + 1), add_comm 1 ((k : R) + 1)]
    rwa [hrhs] at hcomb

theorem widen_interval_power (p : Nat) {l B d : R} (hl : 0 ≤ l) (hB : l ^ p < B) (hd : 0 < d) :
    ∃ delta : R, 0 < delta ∧ 2 * delta ≤ d ∧ (l + 2 * delta) ^ p ≤ B := by
  have hl1_pos : 0 < (l + 1) ^ p := pow_pos (lt_of_lt_of_le (ofRat_lt.mpr (by decide : (0 : Rat) < 1))
    (by have := add_le_add_left hl 1; rwa [add_zero, add_comm] at this)) p
  have hp1_pos : 0 < (p : R) + 1 :=
    lt_of_lt_of_le (ofRat_lt.mpr (by decide : (0 : Rat) < 1))
      (by have := add_le_add_left (r_natCast_nonneg p) 1; rwa [add_zero, add_comm] at this)
  let M := ((p : R) + 1) * (l + 1) ^ p
  have hM : 0 < M := mul_pos hp1_pos hl1_pos
  obtain ⟨MN, hMN⟩ := archimedean M
  have hgap : 0 < B - l ^ p := sub_pos.mpr hB
  obtain ⟨qg, hqg0, hqg_lt⟩ := exists_rat_between hgap
  obtain ⟨qd, hqd0, hqd_lt⟩ := exists_rat_between hd
  let t1 : Rat := qg * ((MN + 1 : Nat) : Rat)⁻¹
  let t2 : Rat := if t1 ≤ qd then t1 else qd
  let t3 : Rat := if t2 ≤ 1 then t2 else 1
  have ht1_pos : 0 < t1 := Rat.mul_pos (ofRat_lt.mp hqg0) (rat_inv_pos (rat_natCast_pos (by omega)))
  have ht2_pos : 0 < t2 := by
    dsimp [t2]; split
    · exact ht1_pos
    · exact ofRat_lt.mp hqd0
  have ht3_pos : 0 < t3 := by
    dsimp [t3]; split
    · exact ht2_pos
    · decide
  have ht3_le_one : t3 ≤ 1 := by
    dsimp [t3]; split
    · assumption
    · exact Rat.le_refl
  have ht3_le_qd : t3 ≤ qd := by
    have h23 : t3 ≤ t2 := by
      dsimp [t3]; split
      · exact Rat.le_refl
      · rename_i hnot; exact Rat.le_of_lt (rat_lt_of_not_le hnot)
    have h12 : t2 ≤ qd := by
      dsimp [t2]; split
      · assumption
      · exact Rat.le_refl
    exact Rat.le_trans h23 h12
  have ht3_le_t1 : t3 ≤ t1 := by
    have h23 : t3 ≤ t2 := by
      dsimp [t3]; split
      · exact Rat.le_refl
      · rename_i hnot; exact Rat.le_of_lt (rat_lt_of_not_le hnot)
    have h12 : t2 ≤ t1 := by
      dsimp [t2]; split
      · exact Rat.le_refl
      · rename_i hnot; exact Rat.le_of_lt (rat_lt_of_not_le hnot)
    exact Rat.le_trans h23 h12
  let delta : R := ofRat ((2 : Rat)⁻¹ * t3)
  have h2delta : 2 * delta = ofRat t3 := by
    dsimp [delta]
    change ofRat (2 : Rat) * ofRat ((2 : Rat)⁻¹ * t3) = ofRat t3
    rw [← ofRat_mul, ← mul_assoc, ofRat_mul, Rat.mul_inv_cancel 2 (by decide)]
    change ofRat 1 * ofRat t3 = ofRat t3
    rw [show ofRat 1 = (1 : R) from rfl, one_mul]
  refine ⟨delta, ofRat_lt.mpr (Rat.mul_pos (rat_inv_pos (by decide)) ht3_pos), ?_, ?_⟩
  · rw [h2delta]
    exact le_trans (ofRat_le.mpr ht3_le_qd) (le_of_lt hqd_lt)
  · rw [h2delta]
    have hlin := pow_add_le_lin hl (ofRat_le.mpr (Rat.le_of_lt ht3_pos)) (ofRat_le.mpr ht3_le_one) p
    have htM : ofRat t3 * M ≤ B - l ^ p := by
      have hM_le : M ≤ ((MN + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hMN (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have h1 : ofRat t3 * M ≤ ofRat t1 * ((MN + 1 : Nat) : R) :=
        le_trans (mul_le_mul_of_nonneg_right (ofRat_le.mpr ht3_le_t1) (le_of_lt hM))
          (mul_le_mul_of_nonneg_left hM_le (ofRat_le.mpr (Rat.le_of_lt ht1_pos)))
      have h2 : ofRat t1 * ((MN + 1 : Nat) : R) = ofRat qg := by
        dsimp [t1]
        change ofRat (qg * ((MN + 1 : Nat) : Rat)⁻¹) * ofRat ((MN + 1 : Nat) : Rat) = ofRat qg
        rw [← ofRat_mul, mul_assoc, ofRat_mul,
            Rat.mul_comm ((MN + 1 : Nat) : Rat)⁻¹ ((MN + 1 : Nat) : Rat),
            Rat.mul_inv_cancel _ (fun h =>
              rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < MN + 1)) (by rw [h]; exact Rat.le_refl))]
        change ofRat qg * ofRat 1 = ofRat qg
        rw [show ofRat 1 = (1 : R) from rfl, mul_one]
      rw [h2] at h1
      exact le_trans h1 (le_of_lt hqg_lt)
    have hsum := add_le_add_left htM (l ^ p)
    have heq : l ^ p + (B - l ^ p) = B := by rw [add_comm, r_one_sub_add_cancel]
    rw [heq] at hsum
    dsimp [M] at hsum
    rw [← mul_assoc (ofRat t3) ((p : R) + 1) ((l + 1) ^ p)] at hsum
    exact le_trans hlin hsum

theorem HausdorffZero_to_finite_open_cover {A : R → Prop} {p q : Nat} (_hp : 0 < p) (hq : 0 < q)
    (hz : HausdorffZero A p q)
    (φ : (Nat → Bool) → R)
    (hcont : ∀ eps : R, 0 < eps → ∃ M : Nat, ∀ s t : Nat → Bool,
      (∀ i, i < M → s i = t i) → abs (φ s - φ t) < eps)
    (hmem : ∀ s, A (φ s))
    {eps delta dmax : R} (heps : 0 < eps) (hdelta : 0 < delta) (hdmax : 0 < dmax) :
    ∃ (N : Nat) (a' b' v : Nat → R),
      (∀ n, n < N → a' n < b' n ∧ b' n - a' n ≤ delta + dmax) ∧
      (∀ s, ∃ n, n < N ∧ a' n < φ s ∧ φ s < b' n) ∧
      (∀ n, n < N → 0 < v n ∧ (b' n - a' n) ^ p ≤ (v n) ^ q) ∧
      finSum v N < eps := by
  have h12_pos : 0 < ofRat (2 : Rat)⁻¹ := ofRat_lt.mpr (rat_inv_pos (by decide))
  obtain ⟨a, b, u, S, hab, hcov, hu, hSu, hSeps⟩ := hz (ofRat (2 : Rat)⁻¹ * eps) delta
    (mul_pos h12_pos heps) hdelta
  have hS0 : 0 ≤ S := hasSum_nonneg (fun n => (hu n).1) hSu
  let eta : R := ofRat (2 : Rat)⁻¹ * eps
  have heta : 0 < eta := mul_pos h12_pos heps
  let w : Nat → R := fun n => eta * (1 - ofRat (2 : Rat)⁻¹) * (ofRat (2 : Rat)⁻¹) ^ n
  have hw_pos : ∀ n, 0 < w n := fun n => by
    dsimp [w]
    have h12 : (0 : R) < 1 - ofRat (2 : Rat)⁻¹ := sub_pos.mpr r_half_lt_one
    exact mul_pos (mul_pos heta h12) (pow_pos h12_pos n)
  have hSw : HasSum w eta := geom_hasSum r_half_nonneg r_half_lt_one
  let v : Nat → R := fun n => u n + w n
  have hSv : HasSum v (S + eta) := hasSum_add hSu hSw
  have hSeps_all : S + eta < eps := by
    have h1 := add_lt_add_right hSeps eta
    have h2 : ofRat (2 : Rat)⁻¹ * eps + eta = eps := by
      dsimp [eta]; rw [← add_mul, ofRat_add]
      have : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
        have hsum : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
          rw [Rat.add_mul, Rat.one_mul]
        rw [hsum, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
      rw [this]
      change ofRat 1 * eps = eps
      rw [show ofRat 1 = (1 : R) from rfl, one_mul]
    rwa [h2] at h1
  have hv_pos' : ∀ n, 0 < v n := fun n => by
    have h1 : 0 + w n ≤ u n + w n := r_add_le_add_right (hu n).1 (w n)
    rw [zero_add] at h1
    exact lt_of_lt_of_le (hw_pos n) h1
  have hgap : ∀ n : Nat, ∃ del : R, 0 < del ∧ 2 * del ≤ dmax ∧
      (b n - a n + 2 * del) ^ p ≤ (v n) ^ q := fun n => by
    have huv : u n < v n := by
      have := add_lt_add_left (hw_pos n) (u n)
      rwa [add_zero] at this
    have hp_lt : (b n - a n) ^ p < (v n) ^ q :=
      lt_of_le_of_lt (hu n).2 (r_pow_lt_pow_left (hu n).1 huv hq)
    exact widen_interval_power p (sub_nonneg.mpr (hab n).1) hp_lt hdmax
  let del : Nat → R := fun n => Classical.choose (hgap n)
  have hdel : ∀ n, 0 < del n ∧ 2 * del n ≤ dmax ∧
      (b n - a n + 2 * del n) ^ p ≤ (v n) ^ q := fun n => Classical.choose_spec (hgap n)
  let a' : Nat → R := fun n => a n - del n
  let b' : Nat → R := fun n => b n + del n
  have hlen : ∀ n, b' n - a' n = b n - a n + 2 * del n := fun n => by
    dsimp [a', b']
    rw [sub_eq_add_neg (b n + del n) (a n - del n), sub_eq_add_neg (a n) (del n)]
    have hneg : -(a n + -del n) = -a n + del n := by
      have h1 : (a n + -del n) + (-a n + del n) = 0 := by
        rw [add_assoc, ← add_assoc (-del n) (-a n) (del n), add_comm (-del n) (-a n),
            add_assoc (-a n) (-del n) (del n), neg_add_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(a n + -del n) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2.symm
    rw [hneg]
    have h2d : 2 * del n = del n + del n := by
      have : (2 : R) = 1 + 1 := by
        change ofRat (2 : Rat) = ofRat 1 + ofRat 1; rw [ofRat_add, rat_one_add_one]
      rw [this, add_mul, one_mul]
    rw [h2d, sub_eq_add_neg (b n) (a n)]
    rw [add_assoc (b n) (del n) (-a n + del n), ← add_assoc (del n) (-a n) (del n),
        add_comm (del n) (-a n), add_assoc (-a n) (del n) (del n), ← add_assoc (b n) (-a n) _]
  have hcov_open : ∀ s : Nat → Bool, ∃ n, a' n < φ s ∧ φ s < b' n := fun s => by
    obtain ⟨n, hna, hnb⟩ := hcov (φ s) (hmem s)
    refine ⟨n, ?_, ?_⟩
    · have h1 := sub_pos.mpr (hdel n).1
      have hlt : a n - del n < a n := by
        have := add_lt_add_left (neg_lt_neg (hdel n).1 |> fun h => by
          simpa [show -(0 : R) = 0 from ofRat_neg 0] using h) (a n)
        rwa [add_zero, ← sub_eq_add_neg] at this
      exact lt_of_lt_of_le hlt hna
    · have hlt : b n < b n + del n := by
        have := add_lt_add_left (hdel n).1 (b n)
        rwa [add_zero] at this
      exact lt_of_le_of_lt hnb hlt
  obtain ⟨N, hN⟩ := compact_cantor_space φ hcont a' b' hcov_open
  refine ⟨N, a', b', v, fun n hn => ?_, hN, fun n hn => ?_, ?_⟩
  · constructor
    · have h1 : a n - del n < b n + del n := by
        have hlt1 : a n - del n < a n := by
          have := add_lt_add_left (by
            have := neg_lt_neg (hdel n).1
            simpa [show -(0 : R) = 0 from ofRat_neg 0] using this) (a n)
          rwa [add_zero, ← sub_eq_add_neg] at this
        have hlt2 : b n < b n + del n := by
          have := add_lt_add_left (hdel n).1 (b n)
          rwa [add_zero] at this
        exact lt_trans (lt_of_lt_of_le hlt1 (hab n).1) hlt2
      exact h1
    · rw [hlen n]
      exact add_le_add (hab n).2 (hdel n).2.1
  · exact ⟨hv_pos' n, by rw [hlen n]; exact (hdel n).2.2⟩
  · exact lt_of_le_of_lt (finSum_le_hasSum (fun n => le_of_lt (hv_pos' n)) hSv N) hSeps_all

-- Block indexing helpers for covering R
private def blockStart (M : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => blockStart M k + M k

private theorem blockStart_mono {M : Nat → Nat} {a b : Nat} (hab : a ≤ b) :
    blockStart M a ≤ blockStart M b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => dsimp [blockStart]; omega

private theorem blockStart_ge_self (M : Nat → Nat) (hM : ∀ k, 0 < M k) (k : Nat) :
    k ≤ blockStart M k := by
  induction k with
  | zero => exact Nat.zero_le 0
  | succ k ih =>
    dsimp [blockStart]
    have := hM k
    omega

private def locateFuel (M : Nat → Nat) (n k fuel : Nat) : Nat × Nat :=
  match fuel with
  | 0 => (k, 0)
  | f + 1 =>
    if n < blockStart M (k + 1) then (k, n - blockStart M k)
    else locateFuel M n (k + 1) f

private theorem locateFuel_spec (M : Nat → Nat) (k0 j k fuel : Nat)
    (hj : j < M k) (hk : k0 ≤ k) (hfuel : k - k0 < fuel) :
    locateFuel M (blockStart M k + j) k0 fuel = (k, j) := by
  induction fuel generalizing k0 with
  | zero => omega
  | succ f ih =>
    dsimp [locateFuel]
    by_cases hk0 : k0 = k
    · rw [hk0]
      have hlt : blockStart M k + j < blockStart M (k + 1) := by
        dsimp [blockStart]; omega
      simp [hlt]
    · have hnot : ¬ (blockStart M k + j < blockStart M (k0 + 1)) := by
        have hle : blockStart M (k0 + 1) ≤ blockStart M k := blockStart_mono (by omega)
        omega
      simp only [hnot, ite_false]
      exact ih (k0 + 1) (by omega) (by omega)

private theorem finSum_block (M : Nat → Nat) (g : Nat → Nat → R) (K : Nat)
    (hg : ∀ n k j, j < M k → n = blockStart M k + j → g k j = g' n) :
    finSum g' (blockStart M K) = finSum (fun k => finSum (g k) (M k)) K := by
  induction K with
  | zero => rfl
  | succ k ih =>
    dsimp [blockStart]
    have hsplit : ∀ m : Nat, m ≤ M k →
        finSum g' (blockStart M k + m) = finSum g' (blockStart M k) + finSum (g k) m := by
      intro m hm
      induction m with
      | zero => rw [Nat.add_zero, finSum_zero, add_zero]
      | succ j ihj =>
        rw [Nat.add_succ, finSum_succ, ihj (by omega), finSum_succ, add_assoc]
        exact congrArg (fun z => finSum g' (blockStart M k) + (finSum (g k) j + z))
          (hg (blockStart M k + j) k j (by omega) rfl).symm
    rw [hsplit (M k) (Nat.le_refl _), ih, finSum_succ]

private noncomputable def minBelow (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | b + 1 => @ite Nat (P (minBelow P b)) (Classical.propDecidable _) (minBelow P b) (b + 1)

private theorem minBelow_le (P : Nat → Prop) (B : Nat) : minBelow P B ≤ B := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ c ih =>
    dsimp [minBelow]
    split
    · exact Nat.le_succ_of_le ih
    · exact Nat.le_refl _

private theorem minBelow_spec (P : Nat → Prop) (B : Nat) (h : ∃ m, m ≤ B ∧ P m) :
    minBelow P B ≤ B ∧ P (minBelow P B) ∧ (∀ j, j < minBelow P B → ¬ P j) := by
  induction B with
  | zero =>
    obtain ⟨m, hm, hpm⟩ := h
    have : m = 0 := Nat.le_zero.mp hm
    subst this
    exact ⟨Nat.le_refl 0, hpm, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ b ih =>
    by_cases hpb : P (minBelow P b)
    · have hex_b : ∃ m, m ≤ b ∧ P m := ⟨minBelow P b, minBelow_le P b, hpb⟩
      obtain ⟨hle, hp, hmin⟩ := ih hex_b
      have hval : minBelow P (b + 1) = minBelow P b := by
        dsimp [minBelow]; simp [hpb]
      rw [hval]
      exact ⟨Nat.le_succ_of_le hle, hp, hmin⟩
    · have hval : minBelow P (b + 1) = b + 1 := by
        dsimp [minBelow]; simp [hpb]
      rw [hval]
      have hnone : ∀ m, m ≤ b → ¬ P m := fun m hm hpm => by
        obtain ⟨_, hp, _⟩ := ih ⟨m, hm, hpm⟩
        exact hpb hp
      obtain ⟨m, hm, hpm⟩ := h
      have hmb1 : m = b + 1 :=
        Classical.byContradiction fun hne => hnone m (by omega) hpm
      subst hmb1
      exact ⟨Nat.le_refl _, hpm, fun j hj => hnone j (by omega)⟩

private theorem r_inv_pow2_nonneg (k : Nat) :
    (0 : R) ≤ ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) := by
  rw [r_inv_pow2_eq k]
  exact pow_nonneg r_half_nonneg k

private theorem r_sub_add_cancel_left (a b : R) : a - (a + b) = -b := by
  have hzero : (a + b) + (-a + -b) = 0 := by
    rw [add_assoc, ← add_assoc b (-a) (-b), add_comm b (-a), add_assoc (-a) b (-b),
        add_neg_cancel, add_zero, add_neg_cancel]
  have hneg : -(a + b) = -a + -b := by
    have h1 := congrArg (-(a + b) + ·) hzero
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
    exact h1.symm
  rw [sub_eq_add_neg, hneg, ← add_assoc, add_neg_cancel, zero_add]

theorem dimH_subset_real_le_one (A : R → Prop) : dimH_le A 1 := by
  intro p q hp hq hd eps delta heps hdelta
  have hq_lt_p : q < p := by
    have h1 : (1 : R) < (p : R) * ofRat (q : Rat)⁻¹ := hd
    have h2 : (q : R) < (p : R) := by
      have hmul := r_mul_lt_mul_of_pos_right h1 (r_natCast_pos hq)
      rw [one_mul, mul_assoc] at hmul
      have hinv : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
        change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
      rw [hinv, mul_one] at hmul
      exact hmul
    refine Classical.byContradiction fun hnot => ?_
    have hpq : p ≤ q := Nat.le_of_not_lt hnot
    exact not_le.mpr h2 (ofRat_le.mpr (rat_natCast_le_natCast hpq))
  have hex_m : ∀ k : Nat, ∃ m : Nat,
      (ofRat (2 : Rat)⁻¹) ^ (m * q) ≤ delta ∧
      ((2 * (k + 1) : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ m ≤
        eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) := fun k => by
    obtain ⟨m1, hm1⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one delta hdelta
    have hcoeff_pos : 0 < ((2 * (k + 1) : Nat) : R) := r_natCast_pos (by omega)
    have hrhs_pos : 0 < eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) :=
      mul_pos heps (ofRat_lt.mpr (by
        rw [Rat.div_def, Rat.one_mul]; exact rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by omega)))))
    obtain ⟨M2, hM2⟩ := archimedean ((2 * (k + 1) : Nat) : R)
    have hM2_pos : 0 < ((M2 + 1 : Nat) : R) := r_natCast_pos (by omega)
    let target := eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) *
      ofRat (((M2 + 1 : Nat) : Rat)⁻¹)
    have htarget : 0 < target :=
      mul_pos hrhs_pos (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
    obtain ⟨m2, hm2⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one target htarget
    let m := max m1 m2
    refine ⟨m, ?_, ?_⟩
    · have hm1_le : m1 ≤ m * q := Nat.le_trans (Nat.le_max_left m1 m2) (Nat.le_mul_of_pos_right m hq)
      exact le_of_lt (lt_of_le_of_lt (r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hm1_le)
        (hm1 m1 (Nat.le_refl m1)))
    · have hm2_le : m2 ≤ m := Nat.le_max_right m1 m2
      have hpow_le : (ofRat (2 : Rat)⁻¹) ^ m < target :=
        lt_of_le_of_lt (r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hm2_le)
          (hm2 m2 (Nat.le_refl m2))
      have h2k_le : ((2 * (k + 1) : Nat) : R) ≤ ((M2 + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hM2 (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have h1 := mul_le_mul_of_nonneg_right h2k_le (pow_nonneg r_half_nonneg m)
      have h2 := mul_lt_mul_of_pos_left hpow_le hM2_pos
      have heq : ((M2 + 1 : Nat) : R) * target =
          eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) := by
        dsimp [target]
        rw [mul_comm (eps * _) _, ← mul_assoc]
        have hinv : ((M2 + 1 : Nat) : R) * ofRat (((M2 + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((M2 + 1 : Nat) : Rat) * ofRat (((M2 + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < M2 + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact le_of_lt (lt_of_le_of_lt h1 h2)
  let mSeq : Nat → Nat := fun k => Classical.choose (hex_m k)
  have hmSeq : ∀ k, (ofRat (2 : Rat)⁻¹) ^ (mSeq k * q) ≤ delta ∧
      ((2 * (k + 1) : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ mSeq k ≤
        eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat)) :=
    fun k => Classical.choose_spec (hex_m k)
  let M : Nat → Nat := fun k => 2 * (k + 1) * 2 ^ (mSeq k * q)
  have hM_pos : ∀ k, 0 < M k := fun k => Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  let step : Nat → R := fun k => (ofRat (2 : Rat)⁻¹) ^ (mSeq k * q)
  let uVal : Nat → R := fun k => (ofRat (2 : Rat)⁻¹) ^ (mSeq k * p)
  let loc : Nat → Nat × Nat := fun n => locateFuel M n 0 (n + 1)
  let a : Nat → R := fun n =>
    (-(((loc n).1 + 1 : Nat) : R)) + ((loc n).2 : R) * step (loc n).1
  let b : Nat → R := fun n => a n + step (loc n).1
  let u : Nat → R := fun n => uVal (loc n).1
  have hab : ∀ n, a n ≤ b n ∧ b n - a n ≤ delta := fun n => by
    dsimp [b]
    have hstep_nonneg : 0 ≤ step (loc n).1 := pow_nonneg r_half_nonneg _
    have hdiff : (a n + step (loc n).1) - a n = step (loc n).1 := by
      rw [add_comm (a n) _, r_add_sub_cancel]
    constructor
    · have := add_le_add_left hstep_nonneg (a n)
      rwa [add_zero] at this
    · rw [hdiff]; exact (hmSeq (loc n).1).1
  have hcov : ∀ x : R, A x → ∃ n, a n ≤ x ∧ x ≤ b n := fun x _ => by
    obtain ⟨K, hKx⟩ := archimedean (abs x)
    let k := K
    have hx_bounds : -(((k + 1 : Nat) : R)) ≤ x ∧ x ≤ ((k + 1 : Nat) : R) := by
      have h1 : abs x ≤ ((k + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hKx (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      exact abs_le_iff.mp h1
    have hdiff_nonneg : 0 ≤ x + ((k + 1 : Nat) : R) := by
      have := r_add_le_add_right hx_bounds.1 ((k + 1 : Nat) : R)
      rwa [neg_add_cancel] at this
    have hdiff_le : x + ((k + 1 : Nat) : R) ≤ ((2 * (k + 1) : Nat) : R) := by
      have h2k : ((k + 1 : Nat) : R) + ((k + 1 : Nat) : R) = ((2 * (k + 1) : Nat) : R) := by
        rw [← r_natCast_add, show (k + 1) + (k + 1) = 2 * (k + 1) by omega]
      rw [← h2k]
      exact r_add_le_add_right hx_bounds.2 _
    let twoPow : R := ((2 ^ (mSeq k * q) : Nat) : R)
    have htwoPow_step : twoPow * step k = 1 := by
      dsimp [twoPow, step]
      rw [r_natCast_pow, ← r_pow_mul]
      change ((2 : R) * ofRat (2 : Rat)⁻¹) ^ (mSeq k * q) = 1
      rw [r_two_mul_half_inv, r_one_pow]
    have hstep_pos : 0 < step k := pow_pos r_half_pos _
    have htop : x + ((k + 1 : Nat) : R) ≤ (M k : R) * step k := by
      have hMk_eq : (M k : R) * step k = ((2 * (k + 1) : Nat) : R) := by
        dsimp [M]
        rw [r_natCast_mul, mul_assoc, htwoPow_step, mul_one]
      rwa [hMk_eq]
    have hex_j : ∃ j1 : Nat, j1 < M k ∧
        (j1 : R) * step k ≤ x + ((k + 1 : Nat) : R) ∧
        x + ((k + 1 : Nat) : R) ≤ ((j1 + 1 : Nat) : R) * step k := by
      let P : Nat → Prop := fun m => x + ((k + 1 : Nat) : R) ≤ (m : R) * step k
      have hM_nonempty : ∃ m : Nat, m ≤ M k ∧ P m := ⟨M k, Nat.le_refl _, htop⟩
      let m_min := minBelow P (M k)
      have hm_spec := minBelow_spec P (M k) hM_nonempty
      by_cases hm0 : m_min = 0
      · refine ⟨0, hM_pos k, ?_, ?_⟩
        · change 0 * step k ≤ _; rw [zero_mul]; exact hdiff_nonneg
        · have h0 := hm_spec.2.1
          dsimp [m_min] at hm0
          rw [hm0] at h0
          dsimp [P] at h0
          change _ ≤ ((1 : Nat) : R) * step k
          have h01 : ((0 : Nat) : R) * step k ≤ ((1 : Nat) : R) * step k :=
            mul_le_mul_of_nonneg_right (ofRat_le.mpr (rat_natCast_le_natCast (by omega))) (le_of_lt hstep_pos)
          exact le_trans h0 h01
      · refine ⟨m_min - 1, by omega, ?_, ?_⟩
        · have hnot := hm_spec.2.2 (m_min - 1) (by omega)
          exact le_of_lt (not_le.mp hnot)
        · have heq : m_min - 1 + 1 = m_min := by omega
          rw [heq]; exact hm_spec.2.1
    obtain ⟨j1, hj1_lt, hj1_lo, hj1_hi⟩ := hex_j
    let n1 := blockStart M k + j1
    have hloc1 : loc n1 = (k, j1) := by
      dsimp [loc, n1]
      have hk_le : k ≤ blockStart M k := blockStart_ge_self M hM_pos k
      exact locateFuel_spec M 0 j1 k (n1 + 1) hj1_lt (Nat.zero_le k) (by omega)
    refine ⟨n1, ?_, ?_⟩
    · dsimp [a]; rw [hloc1]
      have := r_add_le_add_right hj1_lo (-(((k + 1 : Nat) : R)))
      rw [add_assoc x _ _, add_neg_cancel, add_zero, add_comm] at this
      exact this
    · dsimp [b, a]; rw [hloc1]
      have hj1_eq : ((j1 + 1 : Nat) : R) * step k = (j1 : R) * step k + step k := by
        rw [r_natCast_add, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
      rw [hj1_eq] at hj1_hi
      have := r_add_le_add_right hj1_hi (-(((k + 1 : Nat) : R)))
      rw [add_assoc x _ _, add_neg_cancel, add_zero, add_comm ((j1 : R) * step k + step k) _,
          ← add_assoc] at this
      exact this
  have hu : ∀ n, 0 ≤ u n ∧ (b n - a n) ^ p ≤ (u n) ^ q := fun n => by
    dsimp [u, b]
    have hdiff : (a n + step (loc n).1) - a n = step (loc n).1 := by
      rw [add_comm (a n) _, r_add_sub_cancel]
    rw [hdiff]
    constructor
    · exact pow_nonneg r_half_nonneg _
    · dsimp [step, uVal]
      rw [← pow_mul, ← pow_mul, Nat.mul_assoc (mSeq (loc n).1) q p,
          Nat.mul_comm q p, ← Nat.mul_assoc (mSeq (loc n).1) p q]
      exact le_refl _
  have hu_bound : ∀ K : Nat, finSum u (blockStart M K) ≤
      finSum (fun k => eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) K := by
    intro K
    let g : Nat → Nat → R := fun k _ => uVal k
    have hblock := finSum_block M g K (g' := u) (fun n k j hj hn => by
      dsimp [g, u]
      have hloc_n : loc n = (k, j) := by
        dsimp [loc]; rw [hn]
        have hk_le : k ≤ blockStart M k := blockStart_ge_self M hM_pos k
        exact locateFuel_spec M 0 j k (blockStart M k + j + 1) hj (Nat.zero_le k) (by omega)
      rw [hloc_n])
    rw [hblock]
    refine finSum_le_finSum (fun k => ?_) K
    have hconst : finSum (g k) (M k) = (M k : R) * uVal k := by
      induction (M k) with
      | zero =>
        change 0 = ((0 : Nat) : R) * uVal k
        rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul]
      | succ m ih =>
        rw [finSum_succ, ih, r_natCast_add, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
    rw [hconst]
    have hM_u : (M k : R) * uVal k ≤ ((2 * (k + 1) : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ mSeq k := by
      dsimp [M, uVal]
      rw [r_natCast_mul, r_natCast_pow, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (r_natCast_nonneg _)
      have hpq_split : mSeq k * p = mSeq k * q + mSeq k * (p - q) := by
        rw [← Nat.mul_add]; apply congrArg (mSeq k * ·); omega
      rw [hpq_split, pow_add, ← mul_assoc, ← r_pow_mul,
          show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, r_one_pow, one_mul]
      exact r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (Nat.le_mul_of_pos_right (mSeq k) (by omega))
    exact le_trans hM_u (hmSeq k).2
  let bound : R := eps * ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat))
  have hbound_hasSum : HasSum (fun k => eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) bound := by
    have h2 : (fun k => eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) =
        (fun k => eps * ofRat ((1 : Rat) / ((2 ^ (1 + 1 + k) : Nat) : Rat))) := by
      funext k; rw [show 1 + 1 + k = k + 2 by omega]
    rw [h2]
    exact hasSum_mul_left (c := eps) (hasSum_inv_pow2 1)
  have hu_all_bound : ∀ N : Nat, finSum u N ≤ bound := fun N => by
    have hN_le : N ≤ blockStart M N := blockStart_ge_self M hM_pos N
    have hfin1 : finSum u N ≤ finSum u (blockStart M N) :=
      finSum_mono (fun n => (hu n).1) hN_le
    have hfin2 := hu_bound N
    have hfin3 : finSum (fun k => eps * ofRat ((1 : Rat) / ((2 ^ (k + 2) : Nat) : Rat))) N ≤ bound :=
      finSum_le_hasSum (fun k => mul_nonneg (le_of_lt heps) (r_inv_pow2_nonneg (k + 2))) hbound_hasSum N
    exact le_trans hfin1 (le_trans hfin2 hfin3)
  have hmono : ∀ N, finSum u N ≤ finSum u (N + 1) := fun N => by
    rw [finSum_succ]
    have := add_le_add_left (hu N).1 (finSum u N)
    rwa [add_zero] at this
  obtain ⟨S, hSu, hS_le⟩ := monotone_bounded_converges (finSum u) hmono bound hu_all_bound
  have hS_bound : S ≤ bound := by
    refine Classical.byContradiction fun hlt => ?_
    have hpos : 0 < S - bound := sub_pos.mpr (not_le.mp hlt)
    obtain ⟨N, hN⟩ := hSu (S - bound) hpos
    have h1 := hN N (Nat.le_refl N)
    have h2 : S - finSum u N < S - bound := by
      rw [abs_sub_comm] at h1
      exact lt_of_le_of_lt (le_abs_self _) h1
    have h3 : bound < finSum u N := by
      have := add_lt_add_left h2 (-S)
      rw [sub_eq_add_neg S (finSum u N), sub_eq_add_neg S bound,
          ← add_assoc (-S) S _, neg_add_cancel, zero_add,
          ← add_assoc (-S) S _, neg_add_cancel, zero_add] at this
      exact Classical.byContradiction fun h => not_le.mpr this (neg_le_neg h)
    exact not_le.mpr h3 (hu_all_bound N)
  have hbound_lt : bound < eps := by
    have h12 : ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) = ofRat (2 : Rat)⁻¹ := by
      rw [r_inv_pow2_eq 1, pow_succ, pow_zero, one_mul]
    have hbeq : bound = eps * ofRat (2 : Rat)⁻¹ := by
      change eps * ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) = eps * ofRat (2 : Rat)⁻¹
      rw [h12]
    rw [hbeq, mul_comm eps _]
    have hlt := r_mul_lt_mul_of_pos_right r_half_lt_one heps
    rwa [one_mul] at hlt
  exact ⟨a, b, u, S, hab, hcov, hu, hSu, lt_of_le_of_lt hS_bound hbound_lt⟩

-- Unit interval [0, 1] has Hausdorff dimension 1
private noncomputable def greedyRem : Nat → R → R
  | 0, x => x
  | n + 1, x =>
    let r := greedyRem n x
    let step := ofRat ((1 : Rat) / ((2 ^ (n + 1) : Nat) : Rat))
    @ite R (step ≤ r) (Classical.propDecidable _) (r - step) r

private noncomputable def greedyBit (n : Nat) (x : R) : Bool :=
  @ite Bool (ofRat ((1 : Rat) / ((2 ^ (n + 1) : Nat) : Rat)) ≤ greedyRem n x)
    (Classical.propDecidable _) true false

private theorem greedy_spec {x : R} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    (0 ≤ greedyRem n x ∧ greedyRem n x ≤ ofRat ((1 : Rat) / ((2 ^ n : Nat) : Rat))) ∧
    finSum (fun m => boolToR (greedyBit m x) *
      ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))) n + greedyRem n x = x := by
  induction n with
  | zero =>
    have h1 : ofRat ((1 : Rat) / ((2 ^ 0 : Nat) : Rat)) = 1 := by
      rw [r_inv_pow2_eq 0, pow_zero]
    rw [h1, finSum_zero, zero_add]
    exact ⟨⟨hx0, hx1⟩, rfl⟩
  | succ k ih =>
    rcases ih with ⟨⟨hr0, hr1⟩, hsum⟩
    let step := ofRat ((1 : Rat) / ((2 ^ (k + 1) : Nat) : Rat))
    have h2step : step + step = ofRat ((1 : Rat) / ((2 ^ k : Nat) : Rat)) := by
      dsimp [step]
      rw [ofRat_add, rat_inv_pow2_add_half k]
    have hrem_eq : greedyRem (k + 1) x =
        @ite R (step ≤ greedyRem k x) (Classical.propDecidable _) (greedyRem k x - step) (greedyRem k x) := rfl
    have hbit_eq : greedyBit k x =
        @ite Bool (step ≤ greedyRem k x) (Classical.propDecidable _) true false := rfl
    rw [finSum_succ]
    by_cases hle : step ≤ greedyRem k x
    · have hrem_val : greedyRem (k + 1) x = greedyRem k x - step := by
        rw [hrem_eq]; simp only [hle, ite_true]
      have hbit_val : greedyBit k x = true := by
        rw [hbit_eq]; simp only [hle, ite_true]
      rw [hrem_val, hbit_val]
      rw [show boolToR true = 1 from rfl, one_mul]
      constructor
      · constructor
        · exact sub_nonneg.mpr hle
        · have hsub : greedyRem k x - step ≤ step := by
            have := r_add_le_add_right hr1 (-step)
            rw [← h2step, add_assoc step step (-step), add_neg_cancel, add_zero] at this
            rwa [← sub_eq_add_neg] at this
          exact hsub
      · have heq : finSum (fun m => boolToR (greedyBit m x) *
            ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))) k + step + (greedyRem k x - step) =
            finSum (fun m => boolToR (greedyBit m x) *
            ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))) k + greedyRem k x := by
          rw [add_assoc, add_comm step (greedyRem k x - step), r_one_sub_add_cancel]
        rw [heq]; exact hsum
    · have hrem_val : greedyRem (k + 1) x = greedyRem k x := by
        rw [hrem_eq]; simp only [hle, ite_false]
      have hbit_val : greedyBit k x = false := by
        rw [hbit_eq]; simp only [hle, ite_false]
      rw [hrem_val, hbit_val]
      rw [show boolToR false = 0 from rfl, zero_mul, add_zero]
      exact ⟨⟨hr0, le_of_lt (not_le.mp hle)⟩, hsum⟩

theorem unit_interval_dimH_eq_one : dimH_eq (fun x => 0 ≤ x ∧ x ≤ 1) 1 := by
  constructor
  · exact dimH_subset_real_le_one _
  · intro p q hp hq hpq hz
    have hlt : p < q := by
      have hmul := r_mul_lt_mul_of_pos_right hpq (r_natCast_pos hq)
      rw [one_mul, mul_assoc] at hmul
      have hinv : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
        change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
      rw [hinv, mul_one] at hmul
      refine Classical.byContradiction fun hnot => ?_
      exact not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    let binTerm : (Nat → Bool) → Nat → R := fun s m =>
      boolToR (s m) * ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))
    have hex_bin : ∀ s : Nat → Bool, ∃ y : R, HasSum (binTerm s) y ∧ 0 ≤ y ∧ y ≤ 1 := fun s => by
      have hnonneg : ∀ m, 0 ≤ binTerm s m := fun m =>
        mul_nonneg (boolToR_nonneg (s m)) (r_inv_pow2_nonneg (m + 1))
      have hle : ∀ m, binTerm s m ≤ ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat)) := fun m => by
        dsimp [binTerm]
        have h1 := mul_le_mul_of_nonneg_right (boolToR_le_one (s m)) (r_inv_pow2_nonneg (m + 1))
        rwa [one_mul] at h1
      have hbound : ∀ N : Nat, finSum (binTerm s) N ≤ 1 := fun N => by
        have h1 := finSum_le_finSum hle N
        have htop : HasSum (fun m => ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))) 1 := by
          have h0 := hasSum_inv_pow2 0
          have heq1 : ofRat ((1 : Rat) / ((2 ^ 0 : Nat) : Rat)) = 1 := by rw [r_inv_pow2_eq 0, pow_zero]
          have hfn : (fun j => ofRat ((1 : Rat) / ((2 ^ (0 + 1 + j) : Nat) : Rat))) =
              (fun m => ofRat ((1 : Rat) / ((2 ^ (m + 1) : Nat) : Rat))) := by
            funext m; rw [Nat.zero_add, Nat.add_comm 1 m]
          rw [heq1, hfn] at h0
          exact h0
        have h2 := finSum_le_hasSum (fun m => r_inv_pow2_nonneg (m + 1)) htop N
        exact le_trans h1 h2
      have hmono : ∀ N, finSum (binTerm s) N ≤ finSum (binTerm s) (N + 1) := fun N => by
        rw [finSum_succ]
        have := add_le_add_left (hnonneg N) (finSum (binTerm s) N)
        rwa [add_zero] at this
      obtain ⟨y, hy, _⟩ := monotone_bounded_converges (finSum (binTerm s)) hmono 1 hbound
      refine ⟨y, hy, hasSum_nonneg hnonneg hy, ?_⟩
      refine Classical.byContradiction fun hgt => ?_
      have hpos : 0 < y - 1 := sub_pos.mpr (not_le.mp hgt)
      obtain ⟨N, hN⟩ := hy (y - 1) hpos
      have h1 := hN N (Nat.le_refl N)
      rw [abs_sub_comm] at h1
      have h2 : y - finSum (binTerm s) N < y - 1 := lt_of_le_of_lt (le_abs_self _) h1
      have h3 : 1 < finSum (binTerm s) N := by
        have := add_lt_add_left h2 (-y)
        rw [sub_eq_add_neg y _, sub_eq_add_neg y 1,
            ← add_assoc (-y) y _, neg_add_cancel, zero_add,
            ← add_assoc (-y) y _, neg_add_cancel, zero_add] at this
        exact Classical.byContradiction fun h => not_le.mpr this (neg_le_neg h)
      exact not_le.mpr h3 (hbound N)
    let φ : (Nat → Bool) → R := fun s => Classical.choose (hex_bin s)
    have hφ : ∀ s, HasSum (binTerm s) (φ s) ∧ 0 ≤ φ s ∧ φ s ≤ 1 :=
      fun s => Classical.choose_spec (hex_bin s)
    have hcont : ∀ eps : R, 0 < eps → ∃ M : Nat, ∀ s t : Nat → Bool,
        (∀ i, i < M → s i = t i) → abs (φ s - φ t) < eps := fun eps heps => by
      obtain ⟨M, hM⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
      refine ⟨M + 1, fun s t hagree => ?_⟩
      have hsh_s := hasSum_shift (hφ s).1 (M + 1)
      have hsh_t := hasSum_shift (hφ t).1 (M + 1)
      have hfin_eq : finSum (binTerm s) (M + 1) = finSum (binTerm t) (M + 1) :=
        finSum_eq_of_lt (fun i hi => by dsimp [binTerm]; rw [hagree i hi])
      have htail_bound : ∀ u : Nat → Bool,
          0 ≤ φ u - finSum (binTerm u) (M + 1) ∧
          φ u - finSum (binTerm u) (M + 1) ≤ ofRat ((1 : Rat) / ((2 ^ (M + 1) : Nat) : Rat)) := fun u => by
        have hsh := hasSum_shift (hφ u).1 (M + 1)
        constructor
        · exact hasSum_nonneg (fun k => mul_nonneg (boolToR_nonneg (u (M + 1 + k)))
            (r_inv_pow2_nonneg (M + 1 + k + 1))) hsh
        · have hle : ∀ k, binTerm u (M + 1 + k) ≤ ofRat ((1 : Rat) / ((2 ^ (M + 1 + 1 + k) : Nat) : Rat)) :=
            fun k => by
              dsimp [binTerm]
              have h1 := mul_le_mul_of_nonneg_right (boolToR_le_one (u (M + 1 + k)))
                (r_inv_pow2_nonneg (M + 1 + k + 1))
              rw [one_mul] at h1
              rw [show M + 1 + 1 + k = M + 1 + k + 1 by omega]
              exact h1
          exact hasSum_le hle hsh (hasSum_inv_pow2 (M + 1))
      have hdiff_eq : φ s - φ t =
          (φ s - finSum (binTerm s) (M + 1)) - (φ t - finSum (binTerm t) (M + 1)) := by
        rw [hfin_eq]; exact (r_sub_sub_eq (φ s) (finSum (binTerm t) (M + 1)) (φ t)).symm
      rw [hdiff_eq]
      have habs := r_abs_sub_le_of_bounds (htail_bound s) (htail_bound t)
      rw [sub_eq_add_neg _ 0, show -(0 : R) = 0 from ofRat_neg 0, add_zero, r_inv_pow2_eq (M + 1)] at habs
      have hpow_lt := hM M (Nat.le_refl M)
      have hpow_anti : (ofRat (2 : Rat)⁻¹) ^ (M + 1) ≤ (ofRat (2 : Rat)⁻¹) ^ M :=
        r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (Nat.le_succ M)
      exact lt_of_le_of_lt (le_trans habs hpow_anti) hpow_lt
    have hmem : ∀ s, 0 ≤ φ s ∧ φ s ≤ 1 := fun s => (hφ s).2
    have hdelta : 0 < ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) := by
      rw [r_inv_pow2_eq 1, pow_succ, pow_zero, one_mul]; exact r_half_pos
    obtain ⟨N, a', b', v, hab', hcov', hv', hsum_lt⟩ :=
      HausdorffZero_to_finite_open_cover hp hq hz φ hcont hmem r_zero_lt_one hdelta hdelta
    have hcov_interval : ∀ x : R, 0 ≤ x → x ≤ 1 → ∃ n, n < N ∧ a' n < x ∧ x < b' n :=
      fun x hx0 hx1 => by
        let s : Nat → Bool := fun m => greedyBit m x
        have hxs : HasSum (binTerm s) x := by
          intro eps heps
          obtain ⟨K, hK⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
          refine ⟨K, fun n hn => ?_⟩
          have hsp := greedy_spec hx0 hx1 n
          have heq : finSum (binTerm s) n - x = -greedyRem n x := by
            have h0 := r_sub_add_cancel_left (finSum (binTerm s) n) (greedyRem n x)
            have hsum_eq : finSum (binTerm s) n + greedyRem n x = x := hsp.2
            rwa [hsum_eq] at h0
          rw [heq]
          have habs_neg : abs (-greedyRem n x) = greedyRem n x := by
            have h := abs_sub_comm 0 (greedyRem n x)
            have h0z : (0 : R) - greedyRem n x = -greedyRem n x := by rw [sub_eq_add_neg, zero_add]
            have hz0 : greedyRem n x - 0 = greedyRem n x := by
              rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
            rwa [h0z, hz0, abs_of_nonneg hsp.1.1] at h
          rw [habs_neg]
          have hpow := hK n hn
          rw [← r_inv_pow2_eq n] at hpow
          exact lt_of_le_of_lt hsp.1.2 hpow
        have hφx : φ s = x := hasSum_unique (hφ s).1 hxs
        obtain ⟨n, hn, hna, hnb⟩ := hcov' s
        rw [hφx] at hna hnb
        exact ⟨n, hn, hna, hnb⟩
    let a'' : Nat → R := fun n => if n < N then a' n else 0
    let b'' : Nat → R := fun n => if n < N then b' n else 0
    have hcov_interval'' : ∀ x : R, 0 ≤ x → x ≤ 1 → ∃ n, n < N ∧ a'' n < x ∧ x < b'' n :=
      fun x hx0 hx1 => by
        obtain ⟨n, hn, hna, hnb⟩ := hcov_interval x hx0 hx1
        refine ⟨n, hn, ?_, ?_⟩
        · dsimp [a'']; simp [hn, hna]
        · dsimp [b'']; simp [hn, hnb]
    have hlen_ge : 1 - 0 ≤ finSum (fun n => b'' n - a'' n) N :=
      finite_cover_interval_length N 0 1 a'' b'' (fun n => by
        dsimp [a'', b'']
        split
        · rename_i hn; exact le_of_lt (hab' n hn).1
        · exact le_refl 0) hcov_interval''
    have hlen_le_v : finSum (fun n => b'' n - a'' n) N ≤ finSum v N := by
      have hterm : ∀ n, n < N → b'' n - a'' n ≤ v n := fun n hn => by
        dsimp [a'', b'']; simp only [hn, ite_true]
        have h1 : b' n - a' n ≤ ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) +
            ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) := (hab' n hn).2
        have hdd : ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) +
            ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) = 1 := by
          rw [r_inv_pow2_eq 1, pow_succ, pow_zero, one_mul, ofRat_add]
          have : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = 1 := by
            have h : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
              rw [Rat.add_mul, Rat.one_mul]
            rw [h, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
          exact congrArg ofRat this
        have hle1 : b' n - a' n ≤ 1 := by rw [← hdd]; exact h1
        have hnonneg : 0 ≤ b' n - a' n := sub_nonneg.mpr (le_of_lt (hab' n hn).1)
        have hpow_le : (b' n - a' n) ^ q ≤ (b' n - a' n) ^ p :=
          r_pow_anti hnonneg hle1 (Nat.le_of_lt hlt)
        exact r_pow_le_of_pow_le hnonneg (le_of_lt (hv' n hn).1) hq
          (le_trans hpow_le (hv' n hn).2)
      have hfin_le : ∀ K : Nat, (∀ n, n < K → b'' n - a'' n ≤ v n) →
          finSum (fun n => b'' n - a'' n) K ≤ finSum v K := fun K => by
        induction K with
        | zero => intro _; simp [finSum_zero, le_refl]
        | succ k ih =>
          intro hk
          rw [finSum_succ, finSum_succ]
          exact add_le_add (ih fun n hn => hk n (Nat.lt_succ_of_lt hn)) (hk k (Nat.lt_succ_self k))
      exact hfin_le N hterm
    have h10 : (1 : R) - 0 = 1 := by
      rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
    rw [h10] at hlen_ge
    exact lt_irrefl 1 (lt_of_le_of_lt (le_trans hlen_ge hlen_le_v) hsum_lt)

-- Binary enumeration of cylinders {0, 1}^K
def bitsOfNat (j i : Nat) : Bool :=
  (j / (2 ^ i)) % 2 == 1

def natOfBits : Nat → (Nat → Bool) → Nat
  | 0, _ => 0
  | k + 1, s => (if s 0 then 1 else 0) + 2 * natOfBits k (fun i => s (i + 1))

theorem natOfBits_lt (k : Nat) (s : Nat → Bool) : natOfBits k s < 2 ^ k := by
  induction k generalizing s with
  | zero => simp [natOfBits]
  | succ k ih =>
    dsimp [natOfBits]
    have hrec := ih (fun i => s (i + 1))
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]
    cases s 0 <;> simp <;> omega

theorem bitsOfNat_natOfBits (k : Nat) (s : Nat → Bool) (i : Nat) (hi : i < k) :
    bitsOfNat (natOfBits k s) i = s i := by
  induction k generalizing s i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases i with
    | zero =>
      dsimp [bitsOfNat, natOfBits]
      rw [Nat.div_one]
      cases hs : s 0 <;> simp
    | succ i' =>
      dsimp [bitsOfNat, natOfBits]
      have hdiv : ((if s 0 then 1 else 0) + 2 * natOfBits k (fun m => s (m + 1))) / 2 ^ (i' + 1) =
          natOfBits k (fun m => s (m + 1)) / 2 ^ i' := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ i') 2, ← Nat.div_div_eq_div_mul]
        have h2 : ((if s 0 then 1 else 0) + 2 * natOfBits k (fun m => s (m + 1))) / 2 =
            natOfBits k (fun m => s (m + 1)) := by
          cases s 0 <;> simp <;> omega
        rw [h2]
      rw [hdiv]
      exact ih (fun m => s (m + 1)) i' (by omega)

theorem cantorMap_exists {lam alpha : R} (hlam : 0 ≤ lam) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (s : Nat → Bool) :
    ∃ x : R, HasSum (CantorTerm lam alpha s) x ∧ 0 ≤ x ∧ x ≤ lam := by
  have hnonneg : ∀ n, 0 ≤ CantorTerm lam alpha s n := fun n =>
    mul_nonneg (mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
      (boolToR_nonneg (s n))) (pow_nonneg ha0 n)
  have hle : ∀ n, CantorTerm lam alpha s n ≤ lam * (1 - alpha) * alpha ^ n := fun n => by
    dsimp [CantorTerm]
    have h1 := mul_le_mul_of_nonneg_left (boolToR_le_one (s n))
      (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
    rw [mul_one] at h1
    exact mul_le_mul_of_nonneg_right h1 (pow_nonneg ha0 n)
  have htop : HasSum (fun n => lam * (1 - alpha) * alpha ^ n) lam := geom_hasSum ha0 ha1
  have hbound : ∀ N : Nat, finSum (CantorTerm lam alpha s) N ≤ lam := fun N =>
    le_trans (finSum_le_finSum hle N)
      (finSum_le_hasSum (fun n => mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
        (pow_nonneg ha0 n)) htop N)
  have hmono : ∀ N, finSum (CantorTerm lam alpha s) N ≤ finSum (CantorTerm lam alpha s) (N + 1) :=
    fun N => by
      rw [finSum_succ]
      have := add_le_add_left (hnonneg N) (finSum (CantorTerm lam alpha s) N)
      rwa [add_zero] at this
  obtain ⟨x, hx, _⟩ := monotone_bounded_converges (finSum (CantorTerm lam alpha s)) hmono lam hbound
  refine ⟨x, hx, hasSum_nonneg hnonneg hx, ?_⟩
  exact CantorSet_bounds hlam ha0 ha1 ⟨s, hx⟩ |>.2

theorem cantorMap_tail_bound {lam alpha x : R} {s : Nat → Bool}
    (hlam : 0 ≤ lam) (ha0 : 0 ≤ alpha) (ha1 : alpha < 1)
    (hx : HasSum (CantorTerm lam alpha s) x) (M : Nat) :
    0 ≤ x - finSum (CantorTerm lam alpha s) M ∧
    x - finSum (CantorTerm lam alpha s) M ≤ lam * alpha ^ M := by
  have hsh := hasSum_shift hx M
  have hnonneg : ∀ k, 0 ≤ CantorTerm lam alpha s (M + k) := fun k =>
    mul_nonneg (mul_nonneg (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
      (boolToR_nonneg (s (M + k)))) (pow_nonneg ha0 (M + k))
  constructor
  · exact hasSum_nonneg hnonneg hsh
  · have hle : ∀ k, CantorTerm lam alpha s (M + k) ≤ (lam * alpha ^ M) * (1 - alpha) * alpha ^ k :=
      fun k => by
        dsimp [CantorTerm]
        have h1 : lam * (1 - alpha) * boolToR (s (M + k)) ≤ lam * (1 - alpha) := by
          have := mul_le_mul_of_nonneg_left (boolToR_le_one (s (M + k)))
            (mul_nonneg hlam (sub_nonneg.mpr (le_of_lt ha1)))
          rwa [mul_one] at this
        have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg ha0 (M + k))
        have heq : lam * (1 - alpha) * alpha ^ (M + k) = (lam * alpha ^ M) * (1 - alpha) * alpha ^ k := by
          rw [pow_add, ← mul_assoc (lam * (1 - alpha)) (alpha ^ M) (alpha ^ k),
              mul_assoc lam (1 - alpha) (alpha ^ M), mul_comm (1 - alpha) (alpha ^ M),
              ← mul_assoc lam (alpha ^ M) (1 - alpha)]
        rwa [heq] at h2
    exact hasSum_le hle hsh (geom_hasSum ha0 ha1)

private theorem r_add3_sub_add (F A T1 T2 : R) :
    ((F + A) + T1) - (F + T2) = A + (T1 - T2) := by
  have hzero : (F + T2) + (-F + -T2) = 0 := by
    rw [add_assoc, ← add_assoc T2 (-F) (-T2), add_comm T2 (-F),
        add_assoc (-F) T2 (-T2), add_neg_cancel, add_zero, add_neg_cancel]
  have hneg : -(F + T2) = -F + -T2 := by
    have h1 := congrArg (-(F + T2) + ·) hzero
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
    exact h1.symm
  rw [sub_eq_add_neg (F + A + T1) (F + T2), hneg, sub_eq_add_neg T1 T2,
      add_assoc F A T1, add_assoc F (A + T1) (-F + -T2),
      ← add_assoc (A + T1) (-F) (-T2), add_comm (A + T1) (-F),
      add_assoc (-F) (A + T1) (-T2),
      ← add_assoc F (-F) ((A + T1) + -T2), add_neg_cancel, zero_add,
      add_assoc A T1 (-T2)]

theorem cantorMap_separation {lam alpha xs xt : R} {s t : Nat → Bool}
    (hlam : 0 ≤ lam) (ha0 : 0 ≤ alpha) (ha12 : alpha < ofRat (2 : Rat)⁻¹)
    (hxs : HasSum (CantorTerm lam alpha s) xs) (hxt : HasSum (CantorTerm lam alpha t) xt)
    (j : Nat) (hpre : ∀ i, i < j → s i = t i) (hdiff : s j ≠ t j) :
    lam * (1 - 2 * alpha) * alpha ^ j ≤ abs (xs - xt) := by
  have ha1 : alpha < 1 := lt_trans ha12 r_half_lt_one
  suffices hmain : ∀ (u v : Nat → Bool) (xu xv : R),
      HasSum (CantorTerm lam alpha u) xu → HasSum (CantorTerm lam alpha v) xv →
      (∀ i, i < j → u i = v i) → u j = true → v j = false →
      lam * (1 - 2 * alpha) * alpha ^ j ≤ xu - xv by
    cases hs : s j <;> cases ht : t j
    · exact False.elim (hdiff (by rw [hs, ht]))
    · have hle := hmain t s xt xs hxt hxs (fun i hi => (hpre i hi).symm) ht hs
      rw [abs_sub_comm]
      exact le_trans hle (le_abs_self _)
    · have hle := hmain s t xs xt hxs hxt hpre hs ht
      exact le_trans hle (le_abs_self _)
    · exact False.elim (hdiff (by rw [hs, ht]))
  intro u v xu xv hxu hxv huv hu hv
  have hfin : finSum (CantorTerm lam alpha u) j = finSum (CantorTerm lam alpha v) j :=
    finSum_eq_of_lt (fun i hi => by dsimp [CantorTerm]; rw [huv i hi])
  have htu := cantorMap_tail_bound hlam ha0 ha1 hxu (j + 1)
  have htv := cantorMap_tail_bound hlam ha0 ha1 hxv (j + 1)
  have hfin_u : finSum (CantorTerm lam alpha u) (j + 1) =
      finSum (CantorTerm lam alpha u) j + lam * (1 - alpha) * alpha ^ j := by
    rw [finSum_succ]
    dsimp [CantorTerm]
    rw [hu, show boolToR true = 1 from rfl, mul_one]
  have hfin_v : finSum (CantorTerm lam alpha v) (j + 1) =
      finSum (CantorTerm lam alpha v) j := by
    rw [finSum_succ]
    dsimp [CantorTerm]
    rw [hv, show boolToR false = 0 from rfl, mul_zero, zero_mul, add_zero]
  have hxu_eq : xu = finSum (CantorTerm lam alpha u) j + lam * (1 - alpha) * alpha ^ j +
      (xu - finSum (CantorTerm lam alpha u) (j + 1)) := by
    rw [← hfin_u, add_comm, r_one_sub_add_cancel]
  have hxv_eq : xv = finSum (CantorTerm lam alpha v) j +
      (xv - finSum (CantorTerm lam alpha v) (j + 1)) := by
    rw [← hfin_v, add_comm, r_one_sub_add_cancel]
  have hdiff_eq : xu - xv = lam * (1 - alpha) * alpha ^ j +
      ((xu - finSum (CantorTerm lam alpha u) (j + 1)) -
       (xv - finSum (CantorTerm lam alpha v) (j + 1))) := by
    have h1 := r_add3_sub_add (finSum (CantorTerm lam alpha v) j) (lam * (1 - alpha) * alpha ^ j)
      (xu - finSum (CantorTerm lam alpha u) (j + 1)) (xv - finSum (CantorTerm lam alpha v) (j + 1))
    rw [← hfin] at h1
    rw [← hfin] at hxv_eq
    rw [← hxu_eq, ← hxv_eq] at h1
    exact h1
  have htail_ge : -(lam * alpha ^ (j + 1)) ≤
      (xu - finSum (CantorTerm lam alpha u) (j + 1)) -
      (xv - finSum (CantorTerm lam alpha v) (j + 1)) := by
    rw [sub_eq_add_neg]
    have h1 := neg_le_neg htv.2
    have h2 := add_le_add htu.1 h1
    rwa [zero_add] at h2
  have hcomb := add_le_add_left htail_ge (lam * (1 - alpha) * alpha ^ j)
  rw [← hdiff_eq] at hcomb
  have hgap_eq2 : lam * (1 - alpha) * alpha ^ j + -(lam * alpha ^ (j + 1)) =
      lam * (1 - 2 * alpha) * alpha ^ j := by
    rw [pow_succ, ← mul_assoc lam (alpha ^ j) alpha,
        mul_comm lam (alpha ^ j), mul_assoc (alpha ^ j) lam alpha]
    have hL : lam * (1 - alpha) * alpha ^ j = (lam * alpha ^ j) * (1 - alpha) := by
      rw [mul_assoc lam (1 - alpha) (alpha ^ j), mul_comm (1 - alpha) (alpha ^ j), ← mul_assoc]
    have hR : -(alpha ^ j * (lam * alpha)) = (lam * alpha ^ j) * (-alpha) := by
      rw [← mul_assoc (alpha ^ j) lam alpha, mul_comm (alpha ^ j) lam, mul_neg]
    rw [hL, hR, ← mul_add (lam * alpha ^ j) (1 - alpha) (-alpha)]
    have h2a : (1 - alpha) + -alpha = 1 - 2 * alpha := by
      rw [sub_eq_add_neg 1 alpha, add_assoc, sub_eq_add_neg 1 (2 * alpha)]
      apply congrArg (1 + ·)
      have h2 : (2 : R) * alpha = alpha + alpha := by
        have : (2 : R) = 1 + 1 := by
          change ofRat (2 : Rat) = ofRat 1 + ofRat 1; rw [ofRat_add, rat_one_add_one]
        rw [this, add_mul, one_mul]
      rw [h2]
      have hzero : (alpha + alpha) + (-alpha + -alpha) = 0 := by
        rw [add_assoc, ← add_assoc alpha (-alpha) (-alpha), add_neg_cancel, zero_add, add_neg_cancel]
      have h1 := congrArg (-(alpha + alpha) + ·) hzero
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
      exact h1
    rw [h2a, mul_assoc lam (alpha ^ j) (1 - 2 * alpha), mul_comm (alpha ^ j) (1 - 2 * alpha), ← mul_assoc]
  rw [hgap_eq2] at hcomb
  exact hcomb

theorem binCount_agree_prefix (M k : Nat) (hk : k ≤ M) (u : Nat → Bool) :
    binCount M (fun f => ∀ i, i < k → f i = u i) = 2 ^ (M - k) := by
  induction M generalizing k with
  | zero =>
    have : k = 0 := Nat.le_zero.mp hk
    subst this
    have heq : (fun f : Nat → Bool => ∀ i, i < 0 → f i = u i) = (fun _ => True) := by
      funext f; exact propext ⟨fun _ => trivial, fun _ i hi => False.elim (Nat.not_lt_zero i hi)⟩
    rw [heq, binCount_true]
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm; rw [binCount_eq_one_of_agree (m + 1) u, Nat.sub_self, Nat.pow_zero]
    · have hle : k ≤ m := by omega
      dsimp [binCount]
      have hf0 : (fun f : Nat → Bool => ∀ i, i < k → (if i = m then false else f i) = u i) =
          (fun f : Nat → Bool => ∀ i, i < k → f i = u i) := by
        funext f; apply propext; constructor <;> intro h i hi
        · have := h i hi; simp [show i ≠ m by omega] at this; exact this
        · simp [show i ≠ m by omega]; exact h i hi
      have hf1 : (fun f : Nat → Bool => ∀ i, i < k → (if i = m then true else f i) = u i) =
          (fun f : Nat → Bool => ∀ i, i < k → f i = u i) := by
        funext f; apply propext; constructor <;> intro h i hi
        · have := h i hi; simp [show i ≠ m by omega] at this; exact this
        · simp [show i ≠ m by omega]; exact h i hi
      rw [hf0, hf1, ih k hle, show m + 1 - k = (m - k) + 1 by omega, Nat.pow_succ, Nat.mul_two]

theorem binCount_cover_lower {N M : Nat} {k : Nat → Nat} (hk : ∀ n, n < N → k n ≤ M)
    {P : Nat → (Nat → Bool) → Prop}
    (hcov : ∀ f : Nat → Bool, ∃ n, n < N ∧ P n f)
    (hbound : ∀ n, n < N → binCount M (P n) ≤ 2 ^ (M - k n)) :
    (1 : R) ≤ finSum (fun n => ofRat ((1 : Rat) / ((2 ^ (k n) : Nat) : Rat))) N := by
  have h1 : 2 ^ M ≤ finSumNat N (fun n => binCount M (P n)) := by
    have htr : binCount M (fun _ => True) = 2 ^ M := binCount_true M
    have hmono : binCount M (fun _ => True) ≤ binCount M (fun f => ∃ n, n < N ∧ P n f) :=
      binCount_mono fun f _ => hcov f
    exact Nat.le_trans (by rw [← htr]; exact hmono) (binCount_exists_lt M N P)
  have h2 : finSumNat N (fun n => binCount M (P n)) ≤ finSumNat N (fun n => 2 ^ (M - k n)) := by
    have hgen : ∀ K : Nat, (∀ n, n < K → binCount M (P n) ≤ 2 ^ (M - k n)) →
        finSumNat K (fun n => binCount M (P n)) ≤ finSumNat K (fun n => 2 ^ (M - k n)) := by
      intro K hK
      induction K with
      | zero => exact Nat.le_refl 0
      | succ m ih =>
        dsimp [finSumNat]
        exact Nat.add_le_add (ih fun n hn => hK n (Nat.lt_succ_of_lt hn)) (hK m (Nat.lt_succ_self m))
    exact hgen N hbound
  have hnat := Nat.le_trans h1 h2
  have hcast : ((2 ^ M : Nat) : R) ≤ ((finSumNat N (fun n => 2 ^ (M - k n)) : Nat) : R) :=
    ofRat_le.mpr (rat_natCast_le_natCast hnat)
  have hmul := mul_le_mul_of_nonneg_right hcast (r_inv_pow2_nonneg M)
  have hLHS : ((2 ^ M : Nat) : R) * ofRat ((1 : Rat) / ((2 ^ M : Nat) : Rat)) = 1 := by
    rw [r_natCast_pow, r_inv_pow2_eq M, ← r_pow_mul,
        show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, r_one_pow]
  have hRHS : ((finSumNat N (fun n => 2 ^ (M - k n)) : Nat) : R) *
      ofRat ((1 : Rat) / ((2 ^ M : Nat) : Rat)) =
      finSum (fun n => ofRat ((1 : Rat) / ((2 ^ (k n) : Nat) : Rat))) N := by
    have hgen : ∀ K : Nat, (∀ n, n < K → k n ≤ M) →
        ((finSumNat K (fun n => 2 ^ (M - k n)) : Nat) : R) *
          ofRat ((1 : Rat) / ((2 ^ M : Nat) : Rat)) =
        finSum (fun n => ofRat ((1 : Rat) / ((2 ^ (k n) : Nat) : Rat))) K := by
      intro K hK
      induction K with
      | zero =>
        change ((0 : Nat) : R) * ofRat ((1 : Rat) / ((2 ^ M : Nat) : Rat)) = finSum _ 0
        rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul, finSum_zero]
      | succ m ih =>
        dsimp [finSumNat]
        rw [r_natCast_add, add_mul, ih (fun n hn => hK n (Nat.lt_succ_of_lt hn)), finSum_succ]
        apply congrArg (finSum (fun n => ofRat ((1 : Rat) / ((2 ^ (k n) : Nat) : Rat))) m + ·)
        have hkm := hK m (Nat.lt_succ_self m)
        have hsplit : M = (M - k m) + k m := by omega
        have h2M : ofRat ((1 : Rat) / ((2 ^ M : Nat) : Rat)) =
            (ofRat (2 : Rat)⁻¹) ^ (M - k m) * (ofRat (2 : Rat)⁻¹) ^ (k m) := by
          rw [r_inv_pow2_eq M, ← pow_add, show (M - k m) + k m = M by omega]
        rw [h2M, ← mul_assoc, r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
            r_two_mul_half_inv, r_one_pow, one_mul]
        exact (r_inv_pow2_eq (k m)).symm
    exact hgen N hk
  rwa [hLHS, hRHS] at hmul

theorem cantor_set_dimH {lam alpha d : R} (hlam : 0 < lam) (ha0 : 0 < alpha)
    (ha12 : alpha < ofRat (2 : Rat)⁻¹) (hd : CantorDim alpha d) :
    dimH_eq (CantorSet lam alpha) d := by
  have ha1 : alpha < 1 := lt_trans ha12 r_half_lt_one
  have hlam0 : 0 ≤ lam := le_of_lt hlam
  have ha0' : 0 ≤ alpha := le_of_lt ha0
  constructor
  · intro p q hp hq hdpq eps delta heps hdelta
    have hlt1 : ((2 ^ q : Nat) : R) * alpha ^ p < 1 := hd.1 p q hp hq hdpq
    let r : R := ((2 ^ q : Nat) : R) * alpha ^ p
    have hr0 : 0 ≤ r := mul_nonneg (r_natCast_nonneg _) (pow_nonneg ha0' p)
    obtain ⟨ML, hML⟩ := archimedean lam
    let Cnat : Nat := (max 1 ML) ^ p
    have hCnat_pos : 0 < Cnat := Nat.pow_pos (by omega)
    let C : R := (Cnat : R)
    have hC_pos : 0 < C := r_natCast_pos hCnat_pos
    have hlam_p_le : lam ^ p ≤ C ^ q := by
      have h1 : lam ≤ ((max 1 ML : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hML (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_max_right 1 ML))))
      have h2 : lam ^ p ≤ C := by
        dsimp [C, Cnat]; rw [r_natCast_pow]; exact pow_le_pow_left hlam0 h1 p
      have h3 : (1 : R) ≤ C := ofRat_le.mpr (rat_natCast_le_natCast hCnat_pos)
      exact le_trans h2 (r_pow_le_self_of_one_le h3 hq)
    obtain ⟨MC, hMC⟩ := archimedean C
    have hMC_pos : 0 < ((MC + 1 : Nat) : R) := r_natCast_pos (by omega)
    let epsC : R := eps * ofRat (((MC + 1 : Nat) : Rat)⁻¹)
    have hepsC : 0 < epsC := mul_pos heps (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
    obtain ⟨m1, hm1⟩ := r_pow_lt_of_lt_one hr0 hlt1 epsC hepsC
    have hlam_pos : 0 < lam := hlam
    obtain ⟨MLam, hMLam⟩ := archimedean lam
    let deltaL : R := delta * ofRat (((MLam + 1 : Nat) : Rat)⁻¹)
    have hdeltaL : 0 < deltaL :=
      mul_pos hdelta (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
    obtain ⟨m2, hm2⟩ := r_pow_lt_of_lt_one ha0' ha1 deltaL hdeltaL
    let m : Nat := max m1 m2
    let K : Nat := m * q
    let M2 : Nat := 2 ^ K
    let a : Nat → R := fun j =>
      if j < M2 then finSum (CantorTerm lam alpha (bitsOfNat j)) K else 0
    let b : Nat → R := fun j =>
      if j < M2 then a j + lam * alpha ^ K else 0
    let u : Nat → R := fun j =>
      if j < M2 then C * (alpha ^ p) ^ m else 0
    have hlen_le_delta : lam * alpha ^ K ≤ delta := by
      have hm2_le : m2 ≤ K := Nat.le_trans (Nat.le_max_right m1 m2) (Nat.le_mul_of_pos_right m hq)
      have hpow := le_of_lt (lt_of_le_of_lt (r_pow_anti ha0' (le_of_lt ha1) hm2_le)
        (hm2 m2 (Nat.le_refl m2)))
      have hlam_le : lam ≤ ((MLam + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hMLam (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have h1 := mul_le_mul_of_nonneg_right hlam_le (pow_nonneg ha0' K)
      have h2 := mul_le_mul_of_nonneg_left hpow (le_of_lt (r_natCast_pos (by omega : 0 < MLam + 1)))
      have heq : ((MLam + 1 : Nat) : R) * deltaL = delta := by
        dsimp [deltaL]
        rw [mul_comm delta _, ← mul_assoc]
        have hinv : ((MLam + 1 : Nat) : R) * ofRat (((MLam + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((MLam + 1 : Nat) : Rat) * ofRat (((MLam + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < MLam + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact le_trans h1 h2
    refine ⟨a, b, u, finSum u M2, fun n => ?_, fun x hx => ?_, fun n => ?_, ?_, ?_⟩
    · dsimp [a, b]
      split
      · rename_i hn
        have hlen0 : 0 ≤ lam * alpha ^ K := mul_nonneg hlam0 (pow_nonneg ha0' K)
        have hdiff : (finSum (CantorTerm lam alpha (bitsOfNat n)) K + lam * alpha ^ K) -
            finSum (CantorTerm lam alpha (bitsOfNat n)) K = lam * alpha ^ K := by
          rw [add_comm, r_add_sub_cancel]
        constructor
        · have := add_le_add_left hlen0 (finSum (CantorTerm lam alpha (bitsOfNat n)) K)
          rwa [add_zero] at this
        · rw [hdiff]; exact hlen_le_delta
      · rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
        exact ⟨le_refl 0, le_of_lt hdelta⟩
    · obtain ⟨s, hs⟩ := hx
      let j := natOfBits K s
      have hj_lt : j < M2 := natOfBits_lt K s
      have hfin_eq : finSum (CantorTerm lam alpha (bitsOfNat j)) K =
          finSum (CantorTerm lam alpha s) K :=
        finSum_eq_of_lt (fun i hi => by
          dsimp [CantorTerm]; rw [bitsOfNat_natOfBits K s i hi])
      have htail := cantorMap_tail_bound hlam0 ha0' ha1 hs K
      refine ⟨j, ?_, ?_⟩
      · dsimp [a]; simp only [hj_lt, ite_true, hfin_eq]
        have := add_le_add_left htail.1 (finSum (CantorTerm lam alpha s) K)
        rwa [add_zero, add_comm, r_one_sub_add_cancel] at this
      · dsimp [b, a]; simp only [hj_lt, ite_true, hfin_eq]
        have h1 := add_le_add_left htail.2 (finSum (CantorTerm lam alpha s) K)
        rw [add_comm (finSum (CantorTerm lam alpha s) K) (x - finSum (CantorTerm lam alpha s) K),
            r_one_sub_add_cancel] at h1
        exact h1
    · dsimp [u, b, a]
      split
      · rename_i hn
        have hdiff : (finSum (CantorTerm lam alpha (bitsOfNat n)) K + lam * alpha ^ K) -
            finSum (CantorTerm lam alpha (bitsOfNat n)) K = lam * alpha ^ K := by
          rw [add_comm, r_add_sub_cancel]
        rw [hdiff]
        constructor
        · exact mul_nonneg (le_of_lt hC_pos) (pow_nonneg (pow_nonneg ha0' p) m)
        · rw [r_pow_mul, r_pow_mul, ← pow_mul alpha K p]
          have hexp : K * p = p * (m * q) := by
            dsimp [K]; exact Nat.mul_comm (m * q) p
          rw [hexp, pow_mul alpha p (m * q), pow_mul (alpha ^ p) m q]
          exact mul_le_mul_of_nonneg_right hlam_p_le (pow_nonneg (pow_nonneg (pow_nonneg ha0' p) m) q)
      · rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
        have hz0 : (0 : R) ^ p = 0 := by
          rw [show p = (p - 1) + 1 by omega]; exact r_zero_pow_succ (p - 1)
        rw [hz0]
        exact ⟨le_refl 0, pow_nonneg (le_refl 0) q⟩
    · exact hasSum_eq_of_zero_tail M2 (fun i hi => by
        dsimp [u]; split
        · exact False.elim (by omega)
        · rfl)
    · have hsum_eq : finSum u M2 = (M2 : R) * (C * (alpha ^ p) ^ m) := by
        have hconst : ∀ L : Nat, L ≤ M2 →
            finSum u L = (L : R) * (C * (alpha ^ p) ^ m) := fun L hL => by
          induction L with
          | zero => change 0 = ((0 : Nat) : R) * _; rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul]
          | succ l ih =>
            rw [finSum_succ, ih (by omega), r_natCast_add, add_mul,
                show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
            dsimp [u]; simp [show l < M2 by omega]
        exact hconst M2 (Nat.le_refl M2)
      rw [hsum_eq]
      have hr_eq : (M2 : R) * (C * (alpha ^ p) ^ m) = C * r ^ m := by
        dsimp [M2, K, r]
        rw [r_natCast_pow, Nat.mul_comm m q, pow_mul, r_natCast_pow, r_pow_mul]
        rw [mul_comm C ((alpha ^ p) ^ m), ← mul_assoc _ ((alpha ^ p) ^ m) C, mul_comm _ C]
      rw [hr_eq]
      have hm1_le : m1 ≤ m := Nat.le_max_left m1 m2
      have hpow_lt : r ^ m < epsC :=
        lt_of_le_of_lt (r_pow_anti hr0 (le_of_lt hlt1) hm1_le) (hm1 m1 (Nat.le_refl m1))
      have hC_le : C ≤ ((MC + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hMC (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have h1 := mul_le_mul_of_nonneg_right hC_le (pow_nonneg hr0 m)
      have h2 := mul_lt_mul_of_pos_left hpow_lt hMC_pos
      have heq : ((MC + 1 : Nat) : R) * epsC = eps := by
        dsimp [epsC]
        rw [mul_comm eps _, ← mul_assoc]
        have hinv : ((MC + 1 : Nat) : R) * ofRat (((MC + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((MC + 1 : Nat) : Rat) * ofRat (((MC + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < MC + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact lt_of_le_of_lt h1 h2
  · intro p q hp hq hpqd hz
    have hgt1 : 1 < ((2 ^ q : Nat) : R) * alpha ^ p := hd.2 p q hp hq hpqd
    let gap0 : R := lam * (1 - 2 * alpha)
    have h2a_pos : 0 < 1 - 2 * alpha := by
      have h1 : (2 : R) * alpha < 1 := by
        have hmul := mul_lt_mul_of_pos_left ha12 (ofRat_lt.mpr (by decide : (0 : Rat) < 2))
        change (2 : R) * alpha < (2 : R) * ofRat (2 : Rat)⁻¹ at hmul
        rwa [r_two_mul_half_inv] at hmul
      exact sub_pos.mpr h1
    have hgap0_pos : 0 < gap0 := mul_pos hlam h2a_pos
    have hgap0_p_pos : 0 < gap0 ^ p := pow_pos hgap0_pos p
    obtain ⟨m_c, hm_c⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one (gap0 ^ p) hgap0_p_pos
    let c : R := (ofRat (2 : Rat)⁻¹) ^ m_c
    have hc_pos : 0 < c := pow_pos r_half_pos m_c
    have hcq_le : c ^ q ≤ gap0 ^ p := by
      dsimp [c]
      have hanti : (ofRat (2 : Rat)⁻¹) ^ (m_c * q) ≤ (ofRat (2 : Rat)⁻¹) ^ m_c :=
        r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (Nat.le_mul_of_pos_right m_c hq)
      rw [← pow_mul]
      exact le_of_lt (lt_of_le_of_lt hanti (hm_c m_c (Nat.le_refl m_c)))
    let delta4 : R := gap0 * ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat))
    have hdelta4_pos : 0 < delta4 := mul_pos hgap0_pos (ofRat_lt.mpr (by
      rw [Rat.div_def, Rat.one_mul]; exact rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by omega)))))
    have hex_phi : ∀ s : Nat → Bool, ∃ x : R, HasSum (CantorTerm lam alpha s) x ∧ 0 ≤ x ∧ x ≤ lam :=
      fun s => cantorMap_exists hlam0 ha0' ha1 s
    let φ : (Nat → Bool) → R := fun s => Classical.choose (hex_phi s)
    have hφ : ∀ s, HasSum (CantorTerm lam alpha s) (φ s) ∧ 0 ≤ φ s ∧ φ s ≤ lam :=
      fun s => Classical.choose_spec (hex_phi s)
    have hcont : ∀ eps : R, 0 < eps → ∃ M : Nat, ∀ s t : Nat → Bool,
        (∀ i, i < M → s i = t i) → abs (φ s - φ t) < eps := fun eps heps => by
      obtain ⟨ML, hML⟩ := archimedean lam
      have hML_pos : 0 < ((ML + 1 : Nat) : R) := r_natCast_pos (by omega)
      let epsL : R := eps * ofRat (((ML + 1 : Nat) : Rat)⁻¹)
      have hepsL : 0 < epsL := mul_pos heps (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
      obtain ⟨M, hM⟩ := r_pow_lt_of_lt_one ha0' ha1 epsL hepsL
      refine ⟨M, fun s t hagree => ?_⟩
      have hfin_eq : finSum (CantorTerm lam alpha s) M = finSum (CantorTerm lam alpha t) M :=
        finSum_eq_of_lt (fun i hi => by dsimp [CantorTerm]; rw [hagree i hi])
      have hbs := cantorMap_tail_bound hlam0 ha0' ha1 (hφ s).1 M
      have hbt := cantorMap_tail_bound hlam0 ha0' ha1 (hφ t).1 M
      have hdiff_eq : φ s - φ t =
          (φ s - finSum (CantorTerm lam alpha s) M) - (φ t - finSum (CantorTerm lam alpha t) M) := by
        rw [hfin_eq]; exact (r_sub_sub_eq (φ s) (finSum (CantorTerm lam alpha t) M) (φ t)).symm
      rw [hdiff_eq]
      have habs := r_abs_sub_le_of_bounds hbs hbt
      rw [sub_eq_add_neg _ 0, show -(0 : R) = 0 from ofRat_neg 0, add_zero] at habs
      have hlam_le : lam ≤ ((ML + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hML (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have h1 := mul_le_mul_of_nonneg_right hlam_le (pow_nonneg ha0' M)
      have h2 := mul_lt_mul_of_pos_left (hM M (Nat.le_refl M)) hML_pos
      have heq : ((ML + 1 : Nat) : R) * epsL = eps := by
        dsimp [epsL]; rw [mul_comm eps _, ← mul_assoc]
        have hinv : ((ML + 1 : Nat) : R) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((ML + 1 : Nat) : Rat) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < ML + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact lt_of_le_of_lt habs (lt_of_le_of_lt h1 h2)
    have hmem : ∀ s, CantorSet lam alpha (φ s) := fun s => ⟨s, (hφ s).1⟩
    obtain ⟨N, a', b', v, hab', hcov', hv', hsum_lt⟩ :=
      HausdorffZero_to_finite_open_cover hp hq hz φ hcont hmem hc_pos hdelta4_pos hdelta4_pos
    have h2d4 : delta4 + delta4 < gap0 := by
      have h14 : ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) =
          ofRat (2 : Rat)⁻¹ * ofRat (2 : Rat)⁻¹ := by
        rw [r_inv_pow2_eq 2, pow_succ, pow_succ, pow_zero, one_mul]
      have hd4 : delta4 = gap0 * (ofRat (2 : Rat)⁻¹ * ofRat (2 : Rat)⁻¹) := by
        change gap0 * ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) = _
        rw [h14]
      rw [hd4, ← mul_add]
      have hhalf2 : ofRat (2 : Rat)⁻¹ * ofRat (2 : Rat)⁻¹ +
          ofRat (2 : Rat)⁻¹ * ofRat (2 : Rat)⁻¹ = ofRat (2 : Rat)⁻¹ := by
        rw [ofRat_mul, ofRat_add]
        apply congrArg ofRat
        have h : (2 : Rat)⁻¹ * (2 : Rat)⁻¹ + (2 : Rat)⁻¹ * (2 : Rat)⁻¹ =
            ((1 : Rat) + 1) * ((2 : Rat)⁻¹ * (2 : Rat)⁻¹) := by
          rw [Rat.add_mul, Rat.one_mul]
        rw [h, rat_one_add_one, ← Rat.mul_assoc, Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
      rw [hhalf2]
      have hlt := mul_lt_mul_of_pos_left r_half_lt_one hgap0_pos
      rwa [mul_one] at hlt
    have hex_k : ∀ n : Nat, n < N → ∃ k : Nat,
        gap0 * alpha ^ (k + 1) ≤ b' n - a' n ∧ b' n - a' n < gap0 * alpha ^ k := fun n hn => by
      let len := b' n - a' n
      have hlen_pos : 0 < len := sub_pos.mpr (hab' n hn).1
      have hlen_lt : len < gap0 := lt_of_le_of_lt (hab' n hn).2 h2d4
      obtain ⟨ML, hML⟩ := archimedean gap0
      have hML_pos : 0 < ((ML + 1 : Nat) : R) := r_natCast_pos (by omega)
      let target := len * ofRat (((ML + 1 : Nat) : Rat)⁻¹)
      have htarget : 0 < target :=
        mul_pos hlen_pos (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
      obtain ⟨K, hK⟩ := r_pow_lt_of_lt_one ha0' ha1 target htarget
      have hK_le : gap0 * alpha ^ K < len := by
        have h1 := mul_le_mul_of_nonneg_right
          (le_of_lt (lt_of_lt_of_le hML (ofRat_le.mpr (rat_natCast_le_natCast (by omega : ML ≤ ML + 1)))))
          (pow_nonneg ha0' K)
        have h2 := mul_lt_mul_of_pos_left (hK K (Nat.le_refl K)) hML_pos
        have heq : ((ML + 1 : Nat) : R) * target = len := by
          dsimp [target]; rw [mul_comm len _, ← mul_assoc]
          have hinv : ((ML + 1 : Nat) : R) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = 1 := by
            change ofRat ((ML + 1 : Nat) : Rat) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = ofRat 1
            rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
              rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < ML + 1)) (by rw [h]; exact Rat.le_refl))]
          rw [hinv, one_mul]
        rw [heq] at h2
        exact lt_of_le_of_lt h1 h2
      let P : Nat → Prop := fun m => gap0 * alpha ^ (m + 1) ≤ len
      have hex_P : ∃ m, m ≤ K ∧ P m := ⟨K, Nat.le_refl K, by
        dsimp [P]
        have hle1 : alpha ^ (K + 1) ≤ alpha ^ K := r_pow_anti ha0' (le_of_lt ha1) (Nat.le_succ K)
        exact le_trans (mul_le_mul_of_nonneg_left hle1 (le_of_lt hgap0_pos)) (le_of_lt hK_le)⟩
      let k := minBelow P K
      have hk_spec := minBelow_spec P K hex_P
      refine ⟨k, hk_spec.2.1, ?_⟩
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero, mul_one]; exact hlen_lt
      · have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
        have hnot := hk_spec.2.2 (k - 1) (by dsimp [k]; omega)
        dsimp [P] at hnot
        rw [show (k - 1) + 1 = k by omega] at hnot
        exact not_le.mp hnot
    let kn : Nat → Nat := fun n => if hn : n < N then Classical.choose (hex_k n hn) else 0
    have hkn : ∀ n, (hn : n < N) →
        gap0 * alpha ^ (kn n + 1) ≤ b' n - a' n ∧ b' n - a' n < gap0 * alpha ^ (kn n) := fun n hn => by
      dsimp [kn]; split
      · exact Classical.choose_spec (hex_k n hn)
      · contradiction
    let M : Nat := finSumNat N (fun n => kn n + 1) + 1
    have hkn_le_M : ∀ n, n < N → kn n + 1 ≤ M := fun n hn => by
      have hgen : ∀ K : Nat, n < K → kn n + 1 ≤ finSumNat K (fun j => kn j + 1) := by
        intro K hK
        induction K with
        | zero => exact False.elim (Nat.not_lt_zero n hK)
        | succ m ih =>
          dsimp [finSumNat]
          by_cases hnm : n = m
          · subst hnm; exact Nat.le_add_left _ _
          · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
      exact Nat.le_trans (hgen N hn) (Nat.le_succ _)
    let ext : (Nat → Bool) → Nat → Bool := fun f i => if i < M then f i else false
    let Pn : Nat → (Nat → Bool) → Prop := fun n f => a' n < φ (ext f) ∧ φ (ext f) < b' n
    have hcov_P : ∀ f : Nat → Bool, ∃ n, n < N ∧ Pn n f := fun f => hcov' (ext f)
    have hbound_P : ∀ n, n < N → binCount M (Pn n) ≤ 2 ^ (M - (kn n + 1)) := fun n hn => by
      by_cases hex_f : ∃ f0 : Nat → Bool, Pn n f0
      · obtain ⟨f0, hf0⟩ := hex_f
        have hsub : ∀ f : Nat → Bool, Pn n f → ∀ i, i < kn n + 1 → f i = f0 i := by
          intro f hf i hi
          refine Classical.byContradiction fun hne => ?_
          let Q : Nat → Prop := fun j => ext f j ≠ ext f0 j
          have hj_le : kn n + 1 ≤ M := hkn_le_M n hn
          have hne_ext : ext f i ≠ ext f0 i := by
            dsimp [ext]; simp [show i < M by omega, hne]
          let j := minBelow Q i
          have hj_spec := minBelow_spec Q i ⟨i, Nat.le_refl i, hne_ext⟩
          have hsep := cantorMap_separation hlam0 ha0' ha12 (hφ (ext f)).1 (hφ (ext f0)).1
            j (fun m hm => Classical.byContradiction fun hbad => hj_spec.2.2 m hm hbad)
            hj_spec.2.1
          have habs_lt : abs (φ (ext f) - φ (ext f0)) < b' n - a' n := by
            have h1 := r_abs_sub_le_of_bounds ⟨le_of_lt hf.1, le_of_lt hf.2⟩
              ⟨le_of_lt hf0.1, le_of_lt hf0.2⟩
            refine Classical.byContradiction fun hnot => ?_
            have hge := not_lt.mp hnot
            have hdiff_gt : φ (ext f) - φ (ext f0) < b' n - a' n := by
              rw [sub_eq_add_neg (φ (ext f)) (φ (ext f0)), sub_eq_add_neg (b' n) (a' n)]
              exact lt_of_lt_of_le (add_lt_add_right hf.2 _)
                (le_of_lt (add_lt_add_left (neg_lt_neg hf0.1) (b' n)))
            have hdiff_gt2 : -(b' n - a' n) < φ (ext f) - φ (ext f0) := by
              have hsw : φ (ext f0) - φ (ext f) < b' n - a' n := by
                rw [sub_eq_add_neg (φ (ext f0)) (φ (ext f)), sub_eq_add_neg (b' n) (a' n)]
                exact lt_of_lt_of_le (add_lt_add_right hf0.2 _)
                  (le_of_lt (add_lt_add_left (neg_lt_neg hf.1) (b' n)))
              have hneg := neg_lt_neg hsw
              have hsw_neg : -(φ (ext f0) - φ (ext f)) = φ (ext f) - φ (ext f0) := by
                have h2 : (φ (ext f0) - φ (ext f)) + (φ (ext f) - φ (ext f0)) = 0 := by
                  rw [sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-φ (ext f)) (φ (ext f)) _,
                      neg_add_cancel, zero_add, add_neg_cancel]
                have h3 := congrArg (-(φ (ext f0) - φ (ext f)) + ·) h2
                rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
                exact h3.symm
              rwa [hsw_neg] at hneg
            have hlt_abs : abs (φ (ext f) - φ (ext f0)) < b' n - a' n := by
              by_cases hnonneg : 0 ≤ φ (ext f) - φ (ext f0)
              · rwa [abs_of_nonneg hnonneg]
              · rw [abs_of_neg hnonneg]
                have := neg_lt_neg hdiff_gt2
                rwa [neg_neg] at this
            exact not_le.mpr hlt_abs hge
          have hgap_le : gap0 * alpha ^ (kn n) ≤ gap0 * alpha ^ j :=
            mul_le_mul_of_nonneg_left
              (r_pow_anti ha0' (le_of_lt ha1) (by omega : j ≤ kn n)) (le_of_lt hgap0_pos)
          have hbad := lt_of_le_of_lt hgap_le (lt_of_le_of_lt hsep habs_lt)
          exact lt_irrefl _ (lt_trans hbad (hkn n hn).2)
        have hmono := binCount_mono (M := M) hsub
        rwa [binCount_agree_prefix M (kn n + 1) (hkn_le_M n hn) f0] at hmono
      · have heq : Pn n = (fun _ => False) := by
          funext f; exact propext ⟨fun hf => hex_f ⟨f, hf⟩, False.elim⟩
        rw [heq, binCount_false]; exact Nat.zero_le _
    have h1_le := binCount_cover_lower hkn_le_M hcov_P hbound_P
    have hterm_le : ∀ n, n < N →
        c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat)) ≤ v n := fun n hn => by
      have hpow_le : (c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat))) ^ q ≤ (v n) ^ q := by
        rw [r_pow_mul, r_inv_pow2_eq (kn n + 1), ← pow_mul (ofRat (2 : Rat)⁻¹) (kn n + 1) q,
            Nat.mul_comm (kn n + 1) q, pow_mul (ofRat (2 : Rat)⁻¹) q (kn n + 1)]
        have h2pow_lt : ((ofRat (2 : Rat)⁻¹) ^ q) ^ (kn n + 1) ≤ (alpha ^ p) ^ (kn n + 1) := by
          have hbase : (ofRat (2 : Rat)⁻¹) ^ q < alpha ^ p := by
            have hinv : ((2 ^ q : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ q = 1 := by
              rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
                  r_two_mul_half_inv, r_one_pow]
            rw [← hinv] at hgt1
            exact Classical.byContradiction fun hnot =>
              not_le.mpr hgt1 (mul_le_mul_of_nonneg_left (not_lt.mp hnot) (r_natCast_nonneg _))
          exact pow_le_pow_left (pow_nonneg r_half_nonneg q) (le_of_lt hbase) (kn n + 1)
        have hmul_c := mul_le_mul_of_nonneg_right hcq_le (pow_nonneg (pow_nonneg r_half_nonneg q) (kn n + 1))
        have hmul_a := mul_le_mul_of_nonneg_left h2pow_lt (pow_nonneg (le_of_lt hgap0_pos) p)
        have hcomb := le_trans hmul_c hmul_a
        rw [← pow_mul alpha p (kn n + 1), Nat.mul_comm p (kn n + 1),
            pow_mul alpha (kn n + 1) p, ← r_pow_mul gap0 (alpha ^ (kn n + 1)) p] at hcomb
        exact le_trans hcomb (le_trans (pow_le_pow_left (mul_nonneg (le_of_lt hgap0_pos) (pow_nonneg ha0' _))
          (hkn n hn).1 p) (hv' n hn).2)
      exact r_pow_le_of_pow_le (mul_nonneg (le_of_lt hc_pos) (r_inv_pow2_nonneg _))
        (le_of_lt (hv' n hn).1) hq hpow_le
    have hc_le_sum : c ≤ finSum (fun n => c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat))) N := by
      rw [finSum_mul_left]
      have := mul_le_mul_of_nonneg_left h1_le (le_of_lt hc_pos)
      rwa [mul_one] at this
    have hsum_le_v : finSum (fun n => c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat))) N ≤
        finSum v N := by
      have hgen : ∀ K : Nat, (∀ n, n < K → c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat)) ≤ v n) →
          finSum (fun n => c * ofRat ((1 : Rat) / ((2 ^ (kn n + 1) : Nat) : Rat))) K ≤ finSum v K := by
        intro K hK
        induction K with
        | zero => simp [finSum_zero, le_refl]
        | succ m ih =>
          rw [finSum_succ, finSum_succ]
          exact add_le_add (ih fun n hn => hK n (Nat.lt_succ_of_lt hn)) (hK m (Nat.lt_succ_self m))
      exact hgen N hterm_le
    exact lt_irrefl c (lt_of_le_of_lt (le_trans hc_le_sum hsum_le_v) hsum_lt)

end CoreHausdorff

section RefutationGeneric

open R

def NullRatioSeq (alpha : Nat → R) : Prop :=
  (∀ i, 0 < alpha i ∧ alpha i < ofRat (2 : Rat)⁻¹) ∧ Tendsto alpha 0

def CantorSumSetRemoved (alpha lam : Nat → R) (y : R) : Prop :=
  ∃ x : Nat → R, (∀ i, CantorSetRemoved (lam i) (alpha i) (x i)) ∧ HasSum x y

theorem CantorDim_pos {alpha d : R} (ha0 : 0 < alpha) (hd : CantorDim alpha d) : 0 < d := by
  obtain ⟨q, hq⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one alpha ha0
  have h1 : 1 < ((2 ^ q : Nat) : R) * alpha ^ 1 := by
    have hpow : ((2 ^ q : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ q = 1 := by
      rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          r_two_mul_half_inv, r_one_pow]
    rw [pow_succ, pow_zero, one_mul, ← hpow]
    exact mul_lt_mul_of_pos_left (hq q (Nat.le_refl q)) (r_natCast_pos (Nat.pow_pos (by omega)))
  have hqpos : 0 < q + 1 := by omega
  have h1' : 1 < ((2 ^ (q + 1) : Nat) : R) * alpha ^ 1 := by
    have hle : ((2 ^ q : Nat) : R) ≤ ((2 ^ (q + 1) : Nat) : R) :=
      ofRat_le.mpr (rat_natCast_le_natCast (Nat.pow_le_pow_right (by omega) (Nat.le_succ q)))
    exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hle (pow_nonneg (le_of_lt ha0) 1))
  have hnot : ¬ (d < (1 : R) * ofRat (((q + 1 : Nat) : Rat)⁻¹)) := fun hlt =>
    lt_irrefl 1 (lt_trans h1' (hd.1 1 (q + 1) (by omega) hqpos hlt))
  have hpos : 0 < (1 : R) * ofRat (((q + 1 : Nat) : Rat)⁻¹) := by
    rw [one_mul]; exact ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos hqpos))
  exact lt_of_lt_of_le hpos (not_lt.mp hnot)

theorem removed_fraction_always_diverges (alpha lam d : Nat → R)
    (ha : ∀ i, 0 < alpha i ∧ alpha i < 1) (htend : Tendsto alpha 0)
    (hd : ∀ i, CantorDim (ofRat (2 : Rat)⁻¹ * (1 - alpha i)) (d i)) :
    (∀ M : Nat, ∃ N : Nat, (M : R) < finSum d N) ∧
    dimH_le (CantorSumSetRemoved alpha lam) 1 := by
  constructor
  · intro M
    have h13_pos : (0 : R) < ofRat (3 : Rat)⁻¹ := ofRat_lt.mpr (rat_inv_pos (by decide))
    obtain ⟨I, hI⟩ := htend (ofRat (3 : Rat)⁻¹) h13_pos
    have hd_nonneg : ∀ i, 0 ≤ d i := fun i => by
      have hr_pos : 0 < ofRat (2 : Rat)⁻¹ * (1 - alpha i) :=
        mul_pos r_half_pos (sub_pos.mpr (ha i).2)
      exact le_of_lt (CantorDim_pos hr_pos (hd i))
    have hd_ge : ∀ i, I ≤ i → ofRat (3 : Rat)⁻¹ ≤ d i := fun i hi => by
      have hdiff := hI i hi
      rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
          abs_of_nonneg (le_of_lt (ha i).1)] at hdiff
      have h1ma : ofRat ((2 : Rat) * (3 : Rat)⁻¹) < 1 - alpha i := by
        have hsum : ofRat ((2 : Rat) * (3 : Rat)⁻¹) + ofRat (3 : Rat)⁻¹ = 1 := by
          have h1 : (2 : R) * ofRat (3 : Rat)⁻¹ + (1 : R) * ofRat (3 : Rat)⁻¹ =
              ((2 : R) + 1) * ofRat (3 : Rat)⁻¹ := (add_mul 2 1 _).symm
          have h21 : (2 : R) + 1 = (3 : R) := by
            change ofRat (2 : Rat) + ofRat (1 : Rat) = ofRat (3 : Rat)
            rw [ofRat_add]
            apply congrArg ofRat
            change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) = ((3 : Nat) : Rat)
            rw [← Rat.natCast_add]
          have h3inv : (3 : R) * ofRat (3 : Rat)⁻¹ = 1 := by
            change ofRat (3 : Rat) * ofRat (3 : Rat)⁻¹ = ofRat 1
            rw [ofRat_mul, Rat.mul_inv_cancel 3 (by decide)]
          rw [one_mul] at h1
          rw [h21, h3inv] at h1
          change ofRat (2 : Rat) * ofRat (3 : Rat)⁻¹ + ofRat (3 : Rat)⁻¹ = 1
          exact h1
        have hlt := add_lt_add_left (neg_lt_neg hdiff) 1
        have h13 : (1 : R) + -ofRat (3 : Rat)⁻¹ = ofRat ((2 : Rat) * (3 : Rat)⁻¹) := by
          rw [← hsum, add_assoc (ofRat ((2 : Rat) * (3 : Rat)⁻¹)) (ofRat (3 : Rat)⁻¹) (-ofRat (3 : Rat)⁻¹),
              add_neg_cancel, add_zero]
        rw [h13, ← sub_eq_add_neg] at hlt
        exact hlt
      have hr_gt : ofRat (3 : Rat)⁻¹ < ofRat (2 : Rat)⁻¹ * (1 - alpha i) := by
        have h1 := mul_lt_mul_of_pos_left h1ma r_half_pos
        have heq : ofRat (2 : Rat)⁻¹ * ofRat ((2 : Rat) * (3 : Rat)⁻¹) = ofRat (3 : Rat)⁻¹ := by
          rw [ofRat_mul, ← Rat.mul_assoc, Rat.mul_comm (2 : Rat)⁻¹ 2,
              Rat.mul_inv_cancel 2 (by decide), Rat.one_mul]
        rwa [heq] at h1
      have h83 : (1 : R) < ((2 ^ 3 : Nat) : R) * (ofRat (2 : Rat)⁻¹ * (1 - alpha i)) ^ 1 := by
        rw [pow_succ, pow_zero, one_mul]
        have h1 : (1 : R) < ((2 ^ 3 : Nat) : R) * ofRat (3 : Rat)⁻¹ := by
          have h3_lt_8 : (3 : R) < ((2 ^ 3 : Nat) : R) := by
            change (3 : R) < (8 : R)
            exact ofRat_lt.mpr (by decide)
          have hmul := r_mul_lt_mul_of_pos_right h3_lt_8 h13_pos
          have h3_inv : (3 : R) * ofRat (3 : Rat)⁻¹ = 1 := by
            change ofRat 3 * ofRat (3 : Rat)⁻¹ = ofRat 1; rw [ofRat_mul, Rat.mul_inv_cancel 3 (by decide)]
          rwa [h3_inv] at hmul
        exact lt_trans h1 (mul_lt_mul_of_pos_left hr_gt (r_natCast_pos (Nat.pow_pos (by omega))))
      exact not_lt.mp fun hlt =>
        lt_irrefl 1 (lt_trans h83 ((hd i).1 1 3 (by omega) (by omega)
          (by rw [show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]; exact hlt)))
    let K := 3 * (M + 1)
    refine ⟨I + K, ?_⟩
    have hsplit : finSum d (I + K) = finSum d I + finSum (fun k => d (I + k)) K := by
      rw [finSum_shift d I K, add_comm, r_one_sub_add_cancel]
    have hI_nonneg : 0 ≤ finSum d I := finSum_nonneg hd_nonneg I
    have hK_ge : (K : R) * ofRat (3 : Rat)⁻¹ ≤ finSum (fun k => d (I + k)) K := by
      have hgen : ∀ n : Nat, (n : R) * ofRat (3 : Rat)⁻¹ ≤ finSum (fun k => d (I + k)) n := fun n => by
        induction n with
        | zero => change ((0 : Nat) : R) * _ ≤ finSum _ 0; rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul, finSum_zero]; exact le_refl 0
        | succ m ih =>
          rw [finSum_succ, r_natCast_add, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
          exact add_le_add ih (hd_ge (I + m) (Nat.le_add_right I m))
      exact hgen K
    have hK_eq : (K : R) * ofRat (3 : Rat)⁻¹ = ((M + 1 : Nat) : R) := by
      dsimp [K]
      rw [r_natCast_mul, mul_comm ((3 : Nat) : R) ((M + 1 : Nat) : R), mul_assoc,
          show ((3 : Nat) : R) * ofRat (3 : Rat)⁻¹ = 1 by
            change ofRat 3 * ofRat (3 : Rat)⁻¹ = ofRat 1; rw [ofRat_mul, Rat.mul_inv_cancel 3 (by decide)],
          mul_one]
    rw [hK_eq] at hK_ge
    have hM_lt : (M : R) < ((M + 1 : Nat) : R) := by
      rw [r_natCast_add M 1]
      have := add_lt_add_left r_zero_lt_one (M : R)
      rwa [add_zero] at this
    have hsum_ge : ((M + 1 : Nat) : R) ≤ finSum d (I + K) := by
      rw [hsplit]
      have := add_le_add hI_nonneg hK_ge
      rwa [zero_add] at this
    exact lt_of_lt_of_le hM_lt hsum_ge
  · exact dimH_subset_real_le_one _

def U_div (M : Nat) (alpha : Nat → R) : Prop :=
  ∃ (N : Nat) (p q : Nat → Nat),
    (∀ i, i < N → 0 < p i ∧ 0 < q i ∧ 1 < ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i)) ∧
    (M : R) < finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) N

def DimDiverges (alpha : Nat → R) : Prop :=
  ∀ M : Nat, U_div M alpha

theorem finSum_le_finSum_lt {f g : Nat → R} (N : Nat) (h : ∀ i, i < N → f i ≤ g i) :
    finSum f N ≤ finSum g N := by
  induction N with
  | zero => simp [finSum_zero, le_refl]
  | succ k ih =>
    rw [finSum_succ, finSum_succ]
    exact add_le_add (ih fun i hi => h i (Nat.lt_succ_of_lt hi)) (h k (Nat.lt_succ_self k))

theorem DimDiverges_implies_sum_diverges {alpha d : Nat → R}
    (hdiv : DimDiverges alpha) (hd : ∀ i, CantorDim (alpha i) (d i)) :
    ∀ M : Nat, ∃ N : Nat, (M : R) < finSum d N := by
  intro M
  obtain ⟨N, p, q, hpq, hsum⟩ := hdiv M
  refine ⟨N, lt_of_lt_of_le hsum (finSum_le_finSum_lt N (fun i hi => ?_))⟩
  obtain ⟨hpi, hqi, hgt1⟩ := hpq i hi
  exact not_lt.mp fun hlt => lt_irrefl 1 (lt_trans hgt1 ((hd i).1 (p i) (q i) hpi hqi hlt))

private noncomputable def finMinPos (N : Nat) (f : Nat → R) : R :=
  match N with
  | 0 => 1
  | n + 1 =>
    let r := finMinPos n f
    @ite R (f n ≤ r) (Classical.propDecidable _) (f n) r

private theorem finMinPos_spec (N : Nat) (f : Nat → R) (hf : ∀ i, i < N → 0 < f i) :
    0 < finMinPos N f ∧ ∀ i, i < N → finMinPos N f ≤ f i := by
  induction N with
  | zero =>
    dsimp [finMinPos]
    exact ⟨r_zero_lt_one, fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  | succ n ih =>
    obtain ⟨hr_pos, hr_le⟩ := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hfn := hf n (Nat.lt_succ_self n)
    dsimp [finMinPos]
    by_cases hle : f n ≤ finMinPos n f
    · simp only [hle, ite_true]
      refine ⟨hfn, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin; exact le_refl _
      · exact le_trans hle (hr_le i (by omega))
    · simp only [hle, ite_false]
      refine ⟨hr_pos, fun i hi => ?_⟩
      by_cases hin : i = n
      · subst hin; exact le_of_lt (not_le.mp hle)
      · exact hr_le i (by omega)

theorem comeager_divergence_in_c0 (M : Nat) :
    (∀ alpha, NullRatioSeq alpha → U_div M alpha →
      ∃ eps : R, 0 < eps ∧ ∀ beta, NullRatioSeq beta →
        (∀ i, abs (beta i - alpha i) < eps) → U_div M beta) ∧
    (∀ alpha eps, NullRatioSeq alpha → 0 < eps →
      ∃ beta, NullRatioSeq beta ∧ (∀ i, abs (beta i - alpha i) ≤ eps) ∧ U_div M beta) := by
  constructor
  · intro alpha hnull ⟨N, p, q, hpq, hsum⟩
    have hex_del : ∀ i : Nat, ∃ del : R, 0 < del ∧
        (i < N → del ≤ 1 ∧ del ≤ alpha i ∧
          ((2 ^ (q i) : Nat) : R) * (del * ((p i : R) + 1) * (alpha i + 1) ^ (p i)) <
            ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) - 1) := fun i => by
      by_cases hi : i < N
      · obtain ⟨hpi, hqi, hgt1⟩ := hpq i hi
        have ha_pos := (hnull.1 i).1
        have hgap : 0 < ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) - 1 := sub_pos.mpr hgt1
        let C : R := ((2 ^ (q i) : Nat) : R) * ((p i : R) + 1) * (alpha i + 1) ^ (p i)
        have hC_pos : 0 < C := by
          have hp1 : 0 < (p i : R) + 1 :=
            lt_of_lt_of_le r_zero_lt_one (by have := add_le_add_left (r_natCast_nonneg (p i)) 1; rwa [add_zero, add_comm] at this)
          have ha1 : 0 < alpha i + 1 :=
            lt_of_lt_of_le r_zero_lt_one (by have := add_le_add_left (le_of_lt ha_pos) 1; rwa [add_zero, add_comm] at this)
          exact mul_pos (mul_pos (r_natCast_pos (Nat.pow_pos (by omega))) hp1) (pow_pos ha1 (p i))
        obtain ⟨MC, hMC⟩ := archimedean C
        obtain ⟨qg, hqg0, hqg_lt⟩ := exists_rat_between hgap
        obtain ⟨qa, hqa0, hqa_lt⟩ := exists_rat_between ha_pos
        let d1 : Rat := qg * ((MC + 1 : Nat) : Rat)⁻¹
        let d2 : Rat := if d1 ≤ qa then d1 else qa
        let d3 : Rat := if d2 ≤ 1 then d2 else 1
        have hd1_pos : 0 < d1 := Rat.mul_pos (ofRat_lt.mp hqg0) (rat_inv_pos (rat_natCast_pos (by omega)))
        have hd2_pos : 0 < d2 := by
          dsimp [d2]; split
          · exact hd1_pos
          · exact ofRat_lt.mp hqa0
        have hd3_pos : 0 < d3 := by
          dsimp [d3]; split
          · exact hd2_pos
          · decide
        have hd3_1 : d3 ≤ 1 := by
          dsimp [d3]; split
          · assumption
          · exact Rat.le_refl
        have hd3_2 : d3 ≤ d2 := by
          dsimp [d3]; split
          · exact Rat.le_refl
          · rename_i hnot; exact Rat.le_of_lt (rat_lt_of_not_le hnot)
        have hd2_a : d2 ≤ qa := by
          dsimp [d2]; split
          · assumption
          · exact Rat.le_refl
        have hd2_1 : d2 ≤ d1 := by
          dsimp [d2]; split
          · exact Rat.le_refl
          · rename_i hnot; exact Rat.le_of_lt (rat_lt_of_not_le hnot)
        refine ⟨ofRat d3, ofRat_lt.mpr hd3_pos, fun _ => ⟨ofRat_le.mpr hd3_1,
          le_trans (ofRat_le.mpr (Rat.le_trans hd3_2 hd2_a)) (le_of_lt hqa_lt), ?_⟩⟩
        have hC_le : C ≤ ((MC + 1 : Nat) : R) :=
          le_of_lt (lt_of_lt_of_le hMC (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
        have h1 := mul_le_mul_of_nonneg_right (ofRat_le.mpr (Rat.le_trans hd3_2 hd2_1)) (le_of_lt hC_pos)
        have h2 := mul_le_mul_of_nonneg_left hC_le (ofRat_le.mpr (Rat.le_of_lt hd1_pos))
        have h3 : ofRat d1 * ((MC + 1 : Nat) : R) = ofRat qg := by
          dsimp [d1]
          change ofRat (qg * ((MC + 1 : Nat) : Rat)⁻¹) * ofRat ((MC + 1 : Nat) : Rat) = ofRat qg
          rw [← ofRat_mul, mul_assoc, ofRat_mul, Rat.mul_comm _ ((MC + 1 : Nat) : Rat),
              Rat.mul_inv_cancel _ (fun h =>
                rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < MC + 1)) (by rw [h]; exact Rat.le_refl))]
          change ofRat qg * (1 : R) = ofRat qg
          rw [mul_one]
        have hlt := lt_of_le_of_lt (le_trans h1 h2) (by rw [h3]; exact hqg_lt)
        have hrearr : ((2 ^ (q i) : Nat) : R) * (ofRat d3 * ((p i : R) + 1) * (alpha i + 1) ^ (p i)) =
            ofRat d3 * C := by
          dsimp [C]
          rw [mul_assoc (ofRat d3) ((p i : R) + 1) ((alpha i + 1) ^ (p i)),
              mul_comm (ofRat d3) (((p i : R) + 1) * (alpha i + 1) ^ (p i)),
              ← mul_assoc ((2 ^ (q i) : Nat) : R) _ (ofRat d3),
              mul_comm _ (ofRat d3),
              mul_assoc ((2 ^ (q i) : Nat) : R) ((p i : R) + 1) ((alpha i + 1) ^ (p i))]
        rwa [hrearr]
      · exact ⟨1, r_zero_lt_one, fun h => False.elim (hi h)⟩
    let del : Nat → R := fun i => Classical.choose (hex_del i)
    have hdel : ∀ i, 0 < del i ∧ (i < N → del i ≤ 1 ∧ del i ≤ alpha i ∧
        ((2 ^ (q i) : Nat) : R) * (del i * ((p i : R) + 1) * (alpha i + 1) ^ (p i)) <
          ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) - 1) :=
      fun i => Classical.choose_spec (hex_del i)
    let eps := finMinPos N del
    have heps := finMinPos_spec N del (fun i _ => (hdel i).1)
    refine ⟨eps, heps.1, fun beta hbeta_null hclose => ⟨N, p, q, fun i hi => ?_, hsum⟩⟩
    obtain ⟨hpi, hqi, _⟩ := hpq i hi
    refine ⟨hpi, hqi, ?_⟩
    have hd_spec := (hdel i).2 hi
    have hba : alpha i - del i ≤ beta i := by
      have h1 : abs (beta i - alpha i) < del i := lt_of_lt_of_le (hclose i) (heps.2 i hi)
      have h2 := neg_lt_neg (lt_of_le_of_lt (neg_le_abs_self (beta i - alpha i)) h1)
      rw [neg_neg] at h2
      have h3 := add_lt_add_left h2 (alpha i)
      rw [add_comm (alpha i) (beta i - alpha i), r_one_sub_add_cancel, ← sub_eq_add_neg] at h3
      exact le_of_lt h3
    have hal_nonneg : 0 ≤ alpha i - del i := sub_nonneg.mpr hd_spec.2.1
    have hlin := pow_add_le_lin hal_nonneg (le_of_lt (hdel i).1) hd_spec.1 (p i)
    have heq_a : (alpha i - del i) + del i = alpha i := r_one_sub_add_cancel (alpha i) (del i)
    have hbase_le : (alpha i - del i + 1) ^ (p i) ≤ (alpha i + 1) ^ (p i) := by
      apply pow_le_pow_left
      · exact r_add_nonneg hal_nonneg r_zero_le_one
      · apply r_add_le_add_right
        have h0 := add_le_add_left (le_of_lt (hdel i).1) (alpha i - del i)
        rwa [add_zero, r_one_sub_add_cancel] at h0
    have hpow_a : (alpha i) ^ (p i) ≤
        (beta i) ^ (p i) + del i * ((p i : R) + 1) * (alpha i + 1) ^ (p i) := by
      rw [heq_a] at hlin
      have hp1 := pow_le_pow_left hal_nonneg hba (p i)
      have herr := mul_le_mul_of_nonneg_left hbase_le
        (mul_nonneg (le_of_lt (hdel i).1)
          (r_add_nonneg (r_natCast_nonneg (p i)) r_zero_le_one))
      exact le_trans hlin (add_le_add hp1 herr)
    have h2q_pos : 0 < ((2 ^ (q i) : Nat) : R) := r_natCast_pos (Nat.pow_pos (by omega))
    have hmul := mul_le_mul_of_nonneg_left hpow_a (le_of_lt h2q_pos)
    rw [mul_add] at hmul
    let E := ((2 ^ (q i) : Nat) : R) * (del i * ((p i : R) + 1) * (alpha i + 1) ^ (p i))
    have hE_lt : E < ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) - 1 := hd_spec.2.2
    have h1_lt : 1 + E < ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) := by
      have := add_lt_add_left hE_lt 1
      have hcomm : 1 + (((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) - 1) =
          ((2 ^ (q i) : Nat) : R) * (alpha i) ^ (p i) := by
        rw [add_comm, r_one_sub_add_cancel]
      rwa [hcomm] at this
    have hlt_comb : 1 + E < ((2 ^ (q i) : Nat) : R) * (beta i) ^ (p i) + E :=
      lt_of_lt_of_le h1_lt hmul
    have hfinal := add_lt_add_right hlt_comb (-E)
    rwa [add_assoc 1 E (-E), add_neg_cancel, add_zero,
         add_assoc _ E (-E), add_neg_cancel, add_zero] at hfinal
  · intro alpha eps hnull heps
    obtain ⟨m0, hm0⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    let m : Nat := max m0 2
    let target : R := (ofRat (2 : Rat)⁻¹) ^ m
    have htarget_pos : 0 < target := pow_pos r_half_pos m
    have htarget_eps : target < eps :=
      lt_of_le_of_lt (r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (Nat.le_max_left m0 2))
        (hm0 m0 (Nat.le_refl m0))
    have htarget_half : target < ofRat (2 : Rat)⁻¹ := by
      have hm2 : 2 ≤ m := Nat.le_max_right m0 2
      have h1 : (ofRat (2 : Rat)⁻¹) ^ m ≤ (ofRat (2 : Rat)⁻¹) ^ 2 :=
        r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hm2
      have h2 : (ofRat (2 : Rat)⁻¹) ^ 2 < ofRat (2 : Rat)⁻¹ := by
        rw [pow_succ, pow_succ, pow_zero, one_mul]
        have := mul_lt_mul_of_pos_left r_half_lt_one r_half_pos
        rwa [mul_one] at this
      exact lt_of_le_of_lt h1 h2
    obtain ⟨I, hI⟩ := hnull.2 target htarget_pos
    let K : Nat := (M + 1) * (m + 1)
    let beta : Nat → R := fun i => if I ≤ i ∧ i < I + K then target else alpha i
    refine ⟨beta, ⟨fun i => ?_, fun del hdel => ?_⟩, fun i => ?_, ?_⟩
    · dsimp [beta]; split
      · exact ⟨htarget_pos, htarget_half⟩
      · exact hnull.1 i
    · obtain ⟨N0, hN0⟩ := hnull.2 del hdel
      refine ⟨max N0 (I + K), fun n hn => ?_⟩
      have hn1 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
      have hn2 : ¬ (I ≤ n ∧ n < I + K) := by
        have := Nat.le_trans (Nat.le_max_right N0 (I + K)) hn; omega
      dsimp [beta]; simp only [hn2, ite_false]; exact hN0 n hn1
    · dsimp [beta]; split
      · rename_i hi
        have hai_pos : 0 ≤ alpha i := le_of_lt (hnull.1 i).1
        have hai_lt : alpha i ≤ target := by
          have hd := hI i hi.1
          rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
              abs_of_nonneg hai_pos] at hd
          exact le_of_lt hd
        have habs := r_abs_sub_le_of_bounds ⟨le_of_lt htarget_pos, le_refl target⟩ ⟨hai_pos, hai_lt⟩
        rw [sub_eq_add_neg target 0, show -(0 : R) = 0 from ofRat_neg 0, add_zero] at habs
        exact le_trans habs (le_of_lt htarget_eps)
      · rw [sub_eq_add_neg, add_neg_cancel, abs_of_nonneg (le_refl 0)]
        exact le_of_lt heps
    · have hex_q0 : ∀ i : Nat, ∃ qi : Nat, 0 < qi ∧
          1 < ((2 ^ qi : Nat) : R) * (alpha i) ^ 1 := fun i => by
        obtain ⟨qi, hqi⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one (alpha i) (hnull.1 i).1
        have h1 : 1 < ((2 ^ qi : Nat) : R) * (alpha i) ^ 1 := by
          have hpow : ((2 ^ qi : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ qi = 1 := by
            rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
                r_two_mul_half_inv, r_one_pow]
          rw [pow_succ, pow_zero, one_mul, ← hpow]
          exact mul_lt_mul_of_pos_left (hqi qi (Nat.le_refl qi)) (r_natCast_pos (Nat.pow_pos (by omega)))
        have hle : ((2 ^ qi : Nat) : R) ≤ ((2 ^ (qi + 1) : Nat) : R) :=
          ofRat_le.mpr (rat_natCast_le_natCast (Nat.pow_le_pow_right (by omega) (Nat.le_succ qi)))
        exact ⟨qi + 1, by omega, lt_of_lt_of_le h1
          (mul_le_mul_of_nonneg_right hle (pow_nonneg (le_of_lt (hnull.1 i).1) 1))⟩
      let q0 : Nat → Nat := fun i => Classical.choose (hex_q0 i)
      have hq0 : ∀ i, 0 < q0 i ∧ 1 < ((2 ^ (q0 i) : Nat) : R) * (alpha i) ^ 1 :=
        fun i => Classical.choose_spec (hex_q0 i)
      let p : Nat → Nat := fun _ => 1
      let q : Nat → Nat := fun i => if i < I then q0 i else m + 1
      refine ⟨I + K, p, q, fun i hi => ?_, ?_⟩
      · dsimp [p, q]
        by_cases hltI : i < I
        · have hnot : ¬ (I ≤ i ∧ i < I + K) := by omega
          simp only [hltI, ite_true]
          dsimp [beta]; simp only [hnot, ite_false]
          exact ⟨by omega, (hq0 i).1, (hq0 i).2⟩
        · have hbi : I ≤ i ∧ i < I + K := ⟨by omega, hi⟩
          simp only [hltI, ite_false]
          dsimp [beta]; simp only [hbi]
          refine ⟨by omega, by omega, ?_⟩
          dsimp [target]
          have hpow1 : ((2 ^ (m + 1) : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ m = 2 := by
            rw [Nat.pow_succ, r_natCast_mul, mul_comm ((2 ^ m : Nat) : R) ((2 : Nat) : R),
                mul_assoc, r_natCast_pow, ← r_pow_mul,
                show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, r_one_pow, mul_one]
          have hpow_lt : (1 : R) < 2 := ofRat_lt.mpr (by decide : (1 : Rat) < 2)
          rw [pow_succ, pow_zero, one_mul, hpow1]
          exact hpow_lt
      · have hsplit : finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) (I + K) =
            finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) I +
            finSum (fun k => (p (I + k) : R) * ofRat ((q (I + k) : Rat)⁻¹)) K := by
          rw [finSum_shift (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) I K, add_comm, r_one_sub_add_cancel]
        have hI_nonneg : 0 ≤ finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) I :=
          finSum_nonneg (fun i => mul_nonneg (r_natCast_nonneg _)
            (ofRat_le.mpr (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos (by
              dsimp [q]; split
              · exact (hq0 i).1
              · omega)))))) I
        have hK_eq : finSum (fun k => (p (I + k) : R) * ofRat ((q (I + k) : Rat)⁻¹)) K =
            ((M + 1 : Nat) : R) := by
          have hconst : ∀ n : Nat,
              finSum (fun k => (p (I + k) : R) * ofRat ((q (I + k) : Rat)⁻¹)) n =
              (n : R) * ofRat (((m + 1 : Nat) : Rat)⁻¹) := fun n => by
            induction n with
            | zero =>
              change finSum _ 0 = ((0 : Nat) : R) * _
              rw [finSum_zero, show ((0 : Nat) : R) = 0 from rfl, zero_mul]
            | succ j ih =>
              rw [finSum_succ, ih, r_natCast_add, add_mul,
                  show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
              dsimp [p, q]
              have hnot : ¬ (I + j < I) := by omega
              simp only [hnot, ite_false]
              rw [one_mul]
          rw [hconst K]
          dsimp [K]
          rw [r_natCast_mul, mul_assoc]
          have hinv : ((m + 1 : Nat) : R) * ofRat (((m + 1 : Nat) : Rat)⁻¹) = 1 := by
            change ofRat ((m + 1 : Nat) : Rat) * ofRat (((m + 1 : Nat) : Rat)⁻¹) = ofRat 1
            rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
              rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < m + 1)) (by rw [h]; exact Rat.le_refl))]
          rw [hinv, mul_one]
        have hM_lt : (M : R) < ((M + 1 : Nat) : R) := by
          rw [r_natCast_add M 1]
          have := add_lt_add_left r_zero_lt_one (M : R)
          rwa [add_zero] at this
        have hsum_ge : ((M + 1 : Nat) : R) ≤
            finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) (I + K) := by
          rw [hsplit, hK_eq]
          have := add_le_add hI_nonneg (le_refl ((M + 1 : Nat) : R))
          rwa [zero_add] at this
        exact lt_of_lt_of_le hM_lt hsum_ge

-- Helper: CantorDim for alpha = 2^(-K) is exactly 1 / K
theorem cantorDim_inv_pow2 (K : Nat) (hK : 0 < K) :
    CantorDim ((ofRat (2 : Rat)⁻¹) ^ K) (ofRat ((1 : Rat) / (K : Rat))) := by
  have h1 : ∀ p q : Nat, 0 < p → 0 < q →
      ofRat ((1 : Rat) / (K : Rat)) < (p : R) * ofRat (q : Rat)⁻¹ →
      ((2 ^ q : Nat) : R) * ((ofRat (2 : Rat)⁻¹) ^ K) ^ p < 1 := by
    intro p q hp hq hlt
    have hq_lt_Kp : q < K * p := by
      have hmul1 : ofRat ((1 : Rat) / (K : Rat)) * (K : R) * (q : R) <
          (p : R) * ofRat (q : Rat)⁻¹ * (K : R) * (q : R) :=
        r_mul_lt_mul_of_pos_right (r_mul_lt_mul_of_pos_right hlt (r_natCast_pos hK)) (r_natCast_pos hq)
      have hLHS : ofRat ((1 : Rat) / (K : Rat)) * (K : R) * (q : R) = (q : R) := by
        have hinv : ofRat ((1 : Rat) / (K : Rat)) * (K : R) = 1 := by
          change ofRat ((1 : Rat) / (K : Rat)) * ofRat (K : Rat) = ofRat 1
          rw [ofRat_mul, Rat.div_def, Rat.one_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos hK) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      have hRHS : (p : R) * ofRat (q : Rat)⁻¹ * (K : R) * (q : R) = ((K * p : Nat) : R) := by
        rw [mul_assoc (p : R) (ofRat (q : Rat)⁻¹) (K : R),
            mul_comm (ofRat (q : Rat)⁻¹) (K : R),
            ← mul_assoc (p : R) (K : R) (ofRat (q : Rat)⁻¹),
            mul_assoc ((p : R) * (K : R)) (ofRat (q : Rat)⁻¹) (q : R)]
        have hinv : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
          change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
          rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, mul_one, mul_comm (p : R) (K : R), ← r_natCast_mul]
      rw [hLHS, hRHS] at hmul1
      exact Classical.byContradiction fun hnot =>
        not_le.mpr hmul1 (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    rw [← pow_mul]
    have hsplit : K * p = q + (K * p - q) := by omega
    rw [hsplit, pow_add, ← mul_assoc, r_natCast_pow, ← r_pow_mul,
        show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, r_one_pow, one_mul]
    have hpos : 0 < K * p - q := by omega
    rw [show K * p - q = (K * p - q - 1) + 1 by omega, pow_succ]
    have hlt_one : (ofRat (2 : Rat)⁻¹) ^ (K * p - q - 1) * ofRat (2 : Rat)⁻¹ <
        (ofRat (2 : Rat)⁻¹) ^ (K * p - q - 1) * 1 :=
      mul_lt_mul_of_pos_left r_half_lt_one (pow_pos r_half_pos _)
    rw [mul_one] at hlt_one
    exact lt_of_lt_of_le hlt_one
      (r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (Nat.zero_le _))
  have h2 : ∀ p q : Nat, 0 < p → 0 < q →
      (p : R) * ofRat (q : Rat)⁻¹ < ofRat ((1 : Rat) / (K : Rat)) →
      1 < ((2 ^ q : Nat) : R) * ((ofRat (2 : Rat)⁻¹) ^ K) ^ p := by
    intro p q hp hq hlt
    have hKp_lt_q : K * p < q := by
      have hmul1 : (p : R) * ofRat (q : Rat)⁻¹ * (K : R) * (q : R) <
          ofRat ((1 : Rat) / (K : Rat)) * (K : R) * (q : R) :=
        r_mul_lt_mul_of_pos_right (r_mul_lt_mul_of_pos_right hlt (r_natCast_pos hK)) (r_natCast_pos hq)
      have hRHS : ofRat ((1 : Rat) / (K : Rat)) * (K : R) * (q : R) = (q : R) := by
        have hinv : ofRat ((1 : Rat) / (K : Rat)) * (K : R) = 1 := by
          change ofRat ((1 : Rat) / (K : Rat)) * ofRat (K : Rat) = ofRat 1
          rw [ofRat_mul, Rat.div_def, Rat.one_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos hK) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      have hLHS : (p : R) * ofRat (q : Rat)⁻¹ * (K : R) * (q : R) = ((K * p : Nat) : R) := by
        rw [mul_assoc (p : R) (ofRat (q : Rat)⁻¹) (K : R),
            mul_comm (ofRat (q : Rat)⁻¹) (K : R),
            ← mul_assoc (p : R) (K : R) (ofRat (q : Rat)⁻¹),
            mul_assoc ((p : R) * (K : R)) (ofRat (q : Rat)⁻¹) (q : R)]
        have hinv : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
          change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
          rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, mul_one, mul_comm (p : R) (K : R), ← r_natCast_mul]
      rw [hLHS, hRHS] at hmul1
      exact Classical.byContradiction fun hnot =>
        not_le.mpr hmul1 (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    rw [← pow_mul]
    have hsplit : q = K * p + (q - K * p) := by omega
    rw [hsplit, Nat.pow_add, r_natCast_mul, mul_assoc,
        mul_comm ((2 ^ (q - K * p) : Nat) : R) _, ← mul_assoc,
        r_natCast_pow, ← r_pow_mul,
        show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, r_one_pow, one_mul]
    have hpos : 0 < q - K * p := by omega
    have hge2 : 2 ≤ 2 ^ (q - K * p) := by
      rw [show q - K * p = (q - K * p - 1) + 1 by omega, Nat.pow_succ]
      have hpow_pos : 0 < 2 ^ (q - K * p - 1) := Nat.pow_pos (by omega)
      omega
    exact lt_of_lt_of_le (ofRat_lt.mpr (by decide : (1 : Rat) < 2))
      (ofRat_le.mpr (rat_natCast_le_natCast hge2))
  exact ⟨h1, h2⟩

theorem dimension_jump_counterexample :
    let alpha : Nat → R := fun i => (ofRat (2 : Rat)⁻¹) ^ (2 ^ (i + 2))
    let lam : Nat → R := fun i => ofRat ((1 : Rat) / ((2 ^ (i + 1) : Nat) : Rat))
    let d : Nat → R := fun i => ofRat ((1 : Rat) / ((2 ^ (i + 2) : Nat) : Rat))
    NullRatioSeq alpha ∧ Tendsto lam 0 ∧
    (∀ i, CantorDim (alpha i) (d i)) ∧
    HasSum d (ofRat (2 : Rat)⁻¹) ∧
    dimH_eq (CantorSumSet alpha lam) 1 := by
  intro alpha lam d
  refine ⟨⟨fun i => ?_, fun eps heps => ?_⟩, fun eps heps => ?_, fun i => ?_, ?_, ?_⟩
  · constructor
    · exact pow_pos r_half_pos _
    · have hge2 : 2 ≤ 2 ^ (i + 2) := by
        have : 2 ^ 2 ≤ 2 ^ (i + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have h1 : (ofRat (2 : Rat)⁻¹) ^ (2 ^ (i + 2)) ≤ (ofRat (2 : Rat)⁻¹) ^ 2 :=
        r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hge2
      have h2 : (ofRat (2 : Rat)⁻¹) ^ 2 < ofRat (2 : Rat)⁻¹ := by
        rw [pow_succ, pow_succ, pow_zero, one_mul]
        have := mul_lt_mul_of_pos_left r_half_lt_one r_half_pos
        rwa [mul_one] at this
      exact lt_of_le_of_lt h1 h2
  · obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨N, fun n hn => ?_⟩
    have hpow_ge : N ≤ 2 ^ (n + 2) := by
      have h1 : n < 2 ^ n := Nat.lt_two_pow_self
      have h2 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans hn (Nat.le_trans (Nat.le_of_lt h1) h2)
    have hle := r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hpow_ge
    dsimp [alpha]
    rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
        abs_of_nonneg (pow_nonneg r_half_nonneg _)]
    exact lt_of_le_of_lt hle (hN N (Nat.le_refl N))
  · obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨N, fun n hn => ?_⟩
    dsimp [lam]
    rw [r_inv_pow2_eq (n + 1), sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
        abs_of_nonneg (pow_nonneg r_half_nonneg _)]
    exact hN (n + 1) (by omega)
  · exact cantorDim_inv_pow2 (2 ^ (i + 2)) (Nat.pow_pos (by omega))
  · have hsum := hasSum_inv_pow2 1
    have h1 : ofRat ((1 : Rat) / ((2 ^ 1 : Nat) : Rat)) = ofRat (2 : Rat)⁻¹ := by
      rw [r_inv_pow2_eq 1, pow_succ, pow_zero, one_mul]
    have hfn : (fun j => ofRat ((1 : Rat) / ((2 ^ (1 + 1 + j) : Nat) : Rat))) = d := by
      funext j; dsimp [d]; rw [show 1 + 1 + j = j + 2 by omega]
    rw [h1, hfn] at hsum
    exact hsum
  · constructor
    · exact dimH_subset_real_le_one _
    · have hsub : ∀ x : R, 0 ≤ x ∧ x ≤ 1 → CantorSumSet alpha lam x := fun x ⟨hx0, hx1⟩ => by
        apply E_subset_CantorSumSet (fun i => pow_nonneg r_half_nonneg _)
          (fun i => by
            have hge1 : 1 ≤ 2 ^ (i + 2) := Nat.pow_pos (by omega)
            exact lt_of_le_of_lt (r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hge1)
              (by rw [pow_succ, pow_zero, one_mul]; exact r_half_lt_one))
        refine ⟨fun i => greedyBit i x, ?_⟩
        intro eps heps
        obtain ⟨K, hK⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
        refine ⟨K, fun n hn => ?_⟩
        have hsp := greedy_spec hx0 hx1 n
        have heq : finSum (fun i => boolToR (greedyBit i x) * lam i) n - x = -greedyRem n x := by
          have h0 := r_sub_add_cancel_left (finSum (fun i => boolToR (greedyBit i x) * lam i) n) (greedyRem n x)
          have hsum_eq : finSum (fun i => boolToR (greedyBit i x) * lam i) n + greedyRem n x = x := hsp.2
          rwa [hsum_eq] at h0
        rw [heq]
        have habs_neg : abs (-greedyRem n x) = greedyRem n x := by
          have h := abs_sub_comm 0 (greedyRem n x)
          have h0z : (0 : R) - greedyRem n x = -greedyRem n x := by rw [sub_eq_add_neg, zero_add]
          have hz0 : greedyRem n x - 0 = greedyRem n x := by
            rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
          rwa [h0z, hz0, abs_of_nonneg hsp.1.1] at h
        rw [habs_neg]
        have hpow := hK n hn
        rw [← r_inv_pow2_eq n] at hpow
        exact lt_of_le_of_lt hsp.1.2 hpow
      exact dimH_mono_ge hsub unit_interval_dimH_eq_one.2

-- Helper: find p / q strictly between a and b (for 0 ≤ a < b)
private theorem exists_nat_ratio_between {a b : R} (ha : 0 ≤ a) (hab : a < b) :
    ∃ p q : Nat, 0 < p ∧ 0 < q ∧
      a < (p : R) * ofRat ((q : Rat)⁻¹) ∧ (p : R) * ofRat ((q : Rat)⁻¹) < b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  obtain ⟨k, hk⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one (b - a) hba
  let q : Nat := 2 ^ k
  have hq : 0 < q := Nat.pow_pos (by omega)
  have hq_pos : (0 : R) < (q : R) := r_natCast_pos hq
  have hq_inv : (ofRat (2 : Rat)⁻¹) ^ k = ofRat ((q : Rat)⁻¹) := by
    rw [← r_inv_pow2_eq k]
    apply congrArg ofRat
    rw [Rat.div_def, Rat.one_mul]
  have hlt1 : (1 : R) < (b - a) * (q : R) := by
    have hq_eq : ofRat ((q : Rat)⁻¹) * (q : R) = 1 := by
      change ofRat ((q : Rat)⁻¹) * ofRat (q : Rat) = ofRat 1
      rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
        rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
    have h1k := hk k (Nat.le_refl k)
    rw [hq_inv] at h1k
    have h1 := r_mul_lt_mul_of_pos_right h1k hq_pos
    rwa [hq_eq] at h1
  have haq_lt_bq : a * (q : R) + 1 < b * (q : R) := by
    have h1 := add_lt_add_left hlt1 (a * (q : R))
    have heq : a * (q : R) + (b - a) * (q : R) = b * (q : R) := by
      rw [← add_mul, add_comm a (b - a), r_one_sub_add_cancel]
    rwa [heq] at h1
  obtain ⟨M, hM⟩ := archimedean (b * (q : R))
  let P : Nat → Prop := fun m => a * (q : R) < (m : R)
  have hex_P : ∃ m, m ≤ M ∧ P m := ⟨M, Nat.le_refl M, lt_trans (lt_trans (by
    have := add_lt_add_left r_zero_lt_one (a * (q : R)); rwa [add_zero] at this) haq_lt_bq) hM⟩
  let p := minBelow P M
  have hp_spec := minBelow_spec P M hex_P
  have hp_pos : 0 < p := by
    refine Classical.byContradiction fun h0 => ?_
    have hp0 : p = 0 := by omega
    have hlt0 : a * (q : R) < ((0 : Nat) : R) := by
      have h := hp_spec.2.1; dsimp [p] at hp0; rw [hp0] at h; exact h
    change a * (q : R) < 0 at hlt0
    exact not_le.mpr hlt0 (mul_nonneg ha (le_of_lt hq_pos))
  have hp_lo : a * (q : R) < (p : R) := hp_spec.2.1
  have hp1_le : ((p - 1 : Nat) : R) ≤ a * (q : R) := by
    have hnot := hp_spec.2.2 (p - 1) (by dsimp [p]; omega)
    exact not_lt.mp hnot
  have hp_hi : (p : R) < b * (q : R) := by
    have hp_eq : (p : R) = ((p - 1 : Nat) : R) + 1 := by
      rw [show (1 : R) = ((1 : Nat) : R) from rfl, ← r_natCast_add (p - 1) 1,
          show p - 1 + 1 = p by omega]
    have hle1 : (p : R) ≤ a * (q : R) + 1 := by
      rw [hp_eq]; exact r_add_le_add_right hp1_le 1
    exact lt_of_le_of_lt hle1 haq_lt_bq
  have hinv_pos : 0 < ofRat ((q : Rat)⁻¹) := ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos hq))
  have hq_inv2 : (q : R) * ofRat ((q : Rat)⁻¹) = 1 := by
    change ofRat (q : Rat) * ofRat ((q : Rat)⁻¹) = ofRat 1
    rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
      rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
  refine ⟨p, q, hp_pos, hq, ?_, ?_⟩
  · have h1 := r_mul_lt_mul_of_pos_right hp_lo hinv_pos
    rwa [mul_assoc, hq_inv2, mul_one] at h1
  · have h1 := r_mul_lt_mul_of_pos_right hp_hi hinv_pos
    rwa [mul_assoc, hq_inv2, mul_one] at h1

private theorem nat_add3_le_pow2 {n : Nat} (hn : 3 ≤ n) : n + 3 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ k ih =>
    by_cases hk : k < 3
    · have : k = 2 := by omega
      subst this; decide
    · have := ih (by omega)
      rw [Nat.pow_succ, Nat.mul_two]
      omega

def BoxCoverable (A : R → Prop) (dA : R) : Prop :=
  ∀ pA qA : Nat, 0 < pA → 0 < qA → dA < (pA : R) * ofRat (qA : Rat)⁻¹ →
    ∃ C_A : R, 0 < C_A ∧ ∀ t : R, 0 < t → t ≤ 1 →
      ∃ (M_A : Nat) (a_A : Nat → R) (len_A : R),
        0 < M_A ∧ 0 ≤ len_A ∧ len_A ≤ t ∧
        (∀ xA, A xA → ∃ j, j < M_A ∧ a_A j ≤ xA ∧ xA ≤ a_A j + len_A) ∧
        ((M_A : R) ^ qA) * (t ^ pA) ≤ C_A

private def finProdNat (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 1
  | n + 1 => finProdNat n f * f n

private theorem finProdNat_pos (N : Nat) (f : Nat → Nat) (hf : ∀ i, i < N → 0 < f i) :
    0 < finProdNat N f := by
  induction N with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    dsimp [finProdNat]
    exact Nat.mul_pos (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf n (Nat.lt_succ_self n))

private theorem finProdNat_dvd (N i : Nat) (f : Nat → Nat) (hi : i < N) :
    f i ∣ finProdNat N f := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    dsimp [finProdNat]
    by_cases hin : i = n
    · subst hin; exact Nat.dvd_mul_left _ _
    · exact Nat.dvd_trans (ih (by omega)) (Nat.dvd_mul_right _ _)

private theorem finProdNat_div_eq {N i : Nat} {f : Nat → Nat} (_hf : ∀ j, j < N → 0 < f j)
    (hi : i < N) : f i * (finProdNat N f / f i) = finProdNat N f :=
  Nat.mul_div_cancel' (finProdNat_dvd N i f hi)

private def finSumProdNat (N : Nat) (p q : Nat → Nat) (Q : Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => finSumProdNat n p q Q + p n * (Q / q n)

private theorem finSumProdNat_eq (N : Nat) (p q : Nat → Nat)
    (hq : ∀ i, i < N → 0 < q i) :
    ((finSumProdNat N p q (finProdNat N q) : Nat) : R) *
      ofRat ((finProdNat N q : Nat) : Rat)⁻¹ =
    finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) N := by
  let Q := finProdNat N q
  have hQ_pos : 0 < Q := finProdNat_pos N q hq
  have hgen : ∀ K : Nat, K ≤ N →
      ((finSumProdNat K p q Q : Nat) : R) * ofRat ((Q : Nat) : Rat)⁻¹ =
      finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) K := fun K hK => by
    induction K with
    | zero =>
      change ((0 : Nat) : R) * _ = finSum _ 0
      rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul, finSum_zero]
    | succ k ih =>
      dsimp [finSumProdNat]
      rw [r_natCast_add, add_mul, ih (by omega), finSum_succ]
      apply congrArg (finSum (fun i => (p i : R) * ofRat ((q i : Rat)⁻¹)) k + ·)
      have hkq : k < N := by omega
      have hdiv : q k * (Q / q k) = Q := finProdNat_div_eq hq hkq
      have hqk_pos : 0 < q k := hq k hkq
      change ofRat ((p k * (Q / q k) : Nat) : Rat) * ofRat ((Q : Nat) : Rat)⁻¹ =
          ofRat (p k : Rat) * ofRat ((q k : Rat)⁻¹)
      rw [ofRat_mul, ofRat_mul]
      apply congrArg ofRat
      have hneQ : ((Q : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt (rat_natCast_pos hQ_pos) (by rw [h]; exact Rat.le_refl)
      have hneqk : ((q k : Nat) : Rat) ≠ 0 := fun h =>
        rat_not_le_of_lt (rat_natCast_pos hqk_pos) (by rw [h]; exact Rat.le_refl)
      have hdiv_rat : ((q k : Nat) : Rat) * ((Q / q k : Nat) : Rat) = ((Q : Nat) : Rat) := by
        rw [← Rat.natCast_mul, hdiv]
      calc
        ((p k * (Q / q k) : Nat) : Rat) * ((Q : Nat) : Rat)⁻¹
            = ((p k : Rat) * ((Q / q k : Nat) : Rat)) * ((Q : Nat) : Rat)⁻¹ := by
              rw [Rat.natCast_mul]
        _ = (p k : Rat) * (((Q / q k : Nat) : Rat) * ((Q : Nat) : Rat)⁻¹) := Rat.mul_assoc _ _ _
        _ = (p k : Rat) * ((q k : Rat)⁻¹ * (((q k : Rat) * ((Q / q k : Nat) : Rat)) * ((Q : Nat) : Rat)⁻¹)) := by
              rw [Rat.mul_assoc (q k : Rat) ((Q / q k : Nat) : Rat) ((Q : Nat) : Rat)⁻¹,
                  ← Rat.mul_assoc (q k : Rat)⁻¹ (q k : Rat) _,
                  Rat.mul_comm (q k : Rat)⁻¹ (q k : Rat), Rat.mul_inv_cancel _ hneqk, Rat.one_mul]
        _ = (p k : Rat) * ((q k : Rat)⁻¹ * (((Q : Nat) : Rat) * ((Q : Nat) : Rat)⁻¹)) := by
              rw [hdiv_rat]
        _ = (p k : Rat) * ((q k : Rat)⁻¹) := by
              rw [Rat.mul_inv_cancel _ hneQ, Rat.mul_one]
  exact hgen N (Nat.le_refl N)

private def sumOff (m : Nat → Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => sumOff m i + m i

private theorem sumOff_mono {m : Nat → Nat} {a b : Nat} (hab : a ≤ b) : sumOff m a ≤ sumOff m b := by
  induction hab with
  | refl => exact Nat.le_refl _
  | step _ ih => dsimp [sumOff]; omega

private def finMaxNat (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | n + 1 => max (finMaxNat n f) (f n)

private theorem le_finMaxNat (N i : Nat) (f : Nat → Nat) (hi : i < N) : f i ≤ finMaxNat N f := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ n ih =>
    dsimp [finMaxNat]
    by_cases hin : i = n
    · subst hin; exact Nat.le_max_right _ _
    · exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

private def finProdR (N : Nat) (f : Nat → R) : R :=
  match N with
  | 0 => 1
  | n + 1 => finProdR n f * f n

private theorem finProdR_nonneg {N : Nat} {f : Nat → R} (hf : ∀ i, i < N → 0 ≤ f i) :
    0 ≤ finProdR N f := by
  induction N with
  | zero => exact r_zero_le_one
  | succ n ih =>
    dsimp [finProdR]
    exact mul_nonneg (ih fun i hi => hf i (Nat.lt_succ_of_lt hi)) (hf n (Nat.lt_succ_self n))

private theorem finProdR_le {N : Nat} {f g : Nat → R}
    (hf : ∀ i, i < N → 0 ≤ f i) (hfg : ∀ i, i < N → f i ≤ g i) :
    finProdR N f ≤ finProdR N g := by
  induction N with
  | zero => exact le_refl 1
  | succ n ih =>
    dsimp [finProdR]
    have hf0 := finProdR_nonneg (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have hgn := le_trans (hf n (Nat.lt_succ_self n)) (hfg n (Nat.lt_succ_self n))
    exact le_trans (mul_le_mul_of_nonneg_left (hfg n (Nat.lt_succ_self n)) hf0)
      (mul_le_mul_of_nonneg_right (ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
        (fun i hi => hfg i (Nat.lt_succ_of_lt hi))) hgn)

private theorem finProdR_mul (N : Nat) (f g : Nat → R) :
    finProdR N (fun i => f i * g i) = finProdR N f * finProdR N g := by
  induction N with
  | zero => exact (mul_one 1).symm
  | succ n ih =>
    dsimp [finProdR]
    rw [ih]
    rw [mul_assoc (finProdR n f) (finProdR n g) (f n * g n),
        ← mul_assoc (finProdR n g) (f n) (g n),
        mul_comm (finProdR n g) (f n),
        mul_assoc (f n) (finProdR n g) (g n),
        ← mul_assoc (finProdR n f) (f n) (finProdR n g * g n)]

private theorem finProdR_pow (N e : Nat) (f : Nat → R) :
    (finProdR N f) ^ e = finProdR N (fun i => (f i) ^ e) := by
  induction N with
  | zero => exact r_one_pow e
  | succ n ih =>
    dsimp [finProdR]
    rw [r_pow_mul, ih]

private theorem finProdR_two_pow (N : Nat) (g : Nat → Nat) :
    finProdR N (fun i => (2 : R) ^ (g i)) = (2 : R) ^ (finSumNat N g) := by
  induction N with
  | zero => exact (pow_zero 2).symm
  | succ n ih =>
    dsimp [finProdR, finSumNat]
    rw [ih, pow_add]

private theorem finProdR_const (N : Nat) (x : R) :
    finProdR N (fun _ => x) = x ^ N := by
  induction N with
  | zero => exact (pow_zero x).symm
  | succ n ih => dsimp [finProdR]; rw [ih, pow_succ]

private theorem finProdR_one_tail (K N : Nat) (hKN : K ≤ N) (f : Nat → R)
    (hf : ∀ i, K ≤ i → f i = 1) : finProdR N f = finProdR K f := by
  induction hKN with
  | refl => rfl
  | @step m hm ih =>
    dsimp [finProdR]
    rw [hf m hm, mul_one, ih]

private theorem finProdR_eq_of_lt (N : Nat) {f g : Nat → R} (h : ∀ i, i < N → f i = g i) :
    finProdR N f = finProdR N g := by
  induction N with
  | zero => rfl
  | succ n ih =>
    dsimp [finProdR]
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

private theorem finSumNat_mul_right (N c : Nat) (f : Nat → Nat) :
    finSumNat N f * c = finSumNat N (fun i => f i * c) := by
  induction N with
  | zero => simp [finSumNat]
  | succ n ih => dsimp [finSumNat]; rw [Nat.add_mul, ih]

private theorem sumOff_eq_finSumNat (m : Nat → Nat) (N : Nat) :
    sumOff m N = finSumNat N m := by
  induction N with
  | zero => rfl
  | succ n ih => dsimp [sumOff, finSumNat]; rw [ih]

instance : Std.Associative (α := R) (· + ·) := ⟨R.add_assoc⟩
instance : Std.Commutative (α := R) (· + ·) := ⟨R.add_comm⟩
instance : Std.Associative (α := R) (· * ·) := ⟨R.mul_assoc⟩
instance : Std.Commutative (α := R) (· * ·) := ⟨R.mul_comm⟩

private theorem r_mul_le_mul {a b c d : R} (hab : a ≤ b) (hcd : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  le_trans (mul_le_mul_of_nonneg_right hab hc) (mul_le_mul_of_nonneg_left hcd hb)

private theorem r_finSum_sub (f g : Nat → R) (N : Nat) :
    finSum f N - finSum g N = finSum (fun i => f i - g i) N := by
  induction N with
  | zero => simp [finSum_zero, sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ← ih]
    let A1 := finSum f k
    let A2 := f k
    let B1 := finSum g k
    let B2 := g k
    change (A1 + A2) - (B1 + B2) = (A1 - B1) + (A2 - B2)
    have hzero : (B1 + B2) + (-B1 + -B2) = 0 := by
      rw [add_assoc, ← add_assoc B2 (-B1) (-B2), add_comm B2 (-B1),
          add_assoc (-B1) B2 (-B2), add_neg_cancel, add_zero, add_neg_cancel]
    have hneg : -(B1 + B2) = -B1 + -B2 := by
      have h1 := congrArg (-(B1 + B2) + ·) hzero
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h1
      exact h1.symm
    rw [sub_eq_add_neg (A1 + A2) (B1 + B2), hneg, sub_eq_add_neg A1 B1, sub_eq_add_neg A2 B2]
    ac_rfl

private theorem r_finSum_const (c : R) (N : Nat) : finSum (fun _ => c) N = (N : R) * c := by
  induction N with
  | zero => change 0 = ((0 : Nat) : R) * c; rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih, r_natCast_add, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]

theorem dimH_le_box_plus_superexp_tail
    (A : R → Prop) (dA : R) (hdA0 : 0 ≤ dA) (hA : BoxCoverable A dA)
    (alpha lam d : Nat → R) (hlam : ∀ i, 0 < lam i) (ha : ∀ i, 0 < alpha i ∧ alpha i < 1)
    (hd : ∀ i, CantorDim (alpha i) (d i))
    (D_tail : R) (hD0 : 0 ≤ D_tail) (hD : ∀ N, finSum d N ≤ D_tail)
    (hsuper : ∀ C : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → lam k * ((2 ^ (C * k) : Nat) : R) ≤ 1) :
    dimH_le (fun y => ∃ xA xB, A xA ∧ CantorSumSet alpha lam xB ∧ y = xA + xB) (dA + D_tail) := by
  intro p q hp hq hdpq eps delta heps hdelta
  let gap : R := (p : R) * ofRat (q : Rat)⁻¹ - (dA + D_tail)
  have hgap : 0 < gap := sub_pos.mpr hdpq
  have h14_pos : 0 < ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) := r_inv_pow2_eq 2 ▸ pow_pos r_half_pos 2
  have h18_pos : 0 < ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) := r_inv_pow2_eq 3 ▸ pow_pos r_half_pos 3
  -- Rational rA = pA / qA strictly between dA and dA + gap/4
  obtain ⟨pA, qA, hpA_pos, hqA_pos, hrA_lo, hrA_hi⟩ := exists_nat_ratio_between hdA0
    (show dA < dA + ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) * gap by
      have := add_lt_add_left (mul_pos h14_pos hgap) dA
      rwa [add_zero] at this)
  -- For each i, rational pi/qi strictly between d i and d i + gap * 2^(-(i + 4))
  have hex_ri : ∀ i : Nat, ∃ pi qi : Nat, 0 < pi ∧ 0 < qi ∧
      d i < (pi : R) * ofRat (qi : Rat)⁻¹ ∧
      (pi : R) * ofRat (qi : Rat)⁻¹ < d i + gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat)) := by
    intro i
    have hgi_pos : 0 < gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat)) :=
      mul_pos hgap (ofRat_lt.mpr (by
        rw [Rat.div_def, Rat.one_mul]; exact rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by omega)))))
    have hdi0 : 0 ≤ d i := le_of_lt (CantorDim_pos (ha i).1 (hd i))
    exact exists_nat_ratio_between hdi0 (by
      have := add_lt_add_left hgi_pos (d i); rwa [add_zero] at this)
  let pi : Nat → Nat := fun i => Classical.choose (hex_ri i)
  let qi : Nat → Nat := fun i => Classical.choose (Classical.choose_spec (hex_ri i))
  have hpi_qi : ∀ i, 0 < pi i ∧ 0 < qi i ∧
      d i < (pi i : R) * ofRat ((qi i : Rat)⁻¹) ∧
      (pi i : R) * ofRat ((qi i : Rat)⁻¹) <
        d i + gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat)) :=
    fun i => Classical.choose_spec (Classical.choose_spec (hex_ri i))
  -- For all N, ∑_{i < N} pi/qi ≤ D_tail + (1/8) * gap
  have hsum_ri_bound : ∀ N : Nat,
      finSum (fun i => (pi i : R) * ofRat ((qi i : Rat)⁻¹)) N ≤
        D_tail + ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) * gap := fun N => by
    have h1 : finSum (fun i => (pi i : R) * ofRat ((qi i : Rat)⁻¹)) N ≤
        finSum (fun i => d i + gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))) N :=
      finSum_le_finSum (fun i => le_of_lt (hpi_qi i).2.2.2) N
    have h2 : finSum (fun i => d i + gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))) N =
        finSum d N + finSum (fun i => gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))) N :=
      finSum_add d _ N
    have h3 : finSum (fun i => gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))) N ≤
        ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) * gap := by
      have hs : HasSum (fun i => gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat)))
          (gap * ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat))) := by
        have hfn : (fun i => gap * ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))) =
            (fun i => gap * ofRat ((1 : Rat) / ((2 ^ (3 + 1 + i) : Nat) : Rat))) := by
          funext i; rw [show 3 + 1 + i = i + 4 by omega]
        rw [hfn]
        exact hasSum_mul_left (c := gap) (hasSum_inv_pow2 3)
      have hle := finSum_le_hasSum (fun i => mul_nonneg (le_of_lt hgap) (r_inv_pow2_nonneg (i + 4))) hs N
      rwa [mul_comm gap _] at hle
    rw [h2] at h1
    exact le_trans h1 (add_le_add (hD N) h3)
  -- Fixed rational r_top = p_top / q_top strictly between (dA + D_tail) + (1/2) * gap and p / q
  have h12_gap : (dA + D_tail) + ofRat (2 : Rat)⁻¹ * gap < (p : R) * ofRat (q : Rat)⁻¹ := by
    have hhalf_lt : ofRat (2 : Rat)⁻¹ * gap < gap := by
      have := r_mul_lt_mul_of_pos_right r_half_lt_one hgap
      rwa [one_mul] at this
    have heq : (dA + D_tail) + gap = (p : R) * ofRat (q : Rat)⁻¹ := by
      dsimp [gap]; rw [add_comm, r_one_sub_add_cancel]
    rw [← heq]
    exact add_lt_add_left hhalf_lt (dA + D_tail)
  obtain ⟨p_top, q_top, hp_top_pos, hq_top_pos, hrtop_lo, hrtop_hi⟩ := exists_nat_ratio_between
    (r_add_nonneg (r_add_nonneg hdA0 hD0) (mul_nonneg r_half_nonneg (le_of_lt hgap))) h12_gap
  have h_rA_ri_lt_top : ∀ N : Nat,
      (pA : R) * ofRat (qA : Rat)⁻¹ +
        finSum (fun i => (pi i : R) * ofRat ((qi i : Rat)⁻¹)) N <
      (p_top : R) * ofRat (q_top : Rat)⁻¹ := fun N => by
    have h1 : (pA : R) * ofRat (qA : Rat)⁻¹ +
        finSum (fun i => (pi i : R) * ofRat ((qi i : Rat)⁻¹)) N <
        (dA + ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) * gap) +
        (D_tail + ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) * gap) :=
      lt_of_lt_of_le (add_lt_add_right hrA_hi _) (add_le_add_left (hsum_ri_bound N) _)
    have hsum14_18 : ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) +
        ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) ≤ ofRat (2 : Rat)⁻¹ := by
      rw [r_inv_pow2_eq 2, r_inv_pow2_eq 3]
      have h32 : (ofRat (2 : Rat)⁻¹) ^ 3 ≤ (ofRat (2 : Rat)⁻¹) ^ 2 :=
        r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (by omega)
      have h2_sum : (ofRat (2 : Rat)⁻¹) ^ 2 + (ofRat (2 : Rat)⁻¹) ^ 2 = ofRat (2 : Rat)⁻¹ := by
        have h1 : (ofRat (2 : Rat)⁻¹) ^ 2 + (ofRat (2 : Rat)⁻¹) ^ 2 =
            (1 + 1) * (ofRat (2 : Rat)⁻¹) ^ 2 := by rw [add_mul, one_mul]
        have h11 : (1 : R) + 1 = 2 := by
          change ofRat 1 + ofRat 1 = ofRat 2; rw [ofRat_add, rat_one_add_one]
        rw [h1, h11, pow_succ, pow_succ, pow_zero, one_mul, ← mul_assoc, r_two_mul_half_inv, one_mul]
      exact le_trans (add_le_add_left h32 _) (by rw [h2_sum]; exact le_refl _)
    have hcomb : (dA + ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) * gap) +
        (D_tail + ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) * gap) ≤
        (dA + D_tail) + ofRat (2 : Rat)⁻¹ * gap := by
      have heq1 : (dA + ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) * gap) +
          (D_tail + ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat)) * gap) =
          (dA + D_tail) + (ofRat ((1 : Rat) / ((2 ^ 2 : Nat) : Rat)) +
            ofRat ((1 : Rat) / ((2 ^ 3 : Nat) : Rat))) * gap := by
        rw [add_mul, add_assoc dA _ _, ← add_assoc (_ * gap) D_tail _,
            add_comm (_ * gap) D_tail, add_assoc D_tail (_ * gap) _,
            ← add_assoc dA D_tail _]
      rw [heq1]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hsum14_18 (le_of_lt hgap)) (dA + D_tail)
    exact lt_of_lt_of_le h1 (le_trans hcomb (le_of_lt hrtop_lo))
  have h_top_lt_pq : q * p_top < p * q_top := by
    have hlt : (p_top : R) * ofRat (q_top : Rat)⁻¹ < (p : R) * ofRat (q : Rat)⁻¹ := hrtop_hi
    have hmul := r_mul_lt_mul_of_pos_right (r_mul_lt_mul_of_pos_right hlt (r_natCast_pos hq_top_pos))
      (r_natCast_pos hq)
    have hinv_t : ofRat (q_top : Rat)⁻¹ * (q_top : R) = 1 := by
      change ofRat (q_top : Rat)⁻¹ * ofRat (q_top : Rat) = ofRat 1
      rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
        rat_not_le_of_lt (rat_natCast_pos hq_top_pos) (by rw [h]; exact Rat.le_refl))]
    have hinv_q : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
      change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
      rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
        rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
    have hL : (p_top : R) * ofRat (q_top : Rat)⁻¹ * (q_top : R) * (q : R) = ((q * p_top : Nat) : R) := by
      rw [mul_assoc (p_top : R) (ofRat (q_top : Rat)⁻¹) (q_top : R), hinv_t, mul_one,
          mul_comm (p_top : R) (q : R), ← r_natCast_mul]
    have hR : (p : R) * ofRat (q : Rat)⁻¹ * (q_top : R) * (q : R) = ((p * q_top : Nat) : R) := by
      rw [mul_assoc (p : R) (ofRat (q : Rat)⁻¹) (q_top : R),
          mul_comm (ofRat (q : Rat)⁻¹) (q_top : R),
          ← mul_assoc (p : R) (q_top : R) (ofRat (q : Rat)⁻¹),
          mul_assoc ((p : R) * (q_top : R)) (ofRat (q : Rat)⁻¹) (q : R),
          hinv_q, mul_one, ← r_natCast_mul]
    rw [hL, hR] at hmul
    exact Classical.byContradiction fun hnot =>
      not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
  -- BoxCoverable constant C_A for (pA, qA)
  obtain ⟨CA, hCA_pos, hCA_cov⟩ := hA pA qA hpA_pos hqA_pos hrA_lo
  -- Choose C = (p + 3) * q * q_top so exponent decay beats (N + 3)^p * 2^N
  let C : Nat := (p + 3) * q * q_top
  obtain ⟨KC, hKC⟩ := hsuper C
  obtain ⟨K1, hK1⟩ := hsuper 1
  let K0 : Nat := max (max KC K1) 3
  -- Constant upper bound B_lam for first K1 terms lam i ^ (pi i / qi i)
  obtain ⟨MLam, hMLam⟩ := archimedean (finSum (fun i => lam i) K1)
  have hlam_bound_K1 : ∀ i, i < K1 → lam i ≤ ((max 1 MLam : Nat) : R) := fun i hi => by
    have h1 : lam i ≤ finSum lam K1 := by
      clear hCA_cov
      have hgen : ∀ K : Nat, i < K → lam i ≤ finSum lam K := by
        intro K hK
        induction K with
        | zero => exact False.elim (Nat.not_lt_zero i hK)
        | succ m ih =>
          rw [finSum_succ]
          by_cases him : i = m
          · subst him
            have := add_le_add_left (finSum_nonneg (fun j => le_of_lt (hlam j)) i) (lam i)
            rwa [add_zero, add_comm] at this
          · have := add_le_add_left (le_of_lt (hlam m)) (finSum lam m)
            rw [add_zero] at this
            exact le_trans (ih (by omega)) this
      exact hgen K1 hi
    have h2 : finSum lam K1 ≤ ((max 1 MLam : Nat) : R) :=
      le_of_lt (lt_of_lt_of_le hMLam (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_max_right 1 MLam))))
    exact le_trans h1 h2
  let Mlam : Nat := max 1 MLam
  let Pmax : Nat := finMaxNat K1 (fun i => pi i / qi i + 1)
  let B_lam : R := ((Mlam : R) ^ (K1 * Pmax))
  have hB_lam_pos : 0 < B_lam := pow_pos (r_natCast_pos (by omega : 0 < Mlam)) _
  -- Combined constant M_const = 1 + C_A_ub * B_lam
  obtain ⟨MCA, hMCA⟩ := archimedean CA
  have hCA_ub : CA ≤ ((MCA + 1 : Nat) : R) :=
    le_of_lt (lt_of_lt_of_le hMCA (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
  have hCA_ub_pos : 0 < ((MCA + 1 : Nat) : R) := r_natCast_pos (by omega)
  let K_pref : R := ((MCA + 1 : Nat) : R) * B_lam
  have hK_pref_pos : 0 < K_pref := mul_pos hCA_ub_pos hB_lam_pos
  obtain ⟨MK, hMK⟩ := archimedean K_pref
  have hMK_pos : 0 < ((MK + 1 : Nat) : R) := r_natCast_pos (by omega)
  let eps_k : R := eps * ofRat (((MK + 1 : Nat) : Rat)⁻¹)
  have heps_k : 0 < eps_k := mul_pos heps (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
  obtain ⟨n1, hn1⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps_k heps_k
  -- Also ensure (N + 3) * 2^(-C*N) ≤ delta
  obtain ⟨n2, hn2⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one delta hdelta
  let k_mul : Nat := max K0 (max n1 n2) + 1
  let N : Nat := k_mul * q * q_top
  have hN_ge_K0 : K0 ≤ N := by
    have hqqt : 1 ≤ q * q_top := Nat.mul_pos hq hq_top_pos
    have hk : K0 ≤ k_mul := by omega
    have hmul := Nat.mul_le_mul_left k_mul hqqt
    rw [Nat.mul_one] at hmul
    dsimp [N]; rw [Nat.mul_assoc]
    exact Nat.le_trans hk hmul
  have hN_ge_KC : KC ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_left KC K1) (Nat.le_max_left _ 3)) hN_ge_K0
  have hN_ge_K1 : K1 ≤ N := Nat.le_trans (Nat.le_trans (Nat.le_max_right KC K1) (Nat.le_max_left _ 3)) hN_ge_K0
  have hN_ge_3 : 3 ≤ N := Nat.le_trans (Nat.le_max_right _ 3) hN_ge_K0
  have hN_ge_n1 : n1 ≤ N := by
    have hqqt : 1 ≤ q * q_top := Nat.mul_pos hq hq_top_pos
    have hk : n1 ≤ k_mul := Nat.le_trans (Nat.le_max_left n1 n2) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
    have hmul := Nat.mul_le_mul_left k_mul hqqt
    rw [Nat.mul_one] at hmul
    dsimp [N]; rw [Nat.mul_assoc]
    exact Nat.le_trans hk hmul
  have hN_ge_n2 : n2 ≤ N := by
    have hqqt : 1 ≤ q * q_top := Nat.mul_pos hq hq_top_pos
    have hk : n2 ≤ k_mul := Nat.le_trans (Nat.le_max_right n1 n2) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))
    have hmul := Nat.mul_le_mul_left k_mul hqqt
    rw [Nat.mul_one] at hmul
    dsimp [N]; rw [Nat.mul_assoc]
    exact Nat.le_trans hk hmul
  -- Tail sum bound: ∑_{i ≥ N} lam i ≤ 2 * 2^(-C * N)
  have hlam_k_le : ∀ k : Nat, N ≤ k → lam k ≤ (ofRat (2 : Rat)⁻¹) ^ (C * k) := fun k hk => by
    have hCk := hKC k (Nat.le_trans hN_ge_KC hk)
    have h2pos : 0 < ((2 ^ (C * k) : Nat) : R) := r_natCast_pos (Nat.pow_pos (by omega))
    have hinv : ((2 ^ (C * k) : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ (C * k) = 1 := by
      rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          r_two_mul_half_inv, r_one_pow]
    rw [← hinv] at hCk
    exact Classical.byContradiction fun hnot => by
      have hlt := mul_lt_mul_of_pos_left (not_le.mp hnot) h2pos
      rw [mul_comm ((2 ^ (C * k) : Nat) : R) (lam k)] at hlt
      exact not_le.mpr hlt hCk
  have htail_sum_le : ∀ x : Nat → R, (∀ i, CantorSet (lam i) (alpha i) (x i)) →
      ∀ s : R, HasSum x s →
      0 ≤ s - finSum x N ∧ s - finSum x N ≤ 2 * (ofRat (2 : Rat)⁻¹) ^ (C * N) := fun x hx s hs => by
    have hx_bounds : ∀ i, 0 ≤ x i ∧ x i ≤ lam i := fun i =>
      CantorSet_bounds (le_of_lt (hlam i)) (le_of_lt (ha i).1) (ha i).2 (hx i)
    have hsh := hasSum_shift hs N
    constructor
    · exact hasSum_nonneg (fun k => (hx_bounds (N + k)).1) hsh
    · have hle : ∀ k, x (N + k) ≤ 2 * (ofRat (2 : Rat)⁻¹) ^ (C * N) *
          (1 - ofRat (2 : Rat)⁻¹) * (ofRat (2 : Rat)⁻¹) ^ k := fun k => by
        have h1 : x (N + k) ≤ (ofRat (2 : Rat)⁻¹) ^ (C * (N + k)) :=
          le_trans (hx_bounds (N + k)).2 (hlam_k_le (N + k) (Nat.le_add_right N k))
        have hC_ge1 : 1 ≤ C := Nat.mul_pos (Nat.mul_pos (by omega) hq) hq_top_pos
        have hexp : C * N + k ≤ C * (N + k) := by
          rw [Nat.mul_add]
          have : k ≤ C * k := Nat.le_mul_of_pos_left k hC_ge1
          omega
        have h2 := r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hexp
        have h12 : 2 * (ofRat (2 : Rat)⁻¹) ^ (C * N) *
            (1 - ofRat (2 : Rat)⁻¹) * (ofRat (2 : Rat)⁻¹) ^ k =
            (ofRat (2 : Rat)⁻¹) ^ (C * N + k) := by
          have hsub : 1 - ofRat (2 : Rat)⁻¹ = ofRat (2 : Rat)⁻¹ := by
            have h1R : (1 : R) = ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹ := by
              change ofRat 1 = ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹
              rw [ofRat_add]
              apply congrArg ofRat
              have h : (2 : Rat)⁻¹ + (2 : Rat)⁻¹ = ((1 : Rat) + 1) * (2 : Rat)⁻¹ := by
                rw [Rat.add_mul, Rat.one_mul]
              rw [h, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
            rw [h1R, sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
          rw [hsub, pow_add, mul_assoc 2 ((ofRat (2 : Rat)⁻¹) ^ (C * N)) (ofRat (2 : Rat)⁻¹),
              mul_comm ((ofRat (2 : Rat)⁻¹) ^ (C * N)) (ofRat (2 : Rat)⁻¹),
              ← mul_assoc 2 (ofRat (2 : Rat)⁻¹) ((ofRat (2 : Rat)⁻¹) ^ (C * N)),
              r_two_mul_half_inv, one_mul]
        rw [h12]
        exact le_trans h1 h2
      exact hasSum_le hle hsh (geom_hasSum r_half_nonneg r_half_lt_one)
  -- Scale t = 2^(-C * N)
  let t : R := (ofRat (2 : Rat)⁻¹) ^ (C * N)
  have ht_pos : 0 < t := pow_pos r_half_pos _
  have ht_le_one : t ≤ 1 := by
    rw [← r_one_pow (C * N)]
    exact pow_le_pow_left r_half_nonneg (le_of_lt r_half_lt_one) _
  -- Cover A at scale t
  obtain ⟨M_A, a_A, len_A, hMA_pos, hlenA0, hlenA_le, hAcov, hMA_bound⟩ := hCA_cov t ht_pos ht_le_one
  -- Minimal m_i for each i < N such that lam i * alpha i ^ (m_i) ≤ t
  have hex_mi : ∀ i : Nat, ∃ mi : Nat, lam i * (alpha i) ^ mi ≤ t ∧
      (0 < mi → t < lam i * (alpha i) ^ (mi - 1)) := fun i => by
    obtain ⟨ML, hML⟩ := archimedean (lam i)
    have hML_pos : 0 < ((ML + 1 : Nat) : R) := r_natCast_pos (by omega)
    let target := t * ofRat (((ML + 1 : Nat) : Rat)⁻¹)
    have htarget : 0 < target := mul_pos ht_pos (ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos (by omega))))
    obtain ⟨K_m, hKm⟩ := r_pow_lt_of_lt_one (le_of_lt (ha i).1) (ha i).2 target htarget
    let P : Nat → Prop := fun m => lam i * (alpha i) ^ m ≤ t
    have hex_P : ∃ m, m ≤ K_m ∧ P m := ⟨K_m, Nat.le_refl K_m, by
      dsimp [P]
      have h1 := mul_le_mul_of_nonneg_right
        (le_of_lt (lt_of_lt_of_le hML (ofRat_le.mpr (rat_natCast_le_natCast (by omega : ML ≤ ML + 1)))))
        (pow_nonneg (le_of_lt (ha i).1) K_m)
      have h2 := mul_lt_mul_of_pos_left (hKm K_m (Nat.le_refl K_m)) hML_pos
      have heq : ((ML + 1 : Nat) : R) * target = t := by
        dsimp [target]; rw [mul_comm t _, ← mul_assoc]
        have hinv : ((ML + 1 : Nat) : R) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((ML + 1 : Nat) : Rat) * ofRat (((ML + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < ML + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact le_of_lt (lt_of_le_of_lt h1 h2)⟩
    let mi := minBelow P K_m
    have hmi := minBelow_spec P K_m hex_P
    refine ⟨mi, hmi.2.1, fun hpos => ?_⟩
    have hnot := hmi.2.2 (mi - 1) (by dsimp [mi]; omega)
    exact not_le.mp hnot
  let mi : Nat → Nat := fun i => Classical.choose (hex_mi i)
  have hmi : ∀ i, lam i * (alpha i) ^ (mi i) ≤ t ∧
      (0 < mi i → t < lam i * (alpha i) ^ (mi i - 1)) :=
    fun i => Classical.choose_spec (hex_mi i)
  let M_tail_bits : Nat := sumOff mi N
  let M_tail : Nat := 2 ^ M_tail_bits
  let M_tot : Nat := M_A * M_tail
  let L_len : R := ((N + 3 : Nat) : R) * t
  have hL_len_pos : 0 < L_len := mul_pos (r_natCast_pos (by omega)) ht_pos
  have hL_len_le_delta : L_len ≤ delta := by
    dsimp [L_len, t]
    have hN3_le : ((N + 3 : Nat) : R) ≤ ((2 ^ N : Nat) : R) :=
      ofRat_le.mpr (rat_natCast_le_natCast (nat_add3_le_pow2 hN_ge_3))
    have h1 := mul_le_mul_of_nonneg_right hN3_le (pow_nonneg r_half_nonneg (C * N))
    have hC_ge2 : 2 ≤ C := by
      dsimp [C]
      have hq2 : 1 ≤ q * q_top := Nat.mul_pos hq hq_top_pos
      have hp2 : 2 ≤ p + 3 := by omega
      have hm := Nat.mul_le_mul hp2 hq2
      rw [Nat.mul_one] at hm
      exact Nat.le_trans hm (Nat.le_of_eq (Nat.mul_assoc (p + 3) q q_top).symm)
    have hCN_split : C * N = N + (C - 1) * N := by
      have hC1 : C = 1 + (C - 1) := by omega
      have h1_eq : (1 + (C - 1)) * N = N + (C - 1) * N := by rw [Nat.add_mul, Nat.one_mul]
      rw [← h1_eq, ← hC1]
    have h1' : ((N + 3 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ (C * N) ≤ (ofRat (2 : Rat)⁻¹) ^ ((C - 1) * N) := by
      refine le_trans h1 ?_
      rw [hCN_split, pow_add, ← mul_assoc ((2 ^ N : Nat) : R) _ _,
          r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          r_two_mul_half_inv, r_one_pow, one_mul]
      exact le_refl _
    have hCN_ge_N : N ≤ (C - 1) * N := Nat.le_mul_of_pos_left N (by omega)
    have hn2_le : n2 ≤ (C - 1) * N := Nat.le_trans hN_ge_n2 hCN_ge_N
    exact le_trans h1' (le_of_lt (hn2 ((C - 1) * N) hn2_le))
  -- Total cover interval endpoints indexed by n < M_tot: n = jA * M_tail + jB
  let slice : Nat → Nat → Nat → Bool := fun j i t_bit => bitsOfNat j (sumOff mi i + t_bit)
  let b_start : Nat → R := fun n =>
    let jA := n / M_tail
    let jB := n % M_tail
    a_A jA + finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N
  let a_cov : Nat → R := fun n => if n < M_tot then b_start n else 0
  let b_cov : Nat → R := fun n => if n < M_tot then b_start n + L_len else 0
  -- Uniform u_cov for each n < M_tot
  let E_base : Nat := C * k_mul * q_top
  let u_val : R := ((N + 3 : Nat) : R) ^ p * (ofRat (2 : Rat)⁻¹) ^ (E_base * p)
  have hu_val_pos : 0 < u_val :=
    mul_pos (pow_pos (r_natCast_pos (by omega)) p) (pow_pos r_half_pos _)
  let u_cov : Nat → R := fun n => if n < M_tot then u_val else 0
  have hCN_eq : C * N = E_base * q := by
    dsimp [E_base, N]; ac_rfl
  have hL_pow_le : L_len ^ p ≤ u_val ^ q := by
    dsimp [L_len, t, u_val]
    rw [r_pow_mul, r_pow_mul]
    have h1N3 : (1 : R) ≤ ((N + 3 : Nat) : R) ^ p := by
      rw [← r_one_pow p]
      refine pow_le_pow_left r_zero_le_one ?_ p
      change ((1 : Nat) : R) ≤ ((N + 3 : Nat) : R)
      exact ofRat_le.mpr (rat_natCast_le_natCast (by omega))
    have hN3_le := r_pow_le_self_of_one_le h1N3 hq
    have h2_eq : (ofRat (2 : Rat)⁻¹ ^ (C * N)) ^ p = (ofRat (2 : Rat)⁻¹ ^ (E_base * p)) ^ q := by
      rw [← pow_mul, ← pow_mul, hCN_eq]
      apply congrArg ((ofRat (2 : Rat)⁻¹) ^ ·)
      ac_rfl
    rw [h2_eq]
    exact mul_le_mul_of_nonneg_right hN3_le (pow_nonneg (pow_nonneg r_half_nonneg _) q)
  -- Check coverage of A + CantorSumSet alpha lam
  have hcov_all : ∀ y : R, (∃ xA xB, A xA ∧ CantorSumSet alpha lam xB ∧ y = xA + xB) →
      ∃ n, a_cov n ≤ y ∧ y ≤ b_cov n := by
    intro y ⟨xA, xB, hxA, ⟨x, hx_mem, hx_sum⟩, hy_eq⟩
    obtain ⟨jA, hjA_lt, hjA_lo, hjA_hi⟩ := hAcov xA hxA
    have hex_s : ∀ i : Nat, ∃ si : Nat → Bool, CantorTerm (lam i) (alpha i) si |> (HasSum · (x i)) :=
      fun i => hx_mem i
    let si : Nat → Nat → Bool := fun i => Classical.choose (hex_s i)
    have hsi : ∀ i, HasSum (CantorTerm (lam i) (alpha i) (si i)) (x i) :=
      fun i => Classical.choose_spec (hex_s i)
    let jB : Nat := finSumNat N (fun i => natOfBits (mi i) (si i) * 2 ^ (sumOff mi i))
    have hjB_lt : jB < M_tail := by
      dsimp [jB, M_tail, M_tail_bits]
      have hgen : ∀ K : Nat, finSumNat K (fun i => natOfBits (mi i) (si i) * 2 ^ (sumOff mi i)) <
          2 ^ (sumOff mi K) := fun K => by
        induction K with
        | zero => simp [finSumNat, sumOff]
        | succ k ih =>
          dsimp [finSumNat, sumOff]
          have hbit := natOfBits_lt (mi k) (si k)
          rw [Nat.pow_add, Nat.mul_comm (2 ^ sumOff mi k) (2 ^ mi k)]
          have hstep : natOfBits (mi k) (si k) + 1 ≤ 2 ^ mi k := hbit
          have h1 : finSumNat k (fun i => natOfBits (mi i) (si i) * 2 ^ sumOff mi i) +
              natOfBits (mi k) (si k) * 2 ^ sumOff mi k <
              (natOfBits (mi k) (si k) + 1) * 2 ^ sumOff mi k := by
            rw [Nat.add_mul, Nat.one_mul,
                Nat.add_comm (natOfBits (mi k) (si k) * 2 ^ sumOff mi k) (2 ^ sumOff mi k)]
            exact Nat.add_lt_add_right ih _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hstep)
      exact hgen N
    have hslice_eq : ∀ i, i < N → ∀ t_bit, t_bit < mi i → slice jB i t_bit = si i t_bit := by
      intro i hi t_bit ht_bit
      dsimp [slice, jB]
      have hlow : ∀ m : Nat, finSumNat m (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) < 2 ^ sumOff mi m := by
        intro m
        induction m with
        | zero => simp [finSumNat, sumOff]
        | succ k ih =>
          dsimp [finSumNat, sumOff]
          have hbit := natOfBits_lt (mi k) (si k)
          rw [Nat.pow_add, Nat.mul_comm (2 ^ sumOff mi k) (2 ^ mi k)]
          have h1 : finSumNat k (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
              natOfBits (mi k) (si k) * 2 ^ sumOff mi k <
              (natOfBits (mi k) (si k) + 1) * 2 ^ sumOff mi k := by
            rw [Nat.add_mul, Nat.one_mul,
                Nat.add_comm (natOfBits (mi k) (si k) * 2 ^ sumOff mi k) (2 ^ sumOff mi k)]
            exact Nat.add_lt_add_right ih _
          exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right _ hbit)
      have hjB_decomp : ∀ K : Nat, i < K →
          ∃ hi_part : Nat,
            finSumNat K (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) =
            finSumNat i (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
              natOfBits (mi i) (si i) * 2 ^ sumOff mi i +
              hi_part * 2 ^ (sumOff mi i + mi i) := by
        intro K hK
        induction K with
        | zero => exact False.elim (Nat.not_lt_zero i hK)
        | succ k ih =>
          dsimp [finSumNat]
          by_cases hik : i = k
          · subst hik; exact ⟨0, by simp⟩
          · obtain ⟨hp, hpk⟩ := ih (by omega)
            have hk_ge : sumOff mi i + mi i ≤ sumOff mi k := by
              change sumOff mi (i + 1) ≤ sumOff mi k
              exact sumOff_mono (by omega)
            have hdvd : 2 ^ (sumOff mi i + mi i) ∣ 2 ^ sumOff mi k :=
              Nat.pow_dvd_pow 2 hk_ge
            obtain ⟨q_pow, hqp⟩ := hdvd
            refine ⟨hp + natOfBits (mi k) (si k) * q_pow, ?_⟩
            rw [hpk, hqp, Nat.add_mul]
            have hrearr : natOfBits (mi k) (si k) * (2 ^ (sumOff mi i + mi i) * q_pow) =
                (natOfBits (mi k) (si k) * q_pow) * 2 ^ (sumOff mi i + mi i) := by ac_rfl
            rw [hrearr]
            omega
      obtain ⟨hi_part, hdecomp⟩ := hjB_decomp N hi
      rw [hdecomp]
      dsimp [bitsOfNat]
      have hexp : sumOff mi i + t_bit < sumOff mi i + mi i := by omega
      have hhi_eq : hi_part * 2 ^ (sumOff mi i + mi i) =
          (hi_part * 2 ^ (mi i - t_bit)) * 2 ^ (sumOff mi i + t_bit) := by
        have hsp : sumOff mi i + mi i = (sumOff mi i + t_bit) + (mi i - t_bit) := by omega
        rw [hsp, Nat.pow_add]; ac_rfl
      have hhi_even : 2 ∣ hi_part * 2 ^ (mi i - t_bit) := by
        have hpos : 0 < mi i - t_bit := by omega
        rw [show mi i - t_bit = (mi i - t_bit - 1) + 1 by omega, Nat.pow_succ]
        exact ⟨hi_part * 2 ^ (mi i - t_bit - 1), by ac_rfl⟩
      have hdiv_all :
          (finSumNat i (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
            natOfBits (mi i) (si i) * 2 ^ sumOff mi i +
            hi_part * 2 ^ (sumOff mi i + mi i)) / 2 ^ (sumOff mi i + t_bit) =
          (finSumNat i (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
            natOfBits (mi i) (si i) * 2 ^ sumOff mi i) / 2 ^ (sumOff mi i + t_bit) +
            hi_part * 2 ^ (mi i - t_bit) := by
        rw [hhi_eq, Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega))]
      have hlow_div :
          (finSumNat i (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
            natOfBits (mi i) (si i) * 2 ^ sumOff mi i) / 2 ^ (sumOff mi i + t_bit) =
          natOfBits (mi i) (si i) / 2 ^ t_bit := by
        rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
        have h1 : (finSumNat i (fun r => natOfBits (mi r) (si r) * 2 ^ sumOff mi r) +
            natOfBits (mi i) (si i) * 2 ^ sumOff mi i) / 2 ^ sumOff mi i =
            natOfBits (mi i) (si i) := by
          rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by omega)),
              Nat.div_eq_of_lt (hlow i), Nat.zero_add]
        rw [h1]
      rw [hdiv_all, hlow_div]
      obtain ⟨w, hw⟩ := hhi_even
      rw [hw, Nat.add_mul_mod_self_left]
      exact bitsOfNat_natOfBits (mi i) (si i) t_bit ht_bit
    let n := jA * M_tail + jB
    have hn_lt : n < M_tot := by
      dsimp [n, M_tot]
      have h1 : jA * M_tail + jB < (jA + 1) * M_tail := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left hjB_lt _
      exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right M_tail hjA_lt)
    have hn_div : n / M_tail = jA := by
      dsimp [n, M_tail]
      rw [Nat.mul_comm jA (2 ^ M_tail_bits),
          Nat.mul_add_div (Nat.pow_pos (by omega : 0 < 2)) jA jB,
          Nat.div_eq_of_lt hjB_lt, Nat.add_zero]
    have hn_mod : n % M_tail = jB := by
      dsimp [n, M_tail]
      rw [Nat.mul_comm jA (2 ^ M_tail_bits), Nat.mul_add_mod, Nat.mod_eq_of_lt hjB_lt]
    have hx_prefix_bounds :
        0 ≤ finSum x N - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N ∧
        finSum x N - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N ≤
          ((N : Nat) : R) * t := by
      have hfin_eq : finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N =
          finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (si i)) (mi i)) N :=
        finSum_eq_of_lt (fun i hi => finSum_eq_of_lt (fun t_bit ht_bit => by
          dsimp [CantorTerm]; rw [hslice_eq i hi t_bit ht_bit]))
      rw [hfin_eq, r_finSum_sub]
      constructor
      · exact finSum_nonneg (fun i =>
          (cantorMap_tail_bound (le_of_lt (hlam i)) (le_of_lt (ha i).1) (ha i).2 (hsi i) (mi i)).1) N
      · have hle_term : ∀ i, x i - finSum (CantorTerm (lam i) (alpha i) (si i)) (mi i) ≤ t := fun i =>
          le_trans (cantorMap_tail_bound (le_of_lt (hlam i)) (le_of_lt (ha i).1) (ha i).2 (hsi i) (mi i)).2
            (hmi i).1
        rw [← r_finSum_const t N]
        exact finSum_le_finSum hle_term N
    have htail_xB := htail_sum_le x hx_mem xB hx_sum
    have hxB_diff_lo : 0 ≤ xB - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N := by
      have heq : xB - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N =
          (xB - finSum x N) + (finSum x N - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc xB _ _,
            ← add_assoc (-finSum x N) (finSum x N) _, neg_add_cancel, zero_add]
      rw [heq]; exact r_add_nonneg htail_xB.1 hx_prefix_bounds.1
    have hxB_diff_hi : xB - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N ≤
        ((N + 2 : Nat) : R) * t := by
      have heq : xB - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N =
          (xB - finSum x N) + (finSum x N - finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N) := by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc xB _ _,
            ← add_assoc (-finSum x N) (finSum x N) _, neg_add_cancel, zero_add]
      rw [heq]
      have hcomb := add_le_add htail_xB.2 hx_prefix_bounds.2
      have hsum_t : 2 * t + (N : R) * t = ((N + 2 : Nat) : R) * t := by
        have h2N : (2 : R) + (N : R) = ((N + 2 : Nat) : R) := by
          rw [add_comm (2 : R) (N : R), show (2 : R) = ((2 : Nat) : R) from rfl, ← r_natCast_add N 2]
        rw [← add_mul, h2N]
      rwa [hsum_t] at hcomb
    refine ⟨n, ?_, ?_⟩
    · dsimp [a_cov, b_start]; simp only [hn_lt, ite_true, hn_div, hn_mod]
      rw [hy_eq]
      have hB_ge : finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N ≤ xB := by
        have := add_le_add_left hxB_diff_lo
          (finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N)
        rwa [add_zero, add_comm _ (xB - _), r_one_sub_add_cancel] at this
      exact add_le_add hjA_lo hB_ge
    · dsimp [b_cov, b_start]; simp only [hn_lt, ite_true, hn_div, hn_mod]
      rw [hy_eq]
      have hA_le : xA ≤ a_A jA + t := le_trans hjA_hi (add_le_add_left hlenA_le (a_A jA))
      have hB_le : xB ≤ finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N +
          ((N + 2 : Nat) : R) * t := by
        have := add_le_add_left hxB_diff_hi
          (finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N)
        rwa [add_comm (finSum _ N) (xB - _), r_one_sub_add_cancel] at this
      have hcomb := add_le_add hA_le hB_le
      have heq_rhs : (a_A jA + t) +
          (finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N +
            ((N + 2 : Nat) : R) * t) =
          a_A jA + finSum (fun i => finSum (CantorTerm (lam i) (alpha i) (slice jB i)) (mi i)) N + L_len := by
        dsimp [L_len]
        have hN3 : t + ((N + 2 : Nat) : R) * t = ((N + 3 : Nat) : R) * t := by
          have h1N : ((1 : Nat) : R) + ((N + 2 : Nat) : R) = ((N + 3 : Nat) : R) := by
            rw [← r_natCast_add 1 (N + 2), show 1 + (N + 2) = N + 3 by omega]
          have hmul : (((1 : Nat) : R) + ((N + 2 : Nat) : R)) * t = t + ((N + 2 : Nat) : R) * t := by
            rw [add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
          rw [← hmul, h1N]
        rw [add_assoc (a_A jA) t _, ← add_assoc t _ _, add_comm t (finSum _ N),
            add_assoc (finSum _ N) t _, hN3, ← add_assoc (a_A jA) _ _]
      rwa [heq_rhs] at hcomb
  -- Finally bound M_tot * u_val < eps using Q_tot = qA * Q * q_top
  have hsum_u_lt : finSum u_cov M_tot < eps := by
    have hconst : finSum u_cov M_tot = (M_tot : R) * u_val := by
      have hgen : ∀ K : Nat, K ≤ M_tot → finSum u_cov K = (K : R) * u_val := fun K hK => by
        induction K with
        | zero => change 0 = ((0 : Nat) : R) * u_val; rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul]
        | succ k ih =>
          rw [finSum_succ, ih (by omega), r_natCast_add, add_mul,
              show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
          dsimp [u_cov]; simp [show k < M_tot by omega]
      exact hgen M_tot (Nat.le_refl M_tot)
    rw [hconst]
    let Q := finProdNat N qi
    have hQ_pos : 0 < Q := finProdNat_pos N qi (fun i _ => (hpi_qi i).2.1)
    let Q_tot : Nat := qA * Q * q_top
    have hQ_tot_pos : 0 < Q_tot := Nat.mul_pos (Nat.mul_pos hqA_pos hQ_pos) hq_top_pos
    -- Bound each (2 ^ mi i) ^ qi i
    have h2mi_bound : ∀ i : Nat, i < N →
        ((2 ^ (mi i) : Nat) : R) ^ (qi i) ≤
        ((2 ^ (qi i) : Nat) : R) *
          (if i < K1 then ((Mlam : R) ^ (pi i)) else 1) *
          ((2 ^ (C * N) : Nat) : R) ^ (pi i) := fun i hi => by
      have h2qi_pos : 0 < ((2 ^ (qi i) : Nat) : R) := r_natCast_pos (Nat.pow_pos (by omega))
      have h2CN_inv : ((2 ^ (C * N) : Nat) : R) * t = 1 := by
        dsimp [t]
        rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
            r_two_mul_half_inv, r_one_pow]
      by_cases hmi0 : mi i = 0
      · rw [hmi0, Nat.pow_zero]
        change (1 : R) ^ (qi i) ≤ _
        rw [r_one_pow]
        have h1_2qi : (1 : R) ≤ ((2 ^ (qi i) : Nat) : R) :=
          ofRat_le.mpr (rat_natCast_le_natCast (Nat.pow_pos (by omega)))
        have h1_lam : (1 : R) ≤ if i < K1 then ((Mlam : R) ^ (pi i)) else 1 := by
          split
          · have h1M : (1 : R) ≤ (Mlam : R) := by
              change ((1 : Nat) : R) ≤ (Mlam : R)
              exact ofRat_le.mpr (rat_natCast_le_natCast (by omega))
            rw [← r_one_pow (pi i)]
            exact pow_le_pow_left r_zero_le_one h1M (pi i)
          · exact le_refl 1
        have h1_2CN : (1 : R) ≤ ((2 ^ (C * N) : Nat) : R) ^ (pi i) := by
          rw [← r_natCast_pow (2 ^ (C * N)) (pi i)]
          exact ofRat_le.mpr (rat_natCast_le_natCast (Nat.pow_pos (Nat.pow_pos (by omega))))
        have h12 := mul_le_mul_of_nonneg_left h1_lam (le_of_lt h2qi_pos)
        rw [mul_one] at h12
        have h123 := mul_le_mul_of_nonneg_left h1_2CN (le_trans (le_of_lt r_zero_lt_one) (le_trans h1_2qi h12))
        rw [mul_one] at h123
        exact le_trans h1_2qi (le_trans h12 h123)
      · have hmi_pos : 0 < mi i := Nat.pos_of_ne_zero hmi0
        have ht_lt := (hmi i).2 hmi_pos
        have hcd := (hpi_qi i).2.2.1
        have hdim_lt : ((2 ^ (qi i) : Nat) : R) * (alpha i) ^ (pi i) < 1 :=
          (hd i).1 (pi i) (qi i) (hpi_qi i).1 (hpi_qi i).2.1 hcd
        have h2a_pow : ((2 ^ (mi i - 1) : Nat) : R) ^ (qi i) * ((alpha i) ^ (mi i - 1)) ^ (pi i) ≤ 1 := by
          rw [r_natCast_pow, ← pow_mul, Nat.mul_comm (mi i - 1) (qi i), pow_mul,
              ← pow_mul (alpha i) (mi i - 1) (pi i), Nat.mul_comm (mi i - 1) (pi i),
              pow_mul (alpha i) (pi i) (mi i - 1), ← r_pow_mul, ← r_natCast_pow]
          rw [← r_one_pow (mi i - 1)]
          exact pow_le_pow_left (mul_nonneg (r_natCast_nonneg _) (pow_nonneg (le_of_lt (ha i).1) _))
            (le_of_lt hdim_lt) (mi i - 1)
        have hlam_pow_le : (lam i) ^ (pi i) ≤ if i < K1 then ((Mlam : R) ^ (pi i)) else 1 := by
          split
          · rename_i hltK1
            exact pow_le_pow_left (le_of_lt (hlam i)) (hlam_bound_K1 i hltK1) (pi i)
          · rename_i hgeK1
            have hK1_le : lam i * ((2 ^ (1 * i) : Nat) : R) ≤ 1 := hK1 i (by omega)
            have h2ge1 : (1 : R) ≤ ((2 ^ (1 * i) : Nat) : R) :=
              ofRat_le.mpr (rat_natCast_le_natCast (Nat.pow_pos (by omega)))
            have hlam_le1 : lam i ≤ 1 := by
              have h1 : lam i * 1 ≤ lam i * ((2 ^ (1 * i) : Nat) : R) :=
                mul_le_mul_of_nonneg_left h2ge1 (le_of_lt (hlam i))
              rw [mul_one] at h1
              exact le_trans h1 hK1_le
            rw [← r_one_pow (pi i)]
            exact pow_le_pow_left (le_of_lt (hlam i)) hlam_le1 (pi i)
        have h1 : ((2 ^ (mi i - 1) : Nat) : R) ^ (qi i) * t ^ (pi i) ≤
            (lam i) ^ (pi i) := by
          have hpow_t : t ^ (pi i) ≤ (lam i * (alpha i) ^ (mi i - 1)) ^ (pi i) :=
            pow_le_pow_left (le_of_lt ht_pos) (le_of_lt ht_lt) (pi i)
          rw [r_pow_mul] at hpow_t
          have hmul1 := mul_le_mul_of_nonneg_left hpow_t
            (pow_nonneg (r_natCast_nonneg (2 ^ (mi i - 1))) (qi i))
          have hrearr1 : ((2 ^ (mi i - 1) : Nat) : R) ^ (qi i) * ((lam i) ^ (pi i) * ((alpha i) ^ (mi i - 1)) ^ (pi i)) =
              (lam i) ^ (pi i) * (((2 ^ (mi i - 1) : Nat) : R) ^ (qi i) * ((alpha i) ^ (mi i - 1)) ^ (pi i)) := by ac_rfl
          rw [hrearr1] at hmul1
          have hmul2 := mul_le_mul_of_nonneg_left h2a_pow (pow_nonneg (le_of_lt (hlam i)) (pi i))
          rw [mul_one] at hmul2
          exact le_trans hmul1 hmul2
        have hmul_c := mul_le_mul_of_nonneg_right
          (le_trans h1 hlam_pow_le) (pow_nonneg (r_natCast_nonneg (2 ^ (C * N))) (pi i))
        have ht_inv_pow : t ^ (pi i) * ((2 ^ (C * N) : Nat) : R) ^ (pi i) = 1 := by
          rw [← r_pow_mul, mul_comm t _, h2CN_inv, r_one_pow]
        rw [mul_assoc, ht_inv_pow, mul_one] at hmul_c
        have hmul_2qi := mul_le_mul_of_nonneg_left hmul_c (le_of_lt h2qi_pos)
        have hmi_eq : ((2 ^ (mi i) : Nat) : R) ^ (qi i) =
            ((2 ^ (qi i) : Nat) : R) * ((2 ^ (mi i - 1) : Nat) : R) ^ (qi i) := by
          have hnat : 2 ^ (mi i) = 2 ^ (mi i - 1) * 2 := by
            rw [← Nat.pow_succ]
            exact congrArg (2 ^ ·) (by omega)
          rw [hnat, r_natCast_mul, r_pow_mul, ← r_natCast_pow 2 (qi i), mul_comm]
        rw [← hmi_eq, ← mul_assoc] at hmul_2qi
        exact hmul_2qi
    have hMtail_pow_eq : (M_tail : R) ^ Q_tot =
        finProdR N (fun i => (((2 ^ (mi i) : Nat) : R) ^ (qi i)) ^ (qA * (Q / qi i) * q_top)) := by
      dsimp [M_tail, M_tail_bits]
      rw [sumOff_eq_finSumNat, r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul]
      have hfactor : finProdR N (fun i => (((2 ^ (mi i) : Nat) : R) ^ (qi i)) ^ (qA * (Q / qi i) * q_top)) =
          finProdR N (fun i => (2 : R) ^ (mi i * Q_tot)) := by
        refine finProdR_eq_of_lt N fun i hi => ?_
        rw [r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul, ← pow_mul]
        apply congrArg ((2 : R) ^ ·)
        have hdiv := finProdNat_div_eq (fun j _ => (hpi_qi j).2.1) hi
        dsimp [Q_tot]
        rw [show mi i * (qi i * (qA * (Q / qi i) * q_top)) =
            mi i * (qA * (qi i * (Q / qi i)) * q_top) by ac_rfl, hdiv]
      rw [hfactor, finProdR_two_pow, finSumNat_mul_right]
    have hprod_le : (M_tail : R) ^ Q_tot ≤
        finProdR N (fun i => (((2 ^ (qi i) : Nat) : R) *
          (if i < K1 then ((Mlam : R) ^ (pi i)) else 1) *
          ((2 ^ (C * N) : Nat) : R) ^ (pi i)) ^ (qA * (Q / qi i) * q_top)) := by
      rw [hMtail_pow_eq]
      exact finProdR_le (fun i _ => pow_nonneg (pow_nonneg (r_natCast_nonneg _) _) _)
        (fun i hi => pow_le_pow_left (pow_nonneg (r_natCast_nonneg _) _) (h2mi_bound i hi) _)
    -- Split RHS product into 3 factors
    let f1 : Nat → R := fun i => ((2 ^ (qi i) : Nat) : R) ^ (qA * (Q / qi i) * q_top)
    let f2 : Nat → R := fun i => (if i < K1 then ((Mlam : R) ^ (pi i)) else 1) ^ (qA * (Q / qi i) * q_top)
    let f3 : Nat → R := fun i => (((2 ^ (C * N) : Nat) : R) ^ (pi i)) ^ (qA * (Q / qi i) * q_top)
    have hsplit3 : finProdR N (fun i => (((2 ^ (qi i) : Nat) : R) *
        (if i < K1 then ((Mlam : R) ^ (pi i)) else 1) *
        ((2 ^ (C * N) : Nat) : R) ^ (pi i)) ^ (qA * (Q / qi i) * q_top)) =
        finProdR N f1 * finProdR N f2 * finProdR N f3 := by
      have heq1 : finProdR N (fun i => (((2 ^ (qi i) : Nat) : R) *
          (if i < K1 then ((Mlam : R) ^ (pi i)) else 1) *
          ((2 ^ (C * N) : Nat) : R) ^ (pi i)) ^ (qA * (Q / qi i) * q_top)) =
          finProdR N (fun i => (f1 i * f2 i) * f3 i) := by
        refine finProdR_eq_of_lt N fun i _ => ?_
        dsimp [f1, f2, f3]; rw [r_pow_mul, r_pow_mul]
      rw [heq1, finProdR_mul N (fun i => f1 i * f2 i) f3, finProdR_mul N f1 f2]
    have hf1_eq : finProdR N f1 = (2 : R) ^ (N * Q_tot) := by
      have heq : finProdR N f1 = finProdR N (fun _ => (2 : R) ^ Q_tot) := by
        refine finProdR_eq_of_lt N fun i hi => ?_
        dsimp [f1]
        rw [r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul]
        apply congrArg ((2 : R) ^ ·)
        have hdiv := finProdNat_div_eq (fun j _ => (hpi_qi j).2.1) hi
        dsimp [Q_tot, Q]
        rw [show qi i * (qA * (finProdNat N qi / qi i) * q_top) =
            qA * (qi i * (finProdNat N qi / qi i)) * q_top by ac_rfl, hdiv]
      rw [heq, finProdR_const, ← pow_mul, Nat.mul_comm Q_tot N]
    have hf2_le : finProdR N f2 ≤ B_lam ^ Q_tot := by
      have htail1 : ∀ i, K1 ≤ i → f2 i = 1 := fun i hi => by
        dsimp [f2]
        have hnot : ¬ (i < K1) := by omega
        simp only [hnot, ite_false]
        exact r_one_pow _
      rw [finProdR_one_tail K1 N hN_ge_K1 f2 htail1]
      have hle_each : ∀ i, i < K1 → f2 i ≤ ((Mlam : R) ^ Pmax) ^ Q_tot := fun i hi => by
        dsimp [f2]
        simp only [hi, ite_true]
        rw [← pow_mul, ← pow_mul]
        have h1M : (1 : R) ≤ (Mlam : R) := by
          change ((1 : Nat) : R) ≤ (Mlam : R)
          exact ofRat_le.mpr (rat_natCast_le_natCast (by omega))
        have hpi_le : pi i ≤ (pi i / qi i + 1) * qi i := by
          have hmod := Nat.mod_lt (pi i) (hpi_qi i).2.1
          have hdiv := Nat.div_add_mod (pi i) (qi i)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (pi i / qi i) (qi i)]
          omega
        have hltN : i < N := Nat.lt_of_lt_of_le hi hN_ge_K1
        have hdivQ := finProdNat_div_eq (fun j _ => (hpi_qi j).2.1) hltN
        have hPmax : pi i / qi i + 1 ≤ Pmax := le_finMaxNat K1 i (fun j => pi j / qi j + 1) hi
        have hexp_le : pi i * (qA * (Q / qi i) * q_top) ≤ Pmax * Q_tot := by
          have h1 : pi i * (Q / qi i) ≤ (pi i / qi i + 1) * qi i * (Q / qi i) :=
            Nat.mul_le_mul_right _ hpi_le
          rw [Nat.mul_assoc (pi i / qi i + 1) (qi i) (Q / qi i), hdivQ] at h1
          have h2 : (pi i / qi i + 1) * Q ≤ Pmax * Q := Nat.mul_le_mul_right Q hPmax
          have h3 := Nat.le_trans h1 h2
          have h4 := Nat.mul_le_mul_right (qA * q_top) h3
          have heqL : pi i * (Q / qi i) * (qA * q_top) = pi i * (qA * (Q / qi i) * q_top) := by ac_rfl
          have heqR : Pmax * Q * (qA * q_top) = Pmax * Q_tot := by
            dsimp [Q_tot]; ac_rfl
          rwa [heqL, heqR] at h4
        have hM_mono : ∀ {a b : Nat}, a ≤ b → (Mlam : R) ^ a ≤ (Mlam : R) ^ b := fun {a b} hab => by
          induction hab with
          | refl => exact le_refl _
          | @step m _ ihm =>
            rw [pow_succ]
            have h := mul_le_mul_of_nonneg_left h1M (pow_nonneg (r_natCast_nonneg Mlam) m)
            rw [mul_one] at h
            exact le_trans ihm h
        exact hM_mono hexp_le
      have hprod_bound := finProdR_le (fun i _ => by
          dsimp [f2]; apply pow_nonneg
          by_cases hlt : i < K1
          · simp only [hlt, ite_true]; exact pow_nonneg (r_natCast_nonneg _) _
          · simp only [hlt, ite_false]; exact r_zero_le_one)
        hle_each
      rw [finProdR_const] at hprod_bound
      have hBeq : (((Mlam : R) ^ Pmax) ^ Q_tot) ^ K1 = B_lam ^ Q_tot := by
        dsimp [B_lam]; rw [← pow_mul, ← pow_mul, ← pow_mul]
        apply congrArg ((Mlam : R) ^ ·); ac_rfl
      rwa [hBeq] at hprod_bound
    have hf3_eq : finProdR N f3 = (2 : R) ^ (C * N * qA * finSumProdNat N pi qi Q * q_top) := by
      have heq : finProdR N f3 =
          finProdR N (fun i => (2 : R) ^ (pi i * (Q / qi i) * (C * N * qA * q_top))) := by
        refine finProdR_eq_of_lt N fun i _ => ?_
        dsimp [f3]
        rw [r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul, ← pow_mul]
        apply congrArg ((2 : R) ^ ·); ac_rfl
      rw [heq, finProdR_two_pow, ← finSumNat_mul_right]
      apply congrArg ((2 : R) ^ ·)
      -- finSumProdNat N pi qi Q = finSumNat N (fun i => pi i * (Q / qi i))
      have hsum_eq : finSumNat N (fun i => pi i * (Q / qi i)) = finSumProdNat N pi qi Q := by
        clear heq hprod_le hsplit3 hf1_eq hf2_le
        induction N with
        | zero => rfl
        | succ k ih => dsimp [finSumNat, finSumProdNat]; rw [ih]
      rw [hsum_eq]; ac_rfl
    -- Also bound (M_A : R) ^ Q_tot
    have hMA_pow_le : (M_A : R) ^ Q_tot ≤
        ((MCA + 1 : Nat) : R) ^ Q_tot * (2 : R) ^ (C * N * pA * Q * q_top) := by
      have h2CN_inv : ((2 ^ (C * N) : Nat) : R) * t = 1 := by
        dsimp [t]; rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
            r_two_mul_half_inv, r_one_pow]
      have hMA_qA : (M_A : R) ^ qA ≤ CA * ((2 ^ (C * N) : Nat) : R) ^ pA := by
        have h1 := mul_le_mul_of_nonneg_right hMA_bound
          (pow_nonneg (r_natCast_nonneg (2 ^ (C * N))) pA)
        have hinv : t ^ pA * ((2 ^ (C * N) : Nat) : R) ^ pA = 1 := by
          rw [← r_pow_mul, mul_comm t _, h2CN_inv, r_one_pow]
        rwa [mul_assoc, hinv, mul_one] at h1
      have hpow_Qqt := pow_le_pow_left (pow_nonneg (r_natCast_nonneg _) qA) hMA_qA (Q * q_top)
      rw [← pow_mul, ← Nat.mul_assoc qA Q q_top, r_pow_mul] at hpow_Qqt
      have hCA_pow : CA ^ (Q * q_top) ≤ ((MCA + 1 : Nat) : R) ^ Q_tot := by
        have h1 := pow_le_pow_left (le_of_lt hCA_pos) hCA_ub (Q * q_top)
        have hge1 : (1 : R) ≤ ((MCA + 1 : Nat) : R) := by
          change ((1 : Nat) : R) ≤ ((MCA + 1 : Nat) : R)
          exact ofRat_le.mpr (rat_natCast_le_natCast (by omega))
        have hmono : ∀ {a b : Nat}, a ≤ b → ((MCA + 1 : Nat) : R) ^ a ≤ ((MCA + 1 : Nat) : R) ^ b :=
          fun {a b} hab => by
            induction hab with
            | refl => exact le_refl _
            | @step m _ ihm =>
              rw [pow_succ]
              have h := mul_le_mul_of_nonneg_left hge1 (pow_nonneg (le_of_lt hCA_ub_pos) m)
              rw [mul_one] at h
              exact le_trans ihm h
        have hle_exp : Q * q_top ≤ qA * Q * q_top := by
          have := Nat.mul_le_mul_right (Q * q_top) hqA_pos
          rwa [Nat.one_mul, ← Nat.mul_assoc qA Q q_top] at this
        exact le_trans h1 (hmono hle_exp)
      have h2_eq : (((2 ^ (C * N) : Nat) : R) ^ pA) ^ (Q * q_top) =
          (2 : R) ^ (C * N * pA * Q * q_top) := by
        rw [r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul, ← pow_mul]
        apply congrArg ((2 : R) ^ ·); ac_rfl
      rw [h2_eq] at hpow_Qqt
      exact le_trans hpow_Qqt (mul_le_mul_of_nonneg_right hCA_pow (pow_nonneg r_zero_le_one |> fun _ =>
        pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _))
    -- Combine into (M_tot * u_val) ^ Q_tot < eps ^ Q_tot
    have hMtot_eq : ((M_tot : R) * u_val) ^ Q_tot =
        (M_A : R) ^ Q_tot * (M_tail : R) ^ Q_tot * u_val ^ Q_tot := by
      dsimp [M_tot]; rw [r_natCast_mul, r_pow_mul, r_pow_mul]
    rw [hsplit3, hf1_eq, hf3_eq] at hprod_le
    have hMtail_le : (M_tail : R) ^ Q_tot ≤
        B_lam ^ Q_tot * (2 : R) ^ (N * Q_tot + C * N * qA * finSumProdNat N pi qi Q * q_top) := by
      have hrearr : (2 : R) ^ (N * Q_tot) * finProdR N f2 *
          (2 : R) ^ (C * N * qA * finSumProdNat N pi qi Q * q_top) =
          finProdR N f2 * (2 : R) ^ (N * Q_tot + C * N * qA * finSumProdNat N pi qi Q * q_top) := by
        rw [mul_comm ((2 : R) ^ (N * Q_tot)) (finProdR N f2), mul_assoc, ← pow_add]
      rw [hrearr] at hprod_le
      exact le_trans hprod_le (mul_le_mul_of_nonneg_right hf2_le
        (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _))
    let PosExp2 := C * N * pA * Q * q_top + (N * Q_tot + C * N * qA * finSumProdNat N pi qi Q * q_top)
    let PosExp := N * Q_tot + (C * N * pA * Q * q_top + C * N * qA * finSumProdNat N pi qi Q * q_top)
    have hPosExp_eq : C * N * pA * Q * q_top + (N * Q_tot + C * N * qA * finSumProdNat N pi qi Q * q_top) =
        PosExp := by
      dsimp [PosExp]; omega
    have hMtot_le1 : ((M_tot : R) * u_val) ^ Q_tot ≤
        K_pref ^ Q_tot * (2 : R) ^ PosExp * u_val ^ Q_tot := by
      rw [hMtot_eq]
      have h1 := r_mul_le_mul hMA_pow_le hMtail_le
        (pow_nonneg (r_natCast_nonneg M_tail) Q_tot)
        (mul_nonneg (pow_nonneg (le_of_lt hCA_ub_pos) Q_tot)
          (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _))
      have hrearr : ((MCA + 1 : Nat) : R) ^ Q_tot * (2 : R) ^ (C * N * pA * Q * q_top) *
          (B_lam ^ Q_tot * (2 : R) ^ (N * Q_tot + C * N * qA * finSumProdNat N pi qi Q * q_top)) =
          K_pref ^ Q_tot * (2 : R) ^ PosExp := by
        dsimp [K_pref]
        rw [r_pow_mul, ← hPosExp_eq, pow_add, pow_add, pow_add]
        ac_rfl
      rw [hrearr] at h1
      exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (le_of_lt hu_val_pos) Q_tot)
    -- Now compare PosExp + (p + 2) * N * Q_tot ≤ E_base * p * Q_tot
    have hNat_rA_ri_lt : q_top * (pA * Q + qA * finSumProdNat N pi qi Q) < p_top * (qA * Q) := by
      have hflt := h_rA_ri_lt_top N
      rw [← finSumProdNat_eq N pi qi (fun i _ => (hpi_qi i).2.1)] at hflt
      have hqAQqt_pos : 0 < (qA : R) * (Q : R) * (q_top : R) :=
        mul_pos (mul_pos (r_natCast_pos hqA_pos) (r_natCast_pos hQ_pos)) (r_natCast_pos hq_top_pos)
      have hmul := r_mul_lt_mul_of_pos_right hflt hqAQqt_pos
      have hinvA : ofRat (qA : Rat)⁻¹ * (qA : R) = 1 := by
        change ofRat (qA : Rat)⁻¹ * ofRat (qA : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hqA_pos) (by rw [h]; exact Rat.le_refl))]
      have hinvQ : ofRat (Q : Rat)⁻¹ * (Q : R) = 1 := by
        change ofRat (Q : Rat)⁻¹ * ofRat (Q : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hQ_pos) (by rw [h]; exact Rat.le_refl))]
      have hinvT : ofRat (q_top : Rat)⁻¹ * (q_top : R) = 1 := by
        change ofRat (q_top : Rat)⁻¹ * ofRat (q_top : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hq_top_pos) (by rw [h]; exact Rat.le_refl))]
      have hLHS : ((pA : R) * ofRat (qA : Rat)⁻¹ +
          ((finSumProdNat N pi qi Q : Nat) : R) * ofRat (Q : Rat)⁻¹) *
          ((qA : R) * (Q : R) * (q_top : R)) =
          ((q_top * (pA * Q + qA * finSumProdNat N pi qi Q) : Nat) : R) := by
        rw [add_mul]
        have h1 : (pA : R) * ofRat (qA : Rat)⁻¹ * ((qA : R) * (Q : R) * (q_top : R)) =
            (pA : R) * (Q : R) * (q_top : R) := by
          have hre : (pA : R) * ofRat (qA : Rat)⁻¹ * ((qA : R) * (Q : R) * (q_top : R)) =
              (pA : R) * (ofRat (qA : Rat)⁻¹ * (qA : R)) * ((Q : R) * (q_top : R)) := by ac_rfl
          rw [hre, hinvA, mul_one, mul_assoc]
        have h2 : ((finSumProdNat N pi qi Q : Nat) : R) * ofRat (Q : Rat)⁻¹ *
            ((qA : R) * (Q : R) * (q_top : R)) =
            ((finSumProdNat N pi qi Q : Nat) : R) * (qA : R) * (q_top : R) := by
          have hre : ((finSumProdNat N pi qi Q : Nat) : R) * ofRat (Q : Rat)⁻¹ *
              ((qA : R) * (Q : R) * (q_top : R)) =
              ((finSumProdNat N pi qi Q : Nat) : R) * (ofRat (Q : Rat)⁻¹ * (Q : R)) * ((qA : R) * (q_top : R)) := by ac_rfl
          rw [hre, hinvQ, mul_one, mul_assoc]
        rw [h1, h2, ← add_mul, r_natCast_mul, r_natCast_add, r_natCast_mul, r_natCast_mul]
        ac_rfl
      have hRHS : (p_top : R) * ofRat (q_top : Rat)⁻¹ * ((qA : R) * (Q : R) * (q_top : R)) =
          ((p_top * (qA * Q) : Nat) : R) := by
        have hre : (p_top : R) * ofRat (q_top : Rat)⁻¹ * ((qA : R) * (Q : R) * (q_top : R)) =
            (p_top : R) * (ofRat (q_top : Rat)⁻¹ * (q_top : R)) * ((qA : R) * (Q : R)) := by ac_rfl
        rw [hre, hinvT, mul_one, r_natCast_mul, r_natCast_mul]
      rw [hLHS, hRHS] at hmul
      exact Classical.byContradiction fun hnot =>
        not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    have hExp_diff : PosExp + (p + 2) * N * Q_tot ≤ E_base * p * Q_tot := by
      have h1 : q * q_top * (pA * Q + qA * finSumProdNat N pi qi Q) + qA * Q ≤ p * q_top * (qA * Q) := by
        have hqmul := Nat.mul_le_mul_left q (Nat.le_of_lt hNat_rA_ri_lt)
        have htop_le : q * p_top + 1 ≤ p * q_top := h_top_lt_pq
        have h2 := Nat.mul_le_mul_right (qA * Q) htop_le
        rw [Nat.add_mul, Nat.one_mul] at h2
        have hre1 : q * (q_top * (pA * Q + qA * finSumProdNat N pi qi Q)) =
            q * q_top * (pA * Q + qA * finSumProdNat N pi qi Q) := by ac_rfl
        have hre2 : q * (p_top * (qA * Q)) = q * p_top * (qA * Q) := by ac_rfl
        rw [hre1, hre2] at hqmul
        exact Nat.le_trans (Nat.add_le_add_right hqmul (qA * Q)) h2
      have hC_mul := Nat.mul_le_mul_left (C * (k_mul * q_top)) h1
      rw [Nat.mul_add] at hC_mul
      have hLHS1 : C * (k_mul * q_top) * (q * q_top * (pA * Q + qA * finSumProdNat N pi qi Q)) =
          C * N * pA * Q * q_top + C * N * qA * finSumProdNat N pi qi Q * q_top := by
        dsimp [N]
        rw [Nat.mul_add]
        have hA : C * (k_mul * q_top) * (q * q_top * (pA * Q)) =
            C * (k_mul * q * q_top) * pA * Q * q_top := by ac_rfl
        have hB : C * (k_mul * q_top) * (q * q_top * (qA * finSumProdNat N pi qi Q)) =
            C * (k_mul * q * q_top) * qA * finSumProdNat N pi qi Q * q_top := by ac_rfl
        have hre : C * (k_mul * q_top) * (q * q_top * (pA * Q) + q * q_top * (qA * finSumProdNat N pi qi Q)) =
            C * (k_mul * q_top) * (q * q_top * (pA * Q)) +
            C * (k_mul * q_top) * (q * q_top * (qA * finSumProdNat N pi qi Q)) := Nat.mul_add _ _ _
        rw [hre, hA, hB]
      have hLHS2 : C * (k_mul * q_top) * (qA * Q) = (p + 3) * N * Q_tot := by
        dsimp [C, N, Q_tot]; ac_rfl
      have hRHS_eq : C * (k_mul * q_top) * (p * q_top * (qA * Q)) = E_base * p * Q_tot := by
        dsimp [E_base, Q_tot]; ac_rfl
      rw [hLHS1, hLHS2, hRHS_eq] at hC_mul
      dsimp [PosExp]
      have hsplit3 : (p + 3) * N * Q_tot = N * Q_tot + (p + 2) * N * Q_tot := by
        rw [show p + 3 = 1 + (p + 2) by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      rw [hsplit3] at hC_mul
      omega
    have hpow_2_le : (2 : R) ^ PosExp * u_val ^ Q_tot ≤
        ((ofRat (2 : Rat)⁻¹) ^ N) ^ Q_tot := by
      dsimp [u_val]
      rw [r_pow_mul, ← pow_mul, ← pow_mul]
      let R_exp : Nat := E_base * p * Q_tot - p * N * Q_tot
      have hp2_split : (p + 2) * N * Q_tot = p * N * Q_tot + 2 * N * Q_tot := by
        rw [Nat.add_mul, Nat.add_mul]
      have hExp_le2 : PosExp + p * N * Q_tot + N * Q_tot ≤ E_base * p * Q_tot := by
        have h1 : N * Q_tot ≤ 2 * N * Q_tot := by
          have h12 : 1 * (N * Q_tot) ≤ 2 * (N * Q_tot) := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.one_mul, ← Nat.mul_assoc 2 N Q_tot] at h12
          exact h12
        omega
      have hE_split : E_base * p * Q_tot = p * N * Q_tot + R_exp := by
        dsimp [R_exp]; omega
      have hPos_R : PosExp + N * Q_tot ≤ R_exp := by
        dsimp [R_exp]; omega
      have h2inv : (2 : R) ^ PosExp * (ofRat (2 : Rat)⁻¹) ^ R_exp ≤
          (ofRat (2 : Rat)⁻¹) ^ (N * Q_tot) := by
        have hsp : R_exp = PosExp + (R_exp - PosExp) := by omega
        rw [hsp, pow_add (ofRat (2 : Rat)⁻¹) PosExp _, ← mul_assoc, ← r_pow_mul,
            r_two_mul_half_inv, r_one_pow, one_mul]
        exact r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (by omega)
      have hN3_pow : ((N + 3 : Nat) : R) ^ (p * Q_tot) * (ofRat (2 : Rat)⁻¹) ^ (p * N * Q_tot) ≤ 1 := by
        have h1 : ((N + 3 : Nat) : R) ≤ ((2 ^ N : Nat) : R) :=
          ofRat_le.mpr (rat_natCast_le_natCast (nat_add3_le_pow2 hN_ge_3))
        have h2 := pow_le_pow_left (r_natCast_nonneg _) h1 (p * Q_tot)
        rw [r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul] at h2
        have hmul := mul_le_mul_of_nonneg_right h2 (pow_nonneg r_half_nonneg (p * N * Q_tot))
        have hexp : N * (p * Q_tot) = p * N * Q_tot := by ac_rfl
        rwa [hexp, ← r_pow_mul, r_two_mul_half_inv, r_one_pow] at hmul
      have hcomb := r_mul_le_mul hN3_pow h2inv
        (mul_nonneg (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _)
          (pow_nonneg r_half_nonneg _))
        r_zero_le_one
      rw [one_mul] at hcomb
      have heqL : ((N + 3 : Nat) : R) ^ (p * Q_tot) * (ofRat (2 : Rat)⁻¹) ^ (p * N * Q_tot) *
          ((2 : R) ^ PosExp * (ofRat (2 : Rat)⁻¹) ^ R_exp) =
          (2 : R) ^ PosExp * (((N + 3 : Nat) : R) ^ (p * Q_tot) *
            (ofRat (2 : Rat)⁻¹) ^ (E_base * p * Q_tot)) := by
        rw [hE_split, pow_add (ofRat (2 : Rat)⁻¹) (p * N * Q_tot) R_exp]
        ac_rfl
      rw [heqL] at hcomb
      rw [← pow_mul]
      exact hcomb
    have hfin_le := mul_le_mul_of_nonneg_left hpow_2_le (pow_nonneg (le_of_lt hK_pref_pos) Q_tot)
    rw [← mul_assoc, ← r_pow_mul] at hfin_le
    have hMtot_lt_pow : ((M_tot : R) * u_val) ^ Q_tot ≤ (K_pref * (ofRat (2 : Rat)⁻¹) ^ N) ^ Q_tot :=
      le_trans hMtot_le1 hfin_le
    have hK_lt_eps : K_pref * (ofRat (2 : Rat)⁻¹) ^ N < eps := by
      have hK_le : K_pref ≤ ((MK + 1 : Nat) : R) :=
        le_of_lt (lt_of_lt_of_le hMK (ofRat_le.mpr (rat_natCast_le_natCast (by omega))))
      have hpow_lt := hn1 N hN_ge_n1
      have h1 := mul_le_mul_of_nonneg_right hK_le (pow_nonneg r_half_nonneg N)
      have h2 := mul_lt_mul_of_pos_left hpow_lt hMK_pos
      have heq : ((MK + 1 : Nat) : R) * eps_k = eps := by
        dsimp [eps_k]; rw [mul_comm eps _, ← mul_assoc]
        have hinv : ((MK + 1 : Nat) : R) * ofRat (((MK + 1 : Nat) : Rat)⁻¹) = 1 := by
          change ofRat ((MK + 1 : Nat) : Rat) * ofRat (((MK + 1 : Nat) : Rat)⁻¹) = ofRat 1
          rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
            rat_not_le_of_lt (rat_natCast_pos (by omega : 0 < MK + 1)) (by rw [h]; exact Rat.le_refl))]
        rw [hinv, one_mul]
      rw [heq] at h2
      exact lt_of_le_of_lt h1 h2
    have hpow_lt := lt_of_le_of_lt hMtot_lt_pow
      (r_pow_lt_pow_left (mul_nonneg (le_of_lt hK_pref_pos) (pow_nonneg r_half_nonneg N))
        hK_lt_eps hQ_tot_pos)
    exact Classical.byContradiction fun hnot =>
      not_le.mpr hpow_lt (pow_le_pow_left (le_of_lt heps) (not_lt.mp hnot) Q_tot)
  refine ⟨a_cov, b_cov, u_cov, finSum u_cov M_tot, fun n => ?_, hcov_all, fun n => ?_, ?_, hsum_u_lt⟩
  · dsimp [a_cov, b_cov]
    split
    · have hdiff : (b_start n + L_len) - b_start n = L_len := by
        rw [add_comm, r_add_sub_cancel]
      rw [hdiff]
      constructor
      · have := add_le_add_left (le_of_lt hL_len_pos) (b_start n)
        rwa [add_zero] at this
      · exact hL_len_le_delta
    · rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
      exact ⟨le_refl 0, le_of_lt hdelta⟩
  · dsimp [a_cov, b_cov, u_cov]
    split
    · have hdiff : (b_start n + L_len) - b_start n = L_len := by
        rw [add_comm, r_add_sub_cancel]
      rw [hdiff]
      exact ⟨le_of_lt hu_val_pos, hL_pow_le⟩
    · rw [sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero]
      have hz0 : (0 : R) ^ p = 0 := by
        rw [show p = (p - 1) + 1 by omega]; exact r_zero_pow_succ (p - 1)
      rw [hz0]
      exact ⟨le_refl 0, pow_nonneg (le_refl 0) q⟩
  · exact hasSum_eq_of_zero_tail M_tot (fun i hi => by
      dsimp [u_cov]; split
      · exact False.elim (by omega)
      · rfl)

theorem upper_bound_superexp (alpha lam d : Nat → R) (D : R)
    (hlam : ∀ i, 0 < lam i) (ha : ∀ i, 0 < alpha i ∧ alpha i < 1)
    (hd : ∀ i, CantorDim (alpha i) (d i))
    (hD0 : 0 ≤ D) (hD : ∀ N, finSum d N ≤ D)
    (hsuper : ∀ C : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → lam k * ((2 ^ (C * k) : Nat) : R) ≤ 1) :
    dimH_le (CantorSumSet alpha lam) D := by
  have hbox0 : BoxCoverable (fun x => x = 0) 0 := fun pA qA hpA _ _ =>
    ⟨1, r_zero_lt_one, fun t ht0 ht1 => ⟨1, fun _ => 0, 0, Nat.zero_lt_one, le_refl 0, le_of_lt ht0,
      fun x hx => ⟨0, Nat.zero_lt_one, by rw [hx]; exact le_refl 0,
        by rw [hx, add_zero]; exact le_refl 0⟩,
      by
        change ((1 : R) ^ qA) * t ^ pA ≤ 1
        rw [r_one_pow, one_mul, ← r_one_pow pA]
        exact pow_le_pow_left (le_of_lt ht0) ht1 pA⟩⟩
  have hdim := dimH_le_box_plus_superexp_tail (fun x => x = 0) 0 (le_refl 0) hbox0
    alpha lam d hlam ha hd D hD0 hD hsuper
  rw [zero_add] at hdim
  exact dimH_mono_le (fun y hy => ⟨0, y, rfl, hy, by rw [zero_add]⟩) hdim

-- Part B2: Strict Dimension Drop Counterexample (Section 4.2 Q4(a) negative direction)
private theorem r_two_pos : (0 : R) < 2 :=
  ofRat_lt.mpr (by decide : (0 : Rat) < 2)

private theorem r_nat_inv_pos {q : Nat} (hq : 0 < q) :
    (0 : R) < ofRat ((q : Nat) : Rat)⁻¹ :=
  ofRat_lt.mpr (rat_inv_pos (rat_natCast_pos hq))

private theorem r_nat_inv_lt_one {q : Nat} (hq : 1 < q) :
    ofRat ((q : Nat) : Rat)⁻¹ < 1 := by
  have hq0 : 0 < q := by omega
  have h1 : ((1 : Nat) : R) < (q : R) := by
    have hle : ((1 + 1 : Nat) : R) ≤ (q : R) := ofRat_le.mpr (rat_natCast_le_natCast hq)
    rw [r_natCast_add 1 1, show ((1 : Nat) : R) = (1 : R) from rfl] at hle
    have hlt1 : (1 : R) < (1 : R) + 1 := by
      have := add_lt_add_left r_zero_lt_one (1 : R); rwa [add_zero] at this
    exact lt_of_lt_of_le hlt1 hle
  have hinvq : ofRat ((q : Nat) : Rat)⁻¹ * (q : R) = 1 := by
    change ofRat ((q : Nat) : Rat)⁻¹ * ofRat ((q : Nat) : Rat) = ofRat 1
    rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h0 =>
      rat_not_le_of_lt (rat_natCast_pos hq0) (by rw [h0]; exact Rat.le_refl))]
  refine Classical.byContradiction fun hnot => ?_
  have hle := not_lt.mp hnot
  have hmul := mul_le_mul_of_nonneg_right hle (r_natCast_nonneg q)
  rw [one_mul, hinvq] at hmul
  exact not_le.mpr h1 hmul

private theorem r_nat_div_lt_nat_div {p q r s : Nat} (hq : 0 < q) (hs : 0 < s) (h : p * s < r * q) :
    (p : R) * ofRat ((q : Nat) : Rat)⁻¹ < (r : R) * ofRat ((s : Nat) : Rat)⁻¹ := by
  have hinvq : ofRat ((q : Nat) : Rat)⁻¹ * (q : R) = 1 := by
    change ofRat ((q : Nat) : Rat)⁻¹ * ofRat ((q : Nat) : Rat) = ofRat 1
    rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h0 =>
      rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h0]; exact Rat.le_refl))]
  have hinvs : ofRat ((s : Nat) : Rat)⁻¹ * (s : R) = 1 := by
    change ofRat ((s : Nat) : Rat)⁻¹ * ofRat ((s : Nat) : Rat) = ofRat 1
    rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h0 =>
      rat_not_le_of_lt (rat_natCast_pos hs) (by rw [h0]; exact Rat.le_refl))]
  have hqs_pos : 0 < (q : R) * (s : R) := mul_pos (r_natCast_pos hq) (r_natCast_pos hs)
  have hnat_R : ((p * s : Nat) : R) < ((r * q : Nat) : R) := by
    have hle : ((p * s + 1 : Nat) : R) ≤ ((r * q : Nat) : R) :=
      ofRat_le.mpr (rat_natCast_le_natCast h)
    rw [r_natCast_add, show ((1 : Nat) : R) = (1 : R) from rfl] at hle
    have hlt1 : ((p * s : Nat) : R) < ((p * s : Nat) : R) + 1 := by
      have := add_lt_add_left r_zero_lt_one ((p * s : Nat) : R)
      rwa [add_zero] at this
    exact lt_of_lt_of_le hlt1 hle
  have hL : (p : R) * ofRat ((q : Nat) : Rat)⁻¹ * ((q : R) * (s : R)) = ((p * s : Nat) : R) := by
    have hre : (p : R) * ofRat ((q : Nat) : Rat)⁻¹ * ((q : R) * (s : R)) =
        ((p : R) * (s : R)) * (ofRat ((q : Nat) : Rat)⁻¹ * (q : R)) := by ac_rfl
    rw [hre, hinvq, mul_one, r_natCast_mul]
  have hR : (r : R) * ofRat ((s : Nat) : Rat)⁻¹ * ((q : R) * (s : R)) = ((r * q : Nat) : R) := by
    have hre : (r : R) * ofRat ((s : Nat) : Rat)⁻¹ * ((q : R) * (s : R)) =
        ((r : R) * (q : R)) * (ofRat ((s : Nat) : Rat)⁻¹ * (s : R)) := by ac_rfl
    rw [hre, hinvs, mul_one, r_natCast_mul]
  refine Classical.byContradiction fun hnot => ?_
  have hle := not_lt.mp hnot
  have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt hqs_pos)
  rw [hL, hR] at h1
  exact not_le.mpr hnat_R h1

noncomputable def findMaxNat (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | k + 1 => @ite _ (P (k + 1)) (Classical.propDecidable _) (k + 1) (findMaxNat P k)

private theorem findMaxNat_spec (P : Nat → Prop) (K : Nat) (h0 : P 0) :
    findMaxNat P K ≤ K ∧ P (findMaxNat P K) ∧ ∀ j, findMaxNat P K < j → j ≤ K → ¬ P j := by
  induction K with
  | zero =>
    exact ⟨Nat.le_refl 0, h0, fun j hlt hle => False.elim (by omega)⟩
  | succ k ih =>
    dsimp [findMaxNat]
    by_cases hk : P (k + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hk)]
      exact ⟨Nat.le_refl _, hk, fun j hlt hle => False.elim (by omega)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hk)]
      refine ⟨Nat.le_trans ih.1 (Nat.le_succ k), ih.2.1, fun j hlt hle => ?_⟩
      by_cases hjk : j = k + 1
      · subst hjk; exact hk
      · exact ih.2.2 j hlt (by omega)

theorem cantorDim_exists {a : R} (ha0 : 0 < a) (ha1 : a < 1) :
    ∃ d : R, 0 ≤ d ∧ CantorDim a d := by
  obtain ⟨K0, hK0⟩ := r_pow_lt_of_lt_one (le_of_lt ha0) ha1 (ofRat (2 : Rat)⁻¹) r_half_pos
  let M : Nat := max K0 1
  have hM_pos : 0 < M := by dsimp [M]; omega
  have haM : a ^ M < ofRat (2 : Rat)⁻¹ := hK0 M (Nat.le_max_left K0 1)
  have h2aM : (2 : R) * a ^ M < 1 := by
    have h1 := mul_lt_mul_of_pos_left haM r_two_pos
    rwa [r_two_mul_half_inv] at h1
  let P0 : Nat → Prop := fun p => (1 : R) ≤ (2 : R) * a ^ p
  have hP0_0 : P0 0 := by
    dsimp [P0]; rw [pow_zero, mul_one]
    exact ofRat_le.mpr (by decide : (1 : Rat) ≤ 2)
  let p0 : Nat := findMaxNat P0 M
  have hp0_spec := findMaxNat_spec P0 M hP0_0
  have hp0_lt_M : p0 < M := by
    by_cases heq : p0 = M
    · have hbad : (1 : R) ≤ (2 : R) * a ^ M := by rw [← heq]; exact hp0_spec.2.1
      exact False.elim (not_lt.mpr hbad h2aM)
    · exact Nat.lt_of_le_of_ne hp0_spec.1 heq
  have hp0_upper : (2 : R) * a ^ (p0 + 1) < 1 := by
    have hnot := hp0_spec.2.2 (p0 + 1) (Nat.lt_succ_self p0) hp0_lt_M
    exact not_le.mp hnot
  let approx : Nat → Nat := fun n => Nat.rec p0 (fun k cur =>
    @ite _ ((1 : R) ≤ (2 : R) ^ (2 ^ (k + 1)) * a ^ (2 * cur + 1)) (Classical.propDecidable _)
      (2 * cur + 1) (2 * cur)) n
  have happrox_step : ∀ n, approx (n + 1) =
      @ite _ ((1 : R) ≤ (2 : R) ^ (2 ^ (n + 1)) * a ^ (2 * approx n + 1)) (Classical.propDecidable _)
        (2 * approx n + 1) (2 * approx n) := fun _ => rfl
  have happrox_bounds : ∀ n : Nat,
      (1 : R) ≤ (2 : R) ^ (2 ^ n) * a ^ (approx n) ∧
      (2 : R) ^ (2 ^ n) * a ^ (approx n + 1) < 1 := fun n => by
    induction n with
    | zero =>
      rw [Nat.pow_zero, pow_succ, pow_zero, one_mul]
      exact ⟨hp0_spec.2.1, hp0_upper⟩
    | succ k ih =>
      have hA : (1 : R) ≤ (2 : R) ^ (2 ^ k) * a ^ (approx k) := ih.1
      have hB : (2 : R) ^ (2 ^ k) * a ^ (approx k + 1) < 1 := ih.2
      have hB0 : 0 ≤ (2 : R) ^ (2 ^ k) * a ^ (approx k + 1) :=
        mul_nonneg (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _) (pow_nonneg (le_of_lt ha0) _)
      have hA_sq : (1 : R) ≤ (2 : R) ^ (2 ^ (k + 1)) * a ^ (2 * approx k) := by
        have h1 := r_mul_le_mul hA hA r_zero_le_one (le_trans r_zero_le_one hA)
        rw [one_mul] at h1
        have heq : ((2 : R) ^ (2 ^ k) * a ^ (approx k)) * ((2 : R) ^ (2 ^ k) * a ^ (approx k)) =
            (2 : R) ^ (2 ^ (k + 1)) * a ^ (2 * approx k) := by
          rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ, Nat.mul_two],
              show 2 * approx k = approx k + approx k by omega, pow_add, pow_add]
          ac_rfl
        rwa [heq] at h1
      have hB_sq : (2 : R) ^ (2 ^ (k + 1)) * a ^ (2 * approx k + 2) < 1 := by
        have h1 := r_mul_lt_mul_of_pos_right hB (mul_pos (pow_pos r_two_pos (2 ^ k)) (pow_pos ha0 (approx k + 1)))
        have h2 : (1 : R) * ((2 : R) ^ (2 ^ k) * a ^ (approx k + 1)) < 1 := by
          rw [one_mul]; exact hB
        have h3 := lt_trans h1 h2
        have hp1 : (2 : R) ^ (2 ^ (k + 1)) = (2 : R) ^ (2 ^ k) * (2 : R) ^ (2 ^ k) := by
          rw [show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by rw [Nat.pow_succ, Nat.mul_two], pow_add]
        have hp2 : a ^ (2 * approx k + 2) = a ^ (approx k + 1) * a ^ (approx k + 1) := by
          rw [show 2 * approx k + 2 = (approx k + 1) + (approx k + 1) by omega, pow_add]
        rw [hp1, hp2]
        have hre : ((2 : R) ^ (2 ^ k) * a ^ (approx k + 1)) * ((2 : R) ^ (2 ^ k) * a ^ (approx k + 1)) =
            ((2 : R) ^ (2 ^ k) * (2 : R) ^ (2 ^ k)) * (a ^ (approx k + 1) * a ^ (approx k + 1)) := by ac_rfl
        rwa [hre] at h3
      rw [happrox_step k]
      by_cases hc : (1 : R) ≤ (2 : R) ^ (2 ^ (k + 1)) * a ^ (2 * approx k + 1)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hc), show (2 * approx k + 1) + 1 = 2 * approx k + 2 by omega]
        exact ⟨hc, hB_sq⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
        exact ⟨hA_sq, not_le.mp hc⟩
  have happrox_mono : ∀ n, 2 * approx n ≤ approx (n + 1) ∧ approx (n + 1) ≤ 2 * approx n + 1 := fun n => by
    rw [happrox_step n]
    by_cases hc : (1 : R) ≤ (2 : R) ^ (2 ^ (n + 1)) * a ^ (2 * approx n + 1)
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]; omega
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]; omega
  have happrox_ub : ∀ n, approx n + 1 ≤ M * 2 ^ n := fun n => by
    induction n with
    | zero => rw [Nat.pow_zero, Nat.mul_one]; exact hp0_lt_M
    | succ k ih =>
      have hm := (happrox_mono k).2
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm (M * 2 ^ k) 2]
      omega
  have hsub_pos : ∀ {x y : R}, y < x → 0 < x - y := fun {x y} h => by
    rw [sub_eq_add_neg]; have := add_lt_add_right h (-y); rwa [add_neg_cancel] at this
  have hsub_add : ∀ x y : R, (x - y) + y = x := fun x y => by
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  have hinv_pow2 : ∀ k : Nat, ((2 ^ k : Nat) : R) * ofRat (((2 ^ k : Nat) : Rat)⁻¹) = 1 := fun k => by
    change ofRat ((2 ^ k : Nat) : Rat) * ofRat (((2 ^ k : Nat) : Rat)⁻¹) = ofRat 1
    rw [ofRat_mul, Rat.mul_inv_cancel _ (fun h =>
      rat_not_le_of_lt (rat_natCast_pos (Nat.pow_pos (a := 2) (by omega))) (by rw [h]; exact Rat.le_refl))]
  let seq : Nat → R := fun n => (Nat.cast (approx n) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)
  have hseq_nonneg : ∀ n, 0 ≤ seq n := fun n =>
    mul_nonneg (r_natCast_nonneg _) (le_of_lt (r_nat_inv_pos (Nat.pow_pos (a := 2) (by omega))))
  have hseq_mono : ∀ n, seq n ≤ seq (n + 1) := fun n => by
    dsimp [seq]
    have h2n1_inv_pos : (0 : R) ≤ ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹) :=
      le_of_lt (r_nat_inv_pos (Nat.pow_pos (a := 2) (by omega)))
    have hdiv_eq : ((approx n : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) =
        ((2 * approx n : Nat) : R) * ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹) := by
      have hmul2 : ((2 ^ (n + 1) : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) = (2 : R) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ n) 2, r_natCast_mul, mul_assoc, hinv_pow2 n, mul_one]; rfl
      have hmul1 : ((2 ^ (n + 1) : Nat) : R) *
          (((approx n : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) =
          ((2 ^ (n + 1) : Nat) : R) *
          (((2 * approx n : Nat) : R) * ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹)) := by
        have hL : ((2 ^ (n + 1) : Nat) : R) * (((approx n : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) =
            ((approx n : Nat) : R) * (((2 ^ (n + 1) : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) := by ac_rfl
        have hR : ((2 ^ (n + 1) : Nat) : R) * (((2 * approx n : Nat) : R) * ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹)) =
            ((2 * approx n : Nat) : R) * (((2 ^ (n + 1) : Nat) : R) * ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹)) := by ac_rfl
        rw [hL, hmul2, hR, hinv_pow2 (n + 1), mul_one, r_natCast_mul, mul_comm ((approx n : Nat) : R) _]; rfl
      have hinv2n1_pos := hinv_pow2 (n + 1)
      have h1 := congrArg (ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹) * ·) hmul1
      have hre1 : ∀ z : R, ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹) * (((2 ^ (n + 1) : Nat) : R) * z) =
          (((2 ^ (n + 1) : Nat) : R) * ofRat (((2 ^ (n + 1) : Nat) : Rat)⁻¹)) * z := fun z => by ac_rfl
      rwa [hre1, hre1, hinv2n1_pos, one_mul, one_mul] at h1
    rw [hdiv_eq]
    exact mul_le_mul_of_nonneg_right (ofRat_le.mpr (rat_natCast_le_natCast (happrox_mono n).1)) h2n1_inv_pos
  have hseq_ub : ∀ n, seq n ≤ (M : R) := fun n => by
    dsimp [seq]
    have hle : ((approx n : Nat) : R) ≤ (M : R) * ((2 ^ n : Nat) : R) := by
      rw [← r_natCast_mul]
      exact ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_trans (Nat.le_succ _) (happrox_ub n)))
    have h2n_inv_pos : (0 : R) ≤ ofRat (((2 ^ n : Nat) : Rat)⁻¹) :=
      ofRat_le.mpr (Rat.le_of_lt (rat_inv_pos (rat_natCast_pos (Nat.pow_pos (by omega)))))
    have h1 := mul_le_mul_of_nonneg_right hle h2n_inv_pos
    rwa [mul_assoc, hinv_pow2 n, mul_one] at h1
  obtain ⟨d, hd_lim, hseq_le_d⟩ := monotone_bounded_converges seq hseq_mono (M : R) hseq_ub
  have hd0 : 0 ≤ d := le_trans (hseq_nonneg 0) (hseq_le_d 0)
  have hd_le_upper : ∀ n, d ≤ seq n + ofRat (((2 ^ n : Nat) : Rat)⁻¹) := fun n => by
    have hstep_k : ∀ k, approx (n + k) + 1 ≤ (approx n + 1) * 2 ^ k := fun k => by
      induction k with
      | zero => rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]; exact Nat.le_refl _
      | succ j ih =>
        have h1 := (happrox_mono (n + j)).2
        rw [← Nat.add_assoc n j 1, Nat.pow_succ]
        have hmul := Nat.mul_le_mul_left 2 ih
        rw [Nat.mul_comm 2 ((approx n + 1) * 2 ^ j), Nat.mul_assoc] at hmul
        omega
    have hseq_mk : ∀ m, n ≤ m → seq m ≤ seq n + ofRat (((2 ^ n : Nat) : Rat)⁻¹) := fun m hm => by
      let k := m - n
      have hmk : m = n + k := by omega
      rw [hmk]
      have hnat : approx (n + k) ≤ (approx n + 1) * 2 ^ k := Nat.le_trans (Nat.le_succ _) (hstep_k k)
      dsimp [seq]
      have h2nk_inv_pos : (0 : R) ≤ ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹) :=
        le_of_lt (r_nat_inv_pos (Nat.pow_pos (a := 2) (by omega)))
      have hsum_eq : (Nat.cast (approx n) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) + ofRat (((2 ^ n : Nat) : Rat)⁻¹) =
          ((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) := by
        have hadd := r_natCast_add (approx n) 1
        rw [hadd, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
      have hsum_eq2 : ((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) =
          (((approx n + 1) * 2 ^ k : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹) := by
        have hmul_nk : ((2 ^ (n + k) : Nat) : R) *
            (((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) =
            ((2 ^ (n + k) : Nat) : R) *
            ((((approx n + 1) * 2 ^ k : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹)) := by
          have h2nk : ((2 ^ (n + k) : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) = ((2 ^ k : Nat) : R) := by
            rw [Nat.pow_add, r_natCast_mul, mul_comm ((2 ^ n : Nat) : R) ((2 ^ k : Nat) : R),
                mul_assoc, hinv_pow2 n, mul_one]
          have hL : ((2 ^ (n + k) : Nat) : R) *
              (((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) =
              ((approx n + 1 : Nat) : R) * ((2 ^ k : Nat) : R) := by
            have hre : ((2 ^ (n + k) : Nat) : R) * (((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) =
                ((approx n + 1 : Nat) : R) * (((2 ^ (n + k) : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) := by ac_rfl
            rw [hre, h2nk]
          have hR : ((2 ^ (n + k) : Nat) : R) *
              ((((approx n + 1) * 2 ^ k : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹)) =
              ((approx n + 1 : Nat) : R) * ((2 ^ k : Nat) : R) := by
            have hre : ((2 ^ (n + k) : Nat) : R) * ((((approx n + 1) * 2 ^ k : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹)) =
                (((approx n + 1) * 2 ^ k : Nat) : R) * (((2 ^ (n + k) : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹)) := by ac_rfl
            rw [hre, hinv_pow2 (n + k), mul_one, r_natCast_mul]
          rw [hL, hR]
        have h1 := congrArg (ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹) * ·) hmul_nk
        have hre1 : ∀ z : R, ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹) * (((2 ^ (n + k) : Nat) : R) * z) =
            (((2 ^ (n + k) : Nat) : R) * ofRat (((2 ^ (n + k) : Nat) : Rat)⁻¹)) * z := fun z => by ac_rfl
        rwa [hre1, hre1, hinv_pow2 (n + k), one_mul, one_mul] at h1
      rw [hsum_eq, hsum_eq2]
      exact mul_le_mul_of_nonneg_right (ofRat_le.mpr (rat_natCast_le_natCast hnat)) h2nk_inv_pos
    refine Classical.byContradiction fun hnot => ?_
    have hlt := not_le.mp hnot
    let B := seq n + ofRat (((2 ^ n : Nat) : Rat)⁻¹)
    obtain ⟨N0, hN0⟩ := hd_lim (d - B) (hsub_pos hlt)
    let m := max N0 n
    have hclose := hN0 m (Nat.le_max_left N0 n)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hseq_le_d m))] at hclose
    have hB_lt : B < seq m := by
      have hsub := add_lt_add_left hclose (-d)
      rw [sub_eq_add_neg d (seq m), sub_eq_add_neg d B,
          ← add_assoc (-d) d (-seq m), ← add_assoc (-d) d (-B),
          neg_add_cancel, zero_add, zero_add] at hsub
      have hneg := neg_lt_neg hsub
      rwa [neg_neg, neg_neg] at hneg
    exact not_le.mpr hB_lt (hseq_mk m (Nat.le_max_right N0 n))
  refine ⟨d, hd0, fun p q hp hq hd_lt => ?_, fun p q hp hq hpq_lt => ?_⟩
  · let gap := (p : R) * ofRat (q : Rat)⁻¹ - d
    have hgap : 0 < gap := hsub_pos hd_lt
    obtain ⟨n, hn⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one gap hgap
    have h2n_lt : ofRat (((2 ^ n : Nat) : Rat)⁻¹) < gap := by
      have heq : ofRat (((2 ^ n : Nat) : Rat)⁻¹) = ofRat ((1 : Rat) / ((2 ^ n : Nat) : Rat)) := by
        apply congrArg ofRat; rw [Rat.div_def, Rat.one_mul]
      rw [heq, r_inv_pow2_eq n]; exact hn n (Nat.le_refl n)
    have hup_lt : seq n + ofRat (((2 ^ n : Nat) : Rat)⁻¹) < (p : R) * ofRat (q : Rat)⁻¹ := by
      have h1 := add_lt_add_left h2n_lt d
      have heq : d + gap = (p : R) * ofRat (q : Rat)⁻¹ := by
        dsimp [gap]; rw [add_comm, hsub_add]
      rw [heq] at h1
      exact lt_of_le_of_lt (r_add_le_add_right (hseq_le_d n) _) h1
    have hLHS_eq : seq n + ofRat (((2 ^ n : Nat) : Rat)⁻¹) =
        ((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) := by
      dsimp [seq]
      rw [r_natCast_add (approx n) 1, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
    rw [hLHS_eq] at hup_lt
    have hq2n_pos : 0 < (q : R) * ((2 ^ n : Nat) : R) :=
      mul_pos (r_natCast_pos hq) (r_natCast_pos (Nat.pow_pos (by omega)))
    have hmul := r_mul_lt_mul_of_pos_right hup_lt hq2n_pos
    have hinvq : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
      change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
      rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
        rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
    have hL : ((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) *
        ((q : R) * ((2 ^ n : Nat) : R)) = ((q * (approx n + 1) : Nat) : R) := by
      have hre : ((approx n + 1 : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) *
          ((q : R) * ((2 ^ n : Nat) : R)) =
          ((q : R) * ((approx n + 1 : Nat) : R)) * (((2 ^ n : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) := by ac_rfl
      rw [hre, hinv_pow2 n, mul_one, r_natCast_mul]
    have hR : (p : R) * ofRat (q : Rat)⁻¹ * ((q : R) * ((2 ^ n : Nat) : R)) =
        ((p * 2 ^ n : Nat) : R) := by
      have hre : (p : R) * ofRat (q : Rat)⁻¹ * ((q : R) * ((2 ^ n : Nat) : R)) =
          ((p : R) * ((2 ^ n : Nat) : R)) * (ofRat (q : Rat)⁻¹ * (q : R)) := by ac_rfl
      rw [hre, hinvq, mul_one, r_natCast_mul]
    rw [hL, hR] at hmul
    have hnat_lt : q * (approx n + 1) < p * 2 ^ n :=
      Classical.byContradiction fun hnot =>
        not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    have ha_pow : a ^ (p * 2 ^ n) ≤ a ^ (q * (approx n + 1)) :=
      r_pow_anti (le_of_lt ha0) (le_of_lt ha1) (Nat.le_of_lt hnat_lt)
    have hpow2n : (((2 ^ q : Nat) : R) * a ^ p) ^ (2 ^ n) < 1 := by
      rw [r_pow_mul, r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul, ← pow_mul]
      have h1 : (2 : R) ^ (q * 2 ^ n) * a ^ (p * 2 ^ n) ≤
          (2 : R) ^ (q * 2 ^ n) * a ^ (q * (approx n + 1)) :=
        mul_le_mul_of_nonneg_left ha_pow (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _)
      have h2_eq : (2 : R) ^ (q * 2 ^ n) * a ^ (q * (approx n + 1)) =
          ((2 : R) ^ (2 ^ n) * a ^ (approx n + 1)) ^ q := by
        rw [r_pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ n) q, Nat.mul_comm (approx n + 1) q]
      rw [h2_eq] at h1
      have hlt_q : ((2 : R) ^ (2 ^ n) * a ^ (approx n + 1)) ^ q < 1 := by
        have hposB : 0 ≤ (2 : R) ^ (2 ^ n) * a ^ (approx n + 1) :=
          mul_nonneg (pow_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) _) (pow_nonneg (le_of_lt ha0) _)
        rw [← r_one_pow q]
        exact r_pow_lt_pow_left hposB (happrox_bounds n).2 hq
      exact lt_of_le_of_lt h1 hlt_q
    refine Classical.byContradiction fun hnot => ?_
    have hge1 := not_lt.mp hnot
    have h1_le : (1 : R) ≤ (((2 ^ q : Nat) : R) * a ^ p) ^ (2 ^ n) := by
      rw [← r_one_pow (2 ^ n)]
      exact pow_le_pow_left r_zero_le_one hge1 (2 ^ n)
    exact not_le.mpr hpow2n h1_le
  · let gap := d - (p : R) * ofRat (q : Rat)⁻¹
    have hgap : 0 < gap := hsub_pos hpq_lt
    obtain ⟨n, hn⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one gap hgap
    have h2n_lt : ofRat (((2 ^ n : Nat) : Rat)⁻¹) < gap := by
      have heq : ofRat (((2 ^ n : Nat) : Rat)⁻¹) = ofRat ((1 : Rat) / ((2 ^ n : Nat) : Rat)) := by
        apply congrArg ofRat; rw [Rat.div_def, Rat.one_mul]
      rw [heq, r_inv_pow2_eq n]; exact hn n (Nat.le_refl n)
    have hpq_lt_seq : (p : R) * ofRat (q : Rat)⁻¹ < seq n := by
      have h1 : (p : R) * ofRat (q : Rat)⁻¹ + ofRat (((2 ^ n : Nat) : Rat)⁻¹) < d := by
        have hadd := add_lt_add_left h2n_lt ((p : R) * ofRat (q : Rat)⁻¹)
        have heq : (p : R) * ofRat (q : Rat)⁻¹ + gap = d := by
          dsimp [gap]; rw [add_comm, hsub_add]
        rwa [heq] at hadd
      have h2 := lt_of_lt_of_le h1 (hd_le_upper n)
      have h3 := add_lt_add_right h2 (-ofRat (((2 ^ n : Nat) : Rat)⁻¹))
      rwa [add_assoc, add_neg_cancel, add_zero, add_assoc, add_neg_cancel, add_zero] at h3
    have hq2n_pos : 0 < (q : R) * ((2 ^ n : Nat) : R) :=
      mul_pos (r_natCast_pos hq) (r_natCast_pos (Nat.pow_pos (by omega)))
    have hmul := r_mul_lt_mul_of_pos_right hpq_lt_seq hq2n_pos
    have hinvq : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
      change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
      rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
        rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
    have hL : (p : R) * ofRat (q : Rat)⁻¹ * ((q : R) * ((2 ^ n : Nat) : R)) =
        ((p * 2 ^ n : Nat) : R) := by
      have hre : (p : R) * ofRat (q : Rat)⁻¹ * ((q : R) * ((2 ^ n : Nat) : R)) =
          ((p : R) * ((2 ^ n : Nat) : R)) * (ofRat (q : Rat)⁻¹ * (q : R)) := by ac_rfl
      rw [hre, hinvq, mul_one, r_natCast_mul]
    have hR : seq n * ((q : R) * ((2 ^ n : Nat) : R)) = ((q * approx n : Nat) : R) := by
      dsimp [seq]
      have hre : (Nat.cast (approx n) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹) * ((q : R) * ((2 ^ n : Nat) : R)) =
          ((q : R) * (Nat.cast (approx n) : R)) * (((2 ^ n : Nat) : R) * ofRat (((2 ^ n : Nat) : Rat)⁻¹)) := by ac_rfl
      rw [hre, hinv_pow2 n, mul_one, ← r_natCast_mul]
    rw [hL, hR] at hmul
    have hnat_lt : p * 2 ^ n < q * approx n :=
      Classical.byContradiction fun hnot =>
        not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    have ha_lt : a ^ (q * approx n) < a ^ (p * 2 ^ n) := by
      have h1 : a ^ (q * approx n) ≤ a ^ (p * 2 ^ n + 1) :=
        r_pow_anti (le_of_lt ha0) (le_of_lt ha1) hnat_lt
      have h2 : a ^ (p * 2 ^ n + 1) < a ^ (p * 2 ^ n) := by
        rw [pow_succ]
        have h := mul_lt_mul_of_pos_left ha1 (pow_pos ha0 (p * 2 ^ n))
        rwa [mul_one] at h
      exact lt_of_le_of_lt h1 h2
    have hpow2n : (1 : R) < (((2 ^ q : Nat) : R) * a ^ p) ^ (2 ^ n) := by
      have h1 : (1 : R) ≤ ((2 : R) ^ (2 ^ n) * a ^ (approx n)) ^ q := by
        rw [← r_one_pow q]
        exact pow_le_pow_left r_zero_le_one (happrox_bounds n).1 q
      have h2_eq : ((2 : R) ^ (2 ^ n) * a ^ (approx n)) ^ q =
          (2 : R) ^ (q * 2 ^ n) * a ^ (q * approx n) := by
        rw [r_pow_mul, ← pow_mul, ← pow_mul, Nat.mul_comm (2 ^ n) q, Nat.mul_comm (approx n) q]
      have h2 : (2 : R) ^ (q * 2 ^ n) * a ^ (q * approx n) <
          (2 : R) ^ (q * 2 ^ n) * a ^ (p * 2 ^ n) :=
        mul_lt_mul_of_pos_left ha_lt (pow_pos r_two_pos _)
      have h3_eq : (2 : R) ^ (q * 2 ^ n) * a ^ (p * 2 ^ n) =
          (((2 ^ q : Nat) : R) * a ^ p) ^ (2 ^ n) := by
        rw [r_pow_mul, r_natCast_pow, show ((2 : Nat) : R) = (2 : R) from rfl, ← pow_mul, ← pow_mul]
      rw [h2_eq] at h1
      rw [h3_eq] at h2
      exact lt_of_le_of_lt h1 h2
    refine Classical.byContradiction fun hnot => ?_
    have hle1 := not_lt.mp hnot
    have h_le : (((2 ^ q : Nat) : R) * a ^ p) ^ (2 ^ n) ≤ 1 := by
      rw [← r_one_pow (2 ^ n)]
      exact pow_le_pow_left (mul_nonneg (r_natCast_nonneg _) (pow_nonneg (le_of_lt ha0) p)) hle1 (2 ^ n)
    exact not_le.mpr hpow2n h_le

theorem exp2_eventually_beats_linear (C : Nat) :
    ∃ K : Nat, ∀ k : Nat, K ≤ k → C * k + 1 ≤ 2 ^ k := by
  have hsq : ∀ k : Nat, 4 ≤ k → k * k ≤ 2 ^ k := by
    intro k hk
    induction hk with
    | refl => decide
    | @step m hm ih =>
      have h4m : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
      have h1m : 1 ≤ m := Nat.le_trans (by decide : 1 ≤ 4) hm
      have h2m1_4 : 2 * m + 1 ≤ 4 * m := by
        have h1 : 1 ≤ 2 * m := Nat.le_trans h1m (by rw [Nat.two_mul]; exact Nat.le_add_left m m)
        have h2 : 2 * m + 1 ≤ 2 * m + 2 * m := Nat.add_le_add_left h1 (2 * m)
        rwa [← Nat.add_mul] at h2
      have h2m1 : 2 * m + 1 ≤ m * m := Nat.le_trans h2m1_4 h4m
      have hsq_eq : (m + 1) * (m + 1) = m * m + (2 * m + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_one, Nat.two_mul]
        rw [Nat.add_assoc (m * m) m (m + 1), ← Nat.add_assoc m m 1]
      rw [hsq_eq, Nat.pow_succ, Nat.mul_two]
      exact Nat.add_le_add ih (Nat.le_trans h2m1 ih)
  refine ⟨max 4 (C + 1), fun k hk => ?_⟩
  have hk4 : 4 ≤ k := Nat.le_trans (Nat.le_max_left 4 (C + 1)) hk
  have hkC : C + 1 ≤ k := Nat.le_trans (Nat.le_max_right 4 (C + 1)) hk
  have h1 : C * k + 1 ≤ C * k + k := Nat.add_le_add_left (by omega) (C * k)
  have h2 : C * k + k = (C + 1) * k := by rw [Nat.add_mul, Nat.one_mul]
  have h3 : (C + 1) * k ≤ k * k := Nat.mul_le_mul_right k hkC
  exact Nat.le_trans h1 (Nat.le_trans (Nat.le_of_eq h2) (Nat.le_trans h3 (hsq k hk4)))

def ternOfNat (j i : Nat) : Nat := (j / (3 ^ i)) % 3

def natOfTern : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | k + 1, d => d 0 + 3 * natOfTern k (fun i => d (i + 1))

theorem ternOfNat_lt (j i : Nat) : ternOfNat j i < 3 := by
  dsimp [ternOfNat]; exact Nat.mod_lt _ (by omega)

theorem natOfTern_lt (k : Nat) (d : Nat → Nat) (hd : ∀ i, i < k → d i < 3) :
    natOfTern k d < 3 ^ k := by
  induction k generalizing d with
  | zero => simp [natOfTern]
  | succ k ih =>
    dsimp [natOfTern]
    have hd0 : d 0 < 3 := hd 0 (Nat.zero_lt_succ k)
    have hrec := ih (fun i => d (i + 1)) (fun i hi => hd (i + 1) (Nat.succ_lt_succ hi))
    rw [Nat.pow_succ, Nat.mul_comm (3 ^ k) 3]
    omega

theorem ternOfNat_natOfTern (k : Nat) (d : Nat → Nat) (hd : ∀ i, i < k → d i < 3)
    (i : Nat) (hi : i < k) : ternOfNat (natOfTern k d) i = d i := by
  induction k generalizing d i with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    cases i with
    | zero =>
      dsimp [ternOfNat, natOfTern]
      have hd0 := hd 0 (Nat.zero_lt_succ k)
      rw [Nat.div_one]
      omega
    | succ i' =>
      dsimp [ternOfNat, natOfTern]
      rw [Nat.pow_succ, Nat.mul_comm (3 ^ i') 3, ← Nat.div_div_eq_div_mul]
      have hdiv3 : (d 0 + 3 * natOfTern k (fun j => d (j + 1))) / 3 = natOfTern k (fun j => d (j + 1)) := by
        rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (hd 0 (Nat.zero_lt_succ k)), Nat.zero_add]
      rw [hdiv3]
      exact ih (fun j => d (j + 1)) (fun j hj => hd (j + 1) (Nat.succ_lt_succ hj)) i' (Nat.lt_of_succ_lt_succ hi)

theorem boxCoverable_cantor_1_9_sum :
    BoxCoverable (fun y => ∃ x0 x1, CantorSet 1 (ofRat (9 : Rat)⁻¹) x0 ∧
      CantorSet 1 (ofRat (9 : Rat)⁻¹) x1 ∧ y = x0 + x1) (ofRat (2 : Rat)⁻¹) := by
  intro pA qA hpA hqA hgt
  let CA : R := ((3 ^ qA * 2 ^ pA : Nat) : R)
  have hCA_pos : 0 < CA := r_natCast_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega)))
  refine ⟨CA, hCA_pos, fun t ht0 ht1 => ?_⟩
  let a9 : R := ofRat (9 : Rat)⁻¹
  have ha9_pos : 0 < a9 := r_nat_inv_pos (by omega : 0 < 9)
  have ha9_0 : 0 ≤ a9 := le_of_lt ha9_pos
  have ha9_1 : a9 < 1 := r_nat_inv_lt_one (by omega : 1 < 9)
  have ht2 : 0 < t * ofRat (2 : Rat)⁻¹ := mul_pos ht0 r_half_pos
  obtain ⟨K, hK⟩ := r_pow_lt_of_lt_one ha9_0 ha9_1 (t * ofRat (2 : Rat)⁻¹) ht2
  let P : Nat → Prop := fun m => (2 : R) * a9 ^ m ≤ t
  have hex_P : ∃ m, m ≤ K ∧ P m := ⟨K, Nat.le_refl K, by
    dsimp [P]
    have h1 := mul_lt_mul_of_pos_left (hK K (Nat.le_refl K)) r_two_pos
    have hR : (2 : R) * (t * ofRat (2 : Rat)⁻¹) = t := by
      rw [mul_comm t _, ← mul_assoc, r_two_mul_half_inv, one_mul]
    rw [hR] at h1
    exact le_of_lt h1⟩
  let m : Nat := minBelow P K
  have hm_spec := minBelow_spec P K hex_P
  have hm_pos : 0 < m := by
    by_cases hm0 : m = 0
    · have h0 : (2 : R) * a9 ^ 0 ≤ t := by rw [← hm0]; exact hm_spec.2.1
      rw [pow_zero, mul_one] at h0
      have h12 : (2 : R) ≤ 1 := le_trans h0 ht1
      exact False.elim (not_lt.mpr h12 (ofRat_lt.mpr (by decide : (1 : Rat) < 2)))
    · exact Nat.pos_of_ne_zero hm0
  have hm_prev : t < (2 : R) * a9 ^ (m - 1) := by
    have hnot := hm_spec.2.2 (m - 1) (by omega)
    exact not_le.mp hnot
  let M_A : Nat := 3 ^ m
  have hMA_pos : 0 < M_A := Nat.pow_pos (by omega)
  let len_A : R := (2 : R) * a9 ^ m
  let a_A : Nat → R := fun j =>
    finSum (fun k => ((ternOfNat j k : Nat) : R) * (1 - a9) * a9 ^ k) m
  refine ⟨M_A, a_A, len_A, hMA_pos, mul_nonneg (ofRat_le.mpr (by decide : (0 : Rat) ≤ 2))
    (pow_nonneg ha9_0 m), hm_spec.2.1, fun xA hxA => ?_, ?_⟩
  · obtain ⟨x0, x1, ⟨s0, hs0⟩, ⟨s1, hs1⟩, rfl⟩ := hxA
    let d : Nat → Nat := fun k => (if s0 k then 1 else 0) + (if s1 k then 1 else 0)
    have hd_lt3 : ∀ k, d k < 3 := fun k => by
      dsimp [d]; by_cases h0 : s0 k <;> by_cases h1 : s1 k <;> simp [h0, h1]
    let j : Nat := natOfTern m d
    have hj_lt : j < M_A := natOfTern_lt m d (fun k _ => hd_lt3 k)
    have ha_eq : a_A j = finSum (CantorTerm 1 a9 s0) m + finSum (CantorTerm 1 a9 s1) m := by
      dsimp [a_A]
      rw [← finSum_add]
      refine finSum_eq_of_lt (fun k hk => ?_)
      rw [ternOfNat_natOfTern m d (fun r _ => hd_lt3 r) k hk]
      dsimp [d, CantorTerm]
      have hbt : boolToR true = 1 := rfl
      have hbf : boolToR false = 0 := rfl
      by_cases h0 : s0 k <;> by_cases h1 : s1 k
      · simp [h0, h1, hbt]
        have h2c : ((1 + 1 : Nat) : R) = (1 : R) + 1 := r_natCast_add 1 1
        rw [h2c, add_mul, add_mul, one_mul, mul_one]
      · simp [h0, h1, hbt, hbf, mul_zero, zero_mul, add_zero, mul_one, show ((1 : Nat) : R) = 1 from rfl]
      · simp [h0, h1, hbt, hbf, mul_zero, zero_mul, zero_add, mul_one, show ((1 : Nat) : R) = 1 from rfl]
      · simp [h0, h1, hbf, mul_zero, zero_mul, add_zero, show ((0 : Nat) : R) = 0 from rfl]
    have ht0 := cantorMap_tail_bound r_zero_le_one ha9_0 ha9_1 hs0 m
    have ht1' := cantorMap_tail_bound r_zero_le_one ha9_0 ha9_1 hs1 m
    rw [one_mul] at ht0 ht1'
    refine ⟨j, hj_lt, ?_, ?_⟩
    · have h0_le : finSum (CantorTerm 1 a9 s0) m ≤ x0 := by
        have := add_le_add_left ht0.1 (finSum (CantorTerm 1 a9 s0) m)
        rwa [add_zero, add_comm (finSum _ m) _, r_one_sub_add_cancel] at this
      have h1_le : finSum (CantorTerm 1 a9 s1) m ≤ x1 := by
        have := add_le_add_left ht1'.1 (finSum (CantorTerm 1 a9 s1) m)
        rwa [add_zero, add_comm (finSum _ m) _, r_one_sub_add_cancel] at this
      rw [ha_eq]; exact add_le_add h0_le h1_le
    · have h0_hi : x0 ≤ finSum (CantorTerm 1 a9 s0) m + a9 ^ m := by
        have := add_le_add_left ht0.2 (finSum (CantorTerm 1 a9 s0) m)
        rwa [add_comm (finSum _ m) _, r_one_sub_add_cancel] at this
      have h1_hi : x1 ≤ finSum (CantorTerm 1 a9 s1) m + a9 ^ m := by
        have := add_le_add_left ht1'.2 (finSum (CantorTerm 1 a9 s1) m)
        rwa [add_comm (finSum _ m) _, r_one_sub_add_cancel] at this
      have hcomb := add_le_add h0_hi h1_hi
      have hlen_eq : (finSum (CantorTerm 1 a9 s0) m + a9 ^ m) +
          (finSum (CantorTerm 1 a9 s1) m + a9 ^ m) = a_A j + len_A := by
        rw [ha_eq]
        dsimp [len_A]
        have h2a : (2 : R) * a9 ^ m = a9 ^ m + a9 ^ m := by
          have : (2 : R) = 1 + 1 := by change ofRat 2 = ofRat 1 + ofRat 1; rw [ofRat_add, rat_one_add_one]
          rw [this, add_mul, one_mul]
        rw [h2a]; ac_rfl
      rwa [hlen_eq] at hcomb
  · have hqlt : qA < 2 * pA := by
      have hhalf : ofRat (2 : Rat)⁻¹ < (pA : R) * ofRat (qA : Rat)⁻¹ := hgt
      have hpos2q : 0 < (2 : R) * (qA : R) := mul_pos r_two_pos (r_natCast_pos hqA)
      have hmul := r_mul_lt_mul_of_pos_right hhalf hpos2q
      have hinvq : ofRat (qA : Rat)⁻¹ * (qA : R) = 1 := by
        change ofRat (qA : Rat)⁻¹ * ofRat (qA : Rat) = ofRat 1
        rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hqA) (by rw [h]; exact Rat.le_refl))]
      have hL : ofRat (2 : Rat)⁻¹ * ((2 : R) * (qA : R)) = (qA : R) := by
        rw [← mul_assoc, mul_comm (ofRat 2⁻¹) 2, r_two_mul_half_inv, one_mul]
      have hR : (pA : R) * ofRat (qA : Rat)⁻¹ * ((2 : R) * (qA : R)) = ((2 * pA : Nat) : R) := by
        have hre : (pA : R) * ofRat (qA : Rat)⁻¹ * ((2 : R) * (qA : R)) =
            ((2 : R) * (pA : R)) * (ofRat (qA : Rat)⁻¹ * (qA : R)) := by ac_rfl
        rw [hre, hinvq, mul_one, show (2 : R) = ((2 : Nat) : R) from rfl, r_natCast_mul]
      rw [hL, hR] at hmul
      exact Classical.byContradiction fun hnot =>
        not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    have htp : t ^ pA ≤ (2 : R) ^ pA * a9 ^ (pA * (m - 1)) := by
      have h1 := pow_le_pow_left (le_of_lt ht0) (le_of_lt hm_prev) pA
      rwa [r_pow_mul, ← pow_mul, Nat.mul_comm (m - 1) pA] at h1
    have h3inv : (3 : R) * ofRat (3 : Rat)⁻¹ = 1 := by
      change ofRat 3 * ofRat (3 : Rat)⁻¹ = ofRat 1
      rw [ofRat_mul, Rat.mul_inv_cancel 3 (by decide)]
    have h9inv : (9 : R) * a9 = 1 := by
      change ofRat 9 * ofRat (9 : Rat)⁻¹ = ofRat 1
      rw [ofRat_mul, Rat.mul_inv_cancel 9 (by decide)]
    have ha9_sq : a9 = (ofRat (3 : Rat)⁻¹) ^ 2 := by
      have hmul9 : (9 : R) * a9 = (9 : R) * (ofRat (3 : Rat)⁻¹) ^ 2 := by
        have h9eq : (9 : R) = (3 : R) * (3 : R) := by
          have hcast9 : ((9 : Nat) : R) = ((3 : Nat) : R) * ((3 : Nat) : R) := by rw [← r_natCast_mul]
          exact hcast9
        rw [h9inv, h9eq, pow_succ, pow_succ, pow_zero, one_mul]
        have hre : ((3 : R) * (3 : R)) * (ofRat (3 : Rat)⁻¹ * ofRat (3 : Rat)⁻¹) =
            ((3 : R) * ofRat (3 : Rat)⁻¹) * ((3 : R) * ofRat (3 : Rat)⁻¹) := by ac_rfl
        rw [hre, h3inv, mul_one]
      have h1 := congrArg (a9 * ·) hmul9
      have hreL : a9 * ((9 : R) * a9) = ((9 : R) * a9) * a9 := by ac_rfl
      have hreR : a9 * ((9 : R) * (ofRat (3 : Rat)⁻¹) ^ 2) = ((9 : R) * a9) * (ofRat (3 : Rat)⁻¹) ^ 2 := by ac_rfl
      rwa [hreL, hreR, h9inv, one_mul, one_mul] at h1
    have hMA_eq : (M_A : R) ^ qA = (3 : R) ^ qA * (3 : R) ^ (qA * (m - 1)) := by
      dsimp [M_A]
      have hmq : m * qA = qA + qA * (m - 1) := by
        have h1 : m * qA = ((m - 1) + 1) * qA := congrArg (· * qA) (by omega)
        rw [h1, Nat.add_mul, Nat.one_mul, Nat.mul_comm (m - 1) qA, Nat.add_comm]
      rw [r_natCast_pow, show ((3 : Nat) : R) = (3 : R) from rfl, ← pow_mul, hmq, pow_add]
    have hcomb : (M_A : R) ^ qA * t ^ pA ≤
        ((3 : R) ^ qA * (2 : R) ^ pA) * ((3 : R) ^ (qA * (m - 1)) * (ofRat (3 : Rat)⁻¹) ^ (2 * pA * (m - 1))) := by
      have h1 := mul_le_mul_of_nonneg_left htp (pow_nonneg (r_natCast_nonneg M_A) qA)
      have hRHS_eq : (M_A : R) ^ qA * ((2 : R) ^ pA * a9 ^ (pA * (m - 1))) =
          ((3 : R) ^ qA * (2 : R) ^ pA) * ((3 : R) ^ (qA * (m - 1)) * (ofRat (3 : Rat)⁻¹) ^ (2 * pA * (m - 1))) := by
        rw [hMA_eq, ha9_sq, ← pow_mul, show 2 * (pA * (m - 1)) = 2 * pA * (m - 1) by ac_rfl]
        ac_rfl
      rwa [hRHS_eq] at h1
    have htail_le1 : (3 : R) ^ (qA * (m - 1)) * ofRat (3 : Rat)⁻¹ ^ (2 * pA * (m - 1)) ≤ 1 := by
      have hexp : qA * (m - 1) ≤ 2 * pA * (m - 1) := Nat.mul_le_mul_right (m - 1) (Nat.le_of_lt hqlt)
      have hsp : 2 * pA * (m - 1) = qA * (m - 1) + (2 * pA * (m - 1) - qA * (m - 1)) := by omega
      rw [hsp, pow_add, ← mul_assoc, ← r_pow_mul, h3inv, r_one_pow, one_mul]
      have h30 : (0 : R) ≤ ofRat (3 : Rat)⁻¹ := le_of_lt (r_nat_inv_pos (by omega : 0 < 3))
      have h31 : ofRat (3 : Rat)⁻¹ ≤ 1 := le_of_lt (r_nat_inv_lt_one (by omega : 1 < 3))
      rw [← r_one_pow (2 * pA * (m - 1) - qA * (m - 1))]
      exact pow_le_pow_left h30 h31 _
    have hCA_eq : CA = (3 : R) ^ qA * (2 : R) ^ pA := by
      dsimp [CA]; rw [r_natCast_mul, r_natCast_pow, r_natCast_pow]; rfl
    have h2 := mul_le_mul_of_nonneg_left htail_le1
      (mul_nonneg (pow_nonneg (show (0 : R) ≤ (3 : R) from ofRat_le.mpr (by decide : (0 : Rat) ≤ 3)) qA)
        (pow_nonneg (show (0 : R) ≤ (2 : R) from ofRat_le.mpr (by decide : (0 : Rat) ≤ 2)) pA))
    rw [mul_one, ← hCA_eq] at h2
    rw [← hCA_eq] at hcomb
    exact le_trans hcomb h2

theorem dimension_drop_counterexample :
    ∃ (alpha lam d : Nat → R) (D : R),
      NullRatioSeq alpha ∧ (∀ i, 0 < lam i) ∧ Tendsto lam 0 ∧
      (∀ i, CantorDim (alpha i) (d i)) ∧ HasSum d D ∧
      dimH_le (CantorSumSet alpha lam) (ofRat ((17 : Rat) / 32)) ∧
      ofRat ((17 : Rat) / 32) < D ∧
      ¬ dimH_ge (CantorSumSet alpha lam) D := by
  let a9 : R := ofRat (9 : Rat)⁻¹
  have ha9_0 : 0 < a9 := r_nat_inv_pos (by omega : 0 < 9)
  have ha9_1 : a9 < 1 := r_nat_inv_lt_one (by omega : 1 < 9)
  have ha9_half : a9 < ofRat (2 : Rat)⁻¹ := by
    have h1 := r_nat_div_lt_nat_div (by omega : 0 < 9) (by omega : 0 < 2) (by decide : 1 * 2 < 1 * 9)
    rwa [show ((1 : Nat) : R) = (1 : R) from rfl, one_mul, one_mul] at h1
  obtain ⟨d0, hd0_nonneg, hd0⟩ := cantorDim_exists ha9_0 ha9_1
  let alpha : Nat → R := fun i =>
    if i = 0 then a9 else if i = 1 then a9 else (ofRat (2 : Rat)⁻¹) ^ (2 ^ (i + 4))
  let lam : Nat → R := fun i =>
    if i = 0 then 1 else if i = 1 then 1 else (ofRat (2 : Rat)⁻¹) ^ (2 ^ i)
  let d : Nat → R := fun i =>
    if i = 0 then d0 else if i = 1 then d0 else ofRat ((1 : Rat) / ((2 ^ (i + 4) : Nat) : Rat))
  let D : R := d0 + d0 + ofRat ((1 : Rat) / 32)
  have hpow_ge : ∀ n : Nat, n ≤ 2 ^ n := fun n => by
    induction n with
    | zero => omega
    | succ k ih => rw [Nat.pow_succ, Nat.mul_two]; have := Nat.pow_pos (a := 2) (n := k) (by omega); omega
  have hNull : NullRatioSeq alpha := by
    refine ⟨fun i => ?_, fun eps heps => ?_⟩
    · dsimp [alpha]
      by_cases hi0 : i = 0
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hi0)]; exact ⟨ha9_0, ha9_half⟩
      · by_cases hi1 : i = 1
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_left_of_eq_true _ _ (eq_true hi1)]
          exact ⟨ha9_0, ha9_half⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_right_of_eq_false _ _ (eq_false hi1)]
          refine ⟨pow_pos r_half_pos _, ?_⟩
          have hge2 : 2 ≤ 2 ^ (i + 4) := by
            have := Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ i + 4)
            omega
          have hle := r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hge2
          have h14 : (ofRat (2 : Rat)⁻¹) ^ 2 < ofRat (2 : Rat)⁻¹ := by
            rw [pow_succ, pow_succ, pow_zero, one_mul]
            have := mul_lt_mul_of_pos_left r_half_lt_one r_half_pos
            rwa [mul_one] at this
          exact lt_of_le_of_lt hle h14
    · obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
      refine ⟨max N 2, fun i hi => ?_⟩
      dsimp [alpha]
      rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 0)),
          ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 1)),
          sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
          abs_of_nonneg (pow_nonneg r_half_nonneg _)]
      have hgeN : N ≤ 2 ^ (i + 4) := Nat.le_trans (Nat.le_max_left N 2) (Nat.le_trans (by omega) (hpow_ge (i + 4)))
      exact hN (2 ^ (i + 4)) hgeN
  have hlam_pos : ∀ i, 0 < lam i := fun i => by
    dsimp [lam]
    by_cases hi0 : i = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi0)]; exact r_zero_lt_one
    · by_cases hi1 : i = 1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_left_of_eq_true _ _ (eq_true hi1)]
        exact r_zero_lt_one
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_right_of_eq_false _ _ (eq_false hi1)]
        exact pow_pos r_half_pos _
  have hlam_lim : Tendsto lam 0 := by
    intro eps heps
    obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨max N 2, fun i hi => ?_⟩
    dsimp [lam]
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 0)),
        ite_eq_right_of_eq_false _ _ (eq_false (by omega : i ≠ 1)),
        sub_eq_add_neg, show -(0 : R) = 0 from ofRat_neg 0, add_zero,
        abs_of_nonneg (pow_nonneg r_half_nonneg _)]
    have hgeN : N ≤ 2 ^ i := Nat.le_trans (Nat.le_trans (Nat.le_max_left N 2) hi) (hpow_ge i)
    exact hN (2 ^ i) hgeN
  have hd_spec : ∀ i, CantorDim (alpha i) (d i) := fun i => by
    dsimp [alpha, d]
    by_cases hi0 : i = 0
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hi0), ite_eq_left_of_eq_true _ _ (eq_true hi0)]; exact hd0
    · by_cases hi1 : i = 1
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_left_of_eq_true _ _ (eq_true hi1),
            ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_left_of_eq_true _ _ (eq_true hi1)]
        exact hd0
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_right_of_eq_false _ _ (eq_false hi1),
            ite_eq_right_of_eq_false _ _ (eq_false hi0), ite_eq_right_of_eq_false _ _ (eq_false hi1)]
        exact cantorDim_inv_pow2 (2 ^ (i + 4)) (Nat.pow_pos (a := 2) (by omega))
  have h1_32_eq : ofRat ((1 : Rat) / 32) = (ofRat (2 : Rat)⁻¹) ^ 5 := by
    rw [← r_inv_pow2_eq 5]
    exact congrArg (fun k : Nat => ofRat ((1 : Rat) / (k : Rat))) (by decide : 32 = 2 ^ 5)
  have htail_geom : HasSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (ofRat ((1 : Rat) / 32)) := by
    have hsum_n : ∀ n : Nat, finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) n =
        ofRat ((1 : Rat) / 32) - (ofRat (2 : Rat)⁻¹) ^ (n + 5) := fun n => by
      induction n with
      | zero =>
        rw [finSum_zero, h1_32_eq, show 0 + 5 = 5 by omega, sub_eq_add_neg, add_neg_cancel]
      | succ k ih =>
        rw [finSum_succ, ih, sub_eq_add_neg, add_assoc]
        apply congrArg (ofRat ((1 : Rat) / 32) + ·)
        rw [r_inv_pow2_eq (k + 6), show k + 1 + 5 = k + 6 by omega]
        have hneg_add : ∀ x y : R, -(x + y) = -x + -y := fun x y => by
          have hs : (x + y) + (-x + -y) = 0 := by
            rw [add_assoc x y _, ← add_assoc y (-x) (-y), add_comm y (-x), add_assoc (-x) y (-y),
                add_neg_cancel, add_zero, add_neg_cancel]
          have h3 := congrArg (-(x + y) + ·) hs
          rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
          exact h3.symm
        have hsp : (ofRat (2 : Rat)⁻¹) ^ (k + 5) =
            (ofRat (2 : Rat)⁻¹) ^ (k + 6) + (ofRat (2 : Rat)⁻¹) ^ (k + 6) := by
          have h12 : (1 : R) = ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹ := by
            change ofRat 1 = ofRat 2⁻¹ + ofRat 2⁻¹; rw [ofRat_add]
            have : (1 : Rat) = 2⁻¹ + 2⁻¹ := by
              rw [← Rat.one_mul (2 : Rat)⁻¹, ← Rat.add_mul, rat_one_add_one, Rat.mul_inv_cancel 2 (by decide)]
            exact congrArg ofRat this
          have hm2 := congrArg ((ofRat (2 : Rat)⁻¹) ^ (k + 5) * ·) h12
          rw [mul_one, mul_add, ← pow_succ] at hm2
          exact hm2
        rw [hsp, hneg_add, add_assoc, neg_add_cancel, add_zero]
        rfl
    intro eps heps
    obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨N, fun n hn => ?_⟩
    rw [hsum_n n, show (ofRat ((1 : Rat) / 32) - (ofRat (2 : Rat)⁻¹) ^ (n + 5)) - ofRat ((1 : Rat) / 32) =
          0 - (ofRat (2 : Rat)⁻¹) ^ (n + 5) by
        rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
            add_comm (ofRat ((1 : Rat) / 32)) (-((ofRat (2 : Rat)⁻¹) ^ (n + 5))),
            add_assoc, add_neg_cancel, add_zero, zero_add],
        abs_sub_comm, sub_eq_add_neg _ 0,
        show -(0 : R) = 0 from (add_zero (-(0 : R))).symm.trans (neg_add_cancel 0),
        add_zero, abs_of_nonneg (pow_nonneg r_half_nonneg _)]
    exact hN (n + 5) (by omega)
  have hd_sum : HasSum d D := by
    intro eps heps
    obtain ⟨N0, hN0⟩ := htail_geom eps heps
    refine ⟨N0 + 2, fun n hn => ?_⟩
    have hn_eq : finSum d n = d0 + d0 + finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (n - 2) := by
      have hsplit : ∀ k, finSum d (k + 2) =
          d0 + d0 + finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) k := fun k => by
        induction k with
        | zero =>
          rw [finSum_succ, finSum_succ, finSum_zero, zero_add, finSum_zero, add_zero]
          dsimp [d]
        | succ m ihm =>
          rw [show m + 1 + 2 = (m + 2) + 1 by omega, finSum_succ, ihm, finSum_succ, add_assoc]
          apply congrArg (d0 + d0 + ·)
          apply congrArg (finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) m + ·)
          dsimp [d]
      rw [show n = (n - 2) + 2 by omega]
      exact hsplit (n - 2)
    rw [hn_eq]
    have hdiff : (d0 + d0 + finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (n - 2)) - D =
        finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (n - 2) - ofRat ((1 : Rat) / 32) := by
      dsimp [D]
      rw [sub_eq_add_neg, sub_eq_add_neg]
      have hneg_add : -(d0 + d0 + ofRat ((1 : Rat) / 32)) = -(d0 + d0) + -(ofRat ((1 : Rat) / 32)) := by
        have hs : (d0 + d0 + ofRat ((1 : Rat) / 32)) + (-(d0 + d0) + -(ofRat ((1 : Rat) / 32))) = 0 := by
          rw [add_assoc (d0 + d0) _ _, ← add_assoc (ofRat ((1 : Rat) / 32)) _ _,
              add_comm (ofRat ((1 : Rat) / 32)) (-(d0 + d0)),
              add_assoc (-(d0 + d0)) (ofRat ((1 : Rat) / 32)) _, add_neg_cancel, add_zero, add_neg_cancel]
        have h3 := congrArg (-(d0 + d0 + ofRat ((1 : Rat) / 32)) + ·) hs
        rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
        exact h3.symm
      rw [hneg_add]
      have hre : (d0 + d0 + finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (n - 2)) +
          (-(d0 + d0) + -(ofRat ((1 : Rat) / 32))) =
          ((d0 + d0) + -(d0 + d0)) +
            (finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) (n - 2) +
              -(ofRat ((1 : Rat) / 32))) := by ac_rfl
      rw [hre, add_neg_cancel, zero_add]
    rw [hdiff]
    exact hN0 (n - 2) (by omega)
  let A : R → Prop := fun y => ∃ x0 x1, CantorSet 1 a9 x0 ∧ CantorSet 1 a9 x1 ∧ y = x0 + x1
  let alpha_t : Nat → R := fun j => alpha (j + 2)
  let lam_t : Nat → R := fun j => lam (j + 2)
  let d_t : Nat → R := fun j => d (j + 2)
  have hsuper_t : ∀ C : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → lam_t k * ((2 ^ (C * k) : Nat) : R) ≤ 1 := fun C => by
    obtain ⟨K, hK⟩ := exp2_eventually_beats_linear C
    refine ⟨K, fun k hk => ?_⟩
    dsimp [lam_t, lam]
    have hge : C * k + 1 ≤ 2 ^ (k + 2) := by
      have h1 := hK k hk
      have h2 : 2 ^ k ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hsp : 2 ^ (k + 2) = C * k + (2 ^ (k + 2) - C * k) := by omega
    rw [hsp, pow_add, mul_comm ((ofRat 2⁻¹) ^ (C * k)) _, mul_assoc, r_natCast_pow, ← r_pow_mul,
        show ((2 : Nat) : R) = (2 : R) from rfl, mul_comm (ofRat (2 : Rat)⁻¹) 2,
        r_two_mul_half_inv, r_one_pow, mul_one]
    rw [← r_one_pow (2 ^ (k + 2) - C * k)]
    exact pow_le_pow_left r_half_nonneg (le_of_lt r_half_lt_one) _
  have hD_tail_le : ∀ N : Nat, finSum d_t N ≤ ofRat ((1 : Rat) / 32) := fun N => by
    have h1 : finSum d_t N = finSum (fun j => ofRat ((1 : Rat) / ((2 ^ (j + 6) : Nat) : Rat))) N :=
      finSum_eq_of_lt (fun j _ => by dsimp [d_t, d])
    rw [h1]
    exact finSum_le_hasSum (fun j => by rw [r_inv_pow2_eq (j + 6)]; exact pow_nonneg r_half_nonneg _) htail_geom N
  have hdim_sum := dimH_le_box_plus_superexp_tail A (ofRat (2 : Rat)⁻¹)
    (le_of_lt r_half_pos) boxCoverable_cantor_1_9_sum
    alpha_t lam_t d_t
    (fun j => hlam_pos (j + 2))
    (fun j => ⟨(hNull.1 (j + 2)).1, lt_trans (hNull.1 (j + 2)).2 r_half_lt_one⟩)
    (fun j => hd_spec (j + 2))
    (ofRat ((1 : Rat) / 32))
    (le_of_lt (lt_of_lt_of_eq (pow_pos r_half_pos 5) h1_32_eq.symm))
    hD_tail_le
    hsuper_t
  have h132_eq : ofRat ((1 : Rat) / 32) = ((1 : Nat) : R) * ofRat ((32 : Nat) : Rat)⁻¹ := by
    rw [show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
    apply congrArg ofRat
    rw [Rat.div_def, Rat.one_mul, show (32 : Rat) = ((32 : Nat) : Rat) by decide]
  have hinv32 : ofRat ((32 : Nat) : Rat)⁻¹ * ((32 : Nat) : R) = 1 := by
    change ofRat ((32 : Nat) : Rat)⁻¹ * ofRat ((32 : Nat) : Rat) = ofRat 1
    rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (by decide)]
  have hinv2_mul32 : ofRat (2 : Rat)⁻¹ * ((32 : Nat) : R) = ((16 : Nat) : R) := by
    have h32 : ((32 : Nat) : R) = ((2 : Nat) : R) * ((16 : Nat) : R) := by rw [← r_natCast_mul]
    rw [h32, ← mul_assoc, mul_comm (ofRat (2 : Rat)⁻¹) ((2 : Nat) : R),
        show ((2 : Nat) : R) = (2 : R) from rfl, r_two_mul_half_inv, one_mul]
  have h17_32_eq : ofRat ((17 : Rat) / 32) = ((17 : Nat) : R) * ofRat ((32 : Nat) : Rat)⁻¹ := by
    rw [Rat.div_def, ← ofRat_mul, show (17 : Rat) = ((17 : Nat) : Rat) by decide,
        show (32 : Rat) = ((32 : Nat) : Rat) by decide]
    rfl
  have h17_eq : ofRat (2 : Rat)⁻¹ + ofRat ((1 : Rat) / 32) = ofRat ((17 : Rat) / 32) := by
    have hm : (ofRat (2 : Rat)⁻¹ + ofRat ((1 : Rat) / 32)) * ((32 : Nat) : R) =
        ofRat ((17 : Rat) / 32) * ((32 : Nat) : R) := by
      rw [add_mul, hinv2_mul32, h132_eq, mul_assoc, hinv32, mul_one, h17_32_eq, mul_assoc, hinv32, mul_one,
          ← r_natCast_add 16 1]
    have h1 := congrArg (· * ofRat ((32 : Nat) : Rat)⁻¹) hm
    rwa [mul_assoc, mul_comm ((32 : Nat) : R) _, hinv32, mul_one,
         mul_assoc (ofRat ((17 : Rat) / 32)) _ _, mul_comm ((32 : Nat) : R) _, hinv32, mul_one] at h1
  rw [h17_eq] at hdim_sum
  have hsub_sum : ∀ y, CantorSumSet alpha lam y →
      ∃ xA xB, A xA ∧ CantorSumSet alpha_t lam_t xB ∧ y = xA + xB := fun y ⟨x, hx_mem, hx_sum⟩ => by
    have hx2 : HasSum (fun j => x (2 + j)) (y - finSum x 2) := hasSum_shift hx_sum 2
    have hmem0 : CantorSet 1 a9 (x 0) := by
      have := hx_mem 0; dsimp [alpha, lam] at this; exact this
    have hmem1 : CantorSet 1 a9 (x 1) := by
      have := hx_mem 1; dsimp [alpha, lam] at this; exact this
    have hfin2 : finSum x 2 = x 0 + x 1 := by
      rw [finSum_succ, finSum_succ, finSum_zero, zero_add]
    have hmem_t : ∀ j, CantorSet (lam_t j) (alpha_t j) (x (j + 2)) := fun j => hx_mem (j + 2)
    have hx2' : HasSum (fun j => x (j + 2)) (y - (x 0 + x 1)) := by
      have heq : (fun j => x (j + 2)) = (fun j => x (2 + j)) := funext fun j => congrArg x (Nat.add_comm j 2)
      rw [heq, ← hfin2]; exact hx2
    refine ⟨x 0 + x 1, y - (x 0 + x 1), ⟨x 0, x 1, hmem0, hmem1, rfl⟩, ⟨fun j => x (j + 2), hmem_t, hx2'⟩, ?_⟩
    rw [add_comm (x 0 + x 1) _, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
  have hdim_ub : dimH_le (CantorSumSet alpha lam) (ofRat ((17 : Rat) / 32)) :=
    dimH_mono_le hsub_sum hdim_sum
  have h9inv : ((9 : Nat) : R) * a9 = 1 := by
    change ofRat ((9 : Nat) : Rat) * ofRat (9 : Rat)⁻¹ = ofRat 1
    rw [ofRat_mul, show ((9 : Nat) : Rat) = 9 by decide, Rat.mul_inv_cancel 9 (by decide)]
  have hd0_lb : ((3 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ ≤ d0 := by
    refine Classical.byContradiction fun hnot => ?_
    have hlt := not_le.mp hnot
    have hbad := hd0.1 3 10 (by omega) (by omega) hlt
    have h93_pos : 0 < (((9 : Nat) : R) ^ 3) := pow_pos (r_natCast_pos (by omega : 0 < 9)) 3
    have hmul := r_mul_lt_mul_of_pos_right hbad h93_pos
    rw [one_mul, mul_assoc, ← r_pow_mul, mul_comm a9 ((9 : Nat) : R), h9inv, r_one_pow, mul_one] at hmul
    have h93_eq : ((9 : Nat) : R) ^ 3 = ((729 : Nat) : R) := by
      rw [← r_natCast_pow 9 3]
    have h210_eq : ((2 ^ 10 : Nat) : R) = ((1024 : Nat) : R) :=
      congrArg (fun k : Nat => (k : R)) (by decide : 2 ^ 10 = 1024)
    rw [h93_eq, h210_eq] at hmul
    exact not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (by decide : 729 ≤ 1024)))
  have hsum_lb : ((6 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ + ofRat ((1 : Rat) / 32) ≤ D := by
    have h6eq : ((6 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ =
        ((3 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ + ((3 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ := by
      rw [← add_mul, ← r_natCast_add 3 3]
    rw [h6eq]
    dsimp [D]
    exact r_add_le_add_right (add_le_add hd0_lb hd0_lb) _
  have h17_half_eq : ofRat ((17 : Rat) / 32) = ((1 : Nat) : R) * ofRat ((2 : Nat) : Rat)⁻¹ + ofRat ((1 : Rat) / 32) := by
    rw [show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]; exact h17_eq.symm
  have hD_gt : ofRat ((17 : Rat) / 32) < D := by
    have h1 : ((1 : Nat) : R) * ofRat ((2 : Nat) : Rat)⁻¹ < ((6 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ :=
      r_nat_div_lt_nat_div (by omega : 0 < 2) (by omega : 0 < 10) (by decide : 1 * 10 < 6 * 2)
    have h2 := add_lt_add_right h1 (ofRat ((1 : Rat) / 32))
    rw [← h17_half_eq] at h2
    exact lt_of_lt_of_le h2 hsum_lb
  have hnot_ge : ¬ dimH_ge (CantorSumSet alpha lam) D := by
    intro hge
    have h58_lo : ofRat ((17 : Rat) / 32) < ((5 : Nat) : R) * ofRat ((8 : Nat) : Rat)⁻¹ := by
      rw [h17_32_eq]
      exact r_nat_div_lt_nat_div (by omega : 0 < 32) (by omega : 0 < 8) (by decide : 17 * 8 < 5 * 32)
    have h58_eq : ((5 : Nat) : R) * ofRat ((8 : Nat) : Rat)⁻¹ =
        ((19 : Nat) : R) * ofRat ((32 : Nat) : Rat)⁻¹ + ofRat ((1 : Rat) / 32) := by
      rw [h132_eq, ← add_mul, ← r_natCast_add 19 1]
      have hinv8 : ofRat ((8 : Nat) : Rat)⁻¹ * ((32 : Nat) : R) = ((4 : Nat) : R) := by
        have h32 : ((32 : Nat) : R) = ((4 : Nat) : R) * ((8 : Nat) : R) := by rw [← r_natCast_mul]
        rw [h32, mul_comm ((4 : Nat) : R) ((8 : Nat) : R), ← mul_assoc]
        have hinv : ofRat ((8 : Nat) : Rat)⁻¹ * ((8 : Nat) : R) = 1 := by
          change ofRat ((8 : Nat) : Rat)⁻¹ * ofRat ((8 : Nat) : Rat) = ofRat 1
          rw [ofRat_mul, Rat.mul_comm, Rat.mul_inv_cancel _ (by decide)]
        rw [hinv, one_mul]
      have hmul32 : ((5 : Nat) : R) * ofRat ((8 : Nat) : Rat)⁻¹ * ((32 : Nat) : R) =
          ((19 + 1 : Nat) : R) * ofRat ((32 : Nat) : Rat)⁻¹ * ((32 : Nat) : R) := by
        rw [mul_assoc, hinv8, mul_assoc, hinv32, mul_one, ← r_natCast_mul]
      have h1 := congrArg (· * ofRat ((32 : Nat) : Rat)⁻¹) hmul32
      rwa [mul_assoc, mul_comm ((32 : Nat) : R) _, hinv32, mul_one,
           mul_assoc (((19 + 1 : Nat) : R) * _) _ _, mul_comm ((32 : Nat) : R) _, hinv32, mul_one] at h1
    have h58_hi : ((5 : Nat) : R) * ofRat ((8 : Nat) : Rat)⁻¹ < D := by
      have h1 : ((19 : Nat) : R) * ofRat ((32 : Nat) : Rat)⁻¹ < ((6 : Nat) : R) * ofRat ((10 : Nat) : Rat)⁻¹ :=
        r_nat_div_lt_nat_div (by omega : 0 < 32) (by omega : 0 < 10) (by decide : 19 * 10 < 6 * 32)
      have h2 := add_lt_add_right h1 (ofRat ((1 : Rat) / 32))
      rw [← h58_eq] at h2
      exact lt_of_lt_of_le h2 hsum_lb
    exact hge 5 8 (by omega) (by omega) h58_hi (hdim_ub 5 8 (by omega) (by omega) h58_lo)
  exact ⟨alpha, lam, d, D, hNull, hlam_pos, hlam_lim, hd_spec, hd_sum, hdim_ub, hD_gt, hnot_ge⟩

end RefutationGeneric

-- =========================================================================
-- Section 5: Positive Characterization (Section 4.2 Q4(b))
-- =========================================================================

section PositiveCharacterization

open R

private theorem nat_two_adic_unique {a1 b1 a2 b2 : Nat}
    (h : 2 ^ a1 * (2 * b1 + 1) = 2 ^ a2 * (2 * b2 + 1)) : a1 = a2 ∧ b1 = b2 := by
  have haux : ∀ x1 y1 x2 y2 : Nat, x1 ≤ x2 →
      2 ^ x1 * (2 * y1 + 1) = 2 ^ x2 * (2 * y2 + 1) → x1 = x2 ∧ y1 = y2 := by
    intro x1 y1 x2 y2 hle heq
    by_cases hlt : x1 < x2
    · have hsp : x2 = x1 + (x2 - x1) := by omega
      rw [hsp, Nat.pow_add, Nat.mul_assoc] at heq
      have hpos : 0 < 2 ^ x1 := Nat.pow_pos (by omega)
      have hcancel : 2 * y1 + 1 = 2 ^ (x2 - x1) * (2 * y2 + 1) := Nat.eq_of_mul_eq_mul_left hpos heq
      have hpos_d : 0 < x2 - x1 := by omega
      have hsp2 : x2 - x1 = (x2 - x1 - 1) + 1 := by omega
      rw [hsp2, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc] at hcancel
      omega
    · have hxeq : x1 = x2 := by omega
      subst hxeq
      have hpos : 0 < 2 ^ x1 := Nat.pow_pos (by omega)
      have hcancel : 2 * y1 + 1 = 2 * y2 + 1 := Nat.eq_of_mul_eq_mul_left hpos heq
      exact ⟨rfl, by omega⟩
  by_cases h12 : a1 ≤ a2
  · exact haux a1 b1 a2 b2 h12 h
  · have h21 : a2 ≤ a1 := by omega
    obtain ⟨ha, hb⟩ := haux a2 b2 a1 b1 h21 h.symm
    exact ⟨ha.symm, hb.symm⟩

private theorem mod_eq_pow2_iff {a z : Nat} :
    z % 2 ^ (a + 1) = 2 ^ a ↔ ∃ b, z = 2 ^ a * (2 * b + 1) := by
  constructor
  · intro hmod
    refine ⟨z / 2 ^ (a + 1), ?_⟩
    have hdiv := Nat.div_add_mod z (2 ^ (a + 1))
    have hpow : 2 ^ (a + 1) = 2 ^ a * 2 := by rw [Nat.pow_succ]
    calc
      z = 2 ^ (a + 1) * (z / 2 ^ (a + 1)) + z % 2 ^ (a + 1) := hdiv.symm
      _ = (2 ^ a * 2) * (z / 2 ^ (a + 1)) + 2 ^ a := by rw [hmod, hpow]
      _ = 2 ^ a * (2 * (z / 2 ^ (a + 1)) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
  · rintro ⟨b, rfl⟩
    have hlt : 2 ^ a < 2 ^ (a + 1) := by
      rw [Nat.pow_succ]
      have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
      omega
    have heq : 2 ^ a * (2 * b + 1) = 2 ^ a + 2 ^ (a + 1) * b := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_one, Nat.add_comm, ← Nat.mul_assoc]
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private def hasInRange (K : Nat) (idx : Nat → Nat) (z : Nat) : Bool :=
  match K with
  | 0 => false
  | k + 1 => hasInRange k idx z || decide (z % 2 ^ (idx k + 1) = 2 ^ (idx k))

private theorem hasInRange_iff (K : Nat) (idx : Nat → Nat) (z : Nat) :
    hasInRange K idx z = true ↔ ∃ k, k < K ∧ z % 2 ^ (idx k + 1) = 2 ^ (idx k) := by
  induction K with
  | zero =>
    constructor
    · intro h; simp [hasInRange] at h
    · rintro ⟨k, hk, _⟩; exact False.elim (Nat.not_lt_zero k hk)
  | succ k ih =>
    dsimp [hasInRange]
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨j, hj, hmod⟩ | hdec)
      · exact ⟨j, Nat.lt_succ_of_lt hj, hmod⟩
      · exact ⟨k, Nat.lt_succ_self k, of_decide_eq_true hdec⟩
    · rintro ⟨j, hj, hmod⟩
      by_cases hjk : j < k
      · exact Or.inl ⟨j, hjk, hmod⟩
      · have hjeq : j = k := by omega
        subst hjeq
        exact Or.inr (decide_eq_true hmod)

private def countTrue (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countTrue p n + if p n then 1 else 0

private theorem countTrue_zero (p : Nat → Bool) : countTrue p 0 = 0 := rfl

private theorem countTrue_succ (p : Nat → Bool) (n : Nat) :
    countTrue p (n + 1) = countTrue p n + if p n then 1 else 0 := rfl

private theorem countTrue_mono (p : Nat → Bool) {m n : Nat} (hmn : m ≤ n) :
    countTrue p m ≤ countTrue p n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [countTrue_succ]
    omega

private theorem countTrue_add (p : Nat → Bool) (a b : Nat) :
    countTrue p (a + b) = countTrue p a + countTrue (fun j => p (a + j)) b := by
  induction b with
  | zero => simp [countTrue]
  | succ k ih =>
    rw [← Nat.add_assoc, countTrue_succ, countTrue_succ, ih]
    omega

private theorem countTrue_all_false (p : Nat → Bool) (n : Nat)
    (hf : ∀ i, i < n → p i = false) : countTrue p n = 0 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countTrue_succ, ih (fun i hi => hf i (Nat.lt_succ_of_lt hi)),
        hf k (Nat.lt_succ_self k)]
    rfl

private theorem countTrue_or_disjoint (p1 p2 : Nat → Bool) (n : Nat)
    (hdisj : ∀ i, i < n → ¬ (p1 i = true ∧ p2 i = true)) :
    countTrue (fun i => p1 i || p2 i) n = countTrue p1 n + countTrue p2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [countTrue_succ, countTrue_succ, countTrue_succ,
        ih (fun i hi => hdisj i (Nat.lt_succ_of_lt hi))]
    have hd := hdisj k (Nat.lt_succ_self k)
    cases h1 : p1 k <;> cases h2 : p2 k <;> simp_all <;> omega

private theorem countTrue_exists_rank_lt (p : Nat → Bool) {K i : Nat} (hi : i < countTrue p K) :
    ∃ m, m < K ∧ p m = true ∧ countTrue p m = i := by
  induction K with
  | zero => exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    rw [countTrue_succ] at hi
    cases hk : p k with
    | false =>
      rw [hk] at hi; simp at hi
      obtain ⟨m, hm, hpm, hcm⟩ := ih hi
      exact ⟨m, Nat.lt_succ_of_lt hm, hpm, hcm⟩
    | true =>
      rw [hk] at hi; simp at hi
      by_cases hilt : i < countTrue p k
      · obtain ⟨m, hm, hpm, hcm⟩ := ih hilt
        exact ⟨m, Nat.lt_succ_of_lt hm, hpm, hcm⟩
      · have hieq : i = countTrue p k := by omega
        exact ⟨k, Nat.lt_succ_self k, hk, hieq.symm⟩

private theorem countTrue_strict_mono_at_true (p : Nat → Bool) {m1 m2 : Nat}
    (hm1 : m1 < m2) (hp1 : p m1 = true) : countTrue p m1 < countTrue p m2 := by
  have h1 : countTrue p (m1 + 1) = countTrue p m1 + 1 := by
    rw [countTrue_succ, hp1]; rfl
  have h2 : countTrue p (m1 + 1) ≤ countTrue p m2 := countTrue_mono p hm1
  omega

private theorem countTrue_mod_pow2_unit (a : Nat) :
    countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) (2 ^ (a + 1)) = 1 := by
  have hpos : 0 < 2 ^ a := Nat.pow_pos (by omega)
  have hpow : 2 ^ (a + 1) = 2 ^ a + 2 ^ a := by rw [Nat.pow_succ, Nat.mul_two]
  have hsplit : 2 ^ (a + 1) = (2 ^ a - 1) + 1 + 2 ^ a := by omega
  have hsp : countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) (2 ^ (a + 1)) =
      countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) ((2 ^ a - 1) + 1 + 2 ^ a) :=
    congrArg (countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a))) hsplit
  rw [hsp, countTrue_add, countTrue_add]
  have hpart1 : countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) (2 ^ a - 1) = 0 :=
    countTrue_all_false _ _ (fun j hj => by
      have hlt : j + 1 < 2 ^ (a + 1) := by omega
      rw [Nat.mod_eq_of_lt hlt]
      exact decide_eq_false (by omega))
  have hpart2 : countTrue (fun j => decide (((2 ^ a - 1 + j) + 1) % 2 ^ (a + 1) = 2 ^ a)) 1 = 1 := by
    rw [countTrue_succ, countTrue_zero, Nat.zero_add, Nat.add_zero]
    have heq : (2 ^ a - 1 + 0) + 1 = 2 ^ a := by omega
    have hlt : 2 ^ a < 2 ^ (a + 1) := by omega
    rw [heq, Nat.mod_eq_of_lt hlt, decide_eq_true rfl]
    rfl
  have hpart3 : countTrue (fun j => decide ((((2 ^ a - 1 + 1) + j) + 1) % 2 ^ (a + 1) = 2 ^ a)) (2 ^ a) = 0 :=
    countTrue_all_false _ _ (fun j hj => by
      have heq1 : ((2 ^ a - 1 + 1) + j) + 1 = 2 ^ a + j + 1 := by omega
      rw [heq1]
      by_cases hlast : j + 1 = 2 ^ a
      · have htot : 2 ^ a + j + 1 = 2 ^ (a + 1) := by omega
        rw [htot, Nat.mod_self]
        exact decide_eq_false (by omega)
      · have hlt : 2 ^ a + j + 1 < 2 ^ (a + 1) := by omega
        rw [Nat.mod_eq_of_lt hlt]
        exact decide_eq_false (by omega))
  rw [hpart1, hpart2, hpart3]

private theorem countTrue_mod_pow2_mul (a t : Nat) :
    countTrue (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) (t * 2 ^ (a + 1)) = t := by
  induction t with
  | zero => simp [countTrue]
  | succ k ih =>
    rw [Nat.succ_mul, countTrue_add, ih]
    have hshift : (fun j => decide ((k * 2 ^ (a + 1) + j + 1) % 2 ^ (a + 1) = 2 ^ a)) =
        (fun j => decide ((j + 1) % 2 ^ (a + 1) = 2 ^ a)) := by
      funext j
      have hre : k * 2 ^ (a + 1) + j + 1 = (j + 1) + 2 ^ (a + 1) * k := by
        rw [Nat.mul_comm k (2 ^ (a + 1))]; omega
      rw [hre, Nat.add_mul_mod_self_left]
    rw [hshift, countTrue_mod_pow2_unit a]

private theorem idx_mono_of_strict {idx : Nat → Nat} (hidx : ∀ i j, i < j → idx i < idx j)
    {i j : Nat} (hij : i ≤ j) : idx i ≤ idx j := by
  by_cases hlt : i < j
  · exact Nat.le_of_lt (hidx i j hlt)
  · have : i = j := by omega
    subst this; exact Nat.le_refl _

private theorem idx_ge_self_of_strict {idx : Nat → Nat} (hidx : ∀ i j, i < j → idx i < idx j)
    (k : Nat) : k ≤ idx k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    have hlt := hidx m (m + 1) (Nat.lt_succ_self m)
    omega

private theorem countTrue_mask_period (K_idx : Nat) (hK : 0 < K_idx)
    (idx : Nat → Nat) (hidx : ∀ i j, i < j → idx i < idx j) :
    let P := 2 ^ (idx (K_idx - 1) + 1)
    let mask : Nat → Bool := fun m => hasInRange K_idx idx (m + 1)
    (∀ m, mask (m + P) = mask m) ∧
    countTrue mask P = finSumNat K_idx (fun k => P / 2 ^ (idx k + 1)) := by
  intro P mask
  have hdivP : ∀ k, k < K_idx → P = (P / 2 ^ (idx k + 1)) * 2 ^ (idx k + 1) := fun k hk => by
    have hle : idx k + 1 ≤ idx (K_idx - 1) + 1 :=
      Nat.add_le_add_right (idx_mono_of_strict hidx (by omega)) 1
    have hsp : idx (K_idx - 1) + 1 = (idx (K_idx - 1) + 1 - (idx k + 1)) + (idx k + 1) := by omega
    have hP : P = 2 ^ (idx (K_idx - 1) + 1 - (idx k + 1)) * 2 ^ (idx k + 1) := by
      have h1 := congrArg (2 ^ ·) hsp
      change P = 2 ^ (idx (K_idx - 1) + 1 - (idx k + 1) + (idx k + 1)) at h1
      rwa [Nat.pow_add] at h1
    have hpos : 0 < 2 ^ (idx k + 1) := Nat.pow_pos (by omega)
    have hq_eq : P / 2 ^ (idx k + 1) = 2 ^ (idx (K_idx - 1) + 1 - (idx k + 1)) := by
      rw [hP, Nat.mul_div_cancel _ hpos]
    rw [hq_eq, ← hP]
  have hper : ∀ m, mask (m + P) = mask m := fun m => by
    dsimp [mask]
    apply Bool.eq_iff_iff.mpr
    rw [hasInRange_iff, hasInRange_iff]
    constructor <;> rintro ⟨k, hk, hmod⟩
    · refine ⟨k, hk, ?_⟩
      have hP := hdivP k hk
      have hre : m + P + 1 = (m + 1) + 2 ^ (idx k + 1) * (P / 2 ^ (idx k + 1)) := by
        calc
          m + P + 1 = (m + 1) + P := by omega
          _ = (m + 1) + (P / 2 ^ (idx k + 1)) * 2 ^ (idx k + 1) := by rw [← hP]
          _ = (m + 1) + 2 ^ (idx k + 1) * (P / 2 ^ (idx k + 1)) := by rw [Nat.mul_comm]
      rw [hre, Nat.add_mul_mod_self_left] at hmod
      exact hmod
    · refine ⟨k, hk, ?_⟩
      have hP := hdivP k hk
      have hre : m + P + 1 = (m + 1) + 2 ^ (idx k + 1) * (P / 2 ^ (idx k + 1)) := by
        calc
          m + P + 1 = (m + 1) + P := by omega
          _ = (m + 1) + (P / 2 ^ (idx k + 1)) * 2 ^ (idx k + 1) := by rw [← hP]
          _ = (m + 1) + 2 ^ (idx k + 1) * (P / 2 ^ (idx k + 1)) := by rw [Nat.mul_comm]
      rw [hre, Nat.add_mul_mod_self_left]
      exact hmod
  have hcnt : ∀ K, K ≤ K_idx →
      countTrue (fun m => hasInRange K idx (m + 1)) P = finSumNat K (fun k => P / 2 ^ (idx k + 1)) := by
    intro K hKK
    induction K with
    | zero =>
      dsimp [finSumNat]
      exact countTrue_all_false _ P (fun _ _ => rfl)
    | succ k ih =>
      have hk_lt : k < K_idx := by omega
      have hdisj : ∀ m, m < P → ¬ (hasInRange k idx (m + 1) = true ∧
          decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k)) = true) := by
        intro m _ ⟨h1, h2⟩
        rw [hasInRange_iff] at h1
        obtain ⟨j, hj, hmodj⟩ := h1
        have hmodk : (m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k) := of_decide_eq_true h2
        rw [mod_eq_pow2_iff] at hmodj hmodk
        obtain ⟨bj, hzj⟩ := hmodj
        obtain ⟨bk, hzk⟩ := hmodk
        obtain ⟨hidx_eq, _⟩ := nat_two_adic_unique (hzj.symm.trans hzk)
        have hlt := hidx j k hj
        omega
      have heq_f : (fun m => hasInRange (k + 1) idx (m + 1)) =
          (fun m => hasInRange k idx (m + 1) || decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k))) := rfl
      rw [heq_f, countTrue_or_disjoint _ _ P hdisj, ih (Nat.le_of_lt hk_lt)]
      dsimp [finSumNat]
      have hP := hdivP k hk_lt
      have hcnt_k : countTrue (fun m => decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k))) P =
          P / 2 ^ (idx k + 1) := by
        have h1 : countTrue (fun m => decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k))) P =
            countTrue (fun m => decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k)))
              ((P / 2 ^ (idx k + 1)) * 2 ^ (idx k + 1)) :=
          congrArg (countTrue (fun m => decide ((m + 1) % 2 ^ (idx k + 1) = 2 ^ (idx k)))) hP
        rw [h1, countTrue_mod_pow2_mul (idx k) (P / 2 ^ (idx k + 1))]
      rw [hcnt_k]
  exact ⟨hper, hcnt K_idx (Nat.le_refl K_idx)⟩

private theorem countTrue_blocks (mask : Nat → Bool) (P : Nat)
    (hper : ∀ m, mask (m + P) = mask m) (B : Nat) :
    countTrue mask (B * P) = B * countTrue mask P := by
  have hper_mul : ∀ b m, mask (b * P + m) = mask m := fun b => by
    induction b with
    | zero => intro m; simp
    | succ c ihc =>
      intro m
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm P m, ← Nat.add_assoc, hper, ihc]
  induction B with
  | zero => simp [countTrue]
  | succ b ih =>
    rw [Nat.succ_mul, countTrue_add, ih]
    have hshift : (fun j => mask (b * P + j)) = mask := funext (hper_mul b)
    rw [hshift, Nat.succ_mul]

private theorem finSum_eq_zero_of_lt (N : Nat) (g : Nat → R) (hg : ∀ i, i < N → g i = 0) :
    finSum g N = 0 := by
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [finSum_succ, ih (fun i hi => hg i (Nat.lt_succ_of_lt hi)),
        hg k (Nat.lt_succ_self k), add_zero]

private theorem finSum_if_eq_point (M m0 : Nat) (hm0 : m0 < M) (f : Nat → R) :
    finSum (fun m => if m = m0 then f m else 0) M = f m0 := by
  induction M with
  | zero => exact False.elim (Nat.not_lt_zero m0 hm0)
  | succ k ih =>
    rw [finSum_succ]
    by_cases hlt : m0 < k
    · have hne : k ≠ m0 := by omega
      rw [ih hlt]
      split
      · next heq => exact False.elim (hne heq)
      · rw [add_zero]
    · have hkeq : k = m0 := by omega
      subst hkeq
      have h0 : finSum (fun m => if m = k then f m else 0) k = 0 :=
        finSum_eq_zero_of_lt k _ (fun i hi => by
          have hne : i ≠ k := by omega
          split
          · next heq => exact False.elim (hne heq)
          · rfl)
      rw [h0, zero_add]
      split
      · rfl
      · next hne => exact False.elim (hne rfl)

private theorem finSum_if_or_disjoint (M : Nat) (P1 P2 : Nat → Prop)
    [DecidablePred P1] [DecidablePred P2] (f : Nat → R)
    (hdisj : ∀ m, m < M → ¬ (P1 m ∧ P2 m)) :
    finSum (fun m => if P1 m ∨ P2 m then f m else 0) M =
      finSum (fun m => if P1 m then f m else 0) M +
      finSum (fun m => if P2 m then f m else 0) M := by
  induction M with
  | zero => simp [finSum_zero, add_zero]
  | succ k ih =>
    rw [finSum_succ, finSum_succ, finSum_succ, ih (fun m hm => hdisj m (Nat.lt_succ_of_lt hm))]
    have hd := hdisj k (Nat.lt_succ_self k)
    split
    · next hor =>
      split
      · next h1 =>
        split
        · next h2 => exact False.elim (hd ⟨h1, h2⟩)
        · rw [add_zero]; ac_rfl
      · next hn1 =>
        split
        · rw [add_zero]; ac_rfl
        · next hn2 => exact False.elim (hor.elim hn1 hn2)
    · next hnor =>
      split
      · next h1 => exact False.elim (hnor (Or.inl h1))
      · split
        · next h2 => exact False.elim (hnor (Or.inr h2))
        · rw [add_zero, add_zero, add_zero]

private def dyad (bit : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => 2 * dyad bit k + if bit k then 1 else 0

private theorem dyad_inj {b1 b2 : Nat → Bool} {K : Nat} (h : dyad b1 K = dyad b2 K) :
    ∀ i, i < K → b1 i = b2 i := by
  induction K with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ k ih =>
    dsimp [dyad] at h
    have hk_eq : b1 k = b2 k := by
      cases h1 : b1 k <;> cases h2 : b2 k <;> simp_all <;> omega
    have hprev : dyad b1 k = dyad b2 k := by
      cases h1 : b1 k <;> cases h2 : b2 k <;> simp_all <;> omega
    intro i hi
    by_cases hik : i < k
    · exact ih hprev i hik
    · have hieq : i = k := by omega
      subst hieq; exact hk_eq

private theorem finSum_binTerm_eq_dyad (bit : Nat → Bool) (K : Nat) :
    finSum (fun m => boolToR (bit m) * (ofRat (2 : Rat)⁻¹) ^ (m + 1)) K =
      ((dyad bit K : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K := by
  induction K with
  | zero =>
    rw [finSum_zero]
    dsimp [dyad]
    change (0 : R) = ((0 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ 0
    rw [show ((0 : Nat) : R) = 0 from rfl, zero_mul]
  | succ k ih =>
    rw [finSum_succ, ih]
    dsimp [dyad]
    rw [r_natCast_add, r_natCast_mul, add_mul, pow_succ]
    have hleft : ((dyad bit k : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ k =
        (((2 : Nat) : R) * ((dyad bit k : Nat) : R)) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹) := by
      have hre : (((2 : Nat) : R) * ((dyad bit k : Nat) : R)) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹) =
          (((dyad bit k : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ k) * ((2 : R) * ofRat (2 : Rat)⁻¹) := by
        change (((2 : R) * ((dyad bit k : Nat) : R)) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹)) = _
        ac_rfl
      rw [hre, r_two_mul_half_inv, mul_one]
    have hbit : (((if bit k then 1 else 0 : Nat) : R) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹)) =
        boolToR (bit k) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹) := by
      cases bit k <;> simp [boolToR] <;> rfl
    rw [hleft, hbit]

private theorem r_pow_lt_cancel {a b : R} {q : Nat} (_ha : 0 ≤ a) (hb : 0 ≤ b) (_hq : 0 < q)
    (h : a ^ q < b ^ q) : a < b := by
  refine Classical.byContradiction fun hnot => ?_
  have hle : b ≤ a := not_lt.mp hnot
  exact not_le.mpr h (pow_le_pow_left hb hle q)

private def maxFin (N : Nat) (f : Nat → Nat) : Nat :=
  match N with
  | 0 => 0
  | k + 1 => max (maxFin k f) (f k)

private theorem le_maxFin (N : Nat) (f : Nat → Nat) (n : Nat) (hn : n < N) :
    f n ≤ maxFin N f := by
  induction N with
  | zero => exact False.elim (Nat.not_lt_zero n hn)
  | succ k ih =>
    dsimp [maxFin]
    by_cases hnk : n < k
    · exact Nat.le_trans (ih hnk) (Nat.le_max_left _ _)
    · have hneq : n = k := by omega
      subst hneq
      exact Nat.le_max_right _ _

private noncomputable def minNatBelow (P : Nat → Prop) (B : Nat) : Nat :=
  letI := Classical.propDecidable
  match B with
  | 0 => 0
  | b + 1 => if P (minNatBelow P b) then minNatBelow P b else b + 1

private theorem minNatBelow_le (P : Nat → Prop) (B : Nat) : minNatBelow P B ≤ B := by
  induction B with
  | zero => exact Nat.le_refl 0
  | succ b ih =>
    dsimp [minNatBelow]
    split
    · exact Nat.le_trans ih (Nat.le_succ b)
    · exact Nat.le_refl _

private theorem minNatBelow_spec (P : Nat → Prop) (B : Nat) (h : ∃ m, m ≤ B ∧ P m) :
    P (minNatBelow P B) ∧ ∀ j, j < minNatBelow P B → ¬ P j := by
  induction B with
  | zero =>
    obtain ⟨m, hm, hPm⟩ := h
    have hm0 : m = 0 := by omega
    subst hm0
    exact ⟨hPm, fun j hj => False.elim (Nat.not_lt_zero j hj)⟩
  | succ b ih =>
    dsimp [minNatBelow]
    by_cases hPb : ∃ m, m ≤ b ∧ P m
    · obtain ⟨hPmin, hmin⟩ := ih hPb
      split
      · exact ⟨hPmin, hmin⟩
      · next hnot => exact False.elim (hnot hPmin)
    · obtain ⟨m, hm, hPm⟩ := h
      have hmb1 : m = b + 1 := Classical.byContradiction fun hne => hPb ⟨m, by omega, hPm⟩
      subst hmb1
      have hnot : ¬ P (minNatBelow P b) := fun hP =>
        hPb ⟨minNatBelow P b, minNatBelow_le P b, hP⟩
      split
      · next hP => exact False.elim (hnot hP)
      · exact ⟨hPm, fun j hj => fun hPj => hPb ⟨j, by omega, hPj⟩⟩

theorem explicit_equality_family (idx : Nat → Nat)
    (hidx : ∀ i j, i < j → idx i < idx j) (D : R)
    (hD : HasSum (fun k => ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))) D) :
    let alpha : Nat → R := fun k => (ofRat (2 : Rat)⁻¹) ^ (2 ^ (idx k + 1))
    let lam : Nat → R := fun k =>
      ofRat (((2 ^ (2 ^ (idx k)) : Nat) : Rat) / (((2 ^ (2 ^ (idx k + 1)) - 1 : Nat) : Rat)))
    let d : Nat → R := fun k => ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))
    NullRatioSeq alpha ∧ (∀ k, 0 < lam k) ∧ Tendsto lam 0 ∧
    (∀ k, CantorDim (alpha k) (d k)) ∧ HasSum d D ∧
    dimH_eq (CantorSumSet alpha lam) D := by
  intro alpha lam d
  have hE_pos : ∀ k, 0 < 2 ^ (idx k) := fun k => Nat.pow_pos (by omega)
  have h2E_ge2 : ∀ k, 2 ≤ 2 ^ (idx k + 1) := fun k => by
    rw [Nat.pow_succ]; have := hE_pos k; omega
  have hdenom_pos : ∀ k, 0 < 2 ^ (2 ^ (idx k + 1)) - 1 := fun k => by
    have h4 : 4 ≤ 2 ^ (2 ^ (idx k + 1)) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (h2E_ge2 k)
      exact Nat.le_trans (by decide : 4 ≤ 2 ^ 2) this
    omega
  have hlam_pos : ∀ k, 0 < lam k := fun k => by
    let den : Nat := 2 ^ (2 ^ (idx k + 1)) - 1
    let num : Nat := 2 ^ (2 ^ (idx k))
    have hden0 : 0 < den := hdenom_pos k
    have hnum0 : 0 < num := Nat.pow_pos (by omega)
    have hmul : lam k * (den : R) = (num : R) := by
      change ofRat ((num : Rat) / (den : Rat)) * ofRat (den : Rat) = ofRat (num : Rat)
      rw [ofRat_mul, Rat.div_def, Rat.mul_assoc,
          Rat.inv_mul_cancel _ (fun h => rat_not_le_of_lt (rat_natCast_pos hden0) (by rw [h]; exact Rat.le_refl)),
          Rat.mul_one]
    refine Classical.byContradiction fun hnot => ?_
    have hle0 : lam k ≤ 0 := not_lt.mp hnot
    have hmul_le0 : lam k * (den : R) ≤ 0 := by
      have := mul_le_mul_of_nonneg_right hle0 (r_natCast_nonneg den)
      rwa [zero_mul] at this
    rw [hmul] at hmul_le0
    exact not_le.mpr (r_natCast_pos hnum0) hmul_le0
  have hlam_1sub : ∀ k, lam k * (1 - alpha k) = (ofRat (2 : Rat)⁻¹) ^ (2 ^ (idx k)) := fun k => by
    let E : Nat := 2 ^ (idx k)
    let E2 : Nat := 2 ^ (idx k + 1)
    have hE2_eq : E2 = 2 * E := by dsimp [E, E2]; rw [Nat.pow_succ, Nat.mul_comm]
    let den : Nat := 2 ^ E2 - 1
    let num : Nat := 2 ^ E
    have hden0 : 0 < den := hdenom_pos k
    have hpowE2 : 0 < 2 ^ E2 := Nat.pow_pos (by omega)
    have hlam_den : lam k * (den : R) = (num : R) := by
      change ofRat ((num : Rat) / (den : Rat)) * ofRat (den : Rat) = ofRat (num : Rat)
      rw [ofRat_mul, Rat.div_def, Rat.mul_assoc,
          Rat.inv_mul_cancel _ (fun h => rat_not_le_of_lt (rat_natCast_pos hden0) (by rw [h]; exact Rat.le_refl)),
          Rat.mul_one]
    have halpha_pow : alpha k * ((2 ^ E2 : Nat) : R) = 1 := by
      dsimp [alpha]
      rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          mul_comm (ofRat (2 : Rat)⁻¹) (2 : R), r_two_mul_half_inv, r_one_pow]
    have h1sub_pow : (1 - alpha k) * ((2 ^ E2 : Nat) : R) = (den : R) := by
      rw [sub_eq_add_neg, add_mul, one_mul, neg_mul, halpha_pow]
      have hden_add : den + 1 = 2 ^ E2 := by dsimp [den]; omega
      have hcast : ((den : Nat) : R) + 1 = ((2 ^ E2 : Nat) : R) := by
        rw [← hden_add, r_natCast_add]; rfl
      rw [← hcast, add_assoc, add_neg_cancel, add_zero]
    have htot1 : (lam k * (1 - alpha k)) * ((2 ^ E2 : Nat) : R) = (num : R) := by
      rw [mul_assoc, h1sub_pow, hlam_den]
    have htot2 := congrArg (· * (ofRat (2 : Rat)⁻¹) ^ E2) htot1
    have hinv_E2 : ((2 ^ E2 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ E2 = 1 := by
      rw [r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          r_two_mul_half_inv, r_one_pow]
    have hRHS : (num : R) * (ofRat (2 : Rat)⁻¹) ^ E2 = (ofRat (2 : Rat)⁻¹) ^ E := by
      dsimp [num]
      rw [hE2_eq, show 2 * E = E + E by omega, pow_add, ← mul_assoc, r_natCast_pow,
          ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          r_two_mul_half_inv, r_one_pow, one_mul]
    rw [mul_assoc, hinv_E2, mul_one, hRHS] at htot2
    exact htot2
  have hlam_ub : ∀ k, lam k ≤ (ofRat (2 : Rat)⁻¹) ^ (2 ^ (idx k) - 1) := fun k => by
    let E : Nat := 2 ^ (idx k)
    let E2 : Nat := 2 ^ (idx k + 1)
    have hE1 : 1 ≤ E := hE_pos k
    have hE2_eq : E2 = 2 * E := by dsimp [E, E2]; rw [Nat.pow_succ, Nat.mul_comm]
    let den : Nat := 2 ^ E2 - 1
    let num : Nat := 2 ^ E
    have hden0 : 0 < den := hdenom_pos k
    have hpow_ge : 2 ^ (E2 - 1) ≤ den := by
      have hpos1 : 1 ≤ 2 ^ (E2 - 1) := Nat.pow_pos (by omega)
      have hsp : E2 = (E2 - 1) + 1 := by omega
      have h2eq : 2 ^ E2 = 2 ^ (E2 - 1) + 2 ^ (E2 - 1) := by
        conv => lhs; rw [hsp, Nat.pow_succ, Nat.mul_two]
      dsimp [den]; omega
    have hsp_exp : E2 - 1 = (E - 1) + E := by omega
    have hmul_den : ((2 ^ (E - 1) : Nat) : R) * (num : R) ≤ (den : R) := by
      dsimp [num]
      rw [← r_natCast_mul, ← Nat.pow_add, ← hsp_exp]
      exact ofRat_le.mpr (rat_natCast_le_natCast hpow_ge)
    have h1 := mul_le_mul_of_nonneg_left hmul_den (pow_nonneg r_half_nonneg (E - 1))
    have hL : (ofRat (2 : Rat)⁻¹) ^ (E - 1) * (((2 ^ (E - 1) : Nat) : R) * (num : R)) = (num : R) := by
      rw [← mul_assoc, r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          mul_comm (ofRat (2 : Rat)⁻¹) (2 : R), r_two_mul_half_inv, r_one_pow, one_mul]
    rw [hL] at h1
    have hlam_den : lam k * (den : R) = (num : R) := by
      change ofRat ((num : Rat) / (den : Rat)) * ofRat (den : Rat) = ofRat (num : Rat)
      rw [ofRat_mul, Rat.div_def, Rat.mul_assoc,
          Rat.inv_mul_cancel _ (fun h => rat_not_le_of_lt (rat_natCast_pos hden0) (by rw [h]; exact Rat.le_refl)),
          Rat.mul_one]
    rw [← hlam_den] at h1
    refine Classical.byContradiction fun hnot => ?_
    have hlt := not_le.mp hnot
    have hlt_mul := r_mul_lt_mul_of_pos_right hlt (r_natCast_pos hden0)
    rw [mul_comm (lam k) (den : R), mul_comm ((ofRat (2 : Rat)⁻¹) ^ (E - 1)) (den : R)] at h1
    rw [mul_comm (lam k) (den : R), mul_comm ((ofRat (2 : Rat)⁻¹) ^ (E - 1)) (den : R)] at hlt_mul
    exact not_le.mpr hlt_mul h1
  have hNull : NullRatioSeq alpha := by
    refine ⟨fun k => ⟨pow_pos r_half_pos _, ?_⟩, fun eps heps => ?_⟩
    · have h1 := r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) (h2E_ge2 k)
      have h2 : (ofRat (2 : Rat)⁻¹) ^ 2 < ofRat (2 : Rat)⁻¹ := by
        rw [pow_succ, pow_succ, pow_zero, one_mul]
        have := mul_lt_mul_of_pos_left r_half_lt_one r_half_pos
        rwa [mul_one] at this
      exact lt_of_le_of_lt h1 h2
    · obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
      refine ⟨N, fun k hk => ?_⟩
      have hge : N ≤ 2 ^ (idx k + 1) := by
        have h1 : k ≤ idx k := idx_ge_self_of_strict hidx k
        have h2 : k < 2 ^ (k + 1) := by
          have := Nat.lt_two_pow_self (n := k + 1); omega
        have h3 : 2 ^ (k + 1) ≤ 2 ^ (idx k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      have hpow_pos : 0 ≤ (ofRat (2 : Rat)⁻¹) ^ (2 ^ (idx k + 1)) := pow_nonneg r_half_nonneg _
      rw [sub_eq_add_neg _ 0, show -(0 : R) = 0 from (add_zero (-(0 : R))).symm.trans (neg_add_cancel 0),
          add_zero, abs_of_nonneg hpow_pos]
      exact hN (2 ^ (idx k + 1)) hge
  have hlam_tend : Tendsto lam 0 := fun eps heps => by
    obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨N + 1, fun k hk => ?_⟩
    have hk_le : k ≤ idx k := idx_ge_self_of_strict hidx k
    have hpow_ge : N ≤ 2 ^ (idx k) - 1 := by
      have h1 : k < 2 ^ k := Nat.lt_two_pow_self
      have h2 : 2 ^ k ≤ 2 ^ (idx k) := Nat.pow_le_pow_right (by omega) hk_le
      omega
    rw [sub_eq_add_neg _ 0, show -(0 : R) = 0 from (add_zero (-(0 : R))).symm.trans (neg_add_cancel 0),
        add_zero, abs_of_nonneg (le_of_lt (hlam_pos k))]
    exact lt_of_le_of_lt (hlam_ub k) (hN (2 ^ (idx k) - 1) hpow_ge)
  have hd_spec : ∀ k, CantorDim (alpha k) (d k) := fun k =>
    cantorDim_inv_pow2 (2 ^ (idx k + 1)) (Nat.pow_pos (by omega))
  have hsuper : ∀ C : Nat, ∃ K : Nat, ∀ k : Nat, K ≤ k → lam k * ((2 ^ (C * k) : Nat) : R) ≤ 1 := fun C => by
    obtain ⟨K, hK⟩ := exp2_eventually_beats_linear C
    refine ⟨K, fun k hk => ?_⟩
    have hk_le : k ≤ idx k := idx_ge_self_of_strict hidx k
    have h2_le : 2 ^ k ≤ 2 ^ (idx k) := Nat.pow_le_pow_right (by omega) hk_le
    have hC_le : C * k ≤ 2 ^ (idx k) - 1 := by
      have := hK k hk
      omega
    have h1 := mul_le_mul_of_nonneg_right (hlam_ub k) (r_natCast_nonneg (2 ^ (C * k)))
    have hsp : 2 ^ (idx k) - 1 = C * k + (2 ^ (idx k) - 1 - C * k) := by omega
    have hpow_prod : (ofRat (2 : Rat)⁻¹) ^ (2 ^ (idx k) - 1) * ((2 ^ (C * k) : Nat) : R) ≤ 1 := by
      rw [hsp, pow_add, mul_comm ((ofRat (2 : Rat)⁻¹) ^ (C * k)) _, mul_assoc,
          r_natCast_pow, ← r_pow_mul, show ((2 : Nat) : R) = (2 : R) from rfl,
          mul_comm (ofRat (2 : Rat)⁻¹) 2, r_two_mul_half_inv, r_one_pow, mul_one,
          ← r_one_pow (2 ^ (idx k) - 1 - C * k)]
      exact pow_le_pow_left r_half_nonneg (le_of_lt r_half_lt_one) _
    exact le_trans h1 hpow_prod
  have hD0 : 0 ≤ D := hasSum_nonneg (fun k => by
    change 0 ≤ ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))
    rw [r_inv_pow2_eq (idx k + 1)]; exact pow_nonneg r_half_nonneg _) hD
  have hdim_le : dimH_le (CantorSumSet alpha lam) D :=
    upper_bound_superexp alpha lam d D hlam_pos (fun k => (hNull.1 k).1 |> fun h0 =>
      ⟨h0, lt_trans (hNull.1 k).2 r_half_lt_one⟩) hd_spec hD0
      (fun N => finSum_le_hasSum (fun k => by
        change 0 ≤ ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))
        rw [r_inv_pow2_eq (idx k + 1)]; exact pow_nonneg r_half_nonneg _) hD N) hsuper
  have hdim_ge : dimH_ge (CantorSumSet alpha lam) D := by
    intro p q hp hq hpq_lt hz
    have hgap : 0 < D - (p : R) * ofRat (q : Rat)⁻¹ := sub_pos.mpr hpq_lt
    obtain ⟨N_sum, hN_sum⟩ := hD (D - (p : R) * ofRat (q : Rat)⁻¹) hgap
    let K_idx : Nat := max N_sum 1
    have hK_pos : 0 < K_idx := by dsimp [K_idx]; omega
    have hpq_lt_sum : (p : R) * ofRat (q : Rat)⁻¹ < finSum d K_idx := by
      have h1 := hN_sum K_idx (Nat.le_max_left N_sum 1)
      have h2 : D - finSum d K_idx ≤ abs (finSum d K_idx - D) := by
        rw [abs_sub_comm]; exact le_abs_self _
      have hlt_sub : D - finSum d K_idx < D - (p : R) * ofRat (q : Rat)⁻¹ := lt_of_le_of_lt h2 h1
      refine Classical.byContradiction fun hnot => ?_
      have hle := not_lt.mp hnot
      have h3 : D - (p : R) * ofRat (q : Rat)⁻¹ ≤ D - finSum d K_idx := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        exact add_le_add_left (neg_le_neg hle) D
      exact not_lt.mpr h3 hlt_sub
    obtain ⟨hmask_per, hmask_cnt⟩ := countTrue_mask_period K_idx hK_pos idx hidx
    let L : Nat := idx (K_idx - 1) + 1
    let P : Nat := 2 ^ L
    let mask : Nat → Bool := fun m => hasInRange K_idx idx (m + 1)
    let R_true : Nat := finSumNat K_idx (fun k => P / 2 ^ (idx k + 1))
    have hP_pos : 0 < P := Nat.pow_pos (by omega)
    have hP_ge2 : 2 ≤ P := by
      have hL1 : 1 ≤ L := by dsimp [L]; omega
      have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hL1
      exact Nat.le_trans (by decide : 2 ≤ 2 ^ 1) this
    have hR_true_pos : 0 < R_true := by
      dsimp [R_true]
      have hpos0 : 0 < P / 2 ^ (idx 0 + 1) := by
        have hle : idx 0 + 1 ≤ L := by
          dsimp [L]; exact Nat.add_le_add_right (idx_mono_of_strict hidx (Nat.zero_le _)) 1
        have hsp : L = (L - (idx 0 + 1)) + (idx 0 + 1) := (Nat.sub_add_cancel hle).symm
        have hP : P = 2 ^ (L - (idx 0 + 1)) * 2 ^ (idx 0 + 1) := by
          have h1 := congrArg (2 ^ ·) hsp
          change P = 2 ^ (L - (idx 0 + 1) + (idx 0 + 1)) at h1
          rwa [Nat.pow_add] at h1
        have hpow_pos : 0 < 2 ^ (idx 0 + 1) := Nat.pow_pos (by omega : 0 < 2)
        have hq_eq : P / 2 ^ (idx 0 + 1) = 2 ^ (L - (idx 0 + 1)) := by
          rw [hP, Nat.mul_div_cancel _ hpow_pos]
        rw [hq_eq]
        exact Nat.pow_pos (by omega)
      have hmono : P / 2 ^ (idx 0 + 1) ≤ finSumNat K_idx (fun k => P / 2 ^ (idx k + 1)) := by
        have hgen : ∀ K, 1 ≤ K → P / 2 ^ (idx 0 + 1) ≤ finSumNat K (fun k => P / 2 ^ (idx k + 1)) := by
          intro K hK1
          induction K with
          | zero => omega
          | succ m ih =>
            dsimp [finSumNat]
            by_cases hm0 : m = 0
            · subst hm0; dsimp [finSumNat]; omega
            · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)
        exact hgen K_idx hK_pos
      exact Nat.lt_of_lt_of_le hpos0 hmono
    have hsum_P_eq : finSum d K_idx * (P : R) = (R_true : R) := by
      have hgen : ∀ K, K ≤ K_idx →
          finSum d K * (P : R) = ((finSumNat K (fun k => P / 2 ^ (idx k + 1)) : Nat) : R) := by
        intro K hKK
        induction K with
        | zero =>
          rw [finSum_zero, zero_mul]
          rfl
        | succ k ih =>
          have hk_lt : k < K_idx := by omega
          rw [finSum_succ, add_mul, ih (Nat.le_of_lt hk_lt)]
          dsimp [finSumNat]
          rw [r_natCast_add]
          apply congrArg (((finSumNat k (fun k => P / 2 ^ (idx k + 1)) : Nat) : R) + ·)
          have hle : idx k + 1 ≤ L := by
            dsimp [L]; exact Nat.add_le_add_right (idx_mono_of_strict hidx (Nat.le_pred_of_lt hk_lt)) 1
          have hsp : L = (L - (idx k + 1)) + (idx k + 1) := (Nat.sub_add_cancel hle).symm
          have hP : P = 2 ^ (L - (idx k + 1)) * 2 ^ (idx k + 1) := by
            have h1 := congrArg (2 ^ ·) hsp
            change P = 2 ^ (L - (idx k + 1) + (idx k + 1)) at h1
            rwa [Nat.pow_add] at h1
          have hpow_pos : 0 < 2 ^ (idx k + 1) := Nat.pow_pos (by omega : 0 < 2)
          have hq_eq : P / 2 ^ (idx k + 1) = 2 ^ (L - (idx k + 1)) := by
            rw [hP, Nat.mul_div_cancel _ hpow_pos]
          have hdiv : P = (P / 2 ^ (idx k + 1)) * 2 ^ (idx k + 1) := by
            rw [hq_eq, ← hP]
          dsimp [d]
          have hinv : ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat)) * ((2 ^ (idx k + 1) : Nat) : R) = 1 := by
            change ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat)) * ofRat ((2 ^ (idx k + 1) : Nat) : Rat) = ofRat 1
            rw [ofRat_mul, Rat.div_def, Rat.one_mul,
                Rat.inv_mul_cancel _ (fun h => rat_not_le_of_lt (rat_natCast_pos hpow_pos) (by rw [h]; exact Rat.le_refl))]
          conv =>
            lhs; rhs; rw [hdiv, r_natCast_mul]
          rw [mul_comm ((P / 2 ^ (idx k + 1) : Nat) : R) _, ← mul_assoc, hinv, one_mul]
      exact hgen K_idx (Nat.le_refl K_idx)
    have hpP_lt_qR : p * P < q * R_true := by
      have hmul := r_mul_lt_mul_of_pos_right
        (r_mul_lt_mul_of_pos_right hpq_lt_sum (r_natCast_pos hP_pos)) (r_natCast_pos hq)
      have hinvq : ofRat (q : Rat)⁻¹ * (q : R) = 1 := by
        change ofRat (q : Rat)⁻¹ * ofRat (q : Rat) = ofRat 1
        rw [ofRat_mul, Rat.inv_mul_cancel _ (fun h =>
          rat_not_le_of_lt (rat_natCast_pos hq) (by rw [h]; exact Rat.le_refl))]
      have hLHS : (p : R) * ofRat (q : Rat)⁻¹ * (P : R) * (q : R) = ((p * P : Nat) : R) := by
        have hre : (p : R) * ofRat (q : Rat)⁻¹ * (P : R) * (q : R) =
            ((p : R) * (P : R)) * (ofRat (q : Rat)⁻¹ * (q : R)) := by ac_rfl
        rw [hre, hinvq, mul_one, r_natCast_mul]
      have hRHS : finSum d K_idx * (P : R) * (q : R) = ((q * R_true : Nat) : R) := by
        rw [hsum_P_eq, mul_comm (R_true : R) (q : R), r_natCast_mul]
      rw [hLHS, hRHS] at hmul
      exact Classical.byContradiction fun hnot =>
        not_le.mpr hmul (ofRat_le.mpr (rat_natCast_le_natCast (Nat.le_of_not_lt hnot)))
    let maskedBit (s : Nat → Bool) (m : Nat) : Bool :=
      if mask m then s (countTrue mask m) else false
    let binTerm (s : Nat → Bool) (m : Nat) : R :=
      boolToR (maskedBit s m) * (ofRat (2 : Rat)⁻¹) ^ (m + 1)
    have hbin_exists : ∀ s : Nat → Bool,
        ∃ y : R, HasSum (binTerm s) y ∧ 0 ≤ y ∧ y ≤ 1 := fun s => by
      have hnonneg : ∀ m, 0 ≤ binTerm s m := fun m =>
        mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
      have hle_g : ∀ m, binTerm s m ≤ (ofRat (2 : Rat)⁻¹) ^ (m + 1) := fun m => by
        dsimp [binTerm]
        have h1 := mul_le_mul_of_nonneg_right (boolToR_le_one (maskedBit s m)) (pow_nonneg r_half_nonneg (m + 1))
        rwa [one_mul] at h1
      have hg_bound : ∀ n, finSum (fun m => (ofRat (2 : Rat)⁻¹) ^ (m + 1)) n ≤ 1 := fun n => by
        have hgeom : HasSum (fun m => (ofRat (2 : Rat)⁻¹) ^ (m + 1)) 1 := by
          have heq : (fun m => (ofRat (2 : Rat)⁻¹) ^ (m + 1)) =
              (fun m => (1 : R) * (1 - ofRat (2 : Rat)⁻¹) * (ofRat (2 : Rat)⁻¹) ^ m) := by
            funext m
            have h12 : 1 - ofRat (2 : Rat)⁻¹ = ofRat (2 : Rat)⁻¹ := by
              have hsum : ofRat (2 : Rat)⁻¹ + ofRat (2 : Rat)⁻¹ = (1 : R) := by
                rw [← one_mul (ofRat (2 : Rat)⁻¹), ← add_mul]
                change ((1 : R) + 1) * ofRat (2 : Rat)⁻¹ = 1
                rw [show (1 : R) + 1 = (2 : R) from by
                    change ofRat 1 + ofRat 1 = ofRat 2; rw [ofRat_add, rat_one_add_one],
                  r_two_mul_half_inv]
              conv => lhs; lhs; rw [← hsum]
              rw [sub_eq_add_neg, add_assoc, add_neg_cancel, add_zero]
            rw [one_mul, h12, pow_succ, mul_comm (ofRat (2 : Rat)⁻¹) _]
          rw [heq]
          exact geom_hasSum r_half_nonneg r_half_lt_one
        exact finSum_le_hasSum (fun m => pow_nonneg r_half_nonneg _) hgeom n
      obtain ⟨y, hy, hy1, _⟩ := hasSum_of_le_nonneg hnonneg hle_g hg_bound
      exact ⟨y, hy, hasSum_nonneg hnonneg hy, hy1⟩
    let φ : (Nat → Bool) → R := fun s => Classical.choose (hbin_exists s)
    have hφ_sum : ∀ s, HasSum (binTerm s) (φ s) := fun s => (Classical.choose_spec (hbin_exists s)).1
    have hφ_tail : ∀ s K, 0 ≤ φ s - finSum (binTerm s) K ∧
        φ s - finSum (binTerm s) K ≤ (ofRat (2 : Rat)⁻¹) ^ K := fun s K => by
      have hnonneg : ∀ m, 0 ≤ binTerm s m := fun m =>
        mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
      have hshift : HasSum (fun j => binTerm s (K + j)) (φ s - finSum (binTerm s) K) :=
        hasSum_shift (hφ_sum s) K
      constructor
      · exact hasSum_nonneg (fun j => hnonneg (K + j)) hshift
      · have htop : HasSum (fun j => ofRat ((1 : Rat) / ((2 ^ (K + 1 + j) : Nat) : Rat)))
            (ofRat ((1 : Rat) / ((2 ^ K : Nat) : Rat))) := hasSum_inv_pow2 K
        have hle_j : ∀ j, binTerm s (K + j) ≤ ofRat ((1 : Rat) / ((2 ^ (K + 1 + j) : Nat) : Rat)) := fun j => by
          dsimp [binTerm]
          rw [r_inv_pow2_eq (K + 1 + j), show K + 1 + j = K + j + 1 by omega]
          have h1 := mul_le_mul_of_nonneg_right (boolToR_le_one (maskedBit s (K + j)))
            (pow_nonneg r_half_nonneg (K + j + 1))
          rwa [one_mul] at h1
        have hle_sum := hasSum_le hle_j hshift htop
        rwa [r_inv_pow2_eq K] at hle_sum
    have hcont : ∀ eps : R, 0 < eps → ∃ M : Nat, ∀ s t : Nat → Bool,
        (∀ i, i < M → s i = t i) → abs (φ s - φ t) < eps := fun eps heps => by
      obtain ⟨K, hK⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
      refine ⟨countTrue mask K, fun s t hst => ?_⟩
      have hfin_eq : finSum (binTerm s) K = finSum (binTerm t) K :=
        finSum_eq_of_lt (fun m hm => by
          dsimp [binTerm, maskedBit]
          cases hm_mask : mask m
          · rfl
          · have hcnt_lt : countTrue mask m < countTrue mask K :=
              countTrue_strict_mono_at_true mask hm hm_mask
            rw [hst (countTrue mask m) hcnt_lt])
      have hs0 := (hφ_tail s K).1
      have hs1 := (hφ_tail s K).2
      have ht0 := (hφ_tail t K).1
      have ht1 := (hφ_tail t K).2
      have hdiff_eq : φ s - φ t = (φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K) := by
        rw [hfin_eq]
        rw [sub_eq_add_neg (φ s) (φ t), sub_eq_add_neg (φ s - finSum (binTerm t) K) (φ t - finSum (binTerm t) K),
            sub_eq_add_neg (φ s) (finSum (binTerm t) K), sub_eq_add_neg (φ t) (finSum (binTerm t) K)]
        have hneg : -(φ t + -(finSum (binTerm t) K)) = -(φ t) + finSum (binTerm t) K := by
          have hs : (φ t + -(finSum (binTerm t) K)) + (-(φ t) + finSum (binTerm t) K) = 0 := by
            rw [add_assoc, ← add_assoc (-(finSum (binTerm t) K)) _ _,
                add_comm (-(finSum (binTerm t) K)) (-(φ t)),
                add_assoc (-(φ t)) _ _, neg_add_cancel, add_zero, add_neg_cancel]
          have h3 := congrArg (-(φ t + -(finSum (binTerm t) K)) + ·) hs
          rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
          exact h3.symm
        rw [hneg]
        have hre : (φ s + -(finSum (binTerm t) K)) + (-(φ t) + finSum (binTerm t) K) =
            (φ s + -(φ t)) + (-(finSum (binTerm t) K) + finSum (binTerm t) K) := by ac_rfl
        rw [hre, neg_add_cancel, add_zero]
      rw [hdiff_eq]
      have h0neg : -(0 : R) = 0 := (add_zero (-(0 : R))).symm.trans (neg_add_cancel 0)
      have hle1 : (φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K) ≤ (ofRat (2 : Rat)⁻¹) ^ K := by
        rw [sub_eq_add_neg]
        have hneg : -(φ t - finSum (binTerm t) K) ≤ 0 := by
          have := neg_le_neg ht0; rwa [h0neg] at this
        have := add_le_add hs1 hneg
        rwa [add_zero] at this
      have hle2 : -((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K)) ≤ (ofRat (2 : Rat)⁻¹) ^ K := by
        have hneg_eq : -((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K)) =
            (φ t - finSum (binTerm t) K) - (φ s - finSum (binTerm s) K) := by
          rw [sub_eq_add_neg, sub_eq_add_neg]
          have hs : (φ s - finSum (binTerm s) K) + (-(φ t - finSum (binTerm t) K)) +
              ((φ t - finSum (binTerm t) K) + -(φ s - finSum (binTerm s) K)) = 0 := by
            have hre : (φ s - finSum (binTerm s) K) + (-(φ t - finSum (binTerm t) K)) +
                ((φ t - finSum (binTerm t) K) + -(φ s - finSum (binTerm s) K)) =
                ((φ s - finSum (binTerm s) K) + -(φ s - finSum (binTerm s) K)) +
                  (-(φ t - finSum (binTerm t) K) + (φ t - finSum (binTerm t) K)) := by ac_rfl
            rw [hre, add_neg_cancel, neg_add_cancel, add_zero]
          have h3 := congrArg (-((φ s - finSum (binTerm s) K) + -(φ t - finSum (binTerm t) K)) + ·) hs
          rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
          exact h3.symm
        rw [hneg_eq, sub_eq_add_neg]
        have hneg : -(φ s - finSum (binTerm s) K) ≤ 0 := by
          have := neg_le_neg hs0; rwa [h0neg] at this
        have := add_le_add ht1 hneg
        rwa [add_zero] at this
      have habs_le : abs ((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K)) ≤ (ofRat (2 : Rat)⁻¹) ^ K :=
        abs_le_iff.mpr ⟨by
          have := neg_le_neg hle2
          have hnn : - -((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K)) =
              (φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K) := by
            have h1 := neg_add_cancel (-((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K)))
            have h3 := congrArg (· + ((φ s - finSum (binTerm s) K) - (φ t - finSum (binTerm t) K))) h1
            rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h3
            exact h3
          rwa [hnn] at this, hle1⟩
      exact lt_of_le_of_lt habs_le (hK K (Nat.le_refl K))
    have hmem : ∀ s, CantorSumSet alpha lam (φ s) := fun s => by
      let m_of (k n : Nat) : Nat := 2 ^ (idx k) * (2 * n + 1) - 1
      have hm_of_add1 : ∀ k n, m_of k n + 1 = 2 ^ (idx k) * (2 * n + 1) := fun k n => by
        dsimp [m_of]
        have h1 : 1 ≤ 2 ^ (idx k) * (2 * n + 1) := Nat.mul_pos (hE_pos k) (by omega)
        omega
      have hm_of_inj : ∀ k1 n1 k2 n2, m_of k1 n1 = m_of k2 n2 → k1 = k2 ∧ n1 = n2 := fun k1 n1 k2 n2 heq => by
        have h1 : m_of k1 n1 + 1 = m_of k2 n2 + 1 := by omega
        rw [hm_of_add1, hm_of_add1] at h1
        obtain ⟨hidx_eq, hn_eq⟩ := nat_two_adic_unique h1
        have hk_eq : k1 = k2 := Classical.byContradiction fun hne => by
          by_cases hlt : k1 < k2
          · have := hidx k1 k2 hlt; omega
          · have := hidx k2 k1 (by omega); omega
        exact ⟨hk_eq, hn_eq⟩
      have hmask_m_of : ∀ k n, k < K_idx → mask (m_of k n) = true := fun k n hk => by
        dsimp [mask]
        rw [hasInRange_iff]
        refine ⟨k, hk, ?_⟩
        rw [hm_of_add1, mod_eq_pow2_iff]
        exact ⟨n, rfl⟩
      let eps_k (k n : Nat) : Bool := s (countTrue mask (m_of k n))
      have hterm_eq : ∀ k n, k < K_idx →
          CantorTerm (lam k) (alpha k) (eps_k k) n = binTerm s (m_of k n) := fun k n hk => by
        dsimp [CantorTerm, binTerm, maskedBit]
        rw [hmask_m_of k n hk]
        simp only [ite_true]
        have hpow_eq : lam k * (1 - alpha k) * boolToR (eps_k k n) * (alpha k) ^ n =
            boolToR (eps_k k n) * (ofRat (2 : Rat)⁻¹) ^ (m_of k n + 1) := by
          rw [mul_comm (lam k * (1 - alpha k)) (boolToR (eps_k k n)),
              mul_assoc (boolToR (eps_k k n)) (lam k * (1 - alpha k)) ((alpha k) ^ n)]
          apply congrArg (boolToR (eps_k k n) * ·)
          rw [hlam_1sub k]
          dsimp [alpha]
          rw [← pow_mul, ← pow_add, hm_of_add1]
          have h2E : 2 ^ (idx k + 1) = 2 ^ (idx k) * 2 := by rw [Nat.pow_succ]
          rw [h2E, show 2 ^ (idx k) + 2 ^ (idx k) * 2 * n = 2 ^ (idx k) * (2 * n + 1) by
            rw [Nat.mul_assoc, Nat.mul_add, Nat.mul_one, Nat.add_comm]]
        exact hpow_eq
      have hkx_exists : ∀ k : Nat, ∃ xk : R,
          HasSum (CantorTerm (lam k) (alpha k) (eps_k k)) xk ∧ 0 ≤ xk ∧ xk ≤ lam k := fun k => by
        have hnonneg : ∀ n, 0 ≤ CantorTerm (lam k) (alpha k) (eps_k k) n := fun n =>
          mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hlam_pos k))
            (sub_nonneg.mpr (le_of_lt (lt_trans (hNull.1 k).2 r_half_lt_one))))
            (boolToR_nonneg _)) (pow_nonneg (le_of_lt (hNull.1 k).1) n)
        have hle_g : ∀ n, CantorTerm (lam k) (alpha k) (eps_k k) n ≤
            lam k * (1 - alpha k) * (alpha k) ^ n := fun n => by
          dsimp [CantorTerm]
          have h1 : 0 ≤ lam k * (1 - alpha k) :=
            mul_nonneg (le_of_lt (hlam_pos k)) (sub_nonneg.mpr (le_of_lt (lt_trans (hNull.1 k).2 r_half_lt_one)))
          have h2 := mul_le_mul_of_nonneg_left (boolToR_le_one (eps_k k n)) h1
          rw [mul_one] at h2
          exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (le_of_lt (hNull.1 k).1) n)
        have htop : HasSum (fun n => lam k * (1 - alpha k) * (alpha k) ^ n) (lam k) :=
          geom_hasSum (le_of_lt (hNull.1 k).1) (lt_trans (hNull.1 k).2 r_half_lt_one)
        have hg_b : ∀ n, finSum (fun n => lam k * (1 - alpha k) * (alpha k) ^ n) n ≤ lam k :=
          fun n => finSum_le_hasSum (fun n =>
            mul_nonneg (mul_nonneg (le_of_lt (hlam_pos k))
              (sub_nonneg.mpr (le_of_lt (lt_trans (hNull.1 k).2 r_half_lt_one))))
              (pow_nonneg (le_of_lt (hNull.1 k).1) n)) htop n
        obtain ⟨xk, hxk, hle, _⟩ := hasSum_of_le_nonneg hnonneg hle_g hg_b
        exact ⟨xk, hxk, hasSum_nonneg hnonneg hxk, hle⟩
      let x_seq : Nat → R := fun k => if k < K_idx then Classical.choose (hkx_exists k) else 0
      have hx_mem : ∀ k, CantorSet (lam k) (alpha k) (x_seq k) := fun k => by
        dsimp [x_seq]
        by_cases hk : k < K_idx
        · split
          · exact ⟨eps_k k, (Classical.choose_spec (hkx_exists k)).1⟩
          · next h => exact False.elim (h hk)
        · split
          · next h => exact False.elim (hk h)
          · exact zero_mem_CantorSet (lam k) (alpha k)
      have hx_sum : HasSum x_seq (finSum x_seq K_idx) :=
        hasSum_eq_of_zero_tail K_idx (fun k hk => by
          dsimp [x_seq]
          split
          · next h => exact False.elim (by omega)
          · rfl)
      have hterm_sum_eq : ∀ K T M : Nat, K ≤ K_idx → (∀ k n, k < K → n < T → m_of k n < M) →
          finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) T) K =
          finSum (fun m => if ∃ k, k < K ∧ ∃ n, n < T ∧ m_of k n = m then binTerm s m else 0) M :=
        fun K T M hKK hbound_m => by
        induction K with
        | zero =>
          rw [finSum_zero]
          symm
          exact finSum_eq_zero_of_lt M _ (fun m _ => by
            have hne : ¬ (∃ k, k < 0 ∧ ∃ n, n < T ∧ m_of k n = m) := by
              rintro ⟨k, hk, _⟩; exact Nat.not_lt_zero k hk
            split
            · next h => exact False.elim (hne h)
            · rfl)
        | succ k ih =>
          rw [finSum_succ, ih (Nat.le_of_lt hKK) (fun j n hj hn => hbound_m j n (Nat.lt_succ_of_lt hj) hn)]
          have hdisj : ∀ m, m < M → ¬ ((∃ j, j < k ∧ ∃ n, n < T ∧ m_of j n = m) ∧
              (∃ n, n < T ∧ m_of k n = m)) := by
            rintro m _ ⟨⟨j, hj, nj, _, h1⟩, ⟨nk, _, h2⟩⟩
            obtain ⟨hjk, _⟩ := hm_of_inj j nj k nk (h1.trans h2.symm)
            omega
          have hor_eq : (fun m => if (∃ j, j < k + 1 ∧ ∃ n, n < T ∧ m_of j n = m) then binTerm s m else 0) =
              (fun m => if (∃ j, j < k ∧ ∃ n, n < T ∧ m_of j n = m) ∨
                  (∃ n, n < T ∧ m_of k n = m) then binTerm s m else 0) := by
            funext m
            have hiff : (∃ j, j < k + 1 ∧ ∃ n, n < T ∧ m_of j n = m) ↔
                (∃ j, j < k ∧ ∃ n, n < T ∧ m_of j n = m) ∨ (∃ n, n < T ∧ m_of k n = m) := by
              constructor
              · rintro ⟨j, hj, hn⟩
                by_cases hjk : j < k
                · exact Or.inl ⟨j, hjk, hn⟩
                · have hjeq : j = k := by omega
                  subst hjeq; exact Or.inr hn
              · rintro (⟨j, hj, hn⟩ | hn)
                · exact ⟨j, Nat.lt_succ_of_lt hj, hn⟩
                · exact ⟨k, Nat.lt_succ_self k, hn⟩
            split <;> split
            · rfl
            · next hL hR => exact False.elim (hR (hiff.mp hL))
            · next hL hR => exact False.elim (hL (hiff.mpr hR))
            · rfl
          rw [hor_eq, finSum_if_or_disjoint M _ _ _ hdisj]
          apply congrArg (finSum _ M + ·)
          clear ih hor_eq hdisj
          induction T with
          | zero =>
            rw [finSum_zero]
            symm
            exact finSum_eq_zero_of_lt M _ (fun m _ => by
              have hne : ¬ (∃ n, n < 0 ∧ m_of k n = m) := by rintro ⟨n, hn, _⟩; exact Nat.not_lt_zero n hn
              split
              · next h => exact False.elim (hne h)
              · rfl)
          | succ t iht =>
            rw [finSum_succ, iht (fun j n hj hn => hbound_m j n hj (Nat.lt_succ_of_lt hn))]
            have hdisj_t : ∀ m, m < M → ¬ ((∃ n, n < t ∧ m_of k n = m) ∧ m_of k t = m) := by
              rintro m _ ⟨⟨n, hn, h1⟩, h2⟩
              obtain ⟨_, hnt⟩ := hm_of_inj k n k t (h1.trans h2.symm)
              omega
            have hor_t : (fun m => if (∃ n, n < t + 1 ∧ m_of k n = m) then binTerm s m else 0) =
                (fun m => if (∃ n, n < t ∧ m_of k n = m) ∨ m_of k t = m then binTerm s m else 0) := by
              funext m
              have hiff : (∃ n, n < t + 1 ∧ m_of k n = m) ↔ (∃ n, n < t ∧ m_of k n = m) ∨ m_of k t = m := by
                constructor
                · rintro ⟨n, hn, hm⟩
                  by_cases hnt : n < t
                  · exact Or.inl ⟨n, hnt, hm⟩
                  · have hneq : n = t := by omega
                    subst hneq; exact Or.inr hm
                · rintro (⟨n, hn, hm⟩ | hm)
                  · exact ⟨n, Nat.lt_succ_of_lt hn, hm⟩
                  · exact ⟨t, Nat.lt_succ_self t, hm⟩
              split <;> split
              · rfl
              · next hL hR => exact False.elim (hR (hiff.mp hL))
              · next hL hR => exact False.elim (hL (hiff.mpr hR))
              · rfl
            have hm_lt : m_of k t < M := hbound_m k t (Nat.lt_succ_self k) (Nat.lt_succ_self t)
            have hpt : finSum (fun m => if m_of k t = m then binTerm s m else 0) M = binTerm s (m_of k t) := by
              have heq_p : (fun m => if m_of k t = m then binTerm s m else 0) =
                  (fun m => if m = m_of k t then binTerm s m else 0) := by
                funext m; simp only [eq_comm]
              rw [heq_p]
              exact finSum_if_eq_point M (m_of k t) hm_lt (binTerm s)
            rw [hor_t, finSum_if_or_disjoint M _ _ _ hdisj_t, hpt, hterm_eq k t (by omega)]
      have hbound_nat : ∀ k n T, k < K_idx → n < T → m_of k n < P * (2 * T + 1) := fun k n T hk hn => by
        have hle1 : 2 ^ (idx k) ≤ P := by
          have : idx k ≤ L := by dsimp [L]; have := idx_mono_of_strict hidx (by omega : k ≤ K_idx - 1); omega
          exact Nat.pow_le_pow_right (by omega) this
        have hle2 : 2 * n + 1 ≤ 2 * T + 1 := by omega
        have hprod : 2 ^ (idx k) * (2 * n + 1) ≤ P * (2 * T + 1) := Nat.mul_le_mul hle1 hle2
        have hm1 := hm_of_add1 k n
        omega
      have hbin_le_sum : ∀ N, finSum (binTerm s) N ≤ finSum x_seq K_idx := fun N => by
        let M := max N (P * (2 * N + 1))
        have hNM : N ≤ M := Nat.le_max_left _ _
        have h_le_M : finSum (binTerm s) N ≤
            finSum (fun m => if ∃ k, k < K_idx ∧ ∃ n, n < N ∧ m_of k n = m then binTerm s m else 0) M := by
          have h1 : finSum (binTerm s) N ≤ finSum (fun m => if ∃ k, k < K_idx ∧ ∃ n, n < N ∧ m_of k n = m then binTerm s m else 0) N := by
            apply finSum_le_finSum_lt N
            intro m hm
            dsimp [binTerm, maskedBit]
            cases hm_mask : mask m
            · change (0 : R) * (ofRat (2 : Rat)⁻¹) ^ (m + 1) ≤ _
              rw [zero_mul]
              split
              · exact mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
              · exact le_refl 0
            · have hm_in := hm_mask
              dsimp [mask] at hm_in
              rw [hasInRange_iff] at hm_in
              obtain ⟨k, hk, hmod⟩ := hm_in
              rw [mod_eq_pow2_iff] at hmod
              obtain ⟨n, hn_eq⟩ := hmod
              have hn_lt : n < N := by
                have hposE := hE_pos k
                have hle : 2 * n + 1 ≤ 2 ^ (idx k) * (2 * n + 1) := Nat.le_mul_of_pos_left _ hposE
                omega
              have hm_of_eq : m_of k n = m := by dsimp [m_of]; omega
              have hP : ∃ k, k < K_idx ∧ ∃ n, n < N ∧ m_of k n = m := ⟨k, hk, n, hn_lt, hm_of_eq⟩
              dsimp
              split
              · exact le_refl _
              · next h => exact False.elim (h hP)
          have h2 : finSum (fun m => if ∃ k, k < K_idx ∧ ∃ n, n < N ∧ m_of k n = m then binTerm s m else 0) N ≤
              finSum (fun m => if ∃ k, k < K_idx ∧ ∃ n, n < N ∧ m_of k n = m then binTerm s m else 0) M :=
            finSum_mono (fun m => by
              split
              · exact mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
              · exact le_refl 0) hNM
          exact le_trans h1 h2
        have h_eq_KT := hterm_sum_eq K_idx N M (Nat.le_refl K_idx)
          (fun k n hk hn => Nat.lt_of_lt_of_le (hbound_nat k n N hk hn) (Nat.le_max_right N (P * (2 * N + 1))))
        have hKT_le_x : finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) N) K_idx ≤
            finSum x_seq K_idx := by
          apply finSum_le_finSum_lt K_idx
          intro k hk
          dsimp [x_seq]
          split
          · have hnonneg_k : ∀ n, 0 ≤ CantorTerm (lam k) (alpha k) (eps_k k) n := fun n =>
              mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt (hlam_pos k))
                (sub_nonneg.mpr (le_of_lt (lt_trans (hNull.1 k).2 r_half_lt_one))))
                (boolToR_nonneg _)) (pow_nonneg (le_of_lt (hNull.1 k).1) n)
            exact finSum_le_hasSum hnonneg_k (Classical.choose_spec (hkx_exists k)).1 N
          · next h => exact False.elim (h hk)
        exact le_trans h_le_M (by rw [← h_eq_KT]; exact hKT_le_x)
      have hhasSum_bin_x : HasSum (binTerm s) (finSum x_seq K_idx) := by
        intro eps heps
        have hsum_K : HasSum (fun n => finSum (fun k => CantorTerm (lam k) (alpha k) (eps_k k) n) K_idx)
            (finSum x_seq K_idx) := by
          have hgen : ∀ K, K ≤ K_idx →
              HasSum (fun n => finSum (fun k => CantorTerm (lam k) (alpha k) (eps_k k) n) K)
                (finSum x_seq K) := by
            intro K hKK
            induction K with
            | zero =>
              have h0f : (fun n => finSum (fun k => CantorTerm (lam k) (alpha k) (eps_k k) n) 0) =
                  (fun _ => 0) := by funext n; rw [finSum_zero]
              rw [finSum_zero, h0f]
              exact zero_hasSum
            | succ k ih =>
              have hk_lt : k < K_idx := by omega
              have hsucc : (fun n => finSum (fun j => CantorTerm (lam j) (alpha j) (eps_k j) n) (k + 1)) =
                  (fun n => finSum (fun j => CantorTerm (lam j) (alpha j) (eps_k j) n) k +
                    CantorTerm (lam k) (alpha k) (eps_k k) n) := by
                funext n; rw [finSum_succ]
              rw [finSum_succ, hsucc]
              have hxk : x_seq k = Classical.choose (hkx_exists k) := by
                dsimp [x_seq]
                split
                · rfl
                · next h => exact False.elim (h hk_lt)
              rw [hxk]
              exact hasSum_add (ih (Nat.le_of_lt hk_lt)) (Classical.choose_spec (hkx_exists k)).1
          exact hgen K_idx (Nat.le_refl K_idx)
        obtain ⟨T, hT⟩ := hsum_K eps heps
        have hswap : ∀ M_n, finSum (fun n => finSum (fun k => CantorTerm (lam k) (alpha k) (eps_k k) n) K_idx) M_n =
            finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) M_n) K_idx := by
          intro M_n
          induction M_n with
          | zero =>
            rw [finSum_zero]
            symm
            exact finSum_eq_zero_of_lt K_idx _ (fun k _ => finSum_zero _)
          | succ m ihm =>
            rw [finSum_succ, ihm]
            have hadd_f : finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) (m + 1)) K_idx =
                finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) m +
                  CantorTerm (lam k) (alpha k) (eps_k k) m) K_idx :=
              finSum_eq_of_lt (fun k _ => finSum_succ _ m)
            rw [hadd_f, finSum_add]
        let M0 := P * (2 * T + 1)
        have hT_dist := hT T (Nat.le_refl T)
        rw [hswap T] at hT_dist
        have hx_sub_lt : finSum x_seq K_idx - eps < finSum (binTerm s) M0 := by
          have h1 : finSum x_seq K_idx - finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) T) K_idx ≤
              abs (finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) T) K_idx - finSum x_seq K_idx) := by
            rw [abs_sub_comm]; exact le_abs_self _
          have h2 : finSum x_seq K_idx - eps <
              finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) T) K_idx := by
            have hlt := lt_of_le_of_lt h1 hT_dist
            refine Classical.byContradiction fun hnot => ?_
            have hle := not_lt.mp hnot
            have h3 : eps ≤ finSum x_seq K_idx - finSum (fun k => finSum (CantorTerm (lam k) (alpha k) (eps_k k)) T) K_idx := by
              have hadd := add_le_add_left (neg_le_neg hle) (finSum x_seq K_idx)
              have hL : finSum x_seq K_idx + -(finSum x_seq K_idx - eps) = eps := by
                rw [sub_eq_add_neg (finSum x_seq K_idx) eps]
                have hn : -(finSum x_seq K_idx + -eps) = -(finSum x_seq K_idx) + eps := by
                  have hs : (finSum x_seq K_idx + -eps) + (-(finSum x_seq K_idx) + eps) = 0 := by
                    have hre2 : (finSum x_seq K_idx + -eps) + (-(finSum x_seq K_idx) + eps) =
                        (finSum x_seq K_idx + -(finSum x_seq K_idx)) + (-eps + eps) := by ac_rfl
                    rw [hre2, add_neg_cancel, neg_add_cancel, add_zero]
                  have h4 := congrArg (-(finSum x_seq K_idx + -eps) + ·) hs
                  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h4
                  exact h4.symm
                rw [hn, ← add_assoc, add_neg_cancel, zero_add]
              rw [hL, ← sub_eq_add_neg] at hadd
              exact hadd
            exact not_le.mpr hlt h3
          have heq_M0 := hterm_sum_eq K_idx T M0 (Nat.le_refl K_idx)
            (fun k n hk hn => hbound_nat k n T hk hn)
          have hM0_le : finSum (fun m => if ∃ k, k < K_idx ∧ ∃ n, n < T ∧ m_of k n = m then binTerm s m else 0) M0 ≤
              finSum (binTerm s) M0 := by
            apply finSum_le_finSum_lt M0
            intro m _
            split
            · exact le_refl _
            · exact mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
          rw [heq_M0] at h2
          exact lt_of_lt_of_le h2 hM0_le
        refine ⟨M0, fun n hn => ?_⟩
        have hnonneg_b : ∀ m, 0 ≤ binTerm s m := fun m =>
          mul_nonneg (boolToR_nonneg _) (pow_nonneg r_half_nonneg _)
        have hmono_n : finSum (binTerm s) M0 ≤ finSum (binTerm s) n := finSum_mono hnonneg_b hn
        have hlo : finSum x_seq K_idx - eps < finSum (binTerm s) n := lt_of_lt_of_le hx_sub_lt hmono_n
        have hhi : finSum (binTerm s) n ≤ finSum x_seq K_idx := hbin_le_sum n
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hhi)]
        have h1 := add_lt_add_right hlo (eps - finSum (binTerm s) n)
        have hL : finSum x_seq K_idx - eps + (eps - finSum (binTerm s) n) =
            finSum x_seq K_idx - finSum (binTerm s) n := by
          rw [sub_eq_add_neg (finSum x_seq K_idx) eps, sub_eq_add_neg eps (finSum (binTerm s) n),
              sub_eq_add_neg (finSum x_seq K_idx) (finSum (binTerm s) n)]
          have hre : finSum x_seq K_idx + -eps + (eps + -(finSum (binTerm s) n)) =
              finSum x_seq K_idx + (-eps + eps) + -(finSum (binTerm s) n) := by ac_rfl
          rw [hre, neg_add_cancel, add_zero]
        have hR : finSum (binTerm s) n + (eps - finSum (binTerm s) n) = eps := by
          rw [sub_eq_add_neg, add_comm eps _, ← add_assoc, add_neg_cancel, zero_add]
        rwa [hL, hR] at h1
      have hφ_eq := hasSum_unique (hφ_sum s) hhasSum_bin_x
      refine ⟨x_seq, hx_mem, ?_⟩
      rwa [hφ_eq]
    -- Now obtain finite open cover and apply binCount_cover_lower
    let K0 : Nat := P * (p * (P + 1) + 2 * q) + 1
    let delta : R := (ofRat (2 : Rat)⁻¹) ^ (K0 + 1)
    have hdelta_pos : 0 < delta := pow_pos r_half_pos _
    obtain ⟨N, a', b', v, hlen, hcov, hvpq, hsum_v⟩ :=
      HausdorffZero_to_finite_open_cover hp hq hz φ hcont hmem
        r_half_pos hdelta_pos hdelta_pos
    have hlen_delta : ∀ n, n < N → b' n - a' n ≤ (ofRat (2 : Rat)⁻¹) ^ K0 := fun n hn => by
      have h1 := (hlen n hn).2
      have h2 : delta + delta = (ofRat (2 : Rat)⁻¹) ^ K0 := by
        dsimp [delta]
        rw [pow_succ, ← one_mul ((ofRat (2 : Rat)⁻¹) ^ K0 * ofRat (2 : Rat)⁻¹), ← add_mul,
            show (1 : R) + 1 = (2 : R) from by
              change ofRat 1 + ofRat 1 = ofRat 2; rw [ofRat_add, rat_one_add_one]]
        have h11 : (2 : R) * ((ofRat (2 : Rat)⁻¹) ^ K0 * ofRat (2 : Rat)⁻¹) =
            (ofRat (2 : Rat)⁻¹) ^ K0 * ((2 : R) * ofRat (2 : Rat)⁻¹) := by ac_rfl
        rw [h11, r_two_mul_half_inv, mul_one]
      rwa [h2] at h1
    have hKn_exists : ∀ n, n < N → ∃ K_n : Nat, K0 ≤ K_n ∧
        (ofRat (2 : Rat)⁻¹) ^ (K_n + 1) < b' n - a' n ∧
        b' n - a' n ≤ (ofRat (2 : Rat)⁻¹) ^ K_n := fun n hn => by
      have hpos : 0 < b' n - a' n := sub_pos.mpr (hlen n hn).1
      obtain ⟨J, hJ⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one (b' n - a' n) hpos
      let Ppow : Nat → Prop := fun j => (ofRat (2 : Rat)⁻¹) ^ j < b' n - a' n
      obtain ⟨hPmin, hmin⟩ := minNatBelow_spec Ppow J ⟨J, Nat.le_refl J, hJ J (Nat.le_refl J)⟩
      let j := minNatBelow Ppow J
      have hj_gt : K0 < j := Classical.byContradiction fun hnot => by
        have hj_le : j ≤ K0 := Nat.le_of_not_lt hnot
        have hanti := r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hj_le
        have hnot_lt : b' n - a' n ≤ (ofRat (2 : Rat)⁻¹) ^ j := le_trans (hlen_delta n hn) hanti
        exact not_le.mpr hPmin hnot_lt
      refine ⟨j - 1, by omega, ?_, ?_⟩
      · rw [show j - 1 + 1 = j by omega]; exact hPmin
      · exact not_lt.mp (hmin (j - 1) (by omega))
    let K_n (n : Nat) : Nat := if hn : n < N then Classical.choose (hKn_exists n hn) else K0
    have hKn_spec : ∀ n, (hn : n < N) → K0 ≤ K_n n ∧
        (ofRat (2 : Rat)⁻¹) ^ (K_n n + 1) < b' n - a' n ∧
        b' n - a' n ≤ (ofRat (2 : Rat)⁻¹) ^ (K_n n) := fun n hn => by
      dsimp [K_n]; split
      · exact Classical.choose_spec (hKn_exists n hn)
      · next h => exact False.elim (h hn)
    let k_n (n : Nat) : Nat := countTrue mask (K_n n - 1) - 2
    have hK0_ge_2P1 : 2 * P + 1 ≤ K0 := by
      dsimp [K0]
      have h1 : 2 ≤ p * (P + 1) + 2 * q := by omega
      have h2 : P * 2 ≤ P * (p * (P + 1) + 2 * q) := Nat.mul_le_mul_left P h1
      omega
    have hk_ineq : ∀ n, n < N → p * (K_n n + 1) ≤ q * k_n n ∧
        2 ≤ countTrue mask (K_n n - 1) := fun n hn => by
      have hKn_ge : K0 ≤ K_n n := (hKn_spec n hn).1
      let K' := K_n n - 1
      let B := K' / P
      have hB_ge : p * (P + 1) + 2 * q ≤ B := by
        have hK'_ge : P * (p * (P + 1) + 2 * q) ≤ K' := by dsimp [K']; dsimp [K0] at hKn_ge; omega
        have hdiv := Nat.div_le_div_right hK'_ge (c := P)
        rwa [Nat.mul_div_cancel_left _ hP_pos] at hdiv
      have hBP_le : B * P ≤ K' := Nat.div_mul_le_self K' P
      have hK'_lt : K' < (B + 1) * P := by
        have hdiv := Nat.div_add_mod K' P
        have hmod := Nat.mod_lt K' hP_pos
        have hmul_c : P * (K' / P) = B * P := Nat.mul_comm P B
        rw [hmul_c] at hdiv
        rw [Nat.succ_mul]
        omega
      have hcnt_ge : B * R_true ≤ countTrue mask K' := by
        dsimp [R_true]
        rw [← hmask_cnt, ← countTrue_blocks mask P hmask_per B]
        exact countTrue_mono mask hBP_le
      have hB_ge2 : 2 ≤ B := by omega
      have hBR_ge2 : 2 ≤ B * R_true := by
        have := Nat.mul_le_mul hB_ge2 hR_true_pos; omega
      have hcnt_ge2 : 2 ≤ countTrue mask K' := Nat.le_trans hBR_ge2 hcnt_ge
      have hq_mul : p * (K_n n + 1) ≤ q * (countTrue mask K' - 2) := by
        have hqBR : (p * P + 1) * B ≤ q * (B * R_true) := by
          have hpP1 : p * P + 1 ≤ q * R_true := hpP_lt_qR
          have := Nat.mul_le_mul_right B hpP1
          have hre1 : q * R_true * B = q * (B * R_true) := by ac_rfl
          rw [← hre1]; exact this
        have hq2 : q * 2 = 2 * q := Nat.mul_comm q 2
        have hq_ge : 2 * q ≤ q * countTrue mask K' := by
          rw [← hq2]; exact Nat.mul_le_mul_left q hcnt_ge2
        have hq_cnt : q * (countTrue mask K' - 2) + 2 * q = q * countTrue mask K' := by
          rw [Nat.mul_sub_left_distrib, hq2, Nat.sub_add_cancel hq_ge]
        have hKn_le : K_n n + 1 ≤ B * P + P + 1 := by
          have hK0_pos : 1 ≤ K_n n := by dsimp [K0] at hKn_ge; omega
          have hsp : K_n n - 1 + 1 = K_n n := by omega
          have hBP1 : (B + 1) * P = B * P + P := Nat.succ_mul B P
          change K_n n + 1 ≤ B * P + P + 1
          dsimp [K'] at hK'_lt; rw [hBP1] at hK'_lt; omega
        have hp_le : p * (K_n n + 1) ≤ p * (B * P) + p * (P + 1) := by
          have h1 := Nat.mul_le_mul_left p hKn_le
          have h_pP1 : p * (P + 1) = p * P + p := by rw [Nat.mul_add, Nat.mul_one]
          rw [Nat.mul_add p (B * P + P) 1, Nat.mul_add p (B * P) P, Nat.mul_one,
              Nat.add_assoc, ← h_pP1] at h1
          exact h1
        have hcmp : p * (B * P) + B = (p * P + 1) * B := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm P B]
        have hq_le_cnt : q * (B * R_true) ≤ q * countTrue mask K' := Nat.mul_le_mul_left q hcnt_ge
        have hstep1 : p * (K_n n + 1) + 2 * q ≤ p * (B * P) + B := by omega
        have hstep2 : p * (B * P) + B ≤ q * countTrue mask K' := by
          rw [hcmp]; exact Nat.le_trans hqBR hq_le_cnt
        have hstep3 : p * (K_n n + 1) + 2 * q ≤ q * (countTrue mask K' - 2) + 2 * q := by
          rw [hq_cnt]; exact Nat.le_trans hstep1 hstep2
        exact Nat.le_of_add_le_add_right hstep3
      exact ⟨hq_mul, hcnt_ge2⟩
    have hpow2_lt_v : ∀ n, n < N → (ofRat (2 : Rat)⁻¹) ^ (k_n n) < v n := fun n hn => by
      have hkn_q := (hk_ineq n hn).1
      have h_ab : (ofRat (2 : Rat)⁻¹) ^ (K_n n + 1) < b' n - a' n := (hKn_spec n hn).2.1
      have h_ab_p : ((ofRat (2 : Rat)⁻¹) ^ (K_n n + 1)) ^ p < (b' n - a' n) ^ p :=
        r_pow_lt_pow_left (pow_nonneg r_half_nonneg _) h_ab hp
      have h_vpq : (b' n - a' n) ^ p ≤ (v n) ^ q := (hvpq n hn).2
      have h_kn_le : ((ofRat (2 : Rat)⁻¹) ^ (k_n n)) ^ q ≤ ((ofRat (2 : Rat)⁻¹) ^ (K_n n + 1)) ^ p := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm (k_n n) q, Nat.mul_comm (K_n n + 1) p]
        exact r_pow_anti r_half_nonneg (le_of_lt r_half_lt_one) hkn_q
      have hlt_q : ((ofRat (2 : Rat)⁻¹) ^ (k_n n)) ^ q < (v n) ^ q :=
        lt_of_le_of_lt h_kn_le (lt_of_lt_of_le h_ab_p h_vpq)
      exact r_pow_lt_cancel (pow_nonneg r_half_nonneg _) (le_of_lt (hvpq n hn).1) hq hlt_q
    let M := maxFin N (fun n => countTrue mask (K_n n - 1))
    have hk_le_M : ∀ n, n < N → k_n n ≤ M := fun n hn =>
      Nat.le_trans (Nat.sub_le _ 2) (le_maxFin N (fun n => countTrue mask (K_n n - 1)) n hn)
    have hbound_bin : ∀ n, n < N →
        binCount M (fun f => a' n < φ f ∧ φ f < b' n) ≤ 2 ^ (M - k_n n) := fun n hn => by
      let K' := K_n n - 1
      let m_n := countTrue mask K'
      have hm_le_M : m_n ≤ M := le_maxFin N (fun n => countTrue mask (K_n n - 1)) n hn
      have hm_ge2 : 2 ≤ m_n := (hk_ineq n hn).2
      by_cases hex : ∃ f0 : Nat → Bool, a' n < φ f0 ∧ φ f0 < b' n
      · obtain ⟨f0, hf0a, hf0b⟩ := hex
        let d0 := dyad (maskedBit f0) K'
        have hlen_lt_K' : b' n - a' n < (ofRat (2 : Rat)⁻¹) ^ K' := by
          have hKn_pos : 1 ≤ K_n n := by have := (hKn_spec n hn).1; omega
          have h1 := (hKn_spec n hn).2.2
          have h2 : (ofRat (2 : Rat)⁻¹) ^ (K_n n) < (ofRat (2 : Rat)⁻¹) ^ K' := by
            have hsp : K_n n = K' + 1 := by dsimp [K']; omega
            rw [hsp, pow_succ]
            have := mul_lt_mul_of_pos_left r_half_lt_one (pow_pos r_half_pos K')
            rwa [mul_one] at this
          exact lt_of_le_of_lt h1 h2
        have hdyad_bound : ∀ f, a' n < φ f ∧ φ f < b' n →
            dyad (maskedBit f) K' = d0 - 1 ∨
            (dyad (maskedBit f) K' = d0 ∨
             dyad (maskedBit f) K' = d0 + 1) := fun f ⟨hfa, hfb⟩ => by
          have hno_jump : ∀ s1 s2 : Nat → Bool,
              a' n < φ s1 → φ s1 < b' n → a' n < φ s2 → φ s2 < b' n →
              ¬ (dyad (maskedBit s1) K' + 2 ≤ dyad (maskedBit s2) K') := fun s1 s2 hs1a hs1b hs2a hs2b hle => by
            let d1 := dyad (maskedBit s1) K'
            let d2 := dyad (maskedBit s2) K'
            have h1 := (hφ_tail s1 K').2
            have h2 := (hφ_tail s2 K').1
            rw [finSum_binTerm_eq_dyad] at h1 h2
            have hs1_ub : φ s1 ≤ ((d1 + 1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' := by
              rw [r_natCast_add, add_mul, show ((1 : Nat) : R) = (1 : R) from rfl, one_mul]
              have hadd := add_le_add_left h1 (((d1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K')
              have hL : ((d1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' +
                  (φ s1 - ((d1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K') = φ s1 := by
                rw [sub_eq_add_neg, add_comm (φ s1) _, ← add_assoc, add_neg_cancel, zero_add]
              rwa [hL] at hadd
            have hs2_lb : ((d1 + 2 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' ≤ φ s2 := by
              have hle_R : ((d1 + 2 : Nat) : R) ≤ (d2 : R) := ofRat_le.mpr (rat_natCast_le_natCast hle)
              have hmul := mul_le_mul_of_nonneg_right hle_R (pow_nonneg r_half_nonneg K')
              exact le_trans hmul (sub_nonneg.mp h2)
            have hdiff_ge : (ofRat (2 : Rat)⁻¹) ^ K' ≤ φ s2 - φ s1 := by
              have hsub1 : ((d1 + 2 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' -
                  ((d1 + 1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' = (ofRat (2 : Rat)⁻¹) ^ K' := by
                rw [show d1 + 2 = (d1 + 1) + 1 by omega, r_natCast_add, add_mul,
                    show ((1 : Nat) : R) = (1 : R) from rfl, one_mul,
                    sub_eq_add_neg, add_comm (((d1 + 1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K') _,
                    add_assoc, add_neg_cancel, add_zero]
              have hsub2 : ((d1 + 2 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' -
                  ((d1 + 1 : Nat) : R) * (ofRat (2 : Rat)⁻¹) ^ K' ≤ φ s2 - φ s1 := by
                rw [sub_eq_add_neg, sub_eq_add_neg]
                exact add_le_add hs2_lb (neg_le_neg hs1_ub)
              rwa [hsub1] at hsub2
            have hdiff_lt : φ s2 - φ s1 < b' n - a' n := by
              rw [sub_eq_add_neg, sub_eq_add_neg]
              exact lt_of_lt_of_le (add_lt_add_right hs2b _) (le_of_lt (add_lt_add_left (neg_lt_neg hs1a) _))
            exact not_le.mpr (lt_trans hdiff_lt hlen_lt_K') hdiff_ge
          have hnot_hi := hno_jump f0 f hf0a hf0b hfa hfb
          have hnot_lo := hno_jump f f0 hfa hfb hf0a hf0b
          omega
        have hcount_eq : ∀ target : Nat,
            binCount M (fun f => dyad (maskedBit f) K' = target) ≤ 2 ^ (M - m_n) := fun target => by
          by_cases hex_t : ∃ g : Nat → Bool, dyad (maskedBit g) K' = target
          · obtain ⟨g, hg⟩ := hex_t
            have hmono := binCount_mono (M := M) (P := fun f => dyad (maskedBit f) K' = target)
              (Q := fun f => ∀ i, i < m_n → f i = g i) (fun f hf => by
                have heq_mask := dyad_inj (hf.trans hg.symm)
                intro i hi
                obtain ⟨m, hm_lt, hm_true, hm_rank⟩ := countTrue_exists_rank_lt mask hi
                have hbit := heq_mask m hm_lt
                dsimp [maskedBit] at hbit
                rw [hm_true, hm_rank] at hbit
                exact hbit)
            exact Nat.le_trans hmono (by rw [binCount_agree_prefix M m_n hm_le_M g]; exact Nat.le_refl _)
          · have hmono := binCount_mono (M := M) (P := fun f => dyad (maskedBit f) K' = target)
              (Q := fun _ => False) (fun f hf => hex_t ⟨f, hf⟩)
            rw [binCount_false M] at hmono
            exact Nat.le_trans hmono (Nat.zero_le _)
        have hmono_P := binCount_mono (M := M) (P := fun f => a' n < φ f ∧ φ f < b' n)
          (Q := fun f => dyad (maskedBit f) K' = d0 - 1 ∨
              (dyad (maskedBit f) K' = d0 ∨ dyad (maskedBit f) K' = d0 + 1))
          hdyad_bound
        have hor1 := binCount_or M (fun f => dyad (maskedBit f) K' = d0 - 1)
          (fun f => dyad (maskedBit f) K' = d0 ∨ dyad (maskedBit f) K' = d0 + 1)
        have hor2 := binCount_or M (fun f => dyad (maskedBit f) K' = d0)
          (fun f => dyad (maskedBit f) K' = d0 + 1)
        have htot : binCount M (fun f => a' n < φ f ∧ φ f < b' n) ≤ 4 * 2 ^ (M - m_n) := by
          have c1 := hcount_eq (d0 - 1)
          have c2 := hcount_eq d0
          have c3 := hcount_eq (d0 + 1)
          omega
        have hpow_eq : 4 * 2 ^ (M - m_n) = 2 ^ (M - k_n n) := by
          have hm_eq : m_n = countTrue mask (K_n n - 1) := rfl
          have heq_exp : M - k_n n = 2 + (M - m_n) := by
            dsimp [k_n]; rw [← hm_eq]; omega
          rw [heq_exp, Nat.pow_add]
        exact Nat.le_trans htot (Nat.le_of_eq hpow_eq)
      · have hmono := binCount_mono (M := M) (P := fun f => a' n < φ f ∧ φ f < b' n)
          (Q := fun _ => False) (fun f hf => hex ⟨f, hf⟩)
        rw [binCount_false M] at hmono
        exact Nat.le_trans hmono (Nat.zero_le _)
    have hlow := binCount_cover_lower (M := M) (N := N) (k := k_n) hk_le_M hcov hbound_bin
    have hsum_le_v : finSum (fun n => ofRat ((1 : Rat) / ((2 ^ (k_n n) : Nat) : Rat))) N ≤ finSum v N := by
      apply finSum_le_finSum_lt N
      intro n hn
      rw [r_inv_pow2_eq (k_n n)]
      exact le_of_lt (hpow2_lt_v n hn)
    have h1_lt : (1 : R) < ofRat (2 : Rat)⁻¹ := lt_of_le_of_lt (le_trans hlow hsum_le_v) hsum_v
    exact not_le.mpr h1_lt (le_of_lt r_half_lt_one)
  exact ⟨hNull, hlam_pos, hlam_tend, hd_spec, hD, hdim_le, hdim_ge⟩

private noncomputable def gRem (D : R) : Nat → R
  | 0 => D
  | m + 1 =>
    letI := Classical.propDecidable
    if (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m then
      gRem D m - (ofRat (2 : Rat)⁻¹) ^ (m + 1)
    else
      gRem D m

private noncomputable def gTake (D : R) (m : Nat) : R :=
  letI := Classical.propDecidable
  if (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0

private theorem gRem_bounds (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) (m : Nat) :
    0 < gRem D m ∧ gRem D m ≤ (ofRat (2 : Rat)⁻¹) ^ m := by
  induction m with
  | zero => exact ⟨hD0, hD1⟩
  | succ k ih =>
    dsimp [gRem]
    split
    · next hlt =>
      constructor
      · exact sub_pos.mpr hlt
      · have hsplit : (ofRat (2 : Rat)⁻¹) ^ k =
            (ofRat (2 : Rat)⁻¹) ^ (k + 1) + (ofRat (2 : Rat)⁻¹) ^ (k + 1) := by
          rw [pow_succ, ← one_mul ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹), ← add_mul,
              show (1 : R) + 1 = (2 : R) from by
                change ofRat 1 + ofRat 1 = ofRat 2; rw [ofRat_add, rat_one_add_one]]
          have hre : (2 : R) * ((ofRat (2 : Rat)⁻¹) ^ k * ofRat (2 : Rat)⁻¹) =
              (ofRat (2 : Rat)⁻¹) ^ k * ((2 : R) * ofRat (2 : Rat)⁻¹) := by ac_rfl
          rw [hre, r_two_mul_half_inv, mul_one]
        have h1 := add_le_add ih.2 (le_refl (-((ofRat (2 : Rat)⁻¹) ^ (k + 1))))
        rw [← sub_eq_add_neg] at h1
        have hR : (ofRat (2 : Rat)⁻¹) ^ k + -((ofRat (2 : Rat)⁻¹) ^ (k + 1)) =
            (ofRat (2 : Rat)⁻¹) ^ (k + 1) := by
          conv => lhs; lhs; rw [hsplit]
          rw [add_assoc, add_neg_cancel, add_zero]
        rwa [hR] at h1
    · next hnlt =>
      exact ⟨ih.1, not_lt.mp hnlt⟩

private theorem finSum_gTake (D : R) (m : Nat) :
    finSum (gTake D) m = D - gRem D m := by
  induction m with
  | zero =>
    rw [finSum_zero]
    dsimp [gRem]
    rw [sub_eq_add_neg, add_neg_cancel]
  | succ k ih =>
    rw [finSum_succ, ih]
    dsimp [gRem, gTake]
    split
    · rw [sub_eq_add_neg D _, sub_eq_add_neg D _, sub_eq_add_neg (gRem D k) _]
      have hneg : -(gRem D k + -((ofRat (2 : Rat)⁻¹) ^ (k + 1))) =
          -(gRem D k) + (ofRat (2 : Rat)⁻¹) ^ (k + 1) := by
        have hs : (gRem D k + -((ofRat (2 : Rat)⁻¹) ^ (k + 1))) +
            (-(gRem D k) + (ofRat (2 : Rat)⁻¹) ^ (k + 1)) = 0 := by
          have hre : (gRem D k + -((ofRat (2 : Rat)⁻¹) ^ (k + 1))) +
              (-(gRem D k) + (ofRat (2 : Rat)⁻¹) ^ (k + 1)) =
              (gRem D k + -(gRem D k)) +
                (-((ofRat (2 : Rat)⁻¹) ^ (k + 1)) + (ofRat (2 : Rat)⁻¹) ^ (k + 1)) := by ac_rfl
          rw [hre, add_neg_cancel, neg_add_cancel, add_zero]
        have h3 := congrArg (-(gRem D k + -((ofRat (2 : Rat)⁻¹) ^ (k + 1))) + ·) hs
        rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h3
        exact h3.symm
      rw [hneg]
      have hre : D + -(gRem D k) + (ofRat (2 : Rat)⁻¹) ^ (k + 1) =
          D + (-(gRem D k) + (ofRat (2 : Rat)⁻¹) ^ (k + 1)) := by ac_rfl
      rw [hre]
    · rw [add_zero]

private theorem g_nextIdx_exists (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) (start : Nat) :
    ∃ B : Nat, ∃ m, m ≤ B ∧ start ≤ m ∧ (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m := by
  have hpos := (gRem_bounds D hD0 hD1 start).1
  obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one (gRem D start) hpos
  let B := max N (start + 1)
  have hB_lt : (ofRat (2 : Rat)⁻¹) ^ B < gRem D start := hN B (Nat.le_max_left _ _)
  refine ⟨B, ?_⟩
  refine Classical.byContradiction fun hnone => ?_
  have hstay : ∀ k, start ≤ k → k ≤ B → gRem D k = gRem D start := by
    intro k hk1 hk2
    have hdiff_gen : ∀ d, start + d ≤ B → gRem D (start + d) = gRem D start := fun d hd => by
      induction d with
      | zero => rfl
      | succ j ih =>
        have h1 : start + j ≤ B := by omega
        dsimp [gRem]
        have hnot : ¬ ((ofRat (2 : Rat)⁻¹) ^ (start + j + 1) < gRem D (start + j)) := fun hlt =>
          hnone ⟨start + j, by omega, by omega, hlt⟩
        split
        · next hlt => exact False.elim (hnot hlt)
        · exact ih h1
    have hsp : k = start + (k - start) := by omega
    rw [hsp]; exact hdiff_gen (k - start) (by omega)
  have hB_eq : gRem D B = gRem D start := hstay B (by dsimp [B]; omega) (Nat.le_refl B)
  have hB_ub := (gRem_bounds D hD0 hD1 B).2
  rw [hB_eq] at hB_ub
  exact not_le.mpr hB_lt hB_ub

private noncomputable def gNext (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) (start : Nat) : Nat :=
  minNatBelow (fun m => start ≤ m ∧ (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m)
    (Classical.choose (g_nextIdx_exists D hD0 hD1 start))

private theorem gNext_spec (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) (start : Nat) :
    start ≤ gNext D hD0 hD1 start ∧
    (ofRat (2 : Rat)⁻¹) ^ (gNext D hD0 hD1 start + 1) < gRem D (gNext D hD0 hD1 start) ∧
    ∀ j, start ≤ j → j < gNext D hD0 hD1 start →
      ¬ ((ofRat (2 : Rat)⁻¹) ^ (j + 1) < gRem D j) := by
  dsimp [gNext]
  have hspec := minNatBelow_spec
    (fun m => start ≤ m ∧ (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m)
    (Classical.choose (g_nextIdx_exists D hD0 hD1 start))
    (Classical.choose_spec (g_nextIdx_exists D hD0 hD1 start))
  exact ⟨hspec.1.1, hspec.1.2, fun j hj1 hj2 hlt => hspec.2 j hj2 ⟨hj1, hlt⟩⟩

private noncomputable def gIdx (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) : Nat → Nat
  | 0 => gNext D hD0 hD1 0
  | k + 1 => gNext D hD0 hD1 (gIdx D hD0 hD1 k + 1)

theorem every_dim_realizable_equality (D : R) (hD0 : 0 < D) (hD1 : D ≤ 1) :
    ∃ (idx : Nat → Nat) (alpha lam d : Nat → R),
      (∀ i j, i < j → idx i < idx j) ∧
      NullRatioSeq alpha ∧ (∀ k, 0 < lam k) ∧ Tendsto lam 0 ∧
      (∀ k, CantorDim (alpha k) (d k)) ∧ HasSum d D ∧
      dimH_eq (CantorSumSet alpha lam) D := by
  let idx := gIdx D hD0 hD1
  have hidx_step : ∀ k, idx k < idx (k + 1) := fun k => by
    have h := (gNext_spec D hD0 hD1 (idx k + 1)).1
    change idx k + 1 ≤ idx (k + 1) at h
    omega
  have hidx_strict : ∀ i j, i < j → idx i < idx j := by
    intro i j hij
    induction j with
    | zero => exact False.elim (Nat.not_lt_zero i hij)
    | succ m ih =>
      by_cases him : i < m
      · exact Nat.lt_trans (ih him) (hidx_step m)
      · have hieq : i = m := by omega
        subst hieq; exact hidx_step i
  have hidx_hit : ∀ k, (ofRat (2 : Rat)⁻¹) ^ (idx k + 1) < gRem D (idx k) := fun k => by
    cases k with
    | zero => exact (gNext_spec D hD0 hD1 0).2.1
    | succ m => exact (gNext_spec D hD0 hD1 (idx m + 1)).2.1
  have hidx_cover : ∀ K m, m < idx K →
      (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m → ∃ j, j < K ∧ idx j = m := by
    intro K
    induction K with
    | zero =>
      intro m hm hlt
      exact False.elim ((gNext_spec D hD0 hD1 0).2.2 m (Nat.zero_le m) hm hlt)
    | succ k ih =>
      intro m hm hlt
      by_cases hmk : m < idx k
      · obtain ⟨j, hj, hjeq⟩ := ih m hmk hlt
        exact ⟨j, Nat.lt_succ_of_lt hj, hjeq⟩
      · by_cases hmeq : m = idx k
        · exact ⟨k, Nat.lt_succ_self k, hmeq.symm⟩
        · have hmgt : idx k + 1 ≤ m := by omega
          exact False.elim ((gNext_spec D hD0 hD1 (idx k + 1)).2.2 m hmgt hm hlt)
  have hfinSum_eq : ∀ K,
      finSum (fun k => ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))) K =
      finSum (gTake D) (idx K) := fun K => by
    have hLHS : finSum (fun k => ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))) K =
        finSum (fun m => if ∃ j, j < K ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx K) := by
      clear hidx_cover hidx_hit
      induction K with
      | zero =>
        rw [finSum_zero]
        symm
        exact finSum_eq_zero_of_lt (idx 0) _ (fun m _ => by
          have hne : ¬ (∃ j, j < 0 ∧ idx j = m) := by rintro ⟨j, hj, _⟩; exact Nat.not_lt_zero j hj
          split
          · next h => exact False.elim (hne h)
          · rfl)
      | succ k ih =>
        rw [finSum_succ]
        have hstep_le : idx k ≤ idx (k + 1) := Nat.le_of_lt (hidx_step k)
        have hgrow : finSum (fun m => if ∃ j, j < k ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx k) =
            finSum (fun m => if ∃ j, j < k ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx (k + 1)) := by
          have hsp : idx (k + 1) = idx k + (idx (k + 1) - idx k) := (Nat.add_sub_of_le hstep_le).symm
          have htail : ∀ d, finSum (fun m => if ∃ j, j < k ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx k + d) =
              finSum (fun m => if ∃ j, j < k ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx k) := fun d => by
            induction d with
            | zero => rfl
            | succ r ihr =>
              rw [← Nat.add_assoc, finSum_succ, ihr]
              have hne : ¬ (∃ j, j < k ∧ idx j = idx k + r) := by
                rintro ⟨j, hj, hjeq⟩
                have hlt := hidx_strict j k hj
                omega
              split
              · next h => exact False.elim (hne h)
              · rw [add_zero]
          conv => rhs; rw [hsp]
          exact (htail (idx (k + 1) - idx k)).symm
        have hdisj : ∀ m, m < idx (k + 1) → ¬ ((∃ j, j < k ∧ idx j = m) ∧ idx k = m) := by
          rintro m _ ⟨⟨j, hj, h1⟩, h2⟩
          have hlt := hidx_strict j k hj
          omega
        have hor : (fun m => if ∃ j, j < k + 1 ∧ idx j = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) =
            (fun m => if (∃ j, j < k ∧ idx j = m) ∨ idx k = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) := by
          funext m
          have hiff : (∃ j, j < k + 1 ∧ idx j = m) ↔ (∃ j, j < k ∧ idx j = m) ∨ idx k = m := by
            constructor
            · rintro ⟨j, hj, hm⟩
              by_cases hjk : j < k
              · exact Or.inl ⟨j, hjk, hm⟩
              · have : j = k := by omega
                subst this; exact Or.inr hm
            · rintro (⟨j, hj, hm⟩ | hm)
              · exact ⟨j, Nat.lt_succ_of_lt hj, hm⟩
              · exact ⟨k, Nat.lt_succ_self k, hm⟩
          split <;> split
          · rfl
          · next h1 h2 => exact False.elim (h2 (hiff.mp h1))
          · next h1 h2 => exact False.elim (h1 (hiff.mpr h2))
          · rfl
        have hpt : finSum (fun m => if idx k = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) (idx (k + 1)) =
            ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat)) := by
          have heq_p : (fun m => if idx k = m then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) =
              (fun m => if m = idx k then (ofRat (2 : Rat)⁻¹) ^ (m + 1) else 0) := by
            funext m; simp only [eq_comm]
          rw [heq_p, finSum_if_eq_point (idx (k + 1)) (idx k) (hidx_step k) _, r_inv_pow2_eq (idx k + 1)]
        rw [ih, hgrow, hor, finSum_if_or_disjoint (idx (k + 1)) _ _ _ hdisj, hpt]
    rw [hLHS]
    apply finSum_eq_of_lt
    intro m hm
    dsimp [gTake]
    by_cases hhit : (ofRat (2 : Rat)⁻¹) ^ (m + 1) < gRem D m
    · obtain ⟨j, hj, hjeq⟩ := hidx_cover K m hm hhit
      split
      · rfl
      · next hn => exact False.elim (hn ⟨j, hj, hjeq⟩)
    · have hnot_ex : ¬ (∃ j, j < K ∧ idx j = m) := by
        rintro ⟨j, _, rfl⟩
        exact hhit (hidx_hit j)
      split
      · next h => exact False.elim (hnot_ex h)
      · rfl
  have hD : HasSum (fun k => ofRat ((1 : Rat) / ((2 ^ (idx k + 1) : Nat) : Rat))) D := by
    intro eps heps
    obtain ⟨N, hN⟩ := r_pow_lt_of_lt_one r_half_nonneg r_half_lt_one eps heps
    refine ⟨N, fun k hk => ?_⟩
    rw [hfinSum_eq k, finSum_gTake D (idx k)]
    have hdiff : D - gRem D (idx k) - D = -(gRem D (idx k)) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, add_comm D (-(gRem D (idx k))),
          add_assoc, add_neg_cancel, add_zero]
    rw [hdiff]
    have hpos_rem := (gRem_bounds D hD0 hD1 (idx k)).1
    have hneg_rem : ¬ (0 ≤ -(gRem D (idx k))) := fun hle => by
      have h0 := neg_le_neg hle
      have hnn : - -(gRem D (idx k)) = gRem D (idx k) := by
        have h1 := neg_add_cancel (-(gRem D (idx k)))
        have h2 := congrArg (· + gRem D (idx k)) h1
        rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
        exact h2
      have h0neg : -(0 : R) = 0 := (add_zero (-(0 : R))).symm.trans (neg_add_cancel 0)
      rw [hnn, h0neg] at h0
      exact not_le.mpr hpos_rem h0
    rw [abs_of_neg hneg_rem]
    have hnn : - -(gRem D (idx k)) = gRem D (idx k) := by
      have h1 := neg_add_cancel (-(gRem D (idx k)))
      have h2 := congrArg (· + gRem D (idx k)) h1
      rw [add_assoc, neg_add_cancel, add_zero, zero_add] at h2
      exact h2
    rw [hnn]
    have hik : N ≤ idx k := Nat.le_trans hk (idx_ge_self_of_strict hidx_strict k)
    exact lt_of_le_of_lt (gRem_bounds D hD0 hD1 (idx k)).2 (hN (idx k) hik)
  obtain ⟨hNull, hlam_pos, hlam_tend, hd_spec, hD_sum, hdim⟩ :=
    explicit_equality_family idx hidx_strict D hD
  exact ⟨idx, _, _, _, hidx_strict, hNull, hlam_pos, hlam_tend, hd_spec, hD_sum, hdim⟩

end PositiveCharacterization

#print axioms unit_interval_dimH_eq_one
#print axioms cantor_set_dimH
#print axioms removed_fraction_always_diverges
#print axioms comeager_divergence_in_c0
#print axioms dimension_jump_counterexample
#print axioms upper_bound_superexp
#print axioms dimension_drop_counterexample
#print axioms explicit_equality_family
#print axioms every_dim_realizable_equality






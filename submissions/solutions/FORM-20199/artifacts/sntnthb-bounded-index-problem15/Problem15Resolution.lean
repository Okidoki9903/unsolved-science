/-
  Negative Resolution of Problem 15 from A. I. Bandura and O. B. Skaskiv,
  "Open problems for entire functions of bounded index in direction",
  Matematychni Studii 43(1), 2015, pp. 103-109.

  Self-contained, Init-only Lean 4 (v4.36.0) formalization from first principles.
-/

namespace Problem15

/-! ## Section 1: Unreduced Rationals Q -/

structure Q where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace Q

def ofInt (z : Int) : Q := ⟨z, 1, Nat.zero_lt_one⟩
def ofNat (n : Nat) : Q := ⟨(n : Int), 1, Nat.zero_lt_one⟩
def invNat (n : Nat) : Q := ⟨1, n + 1, Nat.succ_pos n⟩

def add (a b : Q) : Q :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def neg (a : Q) : Q := ⟨-a.num, a.den, a.den_pos⟩
def sub (a b : Q) : Q := add a (neg b)

def mul (a b : Q) : Q :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def abs (a : Q) : Q := ⟨(a.num.natAbs : Int), a.den, a.den_pos⟩

def le (a b : Q) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def lt (a b : Q) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)
def eqv (a b : Q) : Prop := a.num * (b.den : Int) = b.num * (a.den : Int)

instance : Add Q := ⟨add⟩
instance : Neg Q := ⟨neg⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : LE Q := ⟨le⟩
instance : LT Q := ⟨lt⟩

theorem den_int_pos (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega

theorem den_int_nonneg (a : Q) : (0 : Int) ≤ (a.den : Int) :=
  Int.le_of_lt (den_int_pos a)

theorem le_refl (a : Q) : a ≤ a := Int.le_refl _

theorem le_trans {a b c : Q} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) ≤ c.num * (a.den : Int)
  have hb := den_int_pos b
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_int_nonneg c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_int_nonneg a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) ≤ c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.le_of_mul_le_mul_right h3 hb

theorem lt_of_le_of_lt {a b c : Q} (hab : a ≤ b) (hbc : b < c) : a < c := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) < c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb := den_int_pos b
  have h1 := Int.mul_le_mul_of_nonneg_right hab (den_int_nonneg c)
  have h2 := Int.mul_lt_mul_of_pos_right hbc (den_int_pos a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem lt_of_lt_of_le {a b c : Q} (hab : a < b) (hbc : b ≤ c) : a < c := by
  change a.num * (b.den : Int) < b.num * (a.den : Int) at hab
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change a.num * (c.den : Int) < c.num * (a.den : Int)
  have hb := den_int_pos b
  have h1 := Int.mul_lt_mul_of_pos_right hab (den_int_pos c)
  have h2 := Int.mul_le_mul_of_nonneg_right hbc (den_int_nonneg a)
  have h3 : a.num * (c.den : Int) * (b.den : Int) < c.num * (a.den : Int) * (b.den : Int) := by grind
  exact Int.lt_of_mul_lt_mul_right h3 (Int.le_of_lt hb)

theorem le_of_lt {a b : Q} (h : a < b) : a ≤ b := Int.le_of_lt h
theorem le_total (a b : Q) : a ≤ b ∨ b ≤ a := Int.le_total _ _
theorem not_le_of_lt {a b : Q} (h : a < b) : ¬ (b ≤ a) := Int.not_le.mpr h
theorem lt_of_not_le {a b : Q} (h : ¬ (a ≤ b)) : b < a := Int.not_le.mp h

theorem eqv_iff (a b : Q) : eqv a b ↔ a ≤ b ∧ b ≤ a := by
  constructor
  · intro h; exact ⟨Int.le_of_eq h, Int.le_of_eq h.symm⟩
  · rintro ⟨h1, h2⟩; exact Int.le_antisymm h1 h2

theorem eqv_refl (a : Q) : eqv a a := rfl
theorem eqv_symm {a b : Q} (h : eqv a b) : eqv b a := h.symm
theorem eqv_trans {a b c : Q} (h1 : eqv a b) (h2 : eqv b c) : eqv a c := by
  rw [eqv_iff] at *; exact ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

theorem le_of_eqv {a b : Q} (h : eqv a b) : a ≤ b := (eqv_iff a b).mp h |>.1

theorem add_le_add {a b c d : Q} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h1
  change c.num * (d.den : Int) ≤ d.num * (c.den : Int) at h2
  change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * d.den : Nat) : Int) ≤
         (b.num * (d.den : Int) + d.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int)
  have h1' := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg (den_int_nonneg c) (den_int_nonneg d))
  have h2' := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg (den_int_nonneg a) (den_int_nonneg b))
  have : ((b.den * d.den : Nat) : Int) = (b.den : Int) * (d.den : Int) := Int.natCast_mul _ _
  have : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  grind

theorem neg_le_neg {a b : Q} (h : a ≤ b) : -b ≤ -a := by
  change a.num * (b.den : Int) ≤ b.num * (a.den : Int) at h
  change (-b.num) * (a.den : Int) ≤ (-a.num) * (b.den : Int)
  grind

theorem mul_le_mul_of_nonneg_left {a b c : Q} (ha : ofNat 0 ≤ a) (hbc : b ≤ c) : a * b ≤ a * c := by
  change (0 : Int) * (a.den : Int) ≤ a.num * (1 : Int) at ha
  change b.num * (c.den : Int) ≤ c.num * (b.den : Int) at hbc
  change (a.num * b.num) * ((a.den * c.den : Nat) : Int) ≤ (a.num * c.num) * ((a.den * b.den : Nat) : Int)
  have ha0 : (0 : Int) ≤ a.num := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hbc (Int.mul_nonneg ha0 (den_int_nonneg a))
  have : ((a.den * c.den : Nat) : Int) = (a.den : Int) * (c.den : Int) := Int.natCast_mul _ _
  have : ((a.den * b.den : Nat) : Int) = (a.den : Int) * (b.den : Int) := Int.natCast_mul _ _
  grind

theorem mul_le_mul_of_nonneg_right {a b c : Q} (hab : a ≤ b) (hc : ofNat 0 ≤ c) : a * c ≤ b * c := by
  have h1 : c * a ≤ c * b := mul_le_mul_of_nonneg_left hc hab
  have e1 : eqv (a * c) (c * a) := by
    change (a.num * c.num) * ((c.den * a.den : Nat) : Int) = (c.num * a.num) * ((a.den * c.den : Nat) : Int)
    rw [Nat.mul_comm c.den a.den]; grind
  have e2 : eqv (c * b) (b * c) := by
    change (c.num * b.num) * ((b.den * c.den : Nat) : Int) = (b.num * c.num) * ((c.den * b.den : Nat) : Int)
    rw [Nat.mul_comm b.den c.den]; grind
  exact le_trans (le_of_eqv e1) (le_trans h1 (le_of_eqv e2))

theorem natAbs_cast_eq (z : Int) : (0 ≤ z → (z.natAbs : Int) = z) ∧ (z ≤ 0 → (z.natAbs : Int) = -z) := by
  cases z with
  | ofNat n =>
    constructor
    · intro _; rfl
    · intro h
      have hn : n = 0 := by
        change (0 : Int) ≥ (n : Int) at h
        omega
      subst hn; rfl
  | negSucc n =>
    constructor
    · intro h
      have : (Int.negSucc n) < 0 := Int.negSucc_lt_zero n
      omega
    · intro _; rfl

theorem abs_nonneg (a : Q) : ofNat 0 ≤ abs a := by
  change (0 : Int) * (a.den : Int) ≤ (a.num.natAbs : Int) * (1 : Int)
  have : (0 : Int) ≤ (a.num.natAbs : Int) := Int.natCast_nonneg _
  omega

theorem le_abs_self (a : Q) : a ≤ abs a := by
  change a.num * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  apply Int.mul_le_mul_of_nonneg_right _ (den_int_nonneg a)
  cases Int.le_total 0 a.num with
  | inl h => rw [(natAbs_cast_eq a.num).1 h]; exact Int.le_refl _
  | inr h => rw [(natAbs_cast_eq a.num).2 h]; omega

theorem neg_le_abs_self (a : Q) : -a ≤ abs a := by
  change (-a.num) * (a.den : Int) ≤ (a.num.natAbs : Int) * (a.den : Int)
  apply Int.mul_le_mul_of_nonneg_right _ (den_int_nonneg a)
  cases Int.le_total 0 a.num with
  | inl h => rw [(natAbs_cast_eq a.num).1 h]; omega
  | inr h => rw [(natAbs_cast_eq a.num).2 h]; exact Int.le_refl _

theorem abs_le_iff (a b : Q) : abs a ≤ b ↔ a ≤ b ∧ -a ≤ b := by
  change (a.num.natAbs : Int) * (b.den : Int) ≤ b.num * (a.den : Int) ↔
         a.num * (b.den : Int) ≤ b.num * (a.den : Int) ∧ (-a.num) * (b.den : Int) ≤ b.num * (a.den : Int)
  have hbd := den_int_nonneg b
  cases Int.le_total 0 a.num with
  | inl h =>
    rw [(natAbs_cast_eq a.num).1 h]
    constructor
    · intro h1; refine ⟨h1, ?_⟩
      have h0 : 0 ≤ a.num * (b.den : Int) := Int.mul_nonneg h hbd
      grind
    · exact And.left
  | inr h =>
    rw [(natAbs_cast_eq a.num).2 h]
    constructor
    · intro h1; refine ⟨?_, by grind⟩
      have h0 : a.num * (b.den : Int) ≤ 0 := Int.mul_nonpos_of_nonpos_of_nonneg h hbd
      grind
    · intro ⟨_, h2⟩; grind

theorem abs_mul (a b : Q) : eqv (abs (a * b)) (abs a * abs b) := by
  change ((a.num * b.num).natAbs : Int) * ((a.den * b.den : Nat) : Int) =
         ((a.num.natAbs : Int) * (b.num.natAbs : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Int.natAbs_mul, Int.natCast_mul]

theorem abs_add_le (a b : Q) : abs (a + b) ≤ abs a + abs b := by
  rw [abs_le_iff]
  constructor
  · exact add_le_add (le_abs_self a) (le_abs_self b)
  · have hneg : eqv (-(a + b)) (-a + -b) := by
      change (-(a.num * (b.den : Int) + b.num * (a.den : Int))) * ((a.den * b.den : Nat) : Int) =
             ((-a.num) * (b.den : Int) + (-b.num) * (a.den : Int)) * ((a.den * b.den : Nat) : Int)
      grind
    exact le_trans (le_of_eqv hneg) (add_le_add (neg_le_abs_self a) (neg_le_abs_self b))

theorem abs_sub_comm (a b : Q) : eqv (abs (a - b)) (abs (b - a)) := by
  have h1 : eqv (-(a - b)) (b - a) := by
    change (-(a.num * (b.den : Int) + (-b.num) * (a.den : Int))) * ((b.den * a.den : Nat) : Int) =
           (b.num * (a.den : Int) + (-a.num) * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
    rw [Nat.mul_comm b.den a.den]; grind
  have h2 : eqv (a - b) (-(b - a)) := by
    change (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
           (-(b.num * (a.den : Int) + (-a.num) * (b.den : Int))) * ((a.den * b.den : Nat) : Int)
    rw [Nat.mul_comm b.den a.den]; grind
  rw [eqv_iff]
  constructor
  · rw [abs_le_iff]
    exact ⟨le_trans (le_of_eqv h2) (neg_le_abs_self (b - a)),
           le_trans (le_of_eqv h1) (le_abs_self (b - a))⟩
  · rw [abs_le_iff]
    exact ⟨le_trans (le_of_eqv (eqv_symm h1)) (neg_le_abs_self (a - b)),
           le_trans (le_of_eqv (eqv_symm h2)) (le_abs_self (a - b))⟩

theorem abs_sub_triangle (a b c : Q) : abs (a - c) ≤ abs (a - b) + abs (b - c) := by
  have heq : eqv (a - c) ((a - b) + (b - c)) := by
    change (a.num * (c.den : Int) + (-c.num) * (a.den : Int)) * (((a.den * b.den) * (b.den * c.den) : Nat) : Int) =
           ((a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * ((b.den * c.den : Nat) : Int) +
            (b.num * (c.den : Int) + (-c.num) * (b.den : Int)) * ((a.den * b.den : Nat) : Int)) * ((a.den * c.den : Nat) : Int)
    simp only [Int.natCast_mul]
    grind
  have habs : abs (a - c) ≤ abs ((a - b) + (b - c)) := by
    rw [abs_le_iff]
    exact ⟨le_trans (le_of_eqv heq) (le_abs_self _),
           le_trans (neg_le_neg (le_of_eqv (eqv_symm heq))) (neg_le_abs_self _)⟩
  exact le_trans habs (abs_add_le (a - b) (b - c))

theorem archimedean_le {a b : Q} (h : ∀ k : Nat, a ≤ b + invNat k) : a ≤ b := by
  apply Classical.byContradiction
  intro hlt
  have hba : b < a := lt_of_not_le hlt
  have hdiff : (1 : Int) ≤ a.num * (b.den : Int) - b.num * (a.den : Int) := by
    change b.num * (a.den : Int) < a.num * (b.den : Int) at hba
    omega
  let k := a.den * b.den
  have hk := h k
  change a.num * ((b.den * (k + 1) : Nat) : Int) ≤
         (b.num * ((k + 1 : Nat) : Int) + 1 * (b.den : Int)) * (a.den : Int) at hk
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hk
  have h1 : (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((k : Int) + 1) ≤ (b.den : Int) * (a.den : Int) := by
    grind
  have h2 : ((k : Int) + 1) ≤ (a.num * (b.den : Int) - b.num * (a.den : Int)) * ((k : Int) + 1) := by
    have := Int.mul_le_mul_of_nonneg_right hdiff (by omega : (0 : Int) ≤ (k : Int) + 1)
    grind
  have hkdef : (k : Int) = (a.den : Int) * (b.den : Int) := Int.natCast_mul a.den b.den
  grind

theorem invNat_pos (n : Nat) : ofNat 0 < invNat n := by
  change (0 : Int) * ((n + 1 : Nat) : Int) < 1 * (1 : Int); omega

theorem invNat_nonneg (n : Nat) : ofNat 0 ≤ invNat n := le_of_lt (invNat_pos n)

theorem invNat_anti {m n : Nat} (h : m ≤ n) : invNat n ≤ invNat m := by
  change (1 : Int) * ((m + 1 : Nat) : Int) ≤ (1 : Int) * ((n + 1 : Nat) : Int); omega

theorem add_comm_eqv (a b : Q) : eqv (a + b) (b + a) := by
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * ((b.den * a.den : Nat) : Int) =
         (b.num * (a.den : Int) + a.num * (b.den : Int)) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den]; grind

theorem add_assoc_eqv (a b c : Q) : eqv ((a + b) + c) (a + (b + c)) := by
  change ((a.num * (b.den : Int) + b.num * (a.den : Int)) * (c.den : Int) + c.num * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * ((b.den * c.den : Nat) : Int) + (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)) *
         (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem add_zero_eqv (a : Q) : eqv (a + ofNat 0) a := by
  change (a.num * (1 : Int) + (0 : Int) * (a.den : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem add_neg_eqv (a : Q) : eqv (a + (-a)) (ofNat 0) := by
  change (a.num * (a.den : Int) + (-a.num) * (a.den : Int)) * (1 : Int) = (0 : Int) * ((a.den * a.den : Nat) : Int)
  grind

theorem mul_comm_eqv (a b : Q) : eqv (a * b) (b * a) := by
  change (a.num * b.num) * ((b.den * a.den : Nat) : Int) = (b.num * a.num) * ((a.den * b.den : Nat) : Int)
  rw [Nat.mul_comm b.den a.den]; grind

theorem mul_assoc_eqv (a b c : Q) : eqv ((a * b) * c) (a * (b * c)) := by
  change ((a.num * b.num) * c.num) * ((a.den * (b.den * c.den) : Nat) : Int) =
         (a.num * (b.num * c.num)) * (((a.den * b.den) * c.den : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem mul_one_eqv (a : Q) : eqv (a * ofNat 1) a := by
  change (a.num * (1 : Int)) * (a.den : Int) = a.num * ((a.den * 1 : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem left_distrib_eqv (a b c : Q) : eqv (a * (b + c)) (a * b + a * c) := by
  change (a.num * (b.num * (c.den : Int) + c.num * (b.den : Int))) * (((a.den * b.den) * (a.den * c.den) : Nat) : Int) =
         ((a.num * b.num) * ((a.den * c.den : Nat) : Int) + (a.num * c.num) * ((a.den * b.den : Nat) : Int)) *
         ((a.den * (b.den * c.den) : Nat) : Int)
  simp only [Int.natCast_mul]; grind

theorem invNat_double_eqv (n : Nat) : eqv (invNat (2 * n + 1) + invNat (2 * n + 1)) (invNat n) := by
  change (1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * n + 1 + 1 : Nat) : Int)) * ((n + 1 : Nat) : Int) =
         1 * (((2 * n + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind

theorem le_add_of_sub_le {a b c : Q} (h : a - b ≤ c) : a ≤ b + c := by
  change (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (c.den : Int) ≤ c.num * ((a.den * b.den : Nat) : Int) at h
  change a.num * ((b.den * c.den : Nat) : Int) ≤ (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int)
  simp only [Int.natCast_mul] at *; grind

theorem sub_le_of_le_add {a b c : Q} (h : a ≤ b + c) : a - b ≤ c := by
  change a.num * ((b.den * c.den : Nat) : Int) ≤ (b.num * (c.den : Int) + c.num * (b.den : Int)) * (a.den : Int) at h
  change (a.num * (b.den : Int) + (-b.num) * (a.den : Int)) * (c.den : Int) ≤ c.num * ((a.den * b.den : Nat) : Int)
  simp only [Int.natCast_mul] at *; grind

theorem add_le_add_iff_right (a b c : Q) : a + c ≤ b + c ↔ a ≤ b := by
  constructor
  · intro h
    change (a.num * (c.den : Int) + c.num * (a.den : Int)) * ((b.den * c.den : Nat) : Int) ≤
           (b.num * (c.den : Int) + c.num * (b.den : Int)) * ((a.den * c.den : Nat) : Int) at h
    change a.num * (b.den : Int) ≤ b.num * (a.den : Int)
    simp only [Int.natCast_mul] at h
    have hc : (0 : Int) < (c.den : Int) * (c.den : Int) := Int.mul_pos (den_int_pos c) (den_int_pos c)
    have h' : a.num * (b.den : Int) * ((c.den : Int) * (c.den : Int)) ≤
              b.num * (a.den : Int) * ((c.den : Int) * (c.den : Int)) := by grind
    exact Int.le_of_mul_le_mul_right h' hc
  · intro h; exact add_le_add h (le_refl c)

theorem le_of_forall_add_invNat_mul {a b : Q} (C : Nat) (h : ∀ k : Nat, a ≤ b + ofNat C * invNat k) : a ≤ b := by
  apply archimedean_le
  intro k
  cases C with
  | zero =>
    have h0 := h 0
    have e0 : eqv (b + ofNat 0 * invNat 0) b := by
      change (b.num * ((1 * 1 : Nat) : Int) + (0 * 1) * (b.den : Int)) * (b.den : Int) =
             b.num * ((b.den * (1 * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact le_trans (le_trans h0 (le_of_eqv e0)) (by
      have : b + ofNat 0 ≤ b + invNat k := add_le_add (le_refl b) (invNat_nonneg k)
      exact le_trans (le_of_eqv (eqv_symm (add_zero_eqv b))) this)
  | succ c =>
    have hk := h ((c + 1) * (k + 1) - 1)
    have hle : ofNat (c + 1) * invNat ((c + 1) * (k + 1) - 1) ≤ invNat k := by
      change ((c + 1 : Nat) : Int) * (1 : Int) * ((k + 1 : Nat) : Int) ≤
             (1 : Int) * ((1 * ((c + 1) * (k + 1) - 1 + 1) : Nat) : Int)
      have hpos : 1 ≤ (c + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos c) (Nat.succ_pos k)
      have hsub : (c + 1) * (k + 1) - 1 + 1 = (c + 1) * (k + 1) := Nat.sub_add_cancel hpos
      rw [hsub, Nat.one_mul, Int.natCast_mul]; grind
    exact le_trans hk (add_le_add (le_refl b) hle)

def boundNat (a : Q) : Nat := a.num.natAbs / a.den + 1

theorem abs_le_boundNat (a : Q) : abs a ≤ ofNat (boundNat a) := by
  change (a.num.natAbs : Int) * (1 : Int) ≤ ((a.num.natAbs / a.den + 1 : Nat) : Int) * (a.den : Int)
  have hdiv : a.num.natAbs < (a.num.natAbs / a.den + 1) * a.den := by
    have h1 := Nat.div_add_mod a.num.natAbs a.den
    have h2 := Nat.mod_lt a.num.natAbs a.den_pos
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (a.num.natAbs / a.den) a.den]
    omega
  have : (a.num.natAbs : Int) ≤ (((a.num.natAbs / a.den + 1) * a.den : Nat) : Int) := by
    exact Int.ofNat_le.mpr (Nat.le_of_lt hdiv)
  rw [Int.natCast_mul] at this; omega

def inv (a : Q) (h : a.num ≠ 0) : Q :=
  if hpos : 0 < a.num then
    ⟨(a.den : Int), a.num.natAbs, by omega⟩
  else
    ⟨-(a.den : Int), a.num.natAbs, by omega⟩

theorem mul_inv_eqv (a : Q) (h : a.num ≠ 0) : eqv (a * inv a h) (ofNat 1) := by
  unfold inv
  split
  · rename_i hpos
    change (a.num * (a.den : Int)) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    rw [Int.natCast_mul, (natAbs_cast_eq a.num).1 (Int.le_of_lt hpos)]; grind
  · rename_i hneg
    change (a.num * (-(a.den : Int))) * (1 : Int) = (1 : Int) * ((a.den * a.num.natAbs : Nat) : Int)
    rw [Int.natCast_mul, (natAbs_cast_eq a.num).2 (by omega)]; grind

theorem abs_inv_le {a : Q} (h : a.num ≠ 0) {M : Nat} (hM : 0 < M) (hlb : invNat (M - 1) ≤ abs a) :
    abs (inv a h) ≤ ofNat M := by
  have hsub : M - 1 + 1 = M := Nat.sub_add_cancel hM
  change (1 : Int) * (a.den : Int) ≤ (a.num.natAbs : Int) * ((M - 1 + 1 : Nat) : Int) at hlb
  rw [hsub] at hlb
  unfold inv
  split
  · change (((a.den : Int)).natAbs : Int) * (1 : Int) ≤ (M : Int) * (a.num.natAbs : Int)
    have h1 : (((a.den : Int)).natAbs : Int) = (a.den : Int) := (natAbs_cast_eq _).1 (den_int_nonneg a)
    rw [h1]; grind
  · change ((-(a.den : Int)).natAbs : Int) * (1 : Int) ≤ (M : Int) * (a.num.natAbs : Int)
    have h1 : ((-(a.den : Int)).natAbs : Int) = (a.den : Int) := by
      rw [Int.natAbs_neg]; exact (natAbs_cast_eq _).1 (den_int_nonneg a)
    rw [h1]; grind

end Q

/-! ## Section 2: Bishop-Cauchy Real Numbers -/

structure RegSeq where
  seq : Nat → Q
  reg : ∀ m n : Nat, Q.abs (seq m - seq n) ≤ Q.invNat m + Q.invNat n

namespace RegSeq

def le (a b : RegSeq) : Prop :=
  ∀ n : Nat, a.seq n ≤ b.seq n + (Q.invNat n + Q.invNat n)

def equiv (a b : RegSeq) : Prop :=
  ∀ n : Nat, Q.abs (a.seq n - b.seq n) ≤ Q.invNat n + Q.invNat n

theorem equiv_iff_le_and_le (a b : RegSeq) : equiv a b ↔ le a b ∧ le b a := by
  constructor
  · intro h
    constructor
    · intro n; exact Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) (h n))
    · intro n
      have h' := Q.le_trans (Q.le_of_eqv (Q.abs_sub_comm (b.seq n) (a.seq n))) (h n)
      exact Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) h')
  · rintro ⟨h1, h2⟩ n
    rw [Q.abs_le_iff]
    refine ⟨Q.sub_le_of_le_add (h1 n), ?_⟩
    have hneg : Q.eqv (-(a.seq n - b.seq n)) (b.seq n - a.seq n) := by
      change (-((a.seq n).num * ((b.seq n).den : Int) + (-(b.seq n).num) * ((a.seq n).den : Int))) *
             (((b.seq n).den * (a.seq n).den : Nat) : Int) =
             ((b.seq n).num * ((a.seq n).den : Int) + (-(a.seq n).num) * ((b.seq n).den : Int)) *
             (((a.seq n).den * (b.seq n).den : Nat) : Int)
      rw [Nat.mul_comm (b.seq n).den (a.seq n).den]; grind
    exact Q.le_trans (Q.le_of_eqv hneg) (Q.sub_le_of_le_add (h2 n))

theorem le_refl (a : RegSeq) : le a a := by
  intro n
  have h0 : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
    have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
  exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (a.seq n)))) (Q.add_le_add (Q.le_refl _) h0)

theorem le_trans {a b c : RegSeq} (hab : le a b) (hbc : le b c) : le a c := by
  intro n
  apply Q.le_of_forall_add_invNat_mul 6
  intro k
  have ha : a.seq n ≤ a.seq k + (Q.invNat n + Q.invNat k) :=
    Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) (a.reg n k))
  have h1 : a.seq k ≤ b.seq k + (Q.invNat k + Q.invNat k) := hab k
  have h2 : b.seq k ≤ c.seq k + (Q.invNat k + Q.invNat k) := hbc k
  have hc : c.seq k ≤ c.seq n + (Q.invNat k + Q.invNat n) :=
    Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) (c.reg k n))
  have hsum : a.seq n ≤
      (((c.seq n + (Q.invNat k + Q.invNat n)) + (Q.invNat k + Q.invNat k)) +
        (Q.invNat k + Q.invNat k)) + (Q.invNat n + Q.invNat k) := by
    have t1 := Q.le_trans h1 (Q.add_le_add h2 (Q.le_refl _))
    have t2 := Q.le_trans t1 (Q.add_le_add (Q.add_le_add hc (Q.le_refl _)) (Q.le_refl _))
    exact Q.le_trans ha (Q.add_le_add t2 (Q.le_refl _))
  have heqv : Q.eqv
      ((((c.seq n + (Q.invNat k + Q.invNat n)) + (Q.invNat k + Q.invNat k)) +
        (Q.invNat k + Q.invNat k)) + (Q.invNat n + Q.invNat k))
      (c.seq n + (Q.invNat n + Q.invNat n) + Q.ofNat 6 * Q.invNat k) := by
    -- Expand Q.eqv directly into Int arithmetic and crush with grind!
    change ((((((c.seq n).num * (((k + 1) * (n + 1) : Nat) : Int) +
      (1 * ((n + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * ((c.seq n).den : Int)) *
      (((k + 1) * (k + 1) : Nat) : Int) +
      (1 * ((k + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * (((c.seq n).den * ((k + 1) * (n + 1)) : Nat) : Int)) *
      (((k + 1) * (k + 1) : Nat) : Int) +
      (1 * ((k + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * ((((c.seq n).den * ((k + 1) * (n + 1))) * ((k + 1) * (k + 1)) : Nat) : Int)) *
      (((n + 1) * (k + 1) : Nat) : Int) +
      (1 * ((k + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * (((((c.seq n).den * ((k + 1) * (n + 1))) * ((k + 1) * (k + 1))) * ((k + 1) * (k + 1)) : Nat) : Int))) *
      ((((c.seq n).den * ((n + 1) * (n + 1))) * (1 * (k + 1)) : Nat) : Int) =
      (((c.seq n).num * (((n + 1) * (n + 1) : Nat) : Int) +
        (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((c.seq n).den : Int)) *
        ((1 * (k + 1) : Nat) : Int) +
        ((6 : Int) * 1) * (((c.seq n).den * ((n + 1) * (n + 1)) : Nat) : Int)) *
      (((((((c.seq n).den * ((k + 1) * (n + 1))) * ((k + 1) * (k + 1))) * ((k + 1) * (k + 1))) * ((n + 1) * (k + 1)) : Nat) : Int))
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    grind
  exact Q.le_trans hsum (Q.le_of_eqv heqv)

theorem equiv_refl (a : RegSeq) : equiv a a :=
  (equiv_iff_le_and_le a a).mpr ⟨le_refl a, le_refl a⟩

theorem equiv_symm {a b : RegSeq} (h : equiv a b) : equiv b a := by
  rw [equiv_iff_le_and_le] at *; exact ⟨h.2, h.1⟩

theorem equiv_trans {a b c : RegSeq} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  rw [equiv_iff_le_and_le] at *
  exact ⟨le_trans h1.1 h2.1, le_trans h2.2 h1.2⟩

instance setoid : Setoid RegSeq where
  r := equiv
  iseqv := ⟨equiv_refl, equiv_symm, equiv_trans⟩

def ofQ (q : Q) : RegSeq where
  seq _ := q
  reg m n := by
    have h0 : Q.eqv (Q.abs (q - q)) (Q.ofNat 0) := by
      have hsub : Q.eqv (q - q) (Q.ofNat 0) := Q.add_neg_eqv q
      change ((q.num * (q.den : Int) + (-q.num) * (q.den : Int)).natAbs : Int) * (1 : Int) =
             (0 : Int) * ((q.den * q.den : Nat) : Int)
      have hz : q.num * (q.den : Int) + (-q.num) * (q.den : Int) = 0 := by grind
      rw [hz]; grind
    have hpos : Q.ofNat 0 ≤ Q.invNat m + Q.invNat n := by
      have := Q.add_le_add (Q.invNat_nonneg m) (Q.invNat_nonneg n)
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
    exact Q.le_trans (Q.le_of_eqv h0) hpos

def add (a b : RegSeq) : RegSeq where
  seq n := a.seq (2 * n + 1) + b.seq (2 * n + 1)
  reg m n := by
    have h1 : Q.abs ((a.seq (2 * m + 1) + b.seq (2 * m + 1)) - (a.seq (2 * n + 1) + b.seq (2 * n + 1))) ≤
              Q.abs (a.seq (2 * m + 1) - a.seq (2 * n + 1)) + Q.abs (b.seq (2 * m + 1) - b.seq (2 * n + 1)) := by
      have heqv : Q.eqv
          ((a.seq (2 * m + 1) + b.seq (2 * m + 1)) - (a.seq (2 * n + 1) + b.seq (2 * n + 1)))
          ((a.seq (2 * m + 1) - a.seq (2 * n + 1)) + (b.seq (2 * m + 1) - b.seq (2 * n + 1))) := by
        change (((a.seq (2 * m + 1)).num * ((b.seq (2 * m + 1)).den : Int) +
                 (b.seq (2 * m + 1)).num * ((a.seq (2 * m + 1)).den : Int)) *
                (((a.seq (2 * n + 1)).den * (b.seq (2 * n + 1)).den : Nat) : Int) +
                (-((a.seq (2 * n + 1)).num * ((b.seq (2 * n + 1)).den : Int) +
                   (b.seq (2 * n + 1)).num * ((a.seq (2 * n + 1)).den : Int))) *
                (((a.seq (2 * m + 1)).den * (b.seq (2 * m + 1)).den : Nat) : Int)) *
               ((((a.seq (2 * m + 1)).den * (a.seq (2 * n + 1)).den) *
                 ((b.seq (2 * m + 1)).den * (b.seq (2 * n + 1)).den) : Nat) : Int) =
               (((a.seq (2 * m + 1)).num * ((a.seq (2 * n + 1)).den : Int) +
                 (-(a.seq (2 * n + 1)).num) * ((a.seq (2 * m + 1)).den : Int)) *
                (((b.seq (2 * m + 1)).den * (b.seq (2 * n + 1)).den : Nat) : Int) +
                ((b.seq (2 * m + 1)).num * ((b.seq (2 * n + 1)).den : Int) +
                 (-(b.seq (2 * n + 1)).num) * ((b.seq (2 * m + 1)).den : Int)) *
                (((a.seq (2 * m + 1)).den * (a.seq (2 * n + 1)).den : Nat) : Int)) *
               ((((a.seq (2 * m + 1)).den * (b.seq (2 * m + 1)).den) *
                 ((a.seq (2 * n + 1)).den * (b.seq (2 * n + 1)).den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have habs : Q.abs ((a.seq (2 * m + 1) + b.seq (2 * m + 1)) - (a.seq (2 * n + 1) + b.seq (2 * n + 1))) ≤
                  Q.abs ((a.seq (2 * m + 1) - a.seq (2 * n + 1)) + (b.seq (2 * m + 1) - b.seq (2 * n + 1))) := by
        rw [Q.abs_le_iff]
        exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
               Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
      exact Q.le_trans habs (Q.abs_add_le _ _)
    have h2 := Q.add_le_add (a.reg (2 * m + 1) (2 * n + 1)) (b.reg (2 * m + 1) (2 * n + 1))
    have h3 : Q.eqv ((Q.invNat (2 * m + 1) + Q.invNat (2 * n + 1)) +
                     (Q.invNat (2 * m + 1) + Q.invNat (2 * n + 1)))
                    (Q.invNat m + Q.invNat n) := by
      change (((1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * m + 1 + 1 : Nat) : Int)) *
               (((2 * m + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int) +
               (1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * m + 1 + 1 : Nat) : Int)) *
               (((2 * m + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int)) * (((m + 1) * (n + 1) : Nat) : Int)) =
             (1 * ((n + 1 : Nat) : Int) + 1 * ((m + 1 : Nat) : Int)) *
             ((((2 * m + 1 + 1) * (2 * n + 1 + 1)) * ((2 * m + 1 + 1) * (2 * n + 1 + 1)) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Q.le_trans h1 (Q.le_trans h2 (Q.le_of_eqv h3))

def neg (a : RegSeq) : RegSeq where
  seq n := -(a.seq n)
  reg m n := by
    have heqv : Q.eqv (-(a.seq m) - -(a.seq n)) (a.seq n - a.seq m) := by
      change ((-(a.seq m).num) * ((a.seq n).den : Int) + (-(-(a.seq n).num)) * ((a.seq m).den : Int)) *
             (((a.seq n).den * (a.seq m).den : Nat) : Int) =
             ((a.seq n).num * ((a.seq m).den : Int) + (-(a.seq m).num) * ((a.seq n).den : Int)) *
             (((a.seq m).den * (a.seq n).den : Nat) : Int)
      rw [Nat.mul_comm (a.seq n).den (a.seq m).den]; grind
    have habs : Q.abs (-(a.seq m) - -(a.seq n)) ≤ Q.abs (a.seq n - a.seq m) := by
      rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
    have hcomm : Q.eqv (Q.invNat n + Q.invNat m) (Q.invNat m + Q.invNat n) := Q.add_comm_eqv _ _
    exact Q.le_trans habs (Q.le_trans (a.reg n m) (Q.le_of_eqv hcomm))

def abs (a : RegSeq) : RegSeq where
  seq n := Q.abs (a.seq n)
  reg m n := by
    -- ||x| - |y|| ≤ |x - y|
    have hxy : ∀ x y : Q, Q.abs (Q.abs x - Q.abs y) ≤ Q.abs (x - y) := by
      intro x y
      rw [Q.abs_le_iff]
      constructor
      · apply Q.sub_le_of_le_add
        have h1 : Q.eqv x ((x - y) + y) := by
          change x.num * (((x.den * y.den) * y.den : Nat) : Int) =
                 ((x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * (y.den : Int) +
                  y.num * ((x.den * y.den : Nat) : Int)) * (x.den : Int)
          simp only [Int.natCast_mul]; grind
        have h2 : Q.abs x ≤ Q.abs ((x - y) + y) := by
          rw [Q.abs_le_iff]
          exact ⟨Q.le_trans (Q.le_of_eqv h1) (Q.le_abs_self _),
                 Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm h1))) (Q.neg_le_abs_self _)⟩
        exact Q.le_trans h2 (Q.le_trans (Q.abs_add_le (x - y) y) (Q.le_of_eqv (Q.add_comm_eqv _ _)))
      · have hneg : Q.eqv (-(Q.abs x - Q.abs y)) (Q.abs y - Q.abs x) := by
          change (-((x.num.natAbs : Int) * (y.den : Int) + (-(y.num.natAbs : Int)) * (x.den : Int))) *
                 ((y.den * x.den : Nat) : Int) =
                 ((y.num.natAbs : Int) * (x.den : Int) + (-(x.num.natAbs : Int)) * (y.den : Int)) *
                 ((x.den * y.den : Nat) : Int)
          rw [Nat.mul_comm y.den x.den]; grind
        apply Q.le_trans (Q.le_of_eqv hneg)
        apply Q.sub_le_of_le_add
        have h1 : Q.eqv y ((y - x) + x) := by
          change y.num * (((y.den * x.den) * x.den : Nat) : Int) =
                 ((y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * (x.den : Int) +
                  x.num * ((y.den * x.den : Nat) : Int)) * (y.den : Int)
          simp only [Int.natCast_mul]; grind
        have h2 : Q.abs y ≤ Q.abs ((y - x) + x) := by
          rw [Q.abs_le_iff]
          exact ⟨Q.le_trans (Q.le_of_eqv h1) (Q.le_abs_self _),
                 Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm h1))) (Q.neg_le_abs_self _)⟩
        exact Q.le_trans h2 (Q.le_trans (Q.abs_add_le (y - x) x)
          (Q.le_trans (Q.add_le_add (Q.le_of_eqv (Q.abs_sub_comm y x)) (Q.le_refl _))
                      (Q.le_of_eqv (Q.add_comm_eqv _ _))))
    exact Q.le_trans (hxy (a.seq m) (a.seq n)) (a.reg m n)

def bound (a : RegSeq) : Nat := Q.boundNat (a.seq 0) + 2

theorem bound_pos (a : RegSeq) : 0 < bound a := by unfold bound; omega

theorem abs_seq_le_bound (a : RegSeq) (n : Nat) : Q.abs (a.seq n) ≤ Q.ofNat (bound a) := by
  have h1 : Q.abs (a.seq n - a.seq 0) ≤ Q.invNat n + Q.invNat 0 := a.reg n 0
  have h2 : Q.invNat n + Q.invNat 0 ≤ Q.ofNat 2 := by
    change (1 * ((0 + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * (1 : Int) ≤
           (2 : Int) * (((n + 1) * (0 + 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; omega
  have h3 : Q.abs (a.seq 0) ≤ Q.ofNat (Q.boundNat (a.seq 0)) := Q.abs_le_boundNat (a.seq 0)
  have heqv : Q.eqv (a.seq n) ((a.seq n - a.seq 0) + a.seq 0) := by
    change (a.seq n).num * ((((a.seq n).den * (a.seq 0).den) * (a.seq 0).den : Nat) : Int) =
           (((a.seq n).num * ((a.seq 0).den : Int) + (-(a.seq 0).num) * ((a.seq n).den : Int)) * ((a.seq 0).den : Int) +
            (a.seq 0).num * (((a.seq n).den * (a.seq 0).den : Nat) : Int)) * ((a.seq n).den : Int)
    simp only [Int.natCast_mul]; grind
  have habs : Q.abs (a.seq n) ≤ Q.abs ((a.seq n - a.seq 0) + a.seq 0) := by
    rw [Q.abs_le_iff]
    exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
           Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
  have h4 := Q.le_trans habs (Q.le_trans (Q.abs_add_le _ _) (Q.add_le_add (Q.le_trans h1 h2) h3))
  have h5 : Q.eqv (Q.ofNat 2 + Q.ofNat (Q.boundNat (a.seq 0))) (Q.ofNat (bound a)) := by
    unfold bound
    change ((2 : Int) * 1 + ((Q.boundNat (a.seq 0) : Nat) : Int) * 1) * 1 =
           (((Q.boundNat (a.seq 0) + 2 : Nat) : Int)) * ((1 * 1 : Nat) : Int)
    simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one]; omega
  exact Q.le_trans h4 (Q.le_of_eqv h5)

def mul (a b : RegSeq) : RegSeq :=
  let K := max (bound a) (bound b)
  { seq := fun n => a.seq (2 * K * (n + 1) - 1) * b.seq (2 * K * (n + 1) - 1)
    reg := fun m n => by
      have hK : 0 < K := Nat.lt_of_lt_of_le (bound_pos a) (Nat.le_max_left _ _)
      have hKa : bound a ≤ K := Nat.le_max_left _ _
      have hKb : bound b ≤ K := Nat.le_max_right _ _
      let pm := 2 * K * (m + 1) - 1
      let pn := 2 * K * (n + 1) - 1
      have hpm : pm + 1 = 2 * K * (m + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK) (Nat.succ_pos m))
      have hpn : pn + 1 = 2 * K * (n + 1) :=
        Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK) (Nat.succ_pos n))
      -- |a_pm b_pm - a_pn b_pn| = |a_pm (b_pm - b_pn) + (a_pm - a_pn) b_pn|
      have hsplit : Q.eqv (a.seq pm * b.seq pm - a.seq pn * b.seq pn)
                          (a.seq pm * (b.seq pm - b.seq pn) + (a.seq pm - a.seq pn) * b.seq pn) := by
        change (((a.seq pm).num * (b.seq pm).num) * (((a.seq pn).den * (b.seq pn).den : Nat) : Int) +
                (-((a.seq pn).num * (b.seq pn).num)) * (((a.seq pm).den * (b.seq pm).den : Nat) : Int)) *
               ((((a.seq pm).den * ((b.seq pm).den * (b.seq pn).den)) *
                 (((a.seq pm).den * (a.seq pn).den) * (b.seq pn).den) : Nat) : Int) =
               (((a.seq pm).num * ((b.seq pm).num * ((b.seq pn).den : Int) + (-(b.seq pn).num) * ((b.seq pm).den : Int))) *
                ((((a.seq pm).den * (a.seq pn).den) * (b.seq pn).den : Nat) : Int) +
                (((a.seq pm).num * ((a.seq pn).den : Int) + (-(a.seq pn).num) * ((a.seq pm).den : Int)) * (b.seq pn).num) *
                (((a.seq pm).den * ((b.seq pm).den * (b.seq pn).den) : Nat) : Int)) *
               ((((a.seq pm).den * (b.seq pm).den) * ((a.seq pn).den * (b.seq pn).den) : Nat) : Int)
        simp only [Int.natCast_mul]; grind
      have habs0 : Q.abs (a.seq pm * b.seq pm - a.seq pn * b.seq pn) ≤
                   Q.abs (a.seq pm) * Q.abs (b.seq pm - b.seq pn) +
                   Q.abs (a.seq pm - a.seq pn) * Q.abs (b.seq pn) := by
        have hle1 : Q.abs (a.seq pm * b.seq pm - a.seq pn * b.seq pn) ≤
                    Q.abs (a.seq pm * (b.seq pm - b.seq pn) + (a.seq pm - a.seq pn) * b.seq pn) := by
          rw [Q.abs_le_iff]
          exact ⟨Q.le_trans (Q.le_of_eqv hsplit) (Q.le_abs_self _),
                 Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hsplit))) (Q.neg_le_abs_self _)⟩
        exact Q.le_trans hle1 (Q.le_trans (Q.abs_add_le _ _)
          (Q.add_le_add (Q.le_of_eqv (Q.abs_mul _ _)) (Q.le_of_eqv (Q.abs_mul _ _))))
      have haK : Q.abs (a.seq pm) ≤ Q.ofNat K :=
        Q.le_trans (abs_seq_le_bound a pm) (by change ((bound a : Int)) * 1 ≤ (K : Int) * 1; omega)
      have hbK : Q.abs (b.seq pn) ≤ Q.ofNat K :=
        Q.le_trans (abs_seq_le_bound b pn) (by change ((bound b : Int)) * 1 ≤ (K : Int) * 1; omega)
      have hterm1 : Q.abs (a.seq pm) * Q.abs (b.seq pm - b.seq pn) ≤
                    Q.ofNat K * (Q.invNat pm + Q.invNat pn) :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right haK (Q.abs_nonneg _))
                   (Q.mul_le_mul_of_nonneg_left (by change (0 : Int) * 1 ≤ (K : Int) * 1; omega) (b.reg pm pn))
      have hterm2 : Q.abs (a.seq pm - a.seq pn) * Q.abs (b.seq pn) ≤
                    (Q.invNat pm + Q.invNat pn) * Q.ofNat K :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hbK)
                   (Q.mul_le_mul_of_nonneg_right (a.reg pm pn) (by change (0 : Int) * 1 ≤ (K : Int) * 1; omega))
      have hfinal : Q.ofNat K * (Q.invNat pm + Q.invNat pn) + (Q.invNat pm + Q.invNat pn) * Q.ofNat K ≤
                    Q.invNat m + Q.invNat n := by
        change ((((K : Int) * (1 * ((pn + 1 : Nat) : Int) + 1 * ((pm + 1 : Nat) : Int))) *
                 ((((pm + 1) * (pn + 1)) * 1 : Nat) : Int) +
                 ((1 * ((pn + 1 : Nat) : Int) + 1 * ((pm + 1 : Nat) : Int)) * (K : Int)) *
                 ((1 * ((pm + 1) * (pn + 1)) : Nat) : Int)) * (((m + 1) * (n + 1) : Nat) : Int)) ≤
               (1 * ((n + 1 : Nat) : Int) + 1 * ((m + 1 : Nat) : Int)) *
               (((1 * ((pm + 1) * (pn + 1))) * (((pm + 1) * (pn + 1)) * 1) : Nat) : Int)
        rw [hpm, hpn]
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        grind
      exact Q.le_trans habs0 (Q.le_trans (Q.add_le_add hterm1 hterm2) hfinal) }

theorem eq_of_approx {a b : RegSeq}
    (h : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → Q.abs (a.seq n - b.seq n) ≤ Q.invNat k) :
    equiv a b := by
  intro n
  apply Q.le_of_forall_add_invNat_mul 3
  intro k
  obtain ⟨N, hN⟩ := h k
  let p := max N k
  have hpN : N ≤ p := Nat.le_max_left N k
  have hpk : k ≤ p := Nat.le_max_right N k
  have h1 : Q.abs (a.seq n - a.seq p) ≤ Q.invNat n + Q.invNat p := a.reg n p
  have h2 : Q.abs (a.seq p - b.seq p) ≤ Q.invNat k := hN p hpN
  have h3 : Q.abs (b.seq p - b.seq n) ≤ Q.invNat p + Q.invNat n := b.reg p n
  have htri : Q.abs (a.seq n - b.seq n) ≤
              (Q.abs (a.seq n - a.seq p) + Q.abs (a.seq p - b.seq p)) + Q.abs (b.seq p - b.seq n) :=
    Q.le_trans (Q.abs_sub_triangle (a.seq n) (b.seq p) (b.seq n))
      (Q.add_le_add (Q.abs_sub_triangle (a.seq n) (a.seq p) (b.seq p)) (Q.le_refl _))
  have hinv : Q.invNat p ≤ Q.invNat k := Q.invNat_anti hpk
  have hsum : (Q.abs (a.seq n - a.seq p) + Q.abs (a.seq p - b.seq p)) + Q.abs (b.seq p - b.seq n) ≤
              ((Q.invNat n + Q.invNat k) + Q.invNat k) + (Q.invNat k + Q.invNat n) :=
    Q.add_le_add (Q.add_le_add (Q.le_trans h1 (Q.add_le_add (Q.le_refl _) hinv)) h2)
                 (Q.le_trans h3 (Q.add_le_add hinv (Q.le_refl _)))
  have heqv : Q.eqv (((Q.invNat n + Q.invNat k) + Q.invNat k) + (Q.invNat k + Q.invNat n))
                    ((Q.invNat n + Q.invNat n) + Q.ofNat 3 * Q.invNat k) := by
    change (((((1 * ((k + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((k + 1 : Nat) : Int) +
              1 * (((n + 1) * (k + 1) : Nat) : Int)) * (((k + 1) * (n + 1) : Nat) : Int) +
              (1 * ((n + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * ((((n + 1) * (k + 1)) * (k + 1) : Nat) : Int)) *
             ((((n + 1) * (n + 1)) * (1 * (k + 1)) : Nat) : Int)) =
            ((1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((1 * (k + 1) : Nat) : Int) +
             ((3 : Int) * 1) * (((n + 1) * (n + 1) : Nat) : Int)) *
            (((((n + 1) * (k + 1)) * (k + 1)) * ((k + 1) * (n + 1)) : Nat) : Int))
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Q.le_trans htri (Q.le_trans hsum (Q.le_of_eqv heqv))

theorem le_respect {a a' b b' : RegSeq} (ha : equiv a a') (hb : equiv b b') (h : le a b) : le a' b' :=
  le_trans ((equiv_iff_le_and_le a a').mp ha).2 (le_trans h ((equiv_iff_le_and_le b b').mp hb).1)

theorem add_respect {a a' b b' : RegSeq} (ha : equiv a a') (hb : equiv b b') : equiv (add a b) (add a' b') := by
  apply eq_of_approx
  intro k
  refine ⟨2 * k + 1, fun n hn => ?_⟩
  have h1 := ha (2 * n + 1)
  have h2 := hb (2 * n + 1)
  have htri : Q.abs ((a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (a'.seq (2 * n + 1) + b'.seq (2 * n + 1))) ≤
              Q.abs (a.seq (2 * n + 1) - a'.seq (2 * n + 1)) + Q.abs (b.seq (2 * n + 1) - b'.seq (2 * n + 1)) := by
    have heqv : Q.eqv ((a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (a'.seq (2 * n + 1) + b'.seq (2 * n + 1)))
                      ((a.seq (2 * n + 1) - a'.seq (2 * n + 1)) + (b.seq (2 * n + 1) - b'.seq (2 * n + 1))) := by
      change (((a.seq (2 * n + 1)).num * ((b.seq (2 * n + 1)).den : Int) +
               (b.seq (2 * n + 1)).num * ((a.seq (2 * n + 1)).den : Int)) *
              (((a'.seq (2 * n + 1)).den * (b'.seq (2 * n + 1)).den : Nat) : Int) +
              (-((a'.seq (2 * n + 1)).num * ((b'.seq (2 * n + 1)).den : Int) +
                 (b'.seq (2 * n + 1)).num * ((a'.seq (2 * n + 1)).den : Int))) *
              (((a.seq (2 * n + 1)).den * (b.seq (2 * n + 1)).den : Nat) : Int)) *
             ((((a.seq (2 * n + 1)).den * (a'.seq (2 * n + 1)).den) *
               ((b.seq (2 * n + 1)).den * (b'.seq (2 * n + 1)).den) : Nat) : Int) =
             (((a.seq (2 * n + 1)).num * ((a'.seq (2 * n + 1)).den : Int) +
               (-(a'.seq (2 * n + 1)).num) * ((a.seq (2 * n + 1)).den : Int)) *
              (((b.seq (2 * n + 1)).den * (b'.seq (2 * n + 1)).den : Nat) : Int) +
              ((b.seq (2 * n + 1)).num * ((b'.seq (2 * n + 1)).den : Int) +
               (-(b'.seq (2 * n + 1)).num) * ((b.seq (2 * n + 1)).den : Int)) *
              (((a.seq (2 * n + 1)).den * (a'.seq (2 * n + 1)).den : Nat) : Int)) *
             ((((a.seq (2 * n + 1)).den * (b.seq (2 * n + 1)).den) *
               ((a'.seq (2 * n + 1)).den * (b'.seq (2 * n + 1)).den) : Nat) : Int)
      simp only [Int.natCast_mul]; grind
    have habs : Q.abs ((a.seq (2 * n + 1) + b.seq (2 * n + 1)) - (a'.seq (2 * n + 1) + b'.seq (2 * n + 1))) ≤
                Q.abs ((a.seq (2 * n + 1) - a'.seq (2 * n + 1)) + (b.seq (2 * n + 1) - b'.seq (2 * n + 1))) := by
      rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
    exact Q.le_trans habs (Q.abs_add_le _ _)
  have hbound : (Q.invNat (2 * n + 1) + Q.invNat (2 * n + 1)) + (Q.invNat (2 * n + 1) + Q.invNat (2 * n + 1)) ≤ Q.invNat k := by
    change (((1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * n + 1 + 1 : Nat) : Int)) *
             (((2 * n + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int) +
             (1 * ((2 * n + 1 + 1 : Nat) : Int) + 1 * ((2 * n + 1 + 1 : Nat) : Int)) *
             (((2 * n + 1 + 1) * (2 * n + 1 + 1) : Nat) : Int)) * ((k + 1 : Nat) : Int)) ≤
           1 * ((((2 * n + 1 + 1) * (2 * n + 1 + 1)) * ((2 * n + 1 + 1) * (2 * n + 1 + 1)) : Nat) : Int)
    have h4 : 4 * (k + 1) ≤ (2 * n + 1 + 1) := by omega
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
    have h4i : (4 : Int) * ((k : Int) + 1) ≤ (2 * (n : Int) + 1 + 1) := by omega
    have hpos : (0 : Int) < (2 * (n : Int) + 1 + 1) := by omega
    have hp3 : (0 : Int) ≤ (2 * (n : Int) + 1 + 1) * ((2 * (n : Int) + 1 + 1) * (2 * (n : Int) + 1 + 1)) := by
      exact Int.mul_nonneg (Int.le_of_lt hpos) (Int.mul_nonneg (Int.le_of_lt hpos) (Int.le_of_lt hpos))
    have := Int.mul_le_mul_of_nonneg_right h4i hp3
    grind
  exact Q.le_trans htri (Q.le_trans (Q.add_le_add h1 h2) hbound)

theorem neg_respect {a a' : RegSeq} (ha : equiv a a') : equiv (neg a) (neg a') := by
  intro n
  have heqv : Q.eqv (-(a.seq n) - -(a'.seq n)) (a'.seq n - a.seq n) := by
    change ((-(a.seq n).num) * ((a'.seq n).den : Int) + (-(-(a'.seq n).num)) * ((a.seq n).den : Int)) *
           (((a'.seq n).den * (a.seq n).den : Nat) : Int) =
           ((a'.seq n).num * ((a.seq n).den : Int) + (-(a.seq n).num) * ((a'.seq n).den : Int)) *
           (((a.seq n).den * (a'.seq n).den : Nat) : Int)
    rw [Nat.mul_comm (a'.seq n).den (a.seq n).den]; grind
  have habs : Q.abs (-(a.seq n) - -(a'.seq n)) ≤ Q.abs (a'.seq n - a.seq n) := by
    rw [Q.abs_le_iff]
    exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
           Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
  exact Q.le_trans habs (Q.le_trans (Q.le_of_eqv (Q.abs_sub_comm _ _)) (ha n))

theorem abs_respect {a a' : RegSeq} (ha : equiv a a') : equiv (abs a) (abs a') := by
  intro n
  have hxy : ∀ x y : Q, Q.abs (Q.abs x - Q.abs y) ≤ Q.abs (x - y) := by
    intro x y
    rw [Q.abs_le_iff]
    constructor
    · apply Q.sub_le_of_le_add
      have h1 : Q.eqv x ((x - y) + y) := by
        change x.num * (((x.den * y.den) * y.den : Nat) : Int) =
               ((x.num * (y.den : Int) + (-y.num) * (x.den : Int)) * (y.den : Int) +
                y.num * ((x.den * y.den : Nat) : Int)) * (x.den : Int)
        simp only [Int.natCast_mul]; grind
      have h2 : Q.abs x ≤ Q.abs ((x - y) + y) := by
        rw [Q.abs_le_iff]
        exact ⟨Q.le_trans (Q.le_of_eqv h1) (Q.le_abs_self _),
               Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm h1))) (Q.neg_le_abs_self _)⟩
      exact Q.le_trans h2 (Q.le_trans (Q.abs_add_le (x - y) y) (Q.le_of_eqv (Q.add_comm_eqv _ _)))
    · have hneg : Q.eqv (-(Q.abs x - Q.abs y)) (Q.abs y - Q.abs x) := by
        change (-((x.num.natAbs : Int) * (y.den : Int) + (-(y.num.natAbs : Int)) * (x.den : Int))) *
               ((y.den * x.den : Nat) : Int) =
               ((y.num.natAbs : Int) * (x.den : Int) + (-(x.num.natAbs : Int)) * (y.den : Int)) *
               ((x.den * y.den : Nat) : Int)
        rw [Nat.mul_comm y.den x.den]; grind
      apply Q.le_trans (Q.le_of_eqv hneg)
      apply Q.sub_le_of_le_add
      have h1 : Q.eqv y ((y - x) + x) := by
        change y.num * (((y.den * x.den) * x.den : Nat) : Int) =
               ((y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * (x.den : Int) +
                x.num * ((y.den * x.den : Nat) : Int)) * (y.den : Int)
        simp only [Int.natCast_mul]; grind
      have h2 : Q.abs y ≤ Q.abs ((y - x) + x) := by
        rw [Q.abs_le_iff]
        exact ⟨Q.le_trans (Q.le_of_eqv h1) (Q.le_abs_self _),
               Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm h1))) (Q.neg_le_abs_self _)⟩
      exact Q.le_trans h2 (Q.le_trans (Q.abs_add_le (y - x) x)
        (Q.le_trans (Q.add_le_add (Q.le_of_eqv (Q.abs_sub_comm y x)) (Q.le_refl _))
                    (Q.le_of_eqv (Q.add_comm_eqv _ _))))
  exact Q.le_trans (hxy (a.seq n) (a'.seq n)) (ha n)

theorem mul_respect {a a' b b' : RegSeq} (ha : equiv a a') (hb : equiv b b') : equiv (mul a b) (mul a' b') := by
  apply eq_of_approx
  intro k
  let K1 := max (bound a) (bound b)
  let K2 := max (bound a') (bound b')
  let K := max K1 K2
  have hK : 0 < K := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (bound_pos a) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
  refine ⟨4 * K * (k + 1), fun n hn => ?_⟩
  let p := 2 * K1 * (n + 1) - 1
  let q := 2 * K2 * (n + 1) - 1
  -- |a_p b_p - a'_q b'_q| ≤ |a_p||b_p - b'_q| + |a_p - a'_q||b'_q|
  have hsplit : Q.eqv (a.seq p * b.seq p - a'.seq q * b'.seq q)
                      (a.seq p * (b.seq p - b'.seq q) + (a.seq p - a'.seq q) * b'.seq q) := by
    change (((a.seq p).num * (b.seq p).num) * (((a'.seq q).den * (b'.seq q).den : Nat) : Int) +
            (-((a'.seq q).num * (b'.seq q).num)) * (((a.seq p).den * (b.seq p).den : Nat) : Int)) *
           ((((a.seq p).den * ((b.seq p).den * (b'.seq q).den)) *
             (((a.seq p).den * (a'.seq q).den) * (b'.seq q).den) : Nat) : Int) =
           (((a.seq p).num * ((b.seq p).num * ((b'.seq q).den : Int) + (-(b'.seq q).num) * ((b.seq p).den : Int))) *
            ((((a.seq p).den * (a'.seq q).den) * (b'.seq q).den : Nat) : Int) +
            (((a.seq p).num * ((a'.seq q).den : Int) + (-(a'.seq q).num) * ((a.seq p).den : Int)) * (b'.seq q).num) *
            (((a.seq p).den * ((b.seq p).den * (b'.seq q).den) : Nat) : Int)) *
           ((((a.seq p).den * (b.seq p).den) * ((a'.seq q).den * (b'.seq q).den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have habs0 : Q.abs (a.seq p * b.seq p - a'.seq q * b'.seq q) ≤
               Q.abs (a.seq p) * Q.abs (b.seq p - b'.seq q) +
               Q.abs (a.seq p - a'.seq q) * Q.abs (b'.seq q) := by
    have hle1 : Q.abs (a.seq p * b.seq p - a'.seq q * b'.seq q) ≤
                Q.abs (a.seq p * (b.seq p - b'.seq q) + (a.seq p - a'.seq q) * b'.seq q) := by
      rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv hsplit) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hsplit))) (Q.neg_le_abs_self _)⟩
    exact Q.le_trans hle1 (Q.le_trans (Q.abs_add_le _ _)
      (Q.add_le_add (Q.le_of_eqv (Q.abs_mul _ _)) (Q.le_of_eqv (Q.abs_mul _ _))))
  have haK : Q.abs (a.seq p) ≤ Q.ofNat K :=
    Q.le_trans (abs_seq_le_bound a p) (by
      have : bound a ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      change ((bound a : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hbK : Q.abs (b'.seq q) ≤ Q.ofNat K :=
    Q.le_trans (abs_seq_le_bound b' q) (by
      have : bound b' ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      change ((bound b' : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hK1 : 0 < K1 := Nat.lt_of_lt_of_le (bound_pos a) (Nat.le_max_left _ _)
  have hK2 : 0 < K2 := Nat.lt_of_lt_of_le (bound_pos a') (Nat.le_max_left _ _)
  have hp_ge : 8 * K * (k + 1) ≤ p + 1 := by
    have hpm : p + 1 = 2 * K1 * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK1) (Nat.succ_pos n))
    rw [hpm]
    have : 4 * K * (k + 1) ≤ n + 1 := by omega
    have h1 : 2 * 1 * (4 * K * (k + 1)) ≤ 2 * K1 * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK1) this
    have h2 : 2 * 1 * (4 * K * (k + 1)) = 8 * K * (k + 1) := by grind
    omega
  have hq_ge : 8 * K * (k + 1) ≤ q + 1 := by
    have hqm : q + 1 = 2 * K2 * (n + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK2) (Nat.succ_pos n))
    rw [hqm]
    have : 4 * K * (k + 1) ≤ n + 1 := by omega
    have h1 : 2 * 1 * (4 * K * (k + 1)) ≤ 2 * K2 * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hK2) this
    have h2 : 2 * 1 * (4 * K * (k + 1)) = 8 * K * (k + 1) := by grind
    omega
  -- |b_p - b'_q| ≤ |b_p - b_q| + |b_q - b'_q| ≤ 1/(p+1) + 3/(q+1) ≤ 4 / (8*K*(k+1))
  have hdiff_b : Q.abs (b.seq p - b'.seq q) ≤ Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1) := by
    have htri := Q.abs_sub_triangle (b.seq p) (b.seq q) (b'.seq q)
    have h1 := b.reg p q
    have h2 := hb q
    have hinv_p : Q.invNat p ≤ Q.invNat (8 * K * (k + 1) - 1) := Q.invNat_anti (by omega)
    have hinv_q : Q.invNat q ≤ Q.invNat (8 * K * (k + 1) - 1) := Q.invNat_anti (by omega)
    have hsum := Q.le_trans htri (Q.add_le_add (Q.le_trans h1 (Q.add_le_add hinv_p hinv_q))
                                               (Q.le_trans h2 (Q.add_le_add hinv_q hinv_q)))
    have heqv : Q.eqv ((Q.invNat (8 * K * (k + 1) - 1) + Q.invNat (8 * K * (k + 1) - 1)) +
                       (Q.invNat (8 * K * (k + 1) - 1) + Q.invNat (8 * K * (k + 1) - 1)))
                      (Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1)) := by
      let r := 8 * K * (k + 1) - 1 + 1
      change (((1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int) +
               (1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int)) * ((1 * r : Nat) : Int)) =
             ((4 : Int) * 1) * (((r * r) * (r * r) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact Q.le_trans hsum (Q.le_of_eqv heqv)
  have hdiff_a : Q.abs (a.seq p - a'.seq q) ≤ Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1) := by
    have htri := Q.abs_sub_triangle (a.seq p) (a.seq q) (a'.seq q)
    have h1 := a.reg p q
    have h2 := ha q
    have hinv_p : Q.invNat p ≤ Q.invNat (8 * K * (k + 1) - 1) := Q.invNat_anti (by omega)
    have hinv_q : Q.invNat q ≤ Q.invNat (8 * K * (k + 1) - 1) := Q.invNat_anti (by omega)
    have hsum := Q.le_trans htri (Q.add_le_add (Q.le_trans h1 (Q.add_le_add hinv_p hinv_q))
                                               (Q.le_trans h2 (Q.add_le_add hinv_q hinv_q)))
    have heqv : Q.eqv ((Q.invNat (8 * K * (k + 1) - 1) + Q.invNat (8 * K * (k + 1) - 1)) +
                       (Q.invNat (8 * K * (k + 1) - 1) + Q.invNat (8 * K * (k + 1) - 1)))
                      (Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1)) := by
      let r := 8 * K * (k + 1) - 1 + 1
      change (((1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int) +
               (1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int)) * ((1 * r : Nat) : Int)) =
             ((4 : Int) * 1) * (((r * r) * (r * r) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact Q.le_trans hsum (Q.le_of_eqv heqv)
  have hK0 : Q.ofNat 0 ≤ Q.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
  have ht1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right haK (Q.abs_nonneg _))
                         (Q.mul_le_mul_of_nonneg_left hK0 hdiff_b)
  have ht2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hbK)
                         (Q.mul_le_mul_of_nonneg_right hdiff_a hK0)
  have hfin : Q.ofNat K * (Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1)) +
              (Q.ofNat 4 * Q.invNat (8 * K * (k + 1) - 1)) * Q.ofNat K ≤ Q.invNat k := by
    have hsub : 8 * K * (k + 1) - 1 + 1 = 8 * K * (k + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK) (Nat.succ_pos k))
    change (((K : Int) * ((4 : Int) * 1) * (((1 * (8 * K * (k + 1) - 1 + 1)) * 1 : Nat) : Int) +
             ((4 : Int) * 1) * (K : Int) * ((1 * (1 * (8 * K * (k + 1) - 1 + 1)) : Nat) : Int)) * ((k + 1 : Nat) : Int)) ≤
           1 * (((1 * (1 * (8 * K * (k + 1) - 1 + 1))) * ((1 * (8 * K * (k + 1) - 1 + 1)) * 1) : Nat) : Int)
    rw [hsub]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Q.le_trans habs0 (Q.le_trans (Q.add_le_add ht1 ht2) hfin)

theorem not_equiv_exists_sep {a b : RegSeq} (h : ¬ equiv a b) :
    ∃ N : Nat, Q.invNat N + Q.invNat N < Q.abs (a.seq N - b.seq N) := by
  apply Classical.byContradiction
  intro hno
  apply h
  intro n
  apply Classical.byContradiction
  intro hlt
  exact hno ⟨n, Q.lt_of_not_le hlt⟩

theorem lower_bound_of_not_zero {a : RegSeq} (h : ¬ equiv a (ofQ (Q.ofNat 0))) :
    ∃ (N M : Nat), 0 < M ∧ ∀ n : Nat, N ≤ n → Q.invNat (M - 1) ≤ Q.abs (a.seq n) := by
  obtain ⟨k, hk⟩ := not_equiv_exists_sep h
  -- |a.seq k - 0| > 2/(k+1), so |a.seq k| > 2/(k+1)
  have hsub0 : Q.eqv (a.seq k - Q.ofNat 0) (a.seq k) := by
    change ((a.seq k).num * (1 : Int) + (-(0 : Int)) * ((a.seq k).den : Int)) * ((a.seq k).den : Int) =
           (a.seq k).num * (((a.seq k).den * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  have habs_eq : Q.eqv (Q.abs (a.seq k - Q.ofNat 0)) (Q.abs (a.seq k)) := by
    rw [Q.eqv_iff]
    constructor
    · rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv hsub0) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hsub0))) (Q.neg_le_abs_self _)⟩
    · rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv (Q.eqv_symm hsub0)) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv hsub0)) (Q.neg_le_abs_self _)⟩
  have hgt : Q.invNat k + Q.invNat k < Q.abs (a.seq k) :=
    Q.lt_of_lt_of_le hk (Q.le_of_eqv habs_eq)
  -- For n ≥ 2*k + 1: |a_n - a_k| ≤ 1/(2k+2) + 1/(k+1) = 3/(2k+2), so |a_n| ≥ |a_k| - 3/(2k+2) > 1/(2k+2)
  refine ⟨2 * k + 1, 2 * k + 2, by omega, fun n hn => ?_⟩
  have hreg : Q.abs (a.seq k - a.seq n) ≤ Q.invNat k + Q.invNat n := a.reg k n
  have hinv_n : Q.invNat n ≤ Q.invNat (2 * k + 1) := Q.invNat_anti hn
  have hdiff : Q.abs (a.seq k - a.seq n) ≤ Q.invNat k + Q.invNat (2 * k + 1) :=
    Q.le_trans hreg (Q.add_le_add (Q.le_refl _) hinv_n)
  -- |a_k| ≤ |a_k - a_n| + |a_n|
  have htri : Q.abs (a.seq k) ≤ Q.abs (a.seq k - a.seq n) + Q.abs (a.seq n) := by
    have heq : Q.eqv (a.seq k) ((a.seq k - a.seq n) + a.seq n) := by
      change (a.seq k).num * ((((a.seq k).den * (a.seq n).den) * (a.seq n).den : Nat) : Int) =
             (((a.seq k).num * ((a.seq n).den : Int) + (-(a.seq n).num) * ((a.seq k).den : Int)) * ((a.seq n).den : Int) +
              (a.seq n).num * (((a.seq k).den * (a.seq n).den : Nat) : Int)) * ((a.seq k).den : Int)
      simp only [Int.natCast_mul]; grind
    have habs1 : Q.abs (a.seq k) ≤ Q.abs ((a.seq k - a.seq n) + a.seq n) := by
      rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv heq) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heq))) (Q.neg_le_abs_self _)⟩
    exact Q.le_trans habs1 (Q.abs_add_le _ _)
  have h1 : Q.invNat k + Q.invNat k ≤ (Q.invNat k + Q.invNat (2 * k + 1)) + Q.abs (a.seq n) :=
    Q.le_trans (Q.le_of_lt hgt) (Q.le_trans htri (Q.add_le_add hdiff (Q.le_refl _)))
  have h2 : Q.eqv (Q.invNat (2 * k + 2 - 1) + (Q.invNat k + Q.invNat (2 * k + 1)))
                  (Q.invNat k + Q.invNat k) := by
    have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
    rw [hsub]
    change (1 * (((k + 1) * (2 * k + 1 + 1) : Nat) : Int) +
            (1 * ((2 * k + 1 + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * ((2 * k + 1 + 1 : Nat) : Int)) *
           (((k + 1) * (k + 1) : Nat) : Int) =
           (1 * ((k + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) *
           (((2 * k + 1 + 1) * ((k + 1) * (2 * k + 1 + 1)) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  have h3 : Q.invNat (2 * k + 2 - 1) + (Q.invNat k + Q.invNat (2 * k + 1)) ≤
            Q.abs (a.seq n) + (Q.invNat k + Q.invNat (2 * k + 1)) :=
    Q.le_trans (Q.le_of_eqv h2) (Q.le_trans h1 (Q.le_of_eqv (Q.add_comm_eqv _ _)))
  exact (Q.add_le_add_iff_right _ _ _).mp h3

noncomputable def inv (a : RegSeq) (h : ¬ equiv a (ofQ (Q.ofNat 0))) : RegSeq :=
  let ex := lower_bound_of_not_zero h
  let N := Classical.choose ex
  let hN := Classical.choose_spec ex
  let M := Classical.choose hN
  let hM := Classical.choose_spec hN
  { seq := fun n =>
      let idx := max N (M * M * (n + 1) - 1)
      have hidx : N ≤ idx := Nat.le_max_left _ _
      have hlb : Q.invNat (M - 1) ≤ Q.abs (a.seq idx) := hM.2 idx hidx
      have hnz : (a.seq idx).num ≠ 0 := by
        intro hz
        have hpos : Q.ofNat 0 < Q.invNat (M - 1) := Q.invNat_pos (M - 1)
        have hlt := Q.lt_of_lt_of_le hpos hlb
        change (0 : Int) * ((a.seq idx).den : Int) < ((a.seq idx).num.natAbs : Int) * (1 : Int) at hlt
        rw [hz] at hlt; simp at hlt
      Q.inv (a.seq idx) hnz
    reg := fun m n => by
      dsimp only
      let pm := max N (M * M * (m + 1) - 1)
      let pn := max N (M * M * (n + 1) - 1)
      have hlb_m : Q.invNat (M - 1) ≤ Q.abs (a.seq pm) := hM.2 pm (Nat.le_max_left _ _)
      have hlb_n : Q.invNat (M - 1) ≤ Q.abs (a.seq pn) := hM.2 pn (Nat.le_max_left _ _)
      have hnz_m : (a.seq pm).num ≠ 0 := by
        intro hz
        have hlt := Q.lt_of_lt_of_le (Q.invNat_pos (M - 1)) hlb_m
        change (0 : Int) * ((a.seq pm).den : Int) < ((a.seq pm).num.natAbs : Int) * (1 : Int) at hlt
        rw [hz] at hlt; simp at hlt
      have hnz_n : (a.seq pn).num ≠ 0 := by
        intro hz
        have hlt := Q.lt_of_lt_of_le (Q.invNat_pos (M - 1)) hlb_n
        change (0 : Int) * ((a.seq pn).den : Int) < ((a.seq pn).num.natAbs : Int) * (1 : Int) at hlt
        rw [hz] at hlt; simp at hlt
      let xm := Q.inv (a.seq pm) hnz_m
      let xn := Q.inv (a.seq pn) hnz_n
      change Q.abs (xm - xn) ≤ Q.invNat m + Q.invNat n
      have hxm : Q.eqv (a.seq pm * xm) (Q.ofNat 1) := Q.mul_inv_eqv (a.seq pm) hnz_m
      have hxn : Q.eqv (a.seq pn * xn) (Q.ofNat 1) := Q.mul_inv_eqv (a.seq pn) hnz_n
      have hdiff_eqv : Q.eqv (xm - xn) (xm * xn * (a.seq pn - a.seq pm)) := by
        change ((a.seq pm).num * xm.num) * (1 : Int) = (1 : Int) * (((a.seq pm).den * xm.den : Nat) : Int) at hxm
        change ((a.seq pn).num * xn.num) * (1 : Int) = (1 : Int) * (((a.seq pn).den * xn.den : Nat) : Int) at hxn
        change (xm.num * (xn.den : Int) + (-xn.num) * (xm.den : Int)) *
               ((((xm.den * xn.den) * ((a.seq pn).den * (a.seq pm).den) : Nat) : Int)) =
               ((xm.num * xn.num) * ((a.seq pn).num * ((a.seq pm).den : Int) + (-(a.seq pm).num) * ((a.seq pn).den : Int))) *
               ((xm.den * xn.den : Nat) : Int)
        simp only [Int.natCast_mul] at *; grind
      have habs_le : Q.abs (xm - xn) ≤ Q.abs xm * Q.abs xn * Q.abs (a.seq pn - a.seq pm) := by
        have h1 : Q.abs (xm - xn) ≤ Q.abs (xm * xn * (a.seq pn - a.seq pm)) := by
          rw [Q.abs_le_iff]
          exact ⟨Q.le_trans (Q.le_of_eqv hdiff_eqv) (Q.le_abs_self _),
                 Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hdiff_eqv))) (Q.neg_le_abs_self _)⟩
        have h2 : Q.eqv (Q.abs (xm * xn * (a.seq pn - a.seq pm)))
                        (Q.abs xm * Q.abs xn * Q.abs (a.seq pn - a.seq pm)) := by
          have e1 := Q.abs_mul (xm * xn) (a.seq pn - a.seq pm)
          have e2 := Q.abs_mul xm xn
          change ((xm * xn).num.natAbs : Int) * ((xm.den * xn.den : Nat) : Int) =
                 ((xm.num.natAbs : Int) * (xn.num.natAbs : Int)) * (((xm * xn).den : Nat) : Int) at e2
          exact Q.eqv_trans e1 (by
            change (((xm * xn).num.natAbs : Int) * ((a.seq pn - a.seq pm).num.natAbs : Int)) *
                   ((((xm.den * xn.den) * (a.seq pn - a.seq pm).den : Nat) : Int)) =
                   (((xm.num.natAbs : Int) * (xn.num.natAbs : Int)) * ((a.seq pn - a.seq pm).num.natAbs : Int)) *
                   ((((xm * xn).den * (a.seq pn - a.seq pm).den : Nat) : Int))
            simp only [Int.natCast_mul] at *; grind)
        exact Q.le_trans h1 (Q.le_of_eqv h2)
      have hbm : Q.abs xm ≤ Q.ofNat M := Q.abs_inv_le hnz_m hM.1 hlb_m
      have hbn : Q.abs xn ≤ Q.ofNat M := Q.abs_inv_le hnz_n hM.1 hlb_n
      have hM0 : Q.ofNat 0 ≤ Q.ofNat M := by change (0 : Int) * 1 ≤ (M : Int) * 1; omega
      have hprod : Q.abs xm * Q.abs xn ≤ Q.ofNat M * Q.ofNat M :=
        Q.le_trans (Q.mul_le_mul_of_nonneg_right hbm (Q.abs_nonneg _))
                   (Q.mul_le_mul_of_nonneg_left hM0 hbn)
      have hreg : Q.abs (a.seq pn - a.seq pm) ≤ Q.invNat pn + Q.invNat pm := a.reg pn pm
      have hpm_ge : M * M * (m + 1) ≤ pm + 1 := by
        have hpos : 0 < M * M * (m + 1) := Nat.mul_pos (Nat.mul_pos hM.1 hM.1) (Nat.succ_pos m)
        have hle : M * M * (m + 1) - 1 ≤ pm := Nat.le_max_right _ _
        omega
      have hpn_ge : M * M * (n + 1) ≤ pn + 1 := by
        have hpos : 0 < M * M * (n + 1) := Nat.mul_pos (Nat.mul_pos hM.1 hM.1) (Nat.succ_pos n)
        have hle : M * M * (n + 1) - 1 ≤ pn := Nat.le_max_right _ _
        omega
      have hMM0 : Q.ofNat 0 ≤ Q.ofNat M * Q.ofNat M := by
        change (0 : Int) * ((1 * 1 : Nat) : Int) ≤ ((M : Int) * (M : Int)) * (1 : Int)
        have := Int.mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg M); omega
      have hbound := Q.le_trans (Q.mul_le_mul_of_nonneg_right hprod (Q.abs_nonneg _))
                                (Q.mul_le_mul_of_nonneg_left hMM0 hreg)
      have hfin : Q.ofNat M * Q.ofNat M * (Q.invNat pn + Q.invNat pm) ≤ Q.invNat m + Q.invNat n := by
        change (((M : Int) * (M : Int)) * (1 * ((pm + 1 : Nat) : Int) + 1 * ((pn + 1 : Nat) : Int))) *
               (((m + 1) * (n + 1) : Nat) : Int) ≤
               (1 * ((n + 1 : Nat) : Int) + 1 * ((m + 1 : Nat) : Int)) *
               (((1 * 1) * ((pn + 1) * (pm + 1)) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        have h1 : ((M : Int) * (M : Int)) * ((m : Int) + 1) ≤ (pm : Int) + 1 := by
          have := Int.ofNat_le.mpr hpm_ge
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at this; exact this
        have h2 : ((M : Int) * (M : Int)) * ((n : Int) + 1) ≤ (pn : Int) + 1 := by
          have := Int.ofNat_le.mpr hpn_ge
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at this; exact this
        have hpm_pos : (0 : Int) ≤ (pm : Int) + 1 := by omega
        have hpn_pos : (0 : Int) ≤ (pn : Int) + 1 := by omega
        have hm_pos : (0 : Int) ≤ (m : Int) + 1 := by omega
        have hn_pos : (0 : Int) ≤ (n : Int) + 1 := by omega
        have t1 := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg hm_pos hpm_pos)
        have t2 := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg hn_pos hpn_pos)
        -- t1 : M^2*(n+1)*(m+1)*(pm+1) ≤ (pn+1)*(m+1)*(pm+1)
        -- t2 : M^2*(m+1)*(n+1)*(pn+1) ≤ (pm+1)*(n+1)*(pn+1)
        grind
      exact Q.le_trans habs_le (Q.le_trans hbound hfin) }

theorem mul_inv_cancel_reg (a : RegSeq) (h : ¬ equiv a (ofQ (Q.ofNat 0))) :
    equiv (mul a (inv a h)) (ofQ (Q.ofNat 1)) := by
  apply eq_of_approx
  intro k
  let b := inv a h
  let K := max (bound a) (bound b)
  have hK : 0 < K := Nat.lt_of_lt_of_le (bound_pos a) (Nat.le_max_left _ _)
  let ex := lower_bound_of_not_zero h
  let N := Classical.choose ex
  let hN := Classical.choose_spec ex
  let M := Classical.choose hN
  let hM := Classical.choose_spec hN
  refine ⟨max N (2 * M * (k + 1)), fun n hn => ?_⟩
  let p := 2 * K * (n + 1) - 1
  let q := max N (M * M * (p + 1) - 1)
  have hp_eq : p + 1 = 2 * K * (n + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK) (Nat.succ_pos n))
  have hlb_q : Q.invNat (M - 1) ≤ Q.abs (a.seq q) := hM.2 q (Nat.le_max_left _ _)
  have hnz_q : (a.seq q).num ≠ 0 := by
    intro hz
    have hlt := Q.lt_of_lt_of_le (Q.invNat_pos (M - 1)) hlb_q
    change (0 : Int) * ((a.seq q).den : Int) < ((a.seq q).num.natAbs : Int) * (1 : Int) at hlt
    rw [hz] at hlt; simp at hlt
  let xq := Q.inv (a.seq q) hnz_q
  change Q.abs (a.seq p * xq - Q.ofNat 1) ≤ Q.invNat k
  -- a_p * xq - 1 = (a_p - a_q) * xq
  have hxq : Q.eqv (a.seq q * xq) (Q.ofNat 1) := Q.mul_inv_eqv (a.seq q) hnz_q
  have hdiff : Q.eqv (a.seq p * xq - Q.ofNat 1) ((a.seq p - a.seq q) * xq) := by
    change ((a.seq q).num * xq.num) * (1 : Int) = (1 : Int) * (((a.seq q).den * xq.den : Nat) : Int) at hxq
    change (((a.seq p).num * xq.num) * (1 : Int) + (-(1 : Int)) * (((a.seq p).den * xq.den : Nat) : Int)) *
           ((((a.seq p).den * (a.seq q).den) * xq.den : Nat) : Int) =
           (((a.seq p).num * ((a.seq q).den : Int) + (-(a.seq q).num) * ((a.seq p).den : Int)) * xq.num) *
           ((((a.seq p).den * xq.den) * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one] at *; grind
  have habs : Q.abs (a.seq p * xq - Q.ofNat 1) ≤ Q.abs (a.seq p - a.seq q) * Q.abs xq := by
    have h1 : Q.abs (a.seq p * xq - Q.ofNat 1) ≤ Q.abs ((a.seq p - a.seq q) * xq) := by
      rw [Q.abs_le_iff]
      exact ⟨Q.le_trans (Q.le_of_eqv hdiff) (Q.le_abs_self _),
             Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hdiff))) (Q.neg_le_abs_self _)⟩
    exact Q.le_trans h1 (Q.le_of_eqv (Q.abs_mul _ _))
  have hreg : Q.abs (a.seq p - a.seq q) ≤ Q.invNat p + Q.invNat q := a.reg p q
  have hbq : Q.abs xq ≤ Q.ofNat M := Q.abs_inv_le hnz_q hM.1 hlb_q
  have hM0 : Q.ofNat 0 ≤ Q.ofNat M := by change (0 : Int) * 1 ≤ (M : Int) * 1; omega
  have hbd := Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hbq)
                         (Q.mul_le_mul_of_nonneg_right hreg hM0)
  have hp_ge : 2 * M * (k + 1) ≤ p + 1 := by
    rw [hp_eq]
    have hn2 : 2 * M * (k + 1) ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
    have h1 : 1 * (2 * M * (k + 1)) ≤ (2 * K) * (n + 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hq_ge : 2 * M * (k + 1) ≤ q + 1 := by
    have hpos : 0 < M * M * (p + 1) := Nat.mul_pos (Nat.mul_pos hM.1 hM.1) (Nat.succ_pos p)
    have hle : M * M * (p + 1) - 1 ≤ q := Nat.le_max_right _ _
    have h1 : 1 * (p + 1) ≤ (M * M) * (p + 1) := Nat.mul_le_mul_right (p + 1) (Nat.mul_pos hM.1 hM.1)
    omega
  have hinv_p : Q.invNat p ≤ Q.invNat (2 * M * (k + 1) - 1) := Q.invNat_anti (by omega)
  have hinv_q : Q.invNat q ≤ Q.invNat (2 * M * (k + 1) - 1) := Q.invNat_anti (by omega)
  have hfin : (Q.invNat (2 * M * (k + 1) - 1) + Q.invNat (2 * M * (k + 1) - 1)) * Q.ofNat M ≤ Q.invNat k := by
    have hsub : 2 * M * (k + 1) - 1 + 1 = 2 * M * (k + 1) :=
      Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hM.1) (Nat.succ_pos k))
    let r := 2 * M * (k + 1) - 1 + 1
    change ((1 * (r : Int) + 1 * (r : Int)) * (M : Int)) * ((k + 1 : Nat) : Int) ≤
           1 * (((r * r) * 1 : Nat) : Int)
    have hr : r = 2 * M * (k + 1) := hsub
    rw [hr]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Q.le_trans habs (Q.le_trans hbd (Q.le_trans (Q.mul_le_mul_of_nonneg_right (Q.add_le_add hinv_p hinv_q) hM0) hfin))

end RegSeq

/-! ## Section 3: Complete Ordered Field Real -/

def Real : Type := Quotient RegSeq.setoid

namespace Real

def ofQ (q : Q) : Real := Quotient.mk RegSeq.setoid (RegSeq.ofQ q)
def ofNat (n : Nat) : Real := ofQ (Q.ofNat n)
def ofInt (z : Int) : Real := ofQ (Q.ofInt z)

def add : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk RegSeq.setoid (RegSeq.add a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RegSeq.add_respect ha hb))

def neg : Real → Real :=
  Quotient.lift (fun a => Quotient.mk RegSeq.setoid (RegSeq.neg a))
    (fun _ _ ha => Quotient.sound (RegSeq.neg_respect ha))

def sub (x y : Real) : Real := add x (neg y)

def mul : Real → Real → Real :=
  Quotient.lift₂ (fun a b => Quotient.mk RegSeq.setoid (RegSeq.mul a b))
    (fun _ _ _ _ ha hb => Quotient.sound (RegSeq.mul_respect ha hb))

def abs : Real → Real :=
  Quotient.lift (fun a => Quotient.mk RegSeq.setoid (RegSeq.abs a))
    (fun _ _ ha => Quotient.sound (RegSeq.abs_respect ha))

def le : Real → Real → Prop :=
  Quotient.lift₂ RegSeq.le
    (fun _ _ _ _ ha hb => propext ⟨RegSeq.le_respect ha hb, RegSeq.le_respect (RegSeq.equiv_symm ha) (RegSeq.equiv_symm hb)⟩)

def lt (x y : Real) : Prop := le x y ∧ x ≠ y

instance : Zero Real := ⟨ofNat 0⟩
instance : One Real := ⟨ofNat 1⟩
instance : Add Real := ⟨add⟩
instance : Neg Real := ⟨neg⟩
instance : Sub Real := ⟨sub⟩
instance : Mul Real := ⟨mul⟩
instance : LE Real := ⟨le⟩
instance : LT Real := ⟨lt⟩
instance : OfNat Real n := ⟨ofNat n⟩

noncomputable def inv (x : Real) : Real :=
  open Classical in
  if h : ∃ y : Real, x * y = 1 then Classical.choose h else 0

noncomputable def div (x y : Real) : Real := x * inv y
noncomputable instance : Div Real := ⟨div⟩

def pow (x : Real) : Nat → Real
  | 0 => 1
  | n + 1 => pow x n * x

instance : HPow Real Nat Real := ⟨pow⟩

theorem le_refl (x : Real) : x ≤ x := by
  induction x using Quotient.ind with
  | _ a => exact RegSeq.le_refl a

theorem le_trans {x y z : Real} (h1 : x ≤ y) (h2 : y ≤ z) : x ≤ z := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      induction z using Quotient.ind with
      | _ c => exact RegSeq.le_trans h1 h2

theorem le_antisymm {x y : Real} (h1 : x ≤ y) (h2 : y ≤ x) : x = y := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b => exact Quotient.sound ((RegSeq.equiv_iff_le_and_le a b).mpr ⟨h1, h2⟩)

theorem le_total (x y : Real) : x ≤ y ∨ y ≤ x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      by_cases h : RegSeq.le a b
      · exact Or.inl h
      · right
        have hex : ∃ N : Nat, b.seq N + (Q.invNat N + Q.invNat N) < a.seq N := by
          apply Classical.byContradiction
          intro hno
          apply h
          intro n
          apply Classical.byContradiction
          intro hlt
          exact hno ⟨n, Q.lt_of_not_le hlt⟩
        obtain ⟨N, hN⟩ := hex
        intro n
        have h1 : b.seq n ≤ b.seq N + (Q.invNat n + Q.invNat N) :=
          Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) (b.reg n N))
        have h2 : a.seq N ≤ a.seq n + (Q.invNat N + Q.invNat n) :=
          Q.le_add_of_sub_le (Q.le_trans (Q.le_abs_self _) (a.reg N n))
        have h3 : b.seq N + (Q.invNat N + Q.invNat N) ≤ a.seq n + (Q.invNat N + Q.invNat n) :=
          Q.le_trans (Q.le_of_lt hN) h2
        have h4 : b.seq n + (Q.invNat N + Q.invNat N) ≤
                  (a.seq n + (Q.invNat N + Q.invNat n)) + (Q.invNat n + Q.invNat N) := by
          have t1 := Q.add_le_add h1 (Q.le_refl (Q.invNat N + Q.invNat N))
          have e1 : Q.eqv ((b.seq N + (Q.invNat n + Q.invNat N)) + (Q.invNat N + Q.invNat N))
                          ((b.seq N + (Q.invNat N + Q.invNat N)) + (Q.invNat n + Q.invNat N)) := by
            exact Q.eqv_trans (Q.add_assoc_eqv _ _ _)
              (Q.eqv_trans (by
                have ec := Q.add_comm_eqv (Q.invNat n + Q.invNat N) (Q.invNat N + Q.invNat N)
                exact (Q.eqv_iff _ _).mpr ⟨Q.add_le_add (Q.le_refl _) (Q.le_of_eqv ec),
                                            Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (Q.eqv_symm ec))⟩)
                (Q.eqv_symm (Q.add_assoc_eqv _ _ _)))
          exact Q.le_trans t1 (Q.le_trans (Q.le_of_eqv e1) (Q.add_le_add h3 (Q.le_refl _)))
        have eR : Q.eqv ((a.seq n + (Q.invNat N + Q.invNat n)) + (Q.invNat n + Q.invNat N))
                        ((a.seq n + (Q.invNat n + Q.invNat n)) + (Q.invNat N + Q.invNat N)) := by
          change (((a.seq n).num * (((N + 1) * (n + 1) : Nat) : Int) +
                   (1 * ((n + 1 : Nat) : Int) + 1 * ((N + 1 : Nat) : Int)) * ((a.seq n).den : Int)) *
                  (((n + 1) * (N + 1) : Nat) : Int) +
                  (1 * ((N + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * (((a.seq n).den * ((N + 1) * (n + 1)) : Nat) : Int)) *
                 ((((a.seq n).den * ((n + 1) * (n + 1))) * ((N + 1) * (N + 1)) : Nat) : Int) =
                 (((a.seq n).num * (((n + 1) * (n + 1) : Nat) : Int) +
                   (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((a.seq n).den : Int)) *
                  (((N + 1) * (N + 1) : Nat) : Int) +
                  (1 * ((N + 1 : Nat) : Int) + 1 * ((N + 1 : Nat) : Int)) * (((a.seq n).den * ((n + 1) * (n + 1)) : Nat) : Int)) *
                 ((((a.seq n).den * ((N + 1) * (n + 1))) * ((n + 1) * (N + 1)) : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact (Q.add_le_add_iff_right _ _ _).mp (Q.le_trans h4 (Q.le_of_eqv eR))

theorem add_comm (x y : Real) : x + y = y + x := by
  induction x using Quotient.ind with
  | _ a =>
    induction y using Quotient.ind with
    | _ b =>
      apply Quotient.sound
      apply RegSeq.eq_of_approx
      intro k
      refine ⟨0, fun n _ => ?_⟩
      have heq := Q.add_comm_eqv (a.seq (2 * n + 1)) (b.seq (2 * n + 1))
      have h0 : Q.abs (a.seq (2 * n + 1) + b.seq (2 * n + 1) - (b.seq (2 * n + 1) + a.seq (2 * n + 1))) ≤ Q.ofNat 0 := by
        rw [Q.abs_le_iff]
        constructor
        · exact Q.sub_le_of_le_add (Q.le_trans (Q.le_of_eqv heq) (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))))
        · have hsub := Q.sub_le_of_le_add (Q.le_trans (Q.le_of_eqv (Q.eqv_symm heq)) (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))))
          have he : Q.eqv (-(a.seq (2 * n + 1) + b.seq (2 * n + 1) - (b.seq (2 * n + 1) + a.seq (2 * n + 1))))
                          (b.seq (2 * n + 1) + a.seq (2 * n + 1) - (a.seq (2 * n + 1) + b.seq (2 * n + 1))) := by
            let u := a.seq (2 * n + 1) + b.seq (2 * n + 1)
            let v := b.seq (2 * n + 1) + a.seq (2 * n + 1)
            change (-(u.num * (v.den : Int) + (-v.num) * (u.den : Int))) * ((v.den * u.den : Nat) : Int) =
                   (v.num * (u.den : Int) + (-u.num) * (v.den : Int)) * ((u.den * v.den : Nat) : Int)
            rw [Nat.mul_comm v.den u.den]; grind
          exact Q.le_trans (Q.le_of_eqv he) hsub
      exact Q.le_trans h0 (Q.invNat_nonneg k)

private theorem q_abs_sub_zero {x y : Q} (h : Q.eqv x y) : Q.abs (x - y) ≤ Q.ofNat 0 := by
  rw [Q.abs_le_iff]
  constructor
  · exact Q.sub_le_of_le_add (Q.le_trans (Q.le_of_eqv h) (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))))
  · have hsub := Q.sub_le_of_le_add (Q.le_trans (Q.le_of_eqv (Q.eqv_symm h)) (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))))
    have he : Q.eqv (-(x - y)) (y - x) := by
      change (-(x.num * (y.den : Int) + (-y.num) * (x.den : Int))) * ((y.den * x.den : Nat) : Int) =
             (y.num * (x.den : Int) + (-x.num) * (y.den : Int)) * ((x.den * y.den : Nat) : Int)
      rw [Nat.mul_comm y.den x.den]; grind
    exact Q.le_trans (Q.le_of_eqv he) hsub

private theorem q_abs_add_sub_add (x1 y1 x2 y2 : Q) :
    Q.abs ((x1 + y1) - (x2 + y2)) ≤ Q.abs (x1 - x2) + Q.abs (y1 - y2) := by
  have heqv : Q.eqv ((x1 + y1) - (x2 + y2)) ((x1 - x2) + (y1 - y2)) := by
    change ((x1.num * (y1.den : Int) + y1.num * (x1.den : Int)) * ((x2.den * y2.den : Nat) : Int) +
            (-(x2.num * (y2.den : Int) + y2.num * (x2.den : Int))) * ((x1.den * y1.den : Nat) : Int)) *
           (((x1.den * x2.den) * (y1.den * y2.den) : Nat) : Int) =
           ((x1.num * (x2.den : Int) + (-x2.num) * (x1.den : Int)) * ((y1.den * y2.den : Nat) : Int) +
            (y1.num * (y2.den : Int) + (-y2.num) * (y1.den : Int)) * ((x1.den * x2.den : Nat) : Int)) *
           (((x1.den * y1.den) * (x2.den * y2.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have habs : Q.abs ((x1 + y1) - (x2 + y2)) ≤ Q.abs ((x1 - x2) + (y1 - y2)) := by
    rw [Q.abs_le_iff]
    exact ⟨Q.le_trans (Q.le_of_eqv heqv) (Q.le_abs_self _),
           Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm heqv))) (Q.neg_le_abs_self _)⟩
  exact Q.le_trans habs (Q.abs_add_le _ _)

private theorem q_abs_mul_sub_mul (x1 y1 x2 y2 : Q) :
    Q.abs (x1 * y1 - x2 * y2) ≤ Q.abs x1 * Q.abs (y1 - y2) + Q.abs (x1 - x2) * Q.abs y2 := by
  have hsplit : Q.eqv (x1 * y1 - x2 * y2) (x1 * (y1 - y2) + (x1 - x2) * y2) := by
    change ((x1.num * y1.num) * ((x2.den * y2.den : Nat) : Int) +
            (-(x2.num * y2.num)) * ((x1.den * y1.den : Nat) : Int)) *
           (((x1.den * (y1.den * y2.den)) * ((x1.den * x2.den) * y2.den) : Nat) : Int) =
           ((x1.num * (y1.num * (y2.den : Int) + (-y2.num) * (y1.den : Int))) *
            (((x1.den * x2.den) * y2.den : Nat) : Int) +
            ((x1.num * (x2.den : Int) + (-x2.num) * (x1.den : Int)) * y2.num) *
            ((x1.den * (y1.den * y2.den) : Nat) : Int)) *
           (((x1.den * y1.den) * (x2.den * y2.den) : Nat) : Int)
    simp only [Int.natCast_mul]; grind
  have hle : Q.abs (x1 * y1 - x2 * y2) ≤ Q.abs (x1 * (y1 - y2) + (x1 - x2) * y2) := by
    rw [Q.abs_le_iff]
    exact ⟨Q.le_trans (Q.le_of_eqv hsplit) (Q.le_abs_self _),
           Q.le_trans (Q.neg_le_neg (Q.le_of_eqv (Q.eqv_symm hsplit))) (Q.neg_le_abs_self _)⟩
  exact Q.le_trans hle (Q.le_trans (Q.abs_add_le _ _)
    (Q.add_le_add (Q.le_of_eqv (Q.abs_mul _ _)) (Q.le_of_eqv (Q.abs_mul _ _))))

private theorem q_invNat_mul_le (C k n : Nat) (h : C * (k + 1) ≤ n + 1) :
    Q.ofNat C * Q.invNat n ≤ Q.invNat k := by
  change ((C : Int) * 1) * ((k + 1 : Nat) : Int) ≤ (1 : Int) * ((1 * (n + 1) : Nat) : Int)
  have hi := Int.ofNat_le.mpr h
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hi ⊢; grind

private theorem reg_shift_le (a : RegSeq) {p q r : Nat} (hp : r ≤ p) (hq : r ≤ q) :
    Q.abs (a.seq p - a.seq q) ≤ Q.ofNat 2 * Q.invNat r := by
  have h1 := Q.le_trans (a.reg p q) (Q.add_le_add (Q.invNat_anti hp) (Q.invNat_anti hq))
  have heq : Q.eqv (Q.invNat r + Q.invNat r) (Q.ofNat 2 * Q.invNat r) := by
    change (1 * ((r + 1 : Nat) : Int) + 1 * ((r + 1 : Nat) : Int)) * ((1 * (r + 1) : Nat) : Int) =
           ((2 : Int) * 1) * (((r + 1) * (r + 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Q.le_trans h1 (Q.le_of_eqv heq)

private theorem q_ofNat_add_mul_invNat (A B r : Nat) :
    Q.eqv (Q.ofNat A * Q.invNat r + Q.ofNat B * Q.invNat r) (Q.ofNat (A + B) * Q.invNat r) := by
  change (((A : Int) * 1) * ((1 * (r + 1) : Nat) : Int) + ((B : Int) * 1) * ((1 * (r + 1) : Nat) : Int)) *
         ((1 * (r + 1) : Nat) : Int) =
         (((A + B : Nat) : Int) * 1) * (((1 * (r + 1)) * (1 * (r + 1)) : Nat) : Int)
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind

theorem add_assoc (x y z : Real) : (x + y) + z = x + (y + z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨6 * (k + 1), fun n hn => ?_⟩
  let p := 2 * n + 1
  let q := 2 * p + 1
  have h1 : Q.abs (((a.seq q + b.seq q) + c.seq p) - (a.seq p + (b.seq q + c.seq q))) ≤
            Q.abs (((a.seq q + b.seq q) + c.seq p) - ((a.seq p + b.seq q) + c.seq q)) := by
    have heq := Q.add_assoc_eqv (a.seq p) (b.seq q) (c.seq q)
    have htri := Q.abs_sub_triangle ((a.seq q + b.seq q) + c.seq p) ((a.seq p + b.seq q) + c.seq q) (a.seq p + (b.seq q + c.seq q))
    have hz := q_abs_sub_zero heq
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_refl _) hz) (Q.le_of_eqv (Q.add_zero_eqv _)))
  have h2 := q_abs_add_sub_add (a.seq q + b.seq q) (c.seq p) (a.seq p + b.seq q) (c.seq q)
  have h3 := q_abs_add_sub_add (a.seq q) (b.seq q) (a.seq p) (b.seq q)
  have hb0 : Q.abs (b.seq q - b.seq q) ≤ Q.ofNat 0 := q_abs_sub_zero (Q.eqv_refl _)
  have ha := reg_shift_le a (p := q) (q := p) (r := n) (by omega) (by omega)
  have hc := reg_shift_le c (p := p) (q := q) (r := n) (by omega) (by omega)
  have h4 : Q.abs (a.seq q - a.seq p) + Q.abs (b.seq q - b.seq q) ≤ Q.ofNat 2 * Q.invNat n :=
    Q.le_trans (Q.add_le_add ha hb0) (Q.le_of_eqv (Q.add_zero_eqv _))
  have hsum : Q.abs (((a.seq q + b.seq q) + c.seq p) - (a.seq p + (b.seq q + c.seq q))) ≤
              Q.ofNat 4 * Q.invNat n :=
    Q.le_trans h1 (Q.le_trans h2 (Q.le_trans (Q.add_le_add (Q.le_trans h3 h4) hc) (Q.le_of_eqv (q_ofNat_add_mul_invNat 2 2 n))))
  exact Q.le_trans hsum (q_invNat_mul_le 4 k n (by omega))

theorem add_zero (x : Real) : x + 0 = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨2 * (k + 1), fun n hn => ?_⟩
  have htri := Q.abs_sub_triangle (a.seq (2 * n + 1) + Q.ofNat 0) (a.seq (2 * n + 1)) (a.seq n)
  have hz := q_abs_sub_zero (Q.add_zero_eqv (a.seq (2 * n + 1)))
  have ha := reg_shift_le a (p := 2 * n + 1) (q := n) (r := n) (by omega) (by omega)
  have h1 : Q.abs (a.seq (2 * n + 1) + Q.ofNat 0 - a.seq n) ≤ Q.ofNat 2 * Q.invNat n := by
    have := Q.le_trans htri (Q.add_le_add hz ha)
    exact Q.le_trans this (Q.le_trans (Q.le_of_eqv (Q.add_comm_eqv _ _)) (Q.le_of_eqv (Q.add_zero_eqv _)))
  exact Q.le_trans h1 (q_invNat_mul_le 2 k n (by omega))

theorem zero_add (x : Real) : 0 + x = x := by rw [add_comm, add_zero]

theorem add_neg_cancel (x : Real) : x + (-x) = 0 := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨0, fun n _ => ?_⟩
  exact Q.le_trans (q_abs_sub_zero (Q.add_neg_eqv (a.seq (2 * n + 1)))) (Q.invNat_nonneg k)

theorem neg_add_cancel (x : Real) : (-x) + x = 0 := by rw [add_comm, add_neg_cancel]

theorem mul_comm (x y : Real) : x * y = y * x := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨0, fun n _ => ?_⟩
  have hmax : max (RegSeq.bound a) (RegSeq.bound b) = max (RegSeq.bound b) (RegSeq.bound a) := Nat.max_comm _ _
  dsimp only [RegSeq.mul]
  rw [hmax]
  exact Q.le_trans (q_abs_sub_zero (Q.mul_comm_eqv _ _)) (Q.invNat_nonneg k)

theorem mul_one (x : Real) : x * 1 = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  let K := max (RegSeq.bound a) (RegSeq.bound (RegSeq.ofQ (Q.ofNat 1)))
  have hK : 0 < K := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  refine ⟨2 * (k + 1), fun n hn => ?_⟩
  dsimp only [RegSeq.mul, RegSeq.ofQ]
  let p := 2 * K * (n + 1) - 1
  have hp : n ≤ p := by
    have h1 : 1 * (n + 1) ≤ (2 * K) * (n + 1) := Nat.mul_le_mul_right (n + 1) (by omega)
    omega
  have htri := Q.abs_sub_triangle (a.seq p * Q.ofNat 1) (a.seq p) (a.seq n)
  have hz := q_abs_sub_zero (Q.mul_one_eqv (a.seq p))
  have ha := reg_shift_le a (r := n) hp (Nat.le_refl n)
  have h1 : Q.abs (a.seq p * Q.ofNat 1 - a.seq n) ≤ Q.ofNat 2 * Q.invNat n := by
    have := Q.le_trans htri (Q.add_le_add hz ha)
    exact Q.le_trans this (Q.le_trans (Q.le_of_eqv (Q.add_comm_eqv _ _)) (Q.le_of_eqv (Q.add_zero_eqv _)))
  exact Q.le_trans h1 (q_invNat_mul_le 2 k n (by omega))

theorem one_mul (x : Real) : 1 * x = x := by rw [mul_comm, mul_one]

theorem mul_assoc (x y z : Real) : (x * y) * z = x * (y * z) := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  let K := max (max (RegSeq.bound a) (RegSeq.bound b)) (RegSeq.bound c)
  have hK : 0 < K := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
  have haK : ∀ m, Q.abs (a.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound a m) (by
      have : RegSeq.bound a ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      change ((RegSeq.bound a : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hbK : ∀ m, Q.abs (b.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound b m) (by
      have : RegSeq.bound b ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      change ((RegSeq.bound b : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hcK : ∀ m, Q.abs (c.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound c m) (by
      have : RegSeq.bound c ≤ K := Nat.le_max_right _ _
      change ((RegSeq.bound c : Int)) * 1 ≤ (K : Int) * 1; omega)
  refine ⟨6 * K * K * (k + 1), fun n hn => ?_⟩
  dsimp only [RegSeq.mul]
  let Kab := max (RegSeq.bound a) (RegSeq.bound b)
  let Kbc := max (RegSeq.bound b) (RegSeq.bound c)
  let K1 := max (RegSeq.bound (RegSeq.mul a b)) (RegSeq.bound c)
  let K2 := max (RegSeq.bound a) (RegSeq.bound (RegSeq.mul b c))
  have hKab : 0 < Kab := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  have hKbc : 0 < Kbc := Nat.lt_of_lt_of_le (RegSeq.bound_pos b) (Nat.le_max_left _ _)
  have hK1 : 0 < K1 := Nat.lt_of_lt_of_le (RegSeq.bound_pos c) (Nat.le_max_right _ _)
  have hK2 : 0 < K2 := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  let p1 := 2 * K1 * (n + 1) - 1
  let q1 := 2 * Kab * (p1 + 1) - 1
  let p2 := 2 * K2 * (n + 1) - 1
  let q2 := 2 * Kbc * (p2 + 1) - 1
  have hp1 : n ≤ p1 := by have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ 2 * K1 by omega); omega
  have hq1 : n ≤ q1 := by have := Nat.mul_le_mul_right (p1 + 1) (show 1 ≤ 2 * Kab by omega); omega
  have hp2 : n ≤ p2 := by have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ 2 * K2 by omega); omega
  have hq2 : n ≤ q2 := by have := Nat.mul_le_mul_right (p2 + 1) (show 1 ≤ 2 * Kbc by omega); omega
  -- Compare (a_q1 * b_q1) * c_p1 and a_p2 * (b_q2 * c_q2) via (a_n * b_n) * c_n
  -- Actually simpler: compare directly to (a_q1 * b_q1) * c_p1 vs ((a_p2 * b_q2) * c_q2)
  have h0 : Q.abs (((a.seq q1 * b.seq q1) * c.seq p1) - (a.seq p2 * (b.seq q2 * c.seq q2))) ≤
            Q.abs (((a.seq q1 * b.seq q1) * c.seq p1) - ((a.seq p2 * b.seq q2) * c.seq q2)) := by
    have htri := Q.abs_sub_triangle ((a.seq q1 * b.seq q1) * c.seq p1) ((a.seq p2 * b.seq q2) * c.seq q2) (a.seq p2 * (b.seq q2 * c.seq q2))
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add (Q.le_refl _) (q_abs_sub_zero (Q.mul_assoc_eqv _ _ _))) (Q.le_of_eqv (Q.add_zero_eqv _)))
  have h1 := q_abs_mul_sub_mul (a.seq q1 * b.seq q1) (c.seq p1) (a.seq p2 * b.seq q2) (c.seq q2)
  have h2 := q_abs_mul_sub_mul (a.seq q1) (b.seq q1) (a.seq p2) (b.seq q2)
  have hK0 : Q.ofNat 0 ≤ Q.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
  have hKK0 : Q.ofNat 0 ≤ Q.ofNat K * Q.ofNat K := by
    change (0 : Int) * ((1 * 1 : Nat) : Int) ≤ ((K : Int) * (K : Int)) * 1
    have := Int.mul_nonneg (Int.natCast_nonneg K) (Int.natCast_nonneg K); omega
  have hab_bd : Q.abs (a.seq q1 * b.seq q1) ≤ Q.ofNat K * Q.ofNat K :=
    Q.le_trans (Q.le_of_eqv (Q.abs_mul _ _))
      (Q.le_trans (Q.mul_le_mul_of_nonneg_right (haK q1) (Q.abs_nonneg _))
                  (Q.mul_le_mul_of_nonneg_left hK0 (hbK q1)))
  have ht1 : Q.abs (a.seq q1 * b.seq q1) * Q.abs (c.seq p1 - c.seq q2) ≤
             (Q.ofNat K * Q.ofNat K) * (Q.ofNat 2 * Q.invNat n) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right hab_bd (Q.abs_nonneg _))
               (Q.mul_le_mul_of_nonneg_left hKK0 (reg_shift_le c hp1 hq2))
  have ht2a : Q.abs (a.seq q1) * Q.abs (b.seq q1 - b.seq q2) ≤ Q.ofNat K * (Q.ofNat 2 * Q.invNat n) :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_right (haK q1) (Q.abs_nonneg _))
               (Q.mul_le_mul_of_nonneg_left hK0 (reg_shift_le b hq1 hq2))
  have ht2b : Q.abs (a.seq q1 - a.seq p2) * Q.abs (b.seq q2) ≤ (Q.ofNat 2 * Q.invNat n) * Q.ofNat K :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hbK q2))
               (Q.mul_le_mul_of_nonneg_right (reg_shift_le a hq1 hp2) hK0)
  have ht2_sum : Q.abs (a.seq q1 * b.seq q1 - a.seq p2 * b.seq q2) ≤ Q.ofNat (4 * K) * Q.invNat n := by
    have hbd := Q.le_trans h2 (Q.add_le_add ht2a ht2b)
    have heqv : Q.eqv (Q.ofNat K * (Q.ofNat 2 * Q.invNat n) + (Q.ofNat 2 * Q.invNat n) * Q.ofNat K)
                      (Q.ofNat (4 * K) * Q.invNat n) := by
      change (((K : Int) * ((2 : Int) * 1) * (((1 * (n + 1)) * 1 : Nat) : Int) +
               ((2 : Int) * 1) * (K : Int) * ((1 * (1 * (n + 1)) : Nat) : Int)) * ((1 * (n + 1) : Nat) : Int)) =
             (((4 * K : Nat) : Int) * 1) * (((1 * (1 * (n + 1))) * ((1 * (n + 1)) * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Q.le_trans hbd (Q.le_of_eqv heqv)
  have ht2 : Q.abs (a.seq q1 * b.seq q1 - a.seq p2 * b.seq q2) * Q.abs (c.seq q2) ≤
             (Q.ofNat (4 * K) * Q.invNat n) * Q.ofNat K :=
    Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hcK q2))
               (Q.mul_le_mul_of_nonneg_right ht2_sum hK0)
  have hfin : (Q.ofNat K * Q.ofNat K) * (Q.ofNat 2 * Q.invNat n) +
              (Q.ofNat (4 * K) * Q.invNat n) * Q.ofNat K ≤ Q.ofNat (6 * K * K) * Q.invNat n := by
    change ((((K : Int) * (K : Int)) * ((2 : Int) * 1) * (((1 * (n + 1)) * 1 : Nat) : Int) +
             (((4 * K : Nat) : Int) * 1) * (K : Int) * (((1 * 1) * (1 * (n + 1)) : Nat) : Int)) * ((1 * (n + 1) : Nat) : Int)) ≤
           (((6 * K * K : Nat) : Int) * 1) * ((((1 * 1) * (1 * (n + 1))) * ((1 * (n + 1)) * 1) : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Q.le_trans h0 (Q.le_trans h1 (Q.le_trans (Q.add_le_add ht1 ht2) (Q.le_trans hfin (q_invNat_mul_le (6 * K * K) k n (by omega)))))

theorem left_distrib (x y z : Real) : x * (y + z) = x * y + x * z := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  let K := max (max (RegSeq.bound a) (RegSeq.bound b)) (RegSeq.bound c)
  have hK : 0 < K := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)) (Nat.le_max_left _ _)
  have haK : ∀ m, Q.abs (a.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound a m) (by
      have : RegSeq.bound a ≤ K := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
      change ((RegSeq.bound a : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hbK : ∀ m, Q.abs (b.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound b m) (by
      have : RegSeq.bound b ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      change ((RegSeq.bound b : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hcK : ∀ m, Q.abs (c.seq m) ≤ Q.ofNat K := fun m =>
    Q.le_trans (RegSeq.abs_seq_le_bound c m) (by
      have : RegSeq.bound c ≤ K := Nat.le_max_right _ _
      change ((RegSeq.bound c : Int)) * 1 ≤ (K : Int) * 1; omega)
  refine ⟨8 * K * (k + 1), fun n hn => ?_⟩
  dsimp only [RegSeq.mul, RegSeq.add]
  let K1 := max (RegSeq.bound a) (RegSeq.bound (RegSeq.add b c))
  let Kab := max (RegSeq.bound a) (RegSeq.bound b)
  let Kac := max (RegSeq.bound a) (RegSeq.bound c)
  have hK1 : 0 < K1 := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  have hKab : 0 < Kab := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  have hKac : 0 < Kac := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  let p := 2 * K1 * (n + 1) - 1
  let q := 2 * p + 1
  let r1 := 2 * Kab * (2 * n + 1 + 1) - 1
  let r2 := 2 * Kac * (2 * n + 1 + 1) - 1
  have hp : n ≤ p := by have := Nat.mul_le_mul_right (n + 1) (show 1 ≤ 2 * K1 by omega); omega
  have hq : n ≤ q := by omega
  have hr1 : n ≤ r1 := by have := Nat.mul_le_mul_right (2 * n + 1 + 1) (show 1 ≤ 2 * Kab by omega); omega
  have hr2 : n ≤ r2 := by have := Nat.mul_le_mul_right (2 * n + 1 + 1) (show 1 ≤ 2 * Kac by omega); omega
  have h0 : Q.abs (a.seq p * (b.seq q + c.seq q) - (a.seq r1 * b.seq r1 + a.seq r2 * c.seq r2)) ≤
            Q.abs ((a.seq p * b.seq q + a.seq p * c.seq q) - (a.seq r1 * b.seq r1 + a.seq r2 * c.seq r2)) := by
    have htri := Q.abs_sub_triangle (a.seq p * (b.seq q + c.seq q)) (a.seq p * b.seq q + a.seq p * c.seq q) (a.seq r1 * b.seq r1 + a.seq r2 * c.seq r2)
    have hz := q_abs_sub_zero (Q.left_distrib_eqv (a.seq p) (b.seq q) (c.seq q))
    exact Q.le_trans htri (Q.le_trans (Q.add_le_add hz (Q.le_refl _)) (Q.le_trans (Q.le_of_eqv (Q.add_comm_eqv _ _)) (Q.le_of_eqv (Q.add_zero_eqv _))))
  have h1 := q_abs_add_sub_add (a.seq p * b.seq q) (a.seq p * c.seq q) (a.seq r1 * b.seq r1) (a.seq r2 * c.seq r2)
  have h2a := q_abs_mul_sub_mul (a.seq p) (b.seq q) (a.seq r1) (b.seq r1)
  have h2b := q_abs_mul_sub_mul (a.seq p) (c.seq q) (a.seq r2) (c.seq r2)
  have hK0 : Q.ofNat 0 ≤ Q.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
  have hb1 : Q.abs (a.seq p * b.seq q - a.seq r1 * b.seq r1) ≤ Q.ofNat (4 * K) * Q.invNat n := by
    have t1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (haK p) (Q.abs_nonneg _))
                          (Q.mul_le_mul_of_nonneg_left hK0 (reg_shift_le b hq hr1))
    have t2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hbK r1))
                          (Q.mul_le_mul_of_nonneg_right (reg_shift_le a hp hr1) hK0)
    have heqv : Q.eqv (Q.ofNat K * (Q.ofNat 2 * Q.invNat n) + (Q.ofNat 2 * Q.invNat n) * Q.ofNat K)
                      (Q.ofNat (4 * K) * Q.invNat n) := by
      change (((K : Int) * ((2 : Int) * 1) * (((1 * (n + 1)) * 1 : Nat) : Int) +
               ((2 : Int) * 1) * (K : Int) * ((1 * (1 * (n + 1)) : Nat) : Int)) * ((1 * (n + 1) : Nat) : Int)) =
             (((4 * K : Nat) : Int) * 1) * (((1 * (1 * (n + 1))) * ((1 * (n + 1)) * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Q.le_trans h2a (Q.le_trans (Q.add_le_add t1 t2) (Q.le_of_eqv heqv))
  have hb2 : Q.abs (a.seq p * c.seq q - a.seq r2 * c.seq r2) ≤ Q.ofNat (4 * K) * Q.invNat n := by
    have t1 := Q.le_trans (Q.mul_le_mul_of_nonneg_right (haK p) (Q.abs_nonneg _))
                          (Q.mul_le_mul_of_nonneg_left hK0 (reg_shift_le c hq hr2))
    have t2 := Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) (hcK r2))
                          (Q.mul_le_mul_of_nonneg_right (reg_shift_le a hp hr2) hK0)
    have heqv : Q.eqv (Q.ofNat K * (Q.ofNat 2 * Q.invNat n) + (Q.ofNat 2 * Q.invNat n) * Q.ofNat K)
                      (Q.ofNat (4 * K) * Q.invNat n) := by
      change (((K : Int) * ((2 : Int) * 1) * (((1 * (n + 1)) * 1 : Nat) : Int) +
               ((2 : Int) * 1) * (K : Int) * ((1 * (1 * (n + 1)) : Nat) : Int)) * ((1 * (n + 1) : Nat) : Int)) =
             (((4 * K : Nat) : Int) * 1) * (((1 * (1 * (n + 1))) * ((1 * (n + 1)) * 1) : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Q.le_trans h2b (Q.le_trans (Q.add_le_add t1 t2) (Q.le_of_eqv heqv))
  have hsum : Q.abs (a.seq p * b.seq q - a.seq r1 * b.seq r1) + Q.abs (a.seq p * c.seq q - a.seq r2 * c.seq r2) ≤
              Q.ofNat (8 * K) * Q.invNat n := by
    have := Q.le_trans (Q.add_le_add hb1 hb2) (Q.le_of_eqv (q_ofNat_add_mul_invNat (4 * K) (4 * K) n))
    have h8 : 4 * K + 4 * K = 8 * K := by omega
    rwa [h8] at this
  exact Q.le_trans h0 (Q.le_trans h1 (Q.le_trans hsum (q_invNat_mul_le (8 * K) k n (by omega))))

theorem right_distrib (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem mul_zero (x : Real) : x * 0 = 0 := by
  have h : x * 0 + x * 0 = x * 0 := by rw [← left_distrib, add_zero]
  have h2 : (x * 0 + x * 0) + (-(x * 0)) = x * 0 + (-(x * 0)) := congrArg (· + -(x * 0)) h
  rw [add_assoc, add_neg_cancel, add_zero] at h2
  exact h2

theorem zero_mul (x : Real) : 0 * x = 0 := by rw [mul_comm, mul_zero]

theorem neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  have h : x * y + (-x) * y = 0 := by rw [← right_distrib, add_neg_cancel, zero_mul]
  have h2 : -(x * y) + (x * y + (-x) * y) = -(x * y) + 0 := congrArg (-(x * y) + ·) h
  rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
  exact h2

theorem mul_neg (x y : Real) : x * (-y) = -(x * y) := by rw [mul_comm, neg_mul, mul_comm]

theorem neg_neg (x : Real) : -(-x) = x := by
  have h : -x + (-(-x)) = 0 := add_neg_cancel (-x)
  have h2 : x + (-x + (-(-x))) = x + 0 := congrArg (x + ·) h
  rw [← add_assoc, add_neg_cancel, zero_add, add_zero] at h2
  exact h2

theorem sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

theorem mul_inv_cancel {x : Real} (hx : x ≠ 0) : x * inv x = 1 := by
  have hex : ∃ y : Real, x * y = 1 := by
    induction x using Quotient.ind with
    | _ a =>
      have ha : ¬ RegSeq.equiv a (RegSeq.ofQ (Q.ofNat 0)) := by
        intro heq; exact hx (Quotient.sound heq)
      exact ⟨Quotient.mk RegSeq.setoid (RegSeq.inv a ha), Quotient.sound (RegSeq.mul_inv_cancel_reg a ha)⟩
  unfold inv
  open Classical in
  rw [dite_eq_left]
  exact Classical.choose_spec hex

theorem inv_mul_cancel {x : Real} (hx : x ≠ 0) : inv x * x = 1 := by
  rw [mul_comm]; exact mul_inv_cancel hx

theorem zero_ne_one : (0 : Real) ≠ 1 := by
  intro h
  have h1 : RegSeq.equiv (RegSeq.ofQ (Q.ofNat 0)) (RegSeq.ofQ (Q.ofNat 1)) := Quotient.exact h
  have h2 := h1 3
  change ((0 * (1 : Int) + (-(1 : Int)) * 1).natAbs : Int) * (((3 + 1) * (3 + 1) : Nat) : Int) ≤
         (1 * ((3 + 1 : Nat) : Int) + 1 * ((3 + 1 : Nat) : Int)) * ((1 * 1 : Nat) : Int) at h2
  simp at h2

theorem ofQ_le_iff (p q : Q) : ofQ p ≤ ofQ q ↔ p ≤ q := by
  constructor
  · intro h
    apply Q.le_of_forall_add_invNat_mul 2
    intro k
    have hk := h k
    have heqv : Q.eqv (q + (Q.invNat k + Q.invNat k)) (q + Q.ofNat 2 * Q.invNat k) := by
      have e1 : Q.eqv (Q.invNat k + Q.invNat k) (Q.ofNat 2 * Q.invNat k) := by
        change (1 * ((k + 1 : Nat) : Int) + 1 * ((k + 1 : Nat) : Int)) * ((1 * (k + 1) : Nat) : Int) =
               ((2 : Int) * 1) * (((k + 1) * (k + 1) : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      exact (Q.eqv_iff _ _).mpr ⟨Q.add_le_add (Q.le_refl q) (Q.le_of_eqv e1),
                                  Q.add_le_add (Q.le_refl q) (Q.le_of_eqv (Q.eqv_symm e1))⟩
    exact Q.le_trans hk (Q.le_of_eqv heqv)
  · intro h n
    have h0 : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
      have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
    exact Q.le_trans h (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv q))) (Q.add_le_add (Q.le_refl q) h0))

theorem ofQ_add (p q : Q) : ofQ (p + q) = ofQ p + ofQ q := by
  apply Quotient.sound; exact RegSeq.equiv_refl _

theorem ofQ_neg (p : Q) : ofQ (-p) = -ofQ p := by
  apply Quotient.sound; exact RegSeq.equiv_refl _

theorem ofQ_mul (p q : Q) : ofQ (p * q) = ofQ p * ofQ q := by
  apply Quotient.sound; exact RegSeq.equiv_refl _

theorem zero_lt_one : (0 : Real) < 1 :=
  ⟨(ofQ_le_iff _ _).mpr (by change (0 : Int) * 1 ≤ 1 * 1; omega), zero_ne_one⟩

theorem invNat_pos (k : Nat) : (0 : Real) < ofQ (Q.invNat k) := by
  constructor
  · exact (ofQ_le_iff _ _).mpr (Q.invNat_nonneg k)
  · intro h
    have h1 := (ofQ_le_iff (Q.invNat k) (Q.ofNat 0)).mp (by rw [← h]; exact le_refl 0)
    exact Q.not_le_of_lt (Q.invNat_pos k) h1

theorem add_le_add {x y z w : Real} (h1 : x ≤ y) (h2 : z ≤ w) : x + z ≤ y + w := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  induction z using Quotient.ind with | _ c =>
  induction w using Quotient.ind with | _ d =>
  intro n
  have ha := h1 (2 * n + 1)
  have hc := h2 (2 * n + 1)
  have hsum := Q.add_le_add ha hc
  have heqv : Q.eqv
      ((b.seq (2 * n + 1) + (Q.invNat (2 * n + 1) + Q.invNat (2 * n + 1))) +
       (d.seq (2 * n + 1) + (Q.invNat (2 * n + 1) + Q.invNat (2 * n + 1))))
      ((b.seq (2 * n + 1) + d.seq (2 * n + 1)) + (Q.invNat n + Q.invNat n)) := by
    let x := b.seq (2 * n + 1)
    let y := d.seq (2 * n + 1)
    have h2n := Q.invNat_double_eqv n
    -- x + 2/(2n+2) + (y + 2/(2n+2)) = (x + y) + 2/(n+1)
    let r := 2 * n + 1 + 1
    change (((x.num * ((r * r : Nat) : Int) + (1 * (r : Int) + 1 * (r : Int)) * (x.den : Int)) *
             ((y.den * (r * r) : Nat) : Int) +
             (y.num * ((r * r : Nat) : Int) + (1 * (r : Int) + 1 * (r : Int)) * (y.den : Int)) *
             ((x.den * (r * r) : Nat) : Int)) * (((x.den * y.den) * ((n + 1) * (n + 1)) : Nat) : Int)) =
           (((x.num * (y.den : Int) + y.num * (x.den : Int)) * (((n + 1) * (n + 1) : Nat) : Int) +
             (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((x.den * y.den : Nat) : Int)) *
            (((x.den * (r * r)) * (y.den * (r * r)) : Nat) : Int))
    have hr : (r : Int) = 2 * ((n : Int) + 1) := by change ((2 * n + 1 + 1 : Nat) : Int) = _; omega
    simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at hr ⊢; grind
  exact Q.le_trans hsum (Q.le_of_eqv heqv)

theorem add_le_add_left {x y : Real} (h : x ≤ y) (z : Real) : z + x ≤ z + y :=
  add_le_add (le_refl z) h

theorem add_le_add_right {x y : Real} (h : x ≤ y) (z : Real) : x + z ≤ y + z :=
  add_le_add h (le_refl z)

theorem neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  have h1 := add_le_add_right (add_le_add_left h (-x)) (-y)
  rw [neg_add_cancel, zero_add, add_assoc, add_neg_cancel, add_zero] at h1
  exact h1

theorem sub_nonneg {x y : Real} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    have h1 := add_le_add_right h y
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-y)
    rw [add_neg_cancel] at h1
    exact h1

theorem mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  induction x using Quotient.ind with | _ a =>
  induction y using Quotient.ind with | _ b =>
  intro n
  -- a_k ≥ -2/(k+1), b_k ≥ -2/(k+1) for all k; we want 0 ≤ a_p * b_p + 2/(n+1)
  let K := max (RegSeq.bound a) (RegSeq.bound b)
  have hK : 0 < K := Nat.lt_of_lt_of_le (RegSeq.bound_pos a) (Nat.le_max_left _ _)
  let p := 2 * K * (n + 1) - 1
  have hp_eq : p + 1 = 2 * K * (n + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) hK) (Nat.succ_pos n))
  change Q.ofNat 0 ≤ a.seq p * b.seq p + (Q.invNat n + Q.invNat n)
  -- Since a_p + 2/(p+1) ≥ 0 and b_p + 2/(p+1) ≥ 0,
  -- if a_p ≥ 0 and b_p ≥ 0 then a_p*b_p ≥ 0;
  -- if a_p < 0 then |a_p| ≤ 2/(p+1), so |a_p * b_p| ≤ 2/(p+1) * K = 1/(n+1) ≤ 2/(n+1)!
  -- if b_p < 0 then |b_p| ≤ 2/(p+1), so |a_p * b_p| ≤ K * 2/(p+1) = 1/(n+1) ≤ 2/(n+1)!
  have ha0 := hx p
  have hb0 := hy p
  change Q.ofNat 0 ≤ a.seq p + (Q.invNat p + Q.invNat p) at ha0
  change Q.ofNat 0 ≤ b.seq p + (Q.invNat p + Q.invNat p) at hb0
  have haK : Q.abs (a.seq p) ≤ Q.ofNat K :=
    Q.le_trans (RegSeq.abs_seq_le_bound a p) (by
      have : RegSeq.bound a ≤ K := Nat.le_max_left _ _
      change ((RegSeq.bound a : Int)) * 1 ≤ (K : Int) * 1; omega)
  have hbK : Q.abs (b.seq p) ≤ Q.ofNat K :=
    Q.le_trans (RegSeq.abs_seq_le_bound b p) (by
      have : RegSeq.bound b ≤ K := Nat.le_max_right _ _
      change ((RegSeq.bound b : Int)) * 1 ≤ (K : Int) * 1; omega)
  have h1 : Q.ofNat K * (Q.invNat p + Q.invNat p) ≤ Q.invNat n + Q.invNat n := by
    change ((K : Int) * (1 * ((p + 1 : Nat) : Int) + 1 * ((p + 1 : Nat) : Int))) * (((n + 1) * (n + 1) : Nat) : Int) ≤
           (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((1 * ((p + 1) * (p + 1)) : Nat) : Int)
    rw [hp_eq]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  cases Q.le_total (Q.ofNat 0) (a.seq p) with
  | inl hap =>
    cases Q.le_total (Q.ofNat 0) (b.seq p) with
    | inl hbp =>
      have hprod : Q.ofNat 0 ≤ a.seq p * b.seq p := by
        have := Q.mul_le_mul_of_nonneg_left hap hbp
        have hz : Q.eqv (a.seq p * Q.ofNat 0) (Q.ofNat 0) := by
          change ((a.seq p).num * 0) * 1 = 0 * (((a.seq p).den * 1 : Nat) : Int); grind
        exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm hz)) this
      have hpos : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
        have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
        exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
      exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) (Q.add_le_add hprod hpos)
    | inr hbn =>
      -- b_p ≤ 0 and 0 ≤ b_p + 2/(p+1) => -b_p ≤ 2/(p+1) => |b_p| ≤ 2/(p+1)
      have hb_abs : Q.abs (b.seq p) ≤ Q.invNat p + Q.invNat p := by
        rw [Q.abs_le_iff]
        refine ⟨Q.le_trans hbn (by
          have := Q.add_le_add (Q.invNat_nonneg p) (Q.invNat_nonneg p)
          exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this), ?_⟩
        -- -(b_p) ≤ 2/(p+1) from 0 ≤ b_p + 2/(p+1)
        change (0 : Int) * (((b.seq p).den * ((p + 1) * (p + 1)) : Nat) : Int) ≤
               ((b.seq p).num * (((p + 1) * (p + 1) : Nat) : Int) +
                (1 * ((p + 1 : Nat) : Int) + 1 * ((p + 1 : Nat) : Int)) * ((b.seq p).den : Int)) * 1 at hb0
        change (-(b.seq p).num) * (((p + 1) * (p + 1) : Nat) : Int) ≤
               (1 * ((p + 1 : Nat) : Int) + 1 * ((p + 1 : Nat) : Int)) * ((b.seq p).den : Int)
        grind
      have hK0 : Q.ofNat 0 ≤ Q.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
      have hprod_abs : Q.abs (a.seq p * b.seq p) ≤ Q.invNat n + Q.invNat n :=
        Q.le_trans (Q.le_of_eqv (Q.abs_mul _ _))
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right haK (Q.abs_nonneg _))
            (Q.le_trans (Q.mul_le_mul_of_nonneg_left hK0 hb_abs) h1))
      have hneg := (Q.abs_le_iff _ _).mp hprod_abs |>.2
      -- -(a_p * b_p) ≤ 2/(n+1) => 0 ≤ a_p * b_p + 2/(n+1)
      have := Q.le_add_of_sub_le (Q.le_trans (by
        have heq : Q.eqv (Q.ofNat 0 - a.seq p * b.seq p) (-(a.seq p * b.seq p)) := by
          let u := a.seq p * b.seq p
          change (0 * (u.den : Int) + (-u.num) * 1) * (u.den : Int) = (-u.num) * ((1 * u.den : Nat) : Int)
          simp only [Int.natCast_mul, Int.natCast_one]; grind
        exact Q.le_of_eqv heq) hneg)
      exact this
  | inr han =>
    have ha_abs : Q.abs (a.seq p) ≤ Q.invNat p + Q.invNat p := by
      rw [Q.abs_le_iff]
      refine ⟨Q.le_trans han (by
        have := Q.add_le_add (Q.invNat_nonneg p) (Q.invNat_nonneg p)
        exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this), ?_⟩
      change (0 : Int) * (((a.seq p).den * ((p + 1) * (p + 1)) : Nat) : Int) ≤
             ((a.seq p).num * (((p + 1) * (p + 1) : Nat) : Int) +
              (1 * ((p + 1 : Nat) : Int) + 1 * ((p + 1 : Nat) : Int)) * ((a.seq p).den : Int)) * 1 at ha0
      change (-(a.seq p).num) * (((p + 1) * (p + 1) : Nat) : Int) ≤
             (1 * ((p + 1 : Nat) : Int) + 1 * ((p + 1 : Nat) : Int)) * ((a.seq p).den : Int)
      grind
    have hK0 : Q.ofNat 0 ≤ Q.ofNat K := by change (0 : Int) * 1 ≤ (K : Int) * 1; omega
    have hprod_abs : Q.abs (a.seq p * b.seq p) ≤ Q.invNat n + Q.invNat n :=
      Q.le_trans (Q.le_of_eqv (Q.abs_mul _ _))
        (Q.le_trans (Q.mul_le_mul_of_nonneg_left (Q.abs_nonneg _) hbK)
          (Q.le_trans (Q.mul_le_mul_of_nonneg_right ha_abs hK0)
            (Q.le_trans (Q.le_of_eqv (Q.mul_comm_eqv _ _)) h1)))
    have hneg := (Q.abs_le_iff _ _).mp hprod_abs |>.2
    exact Q.le_add_of_sub_le (Q.le_trans (by
      have heq : Q.eqv (Q.ofNat 0 - a.seq p * b.seq p) (-(a.seq p * b.seq p)) := by
        let u := a.seq p * b.seq p
        change (0 * (u.den : Int) + (-u.num) * 1) * (u.den : Int) = (-u.num) * ((1 * u.den : Nat) : Int)
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      exact Q.le_of_eqv heq) hneg)

theorem mul_le_mul_of_nonneg_left {x y z : Real} (hx : 0 ≤ x) (hyz : y ≤ z) : x * y ≤ x * z := by
  have h1 : 0 ≤ x * (z - y) := mul_nonneg hx (sub_nonneg.mpr hyz)
  rw [sub_eq_add_neg, left_distrib, mul_neg] at h1
  exact sub_nonneg.mp h1

theorem mul_le_mul_of_nonneg_right {x y z : Real} (hxy : x ≤ y) (hz : 0 ≤ z) : x * z ≤ y * z := by
  rw [mul_comm x z, mul_comm y z]; exact mul_le_mul_of_nonneg_left hz hxy

theorem lt_iff_le_not_le {x y : Real} : x < y ↔ x ≤ y ∧ ¬ (y ≤ x) := by
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (le_antisymm h1 h3)⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 (h3 ▸ le_refl x)⟩

theorem lt_of_le_of_lt {x y z : Real} (h1 : x ≤ y) (h2 : y < z) : x < z := by
  rw [lt_iff_le_not_le] at h2 ⊢
  exact ⟨le_trans h1 h2.1, fun h3 => h2.2 (le_trans h3 h1)⟩

theorem lt_of_lt_of_le {x y z : Real} (h1 : x < y) (h2 : y ≤ z) : x < z := by
  rw [lt_iff_le_not_le] at h1 ⊢
  exact ⟨le_trans h1.1 h2, fun h3 => h1.2 (le_trans h2 h3)⟩

theorem lt_trans {x y z : Real} (h1 : x < y) (h2 : y < z) : x < z :=
  lt_of_lt_of_le h1 h2.1

theorem not_lt_of_le {x y : Real} (h : x ≤ y) : ¬ (y < x) :=
  fun hlt => (lt_iff_le_not_le.mp hlt).2 h

theorem lt_of_not_le {x y : Real} (h : ¬ (x ≤ y)) : y < x := by
  cases le_total x y with
  | inl h1 => exact absurd h1 h
  | inr h2 => exact lt_iff_le_not_le.mpr ⟨h2, h⟩

theorem mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  refine ⟨mul_nonneg hx.1 hy.1, fun h => ?_⟩
  have h1 : x * (y * inv y) = 0 := by rw [← mul_assoc, ← h, zero_mul]
  rw [mul_inv_cancel hy.2.symm, mul_one] at h1
  exact hx.2 h1.symm

theorem inv_pos {x : Real} (hx : 0 < x) : 0 < inv x := by
  apply lt_of_not_le
  intro hle
  have h1 : x * inv x ≤ x * 0 := mul_le_mul_of_nonneg_left hx.1 hle
  rw [mul_inv_cancel hx.2.symm, mul_zero] at h1
  exact not_lt_of_le h1 zero_lt_one

theorem abs_nonneg (x : Real) : 0 ≤ abs x := by
  induction x using Quotient.ind with | _ a =>
  intro n
  have h0 := Q.abs_nonneg (a.seq n)
  have hpos : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
    have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
  exact Q.le_trans h0 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))) (Q.add_le_add (Q.le_refl _) hpos))

theorem le_abs_self (x : Real) : x ≤ abs x := by
  induction x using Quotient.ind with | _ a =>
  intro n
  have h0 := Q.le_abs_self (a.seq n)
  have hpos : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
    have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
  exact Q.le_trans h0 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))) (Q.add_le_add (Q.le_refl _) hpos))

theorem neg_le_abs_self (x : Real) : -x ≤ abs x := by
  induction x using Quotient.ind with | _ a =>
  intro n
  have h0 := Q.neg_le_abs_self (a.seq n)
  have hpos : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
    have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
  exact Q.le_trans h0 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))) (Q.add_le_add (Q.le_refl _) hpos))

theorem abs_of_nonneg {x : Real} (hx : 0 ≤ x) : abs x = x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨4 * (k + 1), fun n hn => ?_⟩
  have h0 := hx n
  change Q.ofNat 0 ≤ a.seq n + (Q.invNat n + Q.invNat n) at h0
  cases Q.le_total (Q.ofNat 0) (a.seq n) with
  | inl hp =>
    have heq : Q.eqv (Q.abs (a.seq n)) (a.seq n) := by
      change (0 : Int) * ((a.seq n).den : Int) ≤ (a.seq n).num * 1 at hp
      change ((a.seq n).num.natAbs : Int) * ((a.seq n).den : Int) = (a.seq n).num * ((a.seq n).den : Int)
      rw [(Q.natAbs_cast_eq (a.seq n).num).1 (by omega)]
    exact Q.le_trans (q_abs_sub_zero heq) (Q.invNat_nonneg k)
  | inr hneg =>
    -- a_n ≤ 0 and -a_n ≤ 2/(n+1), so |a_n| - a_n = -2 * a_n ≤ 4/(n+1) ≤ 1/(k+1)
    have hle : Q.abs (Q.abs (a.seq n) - a.seq n) ≤ Q.ofNat 4 * Q.invNat n := by
      change (a.seq n).num * 1 ≤ (0 : Int) * ((a.seq n).den : Int) at hneg
      have han : (a.seq n).num ≤ 0 := by omega
      have hcast : ((a.seq n).num.natAbs : Int) = -(a.seq n).num := (Q.natAbs_cast_eq _).2 han
      change (0 : Int) * (((a.seq n).den * ((n + 1) * (n + 1)) : Nat) : Int) ≤
             ((a.seq n).num * (((n + 1) * (n + 1) : Nat) : Int) +
              (1 * ((n + 1 : Nat) : Int) + 1 * ((n + 1 : Nat) : Int)) * ((a.seq n).den : Int)) * 1 at h0
      have h1 : (-(a.seq n).num) * ((n + 1 : Nat) : Int) ≤ 2 * ((a.seq n).den : Int) := by
        have hpos : (0 : Int) < ((n + 1 : Nat) : Int) := by omega
        have : (-(a.seq n).num) * ((n + 1 : Nat) : Int) * ((n + 1 : Nat) : Int) ≤
               2 * ((a.seq n).den : Int) * ((n + 1 : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h0 ⊢; grind
        exact Int.le_of_mul_le_mul_right this hpos
      change ((((a.seq n).num.natAbs : Int) * ((a.seq n).den : Int) + (-(a.seq n).num) * ((a.seq n).den : Int)).natAbs : Int) *
             ((1 * (n + 1) : Nat) : Int) ≤
             ((4 : Int) * 1) * (((a.seq n).den * (a.seq n).den : Nat) : Int)
      rw [hcast]
      have hnn : 0 ≤ (-(a.seq n).num) * ((a.seq n).den : Int) + (-(a.seq n).num) * ((a.seq n).den : Int) := by
        have := Int.mul_nonneg (show 0 ≤ -(a.seq n).num by omega) (Q.den_int_nonneg (a.seq n))
        omega
      rw [(Q.natAbs_cast_eq _).1 hnn]
      simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one] at h1 ⊢
      have hd := Q.den_int_nonneg (a.seq n)
      have := Int.mul_le_mul_of_nonneg_right h1 hd
      grind
    exact Q.le_trans hle (q_invNat_mul_le 4 k n (by omega))

theorem abs_neg (x : Real) : abs (-x) = abs x := by
  induction x using Quotient.ind with | _ a =>
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro k
  refine ⟨0, fun n _ => ?_⟩
  have heq : Q.eqv (Q.abs (-(a.seq n))) (Q.abs (a.seq n)) := by
    change ((-(a.seq n).num).natAbs : Int) * ((a.seq n).den : Int) =
           ((a.seq n).num.natAbs : Int) * ((a.seq n).den : Int)
    rw [Int.natAbs_neg]
  exact Q.le_trans (q_abs_sub_zero heq) (Q.invNat_nonneg k)

theorem abs_of_nonpos {x : Real} (hx : x ≤ 0) : abs x = -x := by
  have h1 : 0 ≤ -x := by
    have := neg_le_neg hx
    have h0 : -(0 : Real) = 0 := by
      have := add_neg_cancel (0 : Real); rw [zero_add] at this; exact this
    rwa [h0] at this
  rw [← abs_neg, abs_of_nonneg h1]

theorem abs_le_iff {x y : Real} : abs x ≤ y ↔ x ≤ y ∧ -x ≤ y := by
  constructor
  · intro h; exact ⟨le_trans (le_abs_self x) h, le_trans (neg_le_abs_self x) h⟩
  · rintro ⟨h1, h2⟩
    cases le_total 0 x with
    | inl hp => rw [abs_of_nonneg hp]; exact h1
    | inr hn => rw [abs_of_nonpos hn]; exact h2

theorem abs_add_le (x y : Real) : abs (x + y) ≤ abs x + abs y := by
  rw [abs_le_iff]
  refine ⟨add_le_add (le_abs_self x) (le_abs_self y), ?_⟩
  have hneg : -(x + y) = -x + -y := by
    have h : (x + y) + (-x + -y) = 0 := by
      rw [add_assoc, ← add_assoc y, add_comm y (-x), add_assoc (-x), add_neg_cancel, add_zero, add_neg_cancel]
    have h2 : -(x + y) + ((x + y) + (-x + -y)) = -(x + y) + 0 := congrArg (-(x + y) + ·) h
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  rw [hneg]
  exact add_le_add (neg_le_abs_self x) (neg_le_abs_self y)

theorem abs_mul (x y : Real) : abs (x * y) = abs x * abs y := by
  cases le_total 0 x with
  | inl hx =>
    cases le_total 0 y with
    | inl hy => rw [abs_of_nonneg (mul_nonneg hx hy), abs_of_nonneg hx, abs_of_nonneg hy]
    | inr hy =>
      have hny : 0 ≤ -y := by
        have := neg_le_neg hy
        have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
        rwa [h0] at this
      have hxy : x * y ≤ 0 := by
        have := neg_le_neg (mul_nonneg hx hny)
        rw [mul_neg, neg_neg] at this
        have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
        rwa [h0] at this
      rw [abs_of_nonpos hxy, abs_of_nonneg hx, abs_of_nonpos hy, mul_neg]
  | inr hx =>
    have hnx : 0 ≤ -x := by
      have := neg_le_neg hx
      have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
      rwa [h0] at this
    cases le_total 0 y with
    | inl hy =>
      have hxy : x * y ≤ 0 := by
        have := neg_le_neg (mul_nonneg hnx hy)
        rw [neg_mul, neg_neg] at this
        have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
        rwa [h0] at this
      rw [abs_of_nonpos hxy, abs_of_nonpos hx, abs_of_nonneg hy, neg_mul]
    | inr hy =>
      have hny : 0 ≤ -y := by
        have := neg_le_neg hy
        have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
        rwa [h0] at this
      have hxy : 0 ≤ x * y := by
        have := mul_nonneg hnx hny
        rw [neg_mul, mul_neg, neg_neg] at this; exact this
      rw [abs_of_nonneg hxy, abs_of_nonpos hx, abs_of_nonpos hy, neg_mul, mul_neg, neg_neg]

theorem abs_zero : abs 0 = 0 := abs_of_nonneg (le_refl 0)

theorem abs_eq_zero {x : Real} : abs x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h1 : x ≤ 0 := h ▸ le_abs_self x
    have h2 : -x ≤ 0 := h ▸ neg_le_abs_self x
    have h3 : 0 ≤ x := by
      have := neg_le_neg h2; rw [neg_neg] at this
      have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
      rwa [h0] at this
    exact le_antisymm h1 h3
  · intro h; rw [h, abs_zero]

theorem abs_sub_comm (x y : Real) : abs (x - y) = abs (y - x) := by
  have h : -(x - y) = y - x := by
    rw [sub_eq_add_neg, sub_eq_add_neg]
    have h1 : (x + -y) + (y + -x) = 0 := by
      rw [add_assoc, ← add_assoc (-y), neg_add_cancel, zero_add, add_neg_cancel]
    have h2 := congrArg (-(x + -y) + ·) h1
    rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
    exact h2.symm
  rw [← abs_neg, h]

theorem abs_sub_triangle (x y z : Real) : abs (x - z) ≤ abs (x - y) + abs (y - z) := by
  have h : x - z = (x - y) + (y - z) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-y), neg_add_cancel, zero_add]
  rw [h]; exact abs_add_le _ _

def mk (a : RegSeq) : Real := Quotient.mk RegSeq.setoid a

theorem approx_seq (a : RegSeq) (n : Nat) :
    abs (mk a - ofQ (a.seq n)) ≤ ofQ (Q.invNat n) := by
  intro k
  have h1 : Q.abs (a.seq (2 * k + 1) - a.seq n) ≤ Q.invNat (2 * k + 1) + Q.invNat n := a.reg (2 * k + 1) n
  have h2 : Q.invNat (2 * k + 1) ≤ Q.invNat k + Q.invNat k := by
    have h1 := Q.invNat_anti (show k ≤ 2 * k + 1 by omega)
    have hpos := Q.invNat_nonneg k
    exact Q.le_trans h1 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))) (Q.add_le_add (Q.le_refl _) hpos))
  exact Q.le_trans h1 (Q.le_trans (Q.add_le_add h2 (Q.le_refl _)) (Q.le_of_eqv (Q.add_comm_eqv _ _)))

theorem archimedean (x : Real) : ∃ N : Nat, x ≤ ofNat N := by
  induction x using Quotient.ind with | _ a =>
  refine ⟨RegSeq.bound a, fun n => ?_⟩
  have h1 := Q.le_trans (Q.le_abs_self (a.seq n)) (RegSeq.abs_seq_le_bound a n)
  have hpos : Q.ofNat 0 ≤ Q.invNat n + Q.invNat n := by
    have := Q.add_le_add (Q.invNat_nonneg n) (Q.invNat_nonneg n)
    exact Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv (Q.ofNat 0)))) this
  exact Q.le_trans h1 (Q.le_trans (Q.le_of_eqv (Q.eqv_symm (Q.add_zero_eqv _))) (Q.add_le_add (Q.le_refl _) hpos))

theorem exists_invNat_lt {ε : Real} (hε : 0 < ε) : ∃ k : Nat, ofQ (Q.invNat k) < ε := by
  obtain ⟨N, hN⟩ := archimedean (inv ε)
  refine ⟨N, ?_⟩
  -- 1/(N+1) < 1/N? Even better: ofQ (Q.invNat N) * ofNat (N + 1) = 1
  have h1 : ofQ (Q.invNat N) * ofNat (N + 1) = 1 := by
    rw [ofNat, ← ofQ_mul]
    apply Quotient.sound
    apply RegSeq.eq_of_approx
    intro k
    refine ⟨0, fun _ _ => ?_⟩
    have heqv : Q.eqv (Q.invNat N * Q.ofNat (N + 1)) (Q.ofNat 1) := by
      change (1 * ((N + 1 : Nat) : Int)) * 1 = 1 * (((N + 1) * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact Q.le_trans (q_abs_sub_zero heqv) (Q.invNat_nonneg k)
  have hlt_N : inv ε < ofNat (N + 1) := by
    have hlt1 : ofNat N < ofNat (N + 1) := by
      constructor
      · exact (ofQ_le_iff _ _).mpr (by change (N : Int) * 1 ≤ ((N + 1 : Nat) : Int) * 1; omega)
      · intro h
        have hle := (ofQ_le_iff (Q.ofNat (N + 1)) (Q.ofNat N)).mp (by change ofNat (N + 1) ≤ ofNat N; rw [h]; exact le_refl _)
        change ((N + 1 : Nat) : Int) * 1 ≤ (N : Int) * 1 at hle; omega
    exact lt_of_le_of_lt hN hlt1
  have hmul : inv ε * ofQ (Q.invNat N) < ofNat (N + 1) * ofQ (Q.invNat N) := by
    refine ⟨mul_le_mul_of_nonneg_right hlt_N.1 (invNat_pos N).1, fun heq => ?_⟩
    have h2 := congrArg (· * ofNat (N + 1)) heq
    rw [mul_assoc, mul_assoc, h1, mul_one, mul_one] at h2
    exact hlt_N.2 h2
  rw [mul_comm (ofNat (N + 1)), h1] at hmul
  have hmul2 : ε * (inv ε * ofQ (Q.invNat N)) < ε * 1 := by
    refine ⟨mul_le_mul_of_nonneg_left hε.1 hmul.1, fun heq => ?_⟩
    have h2 := congrArg (inv ε * ·) heq
    rw [← mul_assoc, inv_mul_cancel hε.2.symm, one_mul, mul_one, inv_mul_cancel hε.2.symm] at h2
    exact hmul.2 h2
  rw [← mul_assoc, mul_inv_cancel hε.2.symm, one_mul, mul_one] at hmul2
  exact hmul2

theorem le_of_forall_invNat {x y : Real} (h : ∀ k : Nat, x ≤ y + ofQ (Q.invNat k)) : x ≤ y := by
  apply Classical.byContradiction
  intro hlt
  have hpos : 0 < x - y := by
    have hxy := lt_of_not_le hlt
    refine ⟨sub_nonneg.mpr hxy.1, fun hz => ?_⟩
    have := congrArg (· + y) hz.symm
    rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
    exact hxy.2 this.symm
  obtain ⟨k, hk⟩ := exists_invNat_lt hpos
  have hk2 := h k
  have hsub : x - y ≤ ofQ (Q.invNat k) := by
    have := add_le_add_right hk2 (-y)
    rw [add_comm y, add_assoc, add_neg_cancel, add_zero] at this
    exact this
  exact not_lt_of_le hsub hk

/-! ### Completeness of Real -/

def isCauchy (u : Nat → Real) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (u m - u n) ≤ ofQ (Q.invNat k)

def tendsTo (u : Nat → Real) (L : Real) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → abs (u n - L) ≤ ofQ (Q.invNat k)

theorem ofQ_invNat_double (k : Nat) :
    ofQ (Q.invNat (2 * k + 1)) + ofQ (Q.invNat (2 * k + 1)) = ofQ (Q.invNat k) := by
  rw [← ofQ_add]
  apply Quotient.sound
  apply RegSeq.eq_of_approx
  intro j
  refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero (Q.invNat_double_eqv k)) (Q.invNat_nonneg j)⟩

theorem tendsTo_unique {u : Nat → Real} {L1 L2 : Real} (h1 : tendsTo u L1) (h2 : tendsTo u L2) :
    L1 = L2 := by
  have hle : abs (L1 - L2) ≤ 0 := by
    apply le_of_forall_invNat
    intro k
    obtain ⟨N1, hN1⟩ := h1 (2 * k + 1)
    obtain ⟨N2, hN2⟩ := h2 (2 * k + 1)
    let N := max N1 N2
    have htri := abs_sub_triangle L1 (u N) L2
    rw [abs_sub_comm L1 (u N)] at htri
    have hsum := add_le_add (hN1 N (Nat.le_max_left _ _)) (hN2 N (Nat.le_max_right _ _))
    rw [ofQ_invNat_double k] at hsum
    rw [zero_add]
    exact le_trans htri hsum
  have hz : abs (L1 - L2) = 0 := le_antisymm hle (abs_nonneg _)
  have hsub := abs_eq_zero.mp hz
  have := congrArg (· + L2) hsub
  rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
  exact this

theorem tendsTo_le {u v : Nat → Real} {L1 L2 : Real}
    (hu : tendsTo u L1) (hv : tendsTo v L2) (hle : ∀ n, u n ≤ v n) : L1 ≤ L2 := by
  apply le_of_forall_invNat
  intro k
  obtain ⟨N1, hN1⟩ := hu (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hv (2 * k + 1)
  let N := max N1 N2
  have h1 := (abs_le_iff.mp (hN1 N (Nat.le_max_left _ _))).2
  have h2 := (abs_le_iff.mp (hN2 N (Nat.le_max_right _ _))).1
  -- L1 - u N ≤ 1/(2k+2) and v N - L2 ≤ 1/(2k+2)
  have hL1 : L1 ≤ u N + ofQ (Q.invNat (2 * k + 1)) := by
    have : L1 - u N ≤ ofQ (Q.invNat (2 * k + 1)) := by
      have heq : -(u N - L1) = L1 - u N := by
        rw [sub_eq_add_neg, sub_eq_add_neg]
        have h : (u N + -L1) + (L1 + -u N) = 0 := by
          rw [add_assoc, ← add_assoc (-L1), neg_add_cancel, zero_add, add_neg_cancel]
        have h' := congrArg (-(u N + -L1) + ·) h
        rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h'
        exact h'.symm
      rwa [heq] at h1
    have := add_le_add_right this (u N)
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this
    exact this
  have hL2 : v N ≤ L2 + ofQ (Q.invNat (2 * k + 1)) := by
    have := add_le_add_right h2 L2
    rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero, add_comm] at this
    exact this
  have hcomb := le_trans hL1 (add_le_add_right (le_trans (hle N) hL2) (ofQ (Q.invNat (2 * k + 1))))
  rw [add_assoc, ofQ_invNat_double k] at hcomb
  exact hcomb

theorem tendsTo_const (c : Real) : tendsTo (fun _ => c) c := by
  intro k; refine ⟨0, fun _ _ => ?_⟩
  have hz : c - c = 0 := add_neg_cancel c
  rw [hz, abs_zero]; exact (invNat_pos k).1

theorem tendsTo_add {u v : Nat → Real} {L1 L2 : Real}
    (hu : tendsTo u L1) (hv : tendsTo v L2) : tendsTo (fun n => u n + v n) (L1 + L2) := by
  intro k
  obtain ⟨N1, hN1⟩ := hu (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hv (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsplit : (u n + v n) - (L1 + L2) = (u n - L1) + (v n - L2) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    have hneg : -(L1 + L2) = -L1 + -L2 := by
      have h : (L1 + L2) + (-L1 + -L2) = 0 := by
        rw [add_assoc, ← add_assoc L2, add_comm L2 (-L1), add_assoc (-L1), add_neg_cancel, add_zero, add_neg_cancel]
      have h' := congrArg (-(L1 + L2) + ·) h
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h'
      exact h'.symm
    rw [hneg, add_assoc, ← add_assoc (v n), add_comm (v n) (-L1), add_assoc (-L1), ← add_assoc]
  rw [hsplit]
  have hsum := add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                          (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [ofQ_invNat_double k] at hsum
  exact le_trans (abs_add_le _ _) hsum

theorem lim_exists {u : Nat → Real} (hu : isCauchy u) : ∃ L : Real, tendsTo u L := by
  -- Pick monotone N(k) such that ∀ m n ≥ N(k), |u m - u n| ≤ 1/(2k+2)
  have hN_raw : ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → abs (u m - u n) ≤ ofQ (Q.invNat (2 * k + 1)) :=
    fun k => hu (2 * k + 1)
  let N0 : Nat → Nat := fun k => Classical.choose (hN_raw k)
  let N : Nat → Nat := fun k => Nat.rec (N0 0) (fun j acc => max acc (N0 (j + 1))) k
  have hN_mono : ∀ k, N k ≤ N (k + 1) := fun k => Nat.le_max_left _ _
  have hN_le : ∀ {j k}, j ≤ k → N j ≤ N k := by
    intro j k hjk
    induction hjk with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hN_mono _)
  have hN_spec : ∀ k m n, N k ≤ m → N k ≤ n → abs (u m - u n) ≤ ofQ (Q.invNat (2 * k + 1)) := by
    intro k m n hm hn
    have hge : N0 k ≤ N k := by cases k with | zero => exact Nat.le_refl _ | succ k => exact Nat.le_max_right _ _
    exact Classical.choose_spec (hN_raw k) m n (Nat.le_trans hge hm) (Nat.le_trans hge hn)
  let rep : Nat → RegSeq := fun k => Classical.choose (Quotient.exists_rep (u (N k)))
  have hrep : ∀ k, mk (rep k) = u (N k) := fun k => Classical.choose_spec (Quotient.exists_rep (u (N k)))
  -- Diagonal RegSeq: seq k := (rep k).seq (2 * k + 1)
  let Lseq : RegSeq :=
    { seq := fun k => (rep k).seq (2 * k + 1)
      reg := fun m n => by
        rw [← ofQ_le_iff]
        rw [ofQ_add]
        -- |rep_m(2m+1) - rep_n(2n+1)| ≤ |rep_m(2m+1) - u(N m)| + |u(N m) - u(N n)| + |u(N n) - rep_n(2n+1)|
        have h1 : abs (ofQ ((rep m).seq (2 * m + 1)) - u (N m)) ≤ ofQ (Q.invNat (2 * m + 1)) := by
          rw [abs_sub_comm, ← hrep m]; exact approx_seq (rep m) (2 * m + 1)
        have h3 : abs (u (N n) - ofQ ((rep n).seq (2 * n + 1))) ≤ ofQ (Q.invNat (2 * n + 1)) := by
          rw [← hrep n]; exact approx_seq (rep n) (2 * n + 1)
        have h2 : abs (u (N m) - u (N n)) ≤ ofQ (Q.invNat (2 * m + 1)) + ofQ (Q.invNat (2 * n + 1)) := by
          cases Nat.le_total m n with
          | inl hmn =>
            have hc := hN_spec m (N m) (N n) (Nat.le_refl _) (hN_le hmn)
            have hle : ofQ (Q.invNat (2 * m + 1)) ≤ ofQ (Q.invNat (2 * m + 1)) + ofQ (Q.invNat (2 * n + 1)) := by
              have := add_le_add_left (invNat_pos (2 * n + 1)).1 (ofQ (Q.invNat (2 * m + 1)))
              rwa [add_zero] at this
            exact le_trans hc hle
          | inr hnm =>
            have hc := hN_spec n (N m) (N n) (hN_le hnm) (Nat.le_refl _)
            have hle : ofQ (Q.invNat (2 * n + 1)) ≤ ofQ (Q.invNat (2 * m + 1)) + ofQ (Q.invNat (2 * n + 1)) := by
              have := add_le_add_right (invNat_pos (2 * m + 1)).1 (ofQ (Q.invNat (2 * n + 1)))
              rwa [zero_add] at this
            exact le_trans hc hle
        have htri : abs (ofQ ((rep m).seq (2 * m + 1)) - ofQ ((rep n).seq (2 * n + 1))) ≤
                    (abs (ofQ ((rep m).seq (2 * m + 1)) - u (N m)) + abs (u (N m) - u (N n))) +
                    abs (u (N n) - ofQ ((rep n).seq (2 * n + 1))) :=
          le_trans (abs_sub_triangle _ (u (N n)) _) (add_le_add_right (abs_sub_triangle _ (u (N m)) _) _)
        have habs_q : ofQ (Q.abs ((rep m).seq (2 * m + 1) - (rep n).seq (2 * n + 1))) =
                      abs (ofQ ((rep m).seq (2 * m + 1)) - ofQ ((rep n).seq (2 * n + 1))) := by
          rw [sub_eq_add_neg, ← ofQ_neg, ← ofQ_add]
          apply Quotient.sound; exact RegSeq.equiv_refl _
        rw [habs_q]
        have hsum := le_trans htri (add_le_add (add_le_add h1 h2) h3)
        have hrearr : (ofQ (Q.invNat (2 * m + 1)) + (ofQ (Q.invNat (2 * m + 1)) + ofQ (Q.invNat (2 * n + 1)))) +
                      ofQ (Q.invNat (2 * n + 1)) = ofQ (Q.invNat m) + ofQ (Q.invNat n) := by
          rw [← add_assoc, add_assoc (ofQ (Q.invNat (2 * m + 1)) + ofQ (Q.invNat (2 * m + 1))),
              ofQ_invNat_double m, ofQ_invNat_double n]
        rwa [hrearr] at hsum }
  let L : Real := mk Lseq
  refine ⟨L, fun k => ?_⟩
  let j := 2 * k + 1
  refine ⟨N j, fun n hn => ?_⟩
  -- |u n - L| ≤ |u n - u(N j)| + |u(N j) - Lseq.seq j| + |Lseq.seq j - L|
  -- ≤ 1/(2j+2) + 1/(2j+2) + 1/(j+1) = 2/(j+1) = 1/(k+1)
  have h1 : abs (u n - u (N j)) ≤ ofQ (Q.invNat (2 * j + 1)) := hN_spec j n (N j) hn (Nat.le_refl _)
  have h2 : abs (u (N j) - ofQ (Lseq.seq j)) ≤ ofQ (Q.invNat (2 * j + 1)) := by
    change abs (u (N j) - ofQ ((rep j).seq (2 * j + 1))) ≤ ofQ (Q.invNat (2 * j + 1))
    rw [← hrep j]; exact approx_seq (rep j) (2 * j + 1)
  have h3 : abs (ofQ (Lseq.seq j) - L) ≤ ofQ (Q.invNat j) := by
    rw [abs_sub_comm]; exact approx_seq Lseq j
  have htri : abs (u n - L) ≤ (abs (u n - u (N j)) + abs (u (N j) - ofQ (Lseq.seq j))) + abs (ofQ (Lseq.seq j) - L) :=
    le_trans (abs_sub_triangle _ (ofQ (Lseq.seq j)) _) (add_le_add_right (abs_sub_triangle _ (u (N j)) _) _)
  have hsum := le_trans htri (add_le_add (add_le_add h1 h2) h3)
  rw [ofQ_invNat_double j, ofQ_invNat_double k] at hsum
  exact hsum

noncomputable def lim (u : Nat → Real) : Real :=
  open Classical in
  if h : ∃ L : Real, tendsTo u L then Classical.choose h else 0

theorem tendsTo_lim {u : Nat → Real} (h : isCauchy u) : tendsTo u (lim u) := by
  have hex := lim_exists h
  unfold lim
  open Classical in
  rw [dite_eq_left]
  exact Classical.choose_spec hex

theorem monotone_bounded_cauchy {u : Nat → Real}
    (hmono : ∀ n, u n ≤ u (n + 1)) (hbd : ∃ B : Real, ∀ n, u n ≤ B) : isCauchy u := by
  have hle_of_le : ∀ {m n}, m ≤ n → u m ≤ u n := by
    intro m n hmn
    induction hmn with
    | refl => exact le_refl _
    | step _ ih => exact le_trans ih (hmono _)
  obtain ⟨B, hB⟩ := hbd
  intro k
  apply Classical.byContradiction
  intro hno
  -- ∀ N, ∃ m n ≥ N, |u m - u n| > 1/(k+1); WLOG m ≤ n so u n - u m > 1/(k+1)
  have hstep : ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ u N + ofQ (Q.invNat k) ≤ u n := by
    intro N
    apply Classical.byContradiction
    intro hno2
    apply hno
    refine ⟨N, fun m n hm hn => ?_⟩
    have hlt_all : ∀ p, N ≤ p → u p ≤ u N + ofQ (Q.invNat k) := fun p hp => by
      cases le_total (u p) (u N + ofQ (Q.invNat k)) with
      | inl h => exact h
      | inr h => exact absurd ⟨p, hp, h⟩ hno2
    cases Nat.le_total m n with
    | inl hmn =>
      have hdiff_nn : 0 ≤ u n - u m := sub_nonneg.mpr (hle_of_le hmn)
      rw [abs_sub_comm, abs_of_nonneg hdiff_nn]
      have h1 := hlt_all n hn
      have h2 := hle_of_le hm
      have h3 := add_le_add_right h1 (-u m)
      have h4 : (u N + ofQ (Q.invNat k)) + -u m ≤ ofQ (Q.invNat k) := by
        have := add_le_add_right (add_le_add_right h2 (-u m)) (ofQ (Q.invNat k))
        rw [add_neg_cancel, zero_add] at this
        have heq : (u N + -u m) + ofQ (Q.invNat k) = (u N + ofQ (Q.invNat k)) + -u m := by
          rw [add_assoc, add_comm (-u m), ← add_assoc]
        rwa [heq] at this
      exact le_trans h3 h4
    | inr hnm =>
      have hdiff_nn : 0 ≤ u m - u n := sub_nonneg.mpr (hle_of_le hnm)
      rw [abs_of_nonneg hdiff_nn]
      have h1 := hlt_all m hm
      have h2 := hle_of_le hn
      have h3 := add_le_add_right h1 (-u n)
      have h4 : (u N + ofQ (Q.invNat k)) + -u n ≤ ofQ (Q.invNat k) := by
        have := add_le_add_right (add_le_add_right h2 (-u n)) (ofQ (Q.invNat k))
        rw [add_neg_cancel, zero_add] at this
        have heq : (u N + -u n) + ofQ (Q.invNat k) = (u N + ofQ (Q.invNat k)) + -u n := by
          rw [add_assoc, add_comm (-u n), ← add_assoc]
        rwa [heq] at this
      exact le_trans h3 h4
  -- Build subsequence idx j with u (idx j) ≥ u 0 + j * (1/(k+1))
  let idx : Nat → Nat := fun j => Nat.rec 0 (fun _ acc => Classical.choose (hstep acc)) j
  have hidx_lb : ∀ j : Nat, u 0 + ofNat j * ofQ (Q.invNat k) ≤ u (idx j) := by
    intro j
    induction j with
    | zero =>
      change u 0 + 0 * ofQ (Q.invNat k) ≤ u 0
      rw [zero_mul, add_zero]; exact le_refl _
    | succ j ih =>
      have hspec := (Classical.choose_spec (hstep (idx j))).2
      have hsucc : ofNat (j + 1) = ofNat j + 1 := by
        change ofQ (Q.ofNat (j + 1)) = ofQ (Q.ofNat j) + ofQ (Q.ofNat 1)
        rw [← ofQ_add]
        apply Quotient.sound
        apply RegSeq.eq_of_approx
        intro r
        refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
        change ((j + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((j : Int) * 1 + 1 * 1) * 1
        simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
      have h1 := le_trans (add_le_add_right ih (ofQ (Q.invNat k))) hspec
      rw [add_assoc] at h1
      have h2 : ofNat (j + 1) * ofQ (Q.invNat k) = ofNat j * ofQ (Q.invNat k) + ofQ (Q.invNat k) := by
        rw [hsucc, right_distrib, one_mul]
      rw [h2]; exact h1
  -- Contradicts u (idx j) ≤ B for large j!
  obtain ⟨M, hM⟩ := archimedean ((B - u 0) * ofNat (k + 1))
  let j := M + 1
  have hlb := hidx_lb j
  have hub := hB (idx j)
  have hcomb : ofNat j * ofQ (Q.invNat k) ≤ B - u 0 := by
    have := add_le_add_right (le_trans hlb hub) (-u 0)
    rw [add_comm (u 0), add_assoc, add_neg_cancel, add_zero] at this
    exact this
  have h1 : ofQ (Q.invNat k) * ofNat (k + 1) = 1 := by
    rw [ofNat, ← ofQ_mul]
    apply Quotient.sound
    apply RegSeq.eq_of_approx
    intro r
    refine ⟨0, fun _ _ => ?_⟩
    have heqv : Q.eqv (Q.invNat k * Q.ofNat (k + 1)) (Q.ofNat 1) := by
      change (1 * ((k + 1 : Nat) : Int)) * 1 = 1 * (((k + 1) * 1 : Nat) : Int)
      simp only [Int.natCast_mul, Int.natCast_one]; grind
    exact Q.le_trans (q_abs_sub_zero heqv) (Q.invNat_nonneg r)
  have hmul := mul_le_mul_of_nonneg_right hcomb ((ofQ_le_iff (Q.ofNat 0) (Q.ofNat (k + 1))).mpr (by change (0 : Int) * 1 ≤ ((k + 1 : Nat) : Int) * 1; omega))
  change ofNat j * ofQ (Q.invNat k) * ofNat (k + 1) ≤ (B - u 0) * ofNat (k + 1) at hmul
  rw [mul_assoc, h1, mul_one] at hmul
  have hcontra := le_trans hmul hM
  have hle_q := (ofQ_le_iff (Q.ofNat (M + 1)) (Q.ofNat M)).mp hcontra
  change ((M + 1 : Nat) : Int) * 1 ≤ (M : Int) * 1 at hle_q; omega

theorem tendsTo_sub {u v : Nat → Real} {L1 L2 : Real}
    (hu : tendsTo u L1) (hv : tendsTo v L2) : tendsTo (fun n => u n - v n) (L1 - L2) := by
  have hvneg : tendsTo (fun n => -v n) (-L2) := by
    intro k
    obtain ⟨N, hN⟩ := hv k
    refine ⟨N, fun n hn => ?_⟩
    have heq : -v n - -L2 = -(v n - L2) := by
      rw [sub_eq_add_neg, sub_eq_add_neg, neg_neg]
      have h1 : (v n + -L2) + (-v n + L2) = 0 := by
        rw [add_assoc, ← add_assoc (-L2), add_comm (-L2) (-v n), add_assoc (-v n), neg_add_cancel, add_zero, add_neg_cancel]
      have h2 := congrArg (-(v n + -L2) + ·) h1
      rw [← add_assoc, neg_add_cancel, zero_add, add_zero] at h2
      exact h2
    rw [heq, abs_neg]; exact hN n hn
  exact tendsTo_add hu hvneg

theorem tendsTo_mul {u v : Nat → Real} {L1 L2 : Real}
    (hu : tendsTo u L1) (hv : tendsTo v L2) : tendsTo (fun n => u n * v n) (L1 * L2) := by
  -- Find M ≥ 1 bounding |L1|, |L2|, and |u n| for n ≥ N0
  obtain ⟨N0, hN0⟩ := hu 0
  obtain ⟨M1, hM1⟩ := archimedean (abs L1 + 1)
  obtain ⟨M2, hM2⟩ := archimedean (abs L2 + 1)
  let M := max M1 M2 + 1
  have hM_pos : (0 : Real) < ofNat M := by
    constructor
    · exact (ofQ_le_iff (Q.ofNat 0) (Q.ofNat M)).mpr (by change (0 : Int) * 1 ≤ (M : Int) * 1; omega)
    · intro h
      have hle := (ofQ_le_iff (Q.ofNat M) (Q.ofNat 0)).mp (by change ofNat M ≤ 0; rw [← h]; exact le_refl 0)
      change (M : Int) * 1 ≤ (0 : Int) * 1 at hle; omega
  have hL2_le : abs L2 ≤ ofNat M := by
    have h1 : abs L2 ≤ abs L2 + 1 := by
      have := add_le_add_left zero_lt_one.1 (abs L2); rwa [add_zero] at this
    have h2 : ofNat M2 ≤ ofNat M := (ofQ_le_iff _ _).mpr (by change (M2 : Int) * 1 ≤ (M : Int) * 1; omega)
    exact le_trans h1 (le_trans hM2 h2)
  have hu_le : ∀ n, N0 ≤ n → abs (u n) ≤ ofNat M := fun n hn => by
    have h1 := hN0 n hn
    have htri : abs (u n) ≤ abs (u n - L1) + abs L1 := by
      have heq : u n = (u n - L1) + L1 := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      conv => lhs; rw [heq]
      exact abs_add_le _ _
    have hinv0 : ofQ (Q.invNat 0) = 1 := by
      apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
      refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
      change (1 : Int) * 1 = 1 * ((0 + 1 : Nat) : Int); omega
    rw [hinv0] at h1
    have h2 : abs (u n) ≤ abs L1 + 1 := by
      rw [add_comm (abs L1)]; exact le_trans htri (add_le_add_right h1 (abs L1))
    have h3 : ofNat M1 ≤ ofNat M := (ofQ_le_iff _ _).mpr (by change (M1 : Int) * 1 ≤ (M : Int) * 1; omega)
    exact le_trans h2 (le_trans hM1 h3)
  intro k
  let j := 2 * M * (k + 1) - 1
  obtain ⟨N1, hN1⟩ := hu j
  obtain ⟨N2, hN2⟩ := hv j
  refine ⟨max N0 (max N1 N2), fun n hn => ?_⟩
  have hsplit : u n * v n - L1 * L2 = u n * (v n - L2) + (u n - L1) * L2 := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, left_distrib, right_distrib, mul_neg, neg_mul]
    rw [add_assoc, ← add_assoc (-(u n * L2)), neg_add_cancel, zero_add]
  rw [hsplit]
  have hn0 : N0 ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn)
  have ht1 : abs (u n * (v n - L2)) ≤ ofNat M * ofQ (Q.invNat j) := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (hu_le n hn0) (abs_nonneg _))
                   (mul_le_mul_of_nonneg_left hM_pos.1 (hN2 n hn2))
  have ht2 : abs ((u n - L1) * L2) ≤ ofQ (Q.invNat j) * ofNat M := by
    rw [abs_mul]
    exact le_trans (mul_le_mul_of_nonneg_left (abs_nonneg _) hL2_le)
                   (mul_le_mul_of_nonneg_right (hN1 n hn1) hM_pos.1)
  rw [mul_comm (ofQ (Q.invNat j)) (ofNat M)] at ht2
  have hsum : ofNat M * ofQ (Q.invNat j) + ofNat M * ofQ (Q.invNat j) ≤ ofQ (Q.invNat k) := by
    change ofQ (Q.ofNat M) * ofQ (Q.invNat j) + ofQ (Q.ofNat M) * ofQ (Q.invNat j) ≤ ofQ (Q.invNat k)
    rw [← ofQ_mul, ← ofQ_add, ofQ_le_iff]
    have hj : j + 1 = 2 * M * (k + 1) := Nat.sub_add_cancel (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.succ_pos k))
    change (((M : Int) * 1) * ((1 * (j + 1) : Nat) : Int) + ((M : Int) * 1) * ((1 * (j + 1) : Nat) : Int)) * ((k + 1 : Nat) : Int) ≤
           1 * (((1 * (j + 1)) * (1 * (j + 1)) : Nat) : Int)
    rw [hj]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact le_trans (abs_add_le _ _) (le_trans (add_le_add ht1 ht2) hsum)

/-! ### Square Root on Real -/

def half : Real := ofQ ⟨1, 2, by omega⟩

theorem half_add_half : half + half = 1 := by
  unfold half
  rw [← ofQ_add]
  apply Quotient.sound; apply RegSeq.eq_of_approx; intro k
  refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg k)⟩
  change (1 * 2 + 1 * 2 : Int) * 1 = 1 * ((2 * 2 : Nat) : Int); omega

theorem half_pos : (0 : Real) < half := by
  constructor
  · exact (ofQ_le_iff (Q.ofNat 0) ⟨1, 2, by omega⟩).mpr (by change (0 : Int) * 2 ≤ 1 * 1; omega)
  · intro h
    have hle := (ofQ_le_iff ⟨1, 2, by omega⟩ (Q.ofNat 0)).mp (by change half ≤ 0; rw [← h]; exact le_refl 0)
    change (1 : Int) * 1 ≤ 0 * 2 at hle; omega

theorem half_pow_nonneg (n : Nat) : 0 ≤ half ^ n := by
  induction n with
  | zero => exact zero_lt_one.1
  | succ n ih => exact mul_nonneg ih half_pos.1

theorem half_pow_le_invNat (n : Nat) : half ^ n ≤ ofQ (Q.invNat n) := by
  -- 2^n ≥ n + 1, and (2^n) * half^n = 1
  have hpow2 : ∀ k : Nat, ofNat (2 ^ k) * half ^ k = 1 := by
    intro k
    induction k with
    | zero => exact mul_one 1
    | succ k ih =>
      have h2k : ofNat (2 ^ (k + 1)) = ofNat (2 ^ k) * ofNat 2 := by
        change ofQ (Q.ofNat (2 ^ k * 2)) = ofQ (Q.ofNat (2 ^ k)) * ofQ (Q.ofNat 2)
        rw [← ofQ_mul]
        apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
        refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
        change ((2 ^ k * 2 : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((2 ^ k : Nat) : Int) * (2 : Int) * 1
        simp only [Int.natCast_mul, Int.natCast_one]; grind
      have h2h : ofNat 2 * half = 1 := by
        change ofQ (Q.ofNat 2) * ofQ ⟨1, 2, by omega⟩ = ofQ (Q.ofNat 1)
        rw [← ofQ_mul]
        apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
        refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
        change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
      change ofNat (2 ^ (k + 1)) * (half ^ k * half) = 1
      rw [h2k, mul_assoc, ← mul_assoc (ofNat 2), mul_comm (ofNat 2) (half ^ k), mul_assoc (half ^ k), h2h, mul_one, ih]
  have hge : n + 1 ≤ 2 ^ n := by
    induction n with
    | zero => omega
    | succ n ih =>
      have : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
      omega
  have hle_nat : ofNat (n + 1) ≤ ofNat (2 ^ n) :=
    (ofQ_le_iff _ _).mpr (by change ((n + 1 : Nat) : Int) * 1 ≤ ((2 ^ n : Nat) : Int) * 1; omega)
  have hmul := mul_le_mul_of_nonneg_right hle_nat (half_pow_nonneg n)
  rw [hpow2 n] at hmul
  have hmul2 := mul_le_mul_of_nonneg_left (invNat_pos n).1 hmul
  have hinv : ofQ (Q.invNat n) * ofNat (n + 1) = 1 := by
    change ofQ (Q.invNat n) * ofQ (Q.ofNat (n + 1)) = ofQ (Q.ofNat 1)
    rw [← ofQ_mul]
    apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
    refine ⟨0, fun _ _ => Q.le_trans (q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
    change (1 * ((n + 1 : Nat) : Int)) * 1 = 1 * (((n + 1) * 1 : Nat) : Int)
    simp only [Int.natCast_mul, Int.natCast_one]; grind
  rw [← mul_assoc, hinv, one_mul, mul_one] at hmul2
  exact hmul2

theorem tendsTo_half_pow : tendsTo (fun n => half ^ n) 0 := by
  intro k
  refine ⟨k, fun n hn => ?_⟩
  have hz : half ^ n - 0 = half ^ n := by
    rw [sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
    rw [h0, add_zero]
  rw [hz, abs_of_nonneg (half_pow_nonneg n)]
  exact le_trans (half_pow_le_invNat n) ((ofQ_le_iff _ _).mpr (Q.invNat_anti hn))

private noncomputable def sqrtStep (x : Real) (p : Real × Real) : Real × Real :=
  open Classical in
  let mid := (p.1 + p.2) * half
  if mid * mid ≤ x then (mid, p.2) else (p.1, mid)

private noncomputable def sqrtSeq (x : Real) : Nat → Real × Real
  | 0 => (0, x + 1)
  | n + 1 => sqrtStep x (sqrtSeq x n)

noncomputable def sqrt (x : Real) : Real :=
  lim (fun n => (sqrtSeq x n).1)

theorem sqrt_spec {x : Real} (hx : 0 ≤ x) : 0 ≤ sqrt x ∧ sqrt x * sqrt x = x := by
  have hinv : ∀ n : Nat,
      0 ≤ (sqrtSeq x n).1 ∧
      (sqrtSeq x n).1 ≤ (sqrtSeq x n).2 ∧
      (sqrtSeq x n).1 * (sqrtSeq x n).1 ≤ x ∧
      x ≤ (sqrtSeq x n).2 * (sqrtSeq x n).2 ∧
      (sqrtSeq x n).2 - (sqrtSeq x n).1 = (x + 1) * half ^ n := by
    intro n
    induction n with
    | zero =>
      change 0 ≤ (0 : Real) ∧ (0 : Real) ≤ x + 1 ∧ (0 : Real) * 0 ≤ x ∧
             x ≤ (x + 1) * (x + 1) ∧ (x + 1) - 0 = (x + 1) * (1 : Real)
      have hx1 : 0 ≤ x + 1 := add_le_add hx zero_lt_one.1 |> fun h => by rwa [add_zero] at h
      have hsq : x ≤ (x + 1) * (x + 1) := by
        have h1 : (x + 1) * (x + 1) = x * x + (x + x) + 1 := by
          rw [left_distrib, right_distrib, right_distrib, one_mul, mul_one, mul_one, ← add_assoc, add_assoc (x * x)]
        rw [h1]
        have hnn1 : 0 ≤ x * x := mul_nonneg hx hx
        have hle1 : x ≤ x + (x + 1) := by
          have := add_le_add_left hx1 x; rwa [add_zero] at this
        have hle2 : x + (x + 1) ≤ x * x + (x + x) + 1 := by
          have := add_le_add_right hnn1 (x + (x + 1))
          rw [zero_add] at this
          have heq : x * x + (x + (x + 1)) = x * x + (x + x) + 1 := by
            rw [← add_assoc x x 1, ← add_assoc (x * x)]
          rwa [heq] at this
        exact le_trans hle1 hle2
      have hsub : (x + 1) - 0 = (x + 1) * (1 : Real) := by
        rw [sub_eq_add_neg, mul_one]
        have h0 : -(0 : Real) = 0 := by have := add_neg_cancel (0 : Real); rwa [zero_add] at this
        rw [h0, add_zero]
      exact ⟨le_refl 0, hx1, by rw [mul_zero]; exact hx, hsq, hsub⟩
    | succ n ih =>
      obtain ⟨h0, hle, hlo2, hhi2, hdiff⟩ := ih
      let a := (sqrtSeq x n).1
      let b := (sqrtSeq x n).2
      let m := (a + b) * half
      have ham : a ≤ m := by
        have h1 : a + a ≤ a + b := add_le_add_left hle a
        have h2 := mul_le_mul_of_nonneg_right h1 half_pos.1
        rw [right_distrib, ← left_distrib, half_add_half, mul_one] at h2
        exact h2
      have hmb : m ≤ b := by
        have h1 : a + b ≤ b + b := add_le_add_right hle b
        have h2 := mul_le_mul_of_nonneg_right h1 half_pos.1
        rw [right_distrib b b half, ← left_distrib b half half, half_add_half, mul_one] at h2
        exact h2
      have hbm_diff : b - m = (b - a) * half := by
        have h1 : b * half + b * half = b := by rw [← left_distrib, half_add_half, mul_one]
        have h2 : (b - a) * half + m = b := by
          change (b - a) * half + (a + b) * half = b
          rw [← right_distrib, sub_eq_add_neg, add_assoc, ← add_assoc (-a), neg_add_cancel, zero_add,
              right_distrib, h1]
        have h3 := congrArg (· + -m) h2
        rw [add_assoc, add_neg_cancel, add_zero] at h3
        exact h3.symm
      have hma_diff : m - a = (b - a) * half := by
        have h1 : a * half + a * half = a := by rw [← left_distrib, half_add_half, mul_one]
        have h2 : (b - a) * half + a = m := by
          change (b - a) * half + a = (a + b) * half
          have h3 : (b - a) * half + (a * half + a * half) = (a + b) * half := by
            rw [← add_assoc, ← right_distrib, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero,
                ← right_distrib, add_comm b a]
          rwa [h1] at h3
        have h3 := congrArg (· + -a) h2
        rw [add_assoc, add_neg_cancel, add_zero] at h3
        exact h3.symm
      by_cases hm : m * m ≤ x
      · have hstep : sqrtSeq x (n + 1) = (m, b) := by
          change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (m, b)
          open Classical in simp [hm]
        rw [hstep]
        refine ⟨le_trans h0 ham, hmb, hm, hhi2, ?_⟩
        change b - m = (x + 1) * (half ^ n * half)
        rw [hbm_diff, hdiff, mul_assoc]
      · have hstep : sqrtSeq x (n + 1) = (a, m) := by
          change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (a, m)
          open Classical in simp [hm]
        rw [hstep]
        refine ⟨h0, ham, hlo2, (lt_of_not_le hm).1, ?_⟩
        change m - a = (x + 1) * (half ^ n * half)
        rw [hma_diff, hdiff, mul_assoc]
  have hmono : ∀ n, (sqrtSeq x n).1 ≤ (sqrtSeq x (n + 1)).1 := fun n => by
    obtain ⟨_, hle, _, _, _⟩ := hinv n
    let a := (sqrtSeq x n).1
    let b := (sqrtSeq x n).2
    let m := (a + b) * half
    by_cases hm : m * m ≤ x
    · have hstep : sqrtSeq x (n + 1) = (m, b) := by
        change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (m, b); open Classical in simp [hm]
      rw [hstep]
      have h1 : a + a ≤ a + b := add_le_add_left hle a
      have h2 := mul_le_mul_of_nonneg_right h1 half_pos.1
      rw [right_distrib, ← left_distrib, half_add_half, mul_one] at h2; exact h2
    · have hstep : sqrtSeq x (n + 1) = (a, m) := by
        change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (a, m); open Classical in simp [hm]
      rw [hstep]; exact le_refl _
  have hbd : ∃ B : Real, ∀ n, (sqrtSeq x n).1 ≤ B := by
    refine ⟨x + 1, fun n => ?_⟩
    have hhi_anti : ∀ k, (sqrtSeq x k).2 ≤ x + 1 := by
      intro k
      induction k with
      | zero => exact le_refl _
      | succ k ihk =>
        obtain ⟨_, hlek, _, _, _⟩ := hinv k
        let a := (sqrtSeq x k).1
        let b := (sqrtSeq x k).2
        let m := (a + b) * half
        by_cases hm : m * m ≤ x
        · have hstep : sqrtSeq x (k + 1) = (m, b) := by
            change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (m, b); open Classical in simp [hm]
          rw [hstep]; exact ihk
        · have hstep : sqrtSeq x (k + 1) = (a, m) := by
            change (open Classical in if m * m ≤ x then (m, b) else (a, m)) = (a, m); open Classical in simp [hm]
          rw [hstep]
          have h1 : a + b ≤ b + b := add_le_add_right hlek b
          have h2 := mul_le_mul_of_nonneg_right h1 half_pos.1
          rw [right_distrib b b half, ← left_distrib b half half, half_add_half, mul_one] at h2
          exact le_trans h2 ihk
    exact le_trans (hinv n).2.1 (hhi_anti n)
  have hcauchy : isCauchy (fun n => (sqrtSeq x n).1) := monotone_bounded_cauchy hmono hbd
  have hlo_tends : tendsTo (fun n => (sqrtSeq x n).1) (sqrt x) := tendsTo_lim hcauchy
  have hhi_tends : tendsTo (fun n => (sqrtSeq x n).2) (sqrt x) := by
    have hdiff_tends : tendsTo (fun n => (x + 1) * half ^ n) 0 := by
      have := tendsTo_mul (tendsTo_const (x + 1)) tendsTo_half_pow
      rwa [mul_zero] at this
    have hsum := tendsTo_add hlo_tends hdiff_tends
    rw [add_zero] at hsum
    have heq : (fun n => (sqrtSeq x n).1 + (x + 1) * half ^ n) = (fun n => (sqrtSeq x n).2) := by
      funext n
      rw [← (hinv n).2.2.2.2, sub_eq_add_neg, add_comm ((sqrtSeq x n).2), ← add_assoc, add_neg_cancel, zero_add]
    rwa [heq] at hsum
  constructor
  · exact tendsTo_le (tendsTo_const 0) hlo_tends (fun n => (hinv n).1)
  · apply le_antisymm
    · exact tendsTo_le (tendsTo_mul hlo_tends hlo_tends) (tendsTo_const x) (fun n => (hinv n).2.2.1)
    · exact tendsTo_le (tendsTo_const x) (tendsTo_mul hhi_tends hhi_tends) (fun n => (hinv n).2.2.2.1)

theorem sqrt_nonneg {x : Real} (hx : 0 ≤ x) : 0 ≤ sqrt x := (sqrt_spec hx).1
theorem sqrt_mul_self {x : Real} (hx : 0 ≤ x) : sqrt x * sqrt x = x := (sqrt_spec hx).2

theorem sqrt_unique {x y : Real} (hy : 0 ≤ y) (hsq : y * y = x) : sqrt x = y := by
  have hx : 0 ≤ x := hsq ▸ mul_nonneg hy hy
  have h1 := sqrt_nonneg hx
  have h2 := sqrt_mul_self hx
  have hdiff : (sqrt x - y) * (sqrt x + y) = 0 := by
    rw [sub_eq_add_neg, right_distrib, left_distrib, left_distrib, neg_mul, neg_mul, h2, hsq]
    rw [mul_comm (sqrt x) y, add_assoc, ← add_assoc (y * sqrt x), add_neg_cancel, zero_add, add_neg_cancel]
  cases le_total (sqrt x) y with
  | inl hle =>
    by_cases heq : sqrt x = y
    · exact heq
    · have hsum_pos : 0 < sqrt x + y := by
        refine ⟨add_le_add h1 hy |> fun h => by rwa [add_zero] at h, fun hz => ?_⟩
        have hy0 : y ≤ 0 := by
          have := add_le_add_right h1 y; rw [zero_add, ← hz] at this; exact this
        have hyz : y = 0 := le_antisymm hy0 hy
        have hxz : sqrt x = 0 := by rw [hyz, add_zero] at hz; exact hz.symm
        exact heq (hxz.trans hyz.symm)
      have h0 : sqrt x - y = 0 := by
        have := congrArg (· * inv (sqrt x + y)) hdiff
        rw [mul_assoc, mul_inv_cancel hsum_pos.2.symm, mul_one, zero_mul] at this
        exact this
      have := congrArg (· + y) h0
      rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
      exact absurd this heq
  | inr hle =>
    by_cases heq : sqrt x = y
    · exact heq
    · have hsum_pos : 0 < sqrt x + y := by
        refine ⟨add_le_add h1 hy |> fun h => by rwa [add_zero] at h, fun hz => ?_⟩
        have hy0 : y ≤ 0 := by
          have := add_le_add_right h1 y; rw [zero_add, ← hz] at this; exact this
        have hyz : y = 0 := le_antisymm hy0 hy
        have hxz : sqrt x = 0 := by rw [hyz, add_zero] at hz; exact hz.symm
        exact heq (hxz.trans hyz.symm)
      have h0 : sqrt x - y = 0 := by
        have := congrArg (· * inv (sqrt x + y)) hdiff
        rw [mul_assoc, mul_inv_cancel hsum_pos.2.symm, mul_one, zero_mul] at this
        exact this
      have := congrArg (· + y) h0
      rw [zero_add, sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero] at this
      exact absurd this heq

theorem sqrt_sq {x : Real} (hx : 0 ≤ x) : sqrt (x * x) = x := sqrt_unique hx rfl

theorem sqrt_mul {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : sqrt (x * y) = sqrt x * sqrt y := by
  apply sqrt_unique (mul_nonneg (sqrt_nonneg hx) (sqrt_nonneg hy))
  rw [mul_assoc, ← mul_assoc (sqrt y), mul_comm (sqrt y) (sqrt x), mul_assoc (sqrt x),
      ← mul_assoc (sqrt x), sqrt_mul_self hx, sqrt_mul_self hy]

theorem sqrt_le_sqrt {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) : sqrt x ≤ sqrt y := by
  have hy : 0 ≤ y := le_trans hx hxy
  cases le_total (sqrt x) (sqrt y) with
  | inl h => exact h
  | inr h =>
    have hsq : sqrt y * sqrt y ≤ sqrt x * sqrt x :=
      le_trans (mul_le_mul_of_nonneg_left (sqrt_nonneg hy) h) (mul_le_mul_of_nonneg_right h (sqrt_nonneg hx))
    rw [sqrt_mul_self hx, sqrt_mul_self hy] at hsq
    have heq : x = y := le_antisymm hxy hsq
    rw [heq]; exact le_refl _

end Real

/-! ## Section 4: Complex Numbers C -/

structure C where
  re : Real
  im : Real

namespace C

def ofReal (x : Real) : C := ⟨x, 0⟩
def ofNat (n : Nat) : C := ⟨Real.ofNat n, 0⟩

def add (z w : C) : C := ⟨z.re + w.re, z.im + w.im⟩
def neg (z : C) : C := ⟨-z.re, -z.im⟩
def sub (z w : C) : C := add z (neg w)
def mul (z w : C) : C := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩

def normSq (z : C) : Real := z.re * z.re + z.im * z.im
noncomputable def norm (z : C) : Real := Real.sqrt (normSq z)

noncomputable def inv (z : C) : C :=
  let d := normSq z
  ⟨z.re * Real.inv d, (-z.im) * Real.inv d⟩

noncomputable def div (z w : C) : C := mul z (inv w)

def pow (z : C) : Nat → C
  | 0 => ofNat 1
  | n + 1 => mul (pow z n) z

instance : Zero C := ⟨ofNat 0⟩
instance : One C := ⟨ofNat 1⟩
instance : Add C := ⟨add⟩
instance : Neg C := ⟨neg⟩
instance : Sub C := ⟨sub⟩
instance : Mul C := ⟨mul⟩
noncomputable instance : Div C := ⟨div⟩
instance : HPow C Nat C := ⟨pow⟩
instance : OfNat C n := ⟨ofNat n⟩

theorem ext {z w : C} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp at h1 h2; rw [h1, h2]

theorem sq_nonneg (x : Real) : 0 ≤ x * x := by
  cases Real.le_total 0 x with
  | inl h => exact Real.mul_nonneg h h
  | inr h =>
    have hnx : 0 ≤ -x := by
      have := Real.neg_le_neg h
      have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
      rwa [h0] at this
    have := Real.mul_nonneg hnx hnx
    rwa [Real.neg_mul, Real.mul_neg, Real.neg_neg] at this

theorem normSq_nonneg (z : C) : 0 ≤ normSq z := by
  unfold normSq
  have := Real.add_le_add (sq_nonneg z.re) (sq_nonneg z.im)
  rwa [Real.add_zero] at this

theorem norm_nonneg (z : C) : 0 ≤ norm z := Real.sqrt_nonneg (normSq_nonneg z)

theorem norm_sq (z : C) : norm z * norm z = normSq z := Real.sqrt_mul_self (normSq_nonneg z)

theorem normSq_eq_zero {z : C} : normSq z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hre : z.re * z.re = 0 := by
      apply Real.le_antisymm _ (sq_nonneg z.re)
      have h1 := Real.add_le_add_left (sq_nonneg z.im) (z.re * z.re)
      rw [Real.add_zero] at h1
      exact Real.le_trans h1 (by change normSq z ≤ 0; rw [h]; exact Real.le_refl 0)
    have him : z.im * z.im = 0 := by
      apply Real.le_antisymm _ (sq_nonneg z.im)
      have h1 := Real.add_le_add_right (sq_nonneg z.re) (z.im * z.im)
      rw [Real.zero_add] at h1
      exact Real.le_trans h1 (by change normSq z ≤ 0; rw [h]; exact Real.le_refl 0)
    have hre0 : z.re = 0 := by
      apply Classical.byContradiction; intro hne
      have := congrArg (· * Real.inv z.re) hre
      rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.zero_mul] at this
      exact hne this
    have him0 : z.im = 0 := by
      apply Classical.byContradiction; intro hne
      have := congrArg (· * Real.inv z.im) him
      rw [Real.mul_assoc, Real.mul_inv_cancel hne, Real.mul_one, Real.zero_mul] at this
      exact hne this
    exact ext hre0 him0
  · intro h; rw [h]; unfold normSq; change (0 : Real) * 0 + 0 * 0 = 0
    rw [Real.mul_zero, Real.add_zero]

theorem norm_eq_zero {z : C} : norm z = 0 ↔ z = 0 := by
  constructor
  · intro h
    have hsq : normSq z = 0 := by rw [← norm_sq z, h, Real.mul_zero]
    exact normSq_eq_zero.mp hsq
  · intro h; rw [h]; unfold norm
    have h0 : normSq 0 = 0 := normSq_eq_zero.mpr rfl
    rw [h0]; exact Real.sqrt_unique (Real.le_refl 0) (Real.mul_zero 0)

theorem norm_zero : norm 0 = 0 := norm_eq_zero.mpr rfl

theorem norm_one : norm 1 = 1 := by
  unfold norm normSq
  change Real.sqrt ((1 : Real) * 1 + 0 * 0) = 1
  rw [Real.mul_one, Real.mul_zero, Real.add_zero]
  exact Real.sqrt_unique Real.zero_lt_one.1 (Real.mul_one 1)

theorem norm_ofReal (x : Real) : norm (ofReal x) = Real.abs x := by
  unfold norm normSq ofReal
  dsimp only
  rw [Real.mul_zero, Real.add_zero]
  apply Real.sqrt_unique (Real.abs_nonneg x)
  rw [← Real.abs_mul, Real.abs_of_nonneg (sq_nonneg x)]

theorem abs_re_le_norm (z : C) : Real.abs z.re ≤ norm z := by
  rw [← norm_ofReal z.re]
  apply Real.sqrt_le_sqrt (sq_nonneg z.re |> fun h => by unfold normSq ofReal; dsimp only; rwa [Real.mul_zero, Real.add_zero])
  unfold normSq ofReal; dsimp only; rw [Real.mul_zero, Real.add_zero]
  have := Real.add_le_add_left (sq_nonneg z.im) (z.re * z.re); rwa [Real.add_zero] at this

theorem abs_im_le_norm (z : C) : Real.abs z.im ≤ norm z := by
  rw [← norm_ofReal z.im]
  apply Real.sqrt_le_sqrt (sq_nonneg z.im |> fun h => by unfold normSq ofReal; dsimp only; rwa [Real.mul_zero, Real.add_zero])
  unfold normSq ofReal; dsimp only; rw [Real.mul_zero, Real.add_zero]
  have := Real.add_le_add_right (sq_nonneg z.re) (z.im * z.im); rwa [Real.zero_add] at this

theorem norm_le_abs_re_add_abs_im (z : C) : norm z ≤ Real.abs z.re + Real.abs z.im := by
  have hnn : 0 ≤ Real.abs z.re + Real.abs z.im := by
    have := Real.add_le_add (Real.abs_nonneg z.re) (Real.abs_nonneg z.im); rwa [Real.add_zero] at this
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt (normSq_nonneg z)
  unfold normSq
  have hre2 : z.re * z.re = Real.abs z.re * Real.abs z.re := by
    rw [← Real.abs_mul, Real.abs_of_nonneg (sq_nonneg z.re)]
  have him2 : z.im * z.im = Real.abs z.im * Real.abs z.im := by
    rw [← Real.abs_mul, Real.abs_of_nonneg (sq_nonneg z.im)]
  rw [hre2, him2, Real.left_distrib, Real.right_distrib, Real.right_distrib]
  have hcross : 0 ≤ Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.re := by
    have h1 := Real.mul_nonneg (Real.abs_nonneg z.re) (Real.abs_nonneg z.im)
    have h2 := Real.mul_nonneg (Real.abs_nonneg z.im) (Real.abs_nonneg z.re)
    have := Real.add_le_add h1 h2; rwa [Real.add_zero] at this
  have hrearr : Real.abs z.re * Real.abs z.re + Real.abs z.im * Real.abs z.re +
                (Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.im) =
                (Real.abs z.re * Real.abs z.re + Real.abs z.im * Real.abs z.im) +
                (Real.abs z.re * Real.abs z.im + Real.abs z.im * Real.abs z.re) := by
    let a := Real.abs z.re * Real.abs z.re
    let b := Real.abs z.im * Real.abs z.re
    let c := Real.abs z.re * Real.abs z.im
    let d := Real.abs z.im * Real.abs z.im
    change (a + b) + (c + d) = (a + d) + (c + b)
    rw [Real.add_assoc a b (c + d), ← Real.add_assoc b c d, Real.add_comm (b + c) d,
        ← Real.add_assoc a d (b + c), Real.add_comm b c]
  rw [hrearr]
  have := Real.add_le_add_left hcross (Real.abs z.re * Real.abs z.re + Real.abs z.im * Real.abs z.im)
  rwa [Real.add_zero] at this

theorem add_comm (z w : C) : z + w = w + z :=
  ext (Real.add_comm _ _) (Real.add_comm _ _)

theorem add_assoc (z w u : C) : (z + w) + u = z + (w + u) :=
  ext (Real.add_assoc _ _ _) (Real.add_assoc _ _ _)

theorem add_zero (z : C) : z + 0 = z :=
  ext (Real.add_zero _) (Real.add_zero _)

theorem zero_add (z : C) : 0 + z = z :=
  ext (Real.zero_add _) (Real.zero_add _)

theorem add_neg_cancel (z : C) : z + (-z) = 0 :=
  ext (Real.add_neg_cancel _) (Real.add_neg_cancel _)

theorem neg_add_cancel (z : C) : (-z) + z = 0 :=
  ext (Real.neg_add_cancel _) (Real.neg_add_cancel _)

theorem sub_eq_add_neg (z w : C) : z - w = z + (-w) := rfl

theorem mul_comm (z w : C) : z * w = w * z := by
  apply ext
  · change z.re * w.re - z.im * w.im = w.re * z.re - w.im * z.im
    rw [Real.mul_comm z.re w.re, Real.mul_comm z.im w.im]
  · change z.re * w.im + z.im * w.re = w.re * z.im + w.im * z.re
    rw [Real.mul_comm z.re w.im, Real.mul_comm z.im w.re, Real.add_comm]

theorem mul_one (z : C) : z * 1 = z := by
  apply ext
  · change z.re * 1 - z.im * 0 = z.re
    rw [Real.mul_one, Real.mul_zero, Real.sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
    rw [h0, Real.add_zero]
  · change z.re * 0 + z.im * 1 = z.im
    rw [Real.mul_zero, Real.mul_one, Real.zero_add]

theorem one_mul (z : C) : 1 * z = z := by rw [mul_comm, mul_one]

theorem mul_zero (z : C) : z * 0 = 0 := by
  apply ext
  · change z.re * 0 - z.im * 0 = 0
    rw [Real.mul_zero, Real.mul_zero, Real.sub_eq_add_neg, Real.add_neg_cancel]
  · change z.re * 0 + z.im * 0 = 0
    rw [Real.mul_zero, Real.mul_zero, Real.add_zero]

theorem zero_mul (z : C) : 0 * z = 0 := by rw [mul_comm, mul_zero]

theorem neg_add_real (a b : Real) : -(a + b) = -a + -b := by
  have h : (a + b) + (-a + -b) = 0 := by
    rw [Real.add_assoc, ← Real.add_assoc b, Real.add_comm b (-a), Real.add_assoc (-a), Real.add_neg_cancel, Real.add_zero, Real.add_neg_cancel]
  have h2 := congrArg (-(a + b) + ·) h
  rw [← Real.add_assoc, Real.neg_add_cancel, Real.zero_add, Real.add_zero] at h2
  exact h2.symm

theorem left_distrib (z w u : C) : z * (w + u) = z * w + z * u := by
  apply ext
  · change z.re * (w.re + u.re) - z.im * (w.im + u.im) =
           (z.re * w.re - z.im * w.im) + (z.re * u.re - z.im * u.im)
    rw [Real.left_distrib, Real.left_distrib, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, neg_add_real]
    rw [Real.add_assoc, ← Real.add_assoc (z.re * u.re), Real.add_comm (z.re * u.re) (-(z.im * w.im)),
        Real.add_assoc (-(z.im * w.im)), ← Real.add_assoc]
  · change z.re * (w.im + u.im) + z.im * (w.re + u.re) =
           (z.re * w.im + z.im * w.re) + (z.re * u.im + z.im * u.re)
    rw [Real.left_distrib, Real.left_distrib]
    rw [Real.add_assoc, ← Real.add_assoc (z.re * u.im), Real.add_comm (z.re * u.im) (z.im * w.re),
        Real.add_assoc (z.im * w.re), ← Real.add_assoc]

theorem right_distrib (z w u : C) : (z + w) * u = z * u + w * u := by
  rw [mul_comm, left_distrib, mul_comm u z, mul_comm u w]

theorem mul_assoc (z w u : C) : (z * w) * u = z * (w * u) := by
  apply ext
  · change (z.re * w.re - z.im * w.im) * u.re - (z.re * w.im + z.im * w.re) * u.im =
           z.re * (w.re * u.re - w.im * u.im) - z.im * (w.re * u.im + w.im * u.re)
    simp only [Real.sub_eq_add_neg, Real.right_distrib, Real.left_distrib, Real.neg_mul, Real.mul_neg, neg_add_real, Real.mul_assoc]
    -- Rearrange 4 summands: A + (-B) + (-C + -D) = A + (-C) + (-D + -B)
    rw [Real.add_assoc (z.re * (w.re * u.re)), ← Real.add_assoc (-(z.im * (w.im * u.re))),
        Real.add_comm (-(z.im * (w.im * u.re))) (-(z.re * (w.im * u.im))),
        Real.add_assoc (-(z.re * (w.im * u.im))), Real.add_comm (-(z.im * (w.im * u.re))),
        ← Real.add_assoc (z.re * (w.re * u.re))]
  · change (z.re * w.re - z.im * w.im) * u.im + (z.re * w.im + z.im * w.re) * u.re =
           z.re * (w.re * u.im + w.im * u.re) + z.im * (w.re * u.re - w.im * u.im)
    simp only [Real.sub_eq_add_neg, Real.right_distrib, Real.left_distrib, Real.neg_mul, Real.mul_neg, Real.mul_assoc]
    rw [Real.add_assoc (z.re * (w.re * u.im)), ← Real.add_assoc (-(z.im * (w.im * u.im))),
        Real.add_comm (-(z.im * (w.im * u.im))) (z.re * (w.im * u.re)),
        Real.add_assoc (z.re * (w.im * u.re)), Real.add_comm (-(z.im * (w.im * u.im))),
        ← Real.add_assoc (z.re * (w.re * u.im))]

theorem mul_inv_cancel {z : C} (hz : z ≠ 0) : z * inv z = 1 := by
  have hd : normSq z ≠ 0 := fun h => hz (normSq_eq_zero.mp h)
  apply ext
  · change z.re * (z.re * Real.inv (normSq z)) - z.im * ((-z.im) * Real.inv (normSq z)) = 1
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_neg, Real.neg_mul, Real.sub_eq_add_neg, Real.neg_neg,
        ← Real.right_distrib]
    exact Real.mul_inv_cancel hd
  · change z.re * ((-z.im) * Real.inv (normSq z)) + z.im * (z.re * Real.inv (normSq z)) = 0
    rw [← Real.mul_assoc, ← Real.mul_assoc, Real.mul_neg, Real.neg_mul, Real.mul_comm z.im z.re, Real.neg_add_cancel]

theorem normSq_mul (z w : C) : normSq (z * w) = normSq z * normSq w := by
  unfold normSq
  change (z.re * w.re - z.im * w.im) * (z.re * w.re - z.im * w.im) +
         (z.re * w.im + z.im * w.re) * (z.re * w.im + z.im * w.re) =
         (z.re * z.re + z.im * z.im) * (w.re * w.re + w.im * w.im)
  simp only [Real.sub_eq_add_neg, Real.left_distrib, Real.right_distrib, Real.neg_mul, Real.mul_neg, neg_add_real, Real.neg_neg]
  have hc1 : z.re * w.re * (z.im * w.im) = z.re * w.im * (z.im * w.re) := by
    have : ∀ a b c d : Real, a * b * (c * d) = a * d * (c * b) := fun a b c d => by
      rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc b c d, Real.mul_comm b c,
          Real.mul_assoc c b d, Real.mul_comm b d, ← Real.mul_assoc c d b, Real.mul_comm c d,
          Real.mul_assoc d c b]
    exact this z.re w.re z.im w.im
  have hc2 : z.im * w.im * (z.re * w.re) = z.im * w.re * (z.re * w.im) := by
    have : ∀ a b c d : Real, a * b * (c * d) = a * d * (c * b) := fun a b c d => by
      rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc b c d, Real.mul_comm b c,
          Real.mul_assoc c b d, Real.mul_comm b d, ← Real.mul_assoc c d b, Real.mul_comm c d,
          Real.mul_assoc d c b]
    exact this z.im w.im z.re w.re
  have h1 : z.re * w.re * (z.re * w.re) = z.re * z.re * (w.re * w.re) := by
    rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc w.re z.re, Real.mul_comm w.re z.re, Real.mul_assoc z.re]
  have h2 : z.im * w.im * (z.im * w.im) = z.im * z.im * (w.im * w.im) := by
    rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc w.im z.im, Real.mul_comm w.im z.im, Real.mul_assoc z.im]
  have h3 : z.re * w.im * (z.re * w.im) = z.re * z.re * (w.im * w.im) := by
    rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc w.im z.re, Real.mul_comm w.im z.re, Real.mul_assoc z.re]
  have h4 : z.im * w.re * (z.im * w.re) = z.im * z.im * (w.re * w.re) := by
    rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc w.re z.im, Real.mul_comm w.re z.im, Real.mul_assoc z.im]
  rw [hc1, hc2, h1, h2, h3, h4]
  -- Cancel the two cross-term pairs and match the 4 remaining squares
  let A := z.re * z.re * (w.re * w.re)
  let B := z.im * z.im * (w.im * w.im)
  let C1 := z.re * z.re * (w.im * w.im)
  let D := z.im * z.im * (w.re * w.re)
  let X := z.re * w.im * (z.im * w.re)
  let Y := z.im * w.re * (z.re * w.im)
  change (A + -Y + (-X + B)) + (C1 + Y + (X + D)) = A + D + (C1 + B)
  have hrearr : (A + -Y + (-X + B)) + (C1 + Y + (X + D)) =
                (A + D + (C1 + B)) + ((-Y + Y) + (-X + X)) := by
    have t1 : (A + -Y) + (-X + B) = (A + B) + (-Y + -X) := by
      rw [Real.add_assoc A (-Y), ← Real.add_assoc (-Y) (-X) B, Real.add_comm (-Y + -X) B, ← Real.add_assoc A B]
    have t2 : (C1 + Y) + (X + D) = (C1 + D) + (Y + X) := by
      rw [Real.add_assoc C1 Y, ← Real.add_assoc Y X D, Real.add_comm (Y + X) D, ← Real.add_assoc C1 D]
    rw [t1, t2, Real.add_assoc (A + B), ← Real.add_assoc (-Y + -X), Real.add_comm (-Y + -X) (C1 + D),
        Real.add_assoc (C1 + D), ← Real.add_assoc (A + B)]
    congr 1
    · rw [Real.add_assoc A B (C1 + D), Real.add_comm C1 D, ← Real.add_assoc B D C1,
          Real.add_comm B D, Real.add_assoc D B C1, Real.add_comm B C1, ← Real.add_assoc A D (C1 + B)]
    · rw [Real.add_assoc (-Y) (-X), ← Real.add_assoc (-X) Y X, Real.add_comm (-X) Y, Real.add_assoc Y (-X) X,
          ← Real.add_assoc (-Y) Y (-X + X)]
  rw [hrearr, Real.neg_add_cancel, Real.neg_add_cancel, Real.add_zero, Real.add_zero]

theorem norm_mul (z w : C) : norm (z * w) = norm z * norm w := by
  unfold norm
  rw [normSq_mul, Real.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)]

theorem norm_pow (z : C) (n : Nat) : norm (z ^ n) = norm z ^ n := by
  induction n with
  | zero => exact norm_one
  | succ n ih =>
    change norm (z ^ n * z) = norm z ^ n * norm z
    rw [norm_mul, ih]

theorem norm_add_le (z w : C) : norm (z + w) ≤ norm z + norm w := by
  have hnn : 0 ≤ norm z + norm w := by
    have := Real.add_le_add (norm_nonneg z) (norm_nonneg w); rwa [Real.add_zero] at this
  rw [← Real.sqrt_sq hnn]
  apply Real.sqrt_le_sqrt (normSq_nonneg (z + w))
  -- Need normSq (z + w) ≤ (norm z + norm w)^2 = normSq z + 2 norm z norm w + normSq w
  -- Equivalently z.re*w.re + z.im*w.im ≤ norm z * norm w (Cauchy-Schwarz!)
  have hcs : z.re * w.re + z.im * w.im ≤ norm z * norm w := by
    have hsq : (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) ≤ normSq z * normSq w := by
      -- normSq z * normSq w - (z.re*w.re + z.im*w.im)^2 = (z.re*w.im - z.im*w.re)^2 ≥ 0
      have hdiff : (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) +
                   (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) =
                   normSq z * normSq w := by
        -- Notice this is normSq (⟨z.re, -z.im⟩ * w) = normSq ⟨z.re, -z.im⟩ * normSq w!
        let zbar : C := ⟨z.re, -z.im⟩
        have hbar : normSq zbar = normSq z := by
          unfold normSq; dsimp only [zbar]; rw [Real.neg_mul, Real.mul_neg, Real.neg_neg]
        have hm := normSq_mul zbar w
        rw [hbar] at hm
        rw [← hm]
        unfold normSq; dsimp only [zbar]
        change (z.re * w.im - z.im * w.re) * (z.re * w.im - z.im * w.re) +
               (z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im) =
               (z.re * w.re - (-z.im) * w.im) * (z.re * w.re - (-z.im) * w.im) +
               (z.re * w.im + (-z.im) * w.re) * (z.re * w.im + (-z.im) * w.re)
        rw [Real.neg_mul, Real.sub_eq_add_neg (z.re * w.re), Real.neg_neg,
            Real.sub_eq_add_neg (z.re * w.im), Real.add_comm]
        rw [Real.neg_mul]
      rw [← hdiff]
      have := Real.add_le_add_right (sq_nonneg (z.re * w.im - z.im * w.re)) ((z.re * w.re + z.im * w.im) * (z.re * w.re + z.im * w.im))
      rwa [Real.zero_add] at this
    have hprod : norm z * norm w = Real.sqrt (normSq z * normSq w) :=
      (Real.sqrt_mul (normSq_nonneg z) (normSq_nonneg w)).symm
    rw [hprod]
    exact Real.le_trans (Real.le_abs_self _) (by
      rw [← Real.sqrt_sq (Real.abs_nonneg _), ← Real.abs_mul, Real.abs_of_nonneg (sq_nonneg _)]
      exact Real.sqrt_le_sqrt (sq_nonneg _) hsq)
  -- Expand normSq (z + w) and (norm z + norm w)^2
  unfold normSq
  change (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) ≤
         (norm z + norm w) * (norm z + norm w)
  have hL : (z.re + w.re) * (z.re + w.re) + (z.im + w.im) * (z.im + w.im) =
            normSq z + normSq w + ((z.re * w.re + z.im * w.im) + (z.re * w.re + z.im * w.im)) := by
    unfold normSq
    simp only [Real.left_distrib, Real.right_distrib]
    rw [Real.mul_comm w.re z.re, Real.mul_comm w.im z.im]
    let a := z.re * z.re; let b := w.re * w.re; let c := z.im * z.im; let d := w.im * w.im
    let p := z.re * w.re; let q := z.im * w.im
    change a + p + (p + b) + (c + q + (q + d)) = a + c + (b + d) + (p + q + (p + q))
    have h1 : a + p + (p + b) = (a + b) + (p + p) := by
      rw [Real.add_assoc a p (p + b), ← Real.add_assoc p p b, Real.add_comm (p + p) b, ← Real.add_assoc a b]
    have h2 : c + q + (q + d) = (c + d) + (q + q) := by
      rw [Real.add_assoc c q (q + d), ← Real.add_assoc q q d, Real.add_comm (q + q) d, ← Real.add_assoc c d]
    rw [h1, h2, Real.add_assoc (a + b), ← Real.add_assoc (p + p), Real.add_comm (p + p) (c + d),
        Real.add_assoc (c + d), ← Real.add_assoc (a + b)]
    congr 1
    · rw [Real.add_assoc a b, ← Real.add_assoc b c d, Real.add_comm b c, Real.add_assoc c b d, ← Real.add_assoc a c]
    · rw [Real.add_assoc p p, ← Real.add_assoc p q q, Real.add_comm p q, Real.add_assoc q p q, ← Real.add_assoc p q,
          Real.add_comm p q]
  have hR : (norm z + norm w) * (norm z + norm w) =
            normSq z + normSq w + (norm z * norm w + norm z * norm w) := by
    rw [Real.left_distrib, Real.right_distrib, Real.right_distrib, norm_sq z, norm_sq w, Real.mul_comm (norm w) (norm z)]
    rw [Real.add_assoc (normSq z) (norm z * norm w), ← Real.add_assoc (norm z * norm w) (norm z * norm w) (normSq w),
        Real.add_comm (norm z * norm w + norm z * norm w) (normSq w), ← Real.add_assoc (normSq z)]
  rw [hL, hR]
  exact Real.add_le_add_left (Real.add_le_add hcs hcs) (normSq z + normSq w)

theorem norm_neg (z : C) : norm (-z) = norm z := by
  unfold norm normSq
  change Real.sqrt ((-z.re) * (-z.re) + (-z.im) * (-z.im)) = Real.sqrt (z.re * z.re + z.im * z.im)
  rw [Real.neg_mul, Real.mul_neg, Real.neg_neg, Real.neg_mul, Real.mul_neg, Real.neg_neg]

theorem norm_sub_comm (z w : C) : norm (z - w) = norm (w - z) := by
  rw [← norm_neg]
  congr 1
  apply ext
  · change -((z.re + -w.re)) = w.re + -z.re
    rw [neg_add_real, Real.neg_neg, Real.add_comm]
  · change -((z.im + -w.im)) = w.im + -z.im
    rw [neg_add_real, Real.neg_neg, Real.add_comm]

theorem norm_sub_triangle (z w u : C) : norm (z - u) ≤ norm (z - w) + norm (w - u) := by
  have heq : z - u = (z - w) + (w - u) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, add_assoc, ← add_assoc (-w), neg_add_cancel, zero_add]
  rw [heq]; exact norm_add_le _ _

/-! ### Convergence in C -/

def isCauchy (u : Nat → C) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → norm (u m - u n) ≤ Real.ofQ (Q.invNat k)

def tendsTo (u : Nat → C) (L : C) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → norm (u n - L) ≤ Real.ofQ (Q.invNat k)

noncomputable def lim (u : Nat → C) : C :=
  ⟨Real.lim (fun n => (u n).re), Real.lim (fun n => (u n).im)⟩

theorem tendsTo_lim {u : Nat → C} (hu : isCauchy u) : tendsTo u (lim u) := by
  have hre : Real.isCauchy (fun n => (u n).re) := fun k => by
    obtain ⟨N, hN⟩ := hu k
    exact ⟨N, fun m n hm hn => Real.le_trans (abs_re_le_norm (u m - u n)) (hN m n hm hn)⟩
  have him : Real.isCauchy (fun n => (u n).im) := fun k => by
    obtain ⟨N, hN⟩ := hu k
    exact ⟨N, fun m n hm hn => Real.le_trans (abs_im_le_norm (u m - u n)) (hN m n hm hn)⟩
  have htre := Real.tendsTo_lim hre
  have htim := Real.tendsTo_lim him
  intro k
  obtain ⟨N1, hN1⟩ := htre (2 * k + 1)
  obtain ⟨N2, hN2⟩ := htim (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := norm_le_abs_re_add_abs_im (u n - lim u)
  have h2 := Real.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                             (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Real.ofQ_invNat_double k] at h2
  exact Real.le_trans h1 h2

theorem tendsTo_unique {u : Nat → C} {L1 L2 : C} (h1 : tendsTo u L1) (h2 : tendsTo u L2) : L1 = L2 := by
  apply ext
  · exact Real.tendsTo_unique
      (fun k => by obtain ⟨N, hN⟩ := h1 k; exact ⟨N, fun n hn => Real.le_trans (abs_re_le_norm (u n - L1)) (hN n hn)⟩)
      (fun k => by obtain ⟨N, hN⟩ := h2 k; exact ⟨N, fun n hn => Real.le_trans (abs_re_le_norm (u n - L2)) (hN n hn)⟩)
  · exact Real.tendsTo_unique
      (fun k => by obtain ⟨N, hN⟩ := h1 k; exact ⟨N, fun n hn => Real.le_trans (abs_im_le_norm (u n - L1)) (hN n hn)⟩)
      (fun k => by obtain ⟨N, hN⟩ := h2 k; exact ⟨N, fun n hn => Real.le_trans (abs_im_le_norm (u n - L2)) (hN n hn)⟩)

theorem tendsTo_add {u v : Nat → C} {L1 L2 : C} (hu : tendsTo u L1) (hv : tendsTo v L2) :
    tendsTo (fun n => u n + v n) (L1 + L2) := by
  intro k
  obtain ⟨N1, hN1⟩ := hu (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hv (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hsplit : (u n + v n) - (L1 + L2) = (u n - L1) + (v n - L2) := by
    apply ext <;> change _ + _ + -(_ + _) = (_ + -_) + (_ + -_)
    · rw [neg_add_real, Real.add_assoc, ← Real.add_assoc (v n).re, Real.add_comm (v n).re (-L1.re),
          Real.add_assoc (-L1.re), ← Real.add_assoc]
    · rw [neg_add_real, Real.add_assoc, ← Real.add_assoc (v n).im, Real.add_comm (v n).im (-L1.im),
          Real.add_assoc (-L1.im), ← Real.add_assoc]
  rw [hsplit]
  have hsum := Real.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                               (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Real.ofQ_invNat_double k] at hsum
  exact Real.le_trans (norm_add_le _ _) hsum

theorem tendsTo_norm {u : Nat → C} {L : C} (hu : tendsTo u L) :
    Real.tendsTo (fun n => norm (u n)) (norm L) := by
  intro k
  obtain ⟨N, hN⟩ := hu k
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.abs_le_iff]
  constructor
  · have htri : norm (u n) ≤ norm (u n - L) + norm L := by
      have heq : u n = (u n - L) + L := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      conv => lhs; rw [heq]
      exact norm_add_le _ _
    have h1 := Real.add_le_add_right htri (-norm L)
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h1
    exact Real.le_trans h1 (hN n hn)
  · have htri : norm L ≤ norm (L - u n) + norm (u n) := by
      have heq : L = (L - u n) + u n := by rw [sub_eq_add_neg, add_assoc, neg_add_cancel, add_zero]
      conv => lhs; rw [heq]
      exact norm_add_le _ _
    rw [norm_sub_comm L (u n)] at htri
    have h1 := Real.add_le_add_right htri (-norm (u n))
    rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h1
    have hneg : -(norm (u n) - norm L) = norm L - norm (u n) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, neg_add_real, Real.neg_neg, Real.add_comm]
    rw [hneg]
    exact Real.le_trans h1 (hN n hn)

end C

/-! ## Section 5: Finite Sums, Combinatorics, and Entire Functions of 1 Variable -/

def rsum (f : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => rsum f n + f n

def csum (f : Nat → C) : Nat → C
  | 0 => 0
  | n + 1 => csum f n + f n

theorem rsum_nonneg {f : Nat → Real} (hf : ∀ j, 0 ≤ f j) (N : Nat) : 0 ≤ rsum f N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ n ih =>
    have := Real.add_le_add ih (hf n); rwa [Real.add_zero] at this

theorem rsum_le_rsum {f g : Nat → Real} (h : ∀ j, f j ≤ g j) (N : Nat) : rsum f N ≤ rsum g N := by
  induction N with
  | zero => exact Real.le_refl 0
  | succ n ih => exact Real.add_le_add ih (h n)

theorem rsum_mono {f : Nat → Real} (hf : ∀ j, 0 ≤ f j) {m n : Nat} (hmn : m ≤ n) :
    rsum f m ≤ rsum f n := by
  induction hmn with
  | refl => exact Real.le_refl _
  | @step k _ ih =>
    have h1 := Real.add_le_add_left (hf k) (rsum f k)
    rw [Real.add_zero] at h1
    exact Real.le_trans ih h1

theorem rsum_add (f g : Nat → Real) (N : Nat) :
    rsum (fun j => f j + g j) N = rsum f N + rsum g N := by
  induction N with
  | zero => exact (Real.add_zero 0).symm
  | succ n ih =>
    change rsum (fun j => f j + g j) n + (f n + g n) = (rsum f n + f n) + (rsum g n + g n)
    rw [ih]
    rw [Real.add_assoc (rsum f n), ← Real.add_assoc (rsum g n), Real.add_comm (rsum g n) (f n),
        Real.add_assoc (f n), ← Real.add_assoc (rsum f n)]

theorem rsum_mul_left (c : Real) (f : Nat → Real) (N : Nat) :
    rsum (fun j => c * f j) N = c * rsum f N := by
  induction N with
  | zero => exact (Real.mul_zero c).symm
  | succ n ih =>
    change rsum (fun j => c * f j) n + c * f n = c * (rsum f n + f n)
    rw [ih, Real.left_distrib]

theorem rsum_mul_right (f : Nat → Real) (c : Real) (N : Nat) :
    rsum (fun j => f j * c) N = rsum f N * c := by
  induction N with
  | zero => exact (Real.zero_mul c).symm
  | succ n ih =>
    change rsum (fun j => f j * c) n + f n * c = (rsum f n + f n) * c
    rw [ih, Real.right_distrib]

theorem csum_add (f g : Nat → C) (N : Nat) :
    csum (fun j => f j + g j) N = csum f N + csum g N := by
  induction N with
  | zero => exact (C.add_zero 0).symm
  | succ n ih =>
    change csum (fun j => f j + g j) n + (f n + g n) = (csum f n + f n) + (csum g n + g n)
    rw [ih]
    rw [C.add_assoc (csum f n), ← C.add_assoc (csum g n), C.add_comm (csum g n) (f n),
        C.add_assoc (f n), ← C.add_assoc (csum f n)]

theorem csum_neg (f : Nat → C) (N : Nat) :
    csum (fun j => -(f j)) N = -(csum f N) := by
  induction N with
  | zero =>
    apply C.ext <;> (change (0 : Real) = -(0 : Real); have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this)
  | succ n ih =>
    change csum (fun j => -(f j)) n + -(f n) = -(csum f n + f n)
    rw [ih]
    apply C.ext <;> exact (C.neg_add_real _ _).symm

theorem csum_mul_left (c : C) (f : Nat → C) (N : Nat) :
    csum (fun j => c * f j) N = c * csum f N := by
  induction N with
  | zero => exact (C.mul_zero c).symm
  | succ n ih =>
    change csum (fun j => c * f j) n + c * f n = c * (csum f n + f n)
    rw [ih, C.left_distrib]

theorem norm_csum_le (f : Nat → C) (N : Nat) :
    C.norm (csum f N) ≤ rsum (fun j => C.norm (f j)) N := by
  induction N with
  | zero => change C.norm 0 ≤ 0; rw [C.norm_zero]; exact Real.le_refl 0
  | succ n ih =>
    change C.norm (csum f n + f n) ≤ rsum (fun j => C.norm (f j)) n + C.norm (f n)
    exact Real.le_trans (C.norm_add_le _ _) (Real.add_le_add_right ih _)

theorem norm_csum_sub_le (f : Nat → C) {m n : Nat} (hmn : m ≤ n) :
    C.norm (csum f n - csum f m) ≤ rsum (fun j => C.norm (f j)) n - rsum (fun j => C.norm (f j)) m := by
  induction hmn with
  | refl =>
    have h1 : csum f m - csum f m = 0 := C.add_neg_cancel _
    have h2 : rsum (fun j => C.norm (f j)) m - rsum (fun j => C.norm (f j)) m = 0 := Real.add_neg_cancel _
    rw [h1, h2, C.norm_zero]; exact Real.le_refl 0
  | @step k hmk ih =>
    have hcs : csum f (k + 1) - csum f m = (csum f k - csum f m) + f k := by
      change (csum f k + f k) + -(csum f m) = (csum f k + -(csum f m)) + f k
      rw [C.add_assoc, C.add_comm (f k), ← C.add_assoc]
    have hrs : rsum (fun j => C.norm (f j)) (k + 1) - rsum (fun j => C.norm (f j)) m =
               (rsum (fun j => C.norm (f j)) k - rsum (fun j => C.norm (f j)) m) + C.norm (f k) := by
      change (rsum (fun j => C.norm (f j)) k + C.norm (f k)) + -(rsum (fun j => C.norm (f j)) m) =
             (rsum (fun j => C.norm (f j)) k + -(rsum (fun j => C.norm (f j)) m)) + C.norm (f k)
      rw [Real.add_assoc, Real.add_comm (C.norm (f k)), ← Real.add_assoc]
    rw [hcs, hrs]
    exact Real.le_trans (C.norm_add_le _ _) (Real.add_le_add_right ih _)

theorem rsum_cauchy_of_bounded {f : Nat → Real} (hf : ∀ j, 0 ≤ f j)
    (hbd : ∃ B : Real, ∀ N, rsum f N ≤ B) : Real.isCauchy (rsum f) :=
  Real.monotone_bounded_cauchy (fun n => by
    have := Real.add_le_add_left (hf n) (rsum f n); rwa [Real.add_zero] at this) hbd

theorem csum_cauchy_of_abs_bounded {f : Nat → C}
    (hbd : ∃ B : Real, ∀ N, rsum (fun j => C.norm (f j)) N ≤ B) : C.isCauchy (csum f) := by
  have hc := rsum_cauchy_of_bounded (fun j => C.norm_nonneg (f j)) hbd
  intro k
  obtain ⟨N, hN⟩ := hc k
  refine ⟨N, fun m n hm hn => ?_⟩
  cases Nat.le_total m n with
  | inl hmn =>
    rw [C.norm_sub_comm]
    have h1 := norm_csum_sub_le f hmn
    have h2 := hN n m hn hm
    have hnn : 0 ≤ rsum (fun j => C.norm (f j)) n - rsum (fun j => C.norm (f j)) m :=
      Real.sub_nonneg.mpr (rsum_mono (fun j => C.norm_nonneg (f j)) hmn)
    rw [Real.abs_of_nonneg hnn] at h2
    exact Real.le_trans h1 h2
  | inr hnm =>
    have h1 := norm_csum_sub_le f hnm
    have h2 := hN m n hm hn
    have hnn : 0 ≤ rsum (fun j => C.norm (f j)) m - rsum (fun j => C.norm (f j)) n :=
      Real.sub_nonneg.mpr (rsum_mono (fun j => C.norm_nonneg (f j)) hnm)
    rw [Real.abs_of_nonneg hnn] at h2
    exact Real.le_trans h1 h2

/-! ### Combinatorics: Factorial, Binomial Coefficients, Falling Factorials -/

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def natChoose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => natChoose n k + natChoose n (k + 1)

def falling : Nat → Nat → Nat
  | _, 0 => 1
  | n, p + 1 => falling n p * (n - p)

theorem natChoose_gt {n k : Nat} (h : n < k) : natChoose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      change natChoose n k + natChoose n (k + 1) = 0
      rw [ih (by omega), ih (by omega)]

theorem natChoose_self (n : Nat) : natChoose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change natChoose n n + natChoose n (n + 1) = 1
    rw [ih, natChoose_gt (by omega)]

theorem falling_eq_fact_mul_choose (n p : Nat) (h : p ≤ n) :
    falling n p = natFact p * natChoose n p := by
  induction n generalizing p with
  | zero =>
    have hp : p = 0 := by omega
    subst hp; rfl
  | succ n ih =>
    cases p with
    | zero => rfl
    | succ p =>
      -- falling (n+1) (p+1) = (n+1) * falling n p
      have hfall_step : ∀ a b : Nat, falling (a + 1) (b + 1) = (a + 1) * falling a b := by
        intro a b
        induction b with
        | zero => simp [falling]
        | succ b ihb =>
          change falling (a + 1) (b + 1) * (a + 1 - (b + 1)) = (a + 1) * (falling a b * (a - b))
          rw [ihb, Nat.succ_sub_succ, Nat.mul_assoc]
      rw [hfall_step n p, ih p (by omega)]
      -- Also (p+1) * choose (n+1) (p+1) = (n+1) * choose n p
      have hch : (p + 1) * natChoose (n + 1) (p + 1) = (n + 1) * natChoose n p := by
        -- Prove by induction on n generalizing p
        clear ih hfall_step h
        induction n generalizing p with
        | zero =>
          cases p with
          | zero => rfl
          | succ p => simp [natChoose]
        | succ n ihn =>
          cases p with
          | zero =>
            have h1 : ∀ m : Nat, natChoose m 1 = m := by
              intro m
              induction m with
              | zero => rfl
              | succ m ihm => change natChoose m 0 + natChoose m 1 = m + 1; rw [ihm]; simp [natChoose]; omega
            rw [h1 (n + 2)]; simp [natChoose]
          | succ p =>
            change (p + 2) * (natChoose (n + 1) (p + 1) + natChoose (n + 1) (p + 2)) =
                   (n + 2) * (natChoose n p + natChoose n (p + 1))
            have h1 := ihn p
            have h2 := ihn (p + 1)
            have h3 : (p + 2) * natChoose (n + 1) (p + 1) = (p + 1) * natChoose (n + 1) (p + 1) + natChoose (n + 1) (p + 1) := by
              grind
            rw [Nat.mul_add, h3, h1, h2]
            change (n + 1) * natChoose n p + (natChoose n p + natChoose n (p + 1)) + (n + 1) * natChoose n (p + 1) =
                   (n + 2) * (natChoose n p + natChoose n (p + 1))
            grind
      change (n + 1) * (natFact p * natChoose n p) = (p + 1) * natFact p * natChoose (n + 1) (p + 1)
      have : (p + 1) * natFact p * natChoose (n + 1) (p + 1) = natFact p * ((p + 1) * natChoose (n + 1) (p + 1)) := by grind
      rw [this, hch]; grind

theorem real_ofNat_add (a b : Nat) : Real.ofNat (a + b) = Real.ofNat a + Real.ofNat b := by
  change Real.ofQ (Q.ofNat (a + b)) = Real.ofQ (Q.ofNat a) + Real.ofQ (Q.ofNat b)
  rw [← Real.ofQ_add]
  apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
  refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
  change ((a + b : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((a : Int) * 1 + (b : Int) * 1) * 1
  simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind

theorem real_ofNat_mul (a b : Nat) : Real.ofNat (a * b) = Real.ofNat a * Real.ofNat b := by
  change Real.ofQ (Q.ofNat (a * b)) = Real.ofQ (Q.ofNat a) * Real.ofQ (Q.ofNat b)
  rw [← Real.ofQ_mul]
  apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
  refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
  change ((a * b : Nat) : Int) * ((1 * 1 : Nat) : Int) = ((a : Int) * (b : Int)) * 1
  simp only [Int.natCast_mul, Int.natCast_one]; grind

theorem real_ofNat_nonneg (n : Nat) : (0 : Real) ≤ Real.ofNat n :=
  (Real.ofQ_le_iff (Q.ofNat 0) (Q.ofNat n)).mpr (by change (0 : Int) * 1 ≤ (n : Int) * 1; omega)

theorem real_ofNat_pos {n : Nat} (h : 0 < n) : (0 : Real) < Real.ofNat n := by
  refine ⟨real_ofNat_nonneg n, fun heq => ?_⟩
  have hle := (Real.ofQ_le_iff (Q.ofNat n) (Q.ofNat 0)).mp (by change Real.ofNat n ≤ 0; rw [← heq]; exact Real.le_refl 0)
  change (n : Int) * 1 ≤ (0 : Int) * 1 at hle; omega

theorem real_pow_nonneg {r : Real} (hr : 0 ≤ r) (n : Nat) : 0 ≤ r ^ n := by
  induction n with
  | zero => exact Real.zero_lt_one.1
  | succ n ih => exact Real.mul_nonneg ih hr

theorem real_pow_mono {r s : Real} (hr : 0 ≤ r) (hrs : r ≤ s) (n : Nat) : r ^ n ≤ s ^ n := by
  induction n with
  | zero => exact Real.le_refl 1
  | succ n ih =>
    change r ^ n * r ≤ s ^ n * s
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ih hr)
                        (Real.mul_le_mul_of_nonneg_left (real_pow_nonneg (Real.le_trans hr hrs) n) hrs)

theorem real_choose_mul_pow_le_add_pow (r : Real) (hr : 0 ≤ r) (j p : Nat) (hp : p ≤ j) :
    Real.ofNat (natChoose j p) * r ^ (j - p) ≤ (r + 1) ^ j := by
  induction j generalizing p with
  | zero =>
    have hp0 : p = 0 := by omega
    subst hp0; change (1 : Real) * 1 ≤ 1; rw [Real.mul_one]; exact Real.le_refl 1
  | succ j ih =>
    cases p with
    | zero =>
      change (1 : Real) * r ^ (j + 1) ≤ (r + 1) ^ (j + 1)
      rw [Real.one_mul]
      have hle : r ≤ r + 1 := by have := Real.add_le_add_left Real.zero_lt_one.1 r; rwa [Real.add_zero] at this
      exact real_pow_mono hr hle (j + 1)
    | succ p =>
      rw [Nat.succ_sub_succ]
      change Real.ofNat (natChoose j p + natChoose j (p + 1)) * r ^ (j - p) ≤ (r + 1) ^ j * (r + 1)
      rw [real_ofNat_add, Real.right_distrib, Real.left_distrib, Real.mul_one]
      have h1 : Real.ofNat (natChoose j p) * r ^ (j - p) ≤ (r + 1) ^ j := ih p (by omega)
      by_cases hlt : p + 1 ≤ j
      · have h2 : Real.ofNat (natChoose j (p + 1)) * r ^ (j - (p + 1)) ≤ (r + 1) ^ j := ih (p + 1) hlt
        have h2' := Real.mul_le_mul_of_nonneg_right h2 hr
        have hexp : j - (p + 1) + 1 = j - p := by omega
        have hrpow : r ^ (j - (p + 1)) * r = r ^ (j - p) := by
          change r ^ (j - (p + 1) + 1) = r ^ (j - p); rw [hexp]
        rw [Real.mul_assoc, hrpow] at h2'
        rw [Real.add_comm ((r + 1) ^ j * r)]
        exact Real.add_le_add h1 h2'
      · have hch0 : natChoose j (p + 1) = 0 := natChoose_gt (by omega)
        rw [hch0]
        change Real.ofNat (natChoose j p) * r ^ (j - p) + 0 * r ^ (j - p) ≤ (r + 1) ^ j * r + (r + 1) ^ j
        rw [Real.zero_mul, Real.add_zero]
        have hnn : 0 ≤ (r + 1) ^ j * r := Real.mul_nonneg (real_pow_nonneg (by
          have := Real.add_le_add hr Real.zero_lt_one.1; rwa [Real.add_zero] at this) j) hr
        have hle := Real.add_le_add_right hnn ((r + 1) ^ j)
        rw [Real.zero_add] at hle
        exact Real.le_trans h1 hle

/-! ### Entire Functions of 1 Complex Variable -/

structure Entire1 where
  coeff : Nat → C
  conv : ∀ r : Real, 0 ≤ r → ∃ B : Real, ∀ N : Nat, rsum (fun j => C.norm (coeff j) * r ^ j) N ≤ B

namespace Entire1

noncomputable def eval (f : Entire1) (z : C) : C :=
  C.lim (fun N => csum (fun j => f.coeff j * z ^ j) N)

noncomputable def majorant (f : Entire1) (r : Real) : Real :=
  Real.lim (fun N => rsum (fun j => C.norm (f.coeff j) * r ^ j) N)

theorem eval_cauchy (f : Entire1) (z : C) :
    C.isCauchy (fun N => csum (fun j => f.coeff j * z ^ j) N) := by
  apply csum_cauchy_of_abs_bounded
  obtain ⟨B, hB⟩ := f.conv (C.norm z) (C.norm_nonneg z)
  refine ⟨B, fun N => ?_⟩
  have heq : (fun j => C.norm (f.coeff j * z ^ j)) = (fun j => C.norm (f.coeff j) * C.norm z ^ j) := by
    funext j; rw [C.norm_mul, C.norm_pow]
  rw [heq]; exact hB N

theorem tendsTo_eval (f : Entire1) (z : C) :
    C.tendsTo (fun N => csum (fun j => f.coeff j * z ^ j) N) (f.eval z) :=
  C.tendsTo_lim (eval_cauchy f z)

theorem majorant_cauchy (f : Entire1) {r : Real} (hr : 0 ≤ r) :
    Real.isCauchy (fun N => rsum (fun j => C.norm (f.coeff j) * r ^ j) N) :=
  rsum_cauchy_of_bounded (fun j => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg hr j)) (f.conv r hr)

theorem tendsTo_majorant (f : Entire1) {r : Real} (hr : 0 ≤ r) :
    Real.tendsTo (fun N => rsum (fun j => C.norm (f.coeff j) * r ^ j) N) (f.majorant r) :=
  Real.tendsTo_lim (majorant_cauchy f hr)

theorem rsum_le_majorant (f : Entire1) {r : Real} (hr : 0 ≤ r) (N : Nat) :
    rsum (fun j => C.norm (f.coeff j) * r ^ j) N ≤ f.majorant r := by
  have ht := tendsTo_majorant f hr
  have ht_shift : Real.tendsTo (fun k => rsum (fun j => C.norm (f.coeff j) * r ^ j) (N + k)) (f.majorant r) := by
    intro eps
    obtain ⟨M, hM⟩ := ht eps
    exact ⟨M, fun k hk => hM (N + k) (by omega)⟩
  exact Real.tendsTo_le (Real.tendsTo_const _) ht_shift
    (fun k => rsum_mono (fun j => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg hr j)) (by omega))

theorem majorant_nonneg (f : Entire1) {r : Real} (hr : 0 ≤ r) : 0 ≤ f.majorant r :=
  Real.le_trans (Real.le_refl 0) (rsum_le_majorant f hr 0)

theorem norm_eval_le_majorant (f : Entire1) (z : C) :
    C.norm (f.eval z) ≤ f.majorant (C.norm z) := by
  have ht1 := C.tendsTo_norm (tendsTo_eval f z)
  have ht2 := tendsTo_majorant f (C.norm_nonneg z)
  apply Real.tendsTo_le ht1 ht2
  intro N
  have h1 := norm_csum_le (fun j => f.coeff j * z ^ j) N
  have heq : (fun j => C.norm (f.coeff j * z ^ j)) = (fun j => C.norm (f.coeff j) * C.norm z ^ j) := by
    funext j; rw [C.norm_mul, C.norm_pow]
  rwa [heq] at h1

theorem real_ofNat_pow (n : Nat) : C.norm (C.ofNat n) = Real.ofNat n := by
  change C.norm (C.ofReal (Real.ofNat n)) = Real.ofNat n
  rw [C.norm_ofReal, Real.abs_of_nonneg (real_ofNat_nonneg n)]

def derivPow (f : Entire1) (p : Nat) : Entire1 where
  coeff j := C.ofNat (falling (j + p) p) * f.coeff (j + p)
  conv r hr := by
    obtain ⟨B, hB⟩ := f.conv (r + 1) (by
      have := Real.add_le_add hr Real.zero_lt_one.1; rwa [Real.add_zero] at this)
    refine ⟨Real.ofNat (natFact p) * B, fun N => ?_⟩
    -- Each term: falling(j+p, p) * |c_{j+p}| * r^j = p! * choose(j+p, p) * |c_{j+p}| * r^j ≤ p! * |c_{j+p}| * (r+1)^(j+p)
    have hterm : ∀ j, C.norm (C.ofNat (falling (j + p) p) * f.coeff (j + p)) * r ^ j ≤
                      Real.ofNat (natFact p) * (C.norm (f.coeff (j + p)) * (r + 1) ^ (j + p)) := fun j => by
      rw [C.norm_mul, real_ofNat_pow, falling_eq_fact_mul_choose (j + p) p (by omega), real_ofNat_mul]
      have hch := real_choose_mul_pow_le_add_pow r hr (j + p) p (by omega)
      have hsub : j + p - p = j := by omega
      rw [hsub] at hch
      have h1 : Real.ofNat (natFact p) * Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * r ^ j =
                Real.ofNat (natFact p) * (C.norm (f.coeff (j + p)) * (Real.ofNat (natChoose (j + p) p) * r ^ j)) := by
        rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (natChoose (j + p) p)),
            Real.mul_comm (Real.ofNat (natChoose (j + p) p)) (C.norm (f.coeff (j + p))),
            Real.mul_assoc (C.norm (f.coeff (j + p)))]
      rw [h1]
      exact Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg (natFact p))
              (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hch)
    have hsum1 := rsum_le_rsum hterm N
    rw [rsum_mul_left] at hsum1
    -- rsum (fun j => g (j + p)) N ≤ rsum g (N + p)
    have hshift : ∀ (g : Nat → Real) (M : Nat), (∀ k, 0 ≤ g k) → rsum (fun j => g (j + p)) M ≤ rsum g (M + p) := by
      intro g M hg
      induction M with
      | zero => rw [Nat.zero_add]; exact rsum_nonneg hg p
      | succ n ihn =>
        have hnp : n + 1 + p = (n + p) + 1 := by omega
        rw [hnp]
        change rsum (fun j => g (j + p)) n + g (n + p) ≤ rsum g (n + p) + g (n + p)
        exact Real.add_le_add_right ihn _
    have h2 := hshift (fun k => C.norm (f.coeff k) * (r + 1) ^ k) N
                      (fun k => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg (by
                        have := Real.add_le_add hr Real.zero_lt_one.1; rwa [Real.add_zero] at this) k))
    exact Real.le_trans hsum1 (Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg (natFact p)) (Real.le_trans h2 (hB (N + p))))

theorem derivPow_majorant_bound (f : Entire1) (p : Nat) (w : C) :
    C.norm ((f.derivPow p).eval w) * Real.inv (Real.ofNat (natFact p)) ≤ f.majorant (C.norm w + 1) := by
  have h1 := norm_eval_le_majorant (f.derivPow p) w
  have hr : 0 ≤ C.norm w := C.norm_nonneg w
  have hr1 : 0 ≤ C.norm w + 1 := by have := Real.add_le_add hr Real.zero_lt_one.1; rwa [Real.add_zero] at this
  have hmaj : (f.derivPow p).majorant (C.norm w) ≤ Real.ofNat (natFact p) * f.majorant (C.norm w + 1) := by
    have ht1 := tendsTo_majorant (f.derivPow p) hr
    have ht2 := Real.tendsTo_mul (Real.tendsTo_const (Real.ofNat (natFact p))) (tendsTo_majorant f hr1)
    have ht2_shift : Real.tendsTo (fun N => Real.ofNat (natFact p) * rsum (fun k => C.norm (f.coeff k) * (C.norm w + 1) ^ k) (N + p))
                                  (Real.ofNat (natFact p) * f.majorant (C.norm w + 1)) := by
      intro k
      obtain ⟨M, hM⟩ := ht2 k
      exact ⟨M, fun N hN => hM (N + p) (by omega)⟩
    apply Real.tendsTo_le ht1 ht2_shift
    intro N
    have hterm : ∀ j, C.norm ((f.derivPow p).coeff j) * C.norm w ^ j ≤
                      Real.ofNat (natFact p) * (C.norm (f.coeff (j + p)) * (C.norm w + 1) ^ (j + p)) := fun j => by
      change C.norm (C.ofNat (falling (j + p) p) * f.coeff (j + p)) * C.norm w ^ j ≤ _
      rw [C.norm_mul, real_ofNat_pow, falling_eq_fact_mul_choose (j + p) p (by omega), real_ofNat_mul]
      have hch := real_choose_mul_pow_le_add_pow (C.norm w) hr (j + p) p (by omega)
      have hsub : j + p - p = j := by omega
      rw [hsub] at hch
      have heq : Real.ofNat (natFact p) * Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j =
                 Real.ofNat (natFact p) * (C.norm (f.coeff (j + p)) * (Real.ofNat (natChoose (j + p) p) * C.norm w ^ j)) := by
        rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (natChoose (j + p) p)),
            Real.mul_comm (Real.ofNat (natChoose (j + p) p)) (C.norm (f.coeff (j + p))),
            Real.mul_assoc (C.norm (f.coeff (j + p)))]
      rw [heq]
      exact Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg (natFact p))
              (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hch)
    have hsum1 := rsum_le_rsum hterm N
    rw [rsum_mul_left] at hsum1
    have hshift : ∀ (g : Nat → Real) (M : Nat), (∀ k, 0 ≤ g k) → rsum (fun j => g (j + p)) M ≤ rsum g (M + p) := by
      intro g M hg
      induction M with
      | zero => rw [Nat.zero_add]; exact rsum_nonneg hg p
      | succ n ihn =>
        have hnp : n + 1 + p = (n + p) + 1 := by omega
        rw [hnp]
        change rsum (fun j => g (j + p)) n + g (n + p) ≤ rsum g (n + p) + g (n + p)
        exact Real.add_le_add_right ihn _
    have h2 := hshift (fun k => C.norm (f.coeff k) * (C.norm w + 1) ^ k) N
                      (fun k => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg hr1 k))
    exact Real.le_trans hsum1 (Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg (natFact p)) h2)
  have hcomb := Real.le_trans h1 hmaj
  have hfp : (0 : Real) < Real.ofNat (natFact p) := real_ofNat_pos (natFact_pos p)
  have hmul := Real.mul_le_mul_of_nonneg_right hcomb (Real.inv_pos hfp).1
  rw [Real.mul_comm (Real.ofNat (natFact p)), Real.mul_assoc, Real.mul_inv_cancel hfp.2.symm, Real.mul_one] at hmul
  exact hmul

/-! ### Local Lipschitz Continuity of Entire1.eval and Entire1.majorant -/

theorem c_pow_sub_norm_le {z w : C} {R : Real} (hz : C.norm z ≤ R) (hw : C.norm w ≤ R) (j : Nat) :
    C.norm (z ^ j - w ^ j) ≤ C.norm (z - w) * Real.ofNat j * R ^ (j - 1) := by
  have hR : 0 ≤ R := Real.le_trans (C.norm_nonneg z) hz
  induction j with
  | zero =>
    change C.norm (1 - 1) ≤ C.norm (z - w) * 0 * R ^ 0
    have h1 : (1 : C) - 1 = 0 := C.add_neg_cancel 1
    rw [h1, C.norm_zero, Real.mul_zero, Real.zero_mul]; exact Real.le_refl 0
  | succ j ih =>
    have hsplit : z ^ (j + 1) - w ^ (j + 1) = (z ^ j - w ^ j) * z + w ^ j * (z - w) := by
      change z ^ j * z - w ^ j * w = (z ^ j - w ^ j) * z + w ^ j * (z - w)
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.sub_eq_add_neg, C.right_distrib, C.left_distrib]
      have hneg1 : (-w ^ j) * z = -(w ^ j * z) := by
        have h : w ^ j * z + (-w ^ j) * z = 0 := by rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
        have h2 := congrArg (-(w ^ j * z) + ·) h
        rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
      have hneg2 : w ^ j * (-w) = -(w ^ j * w) := by
        have h : w ^ j * w + w ^ j * (-w) = 0 := by rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
        have h2 := congrArg (-(w ^ j * w) + ·) h
        rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
      rw [hneg1, hneg2, C.add_assoc, ← C.add_assoc (-(w ^ j * z)), C.neg_add_cancel, C.zero_add]
    rw [hsplit]
    have h1 := C.norm_add_le ((z ^ j - w ^ j) * z) (w ^ j * (z - w))
    rw [C.norm_mul, C.norm_mul, C.norm_pow] at h1
    cases j with
    | zero =>
      change C.norm ((1 - 1) * z + 1 * (z - w)) ≤ C.norm (z - w) * 1 * 1
      have h0 : (1 : C) - 1 = 0 := C.add_neg_cancel 1
      rw [h0, C.zero_mul, C.zero_add, C.one_mul, Real.mul_one, Real.mul_one]
      exact Real.le_refl _
    | succ k =>
      have ht1 : C.norm (z ^ (k + 1) - w ^ (k + 1)) * C.norm z ≤
                 C.norm (z - w) * Real.ofNat (k + 1) * R ^ (k + 1) := by
        have ha := Real.mul_le_mul_of_nonneg_right ih (C.norm_nonneg z)
        have hb := Real.mul_le_mul_of_nonneg_left
          (Real.mul_nonneg (Real.mul_nonneg (C.norm_nonneg (z - w)) (real_ofNat_nonneg (k + 1))) (real_pow_nonneg hR k)) hz
        have hc := Real.le_trans ha hb
        rw [Real.mul_assoc] at hc; exact hc
      have ht2 : C.norm w ^ (k + 1) * C.norm (z - w) ≤ C.norm (z - w) * R ^ (k + 1) := by
        rw [Real.mul_comm]
        exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) (real_pow_mono (C.norm_nonneg w) hw (k + 1))
      have hsum := Real.le_trans h1 (Real.add_le_add ht1 ht2)
      have hcomb : C.norm (z - w) * Real.ofNat (k + 1) * R ^ (k + 1) + C.norm (z - w) * R ^ (k + 1) =
                   C.norm (z - w) * Real.ofNat (k + 2) * R ^ (k + 1) := by
        have hsucc : Real.ofNat (k + 2) = Real.ofNat (k + 1) + 1 := real_ofNat_add (k + 1) 1
        rw [hsucc, Real.left_distrib, Real.mul_one, Real.right_distrib]
      rw [hcomb] at hsum
      exact hsum

theorem real_pow_sub_abs_le {r s R : Real} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ R) (hs : s ≤ R) (j : Nat) :
    Real.abs (r ^ j - s ^ j) ≤ Real.abs (r - s) * Real.ofNat j * R ^ (j - 1) := by
  have hc := c_pow_sub_norm_le (z := C.ofReal r) (w := C.ofReal s) (R := R)
    (by rw [C.norm_ofReal, Real.abs_of_nonneg hr0]; exact hr)
    (by rw [C.norm_ofReal, Real.abs_of_nonneg hs0]; exact hs) j
  have hpow : ∀ (x : Real) (n : Nat), C.ofReal x ^ n = C.ofReal (x ^ n) := by
    intro x n
    induction n with
    | zero => rfl
    | succ n ih =>
      change C.ofReal x ^ n * C.ofReal x = C.ofReal (x ^ n * x)
      rw [ih]; apply C.ext
      · change x ^ n * x - 0 * 0 = x ^ n * x
        rw [Real.mul_zero, Real.sub_eq_add_neg]
        have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
        rw [h0, Real.add_zero]
      · change x ^ n * 0 + 0 * x = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
  have hsub : ∀ x y : Real, C.ofReal x - C.ofReal y = C.ofReal (x - y) := fun x y => by
    apply C.ext
    · rfl
    · change 0 + -(0 : Real) = 0; exact Real.add_neg_cancel 0
  rw [hpow r j, hpow s j, hsub, hsub, C.norm_ofReal, C.norm_ofReal] at hc
  exact hc

theorem eval_lipschitz (f : Entire1) {z w : C} {R : Real} (hz : C.norm z ≤ R) (hw : C.norm w ≤ R) :
    C.norm (f.eval z - f.eval w) ≤ C.norm (z - w) * f.majorant (R + 1) := by
  have hR : 0 ≤ R := Real.le_trans (C.norm_nonneg z) hz
  have hR1 : 0 ≤ R + 1 := by have := Real.add_le_add hR Real.zero_lt_one.1; rwa [Real.add_zero] at this
  have ht_diff : C.tendsTo (fun N => csum (fun j => f.coeff j * z ^ j) N - csum (fun j => f.coeff j * w ^ j) N)
                           (f.eval z - f.eval w) := by
    have htneg : C.tendsTo (fun N => -(csum (fun j => f.coeff j * w ^ j) N)) (-(f.eval w)) := by
      intro k; obtain ⟨M, hM⟩ := tendsTo_eval f w k
      refine ⟨M, fun N hN => ?_⟩
      have heq : -(csum (fun j => f.coeff j * w ^ j) N) - -(f.eval w) = -(csum (fun j => f.coeff j * w ^ j) N - f.eval w) := by
        apply C.ext <;> (change -_ + -(-_) = -(_ + -_); rw [Real.neg_neg, C.neg_add_real, Real.neg_neg])
      rw [heq, C.norm_neg]; exact hM N hN
    exact C.tendsTo_add (tendsTo_eval f z) htneg
  have ht1 := C.tendsTo_norm ht_diff
  have ht2 := Real.tendsTo_mul (Real.tendsTo_const (C.norm (z - w))) (tendsTo_majorant f hR1)
  apply Real.tendsTo_le ht1 ht2
  intro N
  have hcsum_sub : csum (fun j => f.coeff j * z ^ j) N - csum (fun j => f.coeff j * w ^ j) N =
                   csum (fun j => f.coeff j * (z ^ j - w ^ j)) N := by
    rw [C.sub_eq_add_neg, ← csum_neg, ← csum_add]
    congr 1; funext j
    rw [C.sub_eq_add_neg, C.left_distrib]
    congr 1
    have h : f.coeff j * w ^ j + f.coeff j * (-(w ^ j)) = 0 := by rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
    have h2 := congrArg (-(f.coeff j * w ^ j) + ·) h
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2.symm
  rw [hcsum_sub]
  have h1 := norm_csum_le (fun j => f.coeff j * (z ^ j - w ^ j)) N
  rw [← rsum_mul_left]
  apply Real.le_trans h1
  apply rsum_le_rsum
  intro j
  rw [C.norm_mul]
  cases j with
  | zero =>
    have h0 : (1 : C) - 1 = 0 := C.add_neg_cancel 1
    change C.norm (f.coeff 0) * C.norm (1 - 1) ≤ C.norm (z - w) * (C.norm (f.coeff 0) * 1)
    rw [h0, C.norm_zero, Real.mul_zero, Real.mul_one]
    exact Real.mul_nonneg (C.norm_nonneg _) (C.norm_nonneg _)
  | succ k =>
    have hpow := c_pow_sub_norm_le hz hw (k + 1)
    have hch := real_choose_mul_pow_le_add_pow R hR (k + 1) 1 (by omega)
    have hch1 : natChoose (k + 1) 1 = k + 1 := by
      clear hpow hch
      induction k with
      | zero => rfl
      | succ m ihm => change natChoose (m + 1) 0 + natChoose (m + 1) 1 = m + 2; rw [ihm]; simp [natChoose]; omega
    rw [hch1] at hch
    have hle1 := Real.mul_le_mul_of_nonneg_left (C.norm_nonneg (f.coeff (k + 1))) hpow
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1] at hle1 hch
    have hrearr : C.norm (f.coeff (k + 1)) * (C.norm (z - w) * Real.ofNat (k + 1) * R ^ k) =
                  C.norm (z - w) * (C.norm (f.coeff (k + 1)) * (Real.ofNat (k + 1) * R ^ k)) := by
      rw [Real.mul_assoc (C.norm (z - w)), ← Real.mul_assoc (C.norm (f.coeff (k + 1))),
          Real.mul_comm (C.norm (f.coeff (k + 1))) (C.norm (z - w)), Real.mul_assoc (C.norm (z - w))]
    change C.norm (f.coeff (k + 1)) * C.norm (z ^ (k + 1) - w ^ (k + 1)) ≤
           C.norm (z - w) * (C.norm (f.coeff (k + 1)) * (R + 1) ^ (k + 1))
    exact Real.le_trans hle1 (by
      rw [hrearr]
      exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _)
        (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hch))

theorem majorant_lipschitz (f : Entire1) {r s R : Real} (hr0 : 0 ≤ r) (hs0 : 0 ≤ s) (hr : r ≤ R) (hs : s ≤ R) :
    Real.abs (f.majorant r - f.majorant s) ≤ Real.abs (r - s) * f.majorant (R + 1) := by
  have hR : 0 ≤ R := Real.le_trans hr0 hr
  have hR1 : 0 ≤ R + 1 := by have := Real.add_le_add hR Real.zero_lt_one.1; rwa [Real.add_zero] at this
  have ht_diff := Real.tendsTo_sub (tendsTo_majorant f hr0) (tendsTo_majorant f hs0)
  have ht_abs : Real.tendsTo (fun N => Real.abs (rsum (fun j => C.norm (f.coeff j) * r ^ j) N -
                                                  rsum (fun j => C.norm (f.coeff j) * s ^ j) N))
                             (Real.abs (f.majorant r - f.majorant s)) := by
    intro k; obtain ⟨M, hM⟩ := ht_diff k
    refine ⟨M, fun N hN => ?_⟩
    -- ||a| - |b|| ≤ |a - b|
    have htri : ∀ a b : Real, Real.abs (Real.abs a - Real.abs b) ≤ Real.abs (a - b) := fun a b => by
      rw [Real.abs_le_iff]
      constructor
      · have h1 : Real.abs a ≤ Real.abs (a - b) + Real.abs b := by
          have heq : a = (a - b) + b := by rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
          conv => lhs; rw [heq]
          exact Real.abs_add_le _ _
        have h2 := Real.add_le_add_right h1 (-Real.abs b)
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2; exact h2
      · have h1 : Real.abs b ≤ Real.abs (b - a) + Real.abs a := by
          have heq : b = (b - a) + a := by rw [Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero]
          conv => lhs; rw [heq]
          exact Real.abs_add_le _ _
        rw [Real.abs_sub_comm b a] at h1
        have h2 := Real.add_le_add_right h1 (-Real.abs a)
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        have hneg : -(Real.abs a - Real.abs b) = Real.abs b - Real.abs a := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, C.neg_add_real, Real.neg_neg, Real.add_comm]
        rwa [hneg]
    exact Real.le_trans (htri _ _) (hM N hN)
  have ht2 := Real.tendsTo_mul (Real.tendsTo_const (Real.abs (r - s))) (tendsTo_majorant f hR1)
  apply Real.tendsTo_le ht_abs ht2
  intro N
  have hrsum_sub : rsum (fun j => C.norm (f.coeff j) * r ^ j) N - rsum (fun j => C.norm (f.coeff j) * s ^ j) N =
                   rsum (fun j => C.norm (f.coeff j) * (r ^ j - s ^ j)) N := by
    induction N with
    | zero => exact Real.add_neg_cancel 0
    | succ n ihn =>
      change (rsum (fun j => C.norm (f.coeff j) * r ^ j) n + C.norm (f.coeff n) * r ^ n) -
             (rsum (fun j => C.norm (f.coeff j) * s ^ j) n + C.norm (f.coeff n) * s ^ n) =
             rsum (fun j => C.norm (f.coeff j) * (r ^ j - s ^ j)) n + C.norm (f.coeff n) * (r ^ n - s ^ n)
      rw [← ihn]
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, C.neg_add_real, Real.left_distrib, Real.mul_neg]
      rw [Real.add_assoc, ← Real.add_assoc (C.norm (f.coeff n) * r ^ n),
          Real.add_comm (C.norm (f.coeff n) * r ^ n) (-(rsum (fun j => C.norm (f.coeff j) * s ^ j) n)),
          Real.add_assoc (-(rsum (fun j => C.norm (f.coeff j) * s ^ j) n)), ← Real.add_assoc]
  rw [hrsum_sub, ← rsum_mul_left]
  have habs_rsum : ∀ (g : Nat → Real) (M : Nat), Real.abs (rsum g M) ≤ rsum (fun j => Real.abs (g j)) M := by
    intro g M
    induction M with
    | zero => rw [rsum, rsum, Real.abs_zero]; exact Real.le_refl 0
    | succ n ihn => exact Real.le_trans (Real.abs_add_le _ _) (Real.add_le_add_right ihn _)
  apply Real.le_trans (habs_rsum _ N)
  apply rsum_le_rsum
  intro j
  rw [Real.abs_mul, Real.abs_of_nonneg (C.norm_nonneg _)]
  cases j with
  | zero =>
    have h0 : (1 : Real) - 1 = 0 := Real.add_neg_cancel 1
    change C.norm (f.coeff 0) * Real.abs (1 - 1) ≤ Real.abs (r - s) * (C.norm (f.coeff 0) * 1)
    rw [h0, Real.abs_zero, Real.mul_zero, Real.mul_one]
    exact Real.mul_nonneg (Real.abs_nonneg _) (C.norm_nonneg _)
  | succ k =>
    have hpow := real_pow_sub_abs_le hr0 hs0 hr hs (k + 1)
    have hch := real_choose_mul_pow_le_add_pow R hR (k + 1) 1 (by omega)
    have hch1 : natChoose (k + 1) 1 = k + 1 := by
      clear hpow hch
      induction k with
      | zero => rfl
      | succ m ihm => change natChoose (m + 1) 0 + natChoose (m + 1) 1 = m + 2; rw [ihm]; simp [natChoose]; omega
    rw [hch1] at hch
    have hle1 := Real.mul_le_mul_of_nonneg_left (C.norm_nonneg (f.coeff (k + 1))) hpow
    have hsub1 : k + 1 - 1 = k := by omega
    rw [hsub1] at hle1 hch
    have hrearr : C.norm (f.coeff (k + 1)) * (Real.abs (r - s) * Real.ofNat (k + 1) * R ^ k) =
                  Real.abs (r - s) * (C.norm (f.coeff (k + 1)) * (Real.ofNat (k + 1) * R ^ k)) := by
      rw [Real.mul_assoc (Real.abs (r - s)), ← Real.mul_assoc (C.norm (f.coeff (k + 1))),
          Real.mul_comm (C.norm (f.coeff (k + 1))) (Real.abs (r - s)), Real.mul_assoc (Real.abs (r - s))]
    change C.norm (f.coeff (k + 1)) * Real.abs (r ^ (k + 1) - s ^ (k + 1)) ≤
           Real.abs (r - s) * (C.norm (f.coeff (k + 1)) * (R + 1) ^ (k + 1))
    exact Real.le_trans hle1 (by
      rw [hrearr]
      exact Real.mul_le_mul_of_nonneg_left (Real.abs_nonneg _)
        (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hch))

/-! ### Algebra on Entire1: add, neg, sub, const, smul, mul, pow, integrate, expSeries -/

def const (c : C) : Entire1 where
  coeff j := match j with | 0 => c | _ + 1 => 0
  conv r hr := by
    refine ⟨C.norm c, fun N => ?_⟩
    cases N with
    | zero => exact C.norm_nonneg c
    | succ n =>
      have hrest : ∀ m, rsum (fun j => C.norm (match j with | 0 => c | _ + 1 => 0) * r ^ j) (m + 1) = C.norm c := by
        intro m
        induction m with
        | zero =>
          change 0 + C.norm c * 1 = C.norm c
          rw [Real.zero_add, Real.mul_one]
        | succ m ihm =>
          change rsum (fun j => C.norm (match j with | 0 => c | _ + 1 => 0) * r ^ j) (m + 1) + C.norm 0 * r ^ (m + 1) = C.norm c
          rw [ihm, C.norm_zero, Real.zero_mul, Real.add_zero]
      rw [hrest n]; exact Real.le_refl _

theorem eval_const (c z : C) : (const c).eval z = c := by
  apply C.tendsTo_unique (tendsTo_eval (const c) z)
  intro k
  refine ⟨1, fun N hN => ?_⟩
  have hsum : ∀ m, csum (fun j => (const c).coeff j * z ^ j) (m + 1) = c := by
    intro m
    induction m with
    | zero => change 0 + c * 1 = c; rw [C.zero_add, C.mul_one]
    | succ m ihm =>
      change csum (fun j => (const c).coeff j * z ^ j) (m + 1) + 0 * z ^ (m + 1) = c
      rw [ihm, C.zero_mul, C.add_zero]
  cases N with
  | zero => omega
  | succ m =>
    dsimp only
    rw [hsum m]
    have hz : c - c = 0 := C.add_neg_cancel c
    rw [hz, C.norm_zero]; exact (Real.invNat_pos k).1

def add (f g : Entire1) : Entire1 where
  coeff j := f.coeff j + g.coeff j
  conv r hr := by
    obtain ⟨B1, hB1⟩ := f.conv r hr
    obtain ⟨B2, hB2⟩ := g.conv r hr
    refine ⟨B1 + B2, fun N => ?_⟩
    have h1 : rsum (fun j => C.norm (f.coeff j + g.coeff j) * r ^ j) N ≤
              rsum (fun j => C.norm (f.coeff j) * r ^ j + C.norm (g.coeff j) * r ^ j) N := by
      apply rsum_le_rsum; intro j
      rw [← Real.right_distrib]
      exact Real.mul_le_mul_of_nonneg_right (C.norm_add_le _ _) (real_pow_nonneg hr j)
    rw [rsum_add] at h1
    exact Real.le_trans h1 (Real.add_le_add (hB1 N) (hB2 N))

theorem eval_add (f g : Entire1) (z : C) : (f.add g).eval z = f.eval z + g.eval z := by
  apply C.tendsTo_unique (tendsTo_eval (f.add g) z)
  have heq : (fun N => csum (fun j => (f.add g).coeff j * z ^ j) N) =
             (fun N => csum (fun j => f.coeff j * z ^ j) N + csum (fun j => g.coeff j * z ^ j) N) := by
    funext N; rw [← csum_add]; congr 1; funext j; exact C.right_distrib _ _ _
  rw [heq]; exact C.tendsTo_add (tendsTo_eval f z) (tendsTo_eval g z)

def neg (f : Entire1) : Entire1 where
  coeff j := -(f.coeff j)
  conv r hr := by
    obtain ⟨B, hB⟩ := f.conv r hr
    refine ⟨B, fun N => ?_⟩
    have heq : (fun j => C.norm (-(f.coeff j)) * r ^ j) = (fun j => C.norm (f.coeff j) * r ^ j) := by
      funext j; rw [C.norm_neg]
    rw [heq]; exact hB N

theorem eval_neg (f : Entire1) (z : C) : (f.neg).eval z = -(f.eval z) := by
  apply C.tendsTo_unique (tendsTo_eval (f.neg) z)
  have heq : (fun N => csum (fun j => (f.neg).coeff j * z ^ j) N) =
             (fun N => -(csum (fun j => f.coeff j * z ^ j) N)) := by
    funext N; rw [← csum_neg]; congr 1; funext j
    change -(f.coeff j) * z ^ j = -(f.coeff j * z ^ j)
    have h : f.coeff j * z ^ j + (-(f.coeff j)) * z ^ j = 0 := by rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
    have h2 := congrArg (-(f.coeff j * z ^ j) + ·) h
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
  rw [heq]
  intro k; obtain ⟨M, hM⟩ := tendsTo_eval f z k
  refine ⟨M, fun N hN => ?_⟩
  have h1 : -(csum (fun j => f.coeff j * z ^ j) N) - -(f.eval z) = -(csum (fun j => f.coeff j * z ^ j) N - f.eval z) := by
    apply C.ext <;> (change -_ + -(-_) = -(_ + -_); rw [Real.neg_neg, C.neg_add_real, Real.neg_neg])
  rw [h1, C.norm_neg]; exact hM N hN

def sub (f g : Entire1) : Entire1 := f.add g.neg

theorem eval_sub (f g : Entire1) (z : C) : (f.sub g).eval z = f.eval z - g.eval z := by
  unfold sub; rw [eval_add, eval_neg]; rfl

def smul (c : C) (f : Entire1) : Entire1 where
  coeff j := c * f.coeff j
  conv r hr := by
    obtain ⟨B, hB⟩ := f.conv r hr
    refine ⟨C.norm c * B, fun N => ?_⟩
    have heq : (fun j => C.norm (c * f.coeff j) * r ^ j) = (fun j => C.norm c * (C.norm (f.coeff j) * r ^ j)) := by
      funext j; rw [C.norm_mul, Real.mul_assoc]
    rw [heq, rsum_mul_left]
    exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg c) (hB N)

theorem eval_smul (c : C) (f : Entire1) (z : C) : (f.smul c).eval z = c * f.eval z := by
  apply C.tendsTo_unique (tendsTo_eval (f.smul c) z)
  have heq : (fun N => csum (fun j => (f.smul c).coeff j * z ^ j) N) =
             (fun N => c * csum (fun j => f.coeff j * z ^ j) N) := by
    funext N; rw [← csum_mul_left]; congr 1; funext j; exact C.mul_assoc _ _ _
  rw [heq]
  intro k
  obtain ⟨M, hM⟩ := Real.archimedean (C.norm c + 1)
  have hMpos : 0 < M := by
    apply Classical.byContradiction; intro h0
    have hM0 : M = 0 := by omega
    rw [hM0] at hM
    have h1 : (0 : Real) < C.norm c + 1 := by
      have := Real.add_le_add_left Real.zero_lt_one.1 (C.norm c); rw [Real.add_zero] at this
      exact Real.lt_of_le_of_lt (C.norm_nonneg c) (by
        refine ⟨this, fun heq => ?_⟩
        have := congrArg (· + -C.norm c) heq
        rw [Real.add_neg_cancel, Real.add_comm (C.norm c + 1), ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add] at this
        exact Real.zero_ne_one this)
    exact Real.not_lt_of_le hM h1
  let j := M * (k + 1) - 1
  obtain ⟨N, hN⟩ := tendsTo_eval f z j
  refine ⟨N, fun n hn => ?_⟩
  have hdiff : c * csum (fun i => f.coeff i * z ^ i) n - c * f.eval z = c * (csum (fun i => f.coeff i * z ^ i) n - f.eval z) := by
    rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib]
    congr 1
    have h : c * f.eval z + c * (-(f.eval z)) = 0 := by rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
    have h2 := congrArg (-(c * f.eval z) + ·) h
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2.symm
  rw [hdiff, C.norm_mul]
  have hcM : C.norm c ≤ Real.ofNat M := by
    have h1 : C.norm c ≤ C.norm c + 1 := by have := Real.add_le_add_left Real.zero_lt_one.1 (C.norm c); rwa [Real.add_zero] at this
    exact Real.le_trans h1 hM
  have h1 := Real.le_trans (Real.mul_le_mul_of_nonneg_right hcM (C.norm_nonneg _))
                           (Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg M) (hN n hn))
  have h2 : Real.ofNat M * Real.ofQ (Q.invNat j) ≤ Real.ofQ (Q.invNat k) := by
    change Real.ofQ (Q.ofNat M) * Real.ofQ (Q.invNat j) ≤ Real.ofQ (Q.invNat k)
    rw [← Real.ofQ_mul, Real.ofQ_le_iff]
    have hj : j + 1 = M * (k + 1) := Nat.sub_add_cancel (Nat.mul_pos hMpos (Nat.succ_pos k))
    change ((M : Int) * 1) * ((k + 1 : Nat) : Int) ≤ 1 * ((1 * (j + 1) : Nat) : Int)
    rw [hj]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Real.le_trans h1 h2

/-! ### Identity Theorem for Power Series -/

theorem coeff_eq_zero_of_eval_eq_zero (f : Entire1) (hf : ∀ z : C, f.eval z = 0) :
    ∀ j : Nat, f.coeff j = 0 := by
  -- Strong induction on j
  intro j
  suffices hstrong : ∀ n : Nat, ∀ i : Nat, i < n → f.coeff i = 0 by
    exact hstrong (j + 1) j (by omega)
  intro n
  induction n with
  | zero => intro i hi; omega
  | succ m ihm =>
    intro i hi
    by_cases him : i < m
    · exact ihm i him
    · have heqi : i = m := by omega
      subst i
      -- Now ∀ k < m, f.coeff k = 0. Show C.norm (f.coeff m) ≤ 0!
      have hnorm0 : C.norm (f.coeff m) ≤ 0 := by
        -- For every k : Nat, let t = 1 / (k + 1). Since f.eval t = 0 and first m coeffs are 0:
        -- f.eval t = t^m * (f.coeff m + tail), where norm(tail) ≤ t * f.majorant 2!
        have hM2 : 0 ≤ f.majorant (Real.ofNat 2) := majorant_nonneg f (real_ofNat_nonneg 2)
        obtain ⟨B, hB⟩ := Real.archimedean (f.majorant (Real.ofNat 2) + 1)
        have hBpos : 0 < B := by
          apply Classical.byContradiction; intro h0
          have hB0 : B = 0 := by omega
          rw [hB0] at hB
          have hlt : (0 : Real) < f.majorant (Real.ofNat 2) + 1 := by
            have h1 := Real.add_le_add_left Real.zero_lt_one.1 (f.majorant (Real.ofNat 2)); rw [Real.add_zero] at h1
            exact Real.lt_of_le_of_lt hM2 ⟨h1, fun heq => by
              have := congrArg (· + -(f.majorant (Real.ofNat 2))) heq
              rw [Real.add_neg_cancel, Real.add_comm (f.majorant (Real.ofNat 2) + 1), ← Real.add_assoc, Real.neg_add_cancel, Real.zero_add] at this
              exact Real.zero_ne_one this⟩
          exact Real.not_lt_of_le hB hlt
        apply Real.le_of_forall_invNat
        intro k
        rw [Real.zero_add]
        let r := Real.ofQ (Q.invNat (B * (k + 1) - 1))
        have hr_pos : 0 < r := Real.invNat_pos _
        have hr_le1 : r ≤ 1 := by
          change Real.ofQ (Q.invNat (B * (k + 1) - 1)) ≤ Real.ofQ (Q.ofNat 1)
          rw [Real.ofQ_le_iff]; change (1 : Int) * 1 ≤ 1 * ((B * (k + 1) - 1 + 1 : Nat) : Int); omega
        let t := C.ofReal r
        have ht_norm : C.norm t = r := by rw [C.norm_ofReal, Real.abs_of_nonneg hr_pos.1]
        -- Since f.eval t = 0, for every N > m, csum (j => f.coeff j * t^j) N
        -- equals f.coeff m * t^m + csum (j => f.coeff (m+1+j) * t^(m+1+j)) (N - m - 1)
        have htail_bound : C.norm (f.coeff m * t ^ m) ≤ r ^ (m + 1) * f.majorant (Real.ofNat 2) := by
          -- f.coeff m * t^m = (f.coeff m * t^m - f.eval t) = - lim_{N} (csum_{j=m+1}^{N-1} f.coeff j * t^j)
          have ht_zero : f.eval t = 0 := hf t
          have hts := tendsTo_eval f t
          rw [ht_zero] at hts
          -- Shift sequence N => N + m + 1
          have hts_shift : C.tendsTo (fun N => csum (fun j => f.coeff j * t ^ j) (N + m + 1)) 0 := by
            intro eps; obtain ⟨M0, hM0⟩ := hts eps
            exact ⟨M0, fun N hN => hM0 (N + m + 1) (by omega)⟩
          -- For every N, csum (N+m+1) = f.coeff m * t^m + csum (j => f.coeff (m+1+j) * t^(m+1+j)) N
          have hsplit : ∀ N, csum (fun j => f.coeff j * t ^ j) (N + m + 1) =
                             f.coeff m * t ^ m + csum (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) N := by
            intro N
            induction N with
            | zero =>
              have hzero_prefix : ∀ p, p ≤ m → csum (fun j => f.coeff j * t ^ j) p = 0 := by
                intro p hp
                induction p with
                | zero => rfl
                | succ q ihq =>
                  change csum (fun j => f.coeff j * t ^ j) q + f.coeff q * t ^ q = 0
                  rw [ihq (by omega), ihm q (by omega), C.zero_mul, C.add_zero]
              rw [Nat.zero_add]
              change csum (fun j => f.coeff j * t ^ j) m + f.coeff m * t ^ m = f.coeff m * t ^ m + 0
              rw [hzero_prefix m (Nat.le_refl m), C.zero_add, C.add_zero]
            | succ n ihn =>
              have hidx : n + 1 + m + 1 = (n + m + 1) + 1 := by omega
              rw [hidx]
              change csum (fun j => f.coeff j * t ^ j) (n + m + 1) + f.coeff (n + m + 1) * t ^ (n + m + 1) =
                     f.coeff m * t ^ m + (csum (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) n +
                                          f.coeff (m + 1 + n) * t ^ (m + 1 + n))
              rw [ihn, C.add_assoc]
              have hidx2 : n + m + 1 = m + 1 + n := by omega
              rw [hidx2]
          -- So norm(f.coeff m * t^m) ≤ norm(csum(N+m+1)) + norm(tail N)
          -- As N → ∞, norm(csum(N+m+1)) → 0, and norm(tail N) ≤ r^(m+1) * f.majorant 2!
          have hnorm_tends : Real.tendsTo (fun N => C.norm (csum (fun j => f.coeff j * t ^ j) (N + m + 1))) 0 := by
            have := C.tendsTo_norm hts_shift; rwa [C.norm_zero] at this
          have hsum_tends := Real.tendsTo_add hnorm_tends (Real.tendsTo_const (r ^ (m + 1) * f.majorant (Real.ofNat 2)))
          rw [Real.zero_add] at hsum_tends
          apply Real.tendsTo_le (Real.tendsTo_const _) hsum_tends
          intro N
          have htri : C.norm (f.coeff m * t ^ m) ≤
                      C.norm (csum (fun j => f.coeff j * t ^ j) (N + m + 1)) +
                      C.norm (csum (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) N) := by
            have heq : f.coeff m * t ^ m = csum (fun j => f.coeff j * t ^ j) (N + m + 1) +
                                           -(csum (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) N) := by
              rw [hsplit N, C.add_assoc, C.add_neg_cancel, C.add_zero]
            conv => lhs; rw [heq]
            have := C.norm_add_le (csum (fun j => f.coeff j * t ^ j) (N + m + 1))
                                  (-(csum (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) N))
            rwa [C.norm_neg] at this
          apply Real.le_trans htri
          apply Real.add_le_add_left
          -- Bound norm(tail N) ≤ r^(m+1) * f.majorant 2
          have h1 := norm_csum_le (fun j => f.coeff (m + 1 + j) * t ^ (m + 1 + j)) N
          have hterm : ∀ j, C.norm (f.coeff (m + 1 + j) * t ^ (m + 1 + j)) ≤
                            r ^ (m + 1) * (C.norm (f.coeff (m + 1 + j)) * Real.ofNat 2 ^ (m + 1 + j)) := fun j => by
            rw [C.norm_mul, C.norm_pow, ht_norm]
            have hpow_add : ∀ a b : Nat, r ^ (a + b) = r ^ a * r ^ b := by
              intro a b; induction b with | zero => exact (Real.mul_one _).symm | succ b ihb =>
                change r ^ (a + b) * r = r ^ a * (r ^ b * r); rw [ihb, Real.mul_assoc]
            rw [hpow_add (m + 1) j]
            have hle1 : r ^ j ≤ Real.ofNat 2 ^ (m + 1 + j) := by
              have h12 : (1 : Real) ≤ Real.ofNat 2 := (Real.ofQ_le_iff _ _).mpr (by change (1 : Int) * 1 ≤ 2 * 1; omega)
              have hr2 : r ^ j ≤ 1 := by
                have := real_pow_mono hr_pos.1 hr_le1 j
                have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
                rwa [h1p j] at this
              have h2p : (1 : Real) ≤ Real.ofNat 2 ^ (m + 1 + j) := by
                have := real_pow_mono Real.zero_lt_one.1 h12 (m + 1 + j)
                have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
                rwa [h1p] at this
              exact Real.le_trans hr2 h2p
            have hrearr : C.norm (f.coeff (m + 1 + j)) * (r ^ (m + 1) * r ^ j) =
                          r ^ (m + 1) * (C.norm (f.coeff (m + 1 + j)) * r ^ j) := by
              rw [← Real.mul_assoc, Real.mul_comm (C.norm _) (r ^ (m + 1)), Real.mul_assoc]
            rw [hrearr]
            exact Real.mul_le_mul_of_nonneg_left (real_pow_nonneg hr_pos.1 (m + 1))
              (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hle1)
          have h2 := Real.le_trans h1 (rsum_le_rsum hterm N)
          rw [rsum_mul_left] at h2
          -- rsum (j => g (m+1+j)) N ≤ rsum g (N + m + 1) ≤ f.majorant 2
          have hshift : ∀ (g : Nat → Real) (M0 : Nat), (∀ p, 0 ≤ g p) → rsum (fun j => g (m + 1 + j)) M0 ≤ rsum g (M0 + (m + 1)) := by
            intro g M0 hg
            induction M0 with
            | zero => rw [Nat.zero_add]; exact rsum_nonneg hg (m + 1)
            | succ q ihq =>
              have hidx : q + 1 + (m + 1) = (q + (m + 1)) + 1 := by omega
              rw [hidx]
              change rsum (fun j => g (m + 1 + j)) q + g (m + 1 + q) ≤ rsum g (q + (m + 1)) + g (q + (m + 1))
              rw [Nat.add_comm (m + 1) q]
              exact Real.add_le_add_right ihq _
          have h3 := hshift (fun p => C.norm (f.coeff p) * Real.ofNat 2 ^ p) N
                            (fun p => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg (real_ofNat_nonneg 2) p))
          exact Real.le_trans h2 (Real.mul_le_mul_of_nonneg_left (real_pow_nonneg hr_pos.1 (m + 1))
            (Real.le_trans h3 (rsum_le_majorant f (real_ofNat_nonneg 2) (N + (m + 1)))))
        -- Cancel r^m > 0 from htail_bound!
        rw [C.norm_mul, C.norm_pow, ht_norm] at htail_bound
        change C.norm (f.coeff m) * r ^ m ≤ (r ^ m * r) * f.majorant (Real.ofNat 2) at htail_bound
        have hrm_pos : 0 < r ^ m := by
          have haux : ∀ q : Nat, 0 < r ^ q := by
            intro q; induction q with | zero => exact Real.zero_lt_one | succ q ihq => exact Real.mul_pos ihq hr_pos
          exact haux m
        have hcancel := Real.mul_le_mul_of_nonneg_right htail_bound (Real.inv_pos hrm_pos).1
        rw [Real.mul_assoc (C.norm (f.coeff m)), Real.mul_inv_cancel hrm_pos.2.symm, Real.mul_one] at hcancel
        have hR : (r ^ m * r) * f.majorant (Real.ofNat 2) * Real.inv (r ^ m) = r * f.majorant (Real.ofNat 2) := by
          rw [Real.mul_assoc (r ^ m), Real.mul_comm (r ^ m), Real.mul_assoc, Real.mul_inv_cancel hrm_pos.2.symm, Real.mul_one]
        rw [hR] at hcancel
        -- Now r * f.majorant 2 ≤ r * B ≤ 1/(k+1)!
        have hMB : f.majorant (Real.ofNat 2) ≤ Real.ofNat B := by
          have h1 : f.majorant (Real.ofNat 2) ≤ f.majorant (Real.ofNat 2) + 1 := by
            have := Real.add_le_add_left Real.zero_lt_one.1 (f.majorant (Real.ofNat 2)); rwa [Real.add_zero] at this
          exact Real.le_trans h1 hB
        have hleB := Real.le_trans hcancel (Real.mul_le_mul_of_nonneg_left hr_pos.1 hMB)
        have hfin : r * Real.ofNat B ≤ Real.ofQ (Q.invNat k) := by
          change Real.ofQ (Q.invNat (B * (k + 1) - 1)) * Real.ofQ (Q.ofNat B) ≤ Real.ofQ (Q.invNat k)
          rw [← Real.ofQ_mul, Real.ofQ_le_iff]
          have hsub : B * (k + 1) - 1 + 1 = B * (k + 1) := Nat.sub_add_cancel (Nat.mul_pos hBpos (Nat.succ_pos k))
          change (1 * (B : Int)) * ((k + 1 : Nat) : Int) ≤ 1 * (((B * (k + 1) - 1 + 1) * 1 : Nat) : Int)
          rw [hsub]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
        exact Real.le_trans hleB hfin
      exact C.norm_eq_zero.mp (Real.le_antisymm hnorm0 (C.norm_nonneg _))

theorem coeff_eq_of_eval_eq (f g : Entire1) (h : ∀ z : C, f.eval z = g.eval z) :
    ∀ j : Nat, f.coeff j = g.coeff j := by
  have hsub : ∀ z : C, (f.sub g).eval z = 0 := fun z => by
    rw [eval_sub, h z]; exact C.add_neg_cancel _
  intro j
  have hz := coeff_eq_zero_of_eval_eq_zero (f.sub g) hsub j
  change f.coeff j + -(g.coeff j) = 0 at hz
  have := congrArg (· + g.coeff j) hz
  rw [C.zero_add, C.add_assoc, C.neg_add_cancel, C.add_zero] at this
  exact this

/-! ### Cauchy Product (mul), Powers, Integration, and Exponential -/

theorem rsum_cauchy_triangle (a b : Nat → Real) (N : Nat) :
    rsum (fun n => rsum (fun j => a j * b (n - j)) (n + 1)) N =
    rsum (fun j => a j * rsum b (N - j)) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change rsum (fun m => rsum (fun j => a j * b (m - j)) (m + 1)) n +
           rsum (fun j => a j * b (n - j)) (n + 1) =
           rsum (fun j => a j * rsum b (n + 1 - j)) n + a n * rsum b (n + 1 - n)
    rw [ih]
    have hstep : rsum (fun j => a j * rsum b (n + 1 - j)) n =
                 rsum (fun j => a j * rsum b (n - j)) n + rsum (fun j => a j * b (n - j)) n := by
      rw [← rsum_add]
      have hcongr : ∀ M, M ≤ n → rsum (fun j => a j * rsum b (n + 1 - j)) M =
                                 rsum (fun j => a j * rsum b (n - j) + a j * b (n - j)) M := by
        intro M hM
        induction M with
        | zero => rfl
        | succ m ihm =>
          change rsum (fun j => a j * rsum b (n + 1 - j)) m + a m * rsum b (n + 1 - m) =
                 rsum (fun j => a j * rsum b (n - j) + a j * b (n - j)) m + (a m * rsum b (n - m) + a m * b (n - m))
          rw [ihm (by omega)]
          have hsub : n + 1 - m = (n - m) + 1 := by omega
          rw [hsub]
          change _ + a m * (rsum b (n - m) + b (n - m)) = _
          rw [Real.left_distrib]
      exact hcongr n (Nat.le_refl n)
    rw [hstep]
    have hnn : n + 1 - n = 1 := by omega
    rw [hnn]
    change rsum (fun j => a j * rsum b (n - j)) n + (rsum (fun j => a j * b (n - j)) n + a n * b (n - n)) =
           (rsum (fun j => a j * rsum b (n - j)) n + rsum (fun j => a j * b (n - j)) n) + a n * (0 + b 0)
    rw [Nat.sub_self, Real.zero_add, Real.add_assoc]

theorem csum_cauchy_triangle (a b : Nat → C) (N : Nat) :
    csum (fun n => csum (fun j => a j * b (n - j)) (n + 1)) N =
    csum (fun j => a j * csum b (N - j)) N := by
  induction N with
  | zero => rfl
  | succ n ih =>
    change csum (fun m => csum (fun j => a j * b (m - j)) (m + 1)) n +
           csum (fun j => a j * b (n - j)) (n + 1) =
           csum (fun j => a j * csum b (n + 1 - j)) n + a n * csum b (n + 1 - n)
    rw [ih]
    have hstep : csum (fun j => a j * csum b (n + 1 - j)) n =
                 csum (fun j => a j * csum b (n - j)) n + csum (fun j => a j * b (n - j)) n := by
      rw [← csum_add]
      have hcongr : ∀ M, M ≤ n → csum (fun j => a j * csum b (n + 1 - j)) M =
                                 csum (fun j => a j * csum b (n - j) + a j * b (n - j)) M := by
        intro M hM
        induction M with
        | zero => rfl
        | succ m ihm =>
          change csum (fun j => a j * csum b (n + 1 - j)) m + a m * csum b (n + 1 - m) =
                 csum (fun j => a j * csum b (n - j) + a j * b (n - j)) m + (a m * csum b (n - m) + a m * b (n - m))
          rw [ihm (by omega)]
          have hsub : n + 1 - m = (n - m) + 1 := by omega
          rw [hsub]
          change _ + a m * (csum b (n - m) + b (n - m)) = _
          rw [C.left_distrib]
      exact hcongr n (Nat.le_refl n)
    rw [hstep]
    have hnn : n + 1 - n = 1 := by omega
    rw [hnn]
    change csum (fun j => a j * csum b (n - j)) n + (csum (fun j => a j * b (n - j)) n + a n * b (n - n)) =
           (csum (fun j => a j * csum b (n - j)) n + csum (fun j => a j * b (n - j)) n) + a n * (0 + b 0)
    rw [Nat.sub_self, C.zero_add, C.add_assoc]

theorem rsum_cauchy_prod_le {a b : Nat → Real} (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (N : Nat) :
    rsum (fun n => rsum (fun j => a j * b (n - j)) (n + 1)) N ≤ rsum a N * rsum b N := by
  rw [rsum_cauchy_triangle, ← rsum_mul_right]
  apply rsum_le_rsum
  intro j
  exact Real.mul_le_mul_of_nonneg_left (ha j) (rsum_mono hb (Nat.sub_le N j))

def mul (f g : Entire1) : Entire1 where
  coeff n := csum (fun j => f.coeff j * g.coeff (n - j)) (n + 1)
  conv r hr := by
    obtain ⟨B1, hB1⟩ := f.conv r hr
    obtain ⟨B2, hB2⟩ := g.conv r hr
    have hB1_nn : 0 ≤ B1 := Real.le_trans (Real.le_refl 0) (hB1 0)
    have hB2_nn : 0 ≤ B2 := Real.le_trans (Real.le_refl 0) (hB2 0)
    refine ⟨B1 * B2, fun N => ?_⟩
    have hterm : ∀ n, C.norm (csum (fun j => f.coeff j * g.coeff (n - j)) (n + 1)) * r ^ n ≤
                      rsum (fun j => (C.norm (f.coeff j) * r ^ j) * (C.norm (g.coeff (n - j)) * r ^ (n - j))) (n + 1) := fun n => by
      have h1 := norm_csum_le (fun j => f.coeff j * g.coeff (n - j)) (n + 1)
      have h2 := Real.mul_le_mul_of_nonneg_right h1 (real_pow_nonneg hr n)
      rw [← rsum_mul_right] at h2
      apply Real.le_trans h2
      have hcongr : ∀ M, M ≤ n + 1 →
          rsum (fun j => C.norm (f.coeff j * g.coeff (n - j)) * r ^ n) M ≤
          rsum (fun j => (C.norm (f.coeff j) * r ^ j) * (C.norm (g.coeff (n - j)) * r ^ (n - j))) M := by
        intro M hM
        induction M with
        | zero => exact Real.le_refl 0
        | succ m ihm =>
          apply Real.add_le_add (ihm (by omega))
          dsimp only
          rw [C.norm_mul]
          have hpow : r ^ n = r ^ m * r ^ (n - m) := by
            have hadd : m + (n - m) = n := by omega
            have hpa : ∀ a b : Nat, r ^ (a + b) = r ^ a * r ^ b := by
              intro a b; induction b with | zero => exact (Real.mul_one _).symm | succ b ihb =>
                change r ^ (a + b) * r = r ^ a * (r ^ b * r); rw [ihb, Real.mul_assoc]
            rw [← hpa m (n - m), hadd]
          rw [hpow]
          have heq : C.norm (f.coeff m) * C.norm (g.coeff (n - m)) * (r ^ m * r ^ (n - m)) =
                     (C.norm (f.coeff m) * r ^ m) * (C.norm (g.coeff (n - m)) * r ^ (n - m)) := by
            rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc (C.norm (g.coeff (n - m))),
                Real.mul_comm (C.norm (g.coeff (n - m))) (r ^ m), Real.mul_assoc (r ^ m)]
          rw [heq]; exact Real.le_refl _
      exact hcongr (n + 1) (Nat.le_refl _)
    have hsum1 := rsum_le_rsum hterm N
    have hprod := rsum_cauchy_prod_le
      (fun j => Real.mul_nonneg (C.norm_nonneg (f.coeff j)) (real_pow_nonneg hr j))
      (fun j => Real.mul_nonneg (C.norm_nonneg (g.coeff j)) (real_pow_nonneg hr j)) N
    have hbd := Real.le_trans (Real.mul_le_mul_of_nonneg_right (hB1 N) (rsum_nonneg (fun j => Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg hr j)) N))
                              (Real.mul_le_mul_of_nonneg_left hB1_nn (hB2 N))
    exact Real.le_trans hsum1 (Real.le_trans hprod hbd)

theorem c_tendsTo_mul {u v : Nat → C} {L1 L2 : C} (hu : C.tendsTo u L1) (hv : C.tendsTo v L2) :
    C.tendsTo (fun n => u n * v n) (L1 * L2) := by
  -- Componentwise from Real.tendsTo_mul and Real.tendsTo_add/sub!
  have hu_re : Real.tendsTo (fun n => (u n).re) L1.re := fun k => by
    obtain ⟨N, hN⟩ := hu k; exact ⟨N, fun n hn => Real.le_trans (C.abs_re_le_norm (u n - L1)) (hN n hn)⟩
  have hu_im : Real.tendsTo (fun n => (u n).im) L1.im := fun k => by
    obtain ⟨N, hN⟩ := hu k; exact ⟨N, fun n hn => Real.le_trans (C.abs_im_le_norm (u n - L1)) (hN n hn)⟩
  have hv_re : Real.tendsTo (fun n => (v n).re) L2.re := fun k => by
    obtain ⟨N, hN⟩ := hv k; exact ⟨N, fun n hn => Real.le_trans (C.abs_re_le_norm (v n - L2)) (hN n hn)⟩
  have hv_im : Real.tendsTo (fun n => (v n).im) L2.im := fun k => by
    obtain ⟨N, hN⟩ := hv k; exact ⟨N, fun n hn => Real.le_trans (C.abs_im_le_norm (v n - L2)) (hN n hn)⟩
  have hre := Real.tendsTo_sub (Real.tendsTo_mul hu_re hv_re) (Real.tendsTo_mul hu_im hv_im)
  have him := Real.tendsTo_add (Real.tendsTo_mul hu_re hv_im) (Real.tendsTo_mul hu_im hv_re)
  intro k
  obtain ⟨N1, hN1⟩ := hre (2 * k + 1)
  obtain ⟨N2, hN2⟩ := him (2 * k + 1)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have h1 := C.norm_le_abs_re_add_abs_im (u n * v n - L1 * L2)
  have h2 := Real.add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
                             (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [Real.ofQ_invNat_double k] at h2
  exact Real.le_trans h1 h2

theorem eval_mul (f g : Entire1) (z : C) : (f.mul g).eval z = f.eval z * g.eval z := by
  -- Compare even subsequences 2*M:
  -- csum_f (2M) * csum_g (2M) - csum_{fg} (2M) = csum_{j<2M} a_j * (csum b (2M) - csum b (2M - j))
  let a : Nat → C := fun j => f.coeff j * z ^ j
  let b : Nat → C := fun j => g.coeff j * z ^ j
  have hprod_term : ∀ n, (f.mul g).coeff n * z ^ n = csum (fun j => a j * b (n - j)) (n + 1) := fun n => by
    change csum (fun j => f.coeff j * g.coeff (n - j)) (n + 1) * z ^ n =
           csum (fun j => (f.coeff j * z ^ j) * (g.coeff (n - j) * z ^ (n - j))) (n + 1)
    rw [C.mul_comm, ← csum_mul_left]
    have hcongr : ∀ M, M ≤ n + 1 →
        csum (fun j => z ^ n * (f.coeff j * g.coeff (n - j))) M =
        csum (fun j => (f.coeff j * z ^ j) * (g.coeff (n - j) * z ^ (n - j))) M := by
      intro M hM
      induction M with
      | zero => rfl
      | succ m ihm =>
        change csum (fun j => z ^ n * (f.coeff j * g.coeff (n - j))) m + z ^ n * (f.coeff m * g.coeff (n - m)) =
               csum (fun j => (f.coeff j * z ^ j) * (g.coeff (n - j) * z ^ (n - j))) m +
               (f.coeff m * z ^ m) * (g.coeff (n - m) * z ^ (n - m))
        rw [ihm (by omega)]
        congr 1
        have hpow : z ^ n = z ^ m * z ^ (n - m) := by
          have hadd : m + (n - m) = n := by omega
          have hpa : ∀ p q : Nat, z ^ (p + q) = z ^ p * z ^ q := by
            intro p q; induction q with | zero => exact (C.mul_one _).symm | succ q ihq =>
              change z ^ (p + q) * z = z ^ p * (z ^ q * z); rw [ihq, C.mul_assoc]
          rw [← hpa m (n - m), hadd]
        rw [hpow]
        rw [C.mul_assoc (f.coeff m), ← C.mul_assoc (z ^ m), C.mul_comm (z ^ m) (g.coeff (n - m)),
            C.mul_assoc (g.coeff (n - m)), ← C.mul_assoc (f.coeff m), C.mul_comm (f.coeff m * g.coeff (n - m))]
    exact hcongr (n + 1) (Nat.le_refl _)
  have hts_fg : C.tendsTo (fun M => csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M)) ((f.mul g).eval z) := by
    intro k; obtain ⟨N, hN⟩ := tendsTo_eval (f.mul g) z k
    exact ⟨N, fun M hM => hN (2 * M) (by omega)⟩
  have hts_prod : C.tendsTo (fun M => csum a (2 * M) * csum b (2 * M)) (f.eval z * g.eval z) := by
    have h1 : C.tendsTo (fun M => csum a (2 * M)) (f.eval z) := fun k => by
      obtain ⟨N, hN⟩ := tendsTo_eval f z k; exact ⟨N, fun M hM => hN (2 * M) (by omega)⟩
    have h2 : C.tendsTo (fun M => csum b (2 * M)) (g.eval z) := fun k => by
      obtain ⟨N, hN⟩ := tendsTo_eval g z k; exact ⟨N, fun M hM => hN (2 * M) (by omega)⟩
    exact c_tendsTo_mul h1 h2
  -- Show norm(csum a (2M) * csum b (2M) - csum_{fg} (2M)) → 0!
  have hdiff_zero : C.tendsTo (fun M => csum a (2 * M) * csum b (2 * M) - csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M)) 0 := by
    have hMa : Real.tendsTo (fun M => rsum (fun j => C.norm (a j)) M) (f.majorant (C.norm z)) := by
      have heq : (fun j => C.norm (a j)) = (fun j => C.norm (f.coeff j) * C.norm z ^ j) := by
        funext j; change C.norm (f.coeff j * z ^ j) = _; rw [C.norm_mul, C.norm_pow]
      rw [heq]; exact tendsTo_majorant f (C.norm_nonneg z)
    have hMb : Real.tendsTo (fun M => rsum (fun j => C.norm (b j)) M) (g.majorant (C.norm z)) := by
      have heq : (fun j => C.norm (b j)) = (fun j => C.norm (g.coeff j) * C.norm z ^ j) := by
        funext j; change C.norm (g.coeff j * z ^ j) = _; rw [C.norm_mul, C.norm_pow]
      rw [heq]; exact tendsTo_majorant g (C.norm_nonneg z)
    have hMa2 : Real.tendsTo (fun M => rsum (fun j => C.norm (a j)) (2 * M)) (f.majorant (C.norm z)) := fun k => by
      obtain ⟨N, hN⟩ := hMa k; exact ⟨N, fun M hM => hN (2 * M) (by omega)⟩
    have hMb2 : Real.tendsTo (fun M => rsum (fun j => C.norm (b j)) (2 * M)) (g.majorant (C.norm z)) := fun k => by
      obtain ⟨N, hN⟩ := hMb k; exact ⟨N, fun M hM => hN (2 * M) (by omega)⟩
    have hbound_tends : Real.tendsTo
        (fun M => f.majorant (C.norm z) * (rsum (fun j => C.norm (b j)) (2 * M) - rsum (fun j => C.norm (b j)) M) +
                  (rsum (fun j => C.norm (a j)) (2 * M) - rsum (fun j => C.norm (a j)) M) * g.majorant (C.norm z)) 0 := by
      have hdb := Real.tendsTo_sub hMb2 hMb; rw [Real.sub_eq_add_neg, Real.add_neg_cancel] at hdb
      have hda := Real.tendsTo_sub hMa2 hMa; rw [Real.sub_eq_add_neg, Real.add_neg_cancel] at hda
      have ht1 := Real.tendsTo_mul (Real.tendsTo_const (f.majorant (C.norm z))) hdb; rw [Real.mul_zero] at ht1
      have ht2 := Real.tendsTo_mul hda (Real.tendsTo_const (g.majorant (C.norm z))); rw [Real.zero_mul] at ht2
      have hsum := Real.tendsTo_add ht1 ht2; rwa [Real.add_zero] at hsum
    intro k
    obtain ⟨N, hN⟩ := hbound_tends k
    refine ⟨N, fun M hM => ?_⟩
    have hz_sub : csum a (2 * M) * csum b (2 * M) - csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M) - 0 =
                  csum a (2 * M) * csum b (2 * M) - csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M) := by
      rw [C.sub_eq_add_neg]
      have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
      rw [h0, C.add_zero]
    rw [hz_sub]
    -- Rewrite csum_{fg}(2M) using csum_cauchy_triangle
    have hfg_eq : csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M) = csum (fun j => a j * csum b (2 * M - j)) (2 * M) := by
      have heq : (fun n => (f.mul g).coeff n * z ^ n) = (fun n => csum (fun j => a j * b (n - j)) (n + 1)) := by
        funext n; exact hprod_term n
      rw [heq]; exact csum_cauchy_triangle a b (2 * M)
    rw [hfg_eq]
    have hdiff_eq : csum a (2 * M) * csum b (2 * M) - csum (fun j => a j * csum b (2 * M - j)) (2 * M) =
                    csum (fun j => a j * (csum b (2 * M) - csum b (2 * M - j))) (2 * M) := by
      rw [C.mul_comm (csum a (2 * M)), ← csum_mul_left, C.sub_eq_add_neg, ← csum_neg, ← csum_add]
      congr 1; funext j
      rw [C.mul_comm (csum b (2 * M)) (a j), C.sub_eq_add_neg, C.left_distrib]
      congr 1
      have h : a j * csum b (2 * M - j) + a j * (-(csum b (2 * M - j))) = 0 := by
        rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
      have h2 := congrArg (-(a j * csum b (2 * M - j)) + ·) h
      rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2.symm
    rw [hdiff_eq]
    -- Split sum into j < M and M ≤ j < 2*M!
    have hsplit_sum : ∀ (u : Nat → Real), rsum u (2 * M) = rsum u M + rsum (fun j => u (M + j)) M := by
      intro u
      have haux : ∀ p, rsum u (M + p) = rsum u M + rsum (fun j => u (M + j)) p := by
        intro p
        induction p with
        | zero => rw [Nat.add_zero]; exact (Real.add_zero _).symm
        | succ q ihq =>
          change rsum u (M + q) + u (M + q) = rsum u M + (rsum (fun j => u (M + j)) q + u (M + q))
          rw [ihq, Real.add_assoc]
      have h2m : 2 * M = M + M := by omega
      rw [h2m]; exact haux M
    have hnorm1 := norm_csum_le (fun j => a j * (csum b (2 * M) - csum b (2 * M - j))) (2 * M)
    rw [hsplit_sum] at hnorm1
    -- First half: j < M => 2*M - j ≥ M => norm(csum b (2M) - csum b (2M-j)) ≤ rsum |b| (2M) - rsum |b| M
    have hpart1 : rsum (fun j => C.norm (a j * (csum b (2 * M) - csum b (2 * M - j)))) M ≤
                  f.majorant (C.norm z) * (rsum (fun j => C.norm (b j)) (2 * M) - rsum (fun j => C.norm (b j)) M) := by
      have hle : rsum (fun j => C.norm (a j * (csum b (2 * M) - csum b (2 * M - j)))) M ≤
                 rsum (fun j => C.norm (a j) * (rsum (fun i => C.norm (b i)) (2 * M) - rsum (fun i => C.norm (b i)) M)) M := by
        have hcongr : ∀ p, p ≤ M →
            rsum (fun j => C.norm (a j * (csum b (2 * M) - csum b (2 * M - j)))) p ≤
            rsum (fun j => C.norm (a j) * (rsum (fun i => C.norm (b i)) (2 * M) - rsum (fun i => C.norm (b i)) M)) p := by
          intro p hp
          induction p with
          | zero => exact Real.le_refl 0
          | succ q ihq =>
            apply Real.add_le_add (ihq (by omega))
            dsimp only
            rw [C.norm_mul]
            apply Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _)
            have h1 := norm_csum_sub_le b (show 2 * M - q ≤ 2 * M by omega)
            have h2 : rsum (fun i => C.norm (b i)) M ≤ rsum (fun i => C.norm (b i)) (2 * M - q) :=
              rsum_mono (fun i => C.norm_nonneg (b i)) (by omega)
            exact Real.le_trans h1 (Real.add_le_add_left (Real.neg_le_neg h2) _)
        exact hcongr M (Nat.le_refl M)
      rw [rsum_mul_right] at hle
      have ha_le : rsum (fun j => C.norm (a j)) M ≤ f.majorant (C.norm z) := by
        have heq : (fun j => C.norm (a j)) = (fun j => C.norm (f.coeff j) * C.norm z ^ j) := by
          funext j; change C.norm (f.coeff j * z ^ j) = _; rw [C.norm_mul, C.norm_pow]
        rw [heq]; exact rsum_le_majorant f (C.norm_nonneg z) M
      have hdb_nn : 0 ≤ rsum (fun i => C.norm (b i)) (2 * M) - rsum (fun i => C.norm (b i)) M :=
        Real.sub_nonneg.mpr (rsum_mono (fun i => C.norm_nonneg (b i)) (by omega))
      exact Real.le_trans hle (Real.mul_le_mul_of_nonneg_right ha_le hdb_nn)
    -- Second half: j = M + j' => norm(csum b (2M) - csum b (2M - (M+j'))) ≤ g.majorant (norm z)
    have hpart2 : rsum (fun j => C.norm (a (M + j) * (csum b (2 * M) - csum b (2 * M - (M + j))))) M ≤
                  (rsum (fun j => C.norm (a j)) (2 * M) - rsum (fun j => C.norm (a j)) M) * g.majorant (C.norm z) := by
      have hle : rsum (fun j => C.norm (a (M + j) * (csum b (2 * M) - csum b (2 * M - (M + j))))) M ≤
                 rsum (fun j => C.norm (a (M + j)) * g.majorant (C.norm z)) M := by
        apply rsum_le_rsum; intro j
        rw [C.norm_mul]
        apply Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _)
        have h1 := norm_csum_sub_le b (show 2 * M - (M + j) ≤ 2 * M by omega)
        have h2 : rsum (fun i => C.norm (b i)) (2 * M) - rsum (fun i => C.norm (b i)) (2 * M - (M + j)) ≤
                  rsum (fun i => C.norm (b i)) (2 * M) := by
          have hnn := rsum_nonneg (fun i => C.norm_nonneg (b i)) (2 * M - (M + j))
          have := Real.add_le_add_left (Real.neg_le_neg hnn) (rsum (fun i => C.norm (b i)) (2 * M))
          have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
          rwa [h0, Real.add_zero] at this
        have hb_le : rsum (fun i => C.norm (b i)) (2 * M) ≤ g.majorant (C.norm z) := by
          have heq : (fun i => C.norm (b i)) = (fun i => C.norm (g.coeff i) * C.norm z ^ i) := by
            funext i; change C.norm (g.coeff i * z ^ i) = _; rw [C.norm_mul, C.norm_pow]
          rw [heq]; exact rsum_le_majorant g (C.norm_nonneg z) (2 * M)
        exact Real.le_trans h1 (Real.le_trans h2 hb_le)
      rw [rsum_mul_right] at hle
      have htail_a : rsum (fun j => C.norm (a (M + j))) M = rsum (fun j => C.norm (a j)) (2 * M) - rsum (fun j => C.norm (a j)) M := by
        have hs := hsplit_sum (fun j => C.norm (a j))
        have := congrArg (· + -(rsum (fun j => C.norm (a j)) M)) hs
        rw [Real.add_comm (rsum (fun j => C.norm (a j)) M), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this
        exact this.symm
      rw [htail_a] at hle; exact hle
    have hcomb := Real.le_trans hnorm1 (Real.add_le_add hpart1 hpart2)
    have hN' := hN M hM
    have hbd_nn : 0 ≤ f.majorant (C.norm z) * (rsum (fun j => C.norm (b j)) (2 * M) - rsum (fun j => C.norm (b j)) M) +
                      (rsum (fun j => C.norm (a j)) (2 * M) - rsum (fun j => C.norm (a j)) M) * g.majorant (C.norm z) := by
      have h1 := Real.mul_nonneg (majorant_nonneg f (C.norm_nonneg z))
                   (Real.sub_nonneg.mpr (rsum_mono (fun i => C.norm_nonneg (b i)) (show M ≤ 2 * M by omega)))
      have h2 := Real.mul_nonneg (Real.sub_nonneg.mpr (rsum_mono (fun i => C.norm_nonneg (a i)) (show M ≤ 2 * M by omega)))
                   (majorant_nonneg g (C.norm_nonneg z))
      have := Real.add_le_add h1 h2; rwa [Real.add_zero] at this
    have hz0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
    rw [Real.sub_eq_add_neg, hz0, Real.add_zero, Real.abs_of_nonneg hbd_nn] at hN'
    exact Real.le_trans hcomb hN'
  -- Now hts_prod - hts_fg → f.eval z * g.eval z - (f.mul g).eval z AND → 0, so equal!
  have htneg : C.tendsTo (fun M => -(csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M))) (-((f.mul g).eval z)) := by
    intro k; obtain ⟨N, hN⟩ := hts_fg k
    refine ⟨N, fun M hM => ?_⟩
    have heq : -(csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M)) - -((f.mul g).eval z) =
               -(csum (fun n => (f.mul g).coeff n * z ^ n) (2 * M) - (f.mul g).eval z) := by
      apply C.ext <;> (change -_ + -(-_) = -(_ + -_); rw [Real.neg_neg, C.neg_add_real, Real.neg_neg])
    rw [heq, C.norm_neg]; exact hN M hM
  have hts_diff := C.tendsTo_add hts_prod htneg
  have heq0 := C.tendsTo_unique hts_diff hdiff_zero
  have := congrArg (· + (f.mul g).eval z) heq0
  rw [C.zero_add, C.add_assoc, C.neg_add_cancel, C.add_zero] at this
  exact this.symm

def pow (f : Entire1) : Nat → Entire1
  | 0 => const 1
  | m + 1 => mul (pow f m) f

theorem eval_pow (f : Entire1) (m : Nat) (z : C) : (f.pow m).eval z = (f.eval z) ^ m := by
  induction m with
  | zero => exact eval_const 1 z
  | succ m ih =>
    change (mul (f.pow m) f).eval z = (f.eval z) ^ m * f.eval z
    rw [eval_mul, ih]

theorem pow_vanish_order (f : Entire1) {d : Nat} (hf : ∀ j, j < d → f.coeff j = 0) (m : Nat) :
    ∀ j, j < m * d → (f.pow m).coeff j = 0 := by
  induction m with
  | zero => intro j hj; simp at hj
  | succ m ih =>
    intro j hj
    change csum (fun k => (f.pow m).coeff k * f.coeff (j - k)) (j + 1) = 0
    have hzero : ∀ p, p ≤ j + 1 → csum (fun k => (f.pow m).coeff k * f.coeff (j - k)) p = 0 := by
      intro p hp
      induction p with
      | zero => rfl
      | succ q ihq =>
        change csum (fun k => (f.pow m).coeff k * f.coeff (j - k)) q + (f.pow m).coeff q * f.coeff (j - q) = 0
        rw [ihq (by omega), C.zero_add]
        by_cases hqm : q < m * d
        · rw [ih q hqm, C.zero_mul]
        · have hjd : j - q < d := by
            have : (m + 1) * d = m * d + d := by rw [Nat.add_mul, Nat.one_mul]
            omega
          rw [hf (j - q) hjd, C.mul_zero]
    exact hzero (j + 1) (Nat.le_refl _)

/-! ### Integration, Exponential Series, and Exponential Composition -/

noncomputable def integrate (f : Entire1) : Entire1 where
  coeff j := match j with
    | 0 => 0
    | k + 1 => f.coeff k * C.ofReal (Real.inv (Real.ofNat (k + 1)))
  conv r hr := by
    obtain ⟨B, hB⟩ := f.conv r hr
    have hB_nn : 0 ≤ B := Real.le_trans (Real.le_refl 0) (hB 0)
    refine ⟨r * B, fun N => ?_⟩
    cases N with
    | zero => exact Real.mul_nonneg hr hB_nn
    | succ n =>
      -- Sum from j = 0 to n: j = 0 term is 0; j = k + 1 term has norm ≤ |c_k| * r^(k+1) = r * (|c_k| * r^k)
      have haux : ∀ m, rsum (fun j => C.norm (match j with | 0 => 0 | k + 1 => f.coeff k * C.ofReal (Real.inv (Real.ofNat (k + 1)))) * r ^ j) (m + 1) ≤
                       r * rsum (fun k => C.norm (f.coeff k) * r ^ k) m := by
        intro m
        induction m with
        | zero =>
          change 0 + C.norm 0 * 1 ≤ r * 0
          rw [C.norm_zero, Real.zero_mul, Real.add_zero, Real.mul_zero]; exact Real.le_refl 0
        | succ m ihm =>
          change rsum (fun j => C.norm (match j with | 0 => 0 | k + 1 => f.coeff k * C.ofReal (Real.inv (Real.ofNat (k + 1)))) * r ^ j) (m + 1) +
                 C.norm (f.coeff m * C.ofReal (Real.inv (Real.ofNat (m + 1)))) * r ^ (m + 1) ≤
                 r * (rsum (fun k => C.norm (f.coeff k) * r ^ k) m + C.norm (f.coeff m) * r ^ m)
          rw [Real.left_distrib]
          apply Real.add_le_add ihm
          rw [C.norm_mul, C.norm_ofReal]
          have hinv_pos : (0 : Real) < Real.inv (Real.ofNat (m + 1)) := Real.inv_pos (real_ofNat_pos (Nat.succ_pos m))
          have hinv_le1 : Real.inv (Real.ofNat (m + 1)) ≤ 1 := by
            have h1 : (1 : Real) ≤ Real.ofNat (m + 1) := (Real.ofQ_le_iff _ _).mpr (by change (1 : Int) * 1 ≤ ((m + 1 : Nat) : Int) * 1; omega)
            have h2 := Real.mul_le_mul_of_nonneg_right h1 hinv_pos.1
            rw [Real.one_mul, Real.mul_inv_cancel (real_ofNat_pos (Nat.succ_pos m)).2.symm] at h2
            exact h2
          rw [Real.abs_of_nonneg hinv_pos.1]
          have hterm : C.norm (f.coeff m) * Real.inv (Real.ofNat (m + 1)) ≤ C.norm (f.coeff m) := by
            have := Real.mul_le_mul_of_nonneg_left (C.norm_nonneg (f.coeff m)) hinv_le1
            rwa [Real.mul_one] at this
          have h1 := Real.mul_le_mul_of_nonneg_right hterm (real_pow_nonneg hr (m + 1))
          have hrearr : C.norm (f.coeff m) * (r ^ m * r) = r * (C.norm (f.coeff m) * r ^ m) := by
            rw [Real.mul_comm (r ^ m) r, ← Real.mul_assoc, Real.mul_comm (C.norm _) r, Real.mul_assoc]
          change C.norm (f.coeff m) * Real.inv (Real.ofNat (m + 1)) * (r ^ m * r) ≤ r * (C.norm (f.coeff m) * r ^ m)
          rw [← hrearr]; exact h1
      exact Real.le_trans (haux n) (Real.mul_le_mul_of_nonneg_left hr (hB n))

theorem derivPow_one_integrate (f : Entire1) :
    ∀ j : Nat, ((f.integrate).derivPow 1).coeff j = f.coeff j := by
  intro j
  change C.ofNat (falling (j + 1) 1) * (f.coeff j * C.ofReal (Real.inv (Real.ofNat (j + 1)))) = f.coeff j
  have hfall : falling (j + 1) 1 = j + 1 := by simp [falling]
  rw [hfall, ← C.mul_assoc, C.mul_comm (C.ofNat (j + 1)), C.mul_assoc]
  have h1 : C.ofReal (Real.inv (Real.ofNat (j + 1))) * C.ofNat (j + 1) = 1 := by
    apply C.ext
    · change Real.inv (Real.ofNat (j + 1)) * Real.ofNat (j + 1) - 0 * 0 = 1
      rw [Real.inv_mul_cancel (real_ofNat_pos (Nat.succ_pos j)).2.symm, Real.mul_zero, Real.sub_eq_add_neg]
      have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
      rw [h0, Real.add_zero]
    · change Real.inv (Real.ofNat (j + 1)) * 0 + 0 * Real.ofNat (j + 1) = 0
      rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
  rw [C.mul_comm (C.ofNat (j + 1)), h1, C.mul_one]

theorem rsum_half_pow_le_two (N : Nat) : rsum (fun k => Real.half ^ k) N ≤ Real.ofNat 2 := by
  have heq : ∀ n, rsum (fun k => Real.half ^ k) n + Real.ofNat 2 * Real.half ^ n = Real.ofNat 2 := by
    intro n
    induction n with
    | zero => change 0 + Real.ofNat 2 * 1 = Real.ofNat 2; rw [Real.zero_add, Real.mul_one]
    | succ n ih =>
      change rsum (fun k => Real.half ^ k) n + Real.half ^ n + Real.ofNat 2 * (Real.half ^ n * Real.half) = Real.ofNat 2
      have h2h : Real.ofNat 2 * Real.half = 1 := by
        change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
        rw [← Real.ofQ_mul]
        apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
        refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
        change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
      have h1 : Real.ofNat 2 * (Real.half ^ n * Real.half) = Real.half ^ n := by
        rw [Real.mul_comm (Real.half ^ n) Real.half, ← Real.mul_assoc, h2h, Real.one_mul]
      have h2 : Real.half ^ n + Real.half ^ n = Real.ofNat 2 * Real.half ^ n := by
        have h21 : Real.ofNat 2 = 1 + 1 := real_ofNat_add 1 1
        rw [h21, Real.right_distrib, Real.one_mul]
      rw [h1, Real.add_assoc, h2, ih]
  have hnn : 0 ≤ Real.ofNat 2 * Real.half ^ N := Real.mul_nonneg (real_ofNat_nonneg 2) (Real.half_pow_nonneg N)
  have hle := Real.add_le_add_left hnn (rsum (fun k => Real.half ^ k) N)
  rw [Real.add_zero, heq N] at hle
  exact hle

noncomputable def expSeries : Entire1 where
  coeff j := C.ofReal (Real.inv (Real.ofNat (natFact j)))
  conv r hr := by
    obtain ⟨M, hM⟩ := Real.archimedean r
    let M0 := 2 * M + 1
    let c0 := Real.inv (Real.ofNat (natFact M0)) * r ^ M0
    have hc0_nn : 0 ≤ c0 := Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos M0))).1 (real_pow_nonneg hr M0)
    -- For k ≥ 0: r^(M0 + k) / (M0 + k)! ≤ c0 * half^k
    have htail : ∀ k : Nat, Real.inv (Real.ofNat (natFact (M0 + k))) * r ^ (M0 + k) ≤ c0 * Real.half ^ k := by
      intro k
      induction k with
      | zero => rw [Nat.add_zero]; change c0 ≤ c0 * 1; rw [Real.mul_one]; exact Real.le_refl _
      | succ k ihk =>
        have hfact : Real.ofNat (natFact (M0 + (k + 1))) = Real.ofNat (M0 + k + 1) * Real.ofNat (natFact (M0 + k)) := by
          have h1 : M0 + (k + 1) = (M0 + k) + 1 := by omega
          rw [h1]; exact real_ofNat_mul (M0 + k + 1) (natFact (M0 + k))
        have hinv_fact : Real.inv (Real.ofNat (natFact (M0 + (k + 1)))) =
                         Real.inv (Real.ofNat (M0 + k + 1)) * Real.inv (Real.ofNat (natFact (M0 + k))) := by
          have hp1 := real_ofNat_pos (Nat.succ_pos (M0 + k))
          have hp2 := real_ofNat_pos (natFact_pos (M0 + k))
          have hprod : Real.ofNat (natFact (M0 + (k + 1))) *
                       (Real.inv (Real.ofNat (M0 + k + 1)) * Real.inv (Real.ofNat (natFact (M0 + k)))) = 1 := by
            rw [hfact, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat (natFact (M0 + k))),
                Real.mul_comm (Real.ofNat (natFact (M0 + k))) (Real.inv (Real.ofNat (M0 + k + 1))),
                Real.mul_assoc (Real.inv (Real.ofNat (M0 + k + 1))), Real.mul_inv_cancel hp2.2.symm,
                Real.mul_one, Real.mul_inv_cancel hp1.2.symm]
          have h2 := congrArg (Real.inv (Real.ofNat (natFact (M0 + (k + 1)))) * ·) hprod
          rw [← Real.mul_assoc, Real.inv_mul_cancel (real_ofNat_pos (natFact_pos _)).2.symm, Real.one_mul, Real.mul_one] at h2
          exact h2.symm
        have hr_half : r * Real.inv (Real.ofNat (M0 + k + 1)) ≤ Real.half := by
          have h2M : Real.ofNat 2 * r ≤ Real.ofNat (M0 + k + 1) := by
            have h1 := Real.mul_le_mul_of_nonneg_left (real_ofNat_nonneg 2) hM
            rw [← real_ofNat_mul] at h1
            have h2 : Real.ofNat (2 * M) ≤ Real.ofNat (M0 + k + 1) :=
              (Real.ofQ_le_iff _ _).mpr (by change ((2 * M : Nat) : Int) * 1 ≤ ((M0 + k + 1 : Nat) : Int) * 1; omega)
            exact Real.le_trans h1 h2
          have hinvp := Real.inv_pos (real_ofNat_pos (Nat.succ_pos (M0 + k)))
          have h1 := Real.mul_le_mul_of_nonneg_right h2M hinvp.1
          rw [Real.mul_inv_cancel (real_ofNat_pos (Nat.succ_pos (M0 + k))).2.symm] at h1
          have h2 := Real.mul_le_mul_of_nonneg_left Real.half_pos.1 h1
          rw [Real.mul_one, ← Real.mul_assoc, ← Real.mul_assoc] at h2
          have hh2 : Real.half * Real.ofNat 2 = 1 := by
            rw [Real.mul_comm]
            change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
            rw [← Real.ofQ_mul]
            apply Quotient.sound; apply RegSeq.eq_of_approx; intro q
            refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg q)⟩
            change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
          rwa [hh2, Real.one_mul] at h2
        have hexp : M0 + (k + 1) = (M0 + k) + 1 := by omega
        rw [hinv_fact, hexp]
        change Real.inv (Real.ofNat (M0 + k + 1)) * Real.inv (Real.ofNat (natFact (M0 + k))) * (r ^ (M0 + k) * r) ≤
               c0 * (Real.half ^ k * Real.half)
        have hrearr : Real.inv (Real.ofNat (M0 + k + 1)) * Real.inv (Real.ofNat (natFact (M0 + k))) * (r ^ (M0 + k) * r) =
                      (Real.inv (Real.ofNat (natFact (M0 + k))) * r ^ (M0 + k)) * (r * Real.inv (Real.ofNat (M0 + k + 1))) := by
          rw [Real.mul_comm (Real.inv (Real.ofNat (M0 + k + 1))), Real.mul_assoc, Real.mul_assoc,
              Real.mul_comm (Real.inv (Real.ofNat (M0 + k + 1))) (r ^ (M0 + k) * r), Real.mul_assoc (r ^ (M0 + k)),
              ← Real.mul_assoc (Real.inv (Real.ofNat (natFact (M0 + k))))]
        rw [hrearr, ← Real.mul_assoc c0]
        exact Real.le_trans (Real.mul_le_mul_of_nonneg_right ihk (Real.mul_nonneg hr (Real.inv_pos (real_ofNat_pos (Nat.succ_pos (M0 + k)))).1))
                            (Real.mul_le_mul_of_nonneg_left (Real.mul_nonneg hc0_nn (Real.half_pow_nonneg k)) hr_half)
    refine ⟨rsum (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) M0 + c0 * Real.ofNat 2, fun N => ?_⟩
    have hnorm_eq : ∀ j, C.norm (C.ofReal (Real.inv (Real.ofNat (natFact j)))) * r ^ j =
                         Real.inv (Real.ofNat (natFact j)) * r ^ j := fun j => by
      rw [C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos j))).1]
    have hfn : (fun j => C.norm (C.ofReal (Real.inv (Real.ofNat (natFact j)))) * r ^ j) =
               (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) := funext hnorm_eq
    rw [hfn]
    cases Nat.le_total N M0 with
    | inl hle =>
      have h1 := rsum_mono (fun j => Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos j))).1 (real_pow_nonneg hr j)) hle
      have hnn := Real.mul_nonneg hc0_nn (real_ofNat_nonneg 2)
      have h2 := Real.add_le_add_left hnn (rsum (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) M0)
      rw [Real.add_zero] at h2
      exact Real.le_trans h1 h2
    | inr hge =>
      let K := N - M0
      have hN : N = M0 + K := by omega
      rw [hN]
      have hsplit : ∀ p, rsum (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) (M0 + p) =
                         rsum (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) M0 +
                         rsum (fun k => Real.inv (Real.ofNat (natFact (M0 + k))) * r ^ (M0 + k)) p := by
        intro p
        induction p with
        | zero => rw [Nat.add_zero]; exact (Real.add_zero _).symm
        | succ q ihq =>
          change rsum (fun j => Real.inv (Real.ofNat (natFact j)) * r ^ j) (M0 + q) +
                 Real.inv (Real.ofNat (natFact (M0 + q))) * r ^ (M0 + q) = _
          rw [ihq, Real.add_assoc]; rfl
      rw [hsplit K]
      apply Real.add_le_add_left
      have h1 := rsum_le_rsum htail K
      rw [rsum_mul_left] at h1
      exact Real.le_trans h1 (Real.mul_le_mul_of_nonneg_left hc0_nn (rsum_half_pow_le_two K))

noncomputable def cexp (z : C) : C := expSeries.eval z

theorem cexp_zero : cexp 0 = 1 := by
  unfold cexp
  apply C.tendsTo_unique (tendsTo_eval expSeries 0)
  intro k
  refine ⟨1, fun N hN => ?_⟩
  have hsum : ∀ m, csum (fun j => expSeries.coeff j * (0 : C) ^ j) (m + 1) = 1 := by
    intro m
    induction m with
    | zero =>
      change 0 + C.ofReal (Real.inv (Real.ofNat 1)) * 1 = 1
      rw [C.zero_add, C.mul_one]
      have h1 : Real.inv (Real.ofNat 1) = 1 := by
        have := Real.mul_inv_cancel Real.zero_ne_one.symm
        rwa [Real.one_mul] at this
      rw [h1]; rfl
    | succ m ihm =>
      change csum (fun j => expSeries.coeff j * (0 : C) ^ j) (m + 1) + expSeries.coeff (m + 1) * ((0 : C) ^ m * 0) = 1
      rw [ihm, C.mul_zero, C.mul_zero, C.add_zero]
  cases N with
  | zero => omega
  | succ m =>
    dsimp only; rw [hsum m]
    have hz : (1 : C) - 1 = 0 := C.add_neg_cancel 1
    rw [hz, C.norm_zero]; exact (Real.invNat_pos k).1

theorem derivPow_expSeries (p : Nat) : ∀ j : Nat, (expSeries.derivPow p).coeff j = expSeries.coeff j := by
  intro j
  change C.ofNat (falling (j + p) p) * C.ofReal (Real.inv (Real.ofNat (natFact (j + p)))) =
         C.ofReal (Real.inv (Real.ofNat (natFact j)))
  -- falling (j+p) p * j! = (j+p)!
  have hfall_fact : falling (j + p) p * natFact j = natFact (j + p) := by
    induction p with
    | zero => simp [falling]
    | succ p ihp =>
      have h1 : j + (p + 1) = (j + p) + 1 := by omega
      rw [h1]
      have hstep : falling (j + p + 1) (p + 1) = (j + p + 1) * falling (j + p) p := by
        -- Prove ∀ a b, falling (a+1) (b+1) = (a+1) * falling a b
        have haux : ∀ a b : Nat, falling (a + 1) (b + 1) = (a + 1) * falling a b := by
          intro a b; induction b with | zero => simp [falling] | succ b ihb =>
            change falling (a + 1) (b + 1) * (a + 1 - (b + 1)) = (a + 1) * (falling a b * (a - b))
            rw [ihb, Nat.succ_sub_succ, Nat.mul_assoc]
        exact haux (j + p) p
      rw [hstep, Nat.mul_assoc, ihp]; rfl
  apply C.ext
  · change Real.ofNat (falling (j + p) p) * Real.inv (Real.ofNat (natFact (j + p))) - 0 * 0 =
           Real.inv (Real.ofNat (natFact j))
    rw [Real.mul_zero, Real.sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
    rw [h0, Real.add_zero]
    have hmul : Real.ofNat (natFact (j + p)) * Real.inv (Real.ofNat (natFact j)) = Real.ofNat (falling (j + p) p) := by
      rw [← hfall_fact, real_ofNat_mul, Real.mul_assoc,
          Real.mul_inv_cancel (real_ofNat_pos (natFact_pos j)).2.symm, Real.mul_one]
    have h2 := congrArg (· * Real.inv (Real.ofNat (natFact (j + p)))) hmul
    rw [Real.mul_comm (Real.ofNat (natFact (j + p))), Real.mul_assoc,
        Real.mul_inv_cancel (real_ofNat_pos (natFact_pos (j + p))).2.symm, Real.mul_one] at h2
    exact h2.symm
  · change Real.ofNat (falling (j + p) p) * 0 + 0 * Real.inv (Real.ofNat (natFact (j + p))) = 0
    rw [Real.mul_zero, Real.zero_mul, Real.add_zero]

/-! ### cexp_add, cexp_ne_zero, expComp, shift, and exp_sub_one_order -/

theorem c_ofNat_add (a b : Nat) : C.ofNat (a + b) = C.ofNat a + C.ofNat b := by
  apply C.ext
  · exact real_ofNat_add a b
  · exact (Real.add_zero 0).symm

theorem c_ofNat_mul (a b : Nat) : C.ofNat (a * b) = C.ofNat a * C.ofNat b := by
  apply C.ext
  · change Real.ofNat (a * b) = Real.ofNat a * Real.ofNat b - 0 * 0
    rw [real_ofNat_mul, Real.mul_zero, Real.sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
    rw [h0, Real.add_zero]
  · change 0 = Real.ofNat a * 0 + 0 * Real.ofNat b
    rw [Real.mul_zero, Real.zero_mul, Real.add_zero]

theorem c_binom (z w : C) (n : Nat) :
    (z + w) ^ n = csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n - k)) (n + 1) := by
  induction n with
  | zero =>
    change 1 = 0 + C.ofNat 1 * 1 * 1
    rw [C.zero_add, C.mul_one, C.mul_one]; rfl
  | succ n ih =>
    change (z + w) ^ n * (z + w) = _
    rw [ih, C.left_distrib, C.mul_comm _ z, C.mul_comm _ w, ← csum_mul_left, ← csum_mul_left]
    -- Split sum of n+2 terms into k=0, 1..n, k=n+1
    have hterm_z : ∀ k, z * (C.ofNat (natChoose n k) * z ^ k * w ^ (n - k)) =
                        C.ofNat (natChoose n k) * z ^ (k + 1) * w ^ (n - k) := fun k => by
      change z * (C.ofNat (natChoose n k) * z ^ k * w ^ (n - k)) =
             C.ofNat (natChoose n k) * (z ^ k * z) * w ^ (n - k)
      rw [← C.mul_assoc, ← C.mul_assoc, C.mul_comm z (C.ofNat (natChoose n k)), C.mul_assoc (C.ofNat (natChoose n k)),
          C.mul_comm z (z ^ k)]
    have hterm_w : ∀ k, k ≤ n → w * (C.ofNat (natChoose n k) * z ^ k * w ^ (n - k)) =
                                 C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k) := fun k hk => by
      have hsub : n + 1 - k = (n - k) + 1 := by omega
      rw [hsub]
      change w * (C.ofNat (natChoose n k) * z ^ k * w ^ (n - k)) =
             C.ofNat (natChoose n k) * z ^ k * (w ^ (n - k) * w)
      rw [C.mul_comm w, C.mul_assoc]
    -- Prove by induction on M ≤ n + 1:
    have hgen : ∀ M, M ≤ n + 1 →
        csum (fun k => C.ofNat (natChoose (n + 1) k) * z ^ k * w ^ (n + 1 - k)) (M + 1) =
        csum (fun k => C.ofNat (natChoose n k) * z ^ (k + 1) * w ^ (n - k)) M +
        csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (M + 1) := by
      intro M hM
      induction M with
      | zero =>
        simp only [csum, natChoose, Nat.sub_zero, C.zero_add]
      | succ m ihm =>
        change csum (fun k => C.ofNat (natChoose (n + 1) k) * z ^ k * w ^ (n + 1 - k)) (m + 1) +
               C.ofNat (natChoose (n + 1) (m + 1)) * z ^ (m + 1) * w ^ (n + 1 - (m + 1)) =
               (csum (fun k => C.ofNat (natChoose n k) * z ^ (k + 1) * w ^ (n - k)) m +
                C.ofNat (natChoose n m) * z ^ (m + 1) * w ^ (n - m)) +
               (csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (m + 1) +
                C.ofNat (natChoose n (m + 1)) * z ^ (m + 1) * w ^ (n + 1 - (m + 1)))
        rw [ihm (by omega), Nat.succ_sub_succ]
        change _ + C.ofNat (natChoose n m + natChoose n (m + 1)) * z ^ (m + 1) * w ^ (n - m) = _
        rw [c_ofNat_add, C.right_distrib, C.right_distrib]
        -- Rearrange (A + B) + (C + D) = (A + C) + (B + D)
        let A := csum (fun k => C.ofNat (natChoose n k) * z ^ (k + 1) * w ^ (n - k)) m
        let B := csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (m + 1)
        let C1 := C.ofNat (natChoose n m) * z ^ (m + 1) * w ^ (n - m)
        let D := C.ofNat (natChoose n (m + 1)) * z ^ (m + 1) * w ^ (n - m)
        change (A + B) + (C1 + D) = (A + C1) + (B + D)
        rw [C.add_assoc A B, ← C.add_assoc B C1 D, C.add_comm B C1, C.add_assoc C1 B D, ← C.add_assoc A C1]
    have hfull := hgen (n + 1) (Nat.le_refl _)
    -- On RHS, the last term of the second sum has natChoose n (n+1) = 0!
    have hlast0 : C.ofNat (natChoose n (n + 1)) * z ^ (n + 1) * w ^ (n + 1 - (n + 1)) = 0 := by
      rw [natChoose_gt (by omega)]; change 0 * _ * _ = 0; rw [C.zero_mul, C.zero_mul]
    have hsum2 : csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (n + 2) =
                 csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (n + 1) := by
      change csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) (n + 1) +
             C.ofNat (natChoose n (n + 1)) * z ^ (n + 1) * w ^ (n + 1 - (n + 1)) = _
      rw [hlast0, C.add_zero]
    rw [hsum2] at hfull
    rw [hfull]
    congr 1
    · congr 1; funext k; exact hterm_z k
    · have hcongr : ∀ M, M ≤ n + 1 →
          csum (fun k => w * (C.ofNat (natChoose n k) * z ^ k * w ^ (n - k))) M =
          csum (fun k => C.ofNat (natChoose n k) * z ^ k * w ^ (n + 1 - k)) M := by
        intro M hM
        induction M with
        | zero => rfl
        | succ m ihm =>
          change csum _ m + w * (C.ofNat (natChoose n m) * z ^ m * w ^ (n - m)) =
                 csum _ m + C.ofNat (natChoose n m) * z ^ m * w ^ (n + 1 - m)
          rw [ihm (by omega), hterm_w m (by omega)]
      exact hcongr (n + 1) (Nat.le_refl _)

theorem cexp_add (z w : C) : cexp (z + w) = cexp z * cexp w := by
  -- Define scale series E_z(t) = exp(z*t) and E_w(t) = exp(w*t), evaluate (E_z * E_w) at t = 1!
  let Ez : Entire1 :=
    { coeff := fun j => expSeries.coeff j * z ^ j
      conv := fun r hr => by
        obtain ⟨B, hB⟩ := expSeries.conv (C.norm z * r) (Real.mul_nonneg (C.norm_nonneg z) hr)
        refine ⟨B, fun N => ?_⟩
        have heq : (fun j => C.norm (expSeries.coeff j * z ^ j) * r ^ j) =
                   (fun j => C.norm (expSeries.coeff j) * (C.norm z * r) ^ j) := by
          funext j; rw [C.norm_mul, C.norm_pow, Real.mul_assoc]
          congr 1
          clear B hB
          induction j with
          | zero => exact (Real.mul_one 1).symm
          | succ j ihj =>
            change C.norm z ^ j * C.norm z * (r ^ j * r) = (C.norm z * r) ^ j * (C.norm z * r)
            rw [← ihj, Real.mul_assoc (C.norm z ^ j), ← Real.mul_assoc (C.norm z) (r ^ j),
                Real.mul_comm (C.norm z) (r ^ j), Real.mul_assoc (r ^ j), ← Real.mul_assoc (C.norm z ^ j)]
        rw [heq]; exact hB N }
  let Ew : Entire1 :=
    { coeff := fun j => expSeries.coeff j * w ^ j
      conv := fun r hr => by
        obtain ⟨B, hB⟩ := expSeries.conv (C.norm w * r) (Real.mul_nonneg (C.norm_nonneg w) hr)
        refine ⟨B, fun N => ?_⟩
        have heq : (fun j => C.norm (expSeries.coeff j * w ^ j) * r ^ j) =
                   (fun j => C.norm (expSeries.coeff j) * (C.norm w * r) ^ j) := by
          funext j; rw [C.norm_mul, C.norm_pow, Real.mul_assoc]
          congr 1
          clear B hB
          induction j with
          | zero => exact (Real.mul_one 1).symm
          | succ j ihj =>
            change C.norm w ^ j * C.norm w * (r ^ j * r) = (C.norm w * r) ^ j * (C.norm w * r)
            rw [← ihj, Real.mul_assoc (C.norm w ^ j), ← Real.mul_assoc (C.norm w) (r ^ j),
                Real.mul_comm (C.norm w) (r ^ j), Real.mul_assoc (r ^ j), ← Real.mul_assoc (C.norm w ^ j)]
        rw [heq]; exact hB N }
  have hEz1 : Ez.eval 1 = cexp z := by
    unfold cexp eval
    have h1 : ∀ n : Nat, (1 : C) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : C) ^ n * 1 = 1; rw [ihn, C.mul_one]
    have heq : (fun N => csum (fun j => Ez.coeff j * (1 : C) ^ j) N) =
               (fun N => csum (fun j => expSeries.coeff j * z ^ j) N) := by
      funext N; congr 1; funext j; change (expSeries.coeff j * z ^ j) * (1 : C) ^ j = _; rw [h1 j, C.mul_one]
    rw [heq]
  have hEw1 : Ew.eval 1 = cexp w := by
    unfold cexp eval
    have h1 : ∀ n : Nat, (1 : C) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : C) ^ n * 1 = 1; rw [ihn, C.mul_one]
    have heq : (fun N => csum (fun j => Ew.coeff j * (1 : C) ^ j) N) =
               (fun N => csum (fun j => expSeries.coeff j * w ^ j) N) := by
      funext N; congr 1; funext j; change (expSeries.coeff j * w ^ j) * (1 : C) ^ j = _; rw [h1 j, C.mul_one]
    rw [heq]
  -- Show (Ez.mul Ew).coeff n = expSeries.coeff n * (z + w)^n!
  have hcoeff : ∀ n, (Ez.mul Ew).coeff n = expSeries.coeff n * (z + w) ^ n := fun n => by
    rw [c_binom z w n, ← csum_mul_left]
    have hcongr : ∀ M, M ≤ n + 1 →
        csum (fun j => Ez.coeff j * Ew.coeff (n - j)) M =
        csum (fun j => expSeries.coeff n * (C.ofNat (natChoose n j) * z ^ j * w ^ (n - j))) M := by
      intro M hM
      induction M with
      | zero => rfl
      | succ m ihm =>
        change csum _ m + (expSeries.coeff m * z ^ m) * (expSeries.coeff (n - m) * w ^ (n - m)) =
               csum _ m + expSeries.coeff n * (C.ofNat (natChoose n m) * z ^ m * w ^ (n - m))
        rw [ihm (by omega)]
        congr 1
        -- Key factorial identity: (1/m!) * (1/(n-m)!) = (1/n!) * choose(n, m)
        have hfact_id : natFact m * natFact (n - m) * natChoose n m = natFact n := by
          -- falling n m = m! * choose n m, and falling n m * (n - m)! = n!
          have h1 := falling_eq_fact_mul_choose n m (by omega)
          have h2 : falling n m * natFact (n - m) = natFact n := by
            have hadd : (n - m) + m = n := by omega
            have haux : ∀ a b : Nat, falling (a + b) b * natFact a = natFact (a + b) := by
              intro a b
              induction b with
              | zero => simp [falling]
              | succ b ihb =>
                have h1' : a + (b + 1) = (a + b) + 1 := by omega
                rw [h1']
                have hstep : falling (a + b + 1) (b + 1) = (a + b + 1) * falling (a + b) b := by
                  have hst : ∀ x y : Nat, falling (x + 1) (y + 1) = (x + 1) * falling x y := by
                    intro x y; induction y with | zero => simp [falling] | succ y ihy =>
                      change falling (x + 1) (y + 1) * (x + 1 - (y + 1)) = (x + 1) * (falling x y * (x - y))
                      rw [ihy, Nat.succ_sub_succ, Nat.mul_assoc]
                  exact hst (a + b) b
                rw [hstep, Nat.mul_assoc, ihb]; rfl
            have := haux (n - m) m
            rwa [hadd] at this
          rw [h1] at h2
          have : natFact m * natFact (n - m) * natChoose n m = natFact m * natChoose n m * natFact (n - m) := by grind
          rw [this, h2]
        have hc_inv : expSeries.coeff m * expSeries.coeff (n - m) = expSeries.coeff n * C.ofNat (natChoose n m) := by
          apply C.ext
          · change Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m))) - 0 * 0 =
                   Real.inv (Real.ofNat (natFact n)) * Real.ofNat (natChoose n m) - 0 * 0
            rw [Real.mul_zero, Real.sub_eq_add_neg, Real.sub_eq_add_neg]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero, Real.add_zero]
            have hp_n := real_ofNat_pos (natFact_pos n)
            have hp_m := real_ofNat_pos (natFact_pos m)
            have hp_nm := real_ofNat_pos (natFact_pos (n - m))
            have hcast : Real.ofNat (natFact m) * Real.ofNat (natFact (n - m)) * Real.ofNat (natChoose n m) = Real.ofNat (natFact n) := by
              rw [← real_ofNat_mul, ← real_ofNat_mul, hfact_id]
            -- Multiply hcast by inv(n!) * inv(m!) * inv((n-m)!)
            have h1 := congrArg (fun x => x * (Real.inv (Real.ofNat (natFact n)) * (Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m)))))) hcast
            have hL : Real.ofNat (natFact m) * Real.ofNat (natFact (n - m)) * Real.ofNat (natChoose n m) *
                      (Real.inv (Real.ofNat (natFact n)) * (Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m))))) =
                      Real.inv (Real.ofNat (natFact n)) * Real.ofNat (natChoose n m) := by
              -- Cancel m! and (n-m)!
              have hcancel1 : Real.ofNat (natFact m) * Real.ofNat (natFact (n - m)) *
                              (Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m)))) = 1 := by
                rw [Real.mul_assoc (Real.ofNat (natFact m)), ← Real.mul_assoc (Real.ofNat (natFact (n - m))),
                    Real.mul_comm (Real.ofNat (natFact (n - m))) (Real.inv (Real.ofNat (natFact m))),
                    Real.mul_assoc (Real.inv (Real.ofNat (natFact m))), Real.mul_inv_cancel hp_nm.2.symm, Real.mul_one,
                    Real.mul_inv_cancel hp_m.2.symm]
              rw [Real.mul_comm (Real.inv (Real.ofNat (natFact n))),
                  ← Real.mul_assoc (Real.ofNat (natFact m) * Real.ofNat (natFact (n - m)) * Real.ofNat (natChoose n m)),
                  Real.mul_assoc (Real.ofNat (natFact m) * Real.ofNat (natFact (n - m))),
                  Real.mul_comm (Real.ofNat (natChoose n m)),
                  ← Real.mul_assoc (Real.ofNat (natFact m) * Real.ofNat (natFact (n - m))),
                  hcancel1, Real.one_mul, Real.mul_comm]
            have hR : Real.ofNat (natFact n) *
                      (Real.inv (Real.ofNat (natFact n)) * (Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m))))) =
                      Real.inv (Real.ofNat (natFact m)) * Real.inv (Real.ofNat (natFact (n - m))) := by
              rw [← Real.mul_assoc, Real.mul_inv_cancel hp_n.2.symm, Real.one_mul]
            rw [hL, hR] at h1; exact h1.symm
          · change Real.inv (Real.ofNat (natFact m)) * 0 + 0 * Real.inv (Real.ofNat (natFact (n - m))) =
                   Real.inv (Real.ofNat (natFact n)) * 0 + 0 * Real.ofNat (natChoose n m)
            rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.mul_zero, Real.zero_mul, Real.add_zero]
        rw [← C.mul_assoc (expSeries.coeff n), ← C.mul_assoc (expSeries.coeff n), ← hc_inv]
        rw [C.mul_assoc (expSeries.coeff m), ← C.mul_assoc (z ^ m), C.mul_comm (z ^ m) (expSeries.coeff (n - m)),
            C.mul_assoc (expSeries.coeff (n - m)), ← C.mul_assoc (expSeries.coeff m), ← C.mul_assoc]
    exact hcongr (n + 1) (Nat.le_refl _)
  have heval := eval_mul Ez Ew 1
  rw [hEz1, hEw1] at heval
  rw [← heval]
  unfold cexp eval
  have h1 : ∀ n : Nat, (1 : C) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : C) ^ n * 1 = 1; rw [ihn, C.mul_one]
  have heq : (fun N => csum (fun j => expSeries.coeff j * (z + w) ^ j) N) =
             (fun N => csum (fun j => (Ez.mul Ew).coeff j * (1 : C) ^ j) N) := by
    funext N; congr 1; funext j; rw [hcoeff j, h1 j, C.mul_one]
  rw [heq]

theorem cexp_ne_zero (z : C) : cexp z ≠ 0 := by
  intro hz
  have h1 : cexp z * cexp (-z) = 1 := by rw [← cexp_add, C.add_neg_cancel, cexp_zero]
  rw [hz, C.zero_mul] at h1
  have hre : (0 : Real) = 1 := congrArg C.re h1
  exact Real.zero_ne_one hre

theorem cexp_norm_pos (z : C) : 0 < C.norm (cexp z) :=
  ⟨C.norm_nonneg _, fun h => cexp_ne_zero z (C.norm_eq_zero.mp h.symm)⟩

/-! ### Exponential Composition expComp and Vanishing Order -/

theorem majorant_mul_le (f g : Entire1) {r : Real} (hr : 0 ≤ r) :
    (f.mul g).majorant r ≤ f.majorant r * g.majorant r := by
  have ht1 := tendsTo_majorant (f.mul g) hr
  have ht2 := Real.tendsTo_mul (tendsTo_majorant f hr) (tendsTo_majorant g hr)
  apply Real.tendsTo_le ht1 ht2
  intro N
  have hterm : ∀ n, C.norm ((f.mul g).coeff n) * r ^ n ≤
                    rsum (fun j => (C.norm (f.coeff j) * r ^ j) * (C.norm (g.coeff (n - j)) * r ^ (n - j))) (n + 1) := fun n => by
    have h1 := norm_csum_le (fun j => f.coeff j * g.coeff (n - j)) (n + 1)
    have h2 := Real.mul_le_mul_of_nonneg_right h1 (real_pow_nonneg hr n)
    rw [← rsum_mul_right] at h2
    apply Real.le_trans h2
    have hcongr : ∀ M, M ≤ n + 1 →
        rsum (fun j => C.norm (f.coeff j * g.coeff (n - j)) * r ^ n) M ≤
        rsum (fun j => (C.norm (f.coeff j) * r ^ j) * (C.norm (g.coeff (n - j)) * r ^ (n - j))) M := by
      intro M hM
      induction M with
      | zero => exact Real.le_refl 0
      | succ m ihm =>
        apply Real.add_le_add (ihm (by omega))
        dsimp only; rw [C.norm_mul]
        have hpow : r ^ n = r ^ m * r ^ (n - m) := by
          have hadd : m + (n - m) = n := by omega
          have hpa : ∀ a b : Nat, r ^ (a + b) = r ^ a * r ^ b := by
            intro a b; induction b with | zero => exact (Real.mul_one _).symm | succ b ihb =>
              change r ^ (a + b) * r = r ^ a * (r ^ b * r); rw [ihb, Real.mul_assoc]
          rw [← hpa m (n - m), hadd]
        rw [hpow]
        have heq : C.norm (f.coeff m) * C.norm (g.coeff (n - m)) * (r ^ m * r ^ (n - m)) =
                   (C.norm (f.coeff m) * r ^ m) * (C.norm (g.coeff (n - m)) * r ^ (n - m)) := by
          rw [Real.mul_assoc, Real.mul_assoc, ← Real.mul_assoc (C.norm (g.coeff (n - m))),
              Real.mul_comm (C.norm (g.coeff (n - m))) (r ^ m), Real.mul_assoc (r ^ m)]
        rw [heq]; exact Real.le_refl _
    exact hcongr (n + 1) (Nat.le_refl _)
  exact Real.le_trans (rsum_le_rsum hterm N)
    (rsum_cauchy_prod_le
      (fun j => Real.mul_nonneg (C.norm_nonneg (f.coeff j)) (real_pow_nonneg hr j))
      (fun j => Real.mul_nonneg (C.norm_nonneg (g.coeff j)) (real_pow_nonneg hr j)) N)

theorem majorant_pow_le (f : Entire1) {r : Real} (hr : 0 ≤ r) (m : Nat) :
    (f.pow m).majorant r ≤ (f.majorant r) ^ m := by
  induction m with
  | zero =>
    change (const 1).majorant r ≤ 1
    apply Real.tendsTo_le (tendsTo_majorant (const 1) hr) (Real.tendsTo_const 1)
    intro N
    cases N with
    | zero => exact Real.zero_lt_one.1
    | succ n =>
      have h1 : ∀ k, rsum (fun j => C.norm ((const 1).coeff j) * r ^ j) (k + 1) = 1 := by
        intro k; induction k with
        | zero => change 0 + C.norm 1 * 1 = 1; rw [Real.zero_add, C.norm_one, Real.mul_one]
        | succ k ihk =>
          change rsum (fun j => C.norm ((const 1).coeff j) * r ^ j) (k + 1) + C.norm 0 * r ^ (k + 1) = 1
          rw [ihk, C.norm_zero, Real.zero_mul, Real.add_zero]
      rw [h1 n]; exact Real.le_refl 1
  | succ m ih =>
    change (mul (f.pow m) f).majorant r ≤ (f.majorant r) ^ m * f.majorant r
    exact Real.le_trans (majorant_mul_le (f.pow m) f hr)
      (Real.mul_le_mul_of_nonneg_right ih (majorant_nonneg f hr))

theorem rsum_swap (a : Nat → Nat → Real) (M N : Nat) :
    rsum (fun n => rsum (fun m => a n m) M) N = rsum (fun m => rsum (fun n => a n m) N) M := by
  induction N with
  | zero =>
    induction M with
    | zero => rfl
    | succ m ihm => change 0 = rsum (fun m => rsum (fun n => a n m) 0) m + 0; rw [← ihm, Real.add_zero]; rfl
  | succ n ihn =>
    change rsum (fun i => rsum (fun m => a i m) M) n + rsum (fun m => a n m) M =
           rsum (fun m => rsum (fun i => a i m) n + a n m) M
    rw [ihn, rsum_add]

theorem csum_swap (a : Nat → Nat → C) (M N : Nat) :
    csum (fun n => csum (fun m => a n m) M) N = csum (fun m => csum (fun n => a n m) N) M := by
  induction N with
  | zero =>
    induction M with
    | zero => rfl
    | succ m ihm => change 0 = csum (fun m => csum (fun n => a n m) 0) m + 0; rw [← ihm, C.add_zero]; rfl
  | succ n ihn =>
    change csum (fun i => csum (fun m => a i m) M) n + csum (fun m => a n m) M =
           csum (fun m => csum (fun i => a i m) n + a n m) M
    rw [ihn, csum_add]

noncomputable def expComp0 (f : Entire1) : Entire1 where
  coeff n := csum (fun m => (f.pow m).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)
  conv r hr := by
    let R := f.majorant r
    have hR : 0 ≤ R := majorant_nonneg f hr
    obtain ⟨B, hB⟩ := expSeries.conv R hR
    refine ⟨B, fun N => ?_⟩
    -- For each n < N, sum over m ≤ n is ≤ sum over m < N of |(f^m)_n| * r^n / m!
    have h1 : rsum (fun n => C.norm (csum (fun m => (f.pow m).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)) * r ^ n) N ≤
              rsum (fun n => rsum (fun m => Real.inv (Real.ofNat (natFact m)) * (C.norm ((f.pow m).coeff n) * r ^ n)) N) N := by
      have hcongr : ∀ K, K ≤ N →
          rsum (fun n => C.norm (csum (fun m => (f.pow m).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)) * r ^ n) K ≤
          rsum (fun n => rsum (fun m => Real.inv (Real.ofNat (natFact m)) * (C.norm ((f.pow m).coeff n) * r ^ n)) N) K := by
        intro K hK
        induction K with
        | zero => exact Real.le_refl 0
        | succ k ihk =>
          apply Real.add_le_add (ihk (by omega))
          dsimp only
          have hn1 := Real.mul_le_mul_of_nonneg_right
            (norm_csum_le (fun m => (f.pow m).coeff k * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (k + 1))
            (real_pow_nonneg hr k)
          rw [← rsum_mul_right] at hn1
          have hterm : ∀ m, C.norm ((f.pow m).coeff k * C.ofReal (Real.inv (Real.ofNat (natFact m)))) * r ^ k =
                            Real.inv (Real.ofNat (natFact m)) * (C.norm ((f.pow m).coeff k) * r ^ k) := fun m => by
            rw [C.norm_mul, C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos m))).1]
            rw [Real.mul_comm (C.norm _), Real.mul_assoc]
          have hfn : (fun m => C.norm ((f.pow m).coeff k * C.ofReal (Real.inv (Real.ofNat (natFact m)))) * r ^ k) =
                     (fun m => Real.inv (Real.ofNat (natFact m)) * (C.norm ((f.pow m).coeff k) * r ^ k)) := funext hterm
          rw [hfn] at hn1
          exact Real.le_trans hn1 (rsum_mono (fun m => Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos m))).1
            (Real.mul_nonneg (C.norm_nonneg _) (real_pow_nonneg hr k))) (by omega))
      exact hcongr N (Nat.le_refl N)
    rw [rsum_swap] at h1
    have h2 : rsum (fun m => rsum (fun n => Real.inv (Real.ofNat (natFact m)) * (C.norm ((f.pow m).coeff n) * r ^ n)) N) N ≤
              rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) N := by
      apply rsum_le_rsum; intro m
      rw [rsum_mul_left]
      change Real.inv (Real.ofNat (natFact m)) * rsum (fun n => C.norm ((f.pow m).coeff n) * r ^ n) N ≤
             C.norm (C.ofReal (Real.inv (Real.ofNat (natFact m)))) * R ^ m
      rw [C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos m))).1]
      exact Real.mul_le_mul_of_nonneg_left (Real.inv_pos (real_ofNat_pos (natFact_pos m))).1
        (Real.le_trans (rsum_le_majorant (f.pow m) hr N) (majorant_pow_le f hr m))
    exact Real.le_trans h1 (Real.le_trans h2 (hB N))

theorem eval_expComp0 (f : Entire1) (hf0 : f.coeff 0 = 0) (z : C) :
    (expComp0 f).eval z = cexp (f.eval z) := by
  -- For n < m, (f^m).coeff n = 0 (since f.coeff 0 = 0, i.e. vanish order d = 1!)
  have hvan : ∀ m n, n < m → (f.pow m).coeff n = 0 := fun m n hnm => by
    have h1 : ∀ j, j < 1 → f.coeff j = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      rw [hj0]; exact hf0
    exact pow_vanish_order f (d := 1) h1 m n (by omega)
  -- Therefore for N ≥ 1, csum_{n<N} (expComp0 f).coeff n * z^n = csum_{m<N} (1/m!) * csum_{n<N} (f^m).coeff n * z^n!
  have hswap : ∀ N, csum (fun n => (expComp0 f).coeff n * z ^ n) N =
                    csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) N := by
    intro N
    have hinner : ∀ n, n < N →
        (expComp0 f).coeff n * z ^ n =
        csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * ((f.pow m).coeff n * z ^ n)) N := fun n hn => by
      change csum (fun m => (f.pow m).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1) * z ^ n = _
      rw [C.mul_comm, ← csum_mul_left]
      have hpad : ∀ K, n + 1 ≤ K →
          csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * ((f.pow m).coeff n * z ^ n)) K =
          csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * ((f.pow m).coeff n * z ^ n)) (n + 1) := by
        intro K hK
        induction hK with
        | refl => rfl
        | @step k hk ihk =>
          change csum _ k + C.ofReal (Real.inv (Real.ofNat (natFact k))) * ((f.pow k).coeff n * z ^ n) = _
          have hnk : n < k := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hk
          rw [ihk, hvan k n hnk, C.zero_mul, C.mul_zero, C.add_zero]
      rw [hpad N (by omega)]
      congr 1; funext m
      rw [C.mul_comm (z ^ n), C.mul_assoc, C.mul_comm (C.ofReal _), ← C.mul_assoc, C.mul_comm (C.ofReal _)]
    have hcongr : ∀ K, K ≤ N →
        csum (fun n => (expComp0 f).coeff n * z ^ n) K =
        csum (fun n => csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * ((f.pow m).coeff n * z ^ n)) N) K := by
      intro K hK
      induction K with
      | zero => rfl
      | succ k ihk =>
        change csum _ k + (expComp0 f).coeff k * z ^ k = csum _ k + _
        rw [ihk (by omega), hinner k (by omega)]
    rw [hcongr N (Nat.le_refl N), csum_swap]
    congr 1; funext m
    exact csum_mul_left (C.ofReal (Real.inv (Real.ofNat (natFact m)))) (fun n => (f.pow m).coeff n * z ^ n) N
  -- Now prove C.norm ((expComp0 f).eval z - cexp (f.eval z)) ≤ 0 using ε/3 argument with cutoff M!
  have hnorm0 : C.norm ((expComp0 f).eval z - cexp (f.eval z)) ≤ 0 := by
    apply Real.le_of_forall_invNat
    intro k
    rw [Real.zero_add]
    let R := f.majorant (C.norm z)
    have hR : 0 ≤ R := majorant_nonneg f (C.norm_nonneg z)
    have hM_exp := tendsTo_majorant expSeries hR
    -- Pick M so tail of expSeries.majorant R is ≤ 1/(4*(k+1))
    obtain ⟨M0, hM0⟩ := hM_exp (4 * (k + 1) - 1)
    let M := M0 + 1
    -- For each m < M, csum (n => (f^m)_n * z^n) N → (f.eval z)^m
    -- So the finite sum over m < M converges to csum (m => (1/m!) * (f.eval z)^m) M!
    have hfin_tends : C.tendsTo
        (fun N => csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) M)
        (csum (fun m => expSeries.coeff m * (f.eval z) ^ m) M) := by
      induction M with
      | zero =>
        intro eps; refine ⟨0, fun _ _ => ?_⟩
        change C.norm ((0 : C) - 0) ≤ Real.ofQ (Q.invNat eps)
        have hz : (0 : C) - 0 = 0 := C.add_neg_cancel 0
        rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
      | succ m ihm =>
        have hterm_tends : C.tendsTo
            (fun N => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N)
            (expSeries.coeff m * (f.eval z) ^ m) := by
          have h1 := c_tendsTo_mul
            (show C.tendsTo (fun _ => C.ofReal (Real.inv (Real.ofNat (natFact m)))) (expSeries.coeff m) from
              fun eps => ⟨0, fun _ _ => by have hz : expSeries.coeff m - expSeries.coeff m = 0 := C.add_neg_cancel _; change C.norm (expSeries.coeff m - expSeries.coeff m) ≤ _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
            (tendsTo_eval (f.pow m) z)
          rwa [eval_pow] at h1
        exact C.tendsTo_add ihm hterm_tends
    obtain ⟨N1, hN1⟩ := tendsTo_eval (expComp0 f) z (4 * (k + 1) - 1)
    obtain ⟨N2, hN2⟩ := hfin_tends (4 * (k + 1) - 1)
    let N := max M (max N1 N2)
    have hNM : M ≤ N := Nat.le_max_left _ _
    -- Triangle inequality: |E(z) - exp(f(z))| ≤ |E(z) - S_N| + |S_N - S_{M,N}| + |S_{M,N} - P_M| + |P_M - exp(f(z))|
    let SN := csum (fun n => (expComp0 f).coeff n * z ^ n) N
    let SMN := csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) M
    let PM := csum (fun m => expSeries.coeff m * (f.eval z) ^ m) M
    have htri : C.norm ((expComp0 f).eval z - cexp (f.eval z)) ≤
                (C.norm ((expComp0 f).eval z - SN) + C.norm (SN - SMN)) +
                (C.norm (SMN - PM) + C.norm (PM - cexp (f.eval z))) := by
      have t1 := C.norm_sub_triangle ((expComp0 f).eval z) SMN (cexp (f.eval z))
      have t2 := C.norm_sub_triangle ((expComp0 f).eval z) SN SMN
      have t3 := C.norm_sub_triangle SMN PM (cexp (f.eval z))
      exact Real.le_trans t1 (Real.add_le_add t2 t3)
    have hb1 : C.norm ((expComp0 f).eval z - SN) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      rw [C.norm_sub_comm]; exact hN1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hb3 : C.norm (SMN - PM) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) :=
      hN2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    -- Tail bound: for m ≥ M, |(1/m!) * csum_n (f^m)_n z^n| ≤ (1/m!) * R^m, so |SN - SMN| ≤ expSeries.majorant R - rsum ... M ≤ 1/(4(k+1))
    have htail_M : expSeries.majorant R - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M ≤
                   Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      have h := hM0 M (by omega)
      have hnn : 0 ≤ expSeries.majorant R - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M :=
        Real.sub_nonneg.mpr (rsum_le_majorant expSeries hR M)
      rw [Real.abs_sub_comm, Real.abs_of_nonneg hnn] at h
      exact h
    have hb2 : C.norm (SN - SMN) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      have hSN_eq : SN = csum (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) N := hswap N
      rw [hSN_eq]
      have h1 := norm_csum_sub_le (fun m => C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) hNM
      -- Each term for m in [M, N) has norm ≤ C.norm (expSeries.coeff m) * R^m
      have hdiff_le : ∀ (u v : Nat → Real), (∀ m, u m ≤ v m) → ∀ a b, a ≤ b → rsum u b - rsum u a ≤ rsum v b - rsum v a := by
        intro u v huv a b hab
        induction hab with
        | refl => rw [Real.sub_eq_add_neg, Real.add_neg_cancel, Real.sub_eq_add_neg, Real.add_neg_cancel]; exact Real.le_refl 0
        | @step q hq ihq =>
          have hlu : rsum u (q + 1) - rsum u a = (rsum u q - rsum u a) + u q := by
            change (rsum u q + u q) + -(rsum u a) = (rsum u q + -(rsum u a)) + u q
            rw [Real.add_assoc, Real.add_comm (u q), ← Real.add_assoc]
          have hlv : rsum v (q + 1) - rsum v a = (rsum v q - rsum v a) + v q := by
            change (rsum v q + v q) + -(rsum v a) = (rsum v q + -(rsum v a)) + v q
            rw [Real.add_assoc, Real.add_comm (v q), ← Real.add_assoc]
          rw [hlu, hlv]; exact Real.add_le_add ihq (huv q)
      have hterm_le : ∀ m, C.norm (C.ofReal (Real.inv (Real.ofNat (natFact m))) * csum (fun n => (f.pow m).coeff n * z ^ n) N) ≤
                           C.norm (expSeries.coeff m) * R ^ m := fun m => by
        rw [C.norm_mul]
        apply Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _)
        have hcs := norm_csum_le (fun n => (f.pow m).coeff n * z ^ n) N
        have heq : (fun n => C.norm ((f.pow m).coeff n * z ^ n)) = (fun n => C.norm ((f.pow m).coeff n) * C.norm z ^ n) := by
          funext n; rw [C.norm_mul, C.norm_pow]
        rw [heq] at hcs
        exact Real.le_trans hcs (Real.le_trans (rsum_le_majorant (f.pow m) (C.norm_nonneg z) N) (majorant_pow_le f (C.norm_nonneg z) m))
      have h2 := hdiff_le _ _ hterm_le M N hNM
      have h3 : rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) N - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M ≤
                expSeries.majorant R - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M :=
        Real.add_le_add_right (rsum_le_majorant expSeries hR N) _
      exact Real.le_trans h1 (Real.le_trans h2 (Real.le_trans h3 htail_M))
    have hb4 : C.norm (PM - cexp (f.eval z)) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      have hts := tendsTo_eval expSeries (f.eval z)
      have hnorm_tends : Real.tendsTo (fun L => C.norm (PM - csum (fun m => expSeries.coeff m * (f.eval z) ^ m) (M + L)))
                                      (C.norm (PM - cexp (f.eval z))) := by
        have hshift : C.tendsTo (fun L => PM - csum (fun m => expSeries.coeff m * (f.eval z) ^ m) (M + L)) (PM - cexp (f.eval z)) := by
          have htneg : C.tendsTo (fun L => -(csum (fun m => expSeries.coeff m * (f.eval z) ^ m) (M + L))) (-(cexp (f.eval z))) := by
            intro eps; obtain ⟨L0, hL0⟩ := hts eps
            refine ⟨L0, fun L hL => ?_⟩
            have heq : -(csum (fun m => expSeries.coeff m * (f.eval z) ^ m) (M + L)) - -(cexp (f.eval z)) =
                       -(csum (fun m => expSeries.coeff m * (f.eval z) ^ m) (M + L) - cexp (f.eval z)) := by
              apply C.ext <;> (change -_ + -(-_) = -(_ + -_); rw [Real.neg_neg, C.neg_add_real, Real.neg_neg])
            rw [heq, C.norm_neg]; exact hL0 (M + L) (by omega)
          exact C.tendsTo_add (fun eps => ⟨0, fun _ _ => by have hz : PM - PM = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩) htneg
        exact C.tendsTo_norm hshift
      apply Real.tendsTo_le hnorm_tends (Real.tendsTo_const _)
      intro L
      rw [C.norm_sub_comm]
      have h1 := norm_csum_sub_le (fun m => expSeries.coeff m * (f.eval z) ^ m) (show M ≤ M + L by omega)
      have hdiff_le : ∀ (u v : Nat → Real), (∀ m, u m ≤ v m) → ∀ a b, a ≤ b → rsum u b - rsum u a ≤ rsum v b - rsum v a := by
        intro u v huv a b hab
        induction hab with
        | refl => rw [Real.sub_eq_add_neg, Real.add_neg_cancel, Real.sub_eq_add_neg, Real.add_neg_cancel]; exact Real.le_refl 0
        | @step q hq ihq =>
          have hlu : rsum u (q + 1) - rsum u a = (rsum u q - rsum u a) + u q := by
            change (rsum u q + u q) + -(rsum u a) = (rsum u q + -(rsum u a)) + u q
            rw [Real.add_assoc, Real.add_comm (u q), ← Real.add_assoc]
          have hlv : rsum v (q + 1) - rsum v a = (rsum v q - rsum v a) + v q := by
            change (rsum v q + v q) + -(rsum v a) = (rsum v q + -(rsum v a)) + v q
            rw [Real.add_assoc, Real.add_comm (v q), ← Real.add_assoc]
          rw [hlu, hlv]; exact Real.add_le_add ihq (huv q)
      have hterm_le : ∀ m, C.norm (expSeries.coeff m * (f.eval z) ^ m) ≤ C.norm (expSeries.coeff m) * R ^ m := fun m => by
        rw [C.norm_mul, C.norm_pow]
        exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) (real_pow_mono (C.norm_nonneg _) (norm_eval_le_majorant f z) m)
      have h2 := hdiff_le _ _ hterm_le M (M + L) (by omega)
      have h3 : rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) (M + L) - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M ≤
                expSeries.majorant R - rsum (fun m => C.norm (expSeries.coeff m) * R ^ m) M :=
        Real.add_le_add_right (rsum_le_majorant expSeries hR (M + L)) _
      exact Real.le_trans h1 (Real.le_trans h2 (Real.le_trans h3 htail_M))
    have h4inv : (Real.ofQ (Q.invNat (4 * (k + 1) - 1)) + Real.ofQ (Q.invNat (4 * (k + 1) - 1))) +
                 (Real.ofQ (Q.invNat (4 * (k + 1) - 1)) + Real.ofQ (Q.invNat (4 * (k + 1) - 1))) ≤
                 Real.ofQ (Q.invNat k) := by
      rw [← Real.ofQ_add, ← Real.ofQ_add, Real.ofQ_le_iff]
      have hsub : 4 * (k + 1) - 1 + 1 = 4 * (k + 1) := Nat.sub_add_cancel (by omega)
      let r := 4 * (k + 1) - 1 + 1
      change (((1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int) +
               (1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int)) * ((k + 1 : Nat) : Int)) ≤
             1 * (((r * r) * (r * r) : Nat) : Int)
      have hr : r = 4 * (k + 1) := hsub
      rw [hr]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Real.le_trans htri (Real.le_trans (Real.add_le_add (Real.add_le_add hb1 hb2) (Real.add_le_add hb3 hb4)) h4inv)
  have hz := C.norm_eq_zero.mp (Real.le_antisymm hnorm0 (C.norm_nonneg _))
  have := congrArg (· + cexp (f.eval z)) hz
  rw [C.zero_add, C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero] at this
  exact this

noncomputable def expComp (f : Entire1) : Entire1 :=
  smul (cexp (f.coeff 0)) (expComp0 (f.sub (const (f.coeff 0))))

theorem eval_expComp (f : Entire1) (z : C) : (expComp f).eval z = cexp (f.eval z) := by
  unfold expComp
  rw [eval_smul]
  have hf0 : (f.sub (const (f.coeff 0))).coeff 0 = 0 := by
    change f.coeff 0 + -(f.coeff 0) = 0; exact C.add_neg_cancel _
  rw [eval_expComp0 _ hf0 z, eval_sub, eval_const, ← cexp_add]
  congr 1
  rw [C.sub_eq_add_neg, C.add_comm (f.eval z), ← C.add_assoc, C.add_neg_cancel, C.zero_add]

theorem exp_sub_one_order (f : Entire1) {d : Nat} (hd : 1 ≤ d)
    (hf : ∀ j, j < d → f.coeff j = 0) :
    (∀ j, j < d → ((expComp f).sub (const 1)).coeff j = 0) ∧
    ((expComp f).sub (const 1)).coeff d = f.coeff d := by
  have hf0 : f.coeff 0 = 0 := hf 0 (by omega)
  -- Since f.coeff 0 = 0, expComp f has the exact same coefficients as expComp0 f!
  have heq_f : ∀ z, (expComp f).eval z = (expComp0 f).eval z := fun z => by
    rw [eval_expComp, eval_expComp0 f hf0 z]
  have hcoeff_eq : ∀ j, (expComp f).coeff j = (expComp0 f).coeff j :=
    coeff_eq_of_eval_eq (expComp f) (expComp0 f) heq_f
  constructor
  · intro j hj
    change (expComp f).coeff j + -((const 1).coeff j) = 0
    rw [hcoeff_eq j]
    change csum (fun m => (f.pow m).coeff j * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (j + 1) + -((const 1).coeff j) = 0
    -- For all m ≥ 1, j < d ≤ m * d, so (f.pow m).coeff j = 0!
    have hsum_eq : csum (fun m => (f.pow m).coeff j * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (j + 1) = (const 1).coeff j := by
      have haux : ∀ K, 1 ≤ K →
          csum (fun m => (f.pow m).coeff j * C.ofReal (Real.inv (Real.ofNat (natFact m)))) K = (const 1).coeff j := by
        intro K hK
        induction hK with
        | refl =>
          change 0 + (const 1).coeff j * C.ofReal (Real.inv (Real.ofNat 1)) = (const 1).coeff j
          rw [C.zero_add]
          have h1 : Real.inv (Real.ofNat 1) = 1 := by
            have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
          rw [h1]; exact C.mul_one _
        | @step m hm ihm =>
          change csum _ m + (f.pow m).coeff j * C.ofReal (Real.inv (Real.ofNat (natFact m))) = _
          rw [ihm]
          have hjm : j < m * d := by
            have : 1 * d ≤ m * d := Nat.mul_le_mul_right d hm
            omega
          rw [pow_vanish_order f hf m j hjm, C.zero_mul, C.add_zero]
      exact haux (j + 1) (by omega)
    rw [hsum_eq, C.add_neg_cancel]
  · change (expComp f).coeff d + -((const 1).coeff d) = f.coeff d
    rw [hcoeff_eq d]
    have hc1d : (const 1).coeff d = 0 := by cases d with | zero => omega | succ _ => rfl
    rw [hc1d]
    have hneg0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
    rw [hneg0, C.add_zero]
    change csum (fun m => (f.pow m).coeff d * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (d + 1) = f.coeff d
    -- m = 0 gives 0 (since d ≥ 1), m = 1 gives f.coeff d, m ≥ 2 gives 0 (since d < 2*d ≤ m*d)!
    have haux : ∀ K, 2 ≤ K →
        csum (fun m => (f.pow m).coeff d * C.ofReal (Real.inv (Real.ofNat (natFact m)))) K = f.coeff d := by
      intro K hK
      induction hK with
      | refl =>
        change (0 + (const 1).coeff d * C.ofReal (Real.inv (Real.ofNat 1))) +
               (f.pow 1).coeff d * C.ofReal (Real.inv (Real.ofNat 1)) = f.coeff d
        rw [hc1d, C.zero_mul, C.add_zero, C.zero_add]
        have h1 : Real.inv (Real.ofNat 1) = 1 := by
          have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
        rw [h1]
        have hf1 : (f.pow 1).coeff d = f.coeff d := by
          have heq : ∀ z, (f.pow 1).eval z = f.eval z := fun z => by
            rw [eval_pow]; change (1 : C) * f.eval z = f.eval z; exact C.one_mul _
          exact coeff_eq_of_eval_eq (f.pow 1) f heq d
        rw [hf1]; exact C.mul_one _
      | @step m hm ihm =>
        change csum _ m + (f.pow m).coeff d * C.ofReal (Real.inv (Real.ofNat (natFact m))) = f.coeff d
        rw [ihm]
        have hdm : d < m * d := by
          have : 2 * d ≤ m * d := Nat.mul_le_mul_right d hm
          omega
        rw [pow_vanish_order f hf m d hdm, C.zero_mul, C.add_zero]
    exact haux (d + 1) (by omega)

/-! ### Higher Derivatives, Product Rule, Chain Rule for expComp, and Taylor Shift -/

theorem derivPow_succ (f : Entire1) (p : Nat) :
    ∀ j : Nat, ((f.derivPow 1).derivPow p).coeff j = (f.derivPow (p + 1)).coeff j := by
  intro j
  change C.ofNat (falling (j + p) p) * (C.ofNat (falling (j + p + 1) 1) * f.coeff (j + p + 1)) =
         C.ofNat (falling (j + (p + 1)) (p + 1)) * f.coeff (j + (p + 1))
  have h1 : j + (p + 1) = j + p + 1 := by omega
  rw [h1, ← C.mul_assoc, ← c_ofNat_mul]
  congr 1; congr 1
  -- falling (j+p) p * (j+p+1) = falling (j+p+1) (p+1)
  have hfall1 : falling (j + p + 1) 1 = j + p + 1 := by simp [falling]
  rw [hfall1, Nat.mul_comm]
  have haux : ∀ a b : Nat, (a + 1) * falling a b = falling (a + 1) (b + 1) := by
    intro a b
    induction b with
    | zero => simp [falling]
    | succ b ihb =>
      change (a + 1) * (falling a b * (a - b)) = falling (a + 1) (b + 1) * (a + 1 - (b + 1))
      rw [← Nat.mul_assoc, ihb, Nat.succ_sub_succ]
  exact haux (j + p) p

theorem derivPow_one_mul (f g : Entire1) :
    ∀ n : Nat, ((f.mul g).derivPow 1).coeff n = (((f.derivPow 1).mul g).add (f.mul (g.derivPow 1))).coeff n := by
  intro n
  have hfall1 : ∀ k : Nat, falling (k + 1) 1 = k + 1 := fun k => by simp [falling]
  change C.ofNat (falling (n + 1) 1) * csum (fun j => f.coeff j * g.coeff (n + 1 - j)) (n + 2) =
         csum (fun j => (C.ofNat (falling (j + 1) 1) * f.coeff (j + 1)) * g.coeff (n - j)) (n + 1) +
         csum (fun j => f.coeff j * (C.ofNat (falling (n - j + 1) 1) * g.coeff (n - j + 1))) (n + 1)
  rw [hfall1 n, ← csum_mul_left]
  -- Split (n + 1) = j + (n + 1 - j) in every term j ≤ n + 1!
  have hsplit : csum (fun j => C.ofNat (n + 1) * (f.coeff j * g.coeff (n + 1 - j))) (n + 2) =
                csum (fun j => C.ofNat j * (f.coeff j * g.coeff (n + 1 - j))) (n + 2) +
                csum (fun j => C.ofNat (n + 1 - j) * (f.coeff j * g.coeff (n + 1 - j))) (n + 2) := by
    rw [← csum_add]
    have hcongr : ∀ M, M ≤ n + 2 →
        csum (fun j => C.ofNat (n + 1) * (f.coeff j * g.coeff (n + 1 - j))) M =
        csum (fun j => C.ofNat j * (f.coeff j * g.coeff (n + 1 - j)) +
                       C.ofNat (n + 1 - j) * (f.coeff j * g.coeff (n + 1 - j))) M := by
      intro M hM
      induction M with
      | zero => rfl
      | succ m ihm =>
        change csum _ m + C.ofNat (n + 1) * (f.coeff m * g.coeff (n + 1 - m)) =
               csum _ m + (C.ofNat m * (f.coeff m * g.coeff (n + 1 - m)) +
                           C.ofNat (n + 1 - m) * (f.coeff m * g.coeff (n + 1 - m)))
        rw [ihm (by omega), ← C.right_distrib, ← c_ofNat_add]
        have hadd : m + (n + 1 - m) = n + 1 := by omega
        rw [hadd]
    exact hcongr (n + 2) (Nat.le_refl _)
  rw [hsplit]
  congr 1
  · -- First sum: j = 0 term is 0, shift j → j + 1
    have hshift : ∀ M, csum (fun j => C.ofNat j * (f.coeff j * g.coeff (n + 1 - j))) (M + 1) =
                       csum (fun j => (C.ofNat (falling (j + 1) 1) * f.coeff (j + 1)) * g.coeff (n - j)) M := by
      intro M
      induction M with
      | zero => change 0 + C.ofNat 0 * _ = 0; rw [C.zero_add]; exact C.zero_mul _
      | succ m ihm =>
        change csum _ (m + 1) + C.ofNat (m + 1) * (f.coeff (m + 1) * g.coeff (n + 1 - (m + 1))) =
               csum _ m + (C.ofNat (falling (m + 1) 1) * f.coeff (m + 1)) * g.coeff (n - m)
        rw [ihm, hfall1 m, Nat.succ_sub_succ, C.mul_assoc]
    exact hshift (n + 1)
  · -- Second sum: j = n + 1 term is 0!
    change csum (fun j => C.ofNat (n + 1 - j) * (f.coeff j * g.coeff (n + 1 - j))) (n + 1) +
           C.ofNat (n + 1 - (n + 1)) * (f.coeff (n + 1) * g.coeff (n + 1 - (n + 1))) = _
    rw [Nat.sub_self]
    change csum _ (n + 1) + 0 * _ = _
    rw [C.zero_mul, C.add_zero]
    have hcongr : ∀ M, M ≤ n + 1 →
        csum (fun j => C.ofNat (n + 1 - j) * (f.coeff j * g.coeff (n + 1 - j))) M =
        csum (fun j => f.coeff j * (C.ofNat (falling (n - j + 1) 1) * g.coeff (n - j + 1))) M := by
      intro M hM
      induction M with
      | zero => rfl
      | succ m ihm =>
        change csum _ m + C.ofNat (n + 1 - m) * (f.coeff m * g.coeff (n + 1 - m)) =
               csum _ m + f.coeff m * (C.ofNat (falling (n - m + 1) 1) * g.coeff (n - m + 1))
        rw [ihm (by omega), hfall1 (n - m)]
        have hsub : n + 1 - m = n - m + 1 := by omega
        rw [hsub, ← C.mul_assoc, C.mul_comm (C.ofNat (n - m + 1)) (f.coeff m), C.mul_assoc]
    exact hcongr (n + 1) (Nat.le_refl _)

theorem derivPow_one_pow (f : Entire1) (m : Nat) :
    ∀ n : Nat, ((f.pow (m + 1)).derivPow 1).coeff n =
               (smul (C.ofNat (m + 1)) ((f.derivPow 1).mul (f.pow m))).coeff n := by
  induction m with
  | zero =>
    intro n
    have h1 : ∀ z, (f.pow 1).eval z = f.eval z := fun z => by
      rw [eval_pow]; change (1 : C) * f.eval z = f.eval z; exact C.one_mul _
    have hc1 : ∀ j, (f.pow 1).coeff j = f.coeff j := coeff_eq_of_eval_eq _ _ h1
    have h2 : ∀ z, ((f.derivPow 1).mul (f.pow 0)).eval z = (f.derivPow 1).eval z := fun z => by
      rw [eval_mul, eval_pow]; change _ * (1 : C) = _; exact C.mul_one _
    have hc2 : ∀ j, ((f.derivPow 1).mul (f.pow 0)).coeff j = (f.derivPow 1).coeff j := coeff_eq_of_eval_eq _ _ h2
    change C.ofNat (falling (n + 1) 1) * (f.pow 1).coeff (n + 1) = C.ofNat 1 * ((f.derivPow 1).mul (f.pow 0)).coeff n
    rw [hc1 (n + 1), hc2 n]; exact (C.one_mul _).symm
  | succ m ih =>
    intro n
    change ((mul (f.pow (m + 1)) f).derivPow 1).coeff n = _
    rw [derivPow_one_mul (f.pow (m + 1)) f n]
    -- (f^{m+1})' * f + f^{m+1} * f' = (m+1) (f' * f^m) * f + f^{m+1} * f' = (m+2) * (f' * f^{m+1})!
    have hterm1 : ∀ z, (((f.pow (m + 1)).derivPow 1).mul f).eval z =
                       (smul (C.ofNat (m + 1)) ((f.derivPow 1).mul (f.pow (m + 1)))).eval z := fun z => by
      rw [eval_mul, eval_smul, eval_mul, eval_pow]
      have heq1 : ((f.pow (m + 1)).derivPow 1).eval z = (smul (C.ofNat (m + 1)) ((f.derivPow 1).mul (f.pow m))).eval z := by
        unfold eval; congr 1; funext N; congr 1; funext j; rw [ih j]
      rw [heq1, eval_smul, eval_mul, eval_pow]
      change C.ofNat (m + 1) * ((f.derivPow 1).eval z * f.eval z ^ m) * f.eval z =
             C.ofNat (m + 1) * ((f.derivPow 1).eval z * (f.eval z ^ m * f.eval z))
      rw [C.mul_assoc, C.mul_assoc]
    have hterm2 : ∀ z, ((f.pow (m + 1)).mul (f.derivPow 1)).eval z = ((f.derivPow 1).mul (f.pow (m + 1))).eval z := fun z => by
      rw [eval_mul, eval_mul, C.mul_comm]
    have hc1 := coeff_eq_of_eval_eq _ _ hterm1 n
    have hc2 := coeff_eq_of_eval_eq _ _ hterm2 n
    change (((f.pow (m + 1)).derivPow 1).mul f).coeff n + ((f.pow (m + 1)).mul (f.derivPow 1)).coeff n = _
    rw [hc1, hc2]
    change C.ofNat (m + 1) * ((f.derivPow 1).mul (f.pow (m + 1))).coeff n + ((f.derivPow 1).mul (f.pow (m + 1))).coeff n =
           C.ofNat (m + 2) * ((f.derivPow 1).mul (f.pow (m + 1))).coeff n
    rw [c_ofNat_add (m + 1) 1, C.right_distrib]; change _ = _ + 1 * _; rw [C.one_mul]

theorem derivPow_one_expComp (f : Entire1) :
    ∀ n : Nat, ((expComp f).derivPow 1).coeff n = ((f.derivPow 1).mul (expComp f)).coeff n := by
  -- Reduce to g = f - const(f.coeff 0) with g.coeff 0 = 0!
  let g := f.sub (const (f.coeff 0))
  have hg0 : g.coeff 0 = 0 := by change f.coeff 0 + -(f.coeff 0) = 0; exact C.add_neg_cancel _
  have hg_deriv : ∀ j, (g.derivPow 1).coeff j = (f.derivPow 1).coeff j := fun j => by
    change C.ofNat (falling (j + 1) 1) * (f.coeff (j + 1) + -(0 : C)) = C.ofNat (falling (j + 1) 1) * f.coeff (j + 1)
    have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
    rw [h0, C.add_zero]
  have hvan : ∀ m k, k < m → (g.pow m).coeff k = 0 := fun m k hkm => by
    have hg1 : ∀ j, j < 1 → g.coeff j = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      rw [hj0]; exact hg0
    exact pow_vanish_order g (d := 1) hg1 m k (by omega)
  have hmain0 : ∀ n, ((expComp0 g).derivPow 1).coeff n = ((g.derivPow 1).mul (expComp0 g)).coeff n := by
    intro n
    have hfall1 : falling (n + 1) 1 = n + 1 := by simp [falling]
    change C.ofNat (falling (n + 1) 1) *
           csum (fun m => (g.pow m).coeff (n + 1) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 2) =
           csum (fun j => (g.derivPow 1).coeff j * (expComp0 g).coeff (n - j)) (n + 1)
    rw [hfall1, ← csum_mul_left]
    -- On LHS, m = 0 term is (const 1).coeff (n + 1) = 0! Shift m → m + 1:
    have hlhs : csum (fun m => C.ofNat (n + 1) * ((g.pow m).coeff (n + 1) * C.ofReal (Real.inv (Real.ofNat (natFact m))))) (n + 2) =
                csum (fun m => ((g.derivPow 1).mul (g.pow m)).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1) := by
      have hshift : ∀ M, csum (fun m => C.ofNat (n + 1) * ((g.pow m).coeff (n + 1) * C.ofReal (Real.inv (Real.ofNat (natFact m))))) (M + 1) =
                         csum (fun m => ((g.derivPow 1).mul (g.pow m)).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))) M := by
        intro M
        induction M with
        | zero =>
          change 0 + C.ofNat (n + 1) * ((const 1).coeff (n + 1) * _) = 0
          change 0 + C.ofNat (n + 1) * (0 * _) = 0
          rw [C.zero_add, C.zero_mul, C.mul_zero]
        | succ m ihm =>
          change csum _ (m + 1) + C.ofNat (n + 1) * ((g.pow (m + 1)).coeff (n + 1) * C.ofReal (Real.inv (Real.ofNat (natFact (m + 1))))) =
                 csum _ m + ((g.derivPow 1).mul (g.pow m)).coeff n * C.ofReal (Real.inv (Real.ofNat (natFact m)))
          rw [ihm]
          congr 1
          have hd := derivPow_one_pow g m n
          change C.ofNat (falling (n + 1) 1) * (g.pow (m + 1)).coeff (n + 1) =
                 C.ofNat (m + 1) * ((g.derivPow 1).mul (g.pow m)).coeff n at hd
          rw [hfall1] at hd
          rw [← C.mul_assoc, hd, C.mul_assoc, C.mul_comm (C.ofNat (m + 1)), C.mul_assoc]
          -- C.ofNat (m+1) * (1 / (m+1)!) = 1 / m!
          have hfact_c : C.ofNat (m + 1) * C.ofReal (Real.inv (Real.ofNat (natFact (m + 1)))) =
                         C.ofReal (Real.inv (Real.ofNat (natFact m))) := by
            apply C.ext
            · change Real.ofNat (m + 1) * Real.inv (Real.ofNat ((m + 1) * natFact m)) - 0 * 0 = Real.inv (Real.ofNat (natFact m))
              rw [Real.mul_zero, Real.sub_eq_add_neg]
              have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
              rw [h0, Real.add_zero]
              have hprod : Real.ofNat ((m + 1) * natFact m) * Real.inv (Real.ofNat (natFact m)) = Real.ofNat (m + 1) := by
                rw [real_ofNat_mul, Real.mul_assoc, Real.mul_inv_cancel (real_ofNat_pos (natFact_pos m)).2.symm, Real.mul_one]
              have h2 := congrArg (· * Real.inv (Real.ofNat ((m + 1) * natFact m))) hprod
              have hm1_pos : (0 : Real) < Real.ofNat ((m + 1) * natFact m) := real_ofNat_pos (Nat.mul_pos (Nat.succ_pos m) (natFact_pos m))
              rw [Real.mul_comm (Real.ofNat ((m + 1) * natFact m)), Real.mul_assoc,
                  Real.mul_inv_cancel hm1_pos.2.symm, Real.mul_one] at h2
              exact h2.symm
            · change Real.ofNat (m + 1) * 0 + 0 * _ = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
          rw [C.mul_comm (C.ofReal (Real.inv (Real.ofNat (natFact (m + 1))))), hfact_c]
      exact hshift (n + 1)
    rw [hlhs]
    -- Now swap sums on both sides!
    -- LHS = ∑_{m=0}^n (∑_{j=0}^n (g')_j * (g^m)_{n-j}) * (1/m!)
    -- RHS = ∑_{j=0}^n (g')_j * (∑_{m=0}^{n-j} (g^m)_{n-j} * (1/m!))
    -- Since (g^m)_{n-j} = 0 for m > n - j, the inner sum on RHS equals ∑_{m=0}^n (g^m)_{n-j} * (1/m!)!
    have hrhs_pad : csum (fun j => (g.derivPow 1).coeff j * (expComp0 g).coeff (n - j)) (n + 1) =
                    csum (fun j => csum (fun m => ((g.derivPow 1).coeff j * (g.pow m).coeff (n - j)) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)) (n + 1) := by
      have hcongr : ∀ K, K ≤ n + 1 →
          csum (fun j => (g.derivPow 1).coeff j * (expComp0 g).coeff (n - j)) K =
          csum (fun j => csum (fun m => ((g.derivPow 1).coeff j * (g.pow m).coeff (n - j)) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)) K := by
        intro K hK
        induction K with
        | zero => rfl
        | succ k ihk =>
          change csum _ k + (g.derivPow 1).coeff k * csum (fun m => (g.pow m).coeff (n - k) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n - k + 1) =
                 csum _ k + csum (fun m => ((g.derivPow 1).coeff k * (g.pow m).coeff (n - k)) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n + 1)
          rw [ihk (by omega)]
          congr 1
          rw [← csum_mul_left]
          have hpad : ∀ P, n - k + 1 ≤ P →
              csum (fun m => ((g.derivPow 1).coeff k * (g.pow m).coeff (n - k)) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) P =
              csum (fun m => ((g.derivPow 1).coeff k * (g.pow m).coeff (n - k)) * C.ofReal (Real.inv (Real.ofNat (natFact m)))) (n - k + 1) := by
            intro P hP
            induction hP with
            | refl => rfl
            | @step m hm ihm =>
              change csum _ m + ((g.derivPow 1).coeff k * (g.pow m).coeff (n - k)) * _ = _
              have hlt : n - k < m := Nat.lt_of_lt_of_le (Nat.lt_succ_self (n - k)) hm
              rw [ihm, hvan m (n - k) hlt, C.mul_zero, C.zero_mul, C.add_zero]
          rw [hpad (n + 1) (by omega)]
          congr 1; funext m; exact (C.mul_assoc _ _ _).symm
      exact hcongr (n + 1) (Nat.le_refl _)
    rw [hrhs_pad, csum_swap]
    congr 1; funext m
    change csum (fun j => (g.derivPow 1).coeff j * (g.pow m).coeff (n - j)) (n + 1) * C.ofReal (Real.inv (Real.ofNat (natFact m))) = _
    rw [C.mul_comm, ← csum_mul_left]
    congr 1; funext j; exact C.mul_comm _ _
  intro n
  unfold expComp
  change C.ofNat (falling (n + 1) 1) * (cexp (f.coeff 0) * (expComp0 g).coeff (n + 1)) =
         csum (fun j => (f.derivPow 1).coeff j * (cexp (f.coeff 0) * (expComp0 g).coeff (n - j))) (n + 1)
  have h1 : C.ofNat (falling (n + 1) 1) * (cexp (f.coeff 0) * (expComp0 g).coeff (n + 1)) =
            cexp (f.coeff 0) * ((expComp0 g).derivPow 1).coeff n := by
    change C.ofNat (falling (n + 1) 1) * (cexp (f.coeff 0) * (expComp0 g).coeff (n + 1)) =
           cexp (f.coeff 0) * (C.ofNat (falling (n + 1) 1) * (expComp0 g).coeff (n + 1))
    rw [← C.mul_assoc, C.mul_comm (C.ofNat (falling (n + 1) 1)), C.mul_assoc]
  rw [h1, hmain0 n]
  change cexp (f.coeff 0) * csum (fun j => (g.derivPow 1).coeff j * (expComp0 g).coeff (n - j)) (n + 1) = _
  rw [← csum_mul_left]
  congr 1; funext j
  rw [hg_deriv j, ← C.mul_assoc, C.mul_comm (cexp (f.coeff 0)), C.mul_assoc]

/-! ### Taylor Shift (f.shift w).eval t = f.eval (w + t) -/

noncomputable def shift (f : Entire1) (w : C) : Entire1 where
  coeff p := (f.derivPow p).eval w * C.ofReal (Real.inv (Real.ofNat (natFact p)))
  conv r hr := by
    let R := C.norm w + r
    have hR : 0 ≤ R := by have := Real.add_le_add (C.norm_nonneg w) hr; rwa [Real.add_zero] at this
    obtain ⟨B, hB⟩ := f.conv R hR
    refine ⟨f.majorant R, fun N => ?_⟩
    -- Bound each term by limit of partial sums of choose(j+p,p) * |c_{j+p}| * |w|^j * r^p
    -- Then swap finite sums and apply binomial theorem (|w| + r)^k!
    have hterm : ∀ p, C.norm ((f.derivPow p).eval w * C.ofReal (Real.inv (Real.ofNat (natFact p)))) * r ^ p ≤
                      Real.lim (fun M => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) := by
      intro p
      rw [C.norm_mul, C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos p))).1]
      have h1 := Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_right (norm_eval_le_majorant (f.derivPow p) w)
                    (Real.inv_pos (real_ofNat_pos (natFact_pos p))).1) (real_pow_nonneg hr p)
      -- ((f.derivPow p).majorant |w|) * (1/p!) * r^p is the limit of rsum (j => choose(j+p,p)*|c_{j+p}|*|w|^j*r^p)!
      have ht_lhs := Real.tendsTo_mul (Real.tendsTo_mul (tendsTo_majorant (f.derivPow p) (C.norm_nonneg w))
                       (Real.tendsTo_const (Real.inv (Real.ofNat (natFact p)))))
                       (Real.tendsTo_const (r ^ p))
      have heq_seq : (fun M => rsum (fun j => C.norm ((f.derivPow p).coeff j) * C.norm w ^ j) M * Real.inv (Real.ofNat (natFact p)) * r ^ p) =
                     (fun M => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) := by
        funext M
        rw [← rsum_mul_right, ← rsum_mul_right]
        congr 1; funext j
        change C.norm (C.ofNat (falling (j + p) p) * f.coeff (j + p)) * C.norm w ^ j * Real.inv (Real.ofNat (natFact p)) * r ^ p = _
        rw [C.norm_mul, real_ofNat_pow, falling_eq_fact_mul_choose (j + p) p (by omega), real_ofNat_mul]
        congr 1
        have hfp := real_ofNat_pos (natFact_pos p)
        have hcancel : ∀ a b c d : Real, d ≠ 0 → d * a * b * c * Real.inv d = a * b * c := fun a b c d hd => by
          rw [Real.mul_assoc d a, Real.mul_assoc d (a * b), Real.mul_comm d (a * b * c),
              Real.mul_assoc (a * b * c), Real.mul_inv_cancel hd, Real.mul_one]
        exact hcancel (Real.ofNat (natChoose (j + p) p)) (C.norm (f.coeff (j + p))) (C.norm w ^ j) (Real.ofNat (natFact p)) hfp.2.symm
      rw [heq_seq] at ht_lhs
      have hlim_eq : Real.lim (fun M => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) =
                     (f.derivPow p).majorant (C.norm w) * Real.inv (Real.ofNat (natFact p)) * r ^ p :=
        (Real.tendsTo_unique ht_lhs (Real.tendsTo_lim (by
          apply rsum_cauchy_of_bounded
          · intro j
            exact Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (real_ofNat_nonneg _) (C.norm_nonneg _)) (real_pow_nonneg (C.norm_nonneg w) j)) (real_pow_nonneg hr p)
          · obtain ⟨Bp, hBp⟩ := (f.derivPow p).conv (C.norm w) (C.norm_nonneg w)
            refine ⟨Bp * Real.inv (Real.ofNat (natFact p)) * r ^ p, fun M => ?_⟩
            have hM := congrFun heq_seq M
            rw [← hM]
            exact Real.mul_le_mul_of_nonneg_right
              (Real.mul_le_mul_of_nonneg_right (hBp M) (Real.inv_pos (real_ofNat_pos (natFact_pos p))).1)
              (real_pow_nonneg hr p)))).symm
      rw [hlim_eq]; exact h1
    -- Now sum over p < N and pass to limit M → ∞:
    have hsum_tends : Real.tendsTo
        (fun M => rsum (fun p => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) N)
        (rsum (fun p => Real.lim (fun M => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M)) N) := by
      clear hterm
      induction N with
      | zero => exact Real.tendsTo_const 0
      | succ n ihn =>
        apply Real.tendsTo_add ihn
        apply Real.tendsTo_lim
        apply rsum_cauchy_of_bounded
        · intro j
          exact Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (real_ofNat_nonneg _) (C.norm_nonneg _)) (real_pow_nonneg (C.norm_nonneg w) j)) (real_pow_nonneg hr n)
        · obtain ⟨Bn, hBn⟩ := (f.derivPow n).conv (C.norm w) (C.norm_nonneg w)
          refine ⟨Bn * Real.inv (Real.ofNat (natFact n)) * r ^ n, fun M => ?_⟩
          have haux : rsum (fun j => Real.ofNat (natChoose (j + n) n) * C.norm (f.coeff (j + n)) * C.norm w ^ j * r ^ n) M =
                      rsum (fun j => C.norm ((f.derivPow n).coeff j) * C.norm w ^ j) M * Real.inv (Real.ofNat (natFact n)) * r ^ n := by
            rw [← rsum_mul_right, ← rsum_mul_right]
            congr 1; funext j
            change _ = C.norm (C.ofNat (falling (j + n) n) * f.coeff (j + n)) * C.norm w ^ j * Real.inv (Real.ofNat (natFact n)) * r ^ n
            rw [C.norm_mul, real_ofNat_pow, falling_eq_fact_mul_choose (j + n) n (by omega), real_ofNat_mul]
            congr 1
            have hfn := real_ofNat_pos (natFact_pos n)
            have hcancel : ∀ a b c d : Real, d ≠ 0 → d * a * b * c * Real.inv d = a * b * c := fun a b c d hd => by
              rw [Real.mul_assoc d a, Real.mul_assoc d (a * b), Real.mul_comm d (a * b * c),
                  Real.mul_assoc (a * b * c), Real.mul_inv_cancel hd, Real.mul_one]
            exact (hcancel (Real.ofNat (natChoose (j + n) n)) (C.norm (f.coeff (j + n))) (C.norm w ^ j) (Real.ofNat (natFact n)) hfn.2.symm).symm
          rw [haux]
          exact Real.mul_le_mul_of_nonneg_right
            (Real.mul_le_mul_of_nonneg_right (hBn M) (Real.inv_pos (real_ofNat_pos (natFact_pos n))).1)
            (real_pow_nonneg hr n)
    apply Real.le_trans (rsum_le_rsum hterm N)
    apply Real.tendsTo_le hsum_tends (Real.tendsTo_const (f.majorant R))
    intro M
    -- Bound ∑_{p<N} ∑_{j<M} choose(j+p,p) * |c_{j+p}| * |w|^j * r^p ≤ rsum (k => |c_k| * (|w|+r)^k) (N + M)!
    -- Because every pair (p, j) with p < N, j < M has k = j + p < N + M and appears ONCE in the binomial expansion of |c_k| * (|w|+r)^k!
    have hbinom_real : ∀ (a b : Real) (k : Nat),
        (a + b) ^ k = rsum (fun p => Real.ofNat (natChoose k p) * a ^ (k - p) * b ^ p) (k + 1) := by
      intro a b k
      have hc := c_binom (C.ofReal b) (C.ofReal a) k
      have hre := congrArg C.re hc
      have hpow_re : ∀ (x : Real) (n : Nat), C.ofReal x ^ n = C.ofReal (x ^ n) := fun x n => by
        induction n with | zero => rfl | succ n ihn =>
          change C.ofReal x ^ n * C.ofReal x = C.ofReal (x ^ n * x); rw [ihn]
          apply C.ext
          · change x ^ n * x - 0 * 0 = x ^ n * x
            rw [Real.mul_zero, Real.sub_eq_add_neg]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
          · change x ^ n * 0 + 0 * x = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
      have hadd_re : C.ofReal b + C.ofReal a = C.ofReal (a + b) := by
        apply C.ext
        · exact Real.add_comm b a
        · exact Real.add_zero 0
      rw [hadd_re, hpow_re] at hre
      have hcsum_re : ∀ (g : Nat → C) (K : Nat), (csum g K).re = rsum (fun i => (g i).re) K := fun g K => by
        induction K with | zero => rfl | succ i ihi => change (csum g i).re + (g i).re = rsum _ i + (g i).re; rw [ihi]
      rw [hcsum_re] at hre
      change (a + b) ^ k = _
      change (a + b) ^ k = _ at hre
      rw [hre]; congr 1; funext p
      rw [hpow_re b p, hpow_re a (k - p)]
      have hmul_re : ∀ x y : Real, C.ofReal x * C.ofReal y = C.ofReal (x * y) := fun x y => by
        apply C.ext
        · change x * y - 0 * 0 = x * y; rw [Real.mul_zero, Real.sub_eq_add_neg]
          have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
          rw [h0, Real.add_zero]
        · change x * 0 + 0 * y = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
      change ((C.ofReal (Real.ofNat (natChoose k p)) * C.ofReal (b ^ p)) * C.ofReal (a ^ (k - p))).re = _
      rw [hmul_re, hmul_re]
      change Real.ofNat (natChoose k p) * b ^ p * a ^ (k - p) = _
      rw [Real.mul_assoc, Real.mul_comm (b ^ p) (a ^ (k - p)), ← Real.mul_assoc]
    -- Show ∑_{p<N} ∑_{j<M} T(j+p, p) ≤ ∑_{k<N+M} ∑_{p≤k} T(k, p) = ∑_{k<N+M} |c_k| * R^k!
    let T : Nat → Nat → Real := fun k p => Real.ofNat (natChoose k p) * C.norm (f.coeff k) * C.norm w ^ (k - p) * r ^ p
    have hT_nn : ∀ k p, 0 ≤ T k p := fun k p =>
      Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (real_ofNat_nonneg _) (C.norm_nonneg _)) (real_pow_nonneg (C.norm_nonneg w) _)) (real_pow_nonneg hr p)
    have hstep1 : rsum (fun p => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) N ≤
                  rsum (fun k => rsum (fun p => T k p) (k + 1)) (N + M) := by
      -- Swap order on RHS: ∑_{k<N+M} ∑_{p<N+M} (if p ≤ k then T k p else 0) = ∑_{p<N+M} ∑_{k<N+M} (if p ≤ k then T k p else 0)
      have hpad_k : rsum (fun k => rsum (fun p => T k p) (k + 1)) (N + M) =
                    rsum (fun k => rsum (fun p => T k p) (N + M)) (N + M) := by
        have hcongr : ∀ K, K ≤ N + M → rsum (fun k => rsum (fun p => T k p) (k + 1)) K =
                                       rsum (fun k => rsum (fun p => T k p) (N + M)) K := by
          intro K hK
          induction K with
          | zero => rfl
          | succ k ihk =>
            change rsum _ k + rsum (fun p => T k p) (k + 1) = rsum _ k + rsum (fun p => T k p) (N + M)
            rw [ihk (by omega)]
            congr 1
            have hp : ∀ P, k + 1 ≤ P → rsum (fun p => T k p) P = rsum (fun p => T k p) (k + 1) := by
              intro P hP
              induction hP with
              | refl => rfl
              | @step q hq ihq =>
                change rsum _ q + T k q = _
                rw [ihq]
                have hch0 : natChoose k q = 0 := natChoose_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hq)
                unfold T; rw [hch0]
                change _ + 0 * _ * _ * _ = _
                rw [Real.zero_mul, Real.zero_mul, Real.zero_mul, Real.add_zero]
            exact (hp (N + M) (by omega)).symm
        exact hcongr (N + M) (Nat.le_refl _)
      rw [hpad_k]
      rw [rsum_swap (fun k p => T k p) (N + M) (N + M)]
      have hle_N : rsum (fun p => rsum (fun k => T k p) (N + M)) N ≤ rsum (fun p => rsum (fun k => T k p) (N + M)) (N + M) :=
        rsum_mono (fun p => rsum_nonneg (fun k => hT_nn k p) (N + M)) (by omega)
      apply Real.le_trans _ hle_N
      have hcongr2 : ∀ K, K ≤ N →
          rsum (fun p => rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) M) K ≤
          rsum (fun p => rsum (fun k => T k p) (N + M)) K := by
        intro K hK
        induction K with
        | zero => exact Real.le_refl 0
        | succ p ihp =>
          apply Real.add_le_add (ihp (by omega))
          dsimp only
          -- rsum (j => T (j+p) p) M ≤ rsum (k => T k p) (M + p) ≤ rsum (k => T k p) (N + M)
          have hsh : ∀ L, rsum (fun j => Real.ofNat (natChoose (j + p) p) * C.norm (f.coeff (j + p)) * C.norm w ^ j * r ^ p) L ≤
                          rsum (fun k => T k p) (L + p) := by
            intro L
            induction L with
            | zero => rw [Nat.zero_add]; exact rsum_nonneg (fun k => hT_nn k p) p
            | succ l ihl =>
              have hidx : l + 1 + p = (l + p) + 1 := by omega
              rw [hidx]
              change rsum _ l + Real.ofNat (natChoose (l + p) p) * C.norm (f.coeff (l + p)) * C.norm w ^ l * r ^ p ≤
                     rsum (fun k => T k p) (l + p) + T (l + p) p
              have hsub : l + p - p = l := by omega
              unfold T; rw [hsub]
              exact Real.add_le_add_right ihl _
          exact Real.le_trans (hsh M) (rsum_mono (fun k => hT_nn k p) (by omega))
      exact hcongr2 N (Nat.le_refl N)
    have hstep2 : rsum (fun k => rsum (fun p => T k p) (k + 1)) (N + M) =
                  rsum (fun k => C.norm (f.coeff k) * R ^ k) (N + M) := by
      congr 1; funext k
      rw [hbinom_real (C.norm w) r k, ← rsum_mul_left]
      congr 1; funext p
      unfold T
      rw [← Real.mul_assoc (C.norm (f.coeff k)), ← Real.mul_assoc (C.norm (f.coeff k)),
          Real.mul_comm (C.norm (f.coeff k)) (Real.ofNat (natChoose k p))]
    rw [hstep2] at hstep1
    exact Real.le_trans hstep1 (rsum_le_majorant f hR (N + M))

theorem eval_shift (f : Entire1) (w t : C) : (f.shift w).eval t = f.eval (w + t) := by
  let R := C.norm w + C.norm t
  have hR : 0 ≤ R := by have := Real.add_le_add (C.norm_nonneg w) (C.norm_nonneg t); rwa [Real.add_zero] at this
  -- Rewrite csum_{k<N} f_k (w+t)^k = csum_{p<N} (csum_{j<N-p} choose(j+p,p) f_{j+p} w^j) * t^p
  have hfinite : ∀ N : Nat,
      csum (fun k => f.coeff k * (w + t) ^ k) N =
      csum (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) N := by
    intro N
    -- Expand (w + t)^k via c_binom t w k: (t + w)^k = ∑_{p=0}^k choose(k,p) t^p w^(k-p)
    let U : Nat → Nat → C := fun k p => C.ofNat (natChoose k p) * f.coeff k * w ^ (k - p) * t ^ p
    have hstep1 : csum (fun k => f.coeff k * (w + t) ^ k) N =
                  csum (fun k => csum (fun p => U k p) N) N := by
      have hcongr : ∀ K, K ≤ N → csum (fun k => f.coeff k * (w + t) ^ k) K = csum (fun k => csum (fun p => U k p) N) K := by
        intro K hK
        induction K with
        | zero => rfl
        | succ k ihk =>
          change csum _ k + f.coeff k * (w + t) ^ k = csum _ k + csum (fun p => U k p) N
          rw [ihk (by omega)]
          congr 1
          rw [C.add_comm w t, c_binom t w k, ← csum_mul_left]
          have hpad : ∀ P, k + 1 ≤ P → csum (fun p => U k p) P = csum (fun p => U k p) (k + 1) := by
            intro P hP
            induction hP with
            | refl => rfl
            | @step q hq ihq =>
              change csum _ q + U k q = _
              rw [ihq]; unfold U
              rw [natChoose_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hq)]
              change _ + 0 * _ * _ * _ = _; rw [C.zero_mul, C.zero_mul, C.zero_mul, C.add_zero]
          rw [hpad N (by omega)]
          congr 1; funext p; unfold U
          rw [← C.mul_assoc (f.coeff k), ← C.mul_assoc (f.coeff k), C.mul_comm (f.coeff k) (C.ofNat (natChoose k p)),
              C.mul_assoc (C.ofNat (natChoose k p) * f.coeff k), C.mul_comm (t ^ p) (w ^ (k - p)), ← C.mul_assoc]
      exact hcongr N (Nat.le_refl N)
    rw [hstep1, csum_swap]
    have hcongr2 : ∀ K, K ≤ N →
        csum (fun p => csum (fun k => U k p) N) K =
        csum (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) K := by
      intro K hK
      induction K with
      | zero => rfl
      | succ p ihp =>
        change csum _ p + csum (fun k => U k p) N =
               csum _ p + csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p
        rw [ihp (by omega)]
        congr 1
        -- For k < p, U k p = 0! So csum (k => U k p) N = csum (j => U (j+p) p) (N - p)
        have hzero_p : ∀ Q, Q ≤ p → csum (fun k => U k p) Q = 0 := by
          intro Q hQ
          induction Q with
          | zero => rfl
          | succ q ihq =>
            change csum _ q + U q p = 0
            rw [ihq (by omega), C.zero_add]; unfold U
            rw [natChoose_gt (by omega)]; change 0 * _ * _ * _ = _; rw [C.zero_mul, C.zero_mul, C.zero_mul]
        have hshift_c : ∀ L, csum (fun k => U k p) (p + L) = csum (fun j => U (j + p) p) L := by
          intro L
          induction L with
          | zero => rw [Nat.add_zero]; exact hzero_p p (Nat.le_refl p)
          | succ l ihl =>
            have hidx : p + (l + 1) = (p + l) + 1 := by omega
            rw [hidx]
            change csum (fun k => U k p) (p + l) + U (p + l) p = csum (fun j => U (j + p) p) l + U (l + p) p
            rw [ihl, Nat.add_comm p l]
        have hN_eq : N = p + (N - p) := by omega
        conv => lhs; rw [hN_eq, hshift_c (N - p)]
        rw [C.mul_comm _ (t ^ p), ← csum_mul_left]
        congr 1; funext j; unfold U
        have hsub : j + p - p = j := by omega
        rw [hsub, C.mul_comm (t ^ p)]
    exact hcongr2 N (Nat.le_refl N)
  -- Show C.norm ((f.shift w).eval t - f.eval (w + t)) ≤ 0 by ε/3 argument!
  have hnorm0 : C.norm ((f.shift w).eval t - f.eval (w + t)) ≤ 0 := by
    apply Real.le_of_forall_invNat
    intro k
    rw [Real.zero_add]
    obtain ⟨M0, hM0⟩ := tendsTo_majorant f hR (4 * (k + 1) - 1)
    obtain ⟨N1, hN1⟩ := tendsTo_eval (f.shift w) t (4 * (k + 1) - 1)
    let M := max (M0 + 1) N1
    -- For each p < M, csum_{j<N-p} choose(j+p,p) f_{j+p} w^j → (f.shift w).coeff p!
    have hcoeff_tends : ∀ p : Nat,
        C.tendsTo (fun N => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) N) ((f.shift w).coeff p) := by
      intro p
      have ht := c_tendsTo_mul (tendsTo_eval (f.derivPow p) w)
        (show C.tendsTo (fun _ => C.ofReal (Real.inv (Real.ofNat (natFact p)))) (C.ofReal (Real.inv (Real.ofNat (natFact p)))) from
          fun eps => ⟨0, fun _ _ => by have hz : C.ofReal (Real.inv (Real.ofNat (natFact p))) - C.ofReal (Real.inv (Real.ofNat (natFact p))) = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
      have heq : (fun N => csum (fun j => (f.derivPow p).coeff j * w ^ j) N * C.ofReal (Real.inv (Real.ofNat (natFact p)))) =
                 (fun N => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) N) := by
        funext N
        rw [C.mul_comm, ← csum_mul_left]
        congr 1; funext j
        change C.ofReal (Real.inv (Real.ofNat (natFact p))) * ((C.ofNat (falling (j + p) p) * f.coeff (j + p)) * w ^ j) = _
        rw [falling_eq_fact_mul_choose (j + p) p (by omega), c_ofNat_mul]
        have hfp : C.ofReal (Real.inv (Real.ofNat (natFact p))) * C.ofNat (natFact p) = 1 := by
          apply C.ext
          · change Real.inv (Real.ofNat (natFact p)) * Real.ofNat (natFact p) - 0 * 0 = 1
            rw [Real.inv_mul_cancel (real_ofNat_pos (natFact_pos p)).2.symm, Real.mul_zero, Real.sub_eq_add_neg]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
          · change Real.inv (Real.ofNat (natFact p)) * 0 + 0 * Real.ofNat (natFact p) = 0
            rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
        rw [← C.mul_assoc, ← C.mul_assoc, ← C.mul_assoc, hfp, C.one_mul]
      rwa [heq] at ht
    -- Finite sum over p < M converges to csum (p => (f.shift w).coeff p * t^p) M!
    have hfin_tends : C.tendsTo
        (fun N => csum (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) M)
        (csum (fun p => (f.shift w).coeff p * t ^ p) M) := by
      have haux : ∀ P : Nat, C.tendsTo
          (fun N => csum (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) P)
          (csum (fun p => (f.shift w).coeff p * t ^ p) P) := by
        intro P
        induction P with
        | zero =>
          intro eps; refine ⟨0, fun _ _ => ?_⟩
          change C.norm ((0 : C) - 0) ≤ Real.ofQ (Q.invNat eps)
          have hz : (0 : C) - 0 = 0 := C.add_neg_cancel 0
          rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
        | succ p ihp =>
          apply C.tendsTo_add ihp
          have ht_sh : C.tendsTo (fun N => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p))
                                 ((f.shift w).coeff p) := fun eps => by
            obtain ⟨N0, hN0⟩ := hcoeff_tends p eps
            exact ⟨N0 + p, fun N hN => hN0 (N - p) (by omega)⟩
          exact c_tendsTo_mul ht_sh (fun eps => ⟨0, fun _ _ => by have hz : t ^ p - t ^ p = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
      exact haux M
    obtain ⟨N2, hN2⟩ := hfin_tends (4 * (k + 1) - 1)
    obtain ⟨N3, hN3⟩ := tendsTo_eval f (w + t) (4 * (k + 1) - 1)
    let N := max M (max N2 N3)
    let S1 := csum (fun p => (f.shift w).coeff p * t ^ p) M
    let S2 := csum (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) M
    let S3 := csum (fun k => f.coeff k * (w + t) ^ k) N
    have htri : C.norm ((f.shift w).eval t - f.eval (w + t)) ≤
                (C.norm ((f.shift w).eval t - S1) + C.norm (S1 - S2)) +
                (C.norm (S2 - S3) + C.norm (S3 - f.eval (w + t))) := by
      have t1 := C.norm_sub_triangle ((f.shift w).eval t) S2 (f.eval (w + t))
      have t2 := C.norm_sub_triangle ((f.shift w).eval t) S1 S2
      have t3 := C.norm_sub_triangle S2 S3 (f.eval (w + t))
      exact Real.le_trans t1 (Real.add_le_add t2 t3)
    have htail_M : f.majorant R - rsum (fun i => C.norm (f.coeff i) * R ^ i) M ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      have h := hM0 M (Nat.le_trans (by omega) (Nat.le_max_left _ _))
      have hnn : 0 ≤ f.majorant R - rsum (fun i => C.norm (f.coeff i) * R ^ i) M :=
        Real.sub_nonneg.mpr (rsum_le_majorant f hR M)
      rw [Real.abs_sub_comm, Real.abs_of_nonneg hnn] at h; exact h
    have hb3 : C.norm (S2 - S3) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      rw [C.norm_sub_comm]
      dsimp only [S3, S2]
      rw [hfinite N]
      have hNM : M ≤ N := Nat.le_max_left _ _
      have h1 := norm_csum_sub_le (fun p => csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) hNM
      -- Bound rsum_{p=M}^{N-1} norm(...) ≤ rsum_{i=M}^{N-1} |f_i| * R^i
      -- Since for each p ≥ M, j < N - p => i = j + p satisfies M ≤ i < N!
      let T : Nat → Nat → Real := fun i p => Real.ofNat (natChoose i p) * C.norm (f.coeff i) * C.norm w ^ (i - p) * C.norm t ^ p
      have hT_nn : ∀ i p, 0 ≤ T i p := fun i p =>
        Real.mul_nonneg (Real.mul_nonneg (Real.mul_nonneg (real_ofNat_nonneg _) (C.norm_nonneg _)) (real_pow_nonneg (C.norm_nonneg w) _)) (real_pow_nonneg (C.norm_nonneg t) p)
      have hterm_p : ∀ p, C.norm (csum (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p) * t ^ p) ≤
                          rsum (fun j => T (j + p) p) (N - p) := fun p => by
        rw [C.norm_mul, C.norm_pow]
        have hcs := Real.mul_le_mul_of_nonneg_right (norm_csum_le (fun j => C.ofNat (natChoose (j + p) p) * f.coeff (j + p) * w ^ j) (N - p)) (real_pow_nonneg (C.norm_nonneg t) p)
        rw [← rsum_mul_right] at hcs
        apply Real.le_trans hcs
        apply rsum_le_rsum; intro j
        rw [C.norm_mul, C.norm_mul, real_ofNat_pow, C.norm_pow]
        dsimp only [T]
        have hsub : j + p - p = j := by omega
        rw [hsub]; exact Real.le_refl _
      -- Sum of T(j+p, p) over M ≤ p < N, 0 ≤ j < N-p is ≤ sum over M ≤ i < N of ∑_{p≤i} T(i, p) = rsum |f_i| R^i N - rsum |f_i| R^i M!
      have hdiff_le : ∀ (u v : Nat → Real), (∀ p, u p ≤ v p) → ∀ a b, a ≤ b → rsum u b - rsum u a ≤ rsum v b - rsum v a := by
        intro u v huv a b hab
        induction hab with
        | refl => rw [Real.sub_eq_add_neg, Real.add_neg_cancel, Real.sub_eq_add_neg, Real.add_neg_cancel]; exact Real.le_refl 0
        | @step q hq ihq =>
          have hlu : rsum u (q + 1) - rsum u a = (rsum u q - rsum u a) + u q := by
            change (rsum u q + u q) + -(rsum u a) = (rsum u q + -(rsum u a)) + u q
            rw [Real.add_assoc, Real.add_comm (u q), ← Real.add_assoc]
          have hlv : rsum v (q + 1) - rsum v a = (rsum v q - rsum v a) + v q := by
            change (rsum v q + v q) + -(rsum v a) = (rsum v q + -(rsum v a)) + v q
            rw [Real.add_assoc, Real.add_comm (v q), ← Real.add_assoc]
          rw [hlu, hlv]; exact Real.add_le_add ihq (huv q)
      have h2 := hdiff_le _ _ hterm_p M N hNM
      -- Now rsum_{p=M}^{N-1} rsum_{j<N-p} T(j+p, p) ≤ rsum_{i=M}^{N-1} |f_i| * R^i
      -- Prove directly by rewriting rsum_{p=M}^{N-1} as rsum_{p<N} (if M ≤ p then ... else 0)
      -- and using the exact identity rsum_{i<N} ∑_{p<N} T_M(i,p) = rsum_{p<N} ∑_{i<N} T_M(i,p)!
      let TM : Nat → Nat → Real := fun i p => if M ≤ p then T i p else 0
      have hTM_nn : ∀ i p, 0 ≤ TM i p := fun i p => by
        dsimp only [TM]; by_cases h : M ≤ p <;> simp only [h, ite_true, ite_false]
        · exact hT_nn i p
        · exact Real.le_refl 0
      have hL_eq : rsum (fun p => rsum (fun j => T (j + p) p) (N - p)) N -
                   rsum (fun p => rsum (fun j => T (j + p) p) (N - p)) M =
                   rsum (fun p => rsum (fun i => TM i p) N) N := by
        -- For p < M, TM i p = 0; for M ≤ p < N, rsum_{i<N} T i p = rsum_{j<N-p} T (j+p) p (since T i p = 0 for i < p)!
        have hstep : ∀ K, K ≤ N →
            rsum (fun p => rsum (fun i => TM i p) N) K =
            if K ≤ M then 0 else rsum (fun p => rsum (fun j => T (j + p) p) (N - p)) K -
                                 rsum (fun p => rsum (fun j => T (j + p) p) (N - p)) M := by
          intro K hK
          induction K with
          | zero => simp [rsum]
          | succ p ihp =>
            change rsum (fun q => rsum (fun i => TM i q) N) p + rsum (fun i => TM i p) N = _
            rw [ihp (by omega)]
            by_cases hpM : p < M
            · have hle1 : p ≤ M := by omega
              have hle2 : p + 1 ≤ M := by omega
              simp only [hle1, hle2, ite_true]
              have hzero : rsum (fun i => TM i p) N = 0 := by
                have hz : ∀ L, rsum (fun i => TM i p) L = 0 := fun L => by
                  induction L with | zero => rfl | succ l ihl =>
                    change rsum _ l + TM l p = 0; rw [ihl, Real.zero_add]; unfold TM; simp [show ¬ (M ≤ p) by omega]
                exact hz N
              rw [hzero, Real.add_zero]
            · have hgeM : M ≤ p := by omega
              have hnot2 : ¬ (p + 1 ≤ M) := by omega
              simp only [hnot2, ite_false]
              -- Show rsum (i => TM i p) N = rsum (j => T (j+p) p) (N - p)
              have hrow : rsum (fun i => TM i p) N = rsum (fun j => T (j + p) p) (N - p) := by
                have heq1 : (fun i => TM i p) = (fun i => T i p) := by funext i; unfold TM; simp [hgeM]
                rw [heq1]
                have hzero_p : ∀ Q, Q ≤ p → rsum (fun i => T i p) Q = 0 := by
                  intro Q hQ; induction Q with | zero => rfl | succ q ihq =>
                    change rsum _ q + T q p = 0; rw [ihq (by omega), Real.zero_add]
                    unfold T; rw [natChoose_gt (by omega)]; change 0 * _ * _ * _ = _; rw [Real.zero_mul, Real.zero_mul, Real.zero_mul]
                have hsh : ∀ L, rsum (fun i => T i p) (p + L) = rsum (fun j => T (j + p) p) L := by
                  intro L; induction L with | zero => rw [Nat.add_zero]; exact hzero_p p (Nat.le_refl p) | succ l ihl =>
                    have hidx : p + (l + 1) = (p + l) + 1 := by omega
                    rw [hidx]; change rsum _ (p + l) + T (p + l) p = rsum _ l + T (l + p) p; rw [ihl, Nat.add_comm p l]
                have hN_eq : N = p + (N - p) := by omega
                conv => lhs; rw [hN_eq, hsh (N - p)]
              rw [hrow]
              by_cases hpeq : p = M
              · simp only [hpeq, Nat.le_refl, ite_true, Real.zero_add]
                change rsum (fun j => T (j + M) M) (N - M) =
                       (rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) M + rsum (fun j => T (j + M) M) (N - M)) -
                       rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) M
                rw [Real.sub_eq_add_neg, Real.add_comm (rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) M),
                    Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
              · have hnot1 : ¬ (p ≤ M) := by omega
                simp only [hnot1, ite_false]
                change (rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) p - rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) M) +
                       rsum (fun j => T (j + p) p) (N - p) =
                       (rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) p + rsum (fun j => T (j + p) p) (N - p)) -
                       rsum (fun q => rsum (fun j => T (j + q) q) (N - q)) M
                rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rsum _ M), ← Real.add_assoc]
        have hfull := hstep N (Nat.le_refl N)
        by_cases hNM_eq : N ≤ M
        · have heq : N = M := Nat.le_antisymm hNM_eq hNM
          simp only [hNM_eq, ite_true] at hfull
          rw [heq, Real.sub_eq_add_neg, Real.add_neg_cancel, ← heq]
          exact hfull.symm
        · simp only [hNM_eq, ite_false] at hfull; exact hfull.symm
      rw [hL_eq, ← rsum_swap] at h2
      -- Now for i < M: for all p ≥ M, i < p so T i p = 0, hence rsum (p => TM i p) N = 0!
      -- For M ≤ i < N: rsum (p => TM i p) N ≤ rsum (p => T i p) (i + 1) = |f_i| * R^i!
      have hbinom_R : ∀ i, rsum (fun p => T i p) (i + 1) = C.norm (f.coeff i) * R ^ i := fun i => by
        -- Same as in shift.conv!
        have hc := c_binom (C.ofReal (C.norm t)) (C.ofReal (C.norm w)) i
        have hre := congrArg C.re hc
        have hpow_re : ∀ (x : Real) (n : Nat), C.ofReal x ^ n = C.ofReal (x ^ n) := fun x n => by
          induction n with | zero => rfl | succ n ihn =>
            change C.ofReal x ^ n * C.ofReal x = C.ofReal (x ^ n * x); rw [ihn]; apply C.ext
            · change x ^ n * x - 0 * 0 = x ^ n * x; rw [Real.mul_zero, Real.sub_eq_add_neg]
              have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
              rw [h0, Real.add_zero]
            · change x ^ n * 0 + 0 * x = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
        have hadd_re : C.ofReal (C.norm t) + C.ofReal (C.norm w) = C.ofReal R :=
          C.ext (Real.add_comm _ _) (Real.add_zero 0)
        have hcsum_re : ∀ (g : Nat → C) (K : Nat), (csum g K).re = rsum (fun q => (g q).re) K := fun g K => by
          induction K with | zero => rfl | succ q ihq => change (csum g q).re + (g q).re = rsum _ q + (g q).re; rw [ihq]
        rw [hadd_re, hpow_re, hcsum_re] at hre
        change R ^ i = _ at hre
        rw [hre, ← rsum_mul_left]
        congr 1; funext p; unfold T
        rw [hpow_re (C.norm t) p, hpow_re (C.norm w) (i - p)]
        have hmul_re : ∀ x y : Real, C.ofReal x * C.ofReal y = C.ofReal (x * y) := fun x y => by
          apply C.ext
          · change x * y - 0 * 0 = x * y; rw [Real.mul_zero, Real.sub_eq_add_neg]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
          · change x * 0 + 0 * y = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
        change _ = C.norm (f.coeff i) * ((C.ofReal (Real.ofNat (natChoose i p)) * C.ofReal (C.norm t ^ p)) * C.ofReal (C.norm w ^ (i - p))).re
        rw [hmul_re, hmul_re]
        change Real.ofNat (natChoose i p) * C.norm (f.coeff i) * C.norm w ^ (i - p) * C.norm t ^ p =
               C.norm (f.coeff i) * (Real.ofNat (natChoose i p) * C.norm t ^ p * C.norm w ^ (i - p))
        have hrearr : ∀ a b c d : Real, a * b * c * d = b * (a * d * c) := fun a b c d => by
          rw [Real.mul_assoc a d c, Real.mul_comm d c, ← Real.mul_assoc a c d,
              ← Real.mul_assoc b (a * c) d, ← Real.mul_assoc b a c, Real.mul_comm b a]
        exact hrearr (Real.ofNat (natChoose i p)) (C.norm (f.coeff i)) (C.norm w ^ (i - p)) (C.norm t ^ p)
      have hrow_le : rsum (fun i => rsum (fun p => TM i p) N) N ≤
                     rsum (fun i => C.norm (f.coeff i) * R ^ i) N - rsum (fun i => C.norm (f.coeff i) * R ^ i) M := by
        -- Prove for K ≤ N: rsum_{i<K} rsum_{p<N} TM i p ≤ if K ≤ M then 0 else rsum |f_i| R^i K - rsum |f_i| R^i M
        have hstep : ∀ K, K ≤ N →
            rsum (fun i => rsum (fun p => TM i p) N) K ≤
            if K ≤ M then 0 else rsum (fun i => C.norm (f.coeff i) * R ^ i) K - rsum (fun i => C.norm (f.coeff i) * R ^ i) M := by
          intro K hK
          induction K with
          | zero => simp [rsum]; exact Real.le_refl 0
          | succ i ihi =>
            change rsum (fun q => rsum (fun p => TM q p) N) i + rsum (fun p => TM i p) N ≤ _
            by_cases hiM : i < M
            · have hle1 : i ≤ M := by omega
              have hle2 : i + 1 ≤ M := by omega
              simp only [hle1, hle2, ite_true] at ihi ⊢
              have hz : rsum (fun p => TM i p) N = 0 := by
                have haux : ∀ L, rsum (fun p => TM i p) L = 0 := fun L => by
                  induction L with | zero => rfl | succ p ihp =>
                    change rsum _ p + TM i p = 0; rw [ihp, Real.zero_add]; unfold TM
                    by_cases hpM : M ≤ p
                    · simp only [hpM, ite_true]; unfold T; rw [natChoose_gt (by omega)]
                      change 0 * _ * _ * _ = 0; rw [Real.zero_mul, Real.zero_mul, Real.zero_mul]
                    · simp only [hpM, ite_false]
                exact haux N
              rw [hz, Real.add_zero]; exact ihi (by omega)
            · have hgeM : M ≤ i := by omega
              have hnot2 : ¬ (i + 1 ≤ M) := by omega
              simp only [hnot2, ite_false]
              have hrow_i : rsum (fun p => TM i p) N ≤ C.norm (f.coeff i) * R ^ i := by
                have h1 : rsum (fun p => TM i p) N ≤ rsum (fun p => T i p) N :=
                  rsum_le_rsum (fun p => by
                    dsimp only [TM]; by_cases h : M ≤ p <;> simp only [h, ite_true, ite_false]
                    · exact Real.le_refl _
                    · exact hT_nn i p) N
                have hpad : ∀ P, i + 1 ≤ P → rsum (fun p => T i p) P = rsum (fun p => T i p) (i + 1) := by
                  intro P hP; induction hP with | refl => rfl | @step q hq ihq =>
                    change rsum _ q + T i q = _; rw [ihq]; unfold T
                    rw [natChoose_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hq)]
                    change _ + 0 * _ * _ * _ = _; rw [Real.zero_mul, Real.zero_mul, Real.zero_mul, Real.add_zero]
                rw [hpad N (by omega), hbinom_R i] at h1; exact h1
              by_cases hieq : i = M
              · have hihi := ihi (by omega)
                simp only [hieq, Nat.le_refl, ite_true] at hihi ⊢
                have hsum := Real.add_le_add hihi hrow_i
                rw [Real.zero_add, hieq] at hsum
                have heqR : C.norm (f.coeff M) * R ^ M =
                            (rsum (fun q => C.norm (f.coeff q) * R ^ q) M + C.norm (f.coeff M) * R ^ M) -
                            rsum (fun q => C.norm (f.coeff q) * R ^ q) M := by
                  rw [Real.sub_eq_add_neg, Real.add_comm (rsum _ M), Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
                rwa [heqR] at hsum
              · have hnot1 : ¬ (i ≤ M) := by omega
                have hihi := ihi (by omega)
                simp only [hnot1, ite_false] at hihi
                have hsum := Real.add_le_add hihi hrow_i
                have heqR : (rsum (fun q => C.norm (f.coeff q) * R ^ q) i - rsum (fun q => C.norm (f.coeff q) * R ^ q) M) +
                            C.norm (f.coeff i) * R ^ i =
                            (rsum (fun q => C.norm (f.coeff q) * R ^ q) i + C.norm (f.coeff i) * R ^ i) -
                            rsum (fun q => C.norm (f.coeff q) * R ^ q) M := by
                  rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc, Real.add_comm (-rsum _ M), ← Real.add_assoc]
                rwa [heqR] at hsum
        have hfull := hstep N (Nat.le_refl N)
        by_cases hNM_eq : N ≤ M
        · have heq : N = M := Nat.le_antisymm hNM_eq hNM
          simp only [hNM_eq, ite_true] at hfull
          rw [heq, Real.sub_eq_add_neg, Real.add_neg_cancel, ← heq]
          exact hfull
        · simp only [hNM_eq, ite_false] at hfull; exact hfull
      have h3 : rsum (fun i => C.norm (f.coeff i) * R ^ i) N - rsum (fun i => C.norm (f.coeff i) * R ^ i) M ≤
                f.majorant R - rsum (fun i => C.norm (f.coeff i) * R ^ i) M :=
        Real.add_le_add_right (rsum_le_majorant f hR N) _
      exact Real.le_trans h1 (Real.le_trans h2 (Real.le_trans hrow_le (Real.le_trans h3 htail_M)))
    have hb1 : C.norm ((f.shift w).eval t - S1) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      rw [C.norm_sub_comm]; exact hN1 M (Nat.le_max_right _ _)
    have hb2 : C.norm (S1 - S2) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
      rw [C.norm_sub_comm]; exact hN2 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hb4 : C.norm (S3 - f.eval (w + t)) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) :=
      hN3 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
    have h4inv : (Real.ofQ (Q.invNat (4 * (k + 1) - 1)) + Real.ofQ (Q.invNat (4 * (k + 1) - 1))) +
                 (Real.ofQ (Q.invNat (4 * (k + 1) - 1)) + Real.ofQ (Q.invNat (4 * (k + 1) - 1))) ≤
                 Real.ofQ (Q.invNat k) := by
      rw [← Real.ofQ_add, ← Real.ofQ_add, Real.ofQ_le_iff]
      have hsub : 4 * (k + 1) - 1 + 1 = 4 * (k + 1) := Nat.sub_add_cancel (by omega)
      let r := 4 * (k + 1) - 1 + 1
      change (((1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int) +
               (1 * (r : Int) + 1 * (r : Int)) * ((r * r : Nat) : Int)) * ((k + 1 : Nat) : Int)) ≤
             1 * (((r * r) * (r * r) : Nat) : Int)
      have hr : r = 4 * (k + 1) := hsub
      rw [hr]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
    exact Real.le_trans htri (Real.le_trans (Real.add_le_add (Real.add_le_add hb1 hb2) (Real.add_le_add hb3 hb4)) h4inv)
  have hz := C.norm_eq_zero.mp (Real.le_antisymm hnorm0 (C.norm_nonneg _))
  have := congrArg (· + f.eval (w + t)) hz
  rw [C.zero_add, C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero] at this
  exact this

end Entire1

/-! ## Section 6: Infinite Product h(w) = prod_{k>=1} (1 - w / 4^(k^2))^k -/

namespace InfiniteProduct

open Entire1

def aSeq (k : Nat) : Nat := 4 ^ ((k + 1) * (k + 1))

theorem aSeq_pos (k : Nat) : 0 < aSeq k := by
  unfold aSeq
  have haux : ∀ n : Nat, 0 < 4 ^ n := fun n => by
    induction n with | zero => exact Nat.zero_lt_one | succ n ihn => exact Nat.mul_pos ihn (by omega)
  exact haux _

theorem nat_pow_le_pow {a b n : Nat} (h : a ≤ b) : a ^ n ≤ b ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_le_mul ih h

theorem nat_pow_mono_exp {a m n : Nat} (ha : 1 ≤ a) (hmn : m ≤ n) : a ^ m ≤ a ^ n := by
  induction hmn with
  | refl => exact Nat.le_refl _
  | @step k _ ih => exact Nat.le_trans ih (by have := Nat.mul_le_mul_left (a ^ k) ha; rwa [Nat.mul_one] at this)

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have : 2 ^ (n + 1) = 2 ^ n * 2 := rfl
    omega

theorem nat_four_pow_eq (n : Nat) : 4 ^ n = 2 ^ (2 * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h1 : 2 * (n + 1) = 2 * n + 2 := by omega
    rw [h1]
    change 4 ^ n * 4 = 2 ^ (2 * n) * 2 * 2
    rw [ih]; omega

theorem aSeq_dom (k : Nat) : (k + 1) * 2 ^ (k + 1) ≤ aSeq k := by
  unfold aSeq
  rw [nat_four_pow_eq]
  have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (nat_lt_two_pow (k + 1))
  have h2 : (k + 1) * 2 ^ (k + 1) ≤ 2 ^ (k + 1) * 2 ^ (k + 1) := Nat.mul_le_mul_right _ h1
  have h3 : 2 ^ (k + 1) * 2 ^ (k + 1) = 2 ^ (2 * (k + 1)) := by
    have hadd : ∀ p q : Nat, 2 ^ p * 2 ^ q = 2 ^ (p + q) := fun p q => by
      induction q with | zero => rw [Nat.add_zero]; exact Nat.mul_one _ | succ q ihq =>
        change 2 ^ p * (2 ^ q * 2) = 2 ^ (p + q) * 2; rw [← Nat.mul_assoc, ihq]
    rw [hadd, show k + 1 + (k + 1) = 2 * (k + 1) by omega]
  have h4 : 2 * (k + 1) ≤ 2 * ((k + 1) * (k + 1)) := by
    have : k + 1 ≤ (k + 1) * (k + 1) := by
      have := Nat.mul_le_mul_left (k + 1) (show 1 ≤ k + 1 by omega); rwa [Nat.mul_one] at this
    omega
  exact Nat.le_trans h2 (h3 ▸ nat_pow_mono_exp (by omega) h4)

theorem aSeq_tail_dom {m k : Nat} (hmk : m < k) : (k + 1) * aSeq m * 2 ^ (k + 1) ≤ aSeq k := by
  unfold aSeq
  rw [nat_four_pow_eq, nat_four_pow_eq]
  have h1 : k + 1 ≤ 2 ^ (k + 1) := Nat.le_of_lt (nat_lt_two_pow (k + 1))
  have h2 : (k + 1) * 2 ^ (2 * ((m + 1) * (m + 1))) * 2 ^ (k + 1) ≤
            2 ^ (k + 1) * 2 ^ (2 * ((m + 1) * (m + 1))) * 2 ^ (k + 1) :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h1)
  have hadd : ∀ p q : Nat, 2 ^ p * 2 ^ q = 2 ^ (p + q) := fun p q => by
    induction q with | zero => rw [Nat.add_zero]; exact Nat.mul_one _ | succ q ihq =>
      change 2 ^ p * (2 ^ q * 2) = 2 ^ (p + q) * 2; rw [← Nat.mul_assoc, ihq]
  rw [hadd, hadd] at h2
  have hexp : k + 1 + 2 * ((m + 1) * (m + 1)) + (k + 1) ≤ 2 * ((k + 1) * (k + 1)) := by
    have hm_le : m + 1 ≤ k := by omega
    have hsq : (m + 1) * (m + 1) ≤ k * k := Nat.mul_le_mul hm_le hm_le
    have hkk : (k + 1) * (k + 1) = k * k + 2 * k + 1 := by grind
    omega
  exact Nat.le_trans h2 (nat_pow_mono_exp (by omega) hexp)

theorem half_pow_mul_two_pow (n : Nat) : Real.ofNat (2 ^ n) * Real.half ^ n = 1 := by
  induction n with
  | zero => exact Real.mul_one 1
  | succ n ih =>
    have h2 : Real.ofNat (2 ^ (n + 1)) = Real.ofNat (2 ^ n) * Real.ofNat 2 := real_ofNat_mul (2 ^ n) 2
    have h2h : Real.ofNat 2 * Real.half = 1 := by
      change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
      rw [← Real.ofQ_mul]
      apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
      refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
      change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
    change Real.ofNat (2 ^ (n + 1)) * (Real.half ^ n * Real.half) = 1
    rw [h2, Real.mul_assoc, ← Real.mul_assoc (Real.ofNat 2), Real.mul_comm (Real.ofNat 2) (Real.half ^ n),
        Real.mul_assoc (Real.half ^ n), h2h, Real.mul_one, ih]

theorem aSeq_inv_le_half_pow (k : Nat) :
    Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k)) ≤ Real.half ^ (k + 1) := by
  have h1 : Real.ofNat (k + 1) * Real.ofNat (2 ^ (k + 1)) ≤ Real.ofNat (aSeq k) := by
    rw [← real_ofNat_mul]
    exact (Real.ofQ_le_iff _ _).mpr (by
      have := Int.ofNat_le.mpr (aSeq_dom k)
      change (((k + 1) * 2 ^ (k + 1) : Nat) : Int) * 1 ≤ ((aSeq k : Nat) : Int) * 1; omega)
  have hinv_pos := Real.inv_pos (real_ofNat_pos (aSeq_pos k))
  have h2 := Real.mul_le_mul_of_nonneg_right h1 hinv_pos.1
  rw [Real.mul_inv_cancel (real_ofNat_pos (aSeq_pos k)).2.symm] at h2
  have h3 := Real.mul_le_mul_of_nonneg_right h2 (Real.half_pow_nonneg (k + 1))
  rw [Real.one_mul] at h3
  have hL : Real.ofNat (k + 1) * Real.ofNat (2 ^ (k + 1)) * Real.inv (Real.ofNat (aSeq k)) * Real.half ^ (k + 1) =
            Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k)) := by
    rw [Real.mul_assoc (Real.ofNat (k + 1) * Real.ofNat (2 ^ (k + 1))),
        Real.mul_comm (Real.inv (Real.ofNat (aSeq k))) (Real.half ^ (k + 1)),
        ← Real.mul_assoc (Real.ofNat (k + 1) * Real.ofNat (2 ^ (k + 1))),
        Real.mul_assoc (Real.ofNat (k + 1)), half_pow_mul_two_pow (k + 1), Real.mul_one]
  rwa [hL] at h3

theorem aSeq_sum_le_one (N : Nat) :
    rsum (fun k => Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) N ≤ 1 := by
  have h1 := rsum_le_rsum aSeq_inv_le_half_pow N
  have h2 : rsum (fun k => Real.half ^ (k + 1)) N = Real.half * rsum (fun k => Real.half ^ k) N := by
    rw [← rsum_mul_left]; congr 1; funext k; change Real.half ^ k * Real.half = Real.half * Real.half ^ k; exact Real.mul_comm _ _
  rw [h2] at h1
  have h3 := Real.mul_le_mul_of_nonneg_left Real.half_pos.1 (rsum_half_pow_le_two N)
  have hh2 : Real.half * Real.ofNat 2 = 1 := by
    rw [Real.mul_comm]
    change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
    rw [← Real.ofQ_mul]
    apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
    refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
    change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
  rw [hh2] at h3
  exact Real.le_trans h1 h3

theorem aSeq_tail_le_half_pow {m k : Nat} (hmk : m < k) :
    Real.ofNat (k + 1) * (Real.ofNat (aSeq m) * Real.inv (Real.ofNat (aSeq k))) ≤ Real.half ^ (k + 1) := by
  have h1 : Real.ofNat (k + 1) * Real.ofNat (aSeq m) * Real.ofNat (2 ^ (k + 1)) ≤ Real.ofNat (aSeq k) := by
    rw [← real_ofNat_mul, ← real_ofNat_mul]
    exact (Real.ofQ_le_iff _ _).mpr (by
      have := Int.ofNat_le.mpr (aSeq_tail_dom hmk)
      change (((k + 1) * aSeq m * 2 ^ (k + 1) : Nat) : Int) * 1 ≤ ((aSeq k : Nat) : Int) * 1; omega)
  have hinv_pos := Real.inv_pos (real_ofNat_pos (aSeq_pos k))
  have h2 := Real.mul_le_mul_of_nonneg_right h1 hinv_pos.1
  rw [Real.mul_inv_cancel (real_ofNat_pos (aSeq_pos k)).2.symm] at h2
  have h3 := Real.mul_le_mul_of_nonneg_right h2 (Real.half_pow_nonneg (k + 1))
  rw [Real.one_mul] at h3
  have hL : Real.ofNat (k + 1) * Real.ofNat (aSeq m) * Real.ofNat (2 ^ (k + 1)) * Real.inv (Real.ofNat (aSeq k)) * Real.half ^ (k + 1) =
            Real.ofNat (k + 1) * (Real.ofNat (aSeq m) * Real.inv (Real.ofNat (aSeq k))) := by
    rw [Real.mul_assoc (Real.ofNat (k + 1) * Real.ofNat (aSeq m) * Real.ofNat (2 ^ (k + 1))),
        Real.mul_comm (Real.inv (Real.ofNat (aSeq k))) (Real.half ^ (k + 1)),
        ← Real.mul_assoc (Real.ofNat (k + 1) * Real.ofNat (aSeq m) * Real.ofNat (2 ^ (k + 1))),
        Real.mul_assoc (Real.ofNat (k + 1) * Real.ofNat (aSeq m)), half_pow_mul_two_pow (k + 1), Real.mul_one, Real.mul_assoc]
  rwa [hL] at h3

/-! ### Linear Factors and Partial Products -/

noncomputable def linFactor (k : Nat) : Entire1 where
  coeff j := match j with
    | 0 => 1
    | 1 => -(C.ofReal (Real.inv (Real.ofNat (aSeq k))))
    | _ + 2 => 0
  conv r hr := by
    refine ⟨1 + Real.inv (Real.ofNat (aSeq k)) * r, fun N => ?_⟩
    have hnn : 0 ≤ Real.inv (Real.ofNat (aSeq k)) * r :=
      Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr
    cases N with
    | zero => have := Real.add_le_add Real.zero_lt_one.1 hnn; rwa [Real.add_zero] at this
    | succ n =>
      cases n with
      | zero =>
        change 0 + C.norm 1 * 1 ≤ 1 + Real.inv (Real.ofNat (aSeq k)) * r
        rw [Real.zero_add, C.norm_one, Real.mul_one]
        have := Real.add_le_add_left hnn 1; rwa [Real.add_zero] at this
      | succ m =>
        have hrest : ∀ p, rsum (fun j => C.norm (match j with | 0 => 1 | 1 => -(C.ofReal (Real.inv (Real.ofNat (aSeq k)))) | _ + 2 => 0) * r ^ j) (p + 2) =
                          1 + Real.inv (Real.ofNat (aSeq k)) * r := by
          intro p
          induction p with
          | zero =>
            change (0 + C.norm 1 * 1) + C.norm (-(C.ofReal (Real.inv (Real.ofNat (aSeq k))))) * (1 * r) = _
            rw [Real.zero_add, C.norm_one, Real.mul_one, Real.one_mul, C.norm_neg, C.norm_ofReal,
                Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1]
          | succ p ihp =>
            change rsum _ (p + 2) + C.norm 0 * r ^ (p + 2) = _
            rw [ihp, C.norm_zero, Real.zero_mul, Real.add_zero]
        rw [hrest m]; exact Real.le_refl _

noncomputable def posFactor (k : Nat) : Entire1 where
  coeff j := match j with
    | 0 => 1
    | 1 => C.ofReal (Real.inv (Real.ofNat (aSeq k)))
    | _ + 2 => 0
  conv r hr := by
    refine ⟨1 + Real.inv (Real.ofNat (aSeq k)) * r, fun N => ?_⟩
    have hnn : 0 ≤ Real.inv (Real.ofNat (aSeq k)) * r :=
      Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr
    cases N with
    | zero => have := Real.add_le_add Real.zero_lt_one.1 hnn; rwa [Real.add_zero] at this
    | succ n =>
      cases n with
      | zero =>
        change 0 + C.norm 1 * 1 ≤ 1 + Real.inv (Real.ofNat (aSeq k)) * r
        rw [Real.zero_add, C.norm_one, Real.mul_one]
        have := Real.add_le_add_left hnn 1; rwa [Real.add_zero] at this
      | succ m =>
        have hrest : ∀ p, rsum (fun j => C.norm (match j with | 0 => 1 | 1 => C.ofReal (Real.inv (Real.ofNat (aSeq k))) | _ + 2 => 0) * r ^ j) (p + 2) =
                          1 + Real.inv (Real.ofNat (aSeq k)) * r := by
          intro p
          induction p with
          | zero =>
            change (0 + C.norm 1 * 1) + C.norm (C.ofReal (Real.inv (Real.ofNat (aSeq k)))) * (1 * r) = _
            rw [Real.zero_add, C.norm_one, Real.mul_one, Real.one_mul, C.norm_ofReal,
                Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1]
          | succ p ihp =>
            change rsum _ (p + 2) + C.norm 0 * r ^ (p + 2) = _
            rw [ihp, C.norm_zero, Real.zero_mul, Real.add_zero]
        rw [hrest m]; exact Real.le_refl _

theorem eval_linFactor (k : Nat) (w : C) :
    (linFactor k).eval w = 1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w := by
  apply C.tendsTo_unique (tendsTo_eval (linFactor k) w)
  intro eps
  refine ⟨2, fun N hN => ?_⟩
  have hsum : ∀ p, csum (fun j => (linFactor k).coeff j * w ^ j) (p + 2) =
                   1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w := by
    intro p
    induction p with
    | zero =>
      change (0 + 1 * 1) + (-(C.ofReal (Real.inv (Real.ofNat (aSeq k))))) * (1 * w) =
             1 + -(C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w)
      rw [C.zero_add, C.mul_one, C.one_mul]
      congr 1
      have h : C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w + (-(C.ofReal (Real.inv (Real.ofNat (aSeq k))))) * w = 0 := by
        rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
      have h2 := congrArg (-(C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w) + ·) h
      rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
    | succ p ihp =>
      change csum (fun j => (linFactor k).coeff j * w ^ j) (p + 2) + 0 * w ^ (p + 2) = _
      rw [ihp, C.zero_mul, C.add_zero]
  have hN2 : N = (N - 2) + 2 := by omega
  dsimp only; rw [hN2, hsum (N - 2)]
  have hz : (1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w) - (1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * w) = 0 := C.add_neg_cancel _
  rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1

theorem majorant_posFactor (k : Nat) {r : Real} (hr : 0 ≤ r) :
    (posFactor k).majorant r = 1 + Real.inv (Real.ofNat (aSeq k)) * r := by
  apply Real.tendsTo_unique (tendsTo_majorant (posFactor k) hr)
  intro eps
  refine ⟨2, fun N hN => ?_⟩
  have hsum : ∀ p, rsum (fun j => C.norm ((posFactor k).coeff j) * r ^ j) (p + 2) =
                   1 + Real.inv (Real.ofNat (aSeq k)) * r := by
    intro p
    induction p with
    | zero =>
      change (0 + C.norm 1 * 1) + C.norm (C.ofReal (Real.inv (Real.ofNat (aSeq k)))) * (1 * r) = _
      rw [Real.zero_add, C.norm_one, Real.mul_one, Real.one_mul, C.norm_ofReal,
          Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1]
    | succ p ihp =>
      change rsum _ (p + 2) + C.norm 0 * r ^ (p + 2) = _
      rw [ihp, C.norm_zero, Real.zero_mul, Real.add_zero]
  have hN2 : N = (N - 2) + 2 := by omega
  dsimp only; rw [hN2, hsum (N - 2)]
  have hz : (1 + Real.inv (Real.ofNat (aSeq k)) * r) - (1 + Real.inv (Real.ofNat (aSeq k)) * r) = 0 := Real.add_neg_cancel _
  rw [hz, Real.abs_zero]; exact (Real.invNat_pos eps).1

noncomputable def prodPoly (skip : Option Nat) : Nat → Entire1
  | 0 => const 1
  | k + 1 => if skip = some k then prodPoly skip k else mul (prodPoly skip k) ((linFactor k).pow (k + 1))

noncomputable def majProd (skip : Option Nat) : Nat → Entire1
  | 0 => const 1
  | k + 1 => if skip = some k then majProd skip k else mul (majProd skip k) ((posFactor k).pow (k + 1))

-- Helper: nonneg real coefficients predicate
def isNonnegRealSeries (f : Entire1) : Prop :=
  ∀ j : Nat, (f.coeff j).im = 0 ∧ 0 ≤ (f.coeff j).re

theorem isNonnegRealSeries_const_one : isNonnegRealSeries (const 1) := fun j => by
  cases j with
  | zero => exact ⟨rfl, Real.zero_lt_one.1⟩
  | succ _ => exact ⟨rfl, Real.le_refl 0⟩

theorem isNonnegRealSeries_posFactor (k : Nat) : isNonnegRealSeries (posFactor k) := fun j => by
  cases j with
  | zero => exact ⟨rfl, Real.zero_lt_one.1⟩
  | succ j =>
    cases j with
    | zero => exact ⟨rfl, (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1⟩
    | succ _ => exact ⟨rfl, Real.le_refl 0⟩

theorem isNonnegRealSeries_mul {f g : Entire1} (hf : isNonnegRealSeries f) (hg : isNonnegRealSeries g) :
    isNonnegRealSeries (f.mul g) := fun n => by
  have haux : ∀ M, (csum (fun j => f.coeff j * g.coeff (n - j)) M).im = 0 ∧
                   0 ≤ (csum (fun j => f.coeff j * g.coeff (n - j)) M).re := by
    intro M
    induction M with
    | zero => exact ⟨rfl, Real.le_refl 0⟩
    | succ m ihm =>
      change (csum _ m).im + ((f.coeff m).re * (g.coeff (n - m)).im + (f.coeff m).im * (g.coeff (n - m)).re) = 0 ∧
             0 ≤ (csum _ m).re + ((f.coeff m).re * (g.coeff (n - m)).re - (f.coeff m).im * (g.coeff (n - m)).im)
      rw [ihm.1, (hf m).1, (hg (n - m)).1, Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
      constructor
      · rfl
      · rw [Real.mul_zero, Real.sub_eq_add_neg]
        have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
        rw [h0, Real.add_zero]
        have := Real.add_le_add ihm.2 (Real.mul_nonneg (hf m).2 (hg (n - m)).2)
        rwa [Real.add_zero] at this
  exact haux (n + 1)

theorem isNonnegRealSeries_pow {f : Entire1} (hf : isNonnegRealSeries f) (m : Nat) :
    isNonnegRealSeries (f.pow m) := by
  induction m with
  | zero => exact isNonnegRealSeries_const_one
  | succ m ihm => exact isNonnegRealSeries_mul ihm hf

theorem isNonnegRealSeries_majProd (skip : Option Nat) (N : Nat) :
    isNonnegRealSeries (majProd skip N) := by
  induction N with
  | zero => exact isNonnegRealSeries_const_one
  | succ k ihk =>
    unfold majProd
    split
    · exact ihk
    · exact isNonnegRealSeries_mul ihk (isNonnegRealSeries_pow (isNonnegRealSeries_posFactor k) (k + 1))

theorem norm_of_nonnegReal {z : C} (him : z.im = 0) (hre : 0 ≤ z.re) : C.norm z = z.re := by
  have heq : z = C.ofReal z.re := C.ext rfl him
  conv => lhs; rw [heq]
  rw [C.norm_ofReal, Real.abs_of_nonneg hre]

theorem coeff_dom_mul {f g F G : Entire1}
    (hF : isNonnegRealSeries F) (_hG : isNonnegRealSeries G)
    (hfF : ∀ j, C.norm (f.coeff j) ≤ (F.coeff j).re)
    (hgG : ∀ j, C.norm (g.coeff j) ≤ (G.coeff j).re) :
    ∀ n, C.norm ((f.mul g).coeff n) ≤ ((F.mul G).coeff n).re := by
  intro n
  have h1 := norm_csum_le (fun j => f.coeff j * g.coeff (n - j)) (n + 1)
  have h2 : rsum (fun j => C.norm (f.coeff j * g.coeff (n - j))) (n + 1) ≤
            ((F.mul G).coeff n).re := by
    have hre : ∀ M, rsum (fun j => (F.coeff j).re * (G.coeff (n - j)).re) M =
                    (csum (fun j => F.coeff j * G.coeff (n - j)) M).re := by
      intro M
      induction M with
      | zero => rfl
      | succ m ihm =>
        change rsum _ m + (F.coeff m).re * (G.coeff (n - m)).re =
               (csum _ m).re + ((F.coeff m).re * (G.coeff (n - m)).re - (F.coeff m).im * (G.coeff (n - m)).im)
        rw [ihm, (hF m).1, Real.zero_mul, Real.sub_eq_add_neg]
        have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
        rw [h0, Real.add_zero]
    change rsum (fun j => C.norm (f.coeff j * g.coeff (n - j))) (n + 1) ≤ (csum (fun j => F.coeff j * G.coeff (n - j)) (n + 1)).re
    rw [← hre (n + 1)]
    apply rsum_le_rsum; intro j
    rw [C.norm_mul]
    exact Real.le_trans (Real.mul_le_mul_of_nonneg_right (hfF j) (C.norm_nonneg _))
                        (Real.mul_le_mul_of_nonneg_left (hF j).2 (hgG (n - j)))
  exact Real.le_trans h1 h2

theorem coeff_dom_linPow (k m : Nat) :
    ∀ j, C.norm (((linFactor k).pow m).coeff j) ≤ (((posFactor k).pow m).coeff j).re := by
  induction m with
  | zero =>
    intro j; cases j with
    | zero => change C.norm 1 ≤ 1; rw [C.norm_one]; exact Real.le_refl 1
    | succ _ => change C.norm 0 ≤ 0; rw [C.norm_zero]; exact Real.le_refl 0
  | succ m ihm =>
    apply coeff_dom_mul (isNonnegRealSeries_pow (isNonnegRealSeries_posFactor k) m)
                        (isNonnegRealSeries_posFactor k) ihm
    intro j; cases j with
    | zero => change C.norm 1 ≤ 1; rw [C.norm_one]; exact Real.le_refl 1
    | succ j =>
      cases j with
      | zero =>
        change C.norm (-(C.ofReal (Real.inv (Real.ofNat (aSeq k))))) ≤ Real.inv (Real.ofNat (aSeq k))
        rw [C.norm_neg, C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1]
        exact Real.le_refl _
      | succ _ => change C.norm 0 ≤ 0; rw [C.norm_zero]; exact Real.le_refl 0

theorem coeff_dom_prodPoly (skip : Option Nat) (N : Nat) :
    ∀ j, C.norm ((prodPoly skip N).coeff j) ≤ ((majProd skip N).coeff j).re := by
  induction N with
  | zero =>
    intro j; cases j with
    | zero => change C.norm 1 ≤ 1; rw [C.norm_one]; exact Real.le_refl 1
    | succ _ => change C.norm 0 ≤ 0; rw [C.norm_zero]; exact Real.le_refl 0
  | succ k ihk =>
    unfold prodPoly majProd
    split
    · exact ihk
    · exact coeff_dom_mul (isNonnegRealSeries_majProd skip k)
                          (isNonnegRealSeries_pow (isNonnegRealSeries_posFactor k) (k + 1))
                          ihk (coeff_dom_linPow k (k + 1))

theorem posFactor_pow_coeff0 (k m : Nat) : ((posFactor k).pow m).coeff 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    change 0 + ((posFactor k).pow m).coeff 0 * (posFactor k).coeff 0 = 1
    rw [C.zero_add, ihm]; exact C.mul_one 1

theorem linFactor_pow_coeff0 (k m : Nat) : ((linFactor k).pow m).coeff 0 = 1 := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    change 0 + ((linFactor k).pow m).coeff 0 * (linFactor k).coeff 0 = 1
    rw [C.zero_add, ihm]; exact C.mul_one 1

theorem prodPoly_step_dom (skip : Option Nat) (N j : Nat) :
    ((majProd skip N).coeff j).re ≤ ((majProd skip (N + 1)).coeff j).re ∧
    C.norm ((prodPoly skip (N + 1)).coeff j - (prodPoly skip N).coeff j) ≤
      ((majProd skip (N + 1)).coeff j).re - ((majProd skip N).coeff j).re := by
  by_cases hskip : skip = some N
  · have hm : majProd skip (N + 1) = majProd skip N := by
      change (if skip = some N then majProd skip N else mul (majProd skip N) ((posFactor N).pow (N + 1))) = _
      simp only [hskip, ite_true]
    have hp : prodPoly skip (N + 1) = prodPoly skip N := by
      change (if skip = some N then prodPoly skip N else mul (prodPoly skip N) ((linFactor N).pow (N + 1))) = _
      simp only [hskip, ite_true]
    rw [hm, hp]
    refine ⟨Real.le_refl _, ?_⟩
    rw [C.sub_eq_add_neg, C.add_neg_cancel, C.norm_zero, Real.sub_eq_add_neg, Real.add_neg_cancel]
    exact Real.le_refl 0
  · have hm : majProd skip (N + 1) = mul (majProd skip N) ((posFactor N).pow (N + 1)) := by
      change (if skip = some N then majProd skip N else mul (majProd skip N) ((posFactor N).pow (N + 1))) = _
      simp only [hskip, ite_false]
    have hp : prodPoly skip (N + 1) = mul (prodPoly skip N) ((linFactor N).pow (N + 1)) := by
      change (if skip = some N then prodPoly skip N else mul (prodPoly skip N) ((linFactor N).pow (N + 1))) = _
      simp only [hskip, ite_false]
    rw [hm, hp] -- Write F_1 = (linFactor N)^(N+1) - 1, G_1 = (posFactor N)^(N+1) - 1!
    let f1 := ((linFactor N).pow (N + 1)).sub (const 1)
    let g1 := ((posFactor N).pow (N + 1)).sub (const 1)
    have hg1_nn : isNonnegRealSeries g1 := fun i => by
      cases i with
      | zero =>
        change (((posFactor N).pow (N + 1)).coeff 0 + -(1 : C)).im = 0 ∧
               0 ≤ (((posFactor N).pow (N + 1)).coeff 0 + -(1 : C)).re
        rw [posFactor_pow_coeff0, C.add_neg_cancel]; exact ⟨rfl, Real.le_refl 0⟩
      | succ i =>
        have h := isNonnegRealSeries_pow (isNonnegRealSeries_posFactor N) (N + 1) (i + 1)
        change (((posFactor N).pow (N + 1)).coeff (i + 1) + -(0 : C)).im = 0 ∧
               0 ≤ (((posFactor N).pow (N + 1)).coeff (i + 1) + -(0 : C)).re
        have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
        rw [h0, C.add_zero]; exact h
    have hf1_dom : ∀ i, C.norm (f1.coeff i) ≤ (g1.coeff i).re := fun i => by
      cases i with
      | zero =>
        change C.norm (((linFactor N).pow (N + 1)).coeff 0 + -(1 : C)) ≤ (((posFactor N).pow (N + 1)).coeff 0 + -(1 : C)).re
        rw [linFactor_pow_coeff0, posFactor_pow_coeff0, C.add_neg_cancel, C.norm_zero]; exact Real.le_refl 0
      | succ i =>
        change C.norm (((linFactor N).pow (N + 1)).coeff (i + 1) + -(0 : C)) ≤ (((posFactor N).pow (N + 1)).coeff (i + 1) + -(0 : C)).re
        have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
        rw [h0, C.add_zero, C.add_zero]
        exact coeff_dom_linPow N (N + 1) (i + 1)
    have hdiff_maj : ((majProd skip N).mul ((posFactor N).pow (N + 1))).coeff j - (majProd skip N).coeff j =
                     ((majProd skip N).mul g1).coeff j := by
      have heval : ∀ z, (((majProd skip N).mul ((posFactor N).pow (N + 1))).sub (majProd skip N)).eval z =
                        ((majProd skip N).mul g1).eval z := fun z => by
        rw [eval_sub, eval_mul, eval_mul, eval_sub, eval_const, C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib]
        congr 1
        have h : (majProd skip N).eval z * 1 + (majProd skip N).eval z * (-1) = 0 := by
          rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
        have h2 := congrArg (-((majProd skip N).eval z * 1) + ·) h
        rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero, C.mul_one] at h2; exact h2.symm
      exact coeff_eq_of_eval_eq _ _ heval j
    have hdiff_prod : ((prodPoly skip N).mul ((linFactor N).pow (N + 1))).coeff j - (prodPoly skip N).coeff j =
                      ((prodPoly skip N).mul f1).coeff j := by
      have heval : ∀ z, (((prodPoly skip N).mul ((linFactor N).pow (N + 1))).sub (prodPoly skip N)).eval z =
                        ((prodPoly skip N).mul f1).eval z := fun z => by
        rw [eval_sub, eval_mul, eval_mul, eval_sub, eval_const, C.sub_eq_add_neg, C.sub_eq_add_neg, C.left_distrib]
        congr 1
        have h : (prodPoly skip N).eval z * 1 + (prodPoly skip N).eval z * (-1) = 0 := by
          rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
        have h2 := congrArg (-((prodPoly skip N).eval z * 1) + ·) h
        rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero, C.mul_one] at h2; exact h2.symm
      exact coeff_eq_of_eval_eq _ _ heval j
    have hre_diff : (((majProd skip N).mul ((posFactor N).pow (N + 1))).coeff j).re - ((majProd skip N).coeff j).re =
                    (((majProd skip N).mul g1).coeff j).re := congrArg C.re hdiff_maj
    constructor
    · apply Real.sub_nonneg.mp
      rw [hre_diff]
      exact (isNonnegRealSeries_mul (isNonnegRealSeries_majProd skip N) hg1_nn j).2
    · rw [hdiff_prod, hre_diff]
      exact coeff_dom_mul (isNonnegRealSeries_majProd skip N) hg1_nn (coeff_dom_prodPoly skip N) hf1_dom j

theorem real_one_add_le_exp_majorant {x : Real} (hx : 0 ≤ x) : 1 + x ≤ expSeries.majorant x := by
  have h1 := rsum_le_majorant expSeries hx 2
  change (0 + C.norm (C.ofReal (Real.inv (Real.ofNat 1))) * 1) +
         C.norm (C.ofReal (Real.inv (Real.ofNat 1))) * (1 * x) ≤ expSeries.majorant x at h1
  have hinv1 : Real.inv (Real.ofNat 1) = 1 := by
    have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
  rw [hinv1, C.norm_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1, Real.zero_add, Real.mul_one, Real.one_mul, Real.one_mul] at h1
  exact h1

theorem expSeries_majorant_add {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    expSeries.majorant (x + y) = expSeries.majorant x * expSeries.majorant y := by
  -- expSeries.majorant r = (cexp (C.ofReal r)).re!
  have hmaj_eq : ∀ {r : Real}, 0 ≤ r → expSeries.majorant r = (cexp (C.ofReal r)).re := fun {r} hr => by
    have ht1 := tendsTo_majorant expSeries hr
    have ht2 : Real.tendsTo (fun N => (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).re) (cexp (C.ofReal r)).re := fun k => by
      obtain ⟨N, hN⟩ := tendsTo_eval expSeries (C.ofReal r) k
      exact ⟨N, fun n hn => Real.le_trans (C.abs_re_le_norm (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) n - cexp (C.ofReal r))) (hN n hn)⟩
    have heq : (fun N => rsum (fun j => C.norm (expSeries.coeff j) * r ^ j) N) =
               (fun N => (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).re) := by
      funext N
      induction N with
      | zero => rfl
      | succ n ihn =>
        change rsum _ n + C.norm (C.ofReal (Real.inv (Real.ofNat (natFact n)))) * r ^ n =
               (csum _ n).re + (C.ofReal (Real.inv (Real.ofNat (natFact n))) * C.ofReal r ^ n).re
        rw [ihn]
        congr 1
        have hpow_re : ∀ (a : Real) (m : Nat), C.ofReal a ^ m = C.ofReal (a ^ m) := fun a m => by
          induction m with | zero => rfl | succ m ihm =>
            change C.ofReal a ^ m * C.ofReal a = C.ofReal (a ^ m * a); rw [ihm]; apply C.ext
            · change a ^ m * a - 0 * 0 = a ^ m * a; rw [Real.mul_zero, Real.sub_eq_add_neg]
              have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
              rw [h0, Real.add_zero]
            · change a ^ m * 0 + 0 * a = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
        rw [hpow_re r n, C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos n))).1]
        change Real.inv (Real.ofNat (natFact n)) * r ^ n = Real.inv (Real.ofNat (natFact n)) * r ^ n - 0 * 0
        rw [Real.mul_zero, Real.sub_eq_add_neg]
        have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
        rw [h0, Real.add_zero]
    rw [heq] at ht1
    exact Real.tendsTo_unique ht1 ht2
  have hcexp_im : ∀ {r : Real}, 0 ≤ r → (cexp (C.ofReal r)).im = 0 := fun {r} hr => by
    have ht : Real.tendsTo (fun N => (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).im) (cexp (C.ofReal r)).im := fun k => by
      obtain ⟨N, hN⟩ := tendsTo_eval expSeries (C.ofReal r) k
      exact ⟨N, fun n hn => Real.le_trans (C.abs_im_le_norm (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) n - cexp (C.ofReal r))) (hN n hn)⟩
    have hzero : ∀ N, (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).im = 0 := fun N => by
      induction N with
      | zero => rfl
      | succ n ihn =>
        have hpow_re : ∀ (a : Real) (m : Nat), C.ofReal a ^ m = C.ofReal (a ^ m) := fun a m => by
          induction m with | zero => rfl | succ m ihm =>
            change C.ofReal a ^ m * C.ofReal a = C.ofReal (a ^ m * a); rw [ihm]; apply C.ext
            · change a ^ m * a - 0 * 0 = a ^ m * a; rw [Real.mul_zero, Real.sub_eq_add_neg]
              have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
              rw [h0, Real.add_zero]
            · change a ^ m * 0 + 0 * a = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
        change (csum _ n).im + (C.ofReal (Real.inv (Real.ofNat (natFact n))) * C.ofReal r ^ n).im = 0
        rw [ihn, hpow_re r n]
        change 0 + (Real.inv (Real.ofNat (natFact n)) * 0 + 0 * r ^ n) = 0
        rw [Real.mul_zero, Real.zero_mul, Real.add_zero, Real.add_zero]
    have ht0 : Real.tendsTo (fun N => (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).im) 0 := by
      have : (fun N => (csum (fun j => expSeries.coeff j * C.ofReal r ^ j) N).im) = fun _ => 0 := funext hzero
      rw [this]; exact Real.tendsTo_const 0
    exact Real.tendsTo_unique ht ht0
  have hxy : 0 ≤ x + y := by have := Real.add_le_add hx hy; rwa [Real.add_zero] at this
  rw [hmaj_eq hxy, hmaj_eq hx, hmaj_eq hy]
  have hadd : C.ofReal (x + y) = C.ofReal x + C.ofReal y := C.ext rfl (Real.add_zero 0).symm
  rw [hadd, cexp_add]
  change (cexp (C.ofReal x)).re * (cexp (C.ofReal y)).re - (cexp (C.ofReal x)).im * (cexp (C.ofReal y)).im = _
  rw [hcexp_im hx, Real.zero_mul, Real.sub_eq_add_neg]
  have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
  rw [h0, Real.add_zero]

theorem expSeries_majorant_pow {x : Real} (hx : 0 ≤ x) (m : Nat) :
    (expSeries.majorant x) ^ m = expSeries.majorant (Real.ofNat m * x) := by
  induction m with
  | zero =>
    change (1 : Real) = expSeries.majorant (0 * x)
    rw [Real.zero_mul]
    apply (Real.tendsTo_unique (tendsTo_majorant expSeries (Real.le_refl 0)) _).symm
    intro eps; refine ⟨1, fun N hN => ?_⟩
    have hsum : ∀ p, rsum (fun j => C.norm (expSeries.coeff j) * (0 : Real) ^ j) (p + 1) = 1 := fun p => by
      induction p with
      | zero =>
        change 0 + C.norm (C.ofReal (Real.inv (Real.ofNat 1))) * 1 = 1
        have hinv1 : Real.inv (Real.ofNat 1) = 1 := by
          have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
        rw [hinv1, C.norm_ofReal, Real.abs_of_nonneg Real.zero_lt_one.1, Real.zero_add, Real.mul_one]
      | succ p ihp =>
        change rsum _ (p + 1) + C.norm (expSeries.coeff (p + 1)) * ((0 : Real) ^ p * 0) = 1
        rw [ihp, Real.mul_zero, Real.mul_zero, Real.add_zero]
    cases N with
    | zero => omega
    | succ p =>
      dsimp only; rw [hsum p]
      have hz : (1 : Real) - 1 = 0 := Real.add_neg_cancel 1
      rw [hz, Real.abs_zero]; exact (Real.invNat_pos eps).1
  | succ m ihm =>
    change (expSeries.majorant x) ^ m * expSeries.majorant x = _
    rw [ihm, ← expSeries_majorant_add (Real.mul_nonneg (real_ofNat_nonneg m) hx) hx]
    congr 1
    rw [real_ofNat_add m 1, Real.right_distrib]; change _ = _ + 1 * x; rw [Real.one_mul]

theorem majProd_majorant_le_exp (skip : Option Nat) (N : Nat) {r : Real} (hr : 0 ≤ r) :
    (majProd skip N).majorant r ≤ expSeries.majorant (rsum (fun k => Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) N * r) := by
  induction N with
  | zero =>
    rw [rsum, Real.zero_mul]
    have h0 : expSeries.majorant 0 = 1 := by
      have := expSeries_majorant_pow (Real.le_refl 0) 0
      change (1 : Real) = expSeries.majorant (0 * 0) at this
      rw [Real.zero_mul] at this; exact this.symm
    rw [h0]
    have h1 : (const 1).majorant r ≤ 1 := by
      have := majorant_pow_le (const 1) hr 0; exact this
    exact h1
  | succ k ihk =>
    unfold majProd
    have hstep_sum : rsum (fun j => Real.ofNat (j + 1) * Real.inv (Real.ofNat (aSeq j))) (k + 1) * r =
                     rsum (fun j => Real.ofNat (j + 1) * Real.inv (Real.ofNat (aSeq j))) k * r +
                     Real.ofNat (k + 1) * (Real.inv (Real.ofNat (aSeq k)) * r) := by
      change (rsum _ k + Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) * r = _
      rw [Real.right_distrib, Real.mul_assoc]
    rw [hstep_sum, expSeries_majorant_add
      (Real.mul_nonneg (rsum_nonneg (fun j => Real.mul_nonneg (real_ofNat_nonneg _) (Real.inv_pos (real_ofNat_pos (aSeq_pos j))).1) k) hr)
      (Real.mul_nonneg (real_ofNat_nonneg _) (Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr))]
    split
    · have hge1 : 1 ≤ expSeries.majorant (Real.ofNat (k + 1) * (Real.inv (Real.ofNat (aSeq k)) * r)) := by
        have hnn := Real.mul_nonneg (real_ofNat_nonneg (k + 1)) (Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr)
        have h1 := real_one_add_le_exp_majorant hnn
        have h2 : 1 ≤ 1 + Real.ofNat (k + 1) * (Real.inv (Real.ofNat (aSeq k)) * r) := by
          have := Real.add_le_add_left hnn 1; rwa [Real.add_zero] at this
        exact Real.le_trans h2 h1
      have hsr_nn : 0 ≤ rsum (fun j => Real.ofNat (j + 1) * Real.inv (Real.ofNat (aSeq j))) k * r :=
        Real.mul_nonneg (rsum_nonneg (fun j => Real.mul_nonneg (real_ofNat_nonneg (j + 1)) (Real.inv_pos (real_ofNat_pos (aSeq_pos j))).1) k) hr
      have hmul := Real.mul_le_mul_of_nonneg_left (majorant_nonneg expSeries hsr_nn) hge1
      rw [Real.mul_one] at hmul
      exact Real.le_trans ihk hmul
    · have h1 := majorant_mul_le (majProd skip k) ((posFactor k).pow (k + 1)) hr
      have h2 := majorant_pow_le (posFactor k) hr (k + 1)
      rw [majorant_posFactor k hr] at h2
      have h3 := real_pow_mono (by have := Real.add_le_add Real.zero_lt_one.1 (Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr); rwa [Real.add_zero] at this)
                   (real_one_add_le_exp_majorant (Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr)) (k + 1)
      rw [expSeries_majorant_pow (Real.mul_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1 hr) (k + 1)] at h3
      have hfac := Real.le_trans h2 h3
      exact Real.le_trans h1 (Real.le_trans
        (Real.mul_le_mul_of_nonneg_right ihk (majorant_nonneg ((posFactor k).pow (k + 1)) hr))
        (Real.mul_le_mul_of_nonneg_left (majorant_nonneg expSeries (Real.mul_nonneg (rsum_nonneg (fun j => Real.mul_nonneg (real_ofNat_nonneg _) (Real.inv_pos (real_ofNat_pos (aSeq_pos j))).1) k) hr)) hfac))

theorem majProd_majorant_le_exp_r (skip : Option Nat) (N : Nat) {r : Real} (hr : 0 ≤ r) :
    (majProd skip N).majorant r ≤ expSeries.majorant r := by
  have h1 := majProd_majorant_le_exp skip N hr
  have hle : rsum (fun k => Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) N * r ≤ r := by
    have := Real.mul_le_mul_of_nonneg_right (aSeq_sum_le_one N) hr
    rwa [Real.one_mul] at this
  have hnn : 0 ≤ rsum (fun k => Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) N * r :=
    Real.mul_nonneg (rsum_nonneg (fun j => Real.mul_nonneg (real_ofNat_nonneg _) (Real.inv_pos (real_ofNat_pos (aSeq_pos j))).1) N) hr
  have hmono : expSeries.majorant (rsum (fun k => Real.ofNat (k + 1) * Real.inv (Real.ofNat (aSeq k))) N * r) ≤ expSeries.majorant r := by
    apply Real.tendsTo_le (tendsTo_majorant expSeries hnn) (tendsTo_majorant expSeries hr)
    intro M
    apply rsum_le_rsum; intro j
    exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) (real_pow_mono hnn hle j)
  exact Real.le_trans h1 hmono

theorem prodPoly_coeff_cauchy (skip : Option Nat) (j : Nat) :
    C.isCauchy (fun N => (prodPoly skip N).coeff j) := by
  have hM_cauchy : Real.isCauchy (fun N => ((majProd skip N).coeff j).re) := by
    apply Real.monotone_bounded_cauchy
    · intro N; exact (prodPoly_step_dom skip N j).1
    · refine ⟨expSeries.majorant 1, fun N => ?_⟩
      have h1 := rsum_le_majorant (majProd skip N) Real.zero_lt_one.1 (j + 1)
      have hterm : ((majProd skip N).coeff j).re ≤ rsum (fun i => C.norm ((majProd skip N).coeff i) * (1 : Real) ^ i) (j + 1) := by
        have hnn := rsum_nonneg (fun i => Real.mul_nonneg (C.norm_nonneg ((majProd skip N).coeff i)) (real_pow_nonneg Real.zero_lt_one.1 i)) j
        have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
        change _ ≤ rsum _ j + C.norm ((majProd skip N).coeff j) * (1 : Real) ^ j
        rw [h1p j, Real.mul_one, norm_of_nonnegReal (isNonnegRealSeries_majProd skip N j).1 (isNonnegRealSeries_majProd skip N j).2]
        have := Real.add_le_add_right hnn ((majProd skip N).coeff j).re; rwa [Real.zero_add] at this
      exact Real.le_trans hterm (Real.le_trans h1 (majProd_majorant_le_exp_r skip N Real.zero_lt_one.1))
  -- Telescoping: |prodPoly m j - prodPoly n j| ≤ M_m j - M_n j for n ≤ m
  have htele : ∀ n m, n ≤ m → C.norm ((prodPoly skip m).coeff j - (prodPoly skip n).coeff j) ≤
                               ((majProd skip m).coeff j).re - ((majProd skip n).coeff j).re := by
    intro n m hnm
    induction hnm with
    | refl =>
      rw [C.sub_eq_add_neg, C.add_neg_cancel, C.norm_zero, Real.sub_eq_add_neg, Real.add_neg_cancel]; exact Real.le_refl 0
    | @step k hk ihk =>
      have htri := C.norm_sub_triangle ((prodPoly skip (k + 1)).coeff j) ((prodPoly skip k).coeff j) ((prodPoly skip n).coeff j)
      have hst := (prodPoly_step_dom skip k j).2
      have hsum := Real.le_trans htri (Real.add_le_add hst ihk)
      have heq : (((majProd skip (k + 1)).coeff j).re - ((majProd skip k).coeff j).re) +
                 (((majProd skip k).coeff j).re - ((majProd skip n).coeff j).re) =
                 ((majProd skip (k + 1)).coeff j).re - ((majProd skip n).coeff j).re := by
        rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.add_assoc,
            ← Real.add_assoc (-((majProd skip k).coeff j).re), Real.neg_add_cancel, Real.zero_add]
      rwa [heq] at hsum
  intro k
  obtain ⟨N, hN⟩ := hM_cauchy k
  refine ⟨N, fun m n hm hn => ?_⟩
  have hmono_M : ∀ a b, a ≤ b → ((majProd skip a).coeff j).re ≤ ((majProd skip b).coeff j).re := fun a b hab => by
    induction hab with
    | refl => exact Real.le_refl _
    | step _ ih => exact Real.le_trans ih (prodPoly_step_dom skip _ j).1
  cases Nat.le_total m n with
  | inl hmn =>
    rw [C.norm_sub_comm]
    have h1 := htele m n hmn
    have h2 := hN n m hn hm
    have hnn : 0 ≤ ((majProd skip n).coeff j).re - ((majProd skip m).coeff j).re :=
      Real.sub_nonneg.mpr (hmono_M m n hmn)
    rw [Real.abs_of_nonneg hnn] at h2
    exact Real.le_trans h1 h2
  | inr hnm =>
    have h1 := htele n m hnm
    have h2 := hN m n hm hn
    have hnn : 0 ≤ ((majProd skip m).coeff j).re - ((majProd skip n).coeff j).re :=
      Real.sub_nonneg.mpr (hmono_M n m hnm)
    rw [Real.abs_of_nonneg hnn] at h2
    exact Real.le_trans h1 h2

noncomputable def limProd (skip : Option Nat) : Entire1 where
  coeff j := C.lim (fun N => (prodPoly skip N).coeff j)
  conv r hr := by
    refine ⟨expSeries.majorant r, fun K => ?_⟩
    -- rsum_{j<K} |lim_N (prodPoly skip N).coeff j| * r^j = lim_N rsum_{j<K} |(prodPoly skip N).coeff j| * r^j ≤ expSeries.majorant r!
    have ht_sum : Real.tendsTo
        (fun N => rsum (fun j => C.norm ((prodPoly skip N).coeff j) * r ^ j) K)
        (rsum (fun j => C.norm (C.lim (fun N => (prodPoly skip N).coeff j)) * r ^ j) K) := by
      induction K with
      | zero => exact Real.tendsTo_const 0
      | succ k ihk =>
        apply Real.tendsTo_add ihk
        exact Real.tendsTo_mul (C.tendsTo_norm (C.tendsTo_lim (prodPoly_coeff_cauchy skip k))) (Real.tendsTo_const (r ^ k))
    apply Real.tendsTo_le ht_sum (Real.tendsTo_const (expSeries.majorant r))
    intro N
    have h1 : rsum (fun j => C.norm ((prodPoly skip N).coeff j) * r ^ j) K ≤
              rsum (fun j => C.norm ((majProd skip N).coeff j) * r ^ j) K := by
      apply rsum_le_rsum; intro j
      rw [norm_of_nonnegReal (isNonnegRealSeries_majProd skip N j).1 (isNonnegRealSeries_majProd skip N j).2]
      exact Real.mul_le_mul_of_nonneg_right (coeff_dom_prodPoly skip N j) (real_pow_nonneg hr j)
    exact Real.le_trans h1 (Real.le_trans (rsum_le_majorant (majProd skip N) hr K) (majProd_majorant_le_exp_r skip N hr))

theorem tendsTo_eval_limProd (skip : Option Nat) (z : C) :
    C.tendsTo (fun N => (prodPoly skip N).eval z) ((limProd skip).eval z) := by
  -- For any K, split |eval (limProd) z - eval (prodPoly N) z| into j < K (finite sum → 0) and j ≥ K (tail of expSeries.majorant |z|)!
  intro k
  let r := C.norm z
  have hr : 0 ≤ r := C.norm_nonneg z
  obtain ⟨K0, hK0⟩ := tendsTo_majorant expSeries hr (4 * (k + 1) - 1)
  let K := K0 + 1
  -- Finite sum over j < K converges as N → ∞:
  have hfin_tends : C.tendsTo
      (fun N => csum (fun j => (prodPoly skip N).coeff j * z ^ j) K)
      (csum (fun j => (limProd skip).coeff j * z ^ j) K) := by
    have haux : ∀ P : Nat, C.tendsTo (fun N => csum (fun j => (prodPoly skip N).coeff j * z ^ j) P)
                                     (csum (fun j => (limProd skip).coeff j * z ^ j) P) := by
      intro P
      induction P with
      | zero =>
        intro eps; refine ⟨0, fun _ _ => ?_⟩
        change C.norm ((0 : C) - 0) ≤ _; have hz : (0 : C) - 0 = 0 := C.add_neg_cancel 0
        rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
      | succ p ihp =>
        apply C.tendsTo_add ihp
        exact c_tendsTo_mul (C.tendsTo_lim (prodPoly_coeff_cauchy skip p))
          (fun eps => ⟨0, fun _ _ => by have hz : z ^ p - z ^ p = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
    exact haux K
  -- Wait: for tail j ≥ K, |(limProd skip).coeff j| ≤ lim_N M_N j, and ∑_{j ≥ K} (lim_N M_N j) * r^j
  -- might not be bounded by tail of expSeries.majorant r unless M_N j ≤ expSeries.coeff j!
  -- GOOD CATCH! M_N(r) ≤ exp(r) does NOT mean M_{N,j} ≤ 1/j! term-by-term!
  -- Instead, bound tail of M_∞(r) directly: rsum (j => M_∞ j * r^j) K → M_∞(r), so pick K large enough that
  -- M_∞(r) - rsum (j => M_∞ j * r^j) K ≤ 1/(4(k+1))!
  -- Because for every N, M_{N,j} ≤ M_{∞,j}, so the tail ∑_{j≥K} M_{N,j} r^j ≤ ∑_{j≥K} M_{∞,j} r^j ≤ 1/(4(k+1)) UNIFORMLY IN N!!
  -- Let's define M_inf : Entire1 with coeff j = C.ofReal (Real.lim (fun N => ((majProd skip N).coeff j).re))!
  have hM_cauchy : ∀ j, Real.isCauchy (fun N => ((majProd skip N).coeff j).re) := fun j => by
    apply Real.monotone_bounded_cauchy
    · intro N; exact (prodPoly_step_dom skip N j).1
    · refine ⟨expSeries.majorant 1, fun N => ?_⟩
      have h1 := rsum_le_majorant (majProd skip N) Real.zero_lt_one.1 (j + 1)
      have hterm : ((majProd skip N).coeff j).re ≤ rsum (fun i => C.norm ((majProd skip N).coeff i) * (1 : Real) ^ i) (j + 1) := by
        have hnn := rsum_nonneg (fun i => Real.mul_nonneg (C.norm_nonneg ((majProd skip N).coeff i)) (real_pow_nonneg Real.zero_lt_one.1 i)) j
        have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
        change _ ≤ rsum _ j + C.norm ((majProd skip N).coeff j) * (1 : Real) ^ j
        rw [h1p j, Real.mul_one, norm_of_nonnegReal (isNonnegRealSeries_majProd skip N j).1 (isNonnegRealSeries_majProd skip N j).2]
        have := Real.add_le_add_right hnn ((majProd skip N).coeff j).re; rwa [Real.zero_add] at this
      exact Real.le_trans hterm (Real.le_trans h1 (majProd_majorant_le_exp_r skip N Real.zero_lt_one.1))
  let Minf : Entire1 :=
    { coeff := fun j => C.ofReal (Real.lim (fun N => ((majProd skip N).coeff j).re))
      conv := fun s hs => by
        refine ⟨expSeries.majorant s, fun P => ?_⟩
        have ht : Real.tendsTo (fun N => rsum (fun j => C.norm ((majProd skip N).coeff j) * s ^ j) P)
                               (rsum (fun j => C.norm (C.ofReal (Real.lim (fun N => ((majProd skip N).coeff j).re))) * s ^ j) P) := by
          induction P with
          | zero => exact Real.tendsTo_const 0
          | succ p ihp =>
            apply Real.tendsTo_add ihp
            have hnn_lim : 0 ≤ Real.lim (fun N => ((majProd skip N).coeff p).re) :=
              Real.tendsTo_le (Real.tendsTo_const 0) (Real.tendsTo_lim (hM_cauchy p)) (fun N => (isNonnegRealSeries_majProd skip N p).2)
            have heq : (fun N => C.norm ((majProd skip N).coeff p) * s ^ p) =
                       (fun N => ((majProd skip N).coeff p).re * s ^ p) := by
              funext N; rw [norm_of_nonnegReal (isNonnegRealSeries_majProd skip N p).1 (isNonnegRealSeries_majProd skip N p).2]
            change Real.tendsTo (fun N => C.norm ((majProd skip N).coeff p) * s ^ p)
                                (C.norm (C.ofReal (Real.lim (fun N => ((majProd skip N).coeff p).re))) * s ^ p)
            rw [C.norm_ofReal, Real.abs_of_nonneg hnn_lim, heq]
            exact Real.tendsTo_mul (Real.tendsTo_lim (hM_cauchy p)) (Real.tendsTo_const (s ^ p))
        exact Real.tendsTo_le ht (Real.tendsTo_const (expSeries.majorant s))
          (fun N => Real.le_trans (rsum_le_majorant (majProd skip N) hs P) (majProd_majorant_le_exp_r skip N hs)) }
  have hM_le_inf : ∀ N j, ((majProd skip N).coeff j).re ≤ C.norm (Minf.coeff j) := fun N j => by
    have hnn_lim : 0 ≤ Real.lim (fun n => ((majProd skip n).coeff j).re) :=
      Real.tendsTo_le (Real.tendsTo_const 0) (Real.tendsTo_lim (hM_cauchy j)) (fun n => (isNonnegRealSeries_majProd skip n j).2)
    change _ ≤ C.norm (C.ofReal (Real.lim (fun n => ((majProd skip n).coeff j).re)))
    rw [C.norm_ofReal, Real.abs_of_nonneg hnn_lim]
    have ht_sh : Real.tendsTo (fun m => ((majProd skip (N + m)).coeff j).re) (Real.lim (fun n => ((majProd skip n).coeff j).re)) := fun eps => by
      obtain ⟨M0, hM0⟩ := Real.tendsTo_lim (hM_cauchy j) eps; exact ⟨M0, fun m hm => hM0 (N + m) (by omega)⟩
    apply Real.tendsTo_le (Real.tendsTo_const _) ht_sh
    intro m; induction m with
    | zero => rw [Nat.add_zero]; exact Real.le_refl _
    | succ m ihm => exact Real.le_trans ihm (prodPoly_step_dom skip (N + m) j).1
  have hlim_le_inf : ∀ j, C.norm ((limProd skip).coeff j) ≤ C.norm (Minf.coeff j) := fun j => by
    have h1 := C.tendsTo_norm (C.tendsTo_lim (prodPoly_coeff_cauchy skip j))
    exact Real.tendsTo_le h1 (Real.tendsTo_const _) (fun N => Real.le_trans (coeff_dom_prodPoly skip N j) (hM_le_inf N j))
  obtain ⟨P0, hP0⟩ := tendsTo_majorant Minf hr (4 * (k + 1) - 1)
  let P := P0 + 1
  have htail_P : Minf.majorant r - rsum (fun j => C.norm (Minf.coeff j) * r ^ j) P ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
    have h := hP0 P (by omega)
    have hnn := Real.sub_nonneg.mpr (rsum_le_majorant Minf hr P)
    rw [Real.abs_sub_comm, Real.abs_of_nonneg hnn] at h; exact h
  -- Finite sum over j < P converges as N → ∞!
  have hfinP : C.tendsTo
      (fun N => csum (fun j => (prodPoly skip N).coeff j * z ^ j) P)
      (csum (fun j => (limProd skip).coeff j * z ^ j) P) := by
    have haux : ∀ Q : Nat, C.tendsTo (fun N => csum (fun j => (prodPoly skip N).coeff j * z ^ j) Q)
                                     (csum (fun j => (limProd skip).coeff j * z ^ j) Q) := by
      intro Q; induction Q with
      | zero =>
        intro eps; refine ⟨0, fun _ _ => ?_⟩
        change C.norm ((0 : C) - 0) ≤ _; have hz : (0 : C) - 0 = 0 := C.add_neg_cancel 0
        rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
      | succ p ihp =>
        apply C.tendsTo_add ihp
        exact c_tendsTo_mul (C.tendsTo_lim (prodPoly_coeff_cauchy skip p))
          (fun eps => ⟨0, fun _ _ => by have hz : z ^ p - z ^ p = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
    exact haux P
  obtain ⟨N0, hN0⟩ := hfinP (2 * (k + 1) - 1)
  refine ⟨N0, fun N hN => ?_⟩
  -- |eval (prodPoly N) z - eval (limProd) z| ≤ |eval (prodPoly N) z - csum_P (prodPoly N)| + |csum_P (prodPoly N) - csum_P (limProd)| + |csum_P (limProd) - eval (limProd) z|
  let SP_N := csum (fun j => (prodPoly skip N).coeff j * z ^ j) P
  let SP_inf := csum (fun j => (limProd skip).coeff j * z ^ j) P
  have htri : C.norm ((prodPoly skip N).eval z - (limProd skip).eval z) ≤
              (C.norm ((prodPoly skip N).eval z - SP_N) + C.norm (SP_inf - (limProd skip).eval z)) +
              C.norm (SP_N - SP_inf) := by
    have t1 := C.norm_sub_triangle ((prodPoly skip N).eval z) SP_N ((limProd skip).eval z)
    have t2 := C.norm_sub_triangle SP_N SP_inf ((limProd skip).eval z)
    have h := Real.le_trans t1 (Real.add_le_add_left t2 _)
    rw [← Real.add_assoc, Real.add_assoc (C.norm ((prodPoly skip N).eval z - SP_N)),
        Real.add_comm (C.norm (SP_N - SP_inf)), ← Real.add_assoc] at h
    exact h
  have htail_bound : ∀ (f : Entire1), (∀ j, C.norm (f.coeff j) ≤ C.norm (Minf.coeff j)) →
      C.norm (f.eval z - csum (fun j => f.coeff j * z ^ j) P) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
    intro f hf_le
    have hts := tendsTo_eval f z
    have ht_diff : Real.tendsTo (fun L => C.norm (csum (fun j => f.coeff j * z ^ j) (P + L) - csum (fun j => f.coeff j * z ^ j) P))
                                (C.norm (f.eval z - csum (fun j => f.coeff j * z ^ j) P)) := by
      have hsh : C.tendsTo (fun L => csum (fun j => f.coeff j * z ^ j) (P + L) - csum (fun j => f.coeff j * z ^ j) P)
                           (f.eval z - csum (fun j => f.coeff j * z ^ j) P) := by
        exact C.tendsTo_add (fun eps => by obtain ⟨M1, hM1⟩ := hts eps; exact ⟨M1, fun L hL => hM1 (P + L) (by omega)⟩)
                            (fun eps => ⟨0, fun _ _ => by
                              let v := -(csum (fun j => f.coeff j * z ^ j) P)
                              change C.norm (v - v) ≤ Real.ofQ (Q.invNat eps)
                              have hz : v - v = 0 := C.add_neg_cancel v
                              rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
      exact C.tendsTo_norm hsh
    apply Real.tendsTo_le ht_diff (Real.tendsTo_const _)
    intro L
    have h1 := norm_csum_sub_le (fun j => f.coeff j * z ^ j) (show P ≤ P + L by omega)
    have hdiff_le : ∀ (u v : Nat → Real), (∀ j, u j ≤ v j) → ∀ a b, a ≤ b → rsum u b - rsum u a ≤ rsum v b - rsum v a := by
      intro u v huv a b hab
      induction hab with
      | refl => rw [Real.sub_eq_add_neg, Real.add_neg_cancel, Real.sub_eq_add_neg, Real.add_neg_cancel]; exact Real.le_refl 0
      | @step q _ ihq =>
        have hlu : rsum u (q + 1) - rsum u a = (rsum u q - rsum u a) + u q := by
          change (rsum u q + u q) + -(rsum u a) = (rsum u q + -(rsum u a)) + u q
          rw [Real.add_assoc, Real.add_comm (u q), ← Real.add_assoc]
        have hlv : rsum v (q + 1) - rsum v a = (rsum v q - rsum v a) + v q := by
          change (rsum v q + v q) + -(rsum v a) = (rsum v q + -(rsum v a)) + v q
          rw [Real.add_assoc, Real.add_comm (v q), ← Real.add_assoc]
        rw [hlu, hlv]; exact Real.add_le_add ihq (huv q)
    have h2 := hdiff_le (fun j => C.norm (f.coeff j * z ^ j)) (fun j => C.norm (Minf.coeff j) * r ^ j)
      (fun j => by rw [C.norm_mul, C.norm_pow]; exact Real.mul_le_mul_of_nonneg_right (hf_le j) (real_pow_nonneg hr j)) P (P + L) (by omega)
    have h3 : rsum (fun j => C.norm (Minf.coeff j) * r ^ j) (P + L) - rsum (fun j => C.norm (Minf.coeff j) * r ^ j) P ≤
              Minf.majorant r - rsum (fun j => C.norm (Minf.coeff j) * r ^ j) P :=
      Real.add_le_add_right (rsum_le_majorant Minf hr (P + L)) _
    exact Real.le_trans h1 (Real.le_trans h2 (Real.le_trans h3 htail_P))
  have hb1 := htail_bound (prodPoly skip N) (fun j => Real.le_trans (coeff_dom_prodPoly skip N j) (hM_le_inf N j))
  have hb2 : C.norm (SP_inf - (limProd skip).eval z) ≤ Real.ofQ (Q.invNat (4 * (k + 1) - 1)) := by
    rw [C.norm_sub_comm]; exact htail_bound (limProd skip) hlim_le_inf
  have hb3 := hN0 N hN
  have hsum_inv : (Real.ofQ (Q.invNat (4 * (k + 1) - 1)) + Real.ofQ (Q.invNat (4 * (k + 1) - 1))) +
                  Real.ofQ (Q.invNat (2 * (k + 1) - 1)) ≤ Real.ofQ (Q.invNat k) := by
    rw [← Real.ofQ_add, ← Real.ofQ_add, Real.ofQ_le_iff]
    have h4 : 4 * (k + 1) - 1 + 1 = 4 * (k + 1) := Nat.sub_add_cancel (by omega)
    have h2 : 2 * (k + 1) - 1 + 1 = 2 * (k + 1) := Nat.sub_add_cancel (by omega)
    let r4 := 4 * (k + 1) - 1 + 1
    let r2 := 2 * (k + 1) - 1 + 1
    change (((1 * (r4 : Int) + 1 * (r4 : Int)) * (r2 : Int) + 1 * ((r4 * r4 : Nat) : Int)) * ((k + 1 : Nat) : Int)) ≤
           1 * (((r4 * r4) * r2 : Nat) : Int)
    have hr4 : r4 = 4 * (k + 1) := h4
    have hr2 : r2 = 2 * (k + 1) := h2
    rw [hr4, hr2]; simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]; grind
  exact Real.le_trans htri (Real.le_trans (Real.add_le_add (Real.add_le_add hb1 hb2) hb3) hsum_inv)

/-! ### hFunc, PFunc, Factorization, and Nonvanishing of P_m(a_m) -/

noncomputable def hFunc : Entire1 := limProd none
noncomputable def PFunc (m : Nat) : Entire1 := limProd (some m)

theorem prodPoly_factor (m N : Nat) (hN : m < N) (w : C) :
    (prodPoly none N).eval w = ((linFactor m).pow (m + 1)).eval w * (prodPoly (some m) N).eval w := by
  induction N with
  | zero => omega
  | succ k ihk =>
    by_cases hkm : k = m
    · subst hkm
      have hnone : prodPoly none (k + 1) = mul (prodPoly none k) ((linFactor k).pow (k + 1)) := by
        change (if none = some k then prodPoly none k else mul (prodPoly none k) ((linFactor k).pow (k + 1))) = _
        simp
      have hsome : prodPoly (some k) (k + 1) = prodPoly (some k) k := by
        change (if some k = some k then prodPoly (some k) k else mul (prodPoly (some k) k) ((linFactor k).pow (k + 1))) = _
        simp
      have heq_prev : ∀ p, p ≤ k → prodPoly none p = prodPoly (some k) p := by
        intro p hp
        induction p with
        | zero => rfl
        | succ q ihq =>
          have hne : some k ≠ some q := by intro h; injection h; omega
          change (if none = some q then prodPoly none q else mul (prodPoly none q) ((linFactor q).pow (q + 1))) =
                 (if some k = some q then prodPoly (some k) q else mul (prodPoly (some k) q) ((linFactor q).pow (q + 1)))
          simp [hne, ihq (by omega)]
      rw [hnone, hsome, eval_mul, heq_prev k (Nat.le_refl k), C.mul_comm]
    · have hlt : m < k := by omega
      have hnone : prodPoly none (k + 1) = mul (prodPoly none k) ((linFactor k).pow (k + 1)) := by
        change (if none = some k then prodPoly none k else mul (prodPoly none k) ((linFactor k).pow (k + 1))) = _
        simp
      have hsome : prodPoly (some m) (k + 1) = mul (prodPoly (some m) k) ((linFactor k).pow (k + 1)) := by
        have hne : some m ≠ some k := by intro h; injection h; omega
        change (if some m = some k then prodPoly (some m) k else mul (prodPoly (some m) k) ((linFactor k).pow (k + 1))) = _
        simp [hne]
      rw [hnone, hsome, eval_mul, eval_mul, ihk hlt, C.mul_assoc]

theorem hFunc_factor (m : Nat) (w : C) :
    hFunc.eval w = ((linFactor m).pow (m + 1)).eval w * (PFunc m).eval w := by
  have ht1 : C.tendsTo (fun L => (prodPoly none (m + 1 + L)).eval w) (hFunc.eval w) := fun eps => by
    obtain ⟨N, hN⟩ := tendsTo_eval_limProd none w eps; exact ⟨N, fun L hL => hN (m + 1 + L) (by omega)⟩
  have ht2 : C.tendsTo (fun L => ((linFactor m).pow (m + 1)).eval w * (prodPoly (some m) (m + 1 + L)).eval w)
                       (((linFactor m).pow (m + 1)).eval w * (PFunc m).eval w) := by
    apply c_tendsTo_mul
      (fun eps => ⟨0, fun _ _ => by have hz : ((linFactor m).pow (m + 1)).eval w - ((linFactor m).pow (m + 1)).eval w = 0 := C.add_neg_cancel _; rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1⟩)
    intro eps; obtain ⟨N, hN⟩ := tendsTo_eval_limProd (some m) w eps; exact ⟨N, fun L hL => hN (m + 1 + L) (by omega)⟩
  have heq : (fun L => (prodPoly none (m + 1 + L)).eval w) =
             (fun L => ((linFactor m).pow (m + 1)).eval w * (prodPoly (some m) (m + 1 + L)).eval w) := by
    funext L; exact prodPoly_factor m (m + 1 + L) (by omega) w
  rw [heq] at ht1
  exact C.tendsTo_unique ht1 ht2

-- Bernoulli's inequality: for 0 ≤ x ≤ 1, 1 - n * x ≤ (1 - x)^n
theorem real_bernoulli {x : Real} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (n : Nat) :
    1 - Real.ofNat n * x ≤ (1 - x) ^ n := by
  induction n with
  | zero =>
    change 1 - 0 * x ≤ 1
    rw [Real.zero_mul, Real.sub_eq_add_neg]
    have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
    rw [h0, Real.add_zero]; exact Real.le_refl 1
  | succ n ih =>
    have h1x : 0 ≤ 1 - x := Real.sub_nonneg.mpr hx1
    have hmul := Real.mul_le_mul_of_nonneg_right ih h1x
    change _ ≤ (1 - x) ^ n * (1 - x)
    apply Real.le_trans _ hmul
    -- (1 - n*x)*(1 - x) = 1 - (n+1)*x + n*x^2 ≥ 1 - (n+1)*x!
    have hexp : (1 - Real.ofNat n * x) * (1 - x) = (1 - Real.ofNat (n + 1) * x) + Real.ofNat n * (x * x) := by
      rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
          Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.one_mul, Real.mul_one,
          Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_neg, real_ofNat_add n 1, Real.right_distrib]
      change 1 + -(Real.ofNat n * x) + (-(1 * x) + Real.ofNat n * x * x) = 1 + -(Real.ofNat n * x + 1 * x) + Real.ofNat n * (x * x)
      rw [Real.one_mul, C.neg_add_real, Real.mul_assoc (Real.ofNat n)]
      rw [Real.add_assoc 1 (-(Real.ofNat n * x)), ← Real.add_assoc (-(Real.ofNat n * x)) (-x), ← Real.add_assoc 1]
    rw [hexp]
    have hnn := Real.mul_nonneg (real_ofNat_nonneg n) (Real.mul_nonneg hx0 hx0)
    have := Real.add_le_add_left hnn (1 - Real.ofNat (n + 1) * x)
    rwa [Real.add_zero] at this

theorem PFunc_eval_norm_ge_half (m : Nat) :
    Real.half ≤ C.norm ((PFunc m).eval (C.ofNat (aSeq m))) := by
  let am := C.ofNat (aSeq m)
  have ht := C.tendsTo_norm (tendsTo_eval_limProd (some m) am)
  -- Show ∀ N, C.norm ((prodPoly (some m) N).eval am) ≥ 1 - rsum (k => if m < k then half^(k+1) else 0) N ≥ half!
  -- Actually even simpler: split into k < m (norm ≥ 1) and k > m (real factor ≥ 1 - half^(k+1))!
  have hge_before : ∀ N, N ≤ m → 1 ≤ C.norm ((prodPoly (some m) N).eval am) := by
    intro N hN
    induction N with
    | zero => change 1 ≤ C.norm ((const 1).eval am); rw [eval_const, C.norm_one]; exact Real.le_refl 1
    | succ k ihk =>
      have hne : some m ≠ some k := by intro h; injection h; omega
      have hstep : prodPoly (some m) (k + 1) = mul (prodPoly (some m) k) ((linFactor k).pow (k + 1)) := by
        change (if some m = some k then prodPoly (some m) k else mul (prodPoly (some m) k) ((linFactor k).pow (k + 1))) = _
        simp [hne]
      rw [hstep, eval_mul, eval_pow, C.norm_mul, C.norm_pow, eval_linFactor]
      -- Since k < m, aSeq m / aSeq k ≥ 4 > 2, so |1 - aSeq m / aSeq k| = aSeq m / aSeq k - 1 ≥ 1!
      have hfac_ge1 : 1 ≤ C.norm (1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * am) := by
        have hratio : Real.ofNat 2 ≤ Real.inv (Real.ofNat (aSeq k)) * Real.ofNat (aSeq m) := by
          have h2 : 2 * aSeq k ≤ aSeq m := by
            unfold aSeq
            have hlt : (k + 1) * (k + 1) + 1 ≤ (m + 1) * (m + 1) := by
              have hkm : k + 1 ≤ m := by omega
              have hsq := Nat.mul_le_mul hkm hkm
              have hmm : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by grind
              omega
            have h4 : 4 * 4 ^ ((k + 1) * (k + 1)) ≤ 4 ^ ((m + 1) * (m + 1)) := by
              have := nat_pow_mono_exp (a := 4) (by omega) hlt
              change 4 ^ ((k + 1) * (k + 1)) * 4 ≤ _ at this
              omega
            omega
          have h2r : Real.ofNat 2 * Real.ofNat (aSeq k) ≤ Real.ofNat (aSeq m) := by
            rw [← real_ofNat_mul]; exact (Real.ofQ_le_iff _ _).mpr (by
              have := Int.ofNat_le.mpr h2; change ((2 * aSeq k : Nat) : Int) * 1 ≤ ((aSeq m : Nat) : Int) * 1; omega)
          have hinv := Real.inv_pos (real_ofNat_pos (aSeq_pos k))
          have hmul := Real.mul_le_mul_of_nonneg_left hinv.1 h2r
          rw [← Real.mul_assoc, Real.mul_comm (Real.inv (Real.ofNat (aSeq k))) (Real.ofNat 2), Real.mul_assoc,
              Real.inv_mul_cancel (real_ofNat_pos (aSeq_pos k)).2.symm, Real.mul_one] at hmul
          exact hmul
        have heq_c : 1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * am =
                     C.ofReal (1 - Real.inv (Real.ofNat (aSeq k)) * Real.ofNat (aSeq m)) := by
          apply C.ext
          · change 1 + -(Real.inv (Real.ofNat (aSeq k)) * Real.ofNat (aSeq m) - 0 * 0) = _
            rw [Real.mul_zero, Real.sub_eq_add_neg (Real.inv _ * _)]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]; rfl
          · change 0 + -(Real.inv (Real.ofNat (aSeq k)) * 0 + 0 * Real.ofNat (aSeq m)) = 0
            rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
        rw [heq_c, C.norm_ofReal, Real.abs_sub_comm]
        have hsub_ge1 : 1 ≤ Real.inv (Real.ofNat (aSeq k)) * Real.ofNat (aSeq m) - 1 := by
          have := Real.add_le_add_right hratio (-1)
          have h21 : Real.ofNat 2 + -1 = 1 := by
            rw [real_ofNat_add 1 1]; change (1 + 1) + -1 = 1; rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero]
          rwa [h21] at this
        rw [Real.abs_of_nonneg (Real.le_trans Real.zero_lt_one.1 hsub_ge1)]
        exact hsub_ge1
      have hpow_ge1 : 1 ≤ C.norm (1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * am) ^ (k + 1) := by
        have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
        rw [← h1p (k + 1)]
        exact real_pow_mono Real.zero_lt_one.1 hfac_ge1 (k + 1)
      have hmul := Real.mul_le_mul_of_nonneg_right (ihk (by omega)) (Real.le_trans Real.zero_lt_one.1 hpow_ge1)
      rw [Real.one_mul] at hmul
      exact Real.le_trans hpow_ge1 hmul
  -- For N > m: prove C.norm ((prodPoly (some m) N).eval am) ≥ 1 - rsum (j => half^(m+2+j)) (N - m - 1) ≥ half!
  have hge_after : ∀ L : Nat, 1 - rsum (fun j => Real.half ^ (m + 2 + j)) L ≤
                              C.norm ((prodPoly (some m) (m + 1 + L)).eval am) := by
    intro L
    induction L with
    | zero =>
      rw [rsum, Nat.add_zero, Real.sub_eq_add_neg]
      have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
      rw [h0, Real.add_zero]
      have hskip : prodPoly (some m) (m + 1) = prodPoly (some m) m := by
        change (if some m = some m then prodPoly (some m) m else mul (prodPoly (some m) m) ((linFactor m).pow (m + 1))) = _
        simp
      rw [hskip]; exact hge_before m (Nat.le_refl m)
    | succ l ihl =>
      have hidx : m + 1 + (l + 1) = (m + 1 + l) + 1 := by omega
      rw [hidx]
      let k := m + 1 + l
      have hmk : m < k := by omega
      have hne : some m ≠ some k := by intro h; injection h; omega
      have hstep : prodPoly (some m) (k + 1) = mul (prodPoly (some m) k) ((linFactor k).pow (k + 1)) := by
        change (if some m = some k then prodPoly (some m) k else mul (prodPoly (some m) k) ((linFactor k).pow (k + 1))) = _
        simp [hne]
      rw [hstep, eval_mul, eval_pow, C.norm_mul, C.norm_pow, eval_linFactor]
      let x := Real.ofNat (aSeq m) * Real.inv (Real.ofNat (aSeq k))
      have hx0 : 0 ≤ x := Real.mul_nonneg (real_ofNat_nonneg _) (Real.inv_pos (real_ofNat_pos (aSeq_pos k))).1
      have hkx_le : Real.ofNat (k + 1) * x ≤ Real.half ^ (k + 1) := aSeq_tail_le_half_pow hmk
      have hhalf_le1 : Real.half ^ (k + 1) ≤ 1 := by
        have h1p : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
        rw [← h1p (k + 1)]
        have hh1 : Real.half ≤ 1 := by
          have := Real.add_le_add_left Real.half_pos.1 Real.half
          rwa [Real.add_zero, Real.half_add_half] at this
        exact real_pow_mono Real.half_pos.1 hh1 (k + 1)
      have hx1 : x ≤ 1 := by
        have h1 : x ≤ Real.ofNat (k + 1) * x := by
          have hge1 : (1 : Real) ≤ Real.ofNat (k + 1) := (Real.ofQ_le_iff _ _).mpr (by change (1 : Int) * 1 ≤ ((k + 1 : Nat) : Int) * 1; omega)
          have := Real.mul_le_mul_of_nonneg_right hge1 hx0; rwa [Real.one_mul] at this
        exact Real.le_trans h1 (Real.le_trans hkx_le hhalf_le1)
      have hnorm_fac : C.norm (1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * am) = 1 - x := by
        have heq_c : 1 - C.ofReal (Real.inv (Real.ofNat (aSeq k))) * am = C.ofReal (1 - x) := by
          apply C.ext
          · change 1 + -(Real.inv (Real.ofNat (aSeq k)) * Real.ofNat (aSeq m) - 0 * 0) = 1 + -(Real.ofNat (aSeq m) * Real.inv (Real.ofNat (aSeq k)))
            rw [Real.mul_zero, Real.sub_eq_add_neg (Real.inv _ * _), Real.mul_comm (Real.inv _)]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
          · change 0 + -(Real.inv (Real.ofNat (aSeq k)) * 0 + 0 * Real.ofNat (aSeq m)) = 0
            rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
            have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
            rw [h0, Real.add_zero]
        rw [heq_c, C.norm_ofReal, Real.abs_of_nonneg (Real.sub_nonneg.mpr hx1)]
      rw [hnorm_fac]
      -- By Bernoulli: (1 - x)^(k+1) ≥ 1 - (k+1)*x ≥ 1 - half^(k+1) ≥ 0
      have hbern : 1 - Real.half ^ (k + 1) ≤ (1 - x) ^ (k + 1) :=
        Real.le_trans (Real.add_le_add_left (Real.neg_le_neg hkx_le) 1) (real_bernoulli hx0 hx1 (k + 1))
      have h1h_nn : 0 ≤ 1 - Real.half ^ (k + 1) := Real.sub_nonneg.mpr hhalf_le1
      -- Show 1 - rsum (j => half^(m+2+j)) l ≥ 0:
      have hrsum_le_half : ∀ P, rsum (fun j => Real.half ^ (m + 2 + j)) P ≤ Real.half := by
        intro P
        have hfac : rsum (fun j => Real.half ^ (m + 2 + j)) P = Real.half ^ (m + 2) * rsum (fun j => Real.half ^ j) P := by
          rw [← rsum_mul_left]; congr 1; funext j
          have hpa : ∀ a b : Nat, Real.half ^ (a + b) = Real.half ^ a * Real.half ^ b := fun a b => by
            induction b with | zero => exact (Real.mul_one _).symm | succ b ihb =>
              change Real.half ^ (a + b) * Real.half = Real.half ^ a * (Real.half ^ b * Real.half); rw [ihb, Real.mul_assoc]
          exact hpa (m + 2) j
        rw [hfac]
        have h1 := Real.mul_le_mul_of_nonneg_left (Real.half_pow_nonneg (m + 2)) (rsum_half_pow_le_two P)
        have hm2 : Real.half ^ (m + 2) * Real.ofNat 2 = Real.half ^ (m + 1) := by
          change Real.half ^ (m + 1) * Real.half * Real.ofNat 2 = Real.half ^ (m + 1)
          have hh2 : Real.half * Real.ofNat 2 = 1 := by
            rw [Real.mul_comm]
            change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
            rw [← Real.ofQ_mul]
            apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
            refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
            change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
          rw [Real.mul_assoc, hh2, Real.mul_one]
        rw [hm2] at h1
        have hm1_le : Real.half ^ (m + 1) ≤ Real.half := by
          have hh1 : Real.half ≤ 1 := by
            have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this
          have h1p : Real.half ^ m ≤ 1 := by
            have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
            rw [← h1pow m]; exact real_pow_mono Real.half_pos.1 hh1 m
          change Real.half ^ m * Real.half ≤ Real.half
          have := Real.mul_le_mul_of_nonneg_right h1p Real.half_pos.1; rwa [Real.one_mul] at this
        exact Real.le_trans h1 hm1_le
      have hS_nn : 0 ≤ 1 - rsum (fun j => Real.half ^ (m + 2 + j)) l := by
        have hh1 : Real.half ≤ 1 := by
          have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this
        exact Real.sub_nonneg.mpr (Real.le_trans (hrsum_le_half l) hh1)
      -- Weierstrass step: (1 - S) * (1 - y) = 1 - (S + y) + S * y ≥ 1 - (S + y)!
      have hweier : 1 - (rsum (fun j => Real.half ^ (m + 2 + j)) l + Real.half ^ (k + 1)) ≤
                    (1 - rsum (fun j => Real.half ^ (m + 2 + j)) l) * (1 - Real.half ^ (k + 1)) := by
        let S := rsum (fun j => Real.half ^ (m + 2 + j)) l
        let y := Real.half ^ (k + 1)
        have hS0 : 0 ≤ S := rsum_nonneg (fun j => Real.half_pow_nonneg _) l
        have hy0 : 0 ≤ y := Real.half_pow_nonneg (k + 1)
        have hexp : (1 - S) * (1 - y) = (1 - (S + y)) + S * y := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
              Real.left_distrib, Real.right_distrib, Real.right_distrib, Real.one_mul, Real.mul_one,
              Real.neg_mul, Real.mul_neg, Real.mul_neg, Real.neg_neg, C.neg_add_real, Real.one_mul]
          rw [Real.add_assoc 1 (-S), ← Real.add_assoc (-S) (-y), ← Real.add_assoc 1]
        rw [hexp]
        have := Real.add_le_add_left (Real.mul_nonneg hS0 hy0) (1 - (S + y)); rwa [Real.add_zero] at this
      have hk_eq : k + 1 = m + 2 + l := by omega
      change 1 - (rsum (fun j => Real.half ^ (m + 2 + j)) l + Real.half ^ (m + 2 + l)) ≤ _
      rw [← hk_eq]
      exact Real.le_trans hweier (Real.le_trans
        (Real.mul_le_mul_of_nonneg_right ihl h1h_nn)
        (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hbern))
  -- Pass to limit L → ∞!
  have ht_sh : Real.tendsTo (fun L => C.norm ((prodPoly (some m) (m + 1 + L)).eval am)) (C.norm ((PFunc m).eval am)) := fun eps => by
    obtain ⟨N, hN⟩ := ht eps; exact ⟨N, fun L hL => hN (m + 1 + L) (by omega)⟩
  apply Real.tendsTo_le (Real.tendsTo_const Real.half) ht_sh
  intro L
  have h1 := hge_after L
  have hsum_le : rsum (fun j => Real.half ^ (m + 2 + j)) L ≤ Real.half := by
    have hfac : rsum (fun j => Real.half ^ (m + 2 + j)) L = Real.half ^ (m + 2) * rsum (fun j => Real.half ^ j) L := by
      rw [← rsum_mul_left]; congr 1; funext j
      have hpa : ∀ a b : Nat, Real.half ^ (a + b) = Real.half ^ a * Real.half ^ b := fun a b => by
        induction b with | zero => exact (Real.mul_one _).symm | succ b ihb =>
          change Real.half ^ (a + b) * Real.half = Real.half ^ a * (Real.half ^ b * Real.half); rw [ihb, Real.mul_assoc]
      exact hpa (m + 2) j
    rw [hfac]
    have hbd := Real.mul_le_mul_of_nonneg_left (Real.half_pow_nonneg (m + 2)) (rsum_half_pow_le_two L)
    have hm2 : Real.half ^ (m + 2) * Real.ofNat 2 = Real.half ^ (m + 1) := by
      change Real.half ^ (m + 1) * Real.half * Real.ofNat 2 = Real.half ^ (m + 1)
      have hh2 : Real.half * Real.ofNat 2 = 1 := by
        rw [Real.mul_comm]
        change Real.ofQ (Q.ofNat 2) * Real.ofQ ⟨1, 2, by omega⟩ = Real.ofQ (Q.ofNat 1)
        rw [← Real.ofQ_mul]
        apply Quotient.sound; apply RegSeq.eq_of_approx; intro r
        refine ⟨0, fun _ _ => Q.le_trans (Real.q_abs_sub_zero ?_) (Q.invNat_nonneg r)⟩
        change (2 * 1 : Int) * 1 = 1 * ((1 * 2 : Nat) : Int); omega
      rw [Real.mul_assoc, hh2, Real.mul_one]
    rw [hm2] at hbd
    have hm1_le : Real.half ^ (m + 1) ≤ Real.half := by
      have hh1 : Real.half ≤ 1 := by
        have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this
      have h1p : Real.half ^ m ≤ 1 := by
        have h1pow : ∀ n : Nat, (1 : Real) ^ n = 1 := fun n => by induction n with | zero => rfl | succ n ihn => change (1 : Real) ^ n * 1 = 1; rw [ihn, Real.mul_one]
        rw [← h1pow m]; exact real_pow_mono Real.half_pos.1 hh1 m
      change Real.half ^ m * Real.half ≤ Real.half
      have := Real.mul_le_mul_of_nonneg_right h1p Real.half_pos.1; rwa [Real.one_mul] at this
    exact Real.le_trans hbd hm1_le
  have h2 : Real.half ≤ 1 - rsum (fun j => Real.half ^ (m + 2 + j)) L := by
    have := Real.add_le_add_left (Real.neg_le_neg hsum_le) 1
    have h1h : 1 + -Real.half = Real.half := by
      have := congrArg (· + -Real.half) Real.half_add_half
      rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at this; exact this.symm
    rwa [h1h] at this
  exact Real.le_trans h2 h1

theorem hFunc_shift_order (m : Nat) :
    (∀ j, j < m + 1 → (hFunc.shift (C.ofNat (aSeq m))).coeff j = 0) ∧
    (hFunc.shift (C.ofNat (aSeq m))).coeff (m + 1) ≠ 0 := by
  let am := C.ofNat (aSeq m)
  -- Define monomial series M(t) = (-1/a_m * t)^(m+1) = ((linFactor m).shift am)^(m+1)
  -- Since (linFactor m).eval (am + t) = 1 - (1/a_m)*(a_m + t) = -(1/a_m) * t!
  let c := -(C.ofReal (Real.inv (Real.ofNat (aSeq m))))
  have hc_ne : c ≠ 0 := by
    intro hz
    have hnorm : C.norm c = 0 := C.norm_eq_zero.mpr hz
    rw [C.norm_neg, C.norm_ofReal, Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (aSeq_pos m))).1] at hnorm
    exact (Real.inv_pos (real_ofNat_pos (aSeq_pos m))).2 hnorm.symm
  let linSh : Entire1 :=
    { coeff := fun j => match j with | 1 => c | _ => 0
      conv := fun r hr => by
        refine ⟨C.norm c * r, fun N => ?_⟩
        cases N with
        | zero => exact Real.mul_nonneg (C.norm_nonneg c) hr
        | succ n =>
          cases n with
          | zero => change 0 + C.norm 0 * 1 ≤ _; rw [C.norm_zero, Real.zero_mul, Real.add_zero]; exact Real.mul_nonneg (C.norm_nonneg c) hr
          | succ p =>
            have hrest : ∀ q, rsum (fun j => C.norm (match j with | 1 => c | _ => 0) * r ^ j) (q + 2) = C.norm c * r := fun q => by
              induction q with
              | zero => change (0 + C.norm 0 * 1) + C.norm c * (1 * r) = _; rw [C.norm_zero, Real.zero_mul, Real.add_zero, Real.zero_add, Real.one_mul]
              | succ q ihq => change rsum _ (q + 2) + C.norm 0 * r ^ (q + 2) = _; rw [ihq, C.norm_zero, Real.zero_mul, Real.add_zero]
            rw [hrest p]; exact Real.le_refl _ }
  have hlinSh_eval : ∀ t, linSh.eval t = (linFactor m).eval (am + t) := fun t => by
    rw [eval_linFactor]
    -- Show linSh.eval t = c * t
    have h1 : linSh.eval t = c * t := by
      apply C.tendsTo_unique (tendsTo_eval linSh t)
      intro eps; refine ⟨2, fun N hN => ?_⟩
      have hsum : ∀ p, csum (fun j => linSh.coeff j * t ^ j) (p + 2) = c * t := fun p => by
        induction p with
        | zero => change (0 + 0 * 1) + c * (1 * t) = c * t; rw [C.zero_mul, C.add_zero, C.zero_add, C.one_mul]
        | succ p ihp => change csum _ (p + 2) + 0 * t ^ (p + 2) = c * t; rw [ihp, C.zero_mul, C.add_zero]
      have hN2 : N = (N - 2) + 2 := by omega
      dsimp only; rw [hN2, hsum (N - 2)]
      have hz : c * t - c * t = 0 := C.add_neg_cancel _
      rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
    rw [h1, C.left_distrib]
    have ham_cancel : C.ofReal (Real.inv (Real.ofNat (aSeq m))) * am = 1 := by
      apply C.ext
      · change Real.inv (Real.ofNat (aSeq m)) * Real.ofNat (aSeq m) - 0 * 0 = 1
        rw [Real.inv_mul_cancel (real_ofNat_pos (aSeq_pos m)).2.symm, Real.mul_zero, Real.sub_eq_add_neg]
        have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
        rw [h0, Real.add_zero]
      · change Real.inv (Real.ofNat (aSeq m)) * 0 + 0 * Real.ofNat (aSeq m) = 0
        rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
    rw [ham_cancel]
    -- 1 - (1 + (1/a_m)*t) = -(1/a_m) * t = c * t!
    have hneg_add : ∀ u v : C, -(u + v) = -u + -v := fun u v => by apply C.ext <;> exact C.neg_add_real _ _
    rw [C.sub_eq_add_neg, hneg_add, ← C.add_assoc, C.add_neg_cancel, C.zero_add]
    have hneg_mul : -(C.ofReal (Real.inv (Real.ofNat (aSeq m))) * t) = (-(C.ofReal (Real.inv (Real.ofNat (aSeq m))))) * t := by
      have h : C.ofReal (Real.inv (Real.ofNat (aSeq m))) * t + (-(C.ofReal (Real.inv (Real.ofNat (aSeq m))))) * t = 0 := by
        rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
      have h2 := congrArg (-(C.ofReal (Real.inv (Real.ofNat (aSeq m))) * t) + ·) h
      rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2.symm
    exact hneg_mul.symm
  -- Therefore hFunc.shift am has the same eval (hence same coeffs!) as (linSh.pow (m+1)).mul ((PFunc m).shift am)!
  have heq_eval : ∀ t, (hFunc.shift am).eval t = ((linSh.pow (m + 1)).mul ((PFunc m).shift am)).eval t := fun t => by
    rw [eval_shift, hFunc_factor m (am + t), eval_mul, eval_pow, eval_pow, hlinSh_eval t, eval_shift]
  have hcoeff_eq := coeff_eq_of_eval_eq _ _ heq_eval
  -- (linSh.pow (m+1)).coeff j = 0 for j < m+1, and = c^(m+1) for j = m+1!
  have hlin_pow : (∀ j, j < m + 1 → (linSh.pow (m + 1)).coeff j = 0) ∧ (linSh.pow (m + 1)).coeff (m + 1) = c ^ (m + 1) := by
    have h1 : ∀ j, j < 1 → linSh.coeff j = 0 := fun j hj => by
      have hj0 : j = 0 := by omega
      rw [hj0]; rfl
    refine ⟨fun j hj => pow_vanish_order linSh h1 (m + 1) j (by omega), ?_⟩
    have haux : ∀ n : Nat, (linSh.pow n).coeff n = c ^ n := by
      intro n
      induction n with
      | zero => rfl
      | succ n ihn =>
        change csum (fun k => (linSh.pow n).coeff k * linSh.coeff (n + 1 - k)) (n + 2) = c ^ n * c
        -- Only k = n gives n + 1 - k = 1!
        have hsum : ∀ p, p ≤ n + 2 → csum (fun k => (linSh.pow n).coeff k * linSh.coeff (n + 1 - k)) p =
                                     if n < p then c ^ n * c else 0 := by
          intro p hp
          induction p with
          | zero => simp [csum]
          | succ q ihq =>
            change csum _ q + (linSh.pow n).coeff q * linSh.coeff (n + 1 - q) = _
            rw [ihq (by omega)]
            by_cases hqn : q = n
            · subst hqn
              have hnot : ¬ (q < q) := by omega
              have hlt : q < q + 1 := by omega
              simp only [hnot, hlt, ite_false, ite_true, C.zero_add]
              have hsub : q + 1 - q = 1 := by omega
              rw [hsub, ihn]; rfl
            · by_cases hlt : q < n
              · have h1' : ¬ (n < q) := by omega
                have h2' : ¬ (n < q + 1) := by omega
                simp only [h1', h2', ite_false, C.zero_add]
                have hge2 : n + 1 - q = (n - q - 1) + 2 := by omega
                rw [hge2]; change _ * 0 = 0; exact C.mul_zero _
              · have h1' : n < q := by omega
                have h2' : n < q + 1 := by omega
                simp only [h1', h2', ite_true]
                have hsub0 : n + 1 - q = 0 := by omega
                rw [hsub0]; change _ + _ * 0 = _; rw [C.mul_zero, C.add_zero]
        have := hsum (n + 2) (Nat.le_refl _)
        simp only [show n < n + 2 by omega, ite_true] at this
        exact this
    exact haux (m + 1)
  constructor
  · intro j hj
    rw [hcoeff_eq j]
    change csum (fun k => (linSh.pow (m + 1)).coeff k * ((PFunc m).shift am).coeff (j - k)) (j + 1) = 0
    have hzero : ∀ p, p ≤ j + 1 → csum (fun k => (linSh.pow (m + 1)).coeff k * ((PFunc m).shift am).coeff (j - k)) p = 0 := by
      intro p hp
      induction p with
      | zero => rfl
      | succ q ihq =>
        change csum _ q + (linSh.pow (m + 1)).coeff q * ((PFunc m).shift am).coeff (j - q) = 0
        rw [ihq (by omega), hlin_pow.1 q (by omega), C.zero_mul, C.add_zero]
    exact hzero (j + 1) (Nat.le_refl _)
  · rw [hcoeff_eq (m + 1)]
    change csum (fun k => (linSh.pow (m + 1)).coeff k * ((PFunc m).shift am).coeff (m + 1 - k)) (m + 2) ≠ 0
    have hval : csum (fun k => (linSh.pow (m + 1)).coeff k * ((PFunc m).shift am).coeff (m + 1 - k)) (m + 2) =
                c ^ (m + 1) * ((PFunc m).shift am).coeff 0 := by
      have hzero : ∀ p, p ≤ m + 1 → csum (fun k => (linSh.pow (m + 1)).coeff k * ((PFunc m).shift am).coeff (m + 1 - k)) p = 0 := by
        intro p hp; induction p with | zero => rfl | succ q ihq =>
          change csum _ q + (linSh.pow (m + 1)).coeff q * _ = 0
          rw [ihq (by omega), hlin_pow.1 q (by omega), C.zero_mul, C.add_zero]
      change csum _ (m + 1) + (linSh.pow (m + 1)).coeff (m + 1) * ((PFunc m).shift am).coeff (m + 1 - (m + 1)) = _
      rw [hzero (m + 1) (Nat.le_refl _), C.zero_add, hlin_pow.2, Nat.sub_self]
    rw [hval]
    -- ((PFunc m).shift am).coeff 0 = (PFunc m).eval am, whose norm ≥ half > 0!
    have hP0 : ((PFunc m).shift am).coeff 0 = (PFunc m).eval am := by
      have h0 := eval_shift (PFunc m) am 0
      rw [C.add_zero] at h0
      rw [← h0]
      apply C.tendsTo_unique _ (tendsTo_eval ((PFunc m).shift am) 0)
      intro eps; refine ⟨1, fun N hN => ?_⟩
      have hsum : ∀ p, csum (fun j => ((PFunc m).shift am).coeff j * (0 : C) ^ j) (p + 1) = ((PFunc m).shift am).coeff 0 := fun p => by
        induction p with
        | zero => change 0 + _ * 1 = _; rw [C.zero_add, C.mul_one]
        | succ p ihp => change csum _ (p + 1) + _ * ((0 : C) ^ p * 0) = _; rw [ihp, C.mul_zero, C.mul_zero, C.add_zero]
      cases N with
      | zero => omega
      | succ p =>
        dsimp only; rw [hsum p]
        have hz := C.add_neg_cancel (((PFunc m).shift am).coeff 0)
        rw [C.sub_eq_add_neg, hz, C.norm_zero]; exact (Real.invNat_pos eps).1
    rw [hP0]
    intro hz
    have hnorm := congrArg C.norm hz
    rw [C.norm_mul, C.norm_pow, C.norm_zero] at hnorm
    have hc_pos : 0 < C.norm c := ⟨C.norm_nonneg c, fun h => hc_ne (C.norm_eq_zero.mp h.symm)⟩
    have hcpow_pos : 0 < C.norm c ^ (m + 1) := by
      have haux : ∀ n : Nat, 0 < C.norm c ^ n := fun n => by
        induction n with | zero => exact Real.zero_lt_one | succ n ihn => exact Real.mul_pos ihn hc_pos
      exact haux (m + 1)
    have hP_pos : 0 < C.norm ((PFunc m).eval am) := Real.lt_of_lt_of_le Real.half_pos (PFunc_eval_norm_ge_half m)
    exact (Real.mul_pos hcpow_pos hP_pos).2 hnorm.symm

end InfiniteProduct

/-! ## Section 7: Negative Resolution of Problem 15 (Bandura & Skaskiv 2015) -/

open Entire1 InfiniteProduct

abbrev Vec (k : Nat) := Fin k → C

def vecZero {k : Nat} : Vec k := fun _ => 0
def vecAdd {k : Nat} (z w : Vec k) : Vec k := fun i => z i + w i
def vecSmul {k : Nat} (t : C) (v : Vec k) : Vec k := fun i => t * v i

def IsPositive {k : Nat} (L : Vec k → Real) : Prop :=
  ∀ z : Vec k, 0 < L z

def IsContinuous {k : Nat} (L : Vec k → Real) : Prop :=
  ∀ z : Vec k, ∀ ε : Real, 0 < ε →
    ∃ δ : Real, 0 < δ ∧ ∀ w : Vec k, (∀ i : Fin k, C.norm (w i - z i) < δ) → Real.abs (L w - L z) < ε

def IsEntireAlongEveryDirection {n m : Nat} (F : Vec n → Vec m → C) : Prop :=
  ∀ (z1 v1 : Vec n) (z2 v2 : Vec m),
    ∃ S : Entire1, ∀ t : C, S.eval t = F (vecAdd z1 (vecSmul t v1)) (vecAdd z2 (vecSmul t v2))

/-- The p-th directional derivative ∂_v^p F(z) = p! * S.coeff p, uniquely determined by the
    directional Taylor series S(t) = F(z + t*v) via the identity theorem. -/
noncomputable def dirDeriv {n m : Nat} (F : Vec n → Vec m → C)
    (v1 : Vec n) (v2 : Vec m) (z1 : Vec n) (z2 : Vec m) (p : Nat) : C :=
  open Classical in
  if h : ∃ S : Entire1, ∀ t : C, S.eval t = F (vecAdd z1 (vecSmul t v1)) (vecAdd z2 (vecSmul t v2)) then
    C.ofNat (natFact p) * (Classical.choose h).coeff p
  else 0

theorem dirDeriv_eq_of_slice {n m : Nat} {F : Vec n → Vec m → C}
    {v1 z1 : Vec n} {v2 z2 : Vec m} (S : Entire1)
    (hS : ∀ t : C, S.eval t = F (vecAdd z1 (vecSmul t v1)) (vecAdd z2 (vecSmul t v2))) (p : Nat) :
    dirDeriv F v1 v2 z1 z2 p = C.ofNat (natFact p) * S.coeff p := by
  unfold dirDeriv
  have hex : ∃ S' : Entire1, ∀ t : C, S'.eval t = F (vecAdd z1 (vecSmul t v1)) (vecAdd z2 (vecSmul t v2)) := ⟨S, hS⟩
  open Classical in
  rw [dite_eq_left]
  congr 1
  exact coeff_eq_of_eval_eq (Classical.choose hex) S (fun t => by rw [Classical.choose_spec hex t, hS t]) p

/-- Definition of bounded L-index in direction (v1, v2) from Bandura & Skaskiv (2015):
    ∃ N ∈ ℕ such that ∀ (z1, z2) ∈ ℂ^n × ℂ^m, ∀ p ∈ ℕ,
      |∂_v^p F(z)| / (p! * L(z)^p) ≤ max_{0 ≤ k ≤ N} |∂_v^k F(z)| / (k! * L(z)^k). -/
def HasBoundedLIndexInDir {n m : Nat} (F : Vec n → Vec m → C)
    (v1 : Vec n) (v2 : Vec m) (L : Vec n → Vec m → Real) : Prop :=
  ∃ N : Nat, ∀ (z1 : Vec n) (z2 : Vec m) (p : Nat),
    ∃ k : Nat, k ≤ N ∧
      C.norm (dirDeriv F v1 v2 z1 z2 p) * Real.inv (Real.ofNat (natFact p) * (L z1 z2) ^ p) ≤
      C.norm (dirDeriv F v1 v2 z1 z2 k) * Real.inv (Real.ofNat (natFact k) * (L z1 z2) ^ k)

/-! ### Explicit Counterexample Components -/

noncomputable def gFunc : Entire1 := (expComp hFunc).integrate
noncomputable def f1Func : Entire1 := expSeries
noncomputable def f2Func : Entire1 := (expComp gFunc).neg
noncomputable def EFunc : Entire1 := (expComp (hFunc.add gFunc)).neg

theorem f2Func_derivPow_one : ∀ j : Nat, (f2Func.derivPow 1).coeff j = EFunc.coeff j := by
  intro j
  have h1 : (f2Func.derivPow 1).coeff j = -(((expComp gFunc).derivPow 1).coeff j) := by
    change C.ofNat (falling (j + 1) 1) * (-(expComp gFunc).coeff (j + 1)) = -(C.ofNat (falling (j + 1) 1) * (expComp gFunc).coeff (j + 1))
    have h : C.ofNat (falling (j + 1) 1) * (expComp gFunc).coeff (j + 1) +
             C.ofNat (falling (j + 1) 1) * (-(expComp gFunc).coeff (j + 1)) = 0 := by
      rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
    have h2 := congrArg (-(C.ofNat (falling (j + 1) 1) * (expComp gFunc).coeff (j + 1)) + ·) h
    rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
  rw [h1, derivPow_one_expComp gFunc j]
  -- (gFunc.derivPow 1) has same coeffs as expComp hFunc!
  have hg_d : ∀ i, (gFunc.derivPow 1).coeff i = (expComp hFunc).coeff i := derivPow_one_integrate (expComp hFunc)
  have hprod_eval : ∀ z, ((gFunc.derivPow 1).mul (expComp gFunc)).eval z = (expComp (hFunc.add gFunc)).eval z := fun z => by
    rw [eval_mul, eval_expComp, eval_expComp, eval_add, cexp_add]
    congr 1
    have hge : (gFunc.derivPow 1).eval z = (expComp hFunc).eval z := by
      unfold eval; congr 1; funext N; congr 1; funext i; rw [hg_d i]
    rw [hge, eval_expComp]
  have hcoeff := coeff_eq_of_eval_eq _ _ hprod_eval j
  rw [hcoeff]; rfl

theorem f2Func_derivPow_succ (p : Nat) : ∀ j : Nat, (f2Func.derivPow (p + 1)).coeff j = (EFunc.derivPow p).coeff j := by
  intro j
  rw [← derivPow_succ f2Func p j]
  change C.ofNat (falling (j + p) p) * (f2Func.derivPow 1).coeff (j + p) =
         C.ofNat (falling (j + p) p) * EFunc.coeff (j + p)
  rw [f2Func_derivPow_one (j + p)]

theorem EFunc_eval_eq (w : C) : EFunc.eval w = -(cexp (hFunc.eval w + gFunc.eval w)) := by
  unfold EFunc; rw [eval_neg, eval_expComp, eval_add]

theorem EFunc_eval_norm_pos (w : C) : 0 < C.norm (EFunc.eval w) := by
  rw [EFunc_eval_eq, C.norm_neg]; exact cexp_norm_pos _

noncomputable def l2Weight (w : C) : Real :=
  1 + EFunc.majorant (C.norm w + 1) * C.norm (cexp (-(hFunc.eval w + gFunc.eval w)))

theorem eval_eq_of_coeff_eq {f g : Entire1} (h : ∀ j, f.coeff j = g.coeff j) (w : C) :
    f.eval w = g.eval w := by
  have heq : ∀ N, csum (fun j => f.coeff j * C.pow w j) N = csum (fun j => g.coeff j * C.pow w j) N := fun N => by
    induction N with
    | zero => rfl
    | succ N ih =>
      change csum (fun j => f.coeff j * C.pow w j) N + f.coeff N * C.pow w N =
             csum (fun j => g.coeff j * C.pow w j) N + g.coeff N * C.pow w N
      rw [ih, h N]
  have ht : C.tendsTo (fun N => csum (fun j => f.coeff j * C.pow w j) N) (g.eval w) := by
    intro eps; obtain ⟨N0, hN0⟩ := g.tendsTo_eval w eps; exact ⟨N0, fun N hN => by dsimp only; rw [heq N]; exact hN0 N hN⟩
  exact C.tendsTo_unique (f.tendsTo_eval w) ht

theorem l2Weight_ge_one (w : C) : 1 ≤ l2Weight w := by
  unfold l2Weight
  have h1 : 0 ≤ C.norm w + 1 := by have := Real.add_le_add (C.norm_nonneg w) Real.zero_lt_one.1; rwa [Real.add_zero] at this
  have hnn := Real.mul_nonneg (majorant_nonneg EFunc h1) (C.norm_nonneg (cexp (-(hFunc.eval w + gFunc.eval w))))
  have := Real.add_le_add_left hnn 1; rwa [Real.add_zero] at this

theorem l2Weight_pos (w : C) : 0 < l2Weight w :=
  Real.lt_of_lt_of_le Real.zero_lt_one (l2Weight_ge_one w)

theorem EFunc_majorant_le_l2_mul_norm (w : C) :
    EFunc.majorant (C.norm w + 1) ≤ l2Weight w * C.norm (EFunc.eval w) := by
  unfold l2Weight
  rw [Real.right_distrib, Real.one_mul, Real.mul_assoc]
  have hcancel : C.norm (cexp (-(hFunc.eval w + gFunc.eval w))) * C.norm (EFunc.eval w) = 1 := by
    rw [EFunc_eval_eq, C.norm_neg, ← C.norm_mul, ← cexp_add, C.neg_add_cancel, cexp_zero, C.norm_one]
  rw [hcancel, Real.mul_one]
  have := Real.add_le_add_right (C.norm_nonneg (EFunc.eval w)) (EFunc.majorant (C.norm w + 1))
  rwa [Real.zero_add] at this

-- Continuity of l2Weight on C!
theorem l2Weight_continuous (w0 : C) (ε : Real) (hε : 0 < ε) :
    ∃ δ : Real, 0 < δ ∧ ∀ w : C, C.norm (w - w0) < δ → Real.abs (l2Weight w - l2Weight w0) < ε := by
  -- Both u(w) := EFunc.majorant (|w| + 1) and v(w) := |cexp(-(h(w) + g(w)))| = |((expComp (-(h+g))).eval w)| are locally Lipschitz!
  let R := C.norm w0 + 1
  have hR : 0 ≤ R := by have := Real.add_le_add (C.norm_nonneg w0) Real.zero_lt_one.1; rwa [Real.add_zero] at this
  let negHG : Entire1 := expComp (hFunc.add gFunc).neg
  have hnegHG_eval : ∀ w, negHG.eval w = cexp (-(hFunc.eval w + gFunc.eval w)) := fun w => by
    unfold negHG; rw [eval_expComp, eval_neg, eval_add]
  -- On |w - w0| ≤ 1: |w| ≤ R, so |w| + 1 ≤ R + 1
  -- |u(w) - u(w0)| ≤ |w - w0| * EFunc.majorant (R + 2)
  -- |v(w) - v(w0)| ≤ |w - w0| * negHG.majorant (R + 1)
  -- |u(w)| ≤ EFunc.majorant (R + 1), |v(w0)| ≤ negHG.majorant R
  let R1 := R + 1
  let R2 := R1 + 1
  have hR1 : 0 ≤ R1 := by have := Real.add_le_add hR Real.zero_lt_one.1; rwa [Real.add_zero] at this
  have hR2 : 0 ≤ R2 := by have := Real.add_le_add hR1 Real.zero_lt_one.1; rwa [Real.add_zero] at this
  let Lc := EFunc.majorant R1 * negHG.majorant R1 + EFunc.majorant R2 * C.norm (negHG.eval w0) + 1
  have hLc_pos : 0 < Lc := by
    have h1 := Real.mul_nonneg (majorant_nonneg EFunc hR1) (majorant_nonneg negHG hR1)
    have h2 := Real.mul_nonneg (majorant_nonneg EFunc hR2) (C.norm_nonneg (negHG.eval w0))
    have h12 : 0 ≤ EFunc.majorant R1 * negHG.majorant R1 + EFunc.majorant R2 * C.norm (negHG.eval w0) := by
      have := Real.add_le_add h1 h2; rwa [Real.add_zero] at this
    have := Real.add_le_add h12 Real.zero_lt_one.1; rw [Real.zero_add] at this
    exact Real.lt_of_lt_of_le Real.zero_lt_one (by
      have h' := Real.add_le_add_right h12 1; rwa [Real.zero_add] at h')
  -- Pick δ = min(1, ε / (2 * Lc)) — or simpler: pick k such that 1/(k+1) < ε / Lc and 1/(k+1) ≤ 1!
  let δ0 := ε * Real.inv Lc
  have hδ0_pos : 0 < δ0 := Real.mul_pos hε (Real.inv_pos hLc_pos)
  -- Use δ = if δ0 ≤ 1 then δ0 else 1 (or just δ := (min δ0 1) * half)
  let δ := open Classical in if δ0 ≤ 1 then δ0 * Real.half else Real.half
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; open Classical in by_cases h : δ0 ≤ 1 <;> simp only [h, ite_true, ite_false]
    · exact Real.mul_pos hδ0_pos Real.half_pos
    · exact Real.half_pos
  have hδ_le1 : δ ≤ 1 := by
    have hh1 : Real.half ≤ 1 := by
      have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this
    dsimp only [δ]; open Classical in by_cases h : δ0 ≤ 1 <;> simp only [h, ite_true, ite_false]
    · exact Real.le_trans (Real.mul_le_mul_of_nonneg_right h Real.half_pos.1) (by rw [Real.one_mul]; exact hh1)
    · exact hh1
  have hδ_lt_δ0 : δ < δ0 := by
    dsimp only [δ]; open Classical in by_cases h : δ0 ≤ 1 <;> simp only [h, ite_true, ite_false]
    · have hhalf_lt1 : Real.half < 1 := by
        refine ⟨by have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this, fun heq => ?_⟩
        have := Real.half_add_half; rw [heq] at this
        have h2 := congrArg (· + -1) this
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        exact Real.zero_ne_one h2.symm
      have h1 := Real.mul_le_mul_of_nonneg_left hδ0_pos.1 hhalf_lt1.1
      rw [Real.mul_one] at h1
      refine ⟨h1, fun heq => ?_⟩
      have h2 := congrArg (Real.inv δ0 * ·) heq
      rw [← Real.mul_assoc, Real.inv_mul_cancel hδ0_pos.2.symm, Real.one_mul] at h2
      exact hhalf_lt1.2 h2
    · have h1 : 1 < δ0 := Real.lt_of_not_le h
      have hh1 : Real.half ≤ 1 := by
        have := Real.add_le_add_left Real.half_pos.1 Real.half; rwa [Real.add_zero, Real.half_add_half] at this
      exact Real.lt_of_le_of_lt hh1 h1
  refine ⟨δ, hδ_pos, fun w hw => ?_⟩
  have hw_leR : C.norm w ≤ R := by
    have htri : C.norm w ≤ C.norm (w - w0) + C.norm w0 := by
      have heq : w = (w - w0) + w0 := by rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
      conv => lhs; rw [heq]
      exact C.norm_add_le _ _
    exact Real.le_trans htri (by
      rw [Real.add_comm]
      exact Real.add_le_add_left (Real.le_trans hw.1 hδ_le1) (C.norm w0))
  have hw0_leR : C.norm w0 ≤ R := by
    have := Real.add_le_add_left Real.zero_lt_one.1 (C.norm w0); rwa [Real.add_zero] at this
  -- Difference of l2Weight w - l2Weight w0 = u(w)*v(w) - u(w0)*v(w0) = u(w)*(v(w)-v(w0)) + (u(w)-u(w0))*v(w0)
  let u := fun z : C => EFunc.majorant (C.norm z + 1)
  let v := fun z : C => C.norm (negHG.eval z)
  have hl2_diff : l2Weight w - l2Weight w0 = u w * (v w - v w0) + (u w - u w0) * v w0 := by
    unfold l2Weight
    have h1 : ∀ z, 1 + EFunc.majorant (C.norm z + 1) * C.norm (cexp (-(hFunc.eval z + gFunc.eval z))) = 1 + u z * v z := fun z => by
      dsimp only [u, v]; rw [hnegHG_eval z]
    rw [h1 w, h1 w0]
    rw [Real.sub_eq_add_neg, C.neg_add_real, Real.add_assoc 1 (u w * v w),
        ← Real.add_assoc (u w * v w) (-1), Real.add_comm (u w * v w) (-1),
        Real.add_assoc (-1) (u w * v w), ← Real.add_assoc 1 (-1),
        Real.add_neg_cancel, Real.zero_add, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.left_distrib, Real.right_distrib, Real.mul_neg, Real.neg_mul,
        Real.add_assoc, ← Real.add_assoc (-(u w * v w0)), Real.neg_add_cancel, Real.zero_add]
  rw [hl2_diff]
  -- Bound |u(w)| ≤ EFunc.majorant R1
  have huw_le : u w ≤ EFunc.majorant R1 := by
    have hr0 : 0 ≤ C.norm w + 1 := by have := Real.add_le_add (C.norm_nonneg w) Real.zero_lt_one.1; rwa [Real.add_zero] at this
    apply Real.tendsTo_le (tendsTo_majorant EFunc hr0) (tendsTo_majorant EFunc hR1)
    intro N; apply rsum_le_rsum; intro j
    exact Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) (real_pow_mono hr0 (Real.add_le_add_right hw_leR 1) j)
  -- Bound |v(w) - v(w0)| ≤ |negHG.eval w - negHG.eval w0| ≤ |w - w0| * negHG.majorant R1
  have hdv : Real.abs (v w - v w0) ≤ C.norm (w - w0) * negHG.majorant R1 := by
    have h1 : Real.abs (C.norm (negHG.eval w) - C.norm (negHG.eval w0)) ≤ C.norm (negHG.eval w - negHG.eval w0) := by
      rw [Real.abs_le_iff]
      constructor
      · have htri : C.norm (negHG.eval w) ≤ C.norm (negHG.eval w - negHG.eval w0) + C.norm (negHG.eval w0) := by
          have heq : negHG.eval w = (negHG.eval w - negHG.eval w0) + negHG.eval w0 := by
            rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
          conv => lhs; rw [heq];
          exact C.norm_add_le _ _
        have h2 := Real.add_le_add_right htri (-C.norm (negHG.eval w0))
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2; exact h2
      · have htri : C.norm (negHG.eval w0) ≤ C.norm (negHG.eval w0 - negHG.eval w) + C.norm (negHG.eval w) := by
          have heq : negHG.eval w0 = (negHG.eval w0 - negHG.eval w) + negHG.eval w := by
            rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
          conv => lhs; rw [heq]
          exact C.norm_add_le _ _
        rw [C.norm_sub_comm] at htri
        have h2 := Real.add_le_add_right htri (-C.norm (negHG.eval w))
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        have hneg : -(C.norm (negHG.eval w) - C.norm (negHG.eval w0)) = C.norm (negHG.eval w0) - C.norm (negHG.eval w) := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, C.neg_add_real, Real.neg_neg, Real.add_comm]
        rwa [hneg]
    exact Real.le_trans h1 (eval_lipschitz negHG hw_leR hw0_leR)
  -- Bound |u(w) - u(w0)| ≤ |(|w|+1) - (|w0|+1)| * EFunc.majorant R2 ≤ |w - w0| * EFunc.majorant R2
  have hdu : Real.abs (u w - u w0) ≤ C.norm (w - w0) * EFunc.majorant R2 := by
    have hrw0 : 0 ≤ C.norm w + 1 := by have := Real.add_le_add (C.norm_nonneg w) Real.zero_lt_one.1; rwa [Real.add_zero] at this
    have hr00 : 0 ≤ C.norm w0 + 1 := by have := Real.add_le_add (C.norm_nonneg w0) Real.zero_lt_one.1; rwa [Real.add_zero] at this
    have hlip := majorant_lipschitz EFunc hrw0 hr00 (Real.add_le_add_right hw_leR 1) (Real.add_le_add_right hw0_leR 1)
    have hdiff_n : (C.norm w + 1) - (C.norm w0 + 1) = C.norm w - C.norm w0 := by
      rw [Real.sub_eq_add_neg, C.neg_add_real, Real.add_assoc (C.norm w) 1, Real.add_comm (-C.norm w0) (-1),
          ← Real.add_assoc 1 (-1), Real.add_neg_cancel, Real.zero_add]; rfl
    rw [hdiff_n] at hlip
    have hnorm_lip : Real.abs (C.norm w - C.norm w0) ≤ C.norm (w - w0) := by
      rw [Real.abs_le_iff]
      constructor
      · have htri : C.norm w ≤ C.norm (w - w0) + C.norm w0 := by
          have heq : w = (w - w0) + w0 := by rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
          conv => lhs; rw [heq]
          exact C.norm_add_le _ _
        have h2 := Real.add_le_add_right htri (-C.norm w0)
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2; exact h2
      · have htri : C.norm w0 ≤ C.norm (w0 - w) + C.norm w := by
          have heq : w0 = (w0 - w) + w := by rw [C.sub_eq_add_neg, C.add_assoc, C.neg_add_cancel, C.add_zero]
          conv => lhs; rw [heq]
          exact C.norm_add_le _ _
        rw [C.norm_sub_comm] at htri
        have h2 := Real.add_le_add_right htri (-C.norm w)
        rw [Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h2
        have hneg : -(C.norm w - C.norm w0) = C.norm w0 - C.norm w := by
          rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, C.neg_add_real, Real.neg_neg, Real.add_comm]
        rwa [hneg]
    exact Real.le_trans hlip (Real.mul_le_mul_of_nonneg_right hnorm_lip (majorant_nonneg EFunc hR2))
  -- Combine: |l2Weight w - l2Weight w0| ≤ |w - w0| * Lc < δ * Lc < δ0 * Lc = ε!
  have hcomb : Real.abs (u w * (v w - v w0) + (u w - u w0) * v w0) ≤ C.norm (w - w0) * Lc := by
    have h1 := Real.abs_add_le (u w * (v w - v w0)) ((u w - u w0) * v w0)
    rw [Real.abs_mul, Real.abs_mul] at h1
    have hu_nn : 0 ≤ u w := majorant_nonneg EFunc (by have := Real.add_le_add (C.norm_nonneg w) Real.zero_lt_one.1; rwa [Real.add_zero] at this)
    have hv_nn : 0 ≤ v w0 := C.norm_nonneg _
    rw [Real.abs_of_nonneg hu_nn, Real.abs_of_nonneg hv_nn] at h1
    have ht1 : u w * Real.abs (v w - v w0) ≤ C.norm (w - w0) * (EFunc.majorant R1 * negHG.majorant R1) := by
      have ha := Real.le_trans (Real.mul_le_mul_of_nonneg_right huw_le (Real.abs_nonneg _))
                               (Real.mul_le_mul_of_nonneg_left (majorant_nonneg EFunc hR1) hdv)
      have heq : EFunc.majorant R1 * (C.norm (w - w0) * negHG.majorant R1) =
                 C.norm (w - w0) * (EFunc.majorant R1 * negHG.majorant R1) := by
        rw [← Real.mul_assoc, Real.mul_comm (EFunc.majorant R1), Real.mul_assoc]
      rwa [heq] at ha
    have ht2 : Real.abs (u w - u w0) * v w0 ≤ C.norm (w - w0) * (EFunc.majorant R2 * v w0) := by
      have ha := Real.mul_le_mul_of_nonneg_right hdu hv_nn
      rwa [Real.mul_assoc] at ha
    have hsum := Real.le_trans h1 (Real.add_le_add ht1 ht2)
    rw [← Real.left_distrib] at hsum
    have hLc_ge : EFunc.majorant R1 * negHG.majorant R1 + EFunc.majorant R2 * v w0 ≤ Lc := by
      have := Real.add_le_add_left Real.zero_lt_one.1 (EFunc.majorant R1 * negHG.majorant R1 + EFunc.majorant R2 * v w0)
      rwa [Real.add_zero] at this
    exact Real.le_trans hsum (Real.mul_le_mul_of_nonneg_left (C.norm_nonneg _) hLc_ge)
  have hlt1 : C.norm (w - w0) * Lc < δ0 * Lc := by
    have hlt_w : C.norm (w - w0) < δ0 := Real.lt_trans hw hδ_lt_δ0
    refine ⟨Real.mul_le_mul_of_nonneg_right hlt_w.1 hLc_pos.1, fun heq => ?_⟩
    have h2 := congrArg (· * Real.inv Lc) heq
    rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel hLc_pos.2.symm, Real.mul_one, Real.mul_one] at h2
    exact hlt_w.2 h2
  have hδ0_mul : δ0 * Lc = ε := by
    dsimp only [δ0]; rw [Real.mul_assoc, Real.inv_mul_cancel hLc_pos.2.symm, Real.mul_one]
  rw [hδ0_mul] at hlt1
  exact Real.lt_of_le_of_lt hcomb hlt1

/-! ### Main Theorem: Complete Negative Resolution of Problem 15 -/

theorem problem15_negative_resolution (n m : Nat) (b1 : Vec n) (b2 : Vec m)
    (hb1 : ∃ i0 : Fin n, b1 i0 ≠ 0) (hb2 : ∃ j0 : Fin m, b2 j0 ≠ 0) :
    ∃ (F : Vec n → Vec m → C) (L1 : Vec n → Real) (L2 : Vec m → Real),
      IsPositive L1 ∧ IsContinuous L1 ∧
      IsPositive L2 ∧ IsContinuous L2 ∧
      IsEntireAlongEveryDirection F ∧
      HasBoundedLIndexInDir F b1 vecZero (fun z1 _ => L1 z1) ∧
      HasBoundedLIndexInDir F vecZero b2 (fun _ z2 => L2 z2) ∧
      (∀ L : Vec n → Vec m → Real, (∀ z1 z2, 0 < L z1 z2) → ¬ HasBoundedLIndexInDir F b1 b2 L) := by
  obtain ⟨i0, hi0⟩ := hb1
  obtain ⟨j0, hj0⟩ := hb2
  let xi1 : Vec n → C := fun z1 => z1 i0 * C.inv (b1 i0)
  let xi2 : Vec m → C := fun z2 => z2 j0 * C.inv (b2 j0)
  have hxi1_lin : ∀ (z1 v1 : Vec n) (t : C), xi1 (vecAdd z1 (vecSmul t v1)) = xi1 z1 + t * xi1 v1 := fun z1 v1 t => by
    dsimp only [xi1, vecAdd, vecSmul]
    rw [C.right_distrib, C.mul_assoc]
  have hxi2_lin : ∀ (z2 v2 : Vec m) (t : C), xi2 (vecAdd z2 (vecSmul t v2)) = xi2 z2 + t * xi2 v2 := fun z2 v2 t => by
    dsimp only [xi2, vecAdd, vecSmul]
    rw [C.right_distrib, C.mul_assoc]
  have hxi1_b1 : xi1 b1 = 1 := C.mul_inv_cancel hi0
  have hxi2_b2 : xi2 b2 = 1 := C.mul_inv_cancel hj0
  have hxi1_zero : xi1 vecZero = 0 := C.zero_mul _
  have hxi2_zero : xi2 vecZero = 0 := C.zero_mul _
  let F : Vec n → Vec m → C := fun z1 z2 => f1Func.eval (xi1 z1) + f2Func.eval (xi2 z2)
  let L1 : Vec n → Real := fun _ => 1
  let L2 : Vec m → Real := fun z2 => l2Weight (xi2 z2)
  refine ⟨F, L1, L2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. IsPositive L1
    intro _; exact Real.zero_lt_one
  · -- 2. IsContinuous L1
    intro z ε hε
    refine ⟨1, Real.zero_lt_one, fun w _ => ?_⟩
    have hz : (1 : Real) - 1 = 0 := Real.add_neg_cancel 1
    change Real.abs ((1 : Real) - 1) < ε
    rw [hz, Real.abs_zero]; exact hε
  · -- 3. IsPositive L2
    intro z2; exact l2Weight_pos (xi2 z2)
  · -- 4. IsContinuous L2
    intro z2 ε hε
    obtain ⟨δ1, hδ1_pos, hδ1⟩ := l2Weight_continuous (xi2 z2) ε hε
    let cnorm := C.norm (C.inv (b2 j0))
    have hc_pos : 0 < cnorm := by
      have hne : C.inv (b2 j0) ≠ 0 := by
        intro hz
        have h1 : b2 j0 * C.inv (b2 j0) = 1 := C.mul_inv_cancel hj0
        rw [hz, C.mul_zero] at h1
        exact Real.zero_ne_one (congrArg C.re h1)
      exact ⟨C.norm_nonneg _, fun h => hne (C.norm_eq_zero.mp h.symm)⟩
    refine ⟨δ1 * Real.inv cnorm, Real.mul_pos hδ1_pos (Real.inv_pos hc_pos), fun w2 hw2 => ?_⟩
    apply hδ1 (xi2 w2)
    have hdiff : xi2 w2 - xi2 z2 = (w2 j0 - z2 j0) * C.inv (b2 j0) := by
      dsimp only [xi2]
      rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.right_distrib]
      congr 1
      have h : z2 j0 * C.inv (b2 j0) + (-z2 j0) * C.inv (b2 j0) = 0 := by
        rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
      have h2 := congrArg (-(z2 j0 * C.inv (b2 j0)) + ·) h
      rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2.symm
    rw [hdiff, C.norm_mul]
    have hj := hw2 j0
    have hmul : C.norm (w2 j0 - z2 j0) * cnorm < (δ1 * Real.inv cnorm) * cnorm := by
      refine ⟨Real.mul_le_mul_of_nonneg_right hj.1 hc_pos.1, fun heq => ?_⟩
      have h2 := congrArg (· * Real.inv cnorm) heq
      rw [Real.mul_assoc, Real.mul_assoc, Real.mul_inv_cancel hc_pos.2.symm, Real.mul_one, Real.mul_one] at h2
      exact hj.2 h2
    rw [Real.mul_assoc, Real.inv_mul_cancel hc_pos.2.symm, Real.mul_one] at hmul
    exact hmul
  · -- 5. IsEntireAlongEveryDirection F
    intro z1 v1 z2 v2
    -- Helper: rescale f(c * t) is Entire1!
    let scale : Entire1 → C → Entire1 := fun f c =>
      { coeff := fun j => f.coeff j * c ^ j
        conv := fun r hr => by
          obtain ⟨B, hB⟩ := f.conv (C.norm c * r) (Real.mul_nonneg (C.norm_nonneg c) hr)
          refine ⟨B, fun N => ?_⟩
          have heq : (fun j => C.norm (f.coeff j * c ^ j) * r ^ j) =
                     (fun j => C.norm (f.coeff j) * (C.norm c * r) ^ j) := by
            funext j; rw [C.norm_mul, C.norm_pow, Real.mul_assoc]; congr 1
            clear B hB
            induction j with | zero => exact (Real.mul_one 1).symm | succ j ihj =>
              change C.norm c ^ j * C.norm c * (r ^ j * r) = (C.norm c * r) ^ j * (C.norm c * r)
              rw [← ihj, Real.mul_assoc (C.norm c ^ j), ← Real.mul_assoc (C.norm c) (r ^ j),
                  Real.mul_comm (C.norm c) (r ^ j), Real.mul_assoc (r ^ j), ← Real.mul_assoc (C.norm c ^ j)]
          rw [heq]; exact hB N }
    have hscale_eval : ∀ (f : Entire1) (c t : C), (scale f c).eval t = f.eval (t * c) := fun f c t => by
      unfold eval; congr 1; funext N; congr 1; funext j
      change (f.coeff j * c ^ j) * t ^ j = f.coeff j * (t * c) ^ j
      rw [C.mul_assoc]; congr 1
      induction j with | zero => exact C.mul_one 1 | succ j ihj =>
        change c ^ j * c * (t ^ j * t) = (t * c) ^ j * (t * c)
        rw [← ihj, C.mul_assoc (c ^ j), ← C.mul_assoc c (t ^ j), C.mul_comm c (t ^ j),
            C.mul_assoc (t ^ j), ← C.mul_assoc (c ^ j), C.mul_comm c t]
    refine ⟨(scale (f1Func.shift (xi1 z1)) (xi1 v1)).add (scale (f2Func.shift (xi2 z2)) (xi2 v2)), fun t => ?_⟩
    rw [eval_add, hscale_eval, hscale_eval, eval_shift, eval_shift]
    dsimp only [F]; rw [hxi1_lin, hxi2_lin]
  · -- 6. Uniformly bounded L1-index <= 1 in direction (b1, 0)
    refine ⟨1, fun z1 z2 p => ?_⟩
    let S1 : Entire1 := (f1Func.shift (xi1 z1)).add (const (f2Func.eval (xi2 z2)))
    have hS1 : ∀ t, S1.eval t = F (vecAdd z1 (vecSmul t b1)) (vecAdd z2 (vecSmul t vecZero)) := fun t => by
      rw [eval_add, eval_shift, eval_const]
      dsimp only [F]
      rw [hxi1_lin, hxi1_b1, C.mul_one, hxi2_lin, hxi2_zero, C.mul_zero, C.add_zero]
    cases p with
    | zero => exact ⟨0, Nat.zero_le 1, Real.le_refl _⟩
    | succ q =>
      refine ⟨1, Nat.le_refl 1, ?_⟩
      rw [dirDeriv_eq_of_slice S1 hS1 (q + 1), dirDeriv_eq_of_slice S1 hS1 1]
      -- For p = q + 1 ≥ 1, S1.coeff (q+1) = (f1Func.shift (xi1 z1)).coeff (q+1) = cexp (xi1 z1) / (q+1)!
      have hS1_coeff : ∀ r, 1 ≤ r → S1.coeff r = cexp (xi1 z1) * C.ofReal (Real.inv (Real.ofNat (natFact r))) := fun r hr => by
        change (f1Func.shift (xi1 z1)).coeff r + (const (f2Func.eval (xi2 z2))).coeff r = _
        have hc0 : (const (f2Func.eval (xi2 z2))).coeff r = 0 := by cases r with | zero => omega | succ _ => rfl
        rw [hc0, C.add_zero]
        change (expSeries.derivPow r).eval (xi1 z1) * C.ofReal (Real.inv (Real.ofNat (natFact r))) = _
        have hd : (expSeries.derivPow r).eval (xi1 z1) = cexp (xi1 z1) :=
          eval_eq_of_coeff_eq (derivPow_expSeries r) (xi1 z1)
        rw [hd]
      rw [hS1_coeff (q + 1) (by omega), hS1_coeff 1 (Nat.le_refl 1)]
      -- Cancel (q+1)! and 1! against C.ofNat (natFact ...) and simplify L1 = 1!
      have h1p : ∀ r : Nat, (1 : Real) ^ r = 1 := fun r => by
        induction r with | zero => rfl | succ r ihr => change (1 : Real) ^ r * 1 = 1; rw [ihr, Real.mul_one]
      dsimp only [L1]
      rw [h1p (q + 1), h1p 1, Real.mul_one, Real.mul_one]
      have hsimp : ∀ r : Nat, C.norm (C.ofNat (natFact r) * (cexp (xi1 z1) * C.ofReal (Real.inv (Real.ofNat (natFact r))))) *
                              Real.inv (Real.ofNat (natFact r)) =
                              C.norm (cexp (xi1 z1)) * Real.inv (Real.ofNat (natFact r)) := fun r => by
        rw [C.norm_mul, C.norm_mul, real_ofNat_pow, C.norm_ofReal,
            Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos r))).1]
        have hfp := real_ofNat_pos (natFact_pos r)
        rw [Real.mul_comm (Real.ofNat (natFact r)), Real.mul_assoc (C.norm (cexp (xi1 z1))),
            Real.mul_comm (Real.inv (Real.ofNat (natFact r))) (Real.ofNat (natFact r)),
            Real.mul_inv_cancel hfp.2.symm, Real.mul_one]
      rw [hsimp (q + 1), hsimp 1]
      have hinv1 : Real.inv (Real.ofNat (natFact 1)) = 1 := by
        have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
      rw [hinv1, Real.mul_one]
      have hinv_le1 : Real.inv (Real.ofNat (natFact (q + 1))) ≤ 1 := by
        have h1 : (1 : Real) ≤ Real.ofNat (natFact (q + 1)) :=
          (Real.ofQ_le_iff _ _).mpr (by have := natFact_pos (q + 1); change (1 : Int) * 1 ≤ ((natFact (q + 1) : Nat) : Int) * 1; omega)
        have h2 := Real.mul_le_mul_of_nonneg_right h1 (Real.inv_pos (real_ofNat_pos (natFact_pos (q + 1)))).1
        rwa [Real.one_mul, Real.mul_inv_cancel (real_ofNat_pos (natFact_pos (q + 1))).2.symm] at h2
      have := Real.mul_le_mul_of_nonneg_left (C.norm_nonneg (cexp (xi1 z1))) hinv_le1
      rwa [Real.mul_one] at this
  · -- 7. Uniformly bounded L2-index <= 1 in direction (0, b2)
    refine ⟨1, fun z1 z2 p => ?_⟩
    let S2 : Entire1 := (const (f1Func.eval (xi1 z1))).add (f2Func.shift (xi2 z2))
    have hS2 : ∀ t, S2.eval t = F (vecAdd z1 (vecSmul t vecZero)) (vecAdd z2 (vecSmul t b2)) := fun t => by
      rw [eval_add, eval_const, eval_shift]
      dsimp only [F]
      rw [hxi1_lin, hxi1_zero, C.mul_zero, C.add_zero, hxi2_lin, hxi2_b2, C.mul_one]
    cases p with
    | zero => exact ⟨0, Nat.zero_le 1, Real.le_refl _⟩
    | succ q =>
      refine ⟨1, Nat.le_refl 1, ?_⟩
      rw [dirDeriv_eq_of_slice S2 hS2 (q + 1), dirDeriv_eq_of_slice S2 hS2 1]
      let w := xi2 z2
      have hS2_coeff : ∀ r, 1 ≤ r → S2.coeff r = (f2Func.shift w).coeff r := fun r hr => by
        change (const (f1Func.eval (xi1 z1))).coeff r + (f2Func.shift w).coeff r = _
        have hc0 : (const (f1Func.eval (xi1 z1))).coeff r = 0 := by cases r with | zero => omega | succ _ => rfl
        rw [hc0, C.zero_add]
      rw [hS2_coeff (q + 1) (by omega), hS2_coeff 1 (Nat.le_refl 1)]
      -- Simplify LHS: C.norm (C.ofNat (q+1)! * ((f2Func.derivPow (q+1)).eval w / (q+1)!)) / ((q+1)! * l2^(q+1))
      --             = C.norm ((EFunc.derivPow q).eval w) / ((q+1)! * l2^(q+1))!
      have hLHS_eq : C.norm (C.ofNat (natFact (q + 1)) * (f2Func.shift w).coeff (q + 1)) =
                     C.norm ((EFunc.derivPow q).eval w) := by
        change C.norm (C.ofNat (natFact (q + 1)) * ((f2Func.derivPow (q + 1)).eval w * C.ofReal (Real.inv (Real.ofNat (natFact (q + 1)))))) = _
        rw [C.norm_mul, C.norm_mul, real_ofNat_pow, C.norm_ofReal,
            Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos (q + 1)))).1]
        have hfp := real_ofNat_pos (natFact_pos (q + 1))
        rw [Real.mul_comm (Real.ofNat (natFact (q + 1))), Real.mul_assoc (C.norm _),
            Real.mul_comm (Real.inv (Real.ofNat (natFact (q + 1)))) (Real.ofNat (natFact (q + 1))),
            Real.mul_inv_cancel hfp.2.symm, Real.mul_one]
        rw [eval_eq_of_coeff_eq (f2Func_derivPow_succ q) w]
      have hRHS_eq : C.norm (C.ofNat (natFact 1) * (f2Func.shift w).coeff 1) = C.norm (EFunc.eval w) := by
        change C.norm (C.ofNat (natFact 1) * ((f2Func.derivPow 1).eval w * C.ofReal (Real.inv (Real.ofNat (natFact 1))))) = _
        rw [C.norm_mul, C.norm_mul, real_ofNat_pow, C.norm_ofReal,
            Real.abs_of_nonneg (Real.inv_pos (real_ofNat_pos (natFact_pos 1))).1]
        have hfp := real_ofNat_pos (natFact_pos 1)
        rw [Real.mul_comm (Real.ofNat (natFact 1)), Real.mul_assoc (C.norm _),
            Real.mul_comm (Real.inv (Real.ofNat (natFact 1))) (Real.ofNat (natFact 1)),
            Real.mul_inv_cancel hfp.2.symm, Real.mul_one]
        rw [eval_eq_of_coeff_eq f2Func_derivPow_one w]
      rw [hLHS_eq, hRHS_eq]
      dsimp only [L2]
      change C.norm ((EFunc.derivPow q).eval w) * Real.inv (Real.ofNat (natFact (q + 1)) * l2Weight w ^ (q + 1)) ≤
             C.norm (EFunc.eval w) * Real.inv (Real.ofNat (natFact 1) * l2Weight w ^ 1)
      -- By derivPow_majorant_bound: |E^(q)(w)| / q! ≤ E.majorant(|w|+1) ≤ l2(w) * |E(w)|!
      have hmaj := derivPow_majorant_bound EFunc q w
      have hl2 := EFunc_majorant_le_l2_mul_norm w
      have hcomb : C.norm ((EFunc.derivPow q).eval w) * Real.inv (Real.ofNat (natFact q)) ≤ l2Weight w * C.norm (EFunc.eval w) :=
        Real.le_trans hmaj hl2
      -- Multiply by q! > 0: |E^(q)(w)| ≤ q! * l2(w) * |E(w)|
      have hfq := real_ofNat_pos (natFact_pos q)
      have h1 := Real.mul_le_mul_of_nonneg_right hcomb hfq.1
      rw [Real.mul_assoc (C.norm _), Real.inv_mul_cancel hfq.2.symm, Real.mul_one] at h1
      -- Also q! * l2(w) ≤ (q+1)! * l2(w)^q (since 1 ≤ q+1 and 1 ≤ l2(w)^q, wait: we need q! * l2(w) * l2(w) ≤ (q+1)! * l2(w)^(q+1)!)
      -- Actually: we want |E^(q)(w)| / ((q+1)! * l2(w)^(q+1)) ≤ |E(w)| / l2(w)
      -- Equivalently (multiplying by (q+1)! * l2(w)^(q+1) > 0):
      --   |E^(q)(w)| ≤ |E(w)| * (q+1)! * l2(w)^q!
      -- Wait: for q = 0, LHS = RHS trivially! For q ≥ 1: l2(w) ≤ l2(w)^q (since l2(w) ≥ 1)!
      cases q with
      | zero =>
        change C.norm ((EFunc.derivPow 0).eval w) * Real.inv (Real.ofNat (natFact 1) * l2Weight w ^ 1) ≤
               C.norm (EFunc.eval w) * Real.inv (Real.ofNat (natFact 1) * l2Weight w ^ 1)
        have hE0 : (EFunc.derivPow 0).eval w = EFunc.eval w := by
          unfold eval; congr 1; funext N; congr 1; funext j
          change (C.ofNat 1 * EFunc.coeff (j + 0)) * w ^ j = EFunc.coeff j * w ^ j
          rw [Nat.add_zero]; change (1 * EFunc.coeff j) * w ^ j = _; rw [C.one_mul]
        rw [hE0]; exact Real.le_refl _
      | succ r =>
        -- Here q = r + 1 ≥ 1!
        have hl2_ge1 := l2Weight_ge_one w
        have hl2_pos := l2Weight_pos w
        have hpow_ge1 : 1 ≤ l2Weight w ^ r := by
          have h1p : ∀ k : Nat, (1 : Real) ^ k = 1 := fun k => by induction k with | zero => rfl | succ k ihk => change (1 : Real) ^ k * 1 = 1; rw [ihk, Real.mul_one]
          rw [← h1p r]; exact real_pow_mono Real.zero_lt_one.1 hl2_ge1 r
        have hl2_le_pow : l2Weight w ≤ l2Weight w ^ (r + 1) := by
          change l2Weight w ≤ l2Weight w ^ r * l2Weight w
          have := Real.mul_le_mul_of_nonneg_right hpow_ge1 hl2_pos.1; rwa [Real.one_mul] at this
        have hfact_le : Real.ofNat (natFact (r + 1)) ≤ Real.ofNat (natFact (r + 2)) :=
          (Real.ofQ_le_iff _ _).mpr (by
            have hle : natFact (r + 1) ≤ (r + 2) * natFact (r + 1) := by
              have := Nat.mul_le_mul_right (natFact (r + 1)) (show 1 ≤ r + 2 by omega); rwa [Nat.one_mul] at this
            have := Int.ofNat_le.mpr hle
            change ((natFact (r + 1) : Nat) : Int) * 1 ≤ ((((r + 2) * natFact (r + 1)) : Nat) : Int) * 1; omega)
        have hnum_le : C.norm ((EFunc.derivPow (r + 1)).eval w) ≤
                       C.norm (EFunc.eval w) * (Real.ofNat (natFact (r + 2)) * l2Weight w ^ (r + 1)) := by
          have h2 : l2Weight w * C.norm (EFunc.eval w) * Real.ofNat (natFact (r + 1)) ≤
                    l2Weight w ^ (r + 1) * C.norm (EFunc.eval w) * Real.ofNat (natFact (r + 2)) :=
            Real.le_trans
              (Real.mul_le_mul_of_nonneg_right (Real.mul_le_mul_of_nonneg_right hl2_le_pow (C.norm_nonneg _)) (real_ofNat_nonneg _))
              (Real.mul_le_mul_of_nonneg_left (Real.mul_nonneg (real_pow_nonneg hl2_pos.1 (r + 1)) (C.norm_nonneg _)) hfact_le)
          have hrearr : l2Weight w ^ (r + 1) * C.norm (EFunc.eval w) * Real.ofNat (natFact (r + 2)) =
                        C.norm (EFunc.eval w) * (Real.ofNat (natFact (r + 2)) * l2Weight w ^ (r + 1)) := by
            rw [Real.mul_comm (l2Weight w ^ (r + 1)), Real.mul_assoc, Real.mul_comm (l2Weight w ^ (r + 1))]
          rw [hrearr] at h2
          exact Real.le_trans h1 h2
        -- Divide both sides by (r+2)! * l2(w)^(r+2) > 0!
        have hden_pos : 0 < Real.ofNat (natFact (r + 2)) * l2Weight w ^ (r + 2) :=
          Real.mul_pos (real_ofNat_pos (natFact_pos (r + 2))) (by
            have haux : ∀ k : Nat, 0 < l2Weight w ^ k := fun k => by
              induction k with | zero => exact Real.zero_lt_one | succ k ihk => exact Real.mul_pos ihk hl2_pos
            exact haux (r + 2))
        have hdiv := Real.mul_le_mul_of_nonneg_right hnum_le (Real.inv_pos hden_pos).1
        -- Simplify RHS: |E(w)| * ((r+2)! * l2^(r+1)) * inv((r+2)! * l2^(r+2)) = |E(w)| * inv(1 * l2^1)!
        have hR_eq : C.norm (EFunc.eval w) * (Real.ofNat (natFact (r + 2)) * l2Weight w ^ (r + 1)) *
                     Real.inv (Real.ofNat (natFact (r + 2)) * l2Weight w ^ (r + 2)) =
                     C.norm (EFunc.eval w) * Real.inv (Real.ofNat (natFact 1) * l2Weight w ^ 1) := by
          have h1l : Real.ofNat (natFact 1) * l2Weight w ^ 1 = l2Weight w := by
            change 1 * (1 * l2Weight w) = l2Weight w; rw [Real.one_mul, Real.one_mul]
          rw [h1l, Real.mul_assoc (C.norm (EFunc.eval w))]
          congr 1
          -- (A * B) * inv(A * (B * c)) = inv c!
          let A := Real.ofNat (natFact (r + 2))
          let B := l2Weight w ^ (r + 1)
          have hAB_pos : 0 < A * B := Real.mul_pos (real_ofNat_pos (natFact_pos (r + 2))) (by
            have haux : ∀ k : Nat, 0 < l2Weight w ^ k := fun k => by
              induction k with | zero => exact Real.zero_lt_one | succ k ihk => exact Real.mul_pos ihk hl2_pos
            exact haux (r + 1))
          have hden_pos' : 0 < A * (B * l2Weight w) := hden_pos
          have hprod : (A * (B * l2Weight w)) * ((A * B) * Real.inv (A * (B * l2Weight w))) = (A * (B * l2Weight w)) * Real.inv (l2Weight w) := by
            rw [Real.mul_comm (A * (B * l2Weight w)) ((A * B) * _), Real.mul_assoc (A * B),
                Real.inv_mul_cancel hden_pos'.2.symm, Real.mul_one,
                ← Real.mul_assoc A B (l2Weight w), Real.mul_assoc (A * B),
                Real.mul_inv_cancel hl2_pos.2.symm, Real.mul_one]
          have hcancel := congrArg (Real.inv (A * (B * l2Weight w)) * ·) hprod
          rw [← Real.mul_assoc (Real.inv (A * (B * l2Weight w))) (A * (B * l2Weight w)),
              Real.inv_mul_cancel hden_pos'.2.symm, Real.one_mul] at hcancel
          rw [← Real.mul_assoc (Real.inv (A * (B * l2Weight w))) (A * (B * l2Weight w)),
              Real.inv_mul_cancel hden_pos'.2.symm, Real.one_mul] at hcancel
          exact hcancel
        rwa [hR_eq] at hdiv
  · -- 8. Unbounded L-index in direction b = (b1, b2) for EVERY positive function L!
    intro L hL_pos ⟨N, hN⟩
    -- Pick M := N (multiplicity m + 1 = N + 1 for h, so multiplicity N + 2 > N for F along b!)
    let am := C.ofNat (aSeq N)
    let z1 : Vec n := vecSmul (gFunc.eval am) b1
    let z2 : Vec m := vecSmul am b2
    have hxi1_z1 : xi1 z1 = gFunc.eval am := by
      dsimp only [xi1, z1, vecSmul]; rw [C.mul_assoc, C.mul_inv_cancel hi0, C.mul_one]
    have hxi2_z2 : xi2 z2 = am := by
      dsimp only [xi2, z2, vecSmul]; rw [C.mul_assoc, C.mul_inv_cancel hj0, C.mul_one]
    -- Slice along b = (b1, b2) at (z1, z2):
    -- S(t) = F(z1 + t b1, z2 + t b2) = cexp(g(am) + t) - cexp(g(am + t))
    --      = cexp(g(am)) * cexp(t) * (1 - cexp(u(t)))
    -- where u(t) = g(am + t) - g(am) - t!
    let S : Entire1 := (f1Func.shift (gFunc.eval am)).add (f2Func.shift am)
    have hS : ∀ t, S.eval t = F (vecAdd z1 (vecSmul t b1)) (vecAdd z2 (vecSmul t b2)) := fun t => by
      rw [eval_add, eval_shift, eval_shift]
      dsimp only [F]; rw [hxi1_lin, hxi2_lin, hxi1_z1, hxi2_z2, hxi1_b1, hxi2_b2, C.mul_one]
    -- Define u(t) := ((expComp (hFunc.shift am)).sub (const 1)).integrate!
    -- Check u'(t) = cexp(h(am + t)) - 1 = g'(am + t) - 1, and u(0) = 0, so u(t) = g(am + t) - g(am) - t!
    let uPrime : Entire1 := (expComp (hFunc.shift am)).sub (const 1)
    let u : Entire1 := uPrime.integrate
    have hu_deriv : ∀ j, (u.derivPow 1).coeff j = uPrime.coeff j := derivPow_one_integrate uPrime
    -- Show u.eval t = gFunc.eval (am + t) - gFunc.eval am - t by comparing derivatives & constant term!
    let linT : Entire1 :=
      { coeff := fun j => match j with | 1 => 1 | _ => 0
        conv := fun r hr => by
          refine ⟨r, fun K => ?_⟩
          cases K with
          | zero => exact hr
          | succ k =>
            cases k with
            | zero => change 0 + C.norm 0 * 1 ≤ r; rw [C.norm_zero, Real.zero_mul, Real.add_zero]; exact hr
            | succ p =>
              have hrest : ∀ q, rsum (fun j => C.norm (match j with | 1 => (1 : C) | _ => 0) * r ^ j) (q + 2) = r := fun q => by
                induction q with
                | zero => change (0 + C.norm 0 * 1) + C.norm 1 * (1 * r) = r; rw [C.norm_zero, Real.zero_mul, Real.add_zero, Real.zero_add, C.norm_one, Real.one_mul, Real.one_mul]
                | succ q ihq => change rsum _ (q + 2) + C.norm 0 * r ^ (q + 2) = r; rw [ihq, C.norm_zero, Real.zero_mul, Real.add_zero]
              rw [hrest p]; exact Real.le_refl r }
    have hlinT_eval : ∀ t, linT.eval t = t := fun t => by
      apply C.tendsTo_unique (tendsTo_eval linT t)
      intro eps; refine ⟨2, fun K hK => ?_⟩
      have hsum : ∀ p, csum (fun j => linT.coeff j * t ^ j) (p + 2) = t := fun p => by
        induction p with
        | zero => change (0 + 0 * 1) + 1 * (1 * t) = t; rw [C.zero_mul, C.add_zero, C.zero_add, C.one_mul, C.one_mul]
        | succ p ihp => change csum _ (p + 2) + 0 * t ^ (p + 2) = t; rw [ihp, C.zero_mul, C.add_zero]
      have hK2 : K = (K - 2) + 2 := by omega
      dsimp only; rw [hK2, hsum (K - 2)]
      have hz : t - t = 0 := C.add_neg_cancel t
      rw [hz, C.norm_zero]; exact (Real.invNat_pos eps).1
    let gDiff : Entire1 := ((gFunc.shift am).sub (const (gFunc.eval am))).sub linT
    have hu_eq_gDiff : ∀ j, u.coeff j = gDiff.coeff j := by
      intro j
      cases j with
      | zero =>
        -- Both have coeff 0 = 0!
        have hg0 : (gFunc.shift am).coeff 0 = gFunc.eval am := by
          have h0 := eval_shift gFunc am 0; rw [C.add_zero] at h0; rw [← h0]
          apply C.tendsTo_unique _ (tendsTo_eval (gFunc.shift am) 0)
          intro eps; refine ⟨1, fun K hK => ?_⟩
          have hsum : ∀ p, csum (fun i => (gFunc.shift am).coeff i * (0 : C) ^ i) (p + 1) = (gFunc.shift am).coeff 0 := fun p => by
            induction p with | zero => change 0 + _ * 1 = _; rw [C.zero_add, C.mul_one] | succ p ihp =>
              change csum _ (p + 1) + _ * ((0 : C) ^ p * 0) = _; rw [ihp, C.mul_zero, C.mul_zero, C.add_zero]
          cases K with | zero => omega | succ p =>
            dsimp only; rw [hsum p]; have hz := C.add_neg_cancel ((gFunc.shift am).coeff 0)
            rw [C.sub_eq_add_neg, hz, C.norm_zero]; exact (Real.invNat_pos eps).1
        change 0 = ((gFunc.shift am).coeff 0 + -(gFunc.eval am)) + -(0 : C)
        rw [hg0, C.add_neg_cancel]
        have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
        rw [h0, C.add_zero]
      | succ k =>
        -- Compare via derivPow 1!
        -- First show (gFunc.shift am).derivPow 1 has same coeffs as (gFunc.derivPow 1).shift am = (expComp hFunc).shift am = expComp (hFunc.shift am)!
        have hshift_deriv : ∀ i, ((gFunc.shift am).derivPow 1).coeff i = ((gFunc.derivPow 1).shift am).coeff i := fun i => by
          change C.ofNat (falling (i + 1) 1) * ((gFunc.derivPow (i + 1)).eval am * C.ofReal (Real.inv (Real.ofNat (natFact (i + 1))))) =
                 ((gFunc.derivPow 1).derivPow i).eval am * C.ofReal (Real.inv (Real.ofNat (natFact i)))
          have hfall1 : falling (i + 1) 1 = i + 1 := by simp [falling]
          rw [hfall1, ← C.mul_assoc, C.mul_comm (C.ofNat (i + 1)), C.mul_assoc]
          have hfact_c : C.ofNat (i + 1) * C.ofReal (Real.inv (Real.ofNat (natFact (i + 1)))) =
                         C.ofReal (Real.inv (Real.ofNat (natFact i))) := by
            apply C.ext
            · change Real.ofNat (i + 1) * Real.inv (Real.ofNat ((i + 1) * natFact i)) - 0 * 0 = Real.inv (Real.ofNat (natFact i))
              rw [Real.mul_zero, Real.sub_eq_add_neg]
              have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
              rw [h0, Real.add_zero]
              have hprod : Real.ofNat ((i + 1) * natFact i) * Real.inv (Real.ofNat (natFact i)) = Real.ofNat (i + 1) := by
                rw [real_ofNat_mul, Real.mul_assoc, Real.mul_inv_cancel (real_ofNat_pos (natFact_pos i)).2.symm, Real.mul_one]
              have hm1 := real_ofNat_pos (Nat.mul_pos (Nat.succ_pos i) (natFact_pos i))
              have h2 := congrArg (· * Real.inv (Real.ofNat ((i + 1) * natFact i))) hprod
              rw [Real.mul_comm (Real.ofNat ((i + 1) * natFact i)), Real.mul_assoc,
                  Real.mul_inv_cancel hm1.2.symm, Real.mul_one] at h2
              exact h2.symm
            · change Real.ofNat (i + 1) * 0 + 0 * _ = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
          rw [hfact_c, eval_eq_of_coeff_eq (derivPow_succ gFunc i) am]
        have hg_exp : ∀ t, ((gFunc.derivPow 1).shift am).eval t = (expComp (hFunc.shift am)).eval t := fun t => by
          rw [eval_shift, eval_expComp, eval_shift]
          have hd : (gFunc.derivPow 1).eval (am + t) = (expComp hFunc).eval (am + t) :=
            eval_eq_of_coeff_eq (derivPow_one_integrate (expComp hFunc)) (am + t)
          rw [hd, eval_expComp]
        have hgd_coeff : (gDiff.derivPow 1).coeff k = uPrime.coeff k := by
          have h1 : (gDiff.derivPow 1).coeff k = ((gFunc.shift am).derivPow 1).coeff k - (const 1).coeff k := by
            change C.ofNat (falling (k + 1) 1) * (((gFunc.shift am).coeff (k + 1) + -((const (gFunc.eval am)).coeff (k + 1))) + -(linT.coeff (k + 1))) = _
            have hc0 : (const (gFunc.eval am)).coeff (k + 1) = 0 := rfl
            rw [hc0]
            have h0 : -(0 : C) = 0 := by have := C.add_neg_cancel (0 : C); rwa [C.zero_add] at this
            rw [h0, C.add_zero, C.left_distrib]
            congr 1
            have hneg_m : C.ofNat (falling (k + 1) 1) * (-(linT.coeff (k + 1))) = -(C.ofNat (falling (k + 1) 1) * linT.coeff (k + 1)) := by
              have h : C.ofNat (falling (k + 1) 1) * linT.coeff (k + 1) + C.ofNat (falling (k + 1) 1) * (-(linT.coeff (k + 1))) = 0 := by
                rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
              have h2 := congrArg (-(C.ofNat (falling (k + 1) 1) * linT.coeff (k + 1)) + ·) h
              rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
            rw [hneg_m]; congr 1
            cases k with
            | zero => change C.ofNat (falling 1 1) * 1 = 1; simp [falling]; exact C.mul_one 1
            | succ _ => change C.ofNat (falling _ 1) * 0 = 0; exact C.mul_zero _
          rw [h1, hshift_deriv k, coeff_eq_of_eval_eq _ _ hg_exp k]; rfl
        have hboth : (u.derivPow 1).coeff k = (gDiff.derivPow 1).coeff k := by rw [hu_deriv k, hgd_coeff]
        change C.ofNat (falling (k + 1) 1) * u.coeff (k + 1) = C.ofNat (falling (k + 1) 1) * gDiff.coeff (k + 1) at hboth
        have hfall1 : falling (k + 1) 1 = k + 1 := by simp [falling]
        rw [hfall1] at hboth
        have hne : C.ofNat (k + 1) ≠ 0 := fun hz => (real_ofNat_pos (Nat.succ_pos k)).2 (congrArg C.re hz).symm
        have hcancel := congrArg (C.inv (C.ofNat (k + 1)) * ·) hboth
        rw [← C.mul_assoc, ← C.mul_assoc, C.mul_comm (C.inv _), C.mul_inv_cancel hne, C.one_mul, C.one_mul] at hcancel
        exact hcancel
    -- Now compute the exact vanishing order of S!
    -- 1. hFunc.shift am vanishes to order N + 1 (by hFunc_shift_order N)
    have hh_ord := hFunc_shift_order N
    -- 2. uPrime = expComp (hFunc.shift am) - 1 vanishes to order N + 1, with coeff (N+1) = (hFunc.shift am).coeff (N+1) ≠ 0!
    have huP_ord := exp_sub_one_order (hFunc.shift am) (d := N + 1) (by omega) hh_ord.1
    -- 3. u = uPrime.integrate vanishes to order N + 2, with u.coeff (N + 2) ≠ 0!
    have hu_van : ∀ j, j < N + 2 → u.coeff j = 0 := fun j hj => by
      cases j with
      | zero => rfl
      | succ k =>
        change uPrime.coeff k * C.ofReal (Real.inv (Real.ofNat (k + 1))) = 0
        rw [huP_ord.1 k (by omega), C.zero_mul]
    have hu_ne : u.coeff (N + 2) ≠ 0 := by
      change uPrime.coeff (N + 1) * C.ofReal (Real.inv (Real.ofNat (N + 2))) ≠ 0
      rw [huP_ord.2]
      intro hz
      have hmul := congrArg (· * C.ofNat (N + 2)) hz
      rw [C.zero_mul, C.mul_assoc] at hmul
      have h1 : C.ofReal (Real.inv (Real.ofNat (N + 2))) * C.ofNat (N + 2) = 1 := by
        apply C.ext
        · change Real.inv (Real.ofNat (N + 2)) * Real.ofNat (N + 2) - 0 * 0 = 1
          rw [Real.inv_mul_cancel (real_ofNat_pos (Nat.succ_pos (N + 1))).2.symm, Real.mul_zero, Real.sub_eq_add_neg]
          have h0 : -(0 : Real) = 0 := by have := Real.add_neg_cancel (0 : Real); rwa [Real.zero_add] at this
          rw [h0, Real.add_zero]
        · change Real.inv (Real.ofNat (N + 2)) * 0 + 0 * Real.ofNat (N + 2) = 0; rw [Real.mul_zero, Real.zero_mul, Real.add_zero]
      rw [h1, C.mul_one] at hmul
      exact hh_ord.2 hmul
    -- 4. wSeries := (expComp u).sub (const 1) vanishes to order N + 2, with coeff (N+2) = u.coeff (N+2) ≠ 0!
    have hw_ord := exp_sub_one_order u (d := N + 2) (by omega) hu_van
    -- 5. S(t) = -(cexp(g(am)) * cexp(t)) * (cexp(u(t)) - 1)!
    let preF : Entire1 := (smul (cexp (gFunc.eval am)) expSeries).neg
    let wSeries : Entire1 := (expComp u).sub (const 1)
    have hS_prod : ∀ t, S.eval t = (preF.mul wSeries).eval t := fun t => by
      have hu_eval : u.eval t = gFunc.eval (am + t) - gFunc.eval am - t := by
        have h1 : u.eval t = gDiff.eval t := by unfold eval; congr 1; funext K; congr 1; funext j; rw [hu_eq_gDiff j]
        rw [h1]; unfold gDiff; rw [eval_sub, eval_sub, eval_shift, eval_const, hlinT_eval t]
      rw [eval_mul, eval_neg, eval_smul, eval_sub, eval_expComp, eval_const, hu_eval]
      unfold S f1Func f2Func; rw [eval_add, eval_shift, eval_shift, eval_neg, eval_expComp]
      change cexp (gFunc.eval am + t) + -(cexp (gFunc.eval (am + t))) =
             -(cexp (gFunc.eval am) * cexp t) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1)
      rw [← cexp_add]
      have hneg_m : -(cexp (gFunc.eval am + t)) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1) =
                    -(cexp (gFunc.eval am + t) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1)) := by
        have h : cexp (gFunc.eval am + t) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1) +
                 (-(cexp (gFunc.eval am + t))) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1) = 0 := by
          rw [← C.right_distrib, C.add_neg_cancel, C.zero_mul]
        have h2 := congrArg (-(cexp (gFunc.eval am + t) * (cexp (gFunc.eval (am + t) - gFunc.eval am - t) - 1)) + ·) h
        rw [← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
      rw [hneg_m, C.sub_eq_add_neg, C.left_distrib, ← cexp_add]
      have hexp_eq : (gFunc.eval am + t) + (gFunc.eval (am + t) - gFunc.eval am - t) = gFunc.eval (am + t) := by
        rw [C.sub_eq_add_neg, C.sub_eq_add_neg, C.add_assoc (gFunc.eval am) t,
            ← C.add_assoc t (gFunc.eval (am + t) + -gFunc.eval am) (-t),
            C.add_comm t (gFunc.eval (am + t) + -gFunc.eval am), C.add_assoc (gFunc.eval (am + t) + -gFunc.eval am) t (-t),
            C.add_neg_cancel, C.add_zero, C.add_comm (gFunc.eval (am + t)) (-gFunc.eval am),
            ← C.add_assoc (gFunc.eval am), C.add_neg_cancel, C.zero_add]
      rw [hexp_eq]
      have hneg1 : cexp (gFunc.eval am + t) * (-1) = -(cexp (gFunc.eval am + t)) := by
        have h : cexp (gFunc.eval am + t) * 1 + cexp (gFunc.eval am + t) * (-1) = 0 := by
          rw [← C.left_distrib, C.add_neg_cancel, C.mul_zero]
        have h2 := congrArg (-(cexp (gFunc.eval am + t)) + ·) h
        rw [C.mul_one, ← C.add_assoc, C.neg_add_cancel, C.zero_add, C.add_zero] at h2; exact h2
      rw [hneg1]
      have hneg_add : ∀ a b : C, -(a + -b) = b + -a := fun a b => by
        apply C.ext <;> (change -(_ + -_) = _ + -_; rw [C.neg_add_real, Real.neg_neg, Real.add_comm])
      rw [hneg_add]
    have hS_coeff := coeff_eq_of_eval_eq S (preF.mul wSeries) hS_prod
    -- 6. Therefore S.coeff k = 0 for all k ≤ N (in fact k < N + 2), and S.coeff (N + 2) ≠ 0!
    have hS_zero : ∀ k, k ≤ N → S.coeff k = 0 := fun k hk => by
      rw [hS_coeff k]
      change csum (fun j => preF.coeff j * wSeries.coeff (k - j)) (k + 1) = 0
      have hz : ∀ p, p ≤ k + 1 → csum (fun j => preF.coeff j * wSeries.coeff (k - j)) p = 0 := fun p hp => by
        induction p with | zero => rfl | succ q ihq =>
          change csum _ q + preF.coeff q * wSeries.coeff (k - q) = 0
          rw [ihq (by omega), hw_ord.1 (k - q) (by omega), C.mul_zero, C.add_zero]
      exact hz (k + 1) (Nat.le_refl _)
    have hS_ne : S.coeff (N + 2) ≠ 0 := by
      rw [hS_coeff (N + 2)]
      change csum (fun j => preF.coeff j * wSeries.coeff (N + 2 - j)) (N + 3) ≠ 0
      -- Only j = 0 gives wSeries.coeff (N+2) ≠ 0; all j ≥ 1 give N+2 - j < N+2, so 0!
      have hval : csum (fun j => preF.coeff j * wSeries.coeff (N + 2 - j)) (N + 3) = preF.coeff 0 * wSeries.coeff (N + 2) := by
        have haux : ∀ p, 1 ≤ p → p ≤ N + 3 → csum (fun j => preF.coeff j * wSeries.coeff (N + 2 - j)) p = preF.coeff 0 * wSeries.coeff (N + 2) := by
          intro p hp1 hp2
          induction hp1 with
          | refl => change 0 + preF.coeff 0 * wSeries.coeff (N + 2 - 0) = _; rw [Nat.sub_zero, C.zero_add]
          | @step q hq ihq =>
            have hq1 : 1 ≤ q := hq
            change csum _ q + preF.coeff q * wSeries.coeff (N + 2 - q) = _
            rw [ihq (by omega), hw_ord.1 (N + 2 - q) (by omega), C.mul_zero, C.add_zero]
        exact haux (N + 3) (by omega) (Nat.le_refl _)
      rw [hval, hw_ord.2]
      have hpre0 : preF.coeff 0 = -(cexp (gFunc.eval am)) := by
        change -(cexp (gFunc.eval am) * C.ofReal (Real.inv (Real.ofNat 1))) = _
        have hinv1 : Real.inv (Real.ofNat 1) = 1 := by have := Real.mul_inv_cancel Real.zero_ne_one.symm; rwa [Real.one_mul] at this
        rw [hinv1]; change -(cexp (gFunc.eval am) * 1) = _; rw [C.mul_one]
      rw [hpre0]
      intro hz
      have hnorm := congrArg C.norm hz
      rw [C.norm_mul, C.norm_neg, C.norm_zero] at hnorm
      have hu_pos : 0 < C.norm (u.coeff (N + 2)) := ⟨C.norm_nonneg _, fun h => hu_ne (C.norm_eq_zero.mp h.symm)⟩
      exact (Real.mul_pos (cexp_norm_pos (gFunc.eval am)) hu_pos).2 hnorm.symm
    -- 7. Contradiction with hN z1 z2 (N + 2)!
    obtain ⟨k, hk_le, hk_ineq⟩ := hN z1 z2 (N + 2)
    rw [dirDeriv_eq_of_slice S hS (N + 2), dirDeriv_eq_of_slice S hS k, hS_zero k hk_le, C.mul_zero, C.norm_zero, Real.zero_mul] at hk_ineq
    -- LHS > 0 while RHS = 0!
    have hL_pos_z := hL_pos z1 z2
    have hpow_pos : ∀ r : Nat, 0 < (L z1 z2) ^ r := fun r => by
      induction r with | zero => exact Real.zero_lt_one | succ r ihr => exact Real.mul_pos ihr hL_pos_z
    have hLHS_pos : 0 < C.norm (C.ofNat (natFact (N + 2)) * S.coeff (N + 2)) *
                        Real.inv (Real.ofNat (natFact (N + 2)) * (L z1 z2) ^ (N + 2)) := by
      rw [C.norm_mul, real_ofNat_pow]
      have hS_pos : 0 < C.norm (S.coeff (N + 2)) := ⟨C.norm_nonneg _, fun h => hS_ne (C.norm_eq_zero.mp h.symm)⟩
      exact Real.mul_pos (Real.mul_pos (real_ofNat_pos (natFact_pos (N + 2))) hS_pos)
                         (Real.inv_pos (Real.mul_pos (real_ofNat_pos (natFact_pos (N + 2))) (hpow_pos (N + 2))))
    exact Real.not_lt_of_le hk_ineq hLHS_pos

end Problem15

#print axioms Problem15.problem15_negative_resolution



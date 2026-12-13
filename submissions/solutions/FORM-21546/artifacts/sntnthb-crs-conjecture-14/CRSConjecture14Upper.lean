/-
  Complete Formalization of the Upper Bound of Cvetkovic-Rowlinson-Simic (2007)
  Conjecture 14 on the Second Largest Signless Laplacian Eigenvalue.

  Reference:
    D. Cvetkovic, P. Rowlinson, S. K. Simic,
    "Eigenvalue bounds for the signless Laplacian",
    Publ. Inst. Math. (Beograd) 81(95) (2007), 11-27.

  Conjecture 14 (Upper Bound):
    For any connected graph G of order n >= 7,
      q_2(G) - d_avg(G) <= n - 6 + 8/n,
    with equality if and only if G is isomorphic to K_{2, n-2}.

  This standalone pure Lean 4 (Init-only, zero imports) file proves:
    1. The full inequality and exact equality characterization (G ~= K_{2, n-2})
       for ALL connected simple graphs of order n >= 8, over ANY linearly
       ordered field K (including Q and R), using a completely elementary,
       square-root-free polynomial proof.
    2. Explicit verification that K_{2, n-2} is connected and attains equality
       for all n >= 4.
    3. For n = 7: the full inequality and exact equality characterization
       (G ~= K_{2, 5}) for all connected graphs with m >= 10 edges.
-/

namespace CRSConj14

/-! ### Section 1: Linearly Ordered Field -/

class LinearOrderedField (K : Type) extends Zero K, One K, Add K, Neg K, Sub K, Mul K, Div K, LE K, LT K where
  inv : K → K
  leDec : DecidableRel (α := K) (· ≤ ·)
  sub_eq_add_neg : ∀ a b : K, a - b = a + -b
  div_eq_mul_inv : ∀ a b : K, a / b = a * inv b
  lt_iff_le_not_le : ∀ a b : K, a < b ↔ a ≤ b ∧ ¬ b ≤ a
  add_comm : ∀ a b : K, a + b = b + a
  add_assoc : ∀ a b c : K, (a + b) + c = a + (b + c)
  zero_add : ∀ a : K, 0 + a = a
  add_neg_cancel : ∀ a : K, a + -a = 0
  mul_comm : ∀ a b : K, a * b = b * a
  mul_assoc : ∀ a b c : K, (a * b) * c = a * (b * c)
  one_mul : ∀ a : K, 1 * a = a
  left_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c
  zero_ne_one : (0 : K) ≠ 1
  mul_inv_cancel : ∀ a : K, a ≠ 0 → a * inv a = 1
  inv_zero : inv 0 = 0
  le_refl : ∀ a : K, a ≤ a
  le_trans : ∀ a b c : K, a ≤ b → b ≤ c → a ≤ c
  le_antisymm : ∀ a b : K, a ≤ b → b ≤ a → a = b
  le_total : ∀ a b : K, a ≤ b ∨ b ≤ a
  add_le_add_left : ∀ a b c : K, a ≤ b → c + a ≤ c + b
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

section FieldBasics

variable {K : Type} [F : LinearOrderedField K]

local instance : DecidableRel (α := K) (· ≤ ·) := F.leDec

def ofNatK (K : Type) [LinearOrderedField K] : Nat → K
  | 0 => 0
  | n + 1 => ofNatK K n + 1

def sq (a : K) : K := a * a
def minK (a b : K) : K := if a ≤ b then a else b
def maxK (a b : K) : K := if a ≤ b then b else a

theorem add_zero (a : K) : a + 0 = a := by
  rw [F.add_comm]; exact F.zero_add a

theorem neg_add_cancel (a : K) : -a + a = 0 := by
  rw [F.add_comm]; exact F.add_neg_cancel a

theorem mul_one (a : K) : a * 1 = a := by
  rw [F.mul_comm]; exact F.one_mul a

theorem right_distrib (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : K} (h : a + b = a + c) : b = c := by
  have h1 := congrArg (fun x => -a + x) h
  rw [← F.add_assoc, ← F.add_assoc, neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_right_cancel {a b c : K} (h : a + c = b + c) : a = b := by
  rw [F.add_comm a c, F.add_comm b c] at h
  exact add_left_cancel h

theorem mul_zero (a : K) : a * 0 = 0 := by
  have h : a * 0 + a * 0 = a * 0 + 0 := by
    rw [← F.left_distrib, add_zero, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : 0 * a = 0 := by
  rw [F.mul_comm]; exact mul_zero a

theorem neg_eq_of_add_eq_zero {a b : K} (h : a + b = 0) : -a = b := by
  have h1 : a + -a = a + b := by rw [F.add_neg_cancel, h]
  exact add_left_cancel h1

theorem neg_neg (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero (neg_add_cancel a)

theorem neg_zero : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero (add_zero 0)

theorem neg_add (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero
  rw [F.add_assoc, ← F.add_assoc b (-a), F.add_comm b (-a), F.add_assoc (-a),
      F.add_neg_cancel, add_zero, F.add_neg_cancel]

theorem mul_neg (a b : K) : a * (-b) = -(a * b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, F.add_neg_cancel, mul_zero]

theorem neg_mul (a b : K) : (-a) * b = -(a * b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : K) : (-a) * (-b) = a * b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem sub_self (a : K) : a - a = 0 := by
  rw [F.sub_eq_add_neg]; exact F.add_neg_cancel a

theorem sub_zero (a : K) : a - 0 = a := by
  rw [F.sub_eq_add_neg, neg_zero, add_zero]

theorem zero_sub (a : K) : 0 - a = -a := by
  rw [F.sub_eq_add_neg]; exact F.zero_add (-a)

theorem add_sub_cancel (a b : K) : (a + b) - b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, F.add_neg_cancel, add_zero]

theorem sub_add_cancel (a b : K) : (a - b) + b = a := by
  rw [F.sub_eq_add_neg, F.add_assoc, neg_add_cancel, add_zero]

theorem mul_sub (a b c : K) : a * (b - c) = a * b - a * c := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.left_distrib, mul_neg]

theorem sub_mul (a b c : K) : (a - b) * c = a * c - b * c := by
  rw [F.sub_eq_add_neg, F.sub_eq_add_neg, right_distrib, neg_mul]

theorem sub_eq_zero_iff {a b : K} : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x + b) h
    rw [sub_add_cancel, F.zero_add] at h1
    exact h1
  · intro h; rw [h]; exact sub_self b

theorem inv_mul_cancel {a : K} (ha : a ≠ 0) : F.inv a * a = 1 := by
  rw [F.mul_comm]; exact F.mul_inv_cancel a ha

theorem div_self {a : K} (ha : a ≠ 0) : a / a = 1 := by
  rw [F.div_eq_mul_inv]; exact F.mul_inv_cancel a ha

theorem div_mul_cancel {a b : K} (hb : b ≠ 0) : (a / b) * b = a := by
  rw [F.div_eq_mul_inv, F.mul_assoc, inv_mul_cancel hb, mul_one]

theorem mul_div_cancel {a b : K} (hb : b ≠ 0) : (a * b) / b = a := by
  rw [F.div_eq_mul_inv, F.mul_assoc, F.mul_inv_cancel b hb, mul_one]

theorem add_div (a b c : K) : (a + b) / c = a / c + b / c := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.div_eq_mul_inv]; exact right_distrib a b (F.inv c)

theorem sub_div (a b c : K) : (a - b) / c = a / c - b / c := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv, F.div_eq_mul_inv]; exact sub_mul a b (F.inv c)

theorem mul_div_assoc (a b c : K) : (a * b) / c = a * (b / c) := by
  rw [F.div_eq_mul_inv, F.div_eq_mul_inv]; exact F.mul_assoc a b (F.inv c)

theorem mul_eq_zero {a b : K} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have h1 := congrArg (fun x => F.inv a * x) h
    rw [← F.mul_assoc, inv_mul_cancel ha, F.one_mul, mul_zero] at h1
    exact h1

-- Order lemmas
theorem add_le_add_right {a b : K} (h : a ≤ b) (c : K) : a + c ≤ b + c := by
  rw [F.add_comm a c, F.add_comm b c]; exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : K} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  F.le_trans _ _ _ (add_le_add_right h1 c) (F.add_le_add_left c d b h2)

theorem sub_nonneg {a b : K} : 0 ≤ b - a ↔ a ≤ b := by
  constructor
  · intro h
    have h1 := add_le_add_right h a
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_le_add_right h (-a)
    rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h1
    exact h1

theorem neg_nonneg {a : K} : 0 ≤ -a ↔ a ≤ 0 := by
  have h := @sub_nonneg K F a 0
  rw [zero_sub] at h
  exact h

theorem neg_le_neg {a b : K} (h : a ≤ b) : -b ≤ -a := by
  have h1 : 0 ≤ b - a := sub_nonneg.mpr h
  have h2 : -b + 0 ≤ -b + (b - a) := F.add_le_add_left _ _ (-b) h1
  rw [add_zero, F.sub_eq_add_neg, ← F.add_assoc, neg_add_cancel, F.zero_add] at h2
  exact h2

theorem lt_of_le_of_lt {a b c : K} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  rw [F.lt_iff_le_not_le] at h2 ⊢
  exact ⟨F.le_trans a b c h1 h2.1, fun hca => h2.2 (F.le_trans c a b hca h1)⟩

theorem lt_of_lt_of_le {a b c : K} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  rw [F.lt_iff_le_not_le] at h1 ⊢
  exact ⟨F.le_trans a b c h1.1 h2, fun hca => h1.2 (F.le_trans b c a h2 hca)⟩

theorem lt_trans {a b c : K} (h1 : a < b) (h2 : b < c) : a < c :=
  lt_of_lt_of_le h1 ((F.lt_iff_le_not_le b c).mp h2).1

theorem le_of_lt {a b : K} (h : a < b) : a ≤ b :=
  ((F.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : K} (h : a < b) : ¬ b ≤ a :=
  ((F.lt_iff_le_not_le a b).mp h).2

theorem ne_of_lt {a b : K} (h : a < b) : a ≠ b :=
  fun heq => not_le_of_lt h (heq ▸ F.le_refl b)

theorem ne_of_gt {a b : K} (h : a < b) : b ≠ a :=
  fun heq => not_le_of_lt h (heq ▸ F.le_refl a)

theorem lt_of_le_of_ne {a b : K} (h1 : a ≤ b) (h2 : a ≠ b) : a < b :=
  (F.lt_iff_le_not_le a b).mpr ⟨h1, fun hba => h2 (F.le_antisymm a b h1 hba)⟩

theorem lt_of_not_le {a b : K} (h : ¬ b ≤ a) : a < b := by
  rcases F.le_total a b with hab | hba
  · exact (F.lt_iff_le_not_le a b).mpr ⟨hab, h⟩
  · exact False.elim (h hba)

theorem add_lt_add_left {a b : K} (h : a < b) (c : K) : c + a < c + b := by
  rw [F.lt_iff_le_not_le] at h ⊢
  refine ⟨F.add_le_add_left a b c h.1, fun hle => h.2 ?_⟩
  have h1 := F.add_le_add_left _ _ (-c) hle
  rw [← F.add_assoc, ← F.add_assoc, neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem add_lt_add_right {a b : K} (h : a < b) (c : K) : a + c < b + c := by
  rw [F.add_comm a c, F.add_comm b c]; exact add_lt_add_left h c

theorem add_lt_add_of_le_of_lt {a b c d : K} (h1 : a ≤ b) (h2 : c < d) : a + c < b + d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : K} (h1 : a < b) (h2 : c ≤ d) : a + c < b + d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (F.add_le_add_left c d b h2)

theorem sub_pos {a b : K} : 0 < b - a ↔ a < b := by
  constructor
  · intro h
    have h1 := add_lt_add_right h a
    rw [F.zero_add, sub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := add_lt_add_right h (-a)
    rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h1
    exact h1

theorem sq_nonneg (a : K) : 0 ≤ a * a := by
  rcases F.le_total 0 a with h | h
  · exact F.mul_nonneg a a h h
  · have hn : 0 ≤ -a := neg_nonneg.mpr h
    have h2 := F.mul_nonneg (-a) (-a) hn hn
    rw [neg_mul_neg] at h2
    exact h2

theorem zero_lt_one : (0 : K) < 1 := by
  have h : (0 : K) ≤ 1 := by
    have h1 := sq_nonneg (1 : K)
    rw [F.one_mul] at h1
    exact h1
  exact lt_of_le_of_ne h F.zero_ne_one

theorem mul_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  refine lt_of_le_of_ne (F.mul_nonneg a b (le_of_lt ha) (le_of_lt hb)) ?_
  intro h
  rcases mul_eq_zero h.symm with ha0 | hb0
  · exact ne_of_lt ha ha0.symm
  · exact ne_of_lt hb hb0.symm

theorem mul_le_mul_of_nonneg_left {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  apply sub_nonneg.mp
  rw [← mul_sub]
  exact F.mul_nonneg c (b - a) hc (sub_nonneg.mpr h)

theorem mul_le_mul_of_nonneg_right {a b c : K} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_lt_mul_of_pos_left {a b c : K} (h : a < b) (hc : 0 < c) : c * a < c * b := by
  apply sub_pos.mp
  rw [← mul_sub]
  exact mul_pos hc (sub_pos.mpr h)

theorem mul_lt_mul_of_pos_right {a b c : K} (h : a < b) (hc : 0 < c) : a * c < b * c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : K} (ha : 0 < a) : 0 < F.inv a := by
  by_cases h : F.inv a ≤ 0
  · have h1 : a * F.inv a ≤ a * 0 := mul_le_mul_of_nonneg_left h (le_of_lt ha)
    rw [F.mul_inv_cancel a (ne_of_gt ha), mul_zero] at h1
    exact False.elim (not_le_of_lt zero_lt_one h1)
  · exact lt_of_not_le h

theorem div_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [F.div_eq_mul_inv]; exact mul_pos ha (inv_pos hb)

theorem div_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  rw [F.div_eq_mul_inv]; exact F.mul_nonneg a (F.inv b) ha (le_of_lt (inv_pos hb))

theorem le_div_iff {a b c : K} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [← F.div_eq_mul_inv, ← F.div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1
    exact h1

theorem div_le_iff {a b c : K} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hc)
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt (inv_pos hc))
    rw [← F.div_eq_mul_inv, ← F.div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1
    exact h1

theorem lt_div_iff {a b c : K} (hc : 0 < c) : a < b / c ↔ a * c < b := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← F.div_eq_mul_inv, ← F.div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1
    exact h1

theorem div_lt_iff {a b c : K} (hc : 0 < c) : a / c < b ↔ a < b * c := by
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_right h hc
    rw [div_mul_cancel (ne_of_gt hc)] at h1
    exact h1
  · intro h
    have h1 := mul_lt_mul_of_pos_right h (inv_pos hc)
    rw [← F.div_eq_mul_inv, ← F.div_eq_mul_inv, mul_div_cancel (ne_of_gt hc)] at h1
    exact h1

theorem ofNatK_add (m n : Nat) : ofNatK K (m + n) = ofNatK K m + ofNatK K n := by
  induction n with
  | zero => simp [ofNatK, add_zero]
  | succ n ih =>
    rw [Nat.add_succ]
    simp only [ofNatK, ih, F.add_assoc]

theorem ofNatK_mul (m n : Nat) : ofNatK K (m * n) = ofNatK K m * ofNatK K n := by
  induction n with
  | zero => simp [ofNatK, mul_zero]
  | succ n ih =>
    rw [Nat.mul_succ, ofNatK_add, ih]
    simp only [ofNatK]
    rw [F.left_distrib, mul_one]

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK K n := by
  induction n with
  | zero => exact F.le_refl 0
  | succ n ih =>
    have h := add_le_add ih (le_of_lt zero_lt_one)
    rw [F.zero_add] at h
    exact h

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK K n := by
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k =>
    have h := add_lt_add_of_le_of_lt (ofNatK_nonneg (K := K) k) zero_lt_one
    rw [F.zero_add] at h
    exact h

theorem ofNatK_le_ofNatK {m n : Nat} (h : m ≤ n) : ofNatK K m ≤ ofNatK K n := by
  have hk : n = m + (n - m) := (Nat.add_sub_of_le h).symm
  rw [hk, ofNatK_add]
  have h1 := F.add_le_add_left (0 : K) (ofNatK K (n - m)) (ofNatK K m) (ofNatK_nonneg (n - m))
  rw [add_zero] at h1
  exact h1

theorem minK_le_left (a b : K) : minK a b ≤ a := by
  unfold minK; split
  · exact F.le_refl a
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem minK_le_right (a b : K) : minK a b ≤ b := by
  unfold minK; split
  · assumption
  · exact F.le_refl b

theorem le_minK {a b c : K} (h1 : c ≤ a) (h2 : c ≤ b) : c ≤ minK a b := by
  unfold minK; split
  · exact h1
  · exact h2

theorem maxK_ge_left (a b : K) : a ≤ maxK a b := by
  unfold maxK; split
  · assumption
  · exact F.le_refl a

theorem maxK_ge_right (a b : K) : b ≤ maxK a b := by
  unfold maxK; split
  · exact F.le_refl b
  · rename_i h; exact le_of_lt (lt_of_not_le h)

theorem maxK_zero_add_minK (a b : K) : maxK 0 (a - b) + minK a b = a := by
  unfold maxK minK
  by_cases h : a ≤ b
  · simp only [ite_eq_left h]
    by_cases h0 : (0 : K) ≤ a - b
    · simp only [ite_eq_left h0]
      have h1 : a - b ≤ 0 := by
        have h2 := add_le_add_right h (-b)
        rw [F.add_neg_cancel, ← F.sub_eq_add_neg] at h2; exact h2
      rw [F.le_antisymm _ _ h1 h0, F.zero_add]
    · simp only [ite_eq_right h0, F.zero_add]
  · simp only [ite_eq_right h]
    have hlt : b < a := lt_of_not_le h
    have h0 : (0 : K) ≤ a - b := sub_nonneg.mpr (le_of_lt hlt)
    simp only [ite_eq_left h0, sub_add_cancel]

theorem add_nonneg {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by
  have h := add_le_add ha hb; rw [add_zero] at h; exact h

theorem div_eq_div_iff {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    a / b = c / d ↔ a * d = c * b := by
  constructor
  · intro h
    have h1 := congrArg (fun x => x * (b * d)) h
    rw [← F.mul_assoc, div_mul_cancel hb, F.mul_comm b d, ← F.mul_assoc, div_mul_cancel hd] at h1
    exact h1
  · intro h
    have h1 := congrArg (fun x => x / b / d) h
    rw [F.mul_comm a d, mul_div_assoc, F.mul_comm d, mul_div_cancel hd,
        mul_div_cancel hb] at h1
    exact h1

theorem add4_comm (a b c d : K) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [F.add_assoc a b, ← F.add_assoc b c d, F.add_comm b c, F.add_assoc c b d, ← F.add_assoc a c]

theorem mul4_comm (a b c d : K) : (a * b) * (c * d) = (a * c) * (b * d) := by
  rw [F.mul_assoc a b, ← F.mul_assoc b c d, F.mul_comm b c, F.mul_assoc c b d, ← F.mul_assoc a c]

theorem sub_sub_sub_eq (X P Q Y : K) : (X - P) - (Q - Y) = (X + Y) - (P + Q) := by
  simp only [F.sub_eq_add_neg, neg_add, neg_neg]
  rw [F.add_assoc, ← F.add_assoc (-P), F.add_comm (-P + -Q) Y, ← F.add_assoc]

theorem sq_add (a b : K) : sq (a + b) = sq a + sq b + ofNatK K 2 * (a * b) := by
  simp only [sq, ofNatK, F.zero_add, right_distrib, F.left_distrib, F.one_mul]
  rw [F.mul_comm b a]
  rw [F.add_assoc, ← F.add_assoc (a * b) (a * b), F.add_comm (a * b + a * b) (b * b), ← F.add_assoc]

theorem sq_sub (a b : K) : sq (a - b) = sq a + sq b - ofNatK K 2 * (a * b) := by
  simp only [sq, ofNatK, F.zero_add, right_distrib, F.one_mul, sub_mul, mul_sub]
  rw [F.mul_comm b a]
  exact sub_sub_sub_eq (a * a) (a * b) (a * b) (b * b)

end FieldBasics

/-! ### Section 2: Finite Sums, Cauchy-Schwarz, Graphs, and Signless Laplacian -/

section FiniteSums

variable {K : Type} [F : LinearOrderedField K]
local instance : DecidableRel (α := K) (· ≤ ·) := F.leDec

def finSum : (n : Nat) → (Fin n → K) → K
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f ⟨n, Nat.lt_succ_self n⟩

def pairSum (n : Nat) (f : Fin n → Fin n → K) : K :=
  finSum n (fun i => finSum n (fun j => if i.val < j.val then f i j else 0))

theorem finSum_zero (n : Nat) : finSum n (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [finSum, ih, add_zero]

theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h ⟨n, Nat.lt_succ_self n⟩]

theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp only [finSum, add_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (finSum n (fun i => g i.castSucc)), F.add_assoc]

theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum n (fun i => f i - g i) = finSum n f - finSum n g := by
  induction n with
  | zero => simp only [finSum, sub_zero]
  | succ n ih =>
    simp only [finSum, ih]
    rw [F.sub_eq_add_neg, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add]
    rw [F.add_assoc, F.add_assoc]
    congr 1
    rw [← F.add_assoc, F.add_comm (-(finSum n (fun i => g i.castSucc))), F.add_assoc]

theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum n (fun i => -f i) = -finSum n f := by
  induction n with
  | zero => simp only [finSum, neg_zero]
  | succ n ih => simp only [finSum, ih, neg_add]

theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum n (fun i => c * f i) = c * finSum n f := by
  induction n with
  | zero => simp only [finSum, mul_zero]
  | succ n ih => simp only [finSum, ih, F.left_distrib]

theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum n (fun i => f i * c) = finSum n f * c := by
  induction n with
  | zero => simp only [finSum, zero_mul]
  | succ n ih => simp only [finSum, ih, right_distrib]

theorem finSum_const (n : Nat) (c : K) :
    finSum n (fun _ : Fin n => c) = ofNatK K n * c := by
  induction n with
  | zero => simp only [finSum, ofNatK, zero_mul]
  | succ n ih =>
    simp only [finSum, ih, ofNatK, right_distrib, F.one_mul]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    finSum n f ≤ finSum n g := by
  induction n with
  | zero => exact F.le_refl 0
  | succ n ih =>
    simp only [finSum]
    exact add_le_add (ih (fun i => h i.castSucc)) (h ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSum n f := by
  have h1 := finSum_le_finSum (f := fun _ => (0 : K)) (g := f) h
  rw [finSum_zero] at h1
  exact h1

theorem finSum_lt_finSum_of_le_of_lt {n : Nat} {f g : Fin n → K}
    (hle : ∀ i, f i ≤ g i) (i0 : Fin n) (hlt : f i0 < g i0) :
    finSum n f < finSum n g := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [finSum]
    by_cases heq : i0.val = n
    · have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      rw [hi0] at hlt
      exact add_lt_add_of_le_of_lt (finSum_le_finSum (fun i => hle i.castSucc)) hlt
    · have hlt_n : i0.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) heq
      let j0 : Fin n := ⟨i0.val, hlt_n⟩
      have hj0 : j0.castSucc = i0 := Fin.ext rfl
      rw [← hj0] at hlt
      exact add_lt_add_of_lt_of_le (ih (fun i => hle i.castSucc) j0 hlt) (hle ⟨n, Nat.lt_succ_self n⟩)

theorem finSum_eq_finSum_iff {n : Nat} {f g : Fin n → K} (hle : ∀ i, f i ≤ g i) :
    finSum n f = finSum n g ↔ ∀ i, f i = g i := by
  constructor
  · intro heq i
    by_cases hne : f i = g i
    · exact hne
    · exact False.elim (ne_of_lt (finSum_lt_finSum_of_le_of_lt hle i (lt_of_le_of_ne (hle i) hne)) heq)
  · intro hall; exact finSum_congr hall

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → K) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero => simp only [finSum, finSum_zero]
  | succ m ih =>
    simp only [finSum]
    rw [ih (fun i j => f i.castSucc j), ← finSum_add]

theorem finSum_single {n : Nat} (i0 : Fin n) (c : K) :
    finSum n (fun i => if i = i0 then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 i0
  | succ n ih =>
    simp only [finSum]
    by_cases heq : i0.val = n
    · have hi0 : i0 = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext heq
      rw [hi0]
      have h0 : finSum n (fun i : Fin n => if i.castSucc = ⟨n, Nat.lt_succ_self n⟩ then c else 0) = 0 := by
        rw [finSum_congr (g := fun _ : Fin n => (0 : K)) (fun i => by
          have hne : i.castSucc ≠ ⟨n, Nat.lt_succ_self n⟩ := fun h =>
            Nat.ne_of_lt i.isLt (congrArg Fin.val h)
          simp [hne])]
        exact finSum_zero n
      rw [h0, F.zero_add]; simp
    · have hlt_n : i0.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i0.isLt) heq
      let j0 : Fin n := ⟨i0.val, hlt_n⟩
      have hj0 : j0.castSucc = i0 := Fin.ext rfl
      have hne_last : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i0 := fun h => heq (congrArg Fin.val h).symm
      rw [ite_eq_right hne_last, add_zero]
      have hcongr : finSum n (fun i : Fin n => if i.castSucc = i0 then c else 0) =
                    finSum n (fun i : Fin n => if i = j0 then c else 0) := by
        apply finSum_congr; intro i
        have hiff : i.castSucc = i0 ↔ i = j0 := by
          constructor
          · intro h; exact Fin.ext (by cases h; rfl)
          · intro h; rw [h, hj0]
        by_cases hi : i = j0
        · rw [ite_eq_left (hiff.mpr hi), ite_eq_left hi]
        · rw [ite_eq_right (fun h => hi (hiff.mp h)), ite_eq_right hi]
      rw [hcongr, ih j0]

theorem finSum_split {n : Nat} (i0 : Fin n) (f : Fin n → K) :
    finSum n f = f i0 + finSum n (fun i => if i = i0 then 0 else f i) := by
  have h1 : finSum n f = finSum n (fun i => (if i = i0 then f i0 else 0) + (if i = i0 then 0 else f i)) := by
    apply finSum_congr; intro i
    by_cases h : i = i0
    · rw [h]; simp [add_zero]
    · simp [h, F.zero_add]
  rw [h1, finSum_add, finSum_single]

theorem finSum_cauchy_schwarz {n : Nat} (a b : Fin n → K) :
    sq (finSum n (fun i => a i * b i)) ≤
    finSum n (fun i => sq (a i)) * finSum n (fun i => sq (b i)) := by
  have hnonneg : (0 : K) ≤ finSum n (fun i => finSum n (fun j => sq (a i * b j - a j * b i))) :=
    finSum_nonneg (fun i => finSum_nonneg (fun j => sq_nonneg _))
  have hexp : finSum n (fun i => finSum n (fun j => sq (a i * b j - a j * b i))) =
      ofNatK K 2 * (finSum n (fun i => sq (a i)) * finSum n (fun i => sq (b i)) -
                    sq (finSum n (fun i => a i * b i))) := by
    have hpt : ∀ i j : Fin n, sq (a i * b j - a j * b i) =
        (sq (a i) * sq (b j) + sq (a j) * sq (b i)) -
        ofNatK K 2 * ((a i * b i) * (a j * b j)) := by
      intro i j
      rw [sq_sub]
      have h1 : sq (a i * b j) = sq (a i) * sq (b j) := by
        unfold sq
        rw [F.mul_assoc, ← F.mul_assoc (b j) (a i), F.mul_comm (b j) (a i),
            F.mul_assoc (a i) (b j), ← F.mul_assoc]
      have h2 : sq (a j * b i) = sq (a j) * sq (b i) := by
        unfold sq
        rw [F.mul_assoc, ← F.mul_assoc (b i) (a j), F.mul_comm (b i) (a j),
            F.mul_assoc (a j) (b i), ← F.mul_assoc]
      have h3 : (a i * b j) * (a j * b i) = (a i * b i) * (a j * b j) := by
        rw [F.mul_assoc, ← F.mul_assoc (b j) (a j), F.mul_comm (b j) (a j),
            F.mul_assoc (a j) (b j), F.mul_comm (b j) (b i), ← F.mul_assoc (a j) (b i),
            F.mul_comm (a j) (b i), F.mul_assoc (b i) (a j), ← F.mul_assoc]
      rw [h1, h2, h3]
    have hsum1 : finSum n (fun i => finSum n (fun j => sq (a i * b j - a j * b i))) =
        finSum n (fun i => finSum n (fun j => sq (a i) * sq (b j))) +
        finSum n (fun i => finSum n (fun j => sq (a j) * sq (b i))) -
        ofNatK K 2 * finSum n (fun i => finSum n (fun j => (a i * b i) * (a j * b j))) := by
      rw [finSum_congr (fun i => finSum_congr (fun j => hpt i j))]
      simp only [finSum_sub, finSum_add, finSum_mul_left]
    rw [hsum1]
    have hA : finSum n (fun i => finSum n (fun j => sq (a i) * sq (b j))) =
        finSum n (fun i => sq (a i)) * finSum n (fun j => sq (b j)) := by
      simp only [finSum_mul_left, finSum_mul_right]
    have hB : finSum n (fun i => finSum n (fun j => sq (a j) * sq (b i))) =
        finSum n (fun i => sq (a i)) * finSum n (fun j => sq (b j)) := by
      rw [finSum_swap]
      simp only [finSum_mul_left, finSum_mul_right]
    have hC : finSum n (fun i => finSum n (fun j => (a i * b i) * (a j * b j))) =
        sq (finSum n (fun i => a i * b i)) := by
      simp only [sq, finSum_mul_left, finSum_mul_right]
    rw [hA, hB, hC, mul_sub]
    simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
  rw [hexp] at hnonneg
  have h2pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have hsub : 0 ≤ finSum n (fun i => sq (a i)) * finSum n (fun i => sq (b i)) -
      sq (finSum n (fun i => a i * b i)) := by
    by_cases h : 0 ≤ finSum n (fun i => sq (a i)) * finSum n (fun i => sq (b i)) -
        sq (finSum n (fun i => a i * b i))
    · exact h
    · have hlt := lt_of_not_le h
      have hmul := mul_lt_mul_of_pos_left hlt h2pos
      rw [mul_zero] at hmul
      exact False.elim (not_le_of_lt hmul hnonneg)
  exact sub_nonneg.mp hsub

theorem two_mul_pairSum_add_diag {n : Nat} (f : Fin n → Fin n → K)
    (hsym : ∀ i j, f i j = f j i) :
    ofNatK K 2 * pairSum n f + finSum n (fun i => f i i) =
    finSum n (fun i => finSum n (fun j => f i j)) := by
  have hpart : ∀ i j : Fin n,
      (if i.val < j.val then f i j else 0) +
      (if j.val < i.val then f i j else 0) +
      (if i = j then f i j else 0) = f i j := by
    intro i j
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · have hne : i ≠ j := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h)
      have hng : ¬ j.val < i.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [hlt, hng, hne, add_zero]
    · have hij : i = j := Fin.ext heq
      subst hij
      simp [Nat.lt_irrefl, F.zero_add]
    · have hne : i ≠ j := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h)
      have hnl : ¬ i.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hgt, hnl, hne, F.zero_add, add_zero]
  have h1 : finSum n (fun i => finSum n (fun j => f i j)) =
      finSum n (fun i => finSum n (fun j => if i.val < j.val then f i j else 0)) +
      finSum n (fun i => finSum n (fun j => if j.val < i.val then f i j else 0)) +
      finSum n (fun i => finSum n (fun j => if i = j then f i j else 0)) := by
    rw [finSum_congr (fun i => finSum_congr (fun j => (hpart i j).symm))]
    simp only [finSum_add]
  rw [h1]
  have h2 : finSum n (fun i => finSum n (fun j => if j.val < i.val then f i j else 0)) =
      pairSum n f := by
    rw [finSum_swap]
    unfold pairSum
    apply finSum_congr; intro j; apply finSum_congr; intro i
    by_cases h : j.val < i.val
    · simp [h, hsym i j]
    · simp [h]
  have h3 : finSum n (fun i => finSum n (fun j => if i = j then f i j else 0)) =
      finSum n (fun i => f i i) := by
    apply finSum_congr; intro i
    have hcongr : finSum n (fun j => if i = j then f i j else 0) =
        finSum n (fun j => if j = i then f i i else 0) := by
      apply finSum_congr; intro j
      by_cases h : j = i
      · subst h; simp
      · have h' : i ≠ j := fun he => h he.symm
        simp [h, h']
    rw [hcongr, finSum_single]
  rw [h2, h3]
  unfold pairSum
  simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]

end FiniteSums

/-! ### Section 3: Simple Graphs, Signless Laplacian, and Courant-Fischer -/

structure SimpleGraph (n : Nat) where
  adj : Fin n → Fin n → Bool
  symm : ∀ u v, adj u v = adj v u
  loopless : ∀ u, adj u u = false

section GraphDefs

variable {K : Type} [F : LinearOrderedField K]
local instance : DecidableRel (α := K) (· ≤ ·) := F.leDec

def degNat {n : Nat} (G : SimpleGraph n) (u : Fin n) : Nat :=
  let rec go : (k : Nat) → k ≤ n → Nat
    | 0, _ => 0
    | k + 1, hk => go k (Nat.le_of_lt hk) + if G.adj u ⟨k, hk⟩ then 1 else 0
  go n (Nat.le_refl n)

def degK {n : Nat} (G : SimpleGraph n) (u : Fin n) : K :=
  finSum n (fun v => if G.adj u v then 1 else 0)

def edgeCountK {n : Nat} (G : SimpleGraph n) : K :=
  pairSum n (fun u v => if G.adj u v then 1 else 0)

def avgDegK {n : Nat} (G : SimpleGraph n) : K :=
  (ofNatK K 2 * edgeCountK G) / ofNatK K n

def signlessLaplacianMul {n : Nat} (G : SimpleGraph n) (x : Fin n → K) (u : Fin n) : K :=
  degK G u * x u + finSum n (fun v => if G.adj u v then x v else 0)

def signlessLaplacianQF {n : Nat} (G : SimpleGraph n) (x : Fin n → K) : K :=
  pairSum n (fun u v => if G.adj u v then sq (x u + x v) else 0)

def dotProd {n : Nat} (x y : Fin n → K) : K :=
  finSum n (fun i => x i * y i)

def normSq {n : Nat} (x : Fin n → K) : K :=
  finSum n (fun i => sq (x i))

def IsEigenvector {n : Nat} (G : SimpleGraph n) (u : Fin n → K) (lam : K) : Prop :=
  0 < normSq u ∧ ∀ i, signlessLaplacianMul G u i = lam * u i

def IsConnected {n : Nat} (G : SimpleGraph n) : Prop :=
  ∀ u v : Fin n, ∃ (k : Nat) (p : Fin (k + 1) → Fin n),
    p ⟨0, Nat.zero_lt_succ k⟩ = u ∧
    p ⟨k, Nat.lt_succ_self k⟩ = v ∧
    ∀ (i : Nat) (hi : i < k),
      G.adj (p ⟨i, Nat.lt_succ_of_lt hi⟩) (p ⟨i + 1, Nat.succ_lt_succ hi⟩) = true

def IsK2nMinus2 {n : Nat} (G : SimpleGraph n) : Prop :=
  ∃ u v : Fin n, u ≠ v ∧
    ∀ x y : Fin n, G.adj x y = true ↔
      (((x = u ∨ x = v) ∧ y ≠ u ∧ y ≠ v) ∨ ((y = u ∨ y = v) ∧ x ≠ u ∧ x ≠ v))

theorem signlessLaplacianQF_eq_dot {n : Nat} (G : SimpleGraph n) (x : Fin n → K) :
    signlessLaplacianQF G x = dotProd x (signlessLaplacianMul G x) := by
  have h2pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have hsym : ∀ u v : Fin n,
      (if G.adj u v then sq (x u + x v) else (0 : K)) =
      (if G.adj v u then sq (x v + x u) else 0) := by
    intro u v; rw [G.symm u v, F.add_comm (x u) (x v)]
  have hdiag : finSum n (fun u => if G.adj u u then sq (x u + x u) else (0 : K)) = 0 := by
    rw [finSum_congr (g := fun _ : Fin n => (0 : K)) (fun u => by simp [G.loopless u])]
    exact finSum_zero n
  have hpair := two_mul_pairSum_add_diag (fun u v => if G.adj u v then sq (x u + x v) else (0 : K)) hsym
  rw [hdiag, add_zero] at hpair
  -- Expand right-hand side
  have hexp : finSum n (fun u => finSum n (fun v => if G.adj u v then sq (x u + x v) else (0 : K))) =
      ofNatK K 2 * dotProd x (signlessLaplacianMul G x) := by
    have hpt : ∀ u v : Fin n,
        (if G.adj u v then sq (x u + x v) else (0 : K)) =
        (if G.adj u v then sq (x u) else 0) +
        (if G.adj u v then sq (x v) else 0) +
        ofNatK K 2 * (if G.adj u v then x u * x v else 0) := by
      intro u v
      by_cases h : G.adj u v = true
      · simp only [h, ite_true]; exact sq_add (x u) (x v)
      · simp [h, add_zero, mul_zero]
    rw [finSum_congr (fun u => finSum_congr (fun v => hpt u v))]
    simp only [finSum_add, finSum_mul_left]
    have h1 : finSum n (fun u => finSum n (fun v => if G.adj u v then sq (x u) else (0 : K))) =
        finSum n (fun u => x u * (degK G u * x u)) := by
      apply finSum_congr; intro u
      unfold degK
      rw [← finSum_mul_right, ← finSum_mul_left]
      apply finSum_congr; intro v
      by_cases h : G.adj u v = true
      · simp [h, sq, F.one_mul]
      · simp [h, zero_mul, mul_zero]
    have h2 : finSum n (fun u => finSum n (fun v => if G.adj u v then sq (x v) else (0 : K))) =
        finSum n (fun u => x u * (degK G u * x u)) := by
      rw [finSum_swap]
      rw [← h1]
      apply finSum_congr; intro v; apply finSum_congr; intro u
      rw [G.symm u v]
    have h3 : finSum n (fun u => finSum n (fun v => if G.adj u v then x u * x v else (0 : K))) =
        finSum n (fun u => x u * finSum n (fun v => if G.adj u v then x v else 0)) := by
      apply finSum_congr; intro u
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      by_cases h : G.adj u v = true
      · simp [h]
      · simp [h, mul_zero]
    rw [h1, h2, h3]
    unfold dotProd signlessLaplacianMul
    simp only [F.left_distrib, finSum_add]
    simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
  have heq : ofNatK K 2 * signlessLaplacianQF G x =
      ofNatK K 2 * dotProd x (signlessLaplacianMul G x) := by
    unfold signlessLaplacianQF; rw [hpair, hexp]
  have h2ne : ofNatK K 2 ≠ (0 : K) := ne_of_gt h2pos
  have hfin := congrArg (fun t => F.inv (ofNatK K 2) * t) heq
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel h2ne, F.one_mul, F.one_mul] at hfin
  exact hfin

theorem sum_degK_eq_two_mul_edgeCountK {n : Nat} (G : SimpleGraph n) :
    finSum n (degK G) = ofNatK K 2 * edgeCountK G := by
  have hsym : ∀ u v : Fin n, (if G.adj u v then (1 : K) else 0) =
      (if G.adj v u then 1 else 0) := by
    intro u v; rw [G.symm u v]
  have hdiag : finSum n (fun u => if G.adj u u then (1 : K) else 0) = 0 := by
    rw [finSum_congr (g := fun _ : Fin n => (0 : K)) (fun u => by simp [G.loopless u])]
    exact finSum_zero n
  have h := two_mul_pairSum_add_diag (fun u v => if G.adj u v then (1 : K) else 0) hsym
  rw [hdiag, add_zero] at h
  exact h.symm

-- Courant-Fischer reduction to 1^\perp
theorem courant_fischer_one_perp {n : Nat} (G : SimpleGraph n)
    (u1 u2 : Fin n → K) (lam1 lam2 : K)
    (he1 : IsEigenvector G u1 lam1) (he2 : IsEigenvector G u2 lam2)
    (horth : dotProd u1 u2 = 0) (hlam : lam2 ≤ lam1) :
    ∃ z : Fin n → K, 0 < normSq z ∧ finSum n z = 0 ∧
      lam2 * normSq z ≤ signlessLaplacianQF G z := by
  let s1 := finSum n u1
  let s2 := finSum n u2
  by_cases hs1 : s1 = 0
  · refine ⟨u1, he1.1, hs1, ?_⟩
    rw [signlessLaplacianQF_eq_dot]
    have hdot : dotProd u1 (signlessLaplacianMul G u1) = lam1 * normSq u1 := by
      unfold dotProd normSq
      rw [← finSum_mul_left]
      apply finSum_congr; intro i
      rw [he1.2 i]; unfold sq
      rw [F.mul_comm (u1 i), F.mul_assoc]
    rw [hdot]
    exact mul_le_mul_of_nonneg_right hlam (le_of_lt he1.1)
  · let z : Fin n → K := fun i => s2 * u1 i - s1 * u2 i
    have hsum : finSum n z = 0 := by
      show finSum n (fun i => s2 * u1 i - s1 * u2 i) = 0
      rw [finSum_sub, finSum_mul_left, finSum_mul_left]
      change s2 * s1 - s1 * s2 = 0
      rw [F.mul_comm s2 s1, sub_self]
    have hnorm : normSq z = sq s2 * normSq u1 + sq s1 * normSq u2 := by
      have hpt : ∀ i : Fin n, sq (z i) =
          sq s2 * sq (u1 i) + sq s1 * sq (u2 i) - ofNatK K 2 * (s2 * s1) * (u1 i * u2 i) := by
        intro i
        show sq (s2 * u1 i - s1 * u2 i) = _
        rw [sq_sub]
        have h1 : sq (s2 * u1 i) = sq s2 * sq (u1 i) := by
          unfold sq
          rw [F.mul_assoc, ← F.mul_assoc (u1 i) s2, F.mul_comm (u1 i) s2, F.mul_assoc s2 (u1 i), ← F.mul_assoc]
        have h2 : sq (s1 * u2 i) = sq s1 * sq (u2 i) := by
          unfold sq
          rw [F.mul_assoc, ← F.mul_assoc (u2 i) s1, F.mul_comm (u2 i) s1, F.mul_assoc s1 (u2 i), ← F.mul_assoc]
        have h3 : (s2 * u1 i) * (s1 * u2 i) = (s2 * s1) * (u1 i * u2 i) := by
          rw [F.mul_assoc, ← F.mul_assoc (u1 i) s1, F.mul_comm (u1 i) s1, F.mul_assoc s1 (u1 i), ← F.mul_assoc]
        rw [h1, h2, h3, ← F.mul_assoc]
      unfold normSq
      rw [finSum_congr hpt, finSum_sub, finSum_add, finSum_mul_left, finSum_mul_left, finSum_mul_left]
      change sq s2 * normSq u1 + sq s1 * normSq u2 - ofNatK K 2 * (s2 * s1) * dotProd u1 u2 = _
      rw [horth, mul_zero, sub_zero]
      rfl
    have hnorm_pos : 0 < normSq z := by
      rw [hnorm]
      have hs1_sq_pos : 0 < sq s1 := by
        refine lt_of_le_of_ne (sq_nonneg s1) ?_
        intro h; rcases mul_eq_zero h.symm with h0 | h0 <;> exact hs1 h0
      have hterm1 : 0 ≤ sq s2 * normSq u1 := F.mul_nonneg _ _ (sq_nonneg s2) (le_of_lt he1.1)
      have hterm2 : 0 < sq s1 * normSq u2 := mul_pos hs1_sq_pos he2.1
      have hadd := add_lt_add_of_le_of_lt hterm1 hterm2
      rw [add_zero] at hadd
      exact hadd
    have hqf : signlessLaplacianQF G z = lam1 * (sq s2 * normSq u1) + lam2 * (sq s1 * normSq u2) := by
      rw [signlessLaplacianQF_eq_dot]
      have hQz : ∀ i : Fin n, signlessLaplacianMul G z i =
          s2 * (lam1 * u1 i) - s1 * (lam2 * u2 i) := by
        intro i
        unfold signlessLaplacianMul
        have hsum_adj : finSum n (fun v => if G.adj i v then z v else 0) =
            s2 * finSum n (fun v => if G.adj i v then u1 v else 0) -
            s1 * finSum n (fun v => if G.adj i v then u2 v else 0) := by
          rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
          apply finSum_congr; intro v
          by_cases h : G.adj i v = true
          · simp [h, z]
          · simp [h, mul_zero, sub_zero]
        rw [hsum_adj]
        have hz_i : degK G i * z i = s2 * (degK G i * u1 i) - s1 * (degK G i * u2 i) := by
          show degK G i * (s2 * u1 i - s1 * u2 i) = _
          rw [mul_sub]
          congr 1
          · rw [← F.mul_assoc, F.mul_comm (degK G i) s2, F.mul_assoc]
          · rw [← F.mul_assoc, F.mul_comm (degK G i) s1, F.mul_assoc]
        rw [hz_i]
        have hre : (s2 * (degK G i * u1 i) - s1 * (degK G i * u2 i)) +
            (s2 * finSum n (fun v => if G.adj i v then u1 v else 0) -
             s1 * finSum n (fun v => if G.adj i v then u2 v else 0)) =
            s2 * signlessLaplacianMul G u1 i - s1 * signlessLaplacianMul G u2 i := by
          unfold signlessLaplacianMul
          rw [F.left_distrib, F.left_distrib, F.sub_eq_add_neg, F.sub_eq_add_neg,
              F.sub_eq_add_neg, neg_add]
          rw [F.add_assoc, ← F.add_assoc (-(s1 * (degK G i * u2 i))),
              F.add_comm (-(s1 * (degK G i * u2 i))), F.add_assoc, ← F.add_assoc]
        rw [hre, he1.2 i, he2.2 i]
      unfold dotProd
      have hpt : ∀ i : Fin n, z i * signlessLaplacianMul G z i =
          lam1 * (sq s2 * sq (u1 i)) + lam2 * (sq s1 * sq (u2 i)) -
          (lam1 + lam2) * (s2 * s1) * (u1 i * u2 i) := by
        intro i
        rw [hQz i]
        show (s2 * u1 i - s1 * u2 i) * (s2 * (lam1 * u1 i) - s1 * (lam2 * u2 i)) = _
        simp only [sq, sub_mul, mul_sub, right_distrib]
        have h1 : (s2 * u1 i) * (s2 * (lam1 * u1 i)) = lam1 * ((s2 * s2) * (u1 i * u1 i)) := by
          rw [← F.mul_assoc s2 lam1, F.mul_comm s2 lam1, F.mul_assoc lam1 s2,
              F.mul_comm (s2 * u1 i), F.mul_assoc lam1, F.mul_comm (s2 * u1 i)]
          congr 1
          rw [F.mul_assoc, ← F.mul_assoc (u1 i) s2, F.mul_comm (u1 i) s2, F.mul_assoc s2 (u1 i), ← F.mul_assoc]
        have h2 : (s1 * u2 i) * (s1 * (lam2 * u2 i)) = lam2 * ((s1 * s1) * (u2 i * u2 i)) := by
          rw [← F.mul_assoc s1 lam2, F.mul_comm s1 lam2, F.mul_assoc lam2 s1,
              F.mul_comm (s1 * u2 i), F.mul_assoc lam2, F.mul_comm (s1 * u2 i)]
          congr 1
          rw [F.mul_assoc, ← F.mul_assoc (u2 i) s1, F.mul_comm (u2 i) s1, F.mul_assoc s1 (u2 i), ← F.mul_assoc]
        have h3 : (s2 * u1 i) * (s1 * (lam2 * u2 i)) = lam2 * (s2 * s1) * (u1 i * u2 i) := by
          rw [← F.mul_assoc s1 lam2, F.mul_comm s1 lam2, F.mul_assoc lam2 s1,
              F.mul_comm (s2 * u1 i), F.mul_assoc lam2, F.mul_comm (s1 * u2 i)]
          rw [F.mul_assoc lam2, F.mul_assoc s2, ← F.mul_assoc (u1 i) s1,
              F.mul_comm (u1 i) s1, F.mul_assoc s1 (u1 i), ← F.mul_assoc s2 s1, ← F.mul_assoc lam2]
        have h4 : (s1 * u2 i) * (s2 * (lam1 * u1 i)) = lam1 * (s2 * s1) * (u1 i * u2 i) := by
          rw [← F.mul_assoc s2 lam1, F.mul_comm s2 lam1, F.mul_assoc lam1 s2,
              F.mul_comm (s1 * u2 i), F.mul_assoc lam1, F.mul_comm (s2 * u1 i)]
          rw [F.mul_assoc lam1, F.mul_assoc s1, ← F.mul_assoc (u2 i) s2,
              F.mul_comm (u2 i) s2, F.mul_assoc s2 (u2 i), ← F.mul_assoc s1 s2,
              F.mul_comm s1 s2, F.mul_comm (u2 i) (u1 i), ← F.mul_assoc lam1]
        rw [h1, h2, h3, h4]
        exact sub_sub_sub_eq _ _ _ _
      rw [finSum_congr hpt, finSum_sub, finSum_add, finSum_mul_left, finSum_mul_left,
          finSum_mul_left, finSum_mul_left, finSum_mul_left]
      change lam1 * (sq s2 * normSq u1) + lam2 * (sq s1 * normSq u2) -
             (lam1 + lam2) * (s2 * s1) * dotProd u1 u2 = _
      rw [horth, mul_zero, sub_zero]
    refine ⟨z, hnorm_pos, hsum, ?_⟩
    rw [hnorm, hqf, F.left_distrib]
    have hle1 : lam2 * (sq s2 * normSq u1) ≤ lam1 * (sq s2 * normSq u1) :=
      mul_le_mul_of_nonneg_right hlam (F.mul_nonneg _ _ (sq_nonneg s2) (le_of_lt he1.1))
    exact add_le_add_right hle1 _

end GraphDefs

/-! ### Section 4: Pairwise Identities, Universal Quartic Bound, and Case 1 -/

section MasterAnalytic

variable {K : Type} [F : LinearOrderedField K]
local instance : DecidableRel (α := K) (· ≤ ·) := F.leDec

def pow4 (a : K) : K := sq (sq a)

def sumPow4 {n : Nat} (z : Fin n → K) : K :=
  finSum n (fun i => pow4 (z i))

def Psi {n : Nat} (z : Fin n → K) : K :=
  pairSum n (fun u v => minK (sq (z u + z v)) (ofNatK K 2 * normSq z / ofNatK K n))

-- Basic algebraic helper for (a + b)^4
theorem pow4_add (a b : K) :
    pow4 (a + b) = pow4 a + pow4 b +
      ofNatK K 4 * (a * a * a * b) + ofNatK K 4 * (a * (b * b * b)) +
      ofNatK K 6 * (sq a * sq b) := by
  have hsq : sq (a + b) = (sq a + sq b) + ofNatK K 2 * (a * b) := sq_add a b
  unfold pow4
  rw [hsq, sq_add]
  have h1 : sq (sq a + sq b) = pow4 a + pow4 b + ofNatK K 2 * (sq a * sq b) := sq_add (sq a) (sq b)
  have h2 : sq (ofNatK K 2 * (a * b)) = ofNatK K 4 * (sq a * sq b) := by
    unfold sq
    have h22 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by
      rw [← ofNatK_mul]
    rw [F.mul_assoc, ← F.mul_assoc (a * b) (ofNatK K 2), F.mul_comm (a * b) (ofNatK K 2),
        F.mul_assoc (ofNatK K 2) (a * b), ← F.mul_assoc, h22]
    congr 1
    rw [F.mul_assoc, ← F.mul_assoc b a, F.mul_comm b a, F.mul_assoc a b, ← F.mul_assoc]
  have h3 : ofNatK K 2 * ((sq a + sq b) * (ofNatK K 2 * (a * b))) =
      ofNatK K 4 * (a * a * a * b) + ofNatK K 4 * (a * (b * b * b)) := by
    have h22 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
    rw [F.mul_comm (sq a + sq b) (ofNatK K 2 * (a * b)), ← F.mul_assoc, ← F.mul_assoc, h22,
        F.mul_assoc (ofNatK K 4), F.mul_comm (a * b) (sq a + sq b), right_distrib, F.left_distrib]
    congr 1
    · congr 1; unfold sq; rw [← F.mul_assoc]
    · congr 1; unfold sq
      rw [F.mul_comm (b * b) (a * b), F.mul_assoc a b (b * b), ← F.mul_assoc b b b]
  rw [h1, h2, h3]
  have h24 : ofNatK K 2 * (sq a * sq b) + ofNatK K 4 * (sq a * sq b) = ofNatK K 6 * (sq a * sq b) := by
    rw [← right_distrib, ← ofNatK_add]
  unfold pow4
  rw [F.add_assoc (sq (sq a) + sq (sq b)) (ofNatK K 2 * (sq a * sq b)) (ofNatK K 4 * (sq a * sq b)),
      h24]
  rw [F.add_assoc (sq (sq a) + sq (sq b)) (ofNatK K 6 * (sq a * sq b)),
      F.add_comm (ofNatK K 6 * (sq a * sq b)),
      ← F.add_assoc (sq (sq a) + sq (sq b)), ← F.add_assoc (sq (sq a) + sq (sq b))]

-- Lemma 2a: sum_{u < v} (z_u + z_v)^2 = (n - 2) * S2
theorem pairSum_sq_add {n : Nat} (hn : 2 ≤ n) (z : Fin n → K) (hsum : finSum n z = 0) :
    pairSum n (fun u v => sq (z u + z v)) = ofNatK K (n - 2) * normSq z := by
  have hsym : ∀ u v : Fin n, sq (z u + z v) = sq (z v + z u) := fun u v => by
    rw [F.add_comm (z u) (z v)]
  have hpair := two_mul_pairSum_add_diag (fun u v => sq (z u + z v)) hsym
  have hdiag : finSum n (fun u => sq (z u + z u)) = ofNatK K 4 * normSq z := by
    unfold normSq
    rw [← finSum_mul_left]
    apply finSum_congr; intro u
    rw [sq_add]; unfold sq
    simp only [ofNatK, F.zero_add, right_distrib, F.one_mul, F.add_assoc]
  have hfull : finSum n (fun u => finSum n (fun v => sq (z u + z v))) =
      ofNatK K 2 * ofNatK K n * normSq z := by
    have hpt : ∀ u v : Fin n, sq (z u + z v) =
        sq (z u) + sq (z v) + ofNatK K 2 * (z u * z v) := fun u v => sq_add (z u) (z v)
    rw [finSum_congr (fun u => finSum_congr (fun v => hpt u v))]
    simp only [finSum_add, finSum_mul_left]
    have hA : finSum n (fun u => finSum n (fun _ : Fin n => sq (z u))) =
        ofNatK K n * normSq z := by
      unfold normSq
      rw [← finSum_mul_left]
      apply finSum_congr; intro u
      rw [finSum_const]
    have hB : finSum n (fun _ : Fin n => finSum n (fun v => sq (z v))) =
        ofNatK K n * normSq z := by
      rw [finSum_const]; rfl
    have hC' : finSum n (fun i => z i * finSum n z) = 0 := by
      rw [hsum]; simp only [mul_zero]; exact finSum_zero n
    rw [hA, hB, hC', mul_zero, add_zero]
    simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
  rw [hdiag, hfull] at hpair
  have hn2 : ofNatK K n = ofNatK K (n - 2) + ofNatK K 2 := by
    rw [← ofNatK_add, Nat.sub_add_cancel hn]
  have heq : ofNatK K 2 * pairSum n (fun u v => sq (z u + z v)) + ofNatK K 4 * normSq z =
      ofNatK K 2 * (ofNatK K (n - 2) * normSq z) + ofNatK K 4 * normSq z := by
    rw [hpair, hn2, F.left_distrib, right_distrib]
    have h22 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
    rw [h22, F.mul_assoc]
  have h1 := add_right_cancel heq
  have h2ne : ofNatK K 2 ≠ (0 : K) := ne_of_gt (ofNatK_pos (by decide))
  have hfin := congrArg (fun t => F.inv (ofNatK K 2) * t) h1
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel h2ne, F.one_mul, F.one_mul] at hfin
  exact hfin

-- Lemma 2b: sum_{u < v} (z_u + z_v)^4 = (n - 8) * S4 + 3 * S2^2 (for n >= 8)
theorem pairSum_pow4_add {n : Nat} (hn : 8 ≤ n) (z : Fin n → K) (hsum : finSum n z = 0) :
    pairSum n (fun u v => pow4 (z u + z v)) =
    ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z) := by
  have hsym : ∀ u v : Fin n, pow4 (z u + z v) = pow4 (z v + z u) := fun u v => by
    rw [F.add_comm (z u) (z v)]
  have hpair := two_mul_pairSum_add_diag (fun u v => pow4 (z u + z v)) hsym
  have hdiag : finSum n (fun u => pow4 (z u + z u)) = ofNatK K 16 * sumPow4 z := by
    unfold sumPow4
    rw [← finSum_mul_left]
    apply finSum_congr; intro u
    rw [pow4_add]
    have h1 : z u * z u * z u * z u = pow4 (z u) := by
      unfold pow4 sq; rw [F.mul_assoc, F.mul_assoc]
    have h2 : z u * (z u * z u * z u) = pow4 (z u) := by
      unfold pow4 sq; rw [← F.mul_assoc (z u), ← F.mul_assoc (z u), F.mul_assoc (z u * z u)]
    have h3 : sq (z u) * sq (z u) = pow4 (z u) := rfl
    rw [h1, h2, h3]
    have hc : pow4 (z u) + pow4 (z u) + ofNatK K 4 * pow4 (z u) +
        ofNatK K 4 * pow4 (z u) + ofNatK K 6 * pow4 (z u) = ofNatK K 16 * pow4 (z u) := by
      have h11 : pow4 (z u) + pow4 (z u) = ofNatK K 2 * pow4 (z u) := by
        simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
      rw [h11, ← right_distrib, ← right_distrib, ← right_distrib]
      rw [← ofNatK_add, ← ofNatK_add, ← ofNatK_add]
    exact hc
  have hfull : finSum n (fun u => finSum n (fun v => pow4 (z u + z v))) =
      ofNatK K 2 * ofNatK K n * sumPow4 z + ofNatK K 6 * sq (normSq z) := by
    rw [finSum_congr (fun u => finSum_congr (fun v => pow4_add (z u) (z v)))]
    simp only [finSum_add, finSum_mul_left]
    have hA : finSum n (fun u => finSum n (fun _ : Fin n => pow4 (z u))) =
        ofNatK K n * sumPow4 z := by
      unfold sumPow4; rw [← finSum_mul_left]; apply finSum_congr; intro u; rw [finSum_const]
    have hB : finSum n (fun _ : Fin n => finSum n (fun v => pow4 (z v))) =
        ofNatK K n * sumPow4 z := by
      rw [finSum_const]; rfl
    have hC : finSum n (fun u => z u * z u * z u * finSum n z) = 0 := by
      rw [hsum]; simp only [mul_zero]; exact finSum_zero n
    have hD : finSum n (fun u => finSum n (fun v => z u * (z v * z v * z v))) = 0 := by
      rw [finSum_swap]
      have hcomm : finSum n (fun v => finSum n (fun u => z u * (z v * z v * z v))) =
          finSum n (fun v => finSum n (fun u => z u) * (z v * z v * z v)) := by
        apply finSum_congr; intro v; rw [finSum_mul_right]
      rw [hcomm]
      rw [finSum_congr (g := fun _ => (0 : K)) (fun v => by rw [hsum, zero_mul])]
      exact finSum_zero n
    have hD' : finSum n (fun i => z i * finSum n (fun j => z j * z j * z j)) = 0 := by
      rw [finSum_mul_right, hsum, zero_mul]
    have hE : finSum n (fun i => sq (z i) * finSum n (fun j => sq (z j))) = sq (normSq z) := by
      rw [finSum_mul_right]; rfl
    rw [hA, hB, hC, hD', hE, mul_zero, add_zero, add_zero]
    congr 1
    simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
  rw [hdiag, hfull] at hpair
  have hn8 : ofNatK K n = ofNatK K (n - 8) + ofNatK K 8 := by
    rw [← ofNatK_add, Nat.sub_add_cancel hn]
  have h28 : ofNatK K 2 * ofNatK K 8 = ofNatK K 16 := by rw [← ofNatK_mul]
  have h23 : ofNatK K 2 * ofNatK K 3 = ofNatK K 6 := by rw [← ofNatK_mul]
  have heq : ofNatK K 2 * pairSum n (fun u v => pow4 (z u + z v)) + ofNatK K 16 * sumPow4 z =
      ofNatK K 2 * (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z)) +
      ofNatK K 16 * sumPow4 z := by
    rw [hpair, hn8, F.left_distrib, right_distrib, h28,
        F.left_distrib (ofNatK K 2), ← F.mul_assoc (ofNatK K 2) (ofNatK K (n - 8)),
        ← F.mul_assoc (ofNatK K 2) (ofNatK K 3), h23]
    rw [F.add_assoc, F.add_comm (ofNatK K 16 * sumPow4 z) (ofNatK K 6 * sq (normSq z)),
        ← F.add_assoc]
  have h1 := add_right_cancel heq
  have h2ne : ofNatK K 2 ≠ (0 : K) := ne_of_gt (ofNatK_pos (by decide))
  have hfin := congrArg (fun t => F.inv (ofNatK K 2) * t) h1
  rw [← F.mul_assoc, ← F.mul_assoc, inv_mul_cancel h2ne, F.one_mul, F.one_mul] at hfin
  exact hfin

-- Lemma 1: Universal Quartic Lower Bound
-- For n >= 1, S2 > 0, a > 0 with 4*S2 <= n*a, and any t : K:
--   minK (t^2) (2*S2/n) >= (4*S2/(n*a))*t^2 - (2*S2/(n*a^2))*t^4
theorem universal_quartic_lb {n : Nat} (hn : 0 < n) {S2 a : K}
    (hS2 : 0 < S2) (ha : 0 < a) (hna : ofNatK K 4 * S2 ≤ ofNatK K n * a) (t : K) :
    (ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
    (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t ≤
    minK (sq t) (ofNatK K 2 * S2 / ofNatK K n) := by
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos hn
  have hna_pos : (0 : K) < ofNatK K n * a := mul_pos hn_pos ha
  have hna2_pos : (0 : K) < ofNatK K n * sq a := mul_pos hn_pos (mul_pos ha ha)
  apply le_minK
  · -- Show LHS <= sq t
    apply sub_nonneg.mp
    have hdiff : sq t - ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) =
        ((ofNatK K n * a - ofNatK K 4 * S2) / (ofNatK K n * a)) * sq t +
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t := by
      rw [sub_div, div_self (ne_of_gt hna_pos), sub_mul, F.one_mul]
      simp only [F.sub_eq_add_neg, neg_add, neg_neg, F.add_assoc]
    rw [hdiff]
    apply add_nonneg
    · exact F.mul_nonneg _ _ (div_nonneg (sub_nonneg.mpr hna) hna_pos) (sq_nonneg t)
    · exact F.mul_nonneg _ _ (div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2)) hna2_pos) (sq_nonneg (sq t))
  · -- Show LHS <= 2*S2/n via 2*S2/(n*a^2) * (t^2 - a)^2 >= 0
    apply sub_nonneg.mp
    have hdiff : ofNatK K 2 * S2 / ofNatK K n -
        ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
         (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) =
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a) := by
      have hne : ofNatK K n * sq a ≠ 0 := ne_of_gt hna2_pos
      have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      have hna_ne : ofNatK K n * a ≠ 0 := ne_of_gt hna_pos
      suffices hmul : (ofNatK K 2 * S2 / ofNatK K n -
          ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
           (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t)) * (ofNatK K n * sq a) =
          ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a)) * (ofNatK K n * sq a) by
        have h := congrArg (fun x => x / (ofNatK K n * sq a)) hmul
        rw [mul_div_cancel hne, mul_div_cancel hne] at h; exact h
      have hR : ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a)) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * sq (sq t - a) := by
        rw [F.mul_assoc, F.mul_comm (sq (sq t - a)), ← F.mul_assoc, div_mul_cancel hne]
      rw [hR, sq_sub]
      rw [sub_mul, sub_mul]
      have hT1 : (ofNatK K 2 * S2 / ofNatK K n) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * sq a := by
        rw [← F.mul_assoc, div_mul_cancel hn_ne]
      have hT2 : ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * (ofNatK K 2 * (sq t * a)) := by
        have hna2 : ofNatK K n * sq a = (ofNatK K n * a) * a := by
          unfold sq; rw [← F.mul_assoc]
        rw [hna2, F.mul_comm _ (sq t), F.mul_assoc (sq t), ← F.mul_assoc _ (ofNatK K n * a),
            div_mul_cancel hna_ne]
        have h22 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [← h22, F.mul_comm (sq t), F.mul_assoc (ofNatK K 2 * ofNatK K 2 * S2),
            F.mul_comm a (sq t)]
        rw [F.mul_assoc (ofNatK K 2), F.mul_comm (ofNatK K 2) S2, ← F.mul_assoc (ofNatK K 2),
            F.mul_assoc (ofNatK K 2 * S2), F.mul_comm (ofNatK K 2) S2]
      have hT3 : ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * pow4 t := by
        rw [F.mul_assoc, F.mul_comm (pow4 t), ← F.mul_assoc, div_mul_cancel hne]
      rw [hT1, hT2, hT3]
      unfold pow4
      rw [mul_sub, F.left_distrib]
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_comm ((ofNatK K 2 * S2) * sq (sq t)),
          F.add_assoc ((ofNatK K 2 * S2) * sq a),
          F.add_comm (-((ofNatK K 2 * S2) * (ofNatK K 2 * (sq t * a))))]
    rw [hdiff]
    exact F.mul_nonneg _ _ (div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2)) hna2_pos) (sq_nonneg _)

-- Reduction from signlessLaplacianQF to Psi
theorem qf_sub_avgDeg_le_via_Psi {n : Nat} (hn : 2 ≤ n) (G : SimpleGraph n)
    (z : Fin n → K) (hsum : finSum n z = 0) :
    signlessLaplacianQF G z - avgDegK G * normSq z ≤
    ofNatK K (n - 2) * normSq z - Psi z := by
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (Nat.lt_of_lt_of_le (by decide) hn)
  have hstep1 : signlessLaplacianQF G z - avgDegK G * normSq z =
      pairSum n (fun u v => if G.adj u v then
        sq (z u + z v) - ofNatK K 2 * normSq z / ofNatK K n else 0) := by
    unfold signlessLaplacianQF avgDegK edgeCountK
    have hmul : (ofNatK K 2 * pairSum n (fun u v => if G.adj u v then (1 : K) else 0)) / ofNatK K n * normSq z =
        pairSum n (fun u v => if G.adj u v then ofNatK K 2 * normSq z / ofNatK K n else 0) := by
      have hre : (ofNatK K 2 * pairSum n (fun u v => if G.adj u v then (1 : K) else 0)) / ofNatK K n * normSq z =
          (ofNatK K 2 * normSq z / ofNatK K n) * pairSum n (fun u v => if G.adj u v then (1 : K) else 0) := by
        simp only [F.div_eq_mul_inv]
        rw [F.mul_comm _ (normSq z), ← F.mul_assoc, ← F.mul_assoc,
            F.mul_comm (normSq z) (ofNatK K 2), F.mul_assoc (ofNatK K 2 * normSq z),
            F.mul_comm _ (F.inv (ofNatK K n)), ← F.mul_assoc]
      rw [hre]
      unfold pairSum
      rw [← finSum_mul_left]
      apply finSum_congr; intro u
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      by_cases hlt : u.val < v.val
      · simp only [ite_eq_left hlt]
        by_cases hadj : G.adj u v = true
        · simp only [ite_eq_left hadj, mul_one]
        · simp only [ite_eq_right hadj, mul_zero]
      · simp only [ite_eq_right hlt, mul_zero]
    rw [hmul]
    unfold pairSum
    rw [← finSum_sub]
    apply finSum_congr; intro u
    rw [← finSum_sub]
    apply finSum_congr; intro v
    by_cases hlt : u.val < v.val
    · simp only [ite_eq_left hlt]
      by_cases hadj : G.adj u v = true
      · simp only [ite_eq_left hadj]
      · simp only [ite_eq_right hadj, sub_zero]
    · simp only [ite_eq_right hlt, sub_zero]
  rw [hstep1]
  have hstep2 : pairSum n (fun u v => if G.adj u v then
        sq (z u + z v) - ofNatK K 2 * normSq z / ofNatK K n else 0) ≤
      pairSum n (fun u v => maxK 0 (sq (z u + z v) - ofNatK K 2 * normSq z / ofNatK K n)) := by
    unfold pairSum
    apply finSum_le_finSum; intro u
    apply finSum_le_finSum; intro v
    by_cases hlt : u.val < v.val
    · simp only [ite_eq_left hlt]
      by_cases hadj : G.adj u v = true
      · simp only [ite_eq_left hadj]; exact maxK_ge_right _ _
      · simp only [ite_eq_right hadj]; exact maxK_ge_left _ _
    · simp only [ite_eq_right hlt]; exact F.le_refl 0
  have hstep3 : pairSum n (fun u v => maxK 0 (sq (z u + z v) - ofNatK K 2 * normSq z / ofNatK K n)) =
      ofNatK K (n - 2) * normSq z - Psi z := by
    apply add_right_cancel (c := Psi z)
    rw [sub_add_cancel]
    unfold Psi pairSum
    rw [← finSum_add]
    have hcongr : finSum n (fun u => finSum n (fun v => if u.val < v.val then
          maxK 0 (sq (z u + z v) - ofNatK K 2 * normSq z / ofNatK K n) else 0) +
        finSum n (fun v => if u.val < v.val then
          minK (sq (z u + z v)) (ofNatK K 2 * normSq z / ofNatK K n) else 0)) =
        pairSum n (fun u v => sq (z u + z v)) := by
      unfold pairSum
      apply finSum_congr; intro u
      rw [← finSum_add]
      apply finSum_congr; intro v
      by_cases hlt : u.val < v.val
      · simp only [ite_eq_left hlt]; exact maxK_zero_add_minK _ _
      · simp only [ite_eq_right hlt, add_zero]
    rw [hcongr, pairSum_sq_add hn z hsum]
  rw [← hstep3]
  exact hstep2

-- Case 1 of Master Inequality: n = 8, OR (n >= 8 and 2 * S4 <= S2^2)
theorem Psi_ge_case1 {n : Nat} (hn : 8 ≤ n) (z : Fin n → K)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hcase : n = 8 ∨ ofNatK K 2 * sumPow4 z ≤ sq (normSq z)) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z ≤ Psi z := by
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (Nat.lt_of_lt_of_le (by decide) hn)
  have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have ha_pos : (0 : K) < normSq z / ofNatK K 2 := div_pos hS2 h2_pos
  have hna : ofNatK K 4 * normSq z ≤ ofNatK K n * (normSq z / ofNatK K 2) := by
    have h8le : ofNatK K 8 ≤ ofNatK K n := ofNatK_le_ofNatK hn
    have hmul : ofNatK K 8 * normSq z ≤ ofNatK K n * normSq z :=
      mul_le_mul_of_nonneg_right h8le (le_of_lt hS2)
    have h42 : ofNatK K 4 * ofNatK K 2 = ofNatK K 8 := by rw [← ofNatK_mul]
    rw [← mul_div_assoc]
    apply (le_div_iff h2_pos).mpr
    rw [F.mul_assoc, F.mul_comm (normSq z) (ofNatK K 2), ← F.mul_assoc, h42]
    exact hmul
  -- Pointwise lower bound with a = S2 / 2
  have hpt : ∀ u v : Fin n,
      (ofNatK K 8 / ofNatK K n) * (sq (z u + z v) - pow4 (z u + z v) / normSq z) ≤
      minK (sq (z u + z v)) (ofNatK K 2 * normSq z / ofNatK K n) := by
    intro u v
    have hq := universal_quartic_lb (Nat.lt_of_lt_of_le (by decide) hn) hS2 ha_pos hna (z u + z v)
    have hc1 : ofNatK K 4 * normSq z / (ofNatK K n * (normSq z / ofNatK K 2)) =
        ofNatK K 8 / ofNatK K n := by
      have hne1 : ofNatK K n * (normSq z / ofNatK K 2) ≠ 0 := ne_of_gt (mul_pos hn_pos ha_pos)
      have hne2 : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      have h2ne : ofNatK K 2 ≠ 0 := ne_of_gt h2_pos
      rw [div_eq_div_iff hne1 hne2]
      have h82 : ofNatK K 8 = ofNatK K 4 * ofNatK K 2 := by rw [← ofNatK_mul]
      rw [h82, F.mul_comm (ofNatK K n) (normSq z / ofNatK K 2), ← F.mul_assoc,
          F.mul_assoc (ofNatK K 4) (ofNatK K 2), F.mul_comm (ofNatK K 2) (normSq z / ofNatK K 2),
          div_mul_cancel h2ne, F.mul_assoc]
    have hc2 : ofNatK K 2 * normSq z / (ofNatK K n * sq (normSq z / ofNatK K 2)) =
        (ofNatK K 8 / ofNatK K n) / normSq z := by
      have hne1 : ofNatK K n * sq (normSq z / ofNatK K 2) ≠ 0 :=
        ne_of_gt (mul_pos hn_pos (mul_pos ha_pos ha_pos))
      have hne2 : ofNatK K n * normSq z ≠ 0 := ne_of_gt (mul_pos hn_pos hS2)
      have h2ne : ofNatK K 2 ≠ 0 := ne_of_gt h2_pos
      have hne_n : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      have hne_s : normSq z ≠ 0 := ne_of_gt hS2
      have hdiv_div : (ofNatK K 8 / ofNatK K n) / normSq z = ofNatK K 8 / (ofNatK K n * normSq z) := by
        suffices h : ((ofNatK K 8 / ofNatK K n) / normSq z) * (ofNatK K n * normSq z) = ofNatK K 8 by
          have h1 := congrArg (fun x => x / (ofNatK K n * normSq z)) h
          rw [mul_div_cancel hne2] at h1; exact h1
        rw [F.mul_comm (ofNatK K n) (normSq z), ← F.mul_assoc, div_mul_cancel hne_s, div_mul_cancel hne_n]
      rw [hdiv_div, div_eq_div_iff hne1 hne2]
      have hsq_half : sq (normSq z / ofNatK K 2) * ofNatK K 4 = sq (normSq z) := by
        unfold sq
        have h4 : ofNatK K 4 = ofNatK K 2 * ofNatK K 2 := by rw [← ofNatK_mul]
        rw [h4, F.mul_assoc, ← F.mul_assoc (normSq z / ofNatK K 2) (ofNatK K 2),
            div_mul_cancel h2ne, F.mul_comm (normSq z) (ofNatK K 2), ← F.mul_assoc,
            div_mul_cancel h2ne]
      have h84 : ofNatK K 8 = ofNatK K 2 * ofNatK K 4 := by rw [← ofNatK_mul]
      rw [h84, F.mul_assoc (ofNatK K 2), F.mul_assoc (ofNatK K 2)]
      congr 1
      rw [← F.mul_assoc (ofNatK K 4), F.mul_comm (ofNatK K 4) (ofNatK K n),
          F.mul_assoc (ofNatK K n), F.mul_comm (ofNatK K 4), hsq_half]
      unfold sq
      rw [F.mul_comm (normSq z) (ofNatK K n * normSq z), F.mul_assoc (ofNatK K n)]
    rw [hc1, hc2] at hq
    have hrw : (ofNatK K 8 / ofNatK K n) * (sq (z u + z v) - pow4 (z u + z v) / normSq z) =
        (ofNatK K 8 / ofNatK K n) * sq (z u + z v) -
        (ofNatK K 8 / ofNatK K n) / normSq z * pow4 (z u + z v) := by
      rw [mul_sub]
      congr 1
      simp only [F.div_eq_mul_inv]
      rw [F.mul_comm (pow4 (z u + z v)), ← F.mul_assoc]
    rw [hrw]; exact hq
  -- Sum over all pairs u < v
  have hsum_le : pairSum n (fun u v => (ofNatK K 8 / ofNatK K n) *
        (sq (z u + z v) - pow4 (z u + z v) / normSq z)) ≤ Psi z := by
    unfold Psi pairSum
    apply finSum_le_finSum; intro u
    apply finSum_le_finSum; intro v
    by_cases hlt : u.val < v.val
    · simp only [ite_eq_left hlt]; exact hpt u v
    · simp only [ite_eq_right hlt]; exact F.le_refl 0
  have heval : pairSum n (fun u v => (ofNatK K 8 / ofNatK K n) *
        (sq (z u + z v) - pow4 (z u + z v) / normSq z)) =
      (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z +
      (ofNatK K 4 * ofNatK K (n - 8) / ofNatK K n) *
        (sq (normSq z) - ofNatK K 2 * sumPow4 z) / normSq z := by
    have hfac : pairSum n (fun u v => (ofNatK K 8 / ofNatK K n) *
          (sq (z u + z v) - pow4 (z u + z v) / normSq z)) =
        (ofNatK K 8 / ofNatK K n) * (pairSum n (fun u v => sq (z u + z v)) -
          pairSum n (fun u v => pow4 (z u + z v)) / normSq z) := by
      unfold pairSum
      have hsub_s : finSum n (fun u => finSum n (fun v => if u.val < v.val then sq (z u + z v) else 0)) -
          finSum n (fun u => finSum n (fun v => if u.val < v.val then pow4 (z u + z v) else 0)) / normSq z =
          finSum n (fun u => finSum n (fun v => if u.val < v.val then
            sq (z u + z v) - pow4 (z u + z v) / normSq z else 0)) := by
        rw [F.div_eq_mul_inv, ← finSum_mul_right, ← finSum_sub]
        apply finSum_congr; intro u
        rw [← finSum_mul_right, ← finSum_sub]
        apply finSum_congr; intro v
        by_cases hlt : u.val < v.val
        · simp only [ite_eq_left hlt, F.div_eq_mul_inv]
        · simp only [ite_eq_right hlt, zero_mul, sub_zero]
      rw [hsub_s, ← finSum_mul_left]
      apply finSum_congr; intro u
      rw [← finSum_mul_left]
      apply finSum_congr; intro v
      by_cases hlt : u.val < v.val
      · simp only [ite_eq_left hlt]
      · simp only [ite_eq_right hlt, mul_zero]
    rw [hfac, pairSum_sq_add (Nat.le_trans (by decide) hn) z hsum, pairSum_pow4_add hn z hsum]
    -- Pure algebraic identity: multiply both sides by n * S2
    have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
    have hS2_ne : normSq z ≠ 0 := ne_of_gt hS2
    have hns_ne : ofNatK K n * normSq z ≠ 0 := ne_of_gt (mul_pos hn_pos hS2)
    suffices hmul : ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * normSq z -
        (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z)) / normSq z)) * (ofNatK K n * normSq z) =
        ((ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z +
         (ofNatK K 4 * ofNatK K (n - 8) / ofNatK K n) *
           (sq (normSq z) - ofNatK K 2 * sumPow4 z) / normSq z) * (ofNatK K n * normSq z) by
      have h := congrArg (fun x => x / (ofNatK K n * normSq z)) hmul
      rw [mul_div_cancel hns_ne, mul_div_cancel hns_ne] at h; exact h
    -- Simplify LHS * (n * S2)
    have hL : ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * normSq z -
        (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z)) / normSq z)) * (ofNatK K n * normSq z) =
        ofNatK K 8 * (ofNatK K (n - 2) * sq (normSq z) -
          (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z))) := by
      have hre : ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * normSq z -
          (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z)) / normSq z)) * (ofNatK K n * normSq z) =
          ((ofNatK K 8 / ofNatK K n) * ofNatK K n) * ((ofNatK K (n - 2) * normSq z -
          (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z)) / normSq z) * normSq z) := by
        rw [F.mul_assoc, ← F.mul_assoc _ (ofNatK K n), F.mul_comm _ (ofNatK K n),
            F.mul_assoc (ofNatK K n), ← F.mul_assoc]
      rw [hre, div_mul_cancel hn_ne]
      congr 1
      rw [sub_mul, div_mul_cancel hS2_ne]
      congr 1; unfold sq; rw [F.mul_assoc]
    -- Simplify RHS * (n * S2)
    have hR : ((ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z +
         (ofNatK K 4 * ofNatK K (n - 8) / ofNatK K n) *
           (sq (normSq z) - ofNatK K 2 * sumPow4 z) / normSq z) * (ofNatK K n * normSq z) =
        (ofNatK K 4 * ofNatK K n - ofNatK K 8) * sq (normSq z) +
        ofNatK K 4 * ofNatK K (n - 8) * (sq (normSq z) - ofNatK K 2 * sumPow4 z) := by
      rw [right_distrib]
      congr 1
      · rw [F.mul_assoc, F.mul_comm (normSq z) (ofNatK K n * normSq z),
            ← F.mul_assoc (ofNatK K 4 - ofNatK K 8 / ofNatK K n),
            ← F.mul_assoc (ofNatK K 4 - ofNatK K 8 / ofNatK K n),
            sub_mul, div_mul_cancel hn_ne]
        unfold sq; rw [F.mul_assoc]
      · rw [F.mul_comm (ofNatK K n) (normSq z), ← F.mul_assoc, div_mul_cancel hS2_ne,
            F.mul_assoc, F.mul_comm (sq (normSq z) - ofNatK K 2 * sumPow4 z),
            ← F.mul_assoc, div_mul_cancel hn_ne]
    rw [hL, hR]
    -- Now compare coefficients of sq (normSq z) and sumPow4 z!
    have hn2_eq : ofNatK K (n - 2) = ofNatK K (n - 8) + ofNatK K 6 := by
      rw [← ofNatK_add]
      congr 1; omega
    have hn_eq : ofNatK K n = ofNatK K (n - 8) + ofNatK K 8 := by
      rw [← ofNatK_add, Nat.sub_add_cancel hn]
    have h83 : ofNatK K 8 * ofNatK K 3 = ofNatK K 24 := by rw [← ofNatK_mul]
    have h86 : ofNatK K 8 * ofNatK K 6 = ofNatK K 48 := by rw [← ofNatK_mul]
    have h48 : ofNatK K 4 * ofNatK K 8 = ofNatK K 32 := by rw [← ofNatK_mul]
    have h42 : ofNatK K 4 * ofNatK K 2 = ofNatK K 8 := by rw [← ofNatK_mul]
    rw [hn2_eq, hn_eq]
    rw [right_distrib (ofNatK K (n - 8)) (ofNatK K 6), F.left_distrib (ofNatK K 4)]
    rw [mul_sub, F.left_distrib (ofNatK K 8), F.left_distrib (ofNatK K 8)]
    rw [← F.mul_assoc (ofNatK K 8) (ofNatK K 6), h86, ← F.mul_assoc (ofNatK K 8) (ofNatK K 3), h83]
    rw [h48, mul_sub (ofNatK K 4 * ofNatK K (n - 8))]
    have h4n2 : ofNatK K 4 * ofNatK K (n - 8) * (ofNatK K 2 * sumPow4 z) =
        ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z) := by
      rw [← F.mul_assoc, F.mul_assoc (ofNatK K 4), F.mul_comm (ofNatK K (n - 8)) (ofNatK K 2),
          ← F.mul_assoc (ofNatK K 4), h42, F.mul_assoc]
    rw [h4n2]
    have h48_24 : ofNatK K 48 * sq (normSq z) - ofNatK K 24 * sq (normSq z) =
        ofNatK K 24 * sq (normSq z) := by
      rw [← sub_mul]
      have : ofNatK K 48 = ofNatK K 24 + ofNatK K 24 := by rw [← ofNatK_add]
      rw [this, add_sub_cancel]
    have h32_8 : ofNatK K 32 - ofNatK K 8 = ofNatK K 24 := by
      have : ofNatK K 32 = ofNatK K 24 + ofNatK K 8 := by rw [← ofNatK_add]
      rw [this, add_sub_cancel]
    have h44 : ofNatK K 4 * ofNatK K (n - 8) * sq (normSq z) +
        ofNatK K 4 * ofNatK K (n - 8) * sq (normSq z) =
        ofNatK K 8 * (ofNatK K (n - 8) * sq (normSq z)) := by
      rw [← right_distrib, ← right_distrib]
      have : ofNatK K 4 + ofNatK K 4 = ofNatK K 8 := by rw [← ofNatK_add]
      rw [this, F.mul_assoc]
    -- Both sides equal 8*(n-8)*S2^2 + 24*S2^2 - 8*(n-8)*S4
    have hL2 : ofNatK K 8 * (ofNatK K (n - 8) * sq (normSq z)) + ofNatK K 48 * sq (normSq z) -
        (ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z) + ofNatK K 24 * sq (normSq z)) =
        ofNatK K 8 * (ofNatK K (n - 8) * sq (normSq z)) + ofNatK K 24 * sq (normSq z) -
        ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z) := by
      rw [F.sub_eq_add_neg, neg_add, F.add_assoc,
          F.add_comm (-(ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z))) (-(ofNatK K 24 * sq (normSq z))),
          ← F.add_assoc (ofNatK K 48 * sq (normSq z)), ← F.sub_eq_add_neg (ofNatK K 48 * sq (normSq z)),
          h48_24, ← F.add_assoc, ← F.sub_eq_add_neg]
    have hR2 : (ofNatK K 4 * ofNatK K (n - 8) + ofNatK K 32 - ofNatK K 8) * sq (normSq z) +
        (ofNatK K 4 * ofNatK K (n - 8) * sq (normSq z) - ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z)) =
        ofNatK K 8 * (ofNatK K (n - 8) * sq (normSq z)) + ofNatK K 24 * sq (normSq z) -
        ofNatK K 8 * (ofNatK K (n - 8) * sumPow4 z) := by
      have hsub32 : ofNatK K 4 * ofNatK K (n - 8) + ofNatK K 32 - ofNatK K 8 =
          ofNatK K 4 * ofNatK K (n - 8) + ofNatK K 24 := by
        rw [F.sub_eq_add_neg, F.add_assoc, ← F.sub_eq_add_neg, h32_8]
      rw [hsub32, right_distrib]
      rw [F.sub_eq_add_neg, ← F.add_assoc, F.add_assoc (ofNatK K 4 * ofNatK K (n - 8) * sq (normSq z)),
          F.add_comm (ofNatK K 24 * sq (normSq z)), ← F.add_assoc, h44, ← F.sub_eq_add_neg]
    rw [hL2, hR2]
  -- Now the extra term is >= 0!
  have hextra : 0 ≤ (ofNatK K 4 * ofNatK K (n - 8) / ofNatK K n) *
      (sq (normSq z) - ofNatK K 2 * sumPow4 z) / normSq z := by
    rcases hcase with rfl | hle
    · simp only [Nat.sub_self, ofNatK, mul_zero, F.div_eq_mul_inv, zero_mul]
      exact F.le_refl 0
    · apply div_nonneg _ hS2
      apply F.mul_nonneg _ _ _ (sub_nonneg.mpr hle)
      exact div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 4) (ofNatK_nonneg (n - 8))) hn_pos
  have hle_final := add_le_add (F.le_refl ((ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z)) hextra
  rw [add_zero, ← heval] at hle_final
  exact F.le_trans _ _ _ hle_final hsum_le

/-! ### Section 5: Case 2 (n >= 9 and 2 * S4 > S2^2) -/

theorem exists_argmax {n : Nat} (hn : 0 < n) (f : Fin n → K) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i ≤ f i0 := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨0, Nat.zero_lt_succ 0⟩, fun i => ?_⟩
      have hi : i = ⟨0, Nat.zero_lt_succ 0⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]; exact F.le_refl _
    | succ m =>
      obtain ⟨j0, hj0⟩ := ih (Nat.zero_lt_succ m) (fun i => f i.castSucc)
      let last : Fin (m + 2) := ⟨m + 1, Nat.lt_succ_self (m + 1)⟩
      rcases F.le_total (f j0.castSucc) (f last) with hle | hle
      · refine ⟨last, fun i => ?_⟩
        by_cases heq : i.val = m + 1
        · have hi : i = last := Fin.ext heq; rw [hi]; exact F.le_refl _
        · have hlt : i.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) heq
          exact F.le_trans _ _ _ (hj0 ⟨i.val, hlt⟩) hle
      · refine ⟨j0.castSucc, fun i => ?_⟩
        by_cases heq : i.val = m + 1
        · have hi : i = last := Fin.ext heq; rw [hi]; exact hle
        · have hlt : i.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt) heq
          exact hj0 ⟨i.val, hlt⟩

theorem normSq_neg {n : Nat} (z : Fin n → K) :
    normSq (fun i => -z i) = normSq z := by
  unfold normSq; apply finSum_congr; intro i; unfold sq; exact neg_mul_neg (z i) (z i)

theorem sumPow4_neg {n : Nat} (z : Fin n → K) :
    sumPow4 (fun i => -z i) = sumPow4 z := by
  unfold sumPow4; apply finSum_congr; intro i; unfold pow4 sq; rw [neg_mul_neg]

theorem Psi_neg {n : Nat} (z : Fin n → K) :
    Psi (fun i => -z i) = Psi z := by
  unfold Psi pairSum
  rw [normSq_neg]
  apply finSum_congr; intro u; apply finSum_congr; intro v
  by_cases hlt : u.val < v.val
  · simp only [ite_eq_left hlt]
    have hsq : sq (-z u + -z v) = sq (z u + z v) := by
      rw [← neg_add]; unfold sq; exact neg_mul_neg _ _
    rw [hsq]
  · simp only [ite_eq_right hlt]

def Psi1 {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  finSum n (fun j => if j = i0 then 0 else minK (sq (z i0 + z j)) (ofNatK K 2 * normSq z / ofNatK K n))

def Psi2 {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  pairSum n (fun u v => if u = i0 ∨ v = i0 then 0 else minK (sq (z u + z v)) (ofNatK K 2 * normSq z / ofNatK K n))

theorem pairSum_split_vertex {n : Nat} (i0 : Fin n) (f : Fin n → Fin n → K)
    (hsym : ∀ u v, f u v = f v u) :
    pairSum n f =
    finSum n (fun j => if j = i0 then 0 else f i0 j) +
    pairSum n (fun u v => if u = i0 ∨ v = i0 then 0 else f u v) := by
  have hpart : ∀ u v : Fin n,
      (if u.val < v.val then f u v else 0) =
      (if u.val < v.val ∧ u = i0 then f u v else 0) +
      (if u.val < v.val ∧ v = i0 then f u v else 0) +
      (if u.val < v.val ∧ ¬ (u = i0 ∨ v = i0) then f u v else 0) := by
    intro u v
    by_cases hlt : u.val < v.val
    · by_cases hu : u = i0
      · have hv : v ≠ i0 := fun h => Nat.ne_of_lt hlt (by rw [hu, h])
        simp [hu, hv, add_zero]
      · by_cases hv : v = i0
        · simp [hu, hv, F.zero_add, add_zero]
        · simp [hlt, hu, hv, F.zero_add]
    · simp [hlt, add_zero]
  unfold pairSum
  rw [finSum_congr (fun u => finSum_congr (fun v => hpart u v))]
  simp only [finSum_add]
  have h1 : finSum n (fun u => finSum n (fun v => if u.val < v.val ∧ u = i0 then f u v else 0)) =
      finSum n (fun v => if i0.val < v.val then f i0 v else 0) := by
    rw [finSum_swap]
    apply finSum_congr; intro v
    have hc : finSum n (fun u => if u.val < v.val ∧ u = i0 then f u v else 0) =
        finSum n (fun u => if u = i0 then (if i0.val < v.val then f i0 v else 0) else 0) := by
      apply finSum_congr; intro u
      by_cases hu : u = i0
      · subst hu; simp
      · simp [hu]
    rw [hc, finSum_single]
  have h2 : finSum n (fun u => finSum n (fun v => if u.val < v.val ∧ v = i0 then f u v else 0)) =
      finSum n (fun u => if u.val < i0.val then f i0 u else 0) := by
    apply finSum_congr; intro u
    have hc : finSum n (fun v => if u.val < v.val ∧ v = i0 then f u v else 0) =
        finSum n (fun v => if v = i0 then (if u.val < i0.val then f i0 u else 0) else 0) := by
      apply finSum_congr; intro v
      by_cases hv : v = i0
      · subst hv; simp [hsym u v]
      · simp [hv]
    rw [hc, finSum_single]
  have h12 : finSum n (fun v => if i0.val < v.val then f i0 v else 0) +
      finSum n (fun u => if u.val < i0.val then f i0 u else 0) =
      finSum n (fun j => if j = i0 then 0 else f i0 j) := by
    rw [← finSum_add]
    apply finSum_congr; intro j
    rcases Nat.lt_trichotomy i0.val j.val with hlt | heq | hgt
    · have hne : j ≠ i0 := fun h => Nat.ne_of_lt hlt (congrArg Fin.val h).symm
      have hng : ¬ j.val < i0.val := Nat.not_lt.mpr (Nat.le_of_lt hlt)
      simp [hlt, hng, hne, add_zero]
    · have hj : j = i0 := Fin.ext heq.symm
      subst hj; simp [Nat.lt_irrefl, add_zero]
    · have hne : j ≠ i0 := fun h => Nat.ne_of_gt hgt (congrArg Fin.val h).symm
      have hnl : ¬ i0.val < j.val := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      simp [hgt, hnl, hne, F.zero_add]
  have h3 : finSum n (fun u => finSum n (fun v => if u.val < v.val ∧ ¬ (u = i0 ∨ v = i0) then f u v else 0)) =
      finSum n (fun u => finSum n (fun v => if u.val < v.val then (if u = i0 ∨ v = i0 then 0 else f u v) else 0)) := by
    apply finSum_congr; intro u; apply finSum_congr; intro v
    by_cases hlt : u.val < v.val
    · by_cases hor : u = i0 ∨ v = i0
      · simp [hlt, hor]
      · simp [hlt, hor]
    · simp [hlt]
  rw [h1, h2, h12, h3]

theorem Psi_eq_Psi1_add_Psi2 {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    Psi z = Psi1 z i0 + Psi2 z i0 := by
  unfold Psi Psi1 Psi2
  exact pairSum_split_vertex i0
    (fun u v => minK (sq (z u + z v)) (ofNatK K 2 * normSq z / ofNatK K n))
    (fun u v => by rw [F.add_comm (z u) (z v)])

-- Sum of squares and 4th powers on {j != i0}
def remSumSq {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  finSum n (fun j => if j = i0 then 0 else sq (z j))

def remSumCube {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  finSum n (fun j => if j = i0 then 0 else z j * z j * z j)

def remSumPow4 {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  finSum n (fun j => if j = i0 then 0 else pow4 (z j))

def S2_2 {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  pairSum n (fun u v => if u = i0 ∨ v = i0 then 0 else sq (z u + z v))

def S4_2 {n : Nat} (z : Fin n → K) (i0 : Fin n) : K :=
  pairSum n (fun u v => if u = i0 ∨ v = i0 then 0 else pow4 (z u + z v))

theorem remSumSq_eq {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    remSumSq z i0 = normSq z - sq (z i0) := by
  have h := finSum_split i0 (fun j => sq (z j))
  change normSq z = sq (z i0) + remSumSq z i0 at h
  rw [h, F.add_comm, add_sub_cancel]

theorem remSum_eq_neg {n : Nat} (z : Fin n → K) (i0 : Fin n) (hsum : finSum n z = 0) :
    finSum n (fun j => if j = i0 then 0 else z j) = -z i0 := by
  have h := finSum_split i0 z
  rw [hsum] at h
  exact (neg_eq_of_add_eq_zero h.symm).symm

theorem remSumPow4_eq {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    remSumPow4 z i0 = sumPow4 z - pow4 (z i0) := by
  have h := finSum_split i0 (fun j => pow4 (z j))
  change sumPow4 z = pow4 (z i0) + remSumPow4 z i0 at h
  rw [h, F.add_comm, add_sub_cancel]

-- Lower bound on remSumSq: normSq z <= n * remSumSq z i0 (i.e. r >= 1/n)
theorem normSq_le_n_mul_remSumSq {n : Nat} (hn : 1 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) :
    normSq z ≤ ofNatK K n * remSumSq z i0 := by
  let a : Fin n → K := fun j => if j = i0 then 0 else 1
  let b : Fin n → K := fun j => if j = i0 then 0 else z j
  have hcs := finSum_cauchy_schwarz a b
  have hab : finSum n (fun j => a j * b j) = -z i0 := by
    have hc : finSum n (fun j => a j * b j) = finSum n (fun j => if j = i0 then 0 else z j) := by
      apply finSum_congr; intro j
      by_cases h : j = i0
      · simp [a, b, h, zero_mul]
      · simp [a, b, h, F.one_mul]
    rw [hc, remSum_eq_neg z i0 hsum]
  have ha2 : finSum n (fun j => sq (a j)) = ofNatK K (n - 1) := by
    have h1 := finSum_split i0 (fun _ : Fin n => (1 : K))
    rw [finSum_const, mul_one] at h1
    have hc : finSum n (fun j => sq (a j)) = finSum n (fun j => if j = i0 then 0 else (1 : K)) := by
      apply finSum_congr; intro j
      by_cases h : j = i0
      · simp [a, h, sq, zero_mul]
      · simp [a, h, sq, F.one_mul]
    rw [hc]
    have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [this]; rfl
    rw [hn1, F.add_comm (1 : K)] at h1
    exact (add_right_cancel h1).symm
  have hb2 : finSum n (fun j => sq (b j)) = remSumSq z i0 := by
    unfold remSumSq; apply finSum_congr; intro j
    by_cases h : j = i0
    · simp [b, h, sq, zero_mul]
    · simp [b, h]
  rw [hab, ha2, hb2] at hcs
  have hsqneg : sq (-z i0) = sq (z i0) := by unfold sq; exact neg_mul_neg _ _
  rw [hsqneg] at hcs
  -- sq (z i0) <= (n - 1) * remSumSq => normSq z = sq (z i0) + remSumSq <= n * remSumSq
  have hadd := add_le_add_right hcs (remSumSq z i0)
  have hL : sq (z i0) + remSumSq z i0 = normSq z := by
    rw [remSumSq_eq, F.add_comm, sub_add_cancel]
  have hR : ofNatK K (n - 1) * remSumSq z i0 + remSumSq z i0 = ofNatK K n * remSumSq z i0 := by
    have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
      have : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [this]; rfl
    rw [hn1, right_distrib, F.one_mul]
  rw [hL, hR] at hadd
  exact hadd

-- Identity: S2_2 z i0 = (n - 4) * remSumSq z i0 + normSq z
theorem S2_2_eq {n : Nat} (hn : 4 ≤ n) (z : Fin n → K) (i0 : Fin n) (hsum : finSum n z = 0) :
    S2_2 z i0 = ofNatK K (n - 4) * remSumSq z i0 + normSq z := by
  have hsp := pairSum_split_vertex i0 (fun u v => sq (z u + z v)) (fun u v => by rw [F.add_comm (z u) (z v)])
  rw [pairSum_sq_add (Nat.le_trans (by decide) hn) z hsum] at hsp
  change ofNatK K (n - 2) * normSq z =
    finSum n (fun j => if j = i0 then 0 else sq (z i0 + z j)) + S2_2 z i0 at hsp
  have h1 : finSum n (fun j => if j = i0 then 0 else sq (z i0 + z j)) =
      ofNatK K (n - 4) * sq (z i0) + normSq z := by
    have hc : finSum n (fun j => if j = i0 then 0 else sq (z i0 + z j)) =
        finSum n (fun j => if j = i0 then 0 else sq (z i0)) +
        finSum n (fun j => if j = i0 then 0 else sq (z j)) +
        ofNatK K 2 * z i0 * finSum n (fun j => if j = i0 then 0 else z j) := by
      rw [← finSum_mul_left, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro j
      by_cases h : j = i0
      · simp [h, mul_zero, add_zero]
      · simp only [ite_eq_right h]
        rw [sq_add, F.mul_assoc]
    rw [hc, remSum_eq_neg z i0 hsum]
    have hconst : finSum n (fun j => if j = i0 then 0 else sq (z i0)) =
        ofNatK K (n - 1) * sq (z i0) := by
      have hsp1 := finSum_split i0 (fun _ : Fin n => sq (z i0))
      rw [finSum_const] at hsp1
      have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide) hn)).symm
        rw [this]; rfl
      rw [hn1, right_distrib, F.one_mul, F.add_comm (sq (z i0))] at hsp1
      exact (add_right_cancel hsp1).symm
    rw [hconst]
    change ofNatK K (n - 1) * sq (z i0) + remSumSq z i0 + ofNatK K 2 * z i0 * (-z i0) = _
    rw [mul_neg, F.mul_assoc (ofNatK K 2), remSumSq_eq]
    change ofNatK K (n - 1) * sq (z i0) + (normSq z - sq (z i0)) + -(ofNatK K 2 * sq (z i0)) = _
    have hn14 : ofNatK K (n - 1) = ofNatK K (n - 4) + ofNatK K 3 := by
      rw [← ofNatK_add]; congr 1; omega
    have h312 : ofNatK K 3 = 1 + ofNatK K 2 := by
      simp only [ofNatK, F.zero_add, F.add_comm]
    rw [hn14, h312, right_distrib, right_distrib, F.one_mul]
    simp only [F.sub_eq_add_neg]
    rw [F.add_assoc (ofNatK K (n - 4) * sq (z i0)),
        F.add_assoc (ofNatK K (n - 4) * sq (z i0))]
    congr 1
    rw [F.add_comm (sq (z i0) + ofNatK K 2 * sq (z i0)) (normSq z + -sq (z i0)),
        F.add_assoc (normSq z + -sq (z i0)),
        F.add_assoc (normSq z) (-sq (z i0)),
        F.add_assoc (sq (z i0)) (ofNatK K 2 * sq (z i0)),
        F.add_neg_cancel, add_zero, neg_add_cancel, add_zero]
  rw [h1] at hsp
  have hS2 : normSq z = sq (z i0) + remSumSq z i0 := by
    rw [remSumSq_eq, F.add_comm, sub_add_cancel]
  have hn24 : ofNatK K (n - 2) = ofNatK K (n - 4) + ofNatK K 2 := by
    rw [← ofNatK_add]; congr 1; omega
  have hL : ofNatK K (n - 2) * normSq z =
      (ofNatK K (n - 4) * sq (z i0) + normSq z) + (ofNatK K (n - 4) * remSumSq z i0 + normSq z) := by
    rw [hn24, right_distrib]
    have h2S : ofNatK K 2 * normSq z = normSq z + normSq z := by
      simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
    rw [h2S]
    have hsplit : ofNatK K (n - 4) * normSq z =
        ofNatK K (n - 4) * sq (z i0) + ofNatK K (n - 4) * remSumSq z i0 := by
      conv => lhs; rw [hS2]
      exact F.left_distrib _ _ _
    rw [hsplit]
    rw [F.add_assoc, ← F.add_assoc (ofNatK K (n - 4) * remSumSq z i0),
        F.add_comm (ofNatK K (n - 4) * remSumSq z i0) (normSq z),
        F.add_assoc (normSq z), ← F.add_assoc,
        F.add_comm (normSq z) (ofNatK K (n - 4) * remSumSq z i0)]
  rw [hL] at hsp
  exact (add_left_cancel hsp).symm

-- Bounds on T4 and T3: remSumPow4 <= sq (remSumSq), sq (remSumCube) <= remSumSq^3
theorem remSumPow4_le_sq_remSumSq {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    remSumPow4 z i0 ≤ sq (remSumSq z i0) := by
  unfold remSumPow4 remSumSq sq
  have hpt : ∀ j : Fin n, (if j = i0 then (0 : K) else sq (z j) * sq (z j)) ≤
      (if j = i0 then (0 : K) else sq (z j)) * finSum n (fun k => if k = i0 then 0 else sq (z k)) := by
    intro j
    by_cases h : j = i0
    · simp [h, zero_mul]; exact F.le_refl 0
    · simp only [ite_eq_right h]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg (z j))
      have hsp := finSum_split j (fun k => if k = i0 then (0 : K) else sq (z k))
      rw [ite_eq_right h] at hsp
      rw [hsp]
      have hnn : 0 ≤ finSum n (fun k => if k = j then 0 else if k = i0 then (0 : K) else sq (z k)) := by
        apply finSum_nonneg; intro k
        by_cases hk1 : k = j
        · simp [hk1]; exact F.le_refl 0
        · simp only [ite_eq_right hk1]
          by_cases hk2 : k = i0
          · simp [hk2]; exact F.le_refl 0
          · simp only [ite_eq_right hk2]; exact sq_nonneg (z k)
      have hle := F.add_le_add_left _ _ (sq (z j)) hnn
      rw [add_zero] at hle; exact hle
  have hsum := finSum_le_finSum hpt
  rw [finSum_mul_right] at hsum
  exact hsum

theorem sq_remSumCube_le {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    sq (remSumCube z i0) ≤ remSumSq z i0 * remSumPow4 z i0 := by
  let a : Fin n → K := fun j => if j = i0 then 0 else z j
  let b : Fin n → K := fun j => if j = i0 then 0 else sq (z j)
  have hcs := finSum_cauchy_schwarz a b
  have hab : finSum n (fun j => a j * b j) = remSumCube z i0 := by
    unfold remSumCube; apply finSum_congr; intro j
    by_cases h : j = i0
    · simp [a, b, h, zero_mul]
    · simp [a, b, h, sq, F.mul_assoc]
  have ha2 : finSum n (fun j => sq (a j)) = remSumSq z i0 := by
    unfold remSumSq; apply finSum_congr; intro j
    by_cases h : j = i0
    · simp [a, h, sq, zero_mul]
    · simp [a, h]
  have hb2 : finSum n (fun j => sq (b j)) = remSumPow4 z i0 := by
    unfold remSumPow4; apply finSum_congr; intro j
    by_cases h : j = i0
    · simp [b, h, sq, zero_mul]
    · simp [b, h, pow4]
  rw [hab, ha2, hb2] at hcs
  exact hcs

-- Identity: S4_2 z i0 = (n - 9) * remSumPow4 z i0 + 3 * sq (remSumSq z i0) - 4 * z i0 * remSumCube z i0
theorem S4_2_eq {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n) (hsum : finSum n z = 0) :
    S4_2 z i0 = ofNatK K (n - 9) * remSumPow4 z i0 + ofNatK K 3 * sq (remSumSq z i0) -
      ofNatK K 4 * z i0 * remSumCube z i0 := by
  have hsp := pairSum_split_vertex i0 (fun u v => pow4 (z u + z v)) (fun u v => by rw [F.add_comm (z u) (z v)])
  rw [pairSum_pow4_add (Nat.le_trans (by decide) hn) z hsum] at hsp
  change ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z) =
    finSum n (fun j => if j = i0 then 0 else pow4 (z i0 + z j)) + S4_2 z i0 at hsp
  -- Compute sum_{j != i0} (z i0 + z j)^4
  have h1 : finSum n (fun j => if j = i0 then 0 else pow4 (z i0 + z j)) =
      ofNatK K (n - 5) * pow4 (z i0) + remSumPow4 z i0 +
      ofNatK K 4 * z i0 * remSumCube z i0 +
      ofNatK K 6 * sq (z i0) * remSumSq z i0 := by
    have hc : finSum n (fun j => if j = i0 then 0 else pow4 (z i0 + z j)) =
        finSum n (fun j => if j = i0 then 0 else pow4 (z i0)) +
        remSumPow4 z i0 +
        ofNatK K 4 * (z i0 * z i0 * z i0) * finSum n (fun j => if j = i0 then 0 else z j) +
        ofNatK K 4 * z i0 * remSumCube z i0 +
        ofNatK K 6 * sq (z i0) * remSumSq z i0 := by
      unfold remSumPow4 remSumCube remSumSq
      simp only [← finSum_mul_left, ← finSum_add]
      apply finSum_congr; intro j
      by_cases h : j = i0
      · simp [h, mul_zero, add_zero]
      · simp only [ite_eq_right h]
        rw [pow4_add]
        simp only [F.mul_assoc]
    rw [hc, remSum_eq_neg z i0 hsum]
    have hconst : finSum n (fun j => if j = i0 then 0 else pow4 (z i0)) =
        ofNatK K (n - 1) * pow4 (z i0) := by
      have hsp1 := finSum_split i0 (fun _ : Fin n => pow4 (z i0))
      rw [finSum_const] at hsp1
      have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
        have : n = (n - 1) + 1 := (Nat.sub_add_cancel (Nat.le_trans (by decide) hn)).symm
        rw [this]; rfl
      rw [hn1, right_distrib, F.one_mul, F.add_comm (pow4 (z i0))] at hsp1
      exact (add_right_cancel hsp1).symm
    rw [hconst]
    have h4neg : ofNatK K 4 * (z i0 * z i0 * z i0) * -z i0 = -(ofNatK K 4 * pow4 (z i0)) := by
      rw [mul_neg, F.mul_assoc (ofNatK K 4)]
      congr 1; unfold pow4 sq; rw [F.mul_assoc (z i0 * z i0)]
    rw [h4neg]
    have hn15 : ofNatK K (n - 1) = ofNatK K (n - 5) + ofNatK K 4 := by
      rw [← ofNatK_add]; congr 1; omega
    rw [hn15, right_distrib]
    -- (n-5)*p4 + 4*p4 + T4 + (-(4*p4)) + ... = (n-5)*p4 + T4 + ...
    congr 1; congr 1
    rw [F.add_assoc (ofNatK K (n - 5) * pow4 (z i0)),
        F.add_assoc (ofNatK K (n - 5) * pow4 (z i0)),
        F.add_comm (ofNatK K 4 * pow4 (z i0)) (remSumPow4 z i0),
        F.add_assoc (remSumPow4 z i0), F.add_neg_cancel, add_zero]
  -- Now substitute h1 into hsp and cancel!
  rw [h1] at hsp
  apply add_left_cancel (a := ofNatK K (n - 5) * pow4 (z i0) + remSumPow4 z i0 +
      ofNatK K 4 * z i0 * remSumCube z i0 + ofNatK K 6 * sq (z i0) * remSumSq z i0)
  rw [← hsp]
  -- Show LHS = (n - 8) * sumPow4 z + 3 * sq (normSq z)
  have hS4 : sumPow4 z = pow4 (z i0) + remSumPow4 z i0 := by
    rw [remSumPow4_eq, F.add_comm, sub_add_cancel]
  have hS2 : normSq z = sq (z i0) + remSumSq z i0 := by
    rw [remSumSq_eq, F.add_comm, sub_add_cancel]
  have hS2_sq : ofNatK K 3 * sq (normSq z) =
      ofNatK K 3 * pow4 (z i0) + ofNatK K 3 * sq (remSumSq z i0) +
      ofNatK K 6 * sq (z i0) * remSumSq z i0 := by
    rw [hS2, sq_add, F.left_distrib, F.left_distrib]
    congr 1
    have h32 : ofNatK K 3 * ofNatK K 2 = ofNatK K 6 := by rw [← ofNatK_mul]
    rw [← F.mul_assoc, h32, ← F.mul_assoc]
  have hn85 : ofNatK K (n - 8) + ofNatK K 3 = ofNatK K (n - 5) := by
    rw [← ofNatK_add]; congr 1; omega
  have hn89 : ofNatK K (n - 8) = ofNatK K (n - 9) + 1 := by
    have : n - 8 = (n - 9) + 1 := by omega
    rw [this]; rfl
  -- Simplify RHS = (n-5)*p4 + (n-8)*T4 + 3*r^2 + 6*x*r
  have hRHS : ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq (normSq z) =
      ofNatK K (n - 5) * pow4 (z i0) + (ofNatK K (n - 9) * remSumPow4 z i0 + remSumPow4 z i0) +
      ofNatK K 3 * sq (remSumSq z i0) + ofNatK K 6 * sq (z i0) * remSumSq z i0 := by
    rw [hS4, F.left_distrib, hS2_sq]
    have hT4 : ofNatK K (n - 8) * remSumPow4 z i0 =
        ofNatK K (n - 9) * remSumPow4 z i0 + remSumPow4 z i0 := by
      rw [hn89, right_distrib, F.one_mul]
    rw [hT4]
    have hp4 : ofNatK K (n - 8) * pow4 (z i0) + ofNatK K 3 * pow4 (z i0) =
        ofNatK K (n - 5) * pow4 (z i0) := by
      rw [← right_distrib, hn85]
    rw [← F.add_assoc (ofNatK K (n - 8) * pow4 (z i0) + _),
        ← F.add_assoc (ofNatK K (n - 8) * pow4 (z i0) + _),
        F.add_assoc (ofNatK K (n - 8) * pow4 (z i0)),
        F.add_comm (ofNatK K (n - 9) * remSumPow4 z i0 + remSumPow4 z i0) (ofNatK K 3 * pow4 (z i0)),
        ← F.add_assoc (ofNatK K (n - 8) * pow4 (z i0)), hp4]
  rw [hRHS]
  -- Simplify LHS: cancel + 4*z_i0*T3 and - 4*z_i0*T3
  let A := ofNatK K (n - 5) * pow4 (z i0)
  let B := remSumPow4 z i0
  let C := ofNatK K 4 * z i0 * remSumCube z i0
  let D := ofNatK K 6 * sq (z i0) * remSumSq z i0
  let E := ofNatK K (n - 9) * remSumPow4 z i0
  let G := ofNatK K 3 * sq (remSumSq z i0)
  change A + (E + B) + G + D = A + B + C + D + (E + G - C)
  symm
  rw [F.sub_eq_add_neg]
  rw [F.add_assoc (A + B + C) D, F.add_comm D (E + G + -C), ← F.add_assoc (A + B + C)]
  congr 1
  rw [F.add_assoc (A + B) C, F.add_comm (E + G) (-C), ← F.add_assoc C (-C),
      F.add_neg_cancel, F.zero_add]
  rw [← F.add_assoc (A + B) E G]
  congr 1
  rw [F.add_assoc A B E, F.add_comm B E]

-- Helper: 4 * r * (S2 - r) <= S2^2 (pure algebra: (S2 - 2r)^2 >= 0)
theorem four_mul_r_mul_sub_le_sq (S2 r : K) :
    ofNatK K 4 * (r * (S2 - r)) ≤ sq S2 := by
  apply sub_nonneg.mp
  have h : sq S2 - ofNatK K 4 * (r * (S2 - r)) = sq (S2 - ofNatK K 2 * r) := by
    rw [sq_sub]
    have h4r2 : sq (ofNatK K 2 * r) = ofNatK K 4 * sq r := by
      unfold sq
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [F.mul_assoc, ← F.mul_assoc r (ofNatK K 2), F.mul_comm r (ofNatK K 2),
          F.mul_assoc (ofNatK K 2) r, ← F.mul_assoc, h4]
    have h4sr : ofNatK K 2 * (S2 * (ofNatK K 2 * r)) = ofNatK K 4 * (r * S2) := by
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [F.mul_comm S2 (ofNatK K 2 * r), ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2),
          h4, F.mul_assoc (ofNatK K 4)]
    rw [h4r2, h4sr, mul_sub, mul_sub]
    unfold sq
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_comm (-(ofNatK K 4 * (r * S2))) (ofNatK K 4 * (r * r)), ← F.add_assoc]
  rw [h]; exact sq_nonneg _

-- Helper: if a^2 <= b^2 and 0 <= b then a <= b and -a <= b
theorem le_of_sq_le_sq {a b : K} (hb : 0 ≤ b) (h : sq a ≤ sq b) : a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · have hlt : b < a := lt_of_not_le hab
    have hpos : 0 < a + b := add_lt_add_of_lt_of_le (lt_of_le_of_lt hb hlt) hb |> fun h1 => by rw [add_zero] at h1; exact h1
    have hdiff : 0 < sq a - sq b := by
      have hid : sq a - sq b = (a - b) * (a + b) := by
        unfold sq; rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm b a]
        simp only [F.sub_eq_add_neg, neg_add, F.add_assoc, ← F.add_assoc (a * b) (-(a * b)),
            F.add_neg_cancel, F.zero_add]
      rw [hid]; exact mul_pos (sub_pos.mpr hlt) hpos
    exact False.elim (not_le_of_lt (sub_pos.mp hdiff) h)

-- Bound: -4 * z i0 * T3 <= 2 * remSumSq * normSq
theorem neg_four_mul_z_T3_le {n : Nat} (z : Fin n → K) (i0 : Fin n) :
    -(ofNatK K 4 * z i0 * remSumCube z i0) ≤ ofNatK K 2 * remSumSq z i0 * normSq z := by
  have hr_nn : 0 ≤ remSumSq z i0 := finSum_nonneg (fun j => by
    by_cases h : j = i0
    · simp only [ite_eq_left h]; exact F.le_refl 0
    · simp only [ite_eq_right h]; exact sq_nonneg (z j))
  have hS2_nn : 0 ≤ normSq z := finSum_nonneg (fun j => sq_nonneg (z j))
  have hb_nn : 0 ≤ ofNatK K 2 * remSumSq z i0 * normSq z :=
    F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofNatK_nonneg 2) hr_nn) hS2_nn
  apply le_of_sq_le_sq hb_nn
  have hsqL : sq (-(ofNatK K 4 * z i0 * remSumCube z i0)) =
      ofNatK K 16 * (sq (z i0) * sq (remSumCube z i0)) := by
    unfold sq; rw [neg_mul_neg]
    have h16 : ofNatK K 4 * ofNatK K 4 = ofNatK K 16 := by rw [← ofNatK_mul]
    rw [F.mul_assoc (ofNatK K 4), F.mul_assoc (ofNatK K 4),
        ← F.mul_assoc (z i0 * remSumCube z i0) (ofNatK K 4),
        F.mul_comm (z i0 * remSumCube z i0) (ofNatK K 4),
        F.mul_assoc (ofNatK K 4) (z i0 * remSumCube z i0),
        ← F.mul_assoc (ofNatK K 4) (ofNatK K 4), h16]
    congr 1
    rw [F.mul_assoc, ← F.mul_assoc (remSumCube z i0) (z i0),
        F.mul_comm (remSumCube z i0) (z i0), F.mul_assoc (z i0) (remSumCube z i0), ← F.mul_assoc]
  have hsqR : sq (ofNatK K 2 * remSumSq z i0 * normSq z) =
      ofNatK K 4 * (sq (remSumSq z i0) * sq (normSq z)) := by
    unfold sq
    have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
    rw [F.mul_assoc (ofNatK K 2), F.mul_assoc (ofNatK K 2),
        ← F.mul_assoc (remSumSq z i0 * normSq z) (ofNatK K 2),
        F.mul_comm (remSumSq z i0 * normSq z) (ofNatK K 2),
        F.mul_assoc (ofNatK K 2) (remSumSq z i0 * normSq z),
        ← F.mul_assoc (ofNatK K 2) (ofNatK K 2), h4]
    congr 1
    rw [F.mul_assoc, ← F.mul_assoc (normSq z) (remSumSq z i0),
        F.mul_comm (normSq z) (remSumSq z i0), F.mul_assoc (remSumSq z i0) (normSq z), ← F.mul_assoc]
  rw [hsqL, hsqR]
  have hT3 : sq (remSumCube z i0) ≤ remSumSq z i0 * sq (remSumSq z i0) :=
    F.le_trans _ _ _ (sq_remSumCube_le z i0)
      (mul_le_mul_of_nonneg_left (remSumPow4_le_sq_remSumSq z i0) hr_nn)
  have h1 : ofNatK K 16 * (sq (z i0) * sq (remSumCube z i0)) ≤
      ofNatK K 16 * (sq (z i0) * (remSumSq z i0 * sq (remSumSq z i0))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hT3 (sq_nonneg _)) (ofNatK_nonneg 16)
  have h4r : ofNatK K 4 * (remSumSq z i0 * sq (z i0)) ≤ sq (normSq z) := by
    have hzx : sq (z i0) = normSq z - remSumSq z i0 := by
      rw [remSumSq_eq, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg,
          ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    rw [hzx]; exact four_mul_r_mul_sub_le_sq (normSq z) (remSumSq z i0)
  have h2 : ofNatK K 16 * (sq (z i0) * (remSumSq z i0 * sq (remSumSq z i0))) ≤
      ofNatK K 4 * (sq (remSumSq z i0) * sq (normSq z)) := by
    have h16 : ofNatK K 16 = ofNatK K 4 * ofNatK K 4 := by rw [← ofNatK_mul]
    have hre : ofNatK K 16 * (sq (z i0) * (remSumSq z i0 * sq (remSumSq z i0))) =
        ofNatK K 4 * (sq (remSumSq z i0) * (ofNatK K 4 * (remSumSq z i0 * sq (z i0)))) := by
      rw [h16, F.mul_assoc (ofNatK K 4)]
      congr 1
      rw [F.mul_comm (sq (z i0)) (remSumSq z i0 * sq (remSumSq z i0)),
          F.mul_assoc (remSumSq z i0), F.mul_comm (sq (remSumSq z i0)) (sq (z i0)),
          ← F.mul_assoc (remSumSq z i0), F.mul_comm (remSumSq z i0 * sq (z i0)) (sq (remSumSq z i0)),
          ← F.mul_assoc (ofNatK K 4), F.mul_comm (ofNatK K 4) (sq (remSumSq z i0)),
          F.mul_assoc (sq (remSumSq z i0))]
    rw [hre]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h4r (sq_nonneg _)) (ofNatK_nonneg 4)
  exact F.le_trans _ _ _ h1 h2

-- Upper bound on S4_2: S4_2 <= (n - 6) * r^2 + 2 * r * S2
theorem S4_2_le_U_tilde {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n) (hsum : finSum n z = 0) :
    S4_2 z i0 ≤ ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z := by
  rw [S4_2_eq hn z i0 hsum, F.sub_eq_add_neg]
  have h1 : ofNatK K (n - 9) * remSumPow4 z i0 ≤ ofNatK K (n - 9) * sq (remSumSq z i0) :=
    mul_le_mul_of_nonneg_left (remSumPow4_le_sq_remSumSq z i0) (ofNatK_nonneg (n - 9))
  have h2 := neg_four_mul_z_T3_le z i0
  have hsum_le := add_le_add (add_le_add_right h1 (ofNatK K 3 * sq (remSumSq z i0))) h2
  have hn6 : ofNatK K (n - 9) * sq (remSumSq z i0) + ofNatK K 3 * sq (remSumSq z i0) =
      ofNatK K (n - 6) * sq (remSumSq z i0) := by
    rw [← right_distrib, ← ofNatK_add]
    have h93 : n - 9 + 3 = n - 6 := by omega
    rw [h93]
  rw [hn6] at hsum_le
  exact hsum_le

-- Lemma 4 (Sum-of-Two-Squares Lemma):
-- Whenever 4 * S2_2 * S2 <= n * U_tilde (where U_tilde = (n - 6) * r^2 + 2 * r * S2) and 2 * r < S2,
-- we have (2 - 4/n) * S2 < Psi2 z i0!
theorem Psi2_gt_of_U_tilde_ge {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hr_lt : ofNatK K 2 * remSumSq z i0 < normSq z)
    (hU_ge : ofNatK K 4 * S2_2 z i0 * normSq z ≤
      ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z)) :
    (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * normSq z < Psi2 z i0 := by
  let S2 := normSq z
  let r := remSumSq z i0
  let s22 := S2_2 z i0
  let U := ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (Nat.lt_of_lt_of_le (by decide) hn)
  have hr_pos : 0 < r := by
    have hnr := normSq_le_n_mul_remSumSq (Nat.le_trans (by decide) hn) z i0 hsum
    by_cases hle : r ≤ 0
    · have h1 := mul_le_mul_of_nonneg_left hle (le_of_lt hn_pos)
      rw [mul_zero] at h1
      exact False.elim (not_le_of_lt hS2 (F.le_trans _ _ _ hnr h1))
    · exact lt_of_not_le hle
  have hs22_pos : 0 < s22 := by
    change 0 < S2_2 z i0
    rw [S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum]
    have hnn : 0 ≤ ofNatK K (n - 4) * r := F.mul_nonneg _ _ (ofNatK_nonneg (n - 4)) (le_of_lt hr_pos)
    have h1 := add_lt_add_of_le_of_lt hnn hS2
    rw [F.zero_add] at h1; exact h1
  have hU_pos : 0 < U := by
    have h1 : 0 ≤ ofNatK K (n - 6) * sq r := F.mul_nonneg _ _ (ofNatK_nonneg (n - 6)) (sq_nonneg r)
    have h2 : 0 < ofNatK K 2 * r * S2 := mul_pos (mul_pos (ofNatK_pos (by decide)) hr_pos) hS2
    have h3 := add_lt_add_of_le_of_lt h1 h2
    rw [F.zero_add] at h3; exact h3
  let a := U / s22
  have ha_pos : 0 < a := div_pos hU_pos hs22_pos
  have hna : ofNatK K 4 * S2 ≤ ofNatK K n * a := by
    change ofNatK K 4 * S2 ≤ ofNatK K n * (U / s22)
    rw [← mul_div_assoc]
    exact (le_div_iff hs22_pos).mpr (by
      rw [F.mul_assoc (ofNatK K 4), F.mul_comm S2 s22, ← F.mul_assoc (ofNatK K 4)]
      exact hU_ge)
  -- Apply universal_quartic_lb to every pair (u, v) with u != i0 and v != i0
  have hPsi2_ge : (ofNatK K 4 * S2 / (ofNatK K n * a)) * s22 -
      (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * S4_2 z i0 ≤ Psi2 z i0 := by
    have hfac : (ofNatK K 4 * S2 / (ofNatK K n * a)) * s22 -
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * S4_2 z i0 =
        pairSum n (fun u v => if u = i0 ∨ v = i0 then 0 else
          (ofNatK K 4 * S2 / (ofNatK K n * a)) * sq (z u + z v) -
          (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 (z u + z v)) := by
      unfold s22 S2_2 S4_2 pairSum
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
      apply finSum_congr; intro u
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_sub]
      apply finSum_congr; intro v
      by_cases hlt : u.val < v.val
      · simp only [ite_eq_left hlt]
        by_cases hor : u = i0 ∨ v = i0
        · simp only [ite_eq_left hor, mul_zero, sub_zero]
        · simp only [ite_eq_right hor]
      · simp only [ite_eq_right hlt, mul_zero, sub_zero]
    rw [hfac]
    unfold Psi2 pairSum
    apply finSum_le_finSum; intro u; apply finSum_le_finSum; intro v
    by_cases hlt : u.val < v.val
    · simp only [ite_eq_left hlt]
      by_cases hor : u = i0 ∨ v = i0
      · simp only [ite_eq_left hor]; exact F.le_refl 0
      · simp only [ite_eq_right hor]
        exact universal_quartic_lb (Nat.lt_of_lt_of_le (by decide) hn) hS2 ha_pos hna (z u + z v)
    · simp only [ite_eq_right hlt]; exact F.le_refl 0
  -- Replace S4_2 by U >= S4_2
  have hS4_le : S4_2 z i0 ≤ U := S4_2_le_U_tilde hn z i0 hsum
  have hcoeff_nn : 0 ≤ ofNatK K 2 * S2 / (ofNatK K n * sq a) :=
    div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2)) (mul_pos hn_pos (mul_pos ha_pos ha_pos))
  have hsub_le : (ofNatK K 4 * S2 / (ofNatK K n * a)) * s22 -
      (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * U ≤ Psi2 z i0 := by
    have h1 := mul_le_mul_of_nonneg_left hS4_le hcoeff_nn
    have h2 := F.add_le_add_left _ _ ((ofNatK K 4 * S2 / (ofNatK K n * a)) * s22) (neg_le_neg h1)
    rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at h2
    exact F.le_trans _ _ _ h2 hPsi2_ge
  -- Simplify LHS to (2 * S2 / n) * (s22^2 / U)
  have hlhs_eq : (ofNatK K 4 * S2 / (ofNatK K n * a)) * s22 -
      (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * U =
      (ofNatK K 2 * S2 * sq s22) / (ofNatK K n * U) := by
    have hnU_ne : ofNatK K n * U ≠ 0 := ne_of_gt (mul_pos hn_pos hU_pos)
    have hna_ne : ofNatK K n * a ≠ 0 := ne_of_gt (mul_pos hn_pos ha_pos)
    have hna2_ne : ofNatK K n * sq a ≠ 0 := ne_of_gt (mul_pos hn_pos (mul_pos ha_pos ha_pos))
    have hs22_ne : s22 ≠ 0 := ne_of_gt hs22_pos
    have hU_ne : U ≠ 0 := ne_of_gt hU_pos
    have hterm1 : (ofNatK K 4 * S2 / (ofNatK K n * a)) * s22 =
        (ofNatK K 4 * S2 * sq s22) / (ofNatK K n * U) := by
      rw [F.mul_comm _ s22, ← mul_div_assoc]
      rw [div_eq_div_iff hna_ne hnU_ne]
      have ha_eq : ofNatK K n * a * s22 = ofNatK K n * U := by
        rw [F.mul_assoc]; congr 1; exact div_mul_cancel hs22_ne
      rw [F.mul_comm (ofNatK K 4 * S2 * sq s22) (ofNatK K n * a)]
      unfold sq
      rw [← F.mul_assoc (ofNatK K n * a), F.mul_comm (ofNatK K n * a) (ofNatK K 4 * S2),
          F.mul_assoc (ofNatK K 4 * S2), ← F.mul_assoc (ofNatK K n * a) s22, ha_eq]
      rw [F.mul_comm (ofNatK K n * U) s22, ← F.mul_assoc, F.mul_comm s22 (ofNatK K 4 * S2),
          F.mul_assoc (ofNatK K 4 * S2 * s22), F.mul_assoc (ofNatK K 4 * S2)]
    have hterm2 : (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * U =
        (ofNatK K 2 * S2 * sq s22) / (ofNatK K n * U) := by
      rw [F.mul_comm _ U, ← mul_div_assoc]
      rw [div_eq_div_iff hna2_ne hnU_ne]
      have ha2_eq : ofNatK K n * sq a * sq s22 = ofNatK K n * sq U := by
        rw [F.mul_assoc]; congr 1
        unfold sq a
        rw [F.mul_assoc, ← F.mul_assoc (U / s22) s22, div_mul_cancel hs22_ne,
            F.mul_comm U s22, ← F.mul_assoc, div_mul_cancel hs22_ne]
      rw [F.mul_comm (ofNatK K 2 * S2 * sq s22) (ofNatK K n * sq a),
          ← F.mul_assoc (ofNatK K n * sq a), F.mul_comm (ofNatK K n * sq a) (ofNatK K 2 * S2),
          F.mul_assoc (ofNatK K 2 * S2), ha2_eq]
      unfold sq
      rw [← F.mul_assoc (ofNatK K n) U U, F.mul_comm (ofNatK K n * U) U,
          ← F.mul_assoc (ofNatK K 2 * S2) U, F.mul_comm (ofNatK K 2 * S2) U]
    rw [hterm1, hterm2, ← sub_div, ← sub_mul, ← sub_mul]
    have h42 : ofNatK K 4 - ofNatK K 2 = ofNatK K 2 := by
      have : ofNatK K 4 = ofNatK K 2 + ofNatK K 2 := by rw [← ofNatK_add]
      rw [this, add_sub_cancel]
    rw [h42]
  rw [hlhs_eq] at hsub_le
  -- Now prove (2 - 4/n) * S2 < (2 * S2 * sq s22) / (n * U) via 2 * s22^2 - (2n - 4) * U = 2 * (S2 - 2r)^2 > 0!
  refine lt_of_lt_of_le ?_ hsub_le
  apply (lt_div_iff (mul_pos hn_pos hU_pos)).mpr
  have hLHS : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 * (ofNatK K n * U) =
      S2 * (ofNatK K (2 * n - 4) * U) := by
    have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
    have h2n4 : ofNatK K 2 * ofNatK K n - ofNatK K 4 = ofNatK K (2 * n - 4) := by
      have : ofNatK K 2 * ofNatK K n = ofNatK K (2 * n - 4) + ofNatK K 4 := by
        rw [← ofNatK_mul, ← ofNatK_add]; congr 1; omega
      rw [this, add_sub_cancel]
    rw [F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K n * U), ← F.mul_assoc _ (ofNatK K n * U),
        ← F.mul_assoc _ (ofNatK K n), sub_mul, div_mul_cancel hn_ne, h2n4,
        F.mul_comm _ S2]
  have hRHS : ofNatK K 2 * S2 * sq s22 = S2 * (ofNatK K 2 * sq s22) := by
    rw [F.mul_comm (ofNatK K 2) S2, F.mul_assoc]
  rw [hLHS, hRHS]
  apply mul_lt_mul_of_pos_left _ hS2
  -- Key identity: 2 * s22^2 - (2n - 4) * U = 2 * (S2 - 2r)^2 > 0!
  apply sub_pos.mp
  have hkey : ofNatK K 2 * sq s22 - ofNatK K (2 * n - 4) * U =
      ofNatK K 2 * sq (S2 - ofNatK K 2 * r) := by
    have hs22_eq : s22 = ofNatK K (n - 4) * r + S2 := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
    rw [hs22_eq, sq_add]
    have h2s22 : ofNatK K 2 * (sq (ofNatK K (n - 4) * r) + sq S2 +
        ofNatK K 2 * (ofNatK K (n - 4) * r * S2)) =
        ofNatK K (2 * (n - 4) * (n - 4)) * sq r + ofNatK K (4 * (n - 4)) * (r * S2) +
        ofNatK K 2 * sq S2 := by
      rw [F.left_distrib, F.left_distrib]
      have ht1 : ofNatK K 2 * sq (ofNatK K (n - 4) * r) = ofNatK K (2 * (n - 4) * (n - 4)) * sq r := by
        unfold sq
        rw [ofNatK_mul, ofNatK_mul, F.mul_assoc (ofNatK K 2 * ofNatK K (n - 4)),
            F.mul_assoc (ofNatK K 2)]
        congr 1
        rw [F.mul_assoc, ← F.mul_assoc r (ofNatK K (n - 4)), F.mul_comm r (ofNatK K (n - 4)),
            F.mul_assoc (ofNatK K (n - 4)) r, ← F.mul_assoc]
      have ht3 : ofNatK K 2 * (ofNatK K 2 * (ofNatK K (n - 4) * r * S2)) =
          ofNatK K (4 * (n - 4)) * (r * S2) := by
        rw [ofNatK_mul]
        have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [← F.mul_assoc, h4, F.mul_assoc (ofNatK K 4), F.mul_assoc (ofNatK K (n - 4)),
            ← F.mul_assoc (ofNatK K 4)]
      rw [ht1, ht3, F.add_assoc, F.add_comm (ofNatK K 2 * sq S2), ← F.add_assoc]
    have hU_exp : ofNatK K (2 * n - 4) * U =
        ofNatK K ((2 * n - 4) * (n - 6)) * sq r + ofNatK K (4 * (n - 2)) * (r * S2) := by
      show ofNatK K (2 * n - 4) * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2) = _
      rw [F.left_distrib, ← F.mul_assoc, ← ofNatK_mul]
      congr 1
      rw [F.mul_assoc (ofNatK K 2), ← F.mul_assoc, ← ofNatK_mul]
      congr 1; congr 1; omega
    have hRHS_exp : ofNatK K 2 * sq (S2 - ofNatK K 2 * r) =
        ofNatK K 8 * sq r + ofNatK K 2 * sq S2 - ofNatK K 8 * (r * S2) := by
      rw [sq_sub, mul_sub, F.left_distrib]
      have ht2 : ofNatK K 2 * sq (ofNatK K 2 * r) = ofNatK K 8 * sq r := by
        unfold sq
        have h8 : ofNatK K 2 * (ofNatK K 2 * ofNatK K 2) = ofNatK K 8 := by
          rw [← ofNatK_mul, ← ofNatK_mul]
        rw [← h8, F.mul_assoc (ofNatK K 2) (ofNatK K 2 * ofNatK K 2)]
        congr 1
        rw [F.mul_assoc, ← F.mul_assoc r (ofNatK K 2), F.mul_comm r (ofNatK K 2),
            F.mul_assoc (ofNatK K 2) r, ← F.mul_assoc]
      have ht3 : ofNatK K 2 * (ofNatK K 2 * (S2 * (ofNatK K 2 * r))) = ofNatK K 8 * (r * S2) := by
        have h8 : ofNatK K 2 * ofNatK K 2 * ofNatK K 2 = ofNatK K 8 := by
          rw [← ofNatK_mul, ← ofNatK_mul]
        rw [F.mul_comm S2 (ofNatK K 2 * r), ← F.mul_assoc (ofNatK K 2),
            ← F.mul_assoc (ofNatK K 2 * ofNatK K 2), ← F.mul_assoc (ofNatK K 2 * ofNatK K 2),
            h8, F.mul_assoc (ofNatK K 8)]
      rw [ht2, ht3, F.add_comm (ofNatK K 2 * sq S2)]
    rw [h2s22, hU_exp, hRHS_exp]
    have hc_r2 : ofNatK K (2 * (n - 4) * (n - 4)) = ofNatK K ((2 * n - 4) * (n - 6)) + ofNatK K 8 := by
      rw [← ofNatK_add]; congr 1
      have hsub : n = (n - 6) + 6 := (Nat.sub_add_cancel (Nat.le_trans (by decide) hn)).symm
      generalize n - 6 = m at hsub ⊢
      subst hsub
      have h1 : m + 6 - 4 = m + 2 := by omega
      have h2 : 2 * (m + 6) - 4 = 2 * m + 8 := by omega
      rw [h1, h2]
      simp only [Nat.mul_add, Nat.add_mul]
      omega
    have hc_rS : ofNatK K (4 * (n - 2)) = ofNatK K (4 * (n - 4)) + ofNatK K 8 := by
      rw [← ofNatK_add]; congr 1; omega
    rw [hc_r2, hc_rS, right_distrib, right_distrib]
    let P := ofNatK K ((2 * n - 4) * (n - 6)) * sq r
    let Q := ofNatK K 8 * sq r
    let R := ofNatK K (4 * (n - 4)) * (r * S2)
    let T := ofNatK K 8 * (r * S2)
    let W := ofNatK K 2 * sq S2
    change (P + Q) + R + W - (P + (R + T)) = Q + W - T
    simp only [F.sub_eq_add_neg, neg_add]
    rw [F.add_assoc P Q, F.add_assoc P, F.add_assoc P,
        F.add_comm (Q + R + W) (-P + (-R + -T)),
        ← F.add_assoc P (-P + (-R + -T)), ← F.add_assoc P (-P),
        F.add_neg_cancel, F.zero_add]
    rw [F.add_comm (-R + -T) (Q + R + W), F.add_assoc Q R W, F.add_assoc Q,
        F.add_comm (R + W) (-R + -T), F.add_comm (-R) (-T), F.add_assoc (-T) (-R),
        ← F.add_assoc (-R) R W, neg_add_cancel, F.zero_add, F.add_comm (-T) W, ← F.add_assoc]
  rw [hkey]
  have hpos : 0 < S2 - ofNatK K 2 * r := sub_pos.mpr hr_lt
  exact mul_pos (ofNatK_pos (by decide)) (mul_pos hpos hpos)

-- Young's inequality for (A - B)^2:
-- For c > 0, (1 + c) * (A - B)^2 >= A^2 - (1/c)... even simpler, fraction-free:
-- (1) alpha = 1/2: 2 * (A - B)^2 >= A^2 - 2 * B^2  <=>  (A - 2B)^2 >= 0!
theorem young_sub_half (A B : K) : sq A - ofNatK K 2 * sq B ≤ ofNatK K 2 * sq (A - B) := by
  apply sub_nonneg.mp
  have h : ofNatK K 2 * sq (A - B) - (sq A - ofNatK K 2 * sq B) = sq (A - ofNatK K 2 * B) := by
    rw [sq_sub, sq_sub, mul_sub, F.left_distrib]
    have h2 : ofNatK K 2 * sq A - sq A = sq A := by
      simp only [ofNatK, F.zero_add, right_distrib, F.one_mul, add_sub_cancel]
    have h4B : sq (ofNatK K 2 * B) = ofNatK K 4 * sq B := by
      unfold sq
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [F.mul_assoc, ← F.mul_assoc B (ofNatK K 2), F.mul_comm B (ofNatK K 2),
          F.mul_assoc (ofNatK K 2) B, ← F.mul_assoc, h4]
    have h4AB : ofNatK K 2 * (A * (ofNatK K 2 * B)) = ofNatK K 4 * (A * B) := by
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [F.mul_comm A (ofNatK K 2 * B), ← F.mul_assoc, ← F.mul_assoc, h4,
          F.mul_assoc (ofNatK K 4), F.mul_comm B A]
    have h4AB' : ofNatK K 2 * (ofNatK K 2 * (A * B)) = ofNatK K 4 * (A * B) := by
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [← F.mul_assoc, h4]
    have h22B : ofNatK K 2 * sq B + ofNatK K 2 * sq B = ofNatK K 4 * sq B := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h4B, h4AB, h4AB']
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_assoc (ofNatK K 2 * sq A),
        add4_comm (ofNatK K 2 * sq A) (ofNatK K 2 * sq B + -(ofNatK K 4 * (A * B))) (-sq A) (ofNatK K 2 * sq B),
        ← F.sub_eq_add_neg (ofNatK K 2 * sq A) (sq A), h2,
        F.add_assoc (ofNatK K 2 * sq B), F.add_comm (-(ofNatK K 4 * (A * B))) (ofNatK K 2 * sq B),
        ← F.add_assoc (ofNatK K 2 * sq B) (ofNatK K 2 * sq B), h22B, ← F.add_assoc]
  rw [h]; exact sq_nonneg _

-- (2) beta = 2/3: 6 * (A - B)^2 >= 2 * A^2 - 3 * B^2  <=>  (2A - 3B)^2 >= 0!
theorem young_sub_twothirds (A B : K) :
    ofNatK K 2 * sq A - ofNatK K 3 * sq B ≤ ofNatK K 6 * sq (A - B) := by
  apply sub_nonneg.mp
  have h : ofNatK K 6 * sq (A - B) - (ofNatK K 2 * sq A - ofNatK K 3 * sq B) =
      sq (ofNatK K 2 * A - ofNatK K 3 * B) := by
    rw [sq_sub, sq_sub, mul_sub, F.left_distrib]
    have h4A : sq (ofNatK K 2 * A) = ofNatK K 4 * sq A := by
      unfold sq; have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [mul4_comm, h4]
    have h9B : sq (ofNatK K 3 * B) = ofNatK K 9 * sq B := by
      unfold sq; have h9 : ofNatK K 3 * ofNatK K 3 = ofNatK K 9 := by rw [← ofNatK_mul]
      rw [mul4_comm, h9]
    have h12AB : ofNatK K 2 * ((ofNatK K 2 * A) * (ofNatK K 3 * B)) = ofNatK K 12 * (A * B) := by
      have h12 : ofNatK K 2 * (ofNatK K 2 * ofNatK K 3) = ofNatK K 12 := by
        rw [← ofNatK_mul, ← ofNatK_mul]
      rw [mul4_comm, ← F.mul_assoc, h12]
    have h12AB' : ofNatK K 6 * (ofNatK K 2 * (A * B)) = ofNatK K 12 * (A * B) := by
      have h12 : ofNatK K 6 * ofNatK K 2 = ofNatK K 12 := by rw [← ofNatK_mul]
      rw [← F.mul_assoc, h12]
    have h62A : ofNatK K 6 * sq A - ofNatK K 2 * sq A = ofNatK K 4 * sq A := by
      rw [← sub_mul]
      have : ofNatK K 6 = ofNatK K 4 + ofNatK K 2 := by rw [← ofNatK_add]
      rw [this, add_sub_cancel]
    have h63B : ofNatK K 6 * sq B + ofNatK K 3 * sq B = ofNatK K 9 * sq B := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h4A, h9B, h12AB, h12AB']
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_assoc (ofNatK K 6 * sq A),
        add4_comm (ofNatK K 6 * sq A) (ofNatK K 6 * sq B + -(ofNatK K 12 * (A * B))) (-(ofNatK K 2 * sq A)) (ofNatK K 3 * sq B),
        ← F.sub_eq_add_neg (ofNatK K 6 * sq A), h62A,
        F.add_assoc (ofNatK K 6 * sq B), F.add_comm (-(ofNatK K 12 * (A * B))) (ofNatK K 3 * sq B),
        ← F.add_assoc (ofNatK K 6 * sq B) (ofNatK K 3 * sq B), h63B, ← F.add_assoc]
  rw [h]; exact sq_nonneg _

def countPred : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | n + 1, p => countPred n (fun i => p i.castSucc) + if p ⟨n, Nat.lt_succ_self n⟩ then 1 else 0

theorem finSum_indicator {n : Nat} (p : Fin n → Bool) :
    finSum n (fun i => if p i then (1 : K) else 0) = ofNatK K (countPred n p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, countPred, ofNatK_add, ih]
    cases p ⟨n, Nat.lt_succ_self n⟩ <;> simp [ofNatK, F.zero_add]

theorem countPred_le {n : Nat} (p : Fin n → Bool) : countPred n p ≤ n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    simp only [countPred]
    have h1 := ih (fun i => p i.castSucc)
    cases p ⟨n, Nat.lt_succ_self n⟩ <;> simp <;> omega

theorem exists_of_countPred_pos {n : Nat} {p : Fin n → Bool} (h : 0 < countPred n p) :
    ∃ i : Fin n, p i = true := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
    simp only [countPred] at h
    cases hp : p ⟨n, Nat.lt_succ_self n⟩
    · rw [hp] at h; simp at h
      obtain ⟨j, hj⟩ := ih h
      exact ⟨j.castSucc, hj⟩
    · exact ⟨⟨n, Nat.lt_succ_self n⟩, hp⟩

theorem exists_argmax_on_pred {n : Nat} {p : Fin n → Bool} (h : 0 < countPred n p) (f : Fin n → K) :
    ∃ j0 : Fin n, p j0 = true ∧ ∀ j : Fin n, p j = true → f j ≤ f j0 := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 h)
  | succ n ih =>
    simp only [countPred] at h
    let last : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    cases hp : p last
    · rw [hp] at h; simp at h
      obtain ⟨j0, hj0p, hj0max⟩ := ih h (fun i => f i.castSucc)
      refine ⟨j0.castSucc, hj0p, fun j hj => ?_⟩
      by_cases heq : j.val = n
      · have hj_eq : j = last := Fin.ext heq
        rw [hj_eq, hp] at hj; exact False.elim (Bool.noConfusion hj)
      · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) heq
        exact hj0max ⟨j.val, hlt⟩ hj
    · by_cases hrest : 0 < countPred n (fun i => p i.castSucc)
      · obtain ⟨j0, hj0p, hj0max⟩ := ih hrest (fun i => f i.castSucc)
        rcases F.le_total (f j0.castSucc) (f last) with hle | hle
        · refine ⟨last, hp, fun j hj => ?_⟩
          by_cases heq : j.val = n
          · have hj_eq : j = last := Fin.ext heq; rw [hj_eq]; exact F.le_refl _
          · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) heq
            exact F.le_trans _ _ _ (hj0max ⟨j.val, hlt⟩ hj) hle
        · refine ⟨j0.castSucc, hj0p, fun j hj => ?_⟩
          by_cases heq : j.val = n
          · have hj_eq : j = last := Fin.ext heq; rw [hj_eq]; exact hle
          · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) heq
            exact hj0max ⟨j.val, hlt⟩ hj
      · refine ⟨last, hp, fun j hj => ?_⟩
        by_cases heq : j.val = n
        · have hj_eq : j = last := Fin.ext heq; rw [hj_eq]; exact F.le_refl _
        · have hlt : j.val < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) heq
          have hpos : 0 < countPred n (fun i => p i.castSucc) := by
            have h1 : (0 : K) < finSum n (fun i => if p i.castSucc then (1 : K) else 0) := by
              have hsp := finSum_split ⟨j.val, hlt⟩ (fun i => if p i.castSucc then (1 : K) else 0)
              have hj' : p (Fin.castSucc ⟨j.val, hlt⟩) = true := hj
              rw [ite_eq_left hj'] at hsp
              rw [hsp]
              have hnn : 0 ≤ finSum n (fun i => if i = ⟨j.val, hlt⟩ then 0 else if p i.castSucc then (1 : K) else 0) := by
                apply finSum_nonneg; intro i
                by_cases hi : i = ⟨j.val, hlt⟩
                · simp [hi]; exact F.le_refl 0
                · simp only [ite_eq_right hi]
                  cases p i.castSucc <;> simp [F.le_refl, le_of_lt zero_lt_one]
              have hlt1 := add_lt_add_of_lt_of_le zero_lt_one hnn
              rw [add_zero] at hlt1; exact hlt1
            rw [finSum_indicator] at h1
            cases hc : countPred n (fun i => p i.castSucc) with
            | zero => rw [hc] at h1; exact False.elim (not_le_of_lt h1 (F.le_refl 0))
            | succ m => exact Nat.zero_lt_succ m
          exact False.elim (hrest hpos)

theorem finSum_pred_cs {n : Nat} (p : Fin n → Bool) (f : Fin n → K) :
    sq (finSum n (fun j => if p j then f j else 0)) ≤
    ofNatK K (countPred n p) * finSum n (fun j => if p j then sq (f j) else 0) := by
  let a : Fin n → K := fun j => if p j then 1 else 0
  let b : Fin n → K := fun j => if p j then f j else 0
  have hcs := finSum_cauchy_schwarz a b
  have hab : finSum n (fun j => a j * b j) = finSum n (fun j => if p j then f j else 0) := by
    apply finSum_congr; intro j
    cases h : p j <;> simp [a, b, h, zero_mul, F.one_mul]
  have ha2 : finSum n (fun j => sq (a j)) = ofNatK K (countPred n p) := by
    rw [← finSum_indicator p]; apply finSum_congr; intro j
    cases h : p j <;> simp [a, h, sq, zero_mul, F.one_mul]
  have hb2 : finSum n (fun j => sq (b j)) = finSum n (fun j => if p j then sq (f j) else 0) := by
    apply finSum_congr; intro j
    cases h : p j <;> simp [b, h, sq, zero_mul]
  rw [hab, ha2, hb2] at hcs; exact hcs

-- Helper: ofNatK K is injective (follows from 0 < 1)
theorem ofNatK_inj {a b : Nat} (h : ofNatK K a = ofNatK K b) : a = b := by
  by_cases hab : a = b
  · exact hab
  · rcases Nat.lt_or_gt_of_ne hab with hlt | hgt
    · have hltK : ofNatK K a < ofNatK K b :=
        lt_of_lt_of_le (by
          change ofNatK K a < ofNatK K a + 1
          have h3 := add_lt_add_left (K := K) zero_lt_one (ofNatK K a)
          rw [add_zero] at h3; exact h3) (ofNatK_le_ofNatK hlt)
      exact False.elim (ne_of_lt hltK h)
    · have hltK : ofNatK K b < ofNatK K a :=
        lt_of_lt_of_le (by
          change ofNatK K b < ofNatK K b + 1
          have h3 := add_lt_add_left (K := K) zero_lt_one (ofNatK K b)
          rw [add_zero] at h3; exact h3) (ofNatK_le_ofNatK hgt)
      exact False.elim (ne_of_lt hltK h.symm)

theorem ofNatK_le_iff {a b : Nat} : ofNatK K a ≤ ofNatK K b ↔ a ≤ b := by
  constructor
  · intro hle
    by_cases h : a ≤ b
    · exact h
    · have hlt : b + 1 ≤ a := Nat.lt_of_not_le h
      have hltK : ofNatK K b < ofNatK K a :=
        lt_of_lt_of_le (by
          change ofNatK K b < ofNatK K b + 1
          have h3 := add_lt_add_left (K := K) zero_lt_one (ofNatK K b)
          rw [add_zero] at h3; exact h3) (ofNatK_le_ofNatK hlt)
      exact False.elim (not_le_of_lt hltK hle)
  · exact ofNatK_le_ofNatK

-- Sub-lemma 3c (pure quadratic): if S2 < 2*x and 18*x < 11*S2 then
--   2 * (x^2 + (S2 - x - (3*x - S2)/9) * (S2 - x)) < S2^2
theorem quad_contra_3c {x S2 : K} (hS2 : 0 < S2)
    (hx_gt : S2 < ofNatK K 2 * x) (hx_lt : ofNatK K 18 * x < ofNatK K 11 * S2) :
    ofNatK K 2 * (sq x + (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x)) < sq S2 := by
  have h9_pos : (0 : K) < ofNatK K 9 := ofNatK_pos (by decide)
  have h9_ne : ofNatK K 9 ≠ 0 := ne_of_gt h9_pos
  suffices hdiff : ofNatK K 2 * (sq x + (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x)) * ofNatK K 9 -
      sq S2 * ofNatK K 9 < 0 by
    have hlt9 : ofNatK K 2 * (sq x + (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x)) * ofNatK K 9 <
        sq S2 * ofNatK K 9 := by
      have h1 := add_lt_add_right hdiff (sq S2 * ofNatK K 9)
      rw [sub_add_cancel, F.zero_add] at h1; exact h1
    by_cases hle : sq S2 ≤ ofNatK K 2 * (sq x + (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x))
    · exact False.elim (not_le_of_lt hlt9 (mul_le_mul_of_nonneg_right hle (le_of_lt h9_pos)))
    · exact lt_of_not_le hle
  have h9rt : (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * ofNatK K 9 =
      ofNatK K 10 * S2 - ofNatK K 12 * x := by
    rw [sub_mul, div_mul_cancel h9_ne, sub_mul, F.mul_comm S2 (ofNatK K 9), F.mul_comm x (ofNatK K 9)]
    have h91 : ofNatK K 9 * S2 + S2 = ofNatK K 10 * S2 := by
      have : ofNatK K 10 = ofNatK K 9 + 1 := rfl
      rw [this, right_distrib, F.one_mul]
    have h93 : ofNatK K 9 * x + ofNatK K 3 * x = ofNatK K 12 * x := by
      rw [← right_distrib, ← ofNatK_add]
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_comm (-(ofNatK K 3 * x)) S2,
        add4_comm (ofNatK K 9 * S2) (-(ofNatK K 9 * x)) S2 (-(ofNatK K 3 * x)),
        h91, ← neg_add, h93]
  have hL_simp : ofNatK K 2 * (sq x + (S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x)) * ofNatK K 9 -
      sq S2 * ofNatK K 9 =
      ofNatK K 42 * sq x - ofNatK K 44 * (x * S2) + ofNatK K 11 * sq S2 := by
    have h18 : ofNatK K 2 * ofNatK K 9 = ofNatK K 18 := by rw [← ofNatK_mul]
    rw [F.left_distrib, right_distrib]
    have ht1 : ofNatK K 2 * sq x * ofNatK K 9 = ofNatK K 18 * sq x := by
      rw [F.mul_comm (ofNatK K 2) (sq x), F.mul_assoc, h18, F.mul_comm]
    have ht2 : ofNatK K 2 * ((S2 - x - (ofNatK K 3 * x - S2) / ofNatK K 9) * (S2 - x)) * ofNatK K 9 =
        ofNatK K 20 * sq S2 - ofNatK K 44 * (x * S2) + ofNatK K 24 * sq x := by
      rw [F.mul_assoc (ofNatK K 2), F.mul_comm (S2 - x - _) (S2 - x),
          F.mul_assoc (S2 - x), h9rt]
      rw [sub_mul, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
      have h20 : ofNatK K 2 * (S2 * (ofNatK K 10 * S2)) = ofNatK K 20 * sq S2 := by
        have : ofNatK K 2 * ofNatK K 10 = ofNatK K 20 := by rw [← ofNatK_mul]
        unfold sq; rw [← F.mul_assoc S2 (ofNatK K 10), F.mul_comm S2 (ofNatK K 10),
            F.mul_assoc (ofNatK K 10) S2, ← F.mul_assoc (ofNatK K 2), this]
      have h24a : ofNatK K 2 * (S2 * (ofNatK K 12 * x)) = ofNatK K 24 * (x * S2) := by
        have : ofNatK K 2 * ofNatK K 12 = ofNatK K 24 := by rw [← ofNatK_mul]
        rw [← F.mul_assoc S2 (ofNatK K 12), F.mul_comm S2 (ofNatK K 12),
            F.mul_assoc (ofNatK K 12) S2, ← F.mul_assoc (ofNatK K 2), this, F.mul_comm S2 x]
      have h20b : ofNatK K 2 * (x * (ofNatK K 10 * S2)) = ofNatK K 20 * (x * S2) := by
        have : ofNatK K 2 * ofNatK K 10 = ofNatK K 20 := by rw [← ofNatK_mul]
        rw [← F.mul_assoc x (ofNatK K 10), F.mul_comm x (ofNatK K 10),
            F.mul_assoc (ofNatK K 10) x, ← F.mul_assoc (ofNatK K 2), this]
      have h24b : ofNatK K 2 * (x * (ofNatK K 12 * x)) = ofNatK K 24 * sq x := by
        have : ofNatK K 2 * ofNatK K 12 = ofNatK K 24 := by rw [← ofNatK_mul]
        unfold sq; rw [← F.mul_assoc x (ofNatK K 12), F.mul_comm x (ofNatK K 12),
            F.mul_assoc (ofNatK K 12) x, ← F.mul_assoc (ofNatK K 2), this]
      have h44 : ofNatK K 24 * (x * S2) + ofNatK K 20 * (x * S2) = ofNatK K 44 * (x * S2) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h20, h24a, h20b, h24b, sub_sub_sub_eq, h44]
      simp only [F.sub_eq_add_neg]
      rw [F.add_assoc (ofNatK K 20 * sq S2), F.add_comm (ofNatK K 24 * sq x), ← F.add_assoc]
    rw [ht1, ht2, F.mul_comm (sq S2) (ofNatK K 9)]
    have h42 : ofNatK K 18 * sq x + ofNatK K 24 * sq x = ofNatK K 42 * sq x := by
      rw [← right_distrib, ← ofNatK_add]
    have h11 : ofNatK K 20 * sq S2 - ofNatK K 9 * sq S2 = ofNatK K 11 * sq S2 := by
      rw [← sub_mul]
      have : ofNatK K 20 = ofNatK K 11 + ofNatK K 9 := by rw [← ofNatK_add]
      rw [this, add_sub_cancel]
    simp only [F.sub_eq_add_neg]
    -- (18*x^2 + (20*S2^2 + -44*xS + 24*x^2)) + -9*S2^2 = 42*x^2 + -44*xS + 11*S2^2
    rw [F.add_comm (ofNatK K 20 * sq S2 + -(ofNatK K 44 * (x * S2))) (ofNatK K 24 * sq x),
        ← F.add_assoc (ofNatK K 18 * sq x) (ofNatK K 24 * sq x), h42]
    rw [F.add_assoc (ofNatK K 42 * sq x), F.add_comm (ofNatK K 20 * sq S2) (-(ofNatK K 44 * (x * S2))),
        F.add_assoc (-(ofNatK K 44 * (x * S2))), ← F.sub_eq_add_neg (ofNatK K 20 * sq S2), h11,
        ← F.add_assoc]
  have hR_simp : (ofNatK K 2 * x - S2) * (ofNatK K 18 * x - ofNatK K 11 * S2) +
      ofNatK K 2 * x * (ofNatK K 3 * x - ofNatK K 2 * S2) =
      ofNatK K 42 * sq x - ofNatK K 44 * (x * S2) + ofNatK K 11 * sq S2 := by
    rw [sub_mul, mul_sub, mul_sub, mul_sub]
    have h36 : (ofNatK K 2 * x) * (ofNatK K 18 * x) = ofNatK K 36 * sq x := by
      have : ofNatK K 2 * ofNatK K 18 = ofNatK K 36 := by rw [← ofNatK_mul]
      unfold sq; rw [mul4_comm, this]
    have h22 : (ofNatK K 2 * x) * (ofNatK K 11 * S2) = ofNatK K 22 * (x * S2) := by
      have : ofNatK K 2 * ofNatK K 11 = ofNatK K 22 := by rw [← ofNatK_mul]
      rw [mul4_comm, this]
    have h18 : S2 * (ofNatK K 18 * x) = ofNatK K 18 * (x * S2) := by
      rw [F.mul_comm S2 (ofNatK K 18 * x), F.mul_assoc]
    have h11 : S2 * (ofNatK K 11 * S2) = ofNatK K 11 * sq S2 := by
      unfold sq; rw [F.mul_comm S2 (ofNatK K 11 * S2), F.mul_assoc]
    have h6 : (ofNatK K 2 * x) * (ofNatK K 3 * x) = ofNatK K 6 * sq x := by
      have : ofNatK K 2 * ofNatK K 3 = ofNatK K 6 := by rw [← ofNatK_mul]
      unfold sq; rw [mul4_comm, this]
    have h4 : (ofNatK K 2 * x) * (ofNatK K 2 * S2) = ofNatK K 4 * (x * S2) := by
      have : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      rw [mul4_comm, this]
    have h40 : ofNatK K 22 * (x * S2) + ofNatK K 18 * (x * S2) = ofNatK K 40 * (x * S2) := by
      rw [← right_distrib, ← ofNatK_add]
    have h44 : ofNatK K 40 * (x * S2) + ofNatK K 4 * (x * S2) = ofNatK K 44 * (x * S2) := by
      rw [← right_distrib, ← ofNatK_add]
    have h42 : ofNatK K 36 * sq x + ofNatK K 6 * sq x = ofNatK K 42 * sq x := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h36, h22, h18, h11, h6, h4, sub_sub_sub_eq, h40]
    simp only [F.sub_eq_add_neg]
    -- ((36x^2 + 11S2^2) + -40xS) + (6x^2 + -4xS) = (42x^2 + -44xS) + 11S2^2
    rw [add4_comm (ofNatK K 36 * sq x + ofNatK K 11 * sq S2) (-(ofNatK K 40 * (x * S2))) (ofNatK K 6 * sq x) (-(ofNatK K 4 * (x * S2))),
        ← neg_add, h44]
    rw [F.add_assoc (ofNatK K 36 * sq x), F.add_comm (ofNatK K 11 * sq S2) (ofNatK K 6 * sq x),
        ← F.add_assoc (ofNatK K 36 * sq x) (ofNatK K 6 * sq x), h42,
        F.add_assoc (ofNatK K 42 * sq x), F.add_comm (ofNatK K 11 * sq S2) (-(ofNatK K 44 * (x * S2))),
        ← F.add_assoc]
  rw [hL_simp, ← hR_simp]
  have ht1_neg : (ofNatK K 2 * x - S2) * (ofNatK K 18 * x - ofNatK K 11 * S2) < 0 := by
    have ha : 0 < ofNatK K 2 * x - S2 := sub_pos.mpr hx_gt
    have hb : 0 < ofNatK K 11 * S2 - ofNatK K 18 * x := sub_pos.mpr hx_lt
    have hmul := mul_pos ha hb
    have hneg : -((ofNatK K 2 * x - S2) * (ofNatK K 18 * x - ofNatK K 11 * S2)) =
        (ofNatK K 2 * x - S2) * (ofNatK K 11 * S2 - ofNatK K 18 * x) := by
      rw [← mul_neg]; congr 1
      simp only [F.sub_eq_add_neg, neg_add, neg_neg, F.add_comm]
    have h0 : 0 < -((ofNatK K 2 * x - S2) * (ofNatK K 18 * x - ofNatK K 11 * S2)) := by
      rw [hneg]; exact hmul
    have h1 := add_lt_add_left h0 ((ofNatK K 2 * x - S2) * (ofNatK K 18 * x - ofNatK K 11 * S2))
    rw [add_zero, F.add_neg_cancel] at h1; exact h1
  have ht2_neg : ofNatK K 2 * x * (ofNatK K 3 * x - ofNatK K 2 * S2) < 0 := by
    have ha : 0 < ofNatK K 2 * x := lt_trans hS2 hx_gt
    have h3x_lt : ofNatK K 3 * x < ofNatK K 2 * S2 := by
      have h12 : ofNatK K 11 * S2 < ofNatK K 12 * S2 :=
        mul_lt_mul_of_pos_right (by
          change ofNatK K 11 < ofNatK K 11 + 1
          have h := add_lt_add_left (K := K) zero_lt_one (ofNatK K 11)
          rw [add_zero] at h; exact h) hS2
      have h18_12 := lt_trans hx_lt h12
      have h63 : ofNatK K 18 * x = ofNatK K 6 * (ofNatK K 3 * x) := by
        rw [← F.mul_assoc, ← ofNatK_mul]
      have h62 : ofNatK K 12 * S2 = ofNatK K 6 * (ofNatK K 2 * S2) := by
        rw [← F.mul_assoc, ← ofNatK_mul]
      rw [h63, h62] at h18_12
      by_cases hle : ofNatK K 2 * S2 ≤ ofNatK K 3 * x
      · exact False.elim (not_le_of_lt h18_12 (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 6)))
      · exact lt_of_not_le hle
    have hb : 0 < ofNatK K 2 * S2 - ofNatK K 3 * x := sub_pos.mpr h3x_lt
    have hmul := mul_pos ha hb
    have hneg : -(ofNatK K 2 * x * (ofNatK K 3 * x - ofNatK K 2 * S2)) =
        ofNatK K 2 * x * (ofNatK K 2 * S2 - ofNatK K 3 * x) := by
      rw [← mul_neg]; congr 1
      simp only [F.sub_eq_add_neg, neg_add, neg_neg, F.add_comm]
    have h0 : 0 < -(ofNatK K 2 * x * (ofNatK K 3 * x - ofNatK K 2 * S2)) := by
      rw [hneg]; exact hmul
    have h1 := add_lt_add_left h0 (ofNatK K 2 * x * (ofNatK K 3 * x - ofNatK K 2 * S2))
    rw [add_zero, F.add_neg_cancel] at h1; exact h1
  have hsum_neg := add_lt_add_of_lt_of_le ht1_neg (le_of_lt ht2_neg)
  rw [add_zero] at hsum_neg
  exact hsum_neg

-- Lemma 3: For n >= 9, if 2 * sumPow4 z > sq (normSq z), then Psi1 z i0 >= (2 - 4/n) * normSq z!
theorem Psi1_ge_of_S4_gt {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hS2 : 0 < normSq z) (hS4 : sq (normSq z) < ofNatK K 2 * sumPow4 z)
    (hmax : ∀ i, sq (z i) ≤ sq (z i0)) :
    (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * normSq z ≤ Psi1 z i0 := by
  let S2 := normSq z
  let thr := ofNatK K 2 * S2 / ofNatK K n
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (Nat.lt_of_lt_of_le (by decide) hn)
  have hthr_pos : 0 < thr := div_pos (mul_pos (ofNatK_pos (by decide)) hS2) hn_pos
  have hx_gt : S2 < ofNatK K 2 * sq (z i0) := by
    have hS4_le : sumPow4 z ≤ sq (z i0) * S2 := by
      unfold sumPow4 S2 normSq
      rw [← finSum_mul_left]
      apply finSum_le_finSum; intro i
      unfold pow4 sq
      exact mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (z i))
    have h1 : sq S2 < ofNatK K 2 * (sq (z i0) * S2) :=
      lt_of_lt_of_le hS4 (mul_le_mul_of_nonneg_left hS4_le (ofNatK_nonneg 2))
    rw [← F.mul_assoc] at h1
    by_cases hle : ofNatK K 2 * sq (z i0) ≤ S2
    · exact False.elim (not_le_of_lt h1 (mul_le_mul_of_nonneg_right hle (le_of_lt hS2)))
    · exact lt_of_not_le hle
  let inJ : Fin n → Bool := fun j =>
    if j = i0 then false else if sq (z i0 + z j) ≤ thr then (if thr ≤ sq (z i0 + z j) then false else true) else false
  have hinJ_iff : ∀ j : Fin n, inJ j = true ↔ (j ≠ i0 ∧ sq (z i0 + z j) < thr) := by
    intro j
    show (if j = i0 then false else if sq (z i0 + z j) ≤ thr then (if thr ≤ sq (z i0 + z j) then false else true) else false) = true ↔ _
    by_cases hj : j = i0
    · simp [hj]
    · simp only [ne_eq, hj, not_false_eq_true, true_and, ite_false]
      rw [F.lt_iff_le_not_le]
      by_cases h1 : sq (z i0 + z j) ≤ thr
      · simp only [h1, ite_true, true_and]
        by_cases h2 : thr ≤ sq (z i0 + z j) <;> simp [h2]
      · simp [h1]
  let k := countPred n inJ
  have htot_eq : finSum n (fun j => if j = i0 then (0 : K) else 1) = ofNatK K (n - 1) := by
    have hsp := finSum_split i0 (fun _ : Fin n => (1 : K))
    rw [finSum_const, mul_one] at hsp
    have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
      have : n = (n - 1) + 1 := by omega
      rw [this]; rfl
    rw [hn1, F.add_comm (1 : K)] at hsp
    exact (add_right_cancel hsp).symm
  have hk_le : k ≤ n - 1 := by
    have h1 : finSum n (fun j => if inJ j then (1 : K) else 0) ≤
        finSum n (fun j => if j = i0 then (0 : K) else 1) := by
      apply finSum_le_finSum; intro j
      by_cases hj : j = i0
      · have hjf : inJ j = false := by simp [inJ, hj]
        simp only [ite_eq_left hj, hjf, Bool.false_eq_true, ite_false]; exact F.le_refl 0
      · simp only [ite_eq_right hj]
        cases inJ j <;> simp [F.le_refl, le_of_lt zero_lt_one]
    rw [finSum_indicator, htot_eq] at h1
    exact ofNatK_le_iff.mp h1
  have hPsi1_eq : Psi1 z i0 =
      ofNatK K (n - 1 - k) * thr + finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) := by
    have hcount_notJ : finSum n (fun j => if j = i0 then (0 : K) else if inJ j then 0 else 1) =
        ofNatK K (n - 1 - k) := by
      have htot : finSum n (fun j => if j = i0 then (0 : K) else 1) =
          finSum n (fun j => if inJ j then (1 : K) else 0) +
          finSum n (fun j => if j = i0 then (0 : K) else if inJ j then 0 else 1) := by
        rw [← finSum_add]
        apply finSum_congr; intro j
        by_cases hj : j = i0
        · have hjf : inJ j = false := by simp [inJ, hj]
          simp only [ite_eq_left hj, hjf, Bool.false_eq_true, ite_false, add_zero]
        · simp only [ite_eq_right hj]
          cases inJ j <;> simp [F.zero_add, add_zero]
      rw [htot_eq, finSum_indicator] at htot
      have hn1k : ofNatK K (n - 1) = ofNatK K k + ofNatK K (n - 1 - k) := by
        rw [← ofNatK_add, Nat.add_sub_of_le hk_le]
      rw [hn1k] at htot
      exact (add_left_cancel htot).symm
    rw [← hcount_notJ, ← finSum_mul_right, ← finSum_add]
    unfold Psi1
    apply finSum_congr; intro j
    by_cases hj : j = i0
    · have hjf : inJ j = false := by simp [inJ, hj]
      simp only [ite_eq_left hj, hjf, Bool.false_eq_true, ite_false, zero_mul, add_zero]
    · simp only [ite_eq_right hj]
      by_cases hJ : inJ j = true
      · have hlt := ((hinJ_iff j).mp hJ).2
        simp only [hJ, ite_true, zero_mul, F.zero_add]
        unfold minK; exact ite_eq_left (le_of_lt hlt)
      · have hJf : inJ j = false := Bool.eq_false_iff.mpr hJ
        have hge : thr ≤ sq (z i0 + z j) := by
          by_cases hle : thr ≤ sq (z i0 + z j)
          · exact hle
          · exact False.elim (hJ ((hinJ_iff j).mpr ⟨hj, lt_of_not_le hle⟩))
        simp only [hJf, Bool.false_eq_true, ite_false, F.one_mul, add_zero]
        unfold minK
        by_cases heq : sq (z i0 + z j) ≤ thr
        · rw [ite_eq_left heq]; exact F.le_antisymm _ _ heq hge
        · exact ite_eq_right heq
  by_cases hgoal : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 ≤ Psi1 z i0
  · exact hgoal
  · exfalso
    have hlt_Psi1 : Psi1 z i0 < (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 := lt_of_not_le hgoal
    have htarget : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 = ofNatK K (n - 2) * thr := by
      have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      suffices h : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 * ofNatK K n =
          ofNatK K (n - 2) * thr * ofNatK K n by
        have h1 := congrArg (fun t => t / ofNatK K n) h
        rw [mul_div_cancel hn_ne, mul_div_cancel hn_ne] at h1; exact h1
      rw [F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K n), ← F.mul_assoc _ (ofNatK K n),
          sub_mul, div_mul_cancel hn_ne]
      rw [F.mul_assoc (ofNatK K (n - 2)), div_mul_cancel hn_ne, ← F.mul_assoc]
      congr 1
      have : ofNatK K (n - 2) * ofNatK K 2 + ofNatK K 4 = ofNatK K 2 * ofNatK K n := by
        rw [← ofNatK_mul, ← ofNatK_add, ← ofNatK_mul]; congr 1; omega
      rw [← this, add_sub_cancel]
    rw [hPsi1_eq, htarget] at hlt_Psi1
    have hk_ge2 : 2 ≤ k := by
      by_cases hk2 : 2 ≤ k
      · exact hk2
      · have hle1 : k ≤ 1 := by omega
        have hn2_le : n - 2 ≤ n - 1 - k := by omega
        have h1 : ofNatK K (n - 2) * thr ≤ ofNatK K (n - 1 - k) * thr :=
          mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK hn2_le) (le_of_lt hthr_pos)
        have h2 : 0 ≤ finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) :=
          finSum_nonneg (fun j => by
            cases inJ j
            · simp only [Bool.false_eq_true, ite_false]; exact F.le_refl 0
            · simp only [ite_true]; exact sq_nonneg _)
        have h3 := add_le_add h1 h2
        rw [add_zero] at h3
        exact False.elim (not_le_of_lt hlt_Psi1 h3)
    have hsumU_lt : finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) <
        ofNatK K (k - 1) * thr := by
      have hn2_eq : ofNatK K (n - 2) * thr =
          ofNatK K (n - 1 - k) * thr + ofNatK K (k - 1) * thr := by
        rw [← right_distrib, ← ofNatK_add]; congr 1; congr 1; omega
      rw [hn2_eq] at hlt_Psi1
      have hsub := add_lt_add_left hlt_Psi1 (-(ofNatK K (n - 1 - k) * thr))
      rw [← F.add_assoc, ← F.add_assoc, neg_add_cancel, F.zero_add, F.zero_add] at hsub
      exact hsub
    have h9_pos : (0 : K) < ofNatK K 9 := ofNatK_pos (by decide)
    have h9_ne : ofNatK K 9 ≠ 0 := ne_of_gt h9_pos
    have hthr_le9 : thr ≤ ofNatK K 2 * S2 / ofNatK K 9 := by
      apply (div_le_iff hn_pos).mpr
      rw [F.mul_comm _ (ofNatK K n), ← mul_div_assoc, F.mul_comm (ofNatK K n)]
      apply (le_div_iff h9_pos).mpr
      exact mul_le_mul_of_nonneg_left (ofNatK_le_ofNatK hn) (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2))
    have hsumU_lt9 : finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) <
        ofNatK K (k - 1) * (ofNatK K 2 * S2 / ofNatK K 9) :=
      lt_of_lt_of_le hsumU_lt (mul_le_mul_of_nonneg_left hthr_le9 (ofNatK_nonneg (k - 1)))
    -- Sub-lemma 3a: 18 * sq (z i0) < 11 * S2
    have hx_lt_11_18 : ofNatK K 18 * sq (z i0) < ofNatK K 11 * S2 := by
      let U1 := finSum n (fun j => if inJ j then z i0 + z j else 0)
      have hU1_sq : sq U1 ≤ ofNatK K k * finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) :=
        finSum_pred_cs inJ (fun j => z i0 + z j)
      have hkr_ge : sq (ofNatK K k * z i0 - U1) ≤ ofNatK K k * remSumSq z i0 := by
        have hcs := finSum_pred_cs inJ (fun j => -z j)
        have hsum_eq : finSum n (fun j => if inJ j then -z j else 0) = ofNatK K k * z i0 - U1 := by
          have h1 : finSum n (fun j => if inJ j then -z j else 0) =
              finSum n (fun j => if inJ j then z i0 else 0) - U1 := by
            unfold U1; rw [← finSum_sub]; apply finSum_congr; intro j
            cases inJ j
            · simp [sub_zero]
            · simp only [ite_true, F.sub_eq_add_neg, neg_add, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
          rw [h1]; congr 1
          rw [← finSum_indicator inJ, ← finSum_mul_right]
          apply finSum_congr; intro j; cases inJ j <;> simp [zero_mul, F.one_mul]
        have hsq_le : finSum n (fun j => if inJ j then sq (-z j) else 0) ≤ remSumSq z i0 := by
          unfold remSumSq; apply finSum_le_finSum; intro j
          by_cases hJ : inJ j = true
          · have hjne := ((hinJ_iff j).mp hJ).1
            simp only [hJ, ite_true, ite_eq_right hjne]; unfold sq; rw [neg_mul_neg]; exact F.le_refl _
          · have hJf : inJ j = false := Bool.eq_false_iff.mpr hJ
            simp only [hJf, Bool.false_eq_true, ite_false]
            by_cases hj : j = i0
            · simp only [ite_eq_left hj]; exact F.le_refl 0
            · simp only [ite_eq_right hj]; exact sq_nonneg (z j)
        rw [hsum_eq] at hcs
        exact F.le_trans _ _ _ hcs (mul_le_mul_of_nonneg_left hsq_le (ofNatK_nonneg k))
      have hy := F.le_trans _ _ _ (young_sub_half (ofNatK K k * z i0) U1)
        (mul_le_mul_of_nonneg_left hkr_ge (ofNatK_nonneg 2))
      have hk_pos : (0 : K) < ofNatK K k := ofNatK_pos (by omega)
      have hU1_lt : sq U1 < ofNatK K k * (ofNatK K (k - 1) * (ofNatK K 2 * S2 / ofNatK K 9)) :=
        lt_of_le_of_lt hU1_sq (mul_lt_mul_of_pos_left hsumU_lt9 hk_pos)
      have h1 : sq (ofNatK K k * z i0) - ofNatK K 2 * (ofNatK K k * (ofNatK K (k - 1) * (ofNatK K 2 * S2 / ofNatK K 9))) <
          ofNatK K 2 * (ofNatK K k * remSumSq z i0) := by
        have hlt_neg : -(ofNatK K 2 * (ofNatK K k * (ofNatK K (k - 1) * (ofNatK K 2 * S2 / ofNatK K 9)))) <
            -(ofNatK K 2 * sq U1) := by
          apply sub_pos.mp
          rw [F.sub_eq_add_neg, neg_neg, F.add_comm, ← F.sub_eq_add_neg]
          exact sub_pos.mpr (mul_lt_mul_of_pos_left hU1_lt (ofNatK_pos (by decide)))
        have hlt2 := add_lt_add_left hlt_neg (sq (ofNatK K k * z i0))
        rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at hlt2
        exact lt_of_lt_of_le hlt2 hy
      have hmul9 := mul_lt_mul_of_pos_right h1 h9_pos
      have hLHS9 : (sq (ofNatK K k * z i0) -
          ofNatK K 2 * (ofNatK K k * (ofNatK K (k - 1) * (ofNatK K 2 * S2 / ofNatK K 9)))) * ofNatK K 9 =
          ofNatK K k * (ofNatK K 9 * ofNatK K k * sq (z i0) - ofNatK K 4 * ofNatK K (k - 1) * S2) := by
        rw [sub_mul, mul_sub]
        congr 1
        · unfold sq
          rw [mul4_comm (ofNatK K k) (z i0) (ofNatK K k) (z i0),
              F.mul_comm _ (ofNatK K 9), ← F.mul_assoc (ofNatK K 9),
              ← F.mul_assoc (ofNatK K 9), F.mul_comm (ofNatK K 9) (ofNatK K k),
              F.mul_assoc (ofNatK K k), F.mul_assoc (ofNatK K k)]
          congr 1; rw [F.mul_comm (ofNatK K k) (ofNatK K 9), ← F.mul_assoc]
        · have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
          rw [F.mul_assoc (ofNatK K 2), F.mul_assoc (ofNatK K k), F.mul_assoc (ofNatK K (k - 1)),
              div_mul_cancel h9_ne]
          rw [F.mul_comm (ofNatK K 2) (ofNatK K k * _), F.mul_assoc (ofNatK K k)]
          congr 1
          rw [F.mul_comm (ofNatK K (k - 1)), F.mul_assoc (ofNatK K 2 * S2),
              F.mul_comm (ofNatK K (k - 1)) (ofNatK K 2), ← F.mul_assoc (ofNatK K 2 * S2),
              F.mul_comm (ofNatK K 2) S2, F.mul_assoc S2 (ofNatK K 2), h4,
              F.mul_comm S2 (ofNatK K 4), F.mul_assoc (ofNatK K 4),
              F.mul_comm S2 (ofNatK K (k - 1)), ← F.mul_assoc (ofNatK K 4)]
      have hRHS9 : ofNatK K 2 * (ofNatK K k * remSumSq z i0) * ofNatK K 9 =
          ofNatK K k * (ofNatK K 18 * (S2 - sq (z i0))) := by
        rw [remSumSq_eq]
        have h18 : ofNatK K 9 * ofNatK K 2 = ofNatK K 18 := by rw [← ofNatK_mul]
        rw [F.mul_comm (ofNatK K 2) (ofNatK K k * _), F.mul_assoc (ofNatK K k),
            F.mul_assoc (ofNatK K k)]
        congr 1
        rw [F.mul_assoc, F.mul_comm (ofNatK K 2) (ofNatK K 9), h18, F.mul_comm _ (ofNatK K 18)]
      rw [hLHS9, hRHS9] at hmul9
      have hcancel : ofNatK K 9 * ofNatK K k * sq (z i0) - ofNatK K 4 * ofNatK K (k - 1) * S2 <
          ofNatK K 18 * (S2 - sq (z i0)) := by
        by_cases hle : ofNatK K 18 * (S2 - sq (z i0)) ≤
            ofNatK K 9 * ofNatK K k * sq (z i0) - ofNatK K 4 * ofNatK K (k - 1) * S2
        · exact False.elim (not_le_of_lt hmul9 (mul_le_mul_of_nonneg_left hle (le_of_lt hk_pos)))
        · exact lt_of_not_le hle
      have hmono : ofNatK K 18 * sq (z i0) - ofNatK K 4 * S2 ≤
          ofNatK K 9 * ofNatK K k * sq (z i0) - ofNatK K 4 * ofNatK K (k - 1) * S2 := by
        apply sub_nonneg.mp
        have hk_eq : ofNatK K k = ofNatK K (k - 2) + ofNatK K 2 := by
          rw [← ofNatK_add]; congr 1; omega
        have hk1_eq : ofNatK K (k - 1) = ofNatK K (k - 2) + 1 := by
          have : k - 1 = (k - 2) + 1 := by omega
          rw [this]; rfl
        have h92 : ofNatK K 9 * ofNatK K 2 = ofNatK K 18 := by rw [← ofNatK_mul]
        have hdiff : (ofNatK K 9 * ofNatK K k * sq (z i0) - ofNatK K 4 * ofNatK K (k - 1) * S2) -
            (ofNatK K 18 * sq (z i0) - ofNatK K 4 * S2) =
            ofNatK K (k - 2) * (ofNatK K 9 * sq (z i0) - ofNatK K 4 * S2) := by
          rw [hk_eq, hk1_eq, F.left_distrib (ofNatK K 9), F.left_distrib (ofNatK K 4),
              h92, mul_one, right_distrib, right_distrib, mul_sub]
          have ha : ofNatK K 9 * ofNatK K (k - 2) * sq (z i0) = ofNatK K (k - 2) * (ofNatK K 9 * sq (z i0)) := by
            rw [F.mul_comm (ofNatK K 9) (ofNatK K (k - 2)), F.mul_assoc]
          have hb : ofNatK K 4 * ofNatK K (k - 2) * S2 = ofNatK K (k - 2) * (ofNatK K 4 * S2) := by
            rw [F.mul_comm (ofNatK K 4) (ofNatK K (k - 2)), F.mul_assoc]
          rw [ha, hb]
          let X := ofNatK K (k - 2) * (ofNatK K 9 * sq (z i0))
          let Y := ofNatK K 18 * sq (z i0)
          let Z := ofNatK K (k - 2) * (ofNatK K 4 * S2)
          let W := ofNatK K 4 * S2
          change (X + Y - (Z + W)) - (Y - W) = X - Z
          simp only [F.sub_eq_add_neg, neg_add, neg_neg]
          rw [F.add_assoc X Y, F.add_assoc X,
              add4_comm Y (-Z + -W) (-Y) W, F.add_neg_cancel, F.zero_add,
              F.add_assoc (-Z) (-W) W, neg_add_cancel, add_zero]
        rw [hdiff]
        apply F.mul_nonneg _ _ (ofNatK_nonneg (k - 2))
        apply sub_nonneg.mpr
        have h48 : ofNatK K 4 * S2 ≤ ofNatK K 8 * sq (z i0) := by
          have h42 : ofNatK K 4 * ofNatK K 2 = ofNatK K 8 := by rw [← ofNatK_mul]
          have hle := mul_le_mul_of_nonneg_left (le_of_lt hx_gt) (ofNatK_nonneg 4)
          rw [← F.mul_assoc, h42] at hle; exact hle
        exact F.le_trans _ _ _ h48 (mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide)) (sq_nonneg _))
      have hfin := lt_of_le_of_lt hmono hcancel
      rw [mul_sub] at hfin
      have hadd := add_lt_add_right hfin (ofNatK K 18 * sq (z i0) + ofNatK K 4 * S2)
      have hL : ofNatK K 18 * sq (z i0) - ofNatK K 4 * S2 + (ofNatK K 18 * sq (z i0) + ofNatK K 4 * S2) =
          ofNatK K 2 * (ofNatK K 18 * sq (z i0)) := by
        rw [F.add_comm (ofNatK K 18 * sq (z i0)) (ofNatK K 4 * S2), ← F.add_assoc, sub_add_cancel]
        simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
      have hR : ofNatK K 18 * S2 - ofNatK K 18 * sq (z i0) + (ofNatK K 18 * sq (z i0) + ofNatK K 4 * S2) =
          ofNatK K 2 * (ofNatK K 11 * S2) := by
        rw [← F.add_assoc, sub_add_cancel, ← right_distrib, ← ofNatK_add]
        have : ofNatK K 2 * (ofNatK K 11 * S2) = ofNatK K 22 * S2 := by
          rw [← F.mul_assoc, ← ofNatK_mul]
        rw [this]
      rw [hL, hR] at hadd
      by_cases hle : ofNatK K 11 * S2 ≤ ofNatK K 18 * sq (z i0)
      · exact False.elim (not_le_of_lt hadd (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 2)))
      · exact lt_of_not_le hle
    -- Sub-lemma 3b: Pick j1 in J maximizing sq (z j) on J, get sum_{j in J'} sq (z j) >= (3*x - S2)/9!
    have hk_pos_nat : 0 < countPred n inJ := by omega
    obtain ⟨j1, hj1J, hj1max⟩ := exists_argmax_on_pred hk_pos_nat (fun j => sq (z j))
    let inJ' : Fin n → Bool := fun j => if j = j1 then false else inJ j
    have hcountJ' : countPred n inJ' = k - 1 := by
      have h1 : finSum n (fun j => if inJ j then (1 : K) else 0) =
          1 + finSum n (fun j => if inJ' j then (1 : K) else 0) := by
        have hsp := finSum_split j1 (fun j => if inJ j then (1 : K) else 0)
        rw [ite_eq_left hj1J] at hsp
        rw [hsp]; congr 1
        apply finSum_congr; intro j
        by_cases hj : j = j1 <;> simp [inJ', hj]
      rw [finSum_indicator, finSum_indicator] at h1
      have hk_eq : ofNatK K k = 1 + ofNatK K (k - 1) := by
        have : k = (k - 1) + 1 := by omega
        rw [this]; change ofNatK K (k - 1) + 1 = 1 + ofNatK K (k - 1); exact F.add_comm _ _
      rw [hk_eq] at h1
      exact (ofNatK_inj (add_left_cancel h1)).symm
    have hsumJ'_ge : (ofNatK K 3 * sq (z i0) - S2) / ofNatK K 9 ≤
        finSum n (fun j => if inJ' j then sq (z j) else 0) := by
      let U' := finSum n (fun j => if inJ' j then z i0 + z j else 0)
      have hU'_sq : sq U' ≤ ofNatK K (k - 1) * finSum n (fun j => if inJ' j then sq (z i0 + z j) else 0) := by
        rw [← hcountJ']; exact finSum_pred_cs inJ' (fun j => z i0 + z j)
      have hU'_le_J : finSum n (fun j => if inJ' j then sq (z i0 + z j) else 0) ≤
          finSum n (fun j => if inJ j then sq (z i0 + z j) else 0) := by
        apply finSum_le_finSum; intro j
        by_cases hj : j = j1
        · simp only [inJ', ite_eq_left hj, Bool.false_eq_true, ite_false]
          cases inJ j
          · exact F.le_refl 0
          · exact sq_nonneg _
        · simp [inJ', hj, F.le_refl]
      have hU'_le9 : sq U' ≤ sq (ofNatK K (k - 1)) * (ofNatK K 2 * S2 / ofNatK K 9) := by
        have h1 := F.le_trans _ _ _ hU'_sq (mul_le_mul_of_nonneg_left (F.le_trans _ _ _ hU'_le_J (le_of_lt hsumU_lt9)) (ofNatK_nonneg (k - 1)))
        unfold sq; rw [F.mul_assoc]; exact h1
      have hcsJ' : sq (ofNatK K (k - 1) * z i0 - U') ≤
          ofNatK K (k - 1) * finSum n (fun j => if inJ' j then sq (z j) else 0) := by
        have hcs := finSum_pred_cs inJ' (fun j => -z j)
        rw [hcountJ'] at hcs
        have hsum_eq : finSum n (fun j => if inJ' j then -z j else 0) = ofNatK K (k - 1) * z i0 - U' := by
          have h1 : finSum n (fun j => if inJ' j then -z j else 0) =
              finSum n (fun j => if inJ' j then z i0 else 0) - U' := by
            unfold U'; rw [← finSum_sub]; apply finSum_congr; intro j
            cases inJ' j
            · simp [sub_zero]
            · simp only [ite_true, F.sub_eq_add_neg, neg_add, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
          rw [h1]; congr 1
          rw [← hcountJ', ← finSum_indicator inJ', ← finSum_mul_right]
          apply finSum_congr; intro j; cases inJ' j <;> simp [zero_mul, F.one_mul]
        have hsq_eq : finSum n (fun j => if inJ' j then sq (-z j) else 0) =
            finSum n (fun j => if inJ' j then sq (z j) else 0) := by
          apply finSum_congr; intro j
          cases inJ' j <;> simp [sq, neg_mul_neg]
        rw [hsum_eq, hsq_eq] at hcs; exact hcs
      have hy := F.le_trans _ _ _ (young_sub_twothirds (ofNatK K (k - 1) * z i0) U')
        (mul_le_mul_of_nonneg_left hcsJ' (ofNatK_nonneg 6))
      have hsub1 : ofNatK K 2 * sq (ofNatK K (k - 1) * z i0) -
          ofNatK K 3 * (sq (ofNatK K (k - 1)) * (ofNatK K 2 * S2 / ofNatK K 9)) ≤
          ofNatK K 6 * (ofNatK K (k - 1) * finSum n (fun j => if inJ' j then sq (z j) else 0)) := by
        have hle1 := mul_le_mul_of_nonneg_left hU'_le9 (ofNatK_nonneg 3)
        have hle2 := F.add_le_add_left _ _ (ofNatK K 2 * sq (ofNatK K (k - 1) * z i0)) (neg_le_neg hle1)
        rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at hle2
        exact F.le_trans _ _ _ hle2 hy
      have hk1_pos : (0 : K) < ofNatK K (k - 1) := ofNatK_pos (by omega)
      have hmul9 := mul_le_mul_of_nonneg_right hsub1 (le_of_lt h9_pos)
      have hL9 : (ofNatK K 2 * sq (ofNatK K (k - 1) * z i0) -
          ofNatK K 3 * (sq (ofNatK K (k - 1)) * (ofNatK K 2 * S2 / ofNatK K 9))) * ofNatK K 9 =
          ofNatK K 6 * ofNatK K (k - 1) * (ofNatK K (k - 1) * (ofNatK K 3 * sq (z i0) - S2)) := by
        rw [sub_mul, mul_sub, mul_sub]
        congr 1
        · unfold sq
          have h18 : ofNatK K 2 * ofNatK K 9 = ofNatK K 18 := by rw [← ofNatK_mul]
          have h63 : ofNatK K 6 * ofNatK K 3 = ofNatK K 18 := by rw [← ofNatK_mul]
          have h1 : ofNatK K 2 * ((ofNatK K (k - 1) * z i0) * (ofNatK K (k - 1) * z i0)) * ofNatK K 9 =
              ofNatK K 18 * ((ofNatK K (k - 1) * ofNatK K (k - 1)) * (z i0 * z i0)) := by
            rw [F.mul_comm (ofNatK K 2 * _) (ofNatK K 9), ← F.mul_assoc (ofNatK K 9),
                F.mul_comm (ofNatK K 9) (ofNatK K 2), h18, mul4_comm]
          have h2 : ofNatK K 6 * ofNatK K (k - 1) * (ofNatK K (k - 1) * (ofNatK K 3 * (z i0 * z i0))) =
              ofNatK K 18 * ((ofNatK K (k - 1) * ofNatK K (k - 1)) * (z i0 * z i0)) := by
            rw [← h63, F.mul_assoc (ofNatK K 6), F.mul_assoc (ofNatK K 6)]
            congr 1
            rw [F.mul_comm (ofNatK K 3) (z i0 * z i0), ← F.mul_assoc (ofNatK K (k - 1)),
                ← F.mul_assoc (ofNatK K (k - 1) * ofNatK K (k - 1)), F.mul_comm _ (ofNatK K 3)]
          rw [h1, h2]
        · have h6 : ofNatK K 3 * ofNatK K 2 = ofNatK K 6 := by rw [← ofNatK_mul]
          rw [F.mul_assoc (ofNatK K 3), F.mul_assoc (sq (ofNatK K (k - 1))), div_mul_cancel h9_ne]
          unfold sq
          rw [F.mul_comm (ofNatK K (k - 1) * ofNatK K (k - 1)) (ofNatK K 2 * S2),
              ← F.mul_assoc (ofNatK K 3), ← F.mul_assoc (ofNatK K 3), h6]
          rw [F.mul_assoc (ofNatK K 6), F.mul_comm S2 (ofNatK K (k - 1) * ofNatK K (k - 1)),
              ← F.mul_assoc (ofNatK K 6), ← F.mul_assoc (ofNatK K 6),
              F.mul_assoc (ofNatK K 6 * ofNatK K (k - 1))]
      have hR9 : ofNatK K 6 * (ofNatK K (k - 1) * finSum n (fun j => if inJ' j then sq (z j) else 0)) * ofNatK K 9 =
          ofNatK K 6 * ofNatK K (k - 1) * (finSum n (fun j => if inJ' j then sq (z j) else 0) * ofNatK K 9) := by
        rw [← F.mul_assoc (ofNatK K 6), F.mul_assoc (ofNatK K 6 * ofNatK K (k - 1))]
      rw [hL9, hR9] at hmul9
      have h6k1_pos : (0 : K) < ofNatK K 6 * ofNatK K (k - 1) := mul_pos (ofNatK_pos (by decide)) hk1_pos
      have hcancel : ofNatK K (k - 1) * (ofNatK K 3 * sq (z i0) - S2) ≤
          finSum n (fun j => if inJ' j then sq (z j) else 0) * ofNatK K 9 := by
        by_cases hle : ofNatK K (k - 1) * (ofNatK K 3 * sq (z i0) - S2) ≤
            finSum n (fun j => if inJ' j then sq (z j) else 0) * ofNatK K 9
        · exact hle
        · exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_left (lt_of_not_le hle) h6k1_pos) hmul9)
      have h3x_nn : 0 ≤ ofNatK K 3 * sq (z i0) - S2 := by
        apply sub_nonneg.mpr
        exact F.le_trans _ _ _ (le_of_lt hx_gt) (mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide)) (sq_nonneg _))
      have h1_le_k1 : (1 : K) ≤ ofNatK K (k - 1) := by
        have h : ofNatK K 1 ≤ ofNatK K (k - 1) := ofNatK_le_ofNatK (by omega)
        simp only [ofNatK, F.zero_add] at h; exact h
      have hstep : ofNatK K 3 * sq (z i0) - S2 ≤
          finSum n (fun j => if inJ' j then sq (z j) else 0) * ofNatK K 9 := by
        have hle := mul_le_mul_of_nonneg_right h1_le_k1 h3x_nn
        rw [F.one_mul] at hle
        exact F.le_trans _ _ _ hle hcancel
      exact (div_le_iff h9_pos).mpr hstep
    let t0sq := (ofNatK K 3 * sq (z i0) - S2) / ofNatK K 9
    have hj_bound : ∀ j : Fin n, j ≠ i0 → sq (z j) ≤ remSumSq z i0 - t0sq := by
      intro j hjne
      have hsumJ'_le_sub : ∀ v : Fin n, v ≠ i0 → inJ' v = false →
          sq (z v) + finSum n (fun u => if inJ' u then sq (z u) else 0) ≤ remSumSq z i0 := by
        intro v hvne hvF
        have hsp := finSum_split v (fun u => if u = i0 then (0 : K) else sq (z u))
        rw [ite_eq_right hvne] at hsp
        change remSumSq z i0 = sq (z v) + finSum n (fun u => if u = v then 0 else if u = i0 then 0 else sq (z u)) at hsp
        rw [hsp]
        apply F.add_le_add_left
        apply finSum_le_finSum; intro u
        by_cases huv : u = v
        · subst huv; simp [hvF, F.le_refl]
        · simp only [ite_eq_right huv]
          by_cases huJ' : inJ' u = true
          · have huJ : inJ u = true := by
              by_cases hu1 : u = j1
              · simp [inJ', hu1] at huJ'
              · simp [inJ', hu1] at huJ'; exact huJ'
            have hune := ((hinJ_iff u).mp huJ).1
            simp [huJ', hune, F.le_refl]
          · have huF : inJ' u = false := Bool.eq_false_iff.mpr huJ'
            simp only [huF, Bool.false_eq_true, ite_false]
            by_cases hui0 : u = i0
            · simp [hui0, F.le_refl]
            · simp only [ite_eq_right hui0]; exact sq_nonneg (z u)
      by_cases hjJ : inJ j = true
      · have hjle1 : sq (z j) ≤ sq (z j1) := hj1max j hjJ
        have hj1ne := ((hinJ_iff j1).mp hj1J).1
        have hj1F : inJ' j1 = false := by simp [inJ']
        have h1 := hsumJ'_le_sub j1 hj1ne hj1F
        have h2 : sq (z j1) + t0sq ≤ remSumSq z i0 :=
          F.le_trans _ _ _ (F.add_le_add_left _ _ (sq (z j1)) hsumJ'_ge) h1
        have h3 := add_le_add_right h2 (-t0sq)
        rw [← F.sub_eq_add_neg, add_sub_cancel, ← F.sub_eq_add_neg] at h3
        exact F.le_trans _ _ _ hjle1 h3
      · have hjF : inJ' j = false := by
          have hjJf : inJ j = false := Bool.eq_false_iff.mpr hjJ
          by_cases hjj1 : j = j1 <;> simp [inJ', hjj1, hjJf]
        have h1 := hsumJ'_le_sub j hjne hjF
        have h2 : sq (z j) + t0sq ≤ remSumSq z i0 :=
          F.le_trans _ _ _ (F.add_le_add_left _ _ (sq (z j)) hsumJ'_ge) h1
        have h3 := add_le_add_right h2 (-t0sq)
        rw [← F.sub_eq_add_neg, add_sub_cancel, ← F.sub_eq_add_neg] at h3
        exact h3
    have hT4_le : remSumPow4 z i0 ≤ (remSumSq z i0 - t0sq) * remSumSq z i0 := by
      unfold remSumPow4 remSumSq
      rw [← finSum_mul_left]
      apply finSum_le_finSum; intro j
      by_cases hj : j = i0
      · simp [hj, mul_zero, F.le_refl]
      · simp only [ite_eq_right hj]
        unfold pow4 sq
        exact mul_le_mul_of_nonneg_right (hj_bound j hj) (sq_nonneg (z j))
    have hS4_le : sumPow4 z ≤ sq (sq (z i0)) + (S2 - sq (z i0) - t0sq) * (S2 - sq (z i0)) := by
      have hsp := remSumPow4_eq z i0
      have hsum : sumPow4 z = pow4 (z i0) + remSumPow4 z i0 := by
        rw [hsp, F.add_comm, sub_add_cancel]
      rw [hsum, ← remSumSq_eq z i0]
      exact F.add_le_add_left _ _ _ hT4_le
    have hcontra := quad_contra_3c hS2 hx_gt hx_lt_11_18
    exact not_le_of_lt (lt_of_lt_of_le hS4 (mul_le_mul_of_nonneg_left hS4_le (ofNatK_nonneg 2))) (le_of_lt hcontra)

-- =========================================================================
-- Section 5d: Lemma 5 (Complement Case n * U_tilde < 4 * S2_2 * S2)
-- =========================================================================

theorem two_mul_eq_add (a : K) : ofNatK K 2 * a = a + a := by
  simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]

theorem sub_eq_of_eq_add {a b c : K} (h : a = c + b) : a - b = c := by
  rw [h, add_sub_cancel]

theorem div_mul_div {a b c d : K} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a / b) * (c / d) = (a * c) / (b * d) := by
  have hbd : b * d ≠ 0 := by
    intro h0
    have := congrArg (fun t => t * F.inv d) h0
    rw [zero_mul, F.mul_assoc, F.mul_inv_cancel d hd, mul_one] at this
    exact hb this
  suffices h : (a / b) * (c / d) * (b * d) = (a * c) / (b * d) * (b * d) by
    have h1 := congrArg (fun t => t / (b * d)) h
    rw [mul_div_cancel hbd, mul_div_cancel hbd] at h1; exact h1
  rw [div_mul_cancel hbd, mul4_comm (a / b) (c / d) b d, div_mul_cancel hb, div_mul_cancel hd]

theorem add_lt_add {a b c d : K} (h1 : a < b) (h2 : c < d) : a + c < b + d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_pos {a b : K} (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by
  have h := add_lt_add ha hb; rw [F.zero_add] at h; exact h

theorem ofNatK_lt_ofNatK {a b : Nat} (h : a < b) : ofNatK K a < ofNatK K b := by
  have h1 : b = a + (b - a) := by omega
  rw [h1, ofNatK_add]
  have hpos : (0 : K) < ofNatK K (b - a) := ofNatK_pos (by omega)
  have h2 := add_lt_add_left hpos (ofNatK K a)
  rw [add_zero] at h2; exact h2

theorem le_of_not_lt {a b : K} (h : ¬b < a) : a ≤ b := by
  cases F.le_total a b with
  | inl hle => exact hle
  | inr hle =>
    by_cases hba : a ≤ b
    · exact hba
    · exact False.elim (h ((F.lt_iff_le_not_le b a).mpr ⟨hle, hba⟩))

theorem neg_div {a b : K} : (-a) / b = -(a / b) := by
  simp only [F.div_eq_mul_inv, neg_mul]

theorem pairSum_sub {n : Nat} (f g : Fin n → Fin n → K) :
    pairSum n (fun u v => f u v - g u v) = pairSum n f - pairSum n g := by
  unfold pairSum
  rw [← finSum_sub]
  apply finSum_congr; intro u
  rw [← finSum_sub]
  apply finSum_congr; intro v
  by_cases h : u.val < v.val
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, sub_zero]

theorem pairSum_le_pairSum {n : Nat} {f g : Fin n → Fin n → K}
    (h : ∀ u v : Fin n, u.val < v.val → f u v ≤ g u v) :
    pairSum n f ≤ pairSum n g := by
  unfold pairSum
  apply finSum_le_finSum; intro u
  apply finSum_le_finSum; intro v
  by_cases huv : u.val < v.val
  · simp only [ite_eq_left huv]; exact h u v huv
  · simp only [ite_eq_right huv]; exact F.le_refl 0

theorem pairSum_mul_left {n : Nat} (c : K) (f : Fin n → Fin n → K) :
    pairSum n (fun u v => c * f u v) = c * pairSum n f := by
  unfold pairSum
  rw [← finSum_mul_left]
  apply finSum_congr; intro u
  rw [← finSum_mul_left]
  apply finSum_congr; intro v
  by_cases h : u.val < v.val
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, mul_zero]

-- Helper 5d.1: From n * U_tilde < 4 * S2_2 * S2 and n >= 9, we get n * r < 4 * S2.
theorem nr_lt_four_S2 {n : Nat} (hn : 9 ≤ n) (r S2 : K) (hS2 : 0 < S2)
    (hU_lt : ofNatK K n * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2) <
      ofNatK K 4 * (ofNatK K (n - 4) * r + S2) * S2) :
    ofNatK K n * r < ofNatK K 4 * S2 := by
  by_cases hle : ofNatK K 4 * S2 ≤ ofNatK K n * r
  · exfalso
    have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
    let c := ofNatK K n * r
    let d := c - ofNatK K 4 * S2
    have hd_nn : 0 ≤ d := sub_nonneg.mpr hle
    have hc_eq : c = d + ofNatK K 4 * S2 := by
      unfold d; rw [sub_add_cancel]
    have hmul_n := mul_lt_mul_of_pos_left hU_lt hn_pos
    -- LHS * n = (n - 6) * c^2 + 2 * n * c * S2
    have hL : ofNatK K n * (ofNatK K n * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2)) =
        ofNatK K (n - 6) * sq c + ofNatK K 2 * ofNatK K n * c * S2 := by
      rw [F.left_distrib, F.left_distrib]
      congr 1
      · unfold sq c
        rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (ofNatK K n * ofNatK K n) (ofNatK K (n - 6)),
            F.mul_assoc (ofNatK K (n - 6)), mul4_comm (ofNatK K n) r (ofNatK K n) r]
      · unfold c
        rw [← F.mul_assoc (ofNatK K n) (ofNatK K n), ← F.mul_assoc (ofNatK K n * ofNatK K n)]
        congr 1
        rw [mul4_comm (ofNatK K n) (ofNatK K n) (ofNatK K 2) r,
            F.mul_comm (ofNatK K n) (ofNatK K 2)]
    -- RHS * n = 4 * (n - 4) * c * S2 + 4 * n * S2^2
    have hR : ofNatK K n * (ofNatK K 4 * (ofNatK K (n - 4) * r + S2) * S2) =
        ofNatK K 4 * ofNatK K (n - 4) * c * S2 + ofNatK K 4 * ofNatK K n * sq S2 := by
      rw [F.left_distrib (ofNatK K 4), right_distrib, F.left_distrib (ofNatK K n)]
      congr 1
      · unfold c
        rw [← F.mul_assoc (ofNatK K n), F.mul_comm (ofNatK K n) (ofNatK K 4 * (ofNatK K (n - 4) * r))]
        congr 1
        rw [F.mul_assoc (ofNatK K 4), ← F.mul_assoc (ofNatK K 4 * ofNatK K (n - 4))]
        rw [F.mul_assoc (ofNatK K 4), F.mul_assoc (ofNatK K 4)]
        congr 1
        rw [F.mul_assoc (ofNatK K (n - 4)), F.mul_comm r (ofNatK K n), ← F.mul_assoc]
      · unfold sq
        rw [← F.mul_assoc (ofNatK K n), ← F.mul_assoc (ofNatK K n),
            F.mul_comm (ofNatK K n) (ofNatK K 4), F.mul_assoc (ofNatK K 4 * ofNatK K n)]
    rw [hL, hR] at hmul_n
    -- Show LHS >= RHS by rewriting c = d + 4*S2:
    have hdiff_eq : (ofNatK K (n - 6) * sq c + ofNatK K 2 * ofNatK K n * c * S2) -
        (ofNatK K 4 * ofNatK K (n - 4) * c * S2 + ofNatK K 4 * ofNatK K n * sq S2) =
        ofNatK K (n - 6) * sq d + ofNatK K (6 * n - 32) * d * S2 + ofNatK K (4 * (n - 8)) * sq S2 := by
      rw [hc_eq, sq_add]
      have h4S : sq (ofNatK K 4 * S2) = ofNatK K 16 * sq S2 := by
        unfold sq; have h16 : ofNatK K 4 * ofNatK K 4 = ofNatK K 16 := by rw [← ofNatK_mul]
        rw [mul4_comm, h16]
      have h2d4 : ofNatK K 2 * (d * (ofNatK K 4 * S2)) = ofNatK K 8 * d * S2 := by
        have h8 : ofNatK K 2 * ofNatK K 4 = ofNatK K 8 := by rw [← ofNatK_mul]
        rw [F.mul_comm d (ofNatK K 4 * S2), ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2),
            h8, F.mul_assoc (ofNatK K 8), F.mul_comm S2 d, ← F.mul_assoc (ofNatK K 8)]
      rw [h4S, h2d4, F.left_distrib (ofNatK K (n - 6)), F.left_distrib (ofNatK K (n - 6)),
          F.left_distrib (ofNatK K 2 * ofNatK K n), right_distrib,
          F.left_distrib (ofNatK K 4 * ofNatK K (n - 4)), right_distrib]
      have hA1 : ofNatK K (n - 6) * (ofNatK K 8 * d * S2) = ofNatK K (8 * (n - 6)) * d * S2 := by
        rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (ofNatK K (n - 6)) (ofNatK K 8), ← ofNatK_mul]
      have hA2 : ofNatK K (n - 6) * (ofNatK K 16 * sq S2) = ofNatK K (16 * (n - 6)) * sq S2 := by
        rw [← F.mul_assoc, F.mul_comm (ofNatK K (n - 6)) (ofNatK K 16), ← ofNatK_mul]
      have hB1 : ofNatK K 2 * ofNatK K n * d * S2 = ofNatK K (2 * n) * d * S2 := by
        rw [← ofNatK_mul]
      have hB2 : ofNatK K 2 * ofNatK K n * (ofNatK K 4 * S2) * S2 = ofNatK K (8 * n) * sq S2 := by
        unfold sq
        rw [← ofNatK_mul, F.mul_assoc (ofNatK K (2 * n)),
            F.mul_comm (ofNatK K 4 * S2) S2, ← F.mul_assoc (ofNatK K (2 * n)),
            mul4_comm (ofNatK K (2 * n)) S2 (ofNatK K 4) S2, ← ofNatK_mul]
        congr 1; congr 1; omega
      have hC1 : ofNatK K 4 * ofNatK K (n - 4) * d * S2 = ofNatK K (4 * (n - 4)) * d * S2 := by
        rw [← ofNatK_mul]
      have hC2 : ofNatK K 4 * ofNatK K (n - 4) * (ofNatK K 4 * S2) * S2 = ofNatK K (16 * (n - 4)) * sq S2 := by
        unfold sq
        rw [← ofNatK_mul, F.mul_assoc (ofNatK K (4 * (n - 4))),
            F.mul_comm (ofNatK K 4 * S2) S2, ← F.mul_assoc (ofNatK K (4 * (n - 4))),
            mul4_comm (ofNatK K (4 * (n - 4))) S2 (ofNatK K 4) S2, ← ofNatK_mul]
        congr 1; congr 1; omega
      have hD2 : ofNatK K 4 * ofNatK K n * sq S2 = ofNatK K (4 * n) * sq S2 := by
        rw [← ofNatK_mul]
      rw [hA1, hA2, hB1, hB2, hC1, hC2, hD2]
      have hcoeff_d : ofNatK K (8 * (n - 6)) + ofNatK K (2 * n) =
          ofNatK K (6 * n - 32) + ofNatK K (4 * (n - 4)) := by
        rw [← ofNatK_add, ← ofNatK_add]; congr 1; omega
      have hcoeff_S : ofNatK K (16 * (n - 6)) + ofNatK K (8 * n) =
          ofNatK K (4 * (n - 8)) + (ofNatK K (16 * (n - 4)) + ofNatK K (4 * n)) := by
        rw [← ofNatK_add, ← ofNatK_add, ← ofNatK_add]; congr 1; omega
      have hd_eq : ofNatK K (8 * (n - 6)) * d * S2 + ofNatK K (2 * n) * d * S2 =
          ofNatK K (6 * n - 32) * d * S2 + ofNatK K (4 * (n - 4)) * d * S2 := by
        rw [← right_distrib, ← right_distrib, ← right_distrib, ← right_distrib, hcoeff_d]
      have hS_eq : ofNatK K (16 * (n - 6)) * sq S2 + ofNatK K (8 * n) * sq S2 =
          ofNatK K (4 * (n - 8)) * sq S2 + (ofNatK K (16 * (n - 4)) * sq S2 + ofNatK K (4 * n) * sq S2) := by
        rw [← right_distrib, ← right_distrib, ← right_distrib, hcoeff_S]
      apply sub_eq_of_eq_add
      have hLHS_grp : (ofNatK K (n - 6) * sq d + ofNatK K (16 * (n - 6)) * sq S2 + ofNatK K (8 * (n - 6)) * d * S2) +
          (ofNatK K (2 * n) * d * S2 + ofNatK K (8 * n) * sq S2) =
          ofNatK K (n - 6) * sq d +
          (ofNatK K (8 * (n - 6)) * d * S2 + ofNatK K (2 * n) * d * S2) +
          (ofNatK K (16 * (n - 6)) * sq S2 + ofNatK K (8 * n) * sq S2) := by
        let A := ofNatK K (n - 6) * sq d
        let B := ofNatK K (16 * (n - 6)) * sq S2
        let C := ofNatK K (8 * (n - 6)) * d * S2
        let D := ofNatK K (2 * n) * d * S2
        let E := ofNatK K (8 * n) * sq S2
        change (A + B + C) + (D + E) = A + (C + D) + (B + E)
        rw [F.add_assoc A B C, F.add_comm B C, ← F.add_assoc A C B,
            add4_comm (A + C) B D E, F.add_assoc A C D]
      rw [hLHS_grp, hd_eq, hS_eq]
      let P := ofNatK K (n - 6) * sq d
      let Q1 := ofNatK K (6 * n - 32) * d * S2
      let Q2 := ofNatK K (4 * (n - 4)) * d * S2
      let R1 := ofNatK K (4 * (n - 8)) * sq S2
      let R2 := ofNatK K (16 * (n - 4)) * sq S2 + ofNatK K (4 * n) * sq S2
      rw [F.add_assoc (ofNatK K (4 * (n - 4)) * d * S2)]
      change P + (Q1 + Q2) + (R1 + R2) = (P + Q1 + R1) + (Q2 + R2)
      rw [← F.add_assoc P Q1 Q2, add4_comm (P + Q1) Q2 R1 R2]
    have hnonneg : 0 ≤ ofNatK K (n - 6) * sq d + ofNatK K (6 * n - 32) * d * S2 + ofNatK K (4 * (n - 8)) * sq S2 := by
      have h1 : 0 ≤ ofNatK K (n - 6) * sq d := F.mul_nonneg _ _ (ofNatK_nonneg _) (sq_nonneg d)
      have h2 : 0 ≤ ofNatK K (6 * n - 32) * d * S2 :=
        F.mul_nonneg _ _ (F.mul_nonneg _ _ (ofNatK_nonneg _) hd_nn) (le_of_lt hS2)
      have h3 : 0 ≤ ofNatK K (4 * (n - 8)) * sq S2 := F.mul_nonneg _ _ (ofNatK_nonneg _) (sq_nonneg S2)
      exact add_nonneg (add_nonneg h1 h2) h3
    rw [← hdiff_eq] at hnonneg
    exact not_le_of_lt hmul_n (sub_nonneg.mp hnonneg)
  · exact lt_of_not_le hle

-- Helper 5d.2: Psi2 >= S2_2 - (n / (8 * S2)) * S4_2 (universal quartic bound at a = 4 * S2 / n)
theorem Psi2_ge_linear_sub_quartic {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hS2 : 0 < normSq z) :
    S2_2 z i0 - (ofNatK K n / (ofNatK K 8 * normSq z)) * S4_2 z i0 ≤ Psi2 z i0 := by
  let S2 := normSq z
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have h8_pos : (0 : K) < ofNatK K 8 := ofNatK_pos (by decide)
  have h8S2_pos : 0 < ofNatK K 8 * S2 := mul_pos h8_pos hS2
  have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt h8S2_pos
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  let a := ofNatK K 4 * S2 / ofNatK K n
  have ha_pos : 0 < a := div_pos (mul_pos (ofNatK_pos (by decide)) hS2) hn_pos
  have hna : ofNatK K 4 * S2 ≤ ofNatK K n * a := by
    unfold a; rw [← mul_div_assoc, F.mul_comm (ofNatK K n), mul_div_cancel hn_ne]; exact F.le_refl _
  have hterm : ∀ t : K, sq t - (ofNatK K n / (ofNatK K 8 * S2)) * pow4 t ≤
      minK (sq t) (ofNatK K 2 * S2 / ofNatK K n) := by
    intro t
    have hq := universal_quartic_lb (by omega : 0 < n) hS2 ha_pos hna t
    have hc1 : ofNatK K 4 * S2 / (ofNatK K n * a) = 1 := by
      have : ofNatK K n * a = ofNatK K 4 * S2 := by
        unfold a; rw [← mul_div_assoc, F.mul_comm (ofNatK K n), mul_div_cancel hn_ne]
      rw [this]; exact div_self (ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2))
    have hc2 : ofNatK K 2 * S2 / (ofNatK K n * sq a) = ofNatK K n / (ofNatK K 8 * S2) := by
      have hna2_ne : ofNatK K n * sq a ≠ 0 := ne_of_gt (mul_pos hn_pos (mul_pos ha_pos ha_pos))
      rw [div_eq_div_iff hna2_ne h8S2_ne]
      have hna_eq : ofNatK K n * a = ofNatK K 4 * S2 := by
        unfold a; rw [← mul_div_assoc, F.mul_comm (ofNatK K n), mul_div_cancel hn_ne]
      have h16 : ofNatK K 2 * ofNatK K 8 = ofNatK K 16 := by rw [← ofNatK_mul]
      have h44 : ofNatK K 4 * ofNatK K 4 = ofNatK K 16 := by rw [← ofNatK_mul]
      have hR : ofNatK K n * (ofNatK K n * sq a) = ofNatK K 16 * sq S2 := by
        unfold sq
        rw [← F.mul_assoc, mul4_comm (ofNatK K n) (ofNatK K n) a a, hna_eq, mul4_comm, h44]
      rw [hR, mul4_comm (ofNatK K 2) S2 (ofNatK K 8) S2, h16]; rfl
    rw [hc1, hc2, F.one_mul] at hq
    exact hq
  unfold Psi2 S2_2 S4_2
  rw [← pairSum_mul_left, ← pairSum_sub]
  apply pairSum_le_pairSum; intro u v _
  by_cases hu : u = i0
  · simp [hu, mul_zero, sub_zero, F.le_refl]
  · by_cases hv : v = i0
    · simp [hu, hv, mul_zero, sub_zero, F.le_refl]
    · have h : ¬(u = i0 ∨ v = i0) := by intro h; cases h with | inl h => exact hu h | inr h => exact hv h
      simp only [ite_eq_right h]
      exact hterm (z u + z v)

-- Corollary 5d.2a: Psi2 >= S2_2 - (n / (8 * S2)) * U_tilde
theorem Psi2_ge_U_tilde_lb {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z) :
    S2_2 z i0 - (ofNatK K n / (ofNatK K 8 * normSq z)) *
      (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) ≤ Psi2 z i0 := by
  have h1 := Psi2_ge_linear_sub_quartic hn z i0 hS2
  have h2 := S4_2_le_U_tilde hn z i0 hsum
  have hcoeff_nn : 0 ≤ ofNatK K n / (ofNatK K 8 * normSq z) :=
    div_nonneg (ofNatK_nonneg n) (mul_pos (ofNatK_pos (by decide)) hS2)
  have h3 := F.add_le_add_left _ _ (S2_2 z i0) (neg_le_neg (mul_le_mul_of_nonneg_left h2 hcoeff_nn))
  rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at h3
  exact F.le_trans _ _ _ h3 h1

-- Corollary 5d.2b: Under n * U_tilde < 4 * S2_2 * S2, we have S2_2 / 2 < Psi2.
theorem Psi2_gt_half_S2_2 {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hU_lt : ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) <
      ofNatK K 4 * S2_2 z i0 * normSq z) :
    S2_2 z i0 / ofNatK K 2 < Psi2 z i0 := by
  have hlb := Psi2_ge_U_tilde_lb hn z i0 hsum hS2
  have h8S2_pos : 0 < ofNatK K 8 * normSq z := mul_pos (ofNatK_pos (by decide)) hS2
  have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have hlt : (ofNatK K n / (ofNatK K 8 * normSq z)) *
      (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) <
      S2_2 z i0 / ofNatK K 2 := by
    rw [F.mul_comm, ← mul_div_assoc, F.mul_comm _ (ofNatK K n)]
    apply (div_lt_iff h8S2_pos).mpr
    have h4 : S2_2 z i0 / ofNatK K 2 * (ofNatK K 8 * normSq z) = ofNatK K 4 * S2_2 z i0 * normSq z := by
      have h8 : ofNatK K 8 = ofNatK K 2 * ofNatK K 4 := by rw [← ofNatK_mul]
      rw [h8, F.mul_assoc (ofNatK K 2), ← F.mul_assoc (S2_2 z i0 / ofNatK K 2),
          div_mul_cancel (ne_of_gt h2_pos), F.mul_comm (S2_2 z i0) (ofNatK K 4 * normSq z),
          F.mul_assoc (ofNatK K 4), F.mul_comm (normSq z), ← F.mul_assoc]
    rw [h4]; exact hU_lt
  have hsub : S2_2 z i0 / ofNatK K 2 <
      S2_2 z i0 - (ofNatK K n / (ofNatK K 8 * normSq z)) *
        (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) := by
    have hhalf : S2_2 z i0 - S2_2 z i0 / ofNatK K 2 = S2_2 z i0 / ofNatK K 2 := by
      apply sub_eq_of_eq_add
      rw [← add_div, ← two_mul_eq_add, F.mul_comm (ofNatK K 2), mul_div_cancel (ne_of_gt h2_pos)]
    rw [← hhalf]
    have hneg : -(ofNatK K n / (ofNatK K 8 * normSq z) *
        (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z)) >
        -(S2_2 z i0 / ofNatK K 2) := by
      apply sub_pos.mp
      rw [F.sub_eq_add_neg, neg_neg, F.add_comm, ← F.sub_eq_add_neg]
      exact sub_pos.mpr hlt
    have hadd := add_lt_add_left hneg (S2_2 z i0)
    rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at hadd; exact hadd
  exact lt_of_lt_of_le hsub hlb

-- Corollary 5d.2c: Squared gap criterion for Psi2 > T (ZERO sqrt!)
-- If L := S2_2 - T - n * (n - 6) * r^2 / (8 * S2) > 0 and n^2 * (S2 - r) * r^3 < 4 * S2^2 * L^2,
-- then T < Psi2 z i0!
theorem Psi2_gt_of_sq_gap {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n) (T : K)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hL_pos : 0 < S2_2 z i0 - T - (ofNatK K n / (ofNatK K 8 * normSq z)) * (ofNatK K (n - 6) * sq (remSumSq z i0)))
    (hsq : sq (ofNatK K n) * ((normSq z - remSumSq z i0) * (remSumSq z i0 * sq (remSumSq z i0))) <
      ofNatK K 4 * sq (normSq z) *
        sq (S2_2 z i0 - T - (ofNatK K n / (ofNatK K 8 * normSq z)) * (ofNatK K (n - 6) * sq (remSumSq z i0)))) :
    T < Psi2 z i0 := by
  let S2 := normSq z
  let r := remSumSq z i0
  let L := S2_2 z i0 - T - (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r)
  let X := -(ofNatK K 4 * z i0 * remSumCube z i0)
  have hS4_le : S4_2 z i0 ≤ ofNatK K (n - 6) * sq r + X := by
    rw [S4_2_eq hn z i0 hsum, F.sub_eq_add_neg]
    have h1 : ofNatK K (n - 9) * remSumPow4 z i0 ≤ ofNatK K (n - 9) * sq r :=
      mul_le_mul_of_nonneg_left (remSumPow4_le_sq_remSumSq z i0) (ofNatK_nonneg (n - 9))
    have h2 := add_le_add_right (add_le_add_right h1 (ofNatK K 3 * sq r)) X
    have hn6 : ofNatK K (n - 9) * sq r + ofNatK K 3 * sq r = ofNatK K (n - 6) * sq r := by
      rw [← right_distrib, ← ofNatK_add]; congr 1; congr 1; omega
    rw [hn6] at h2; exact h2
  have hX_sq : sq X ≤ ofNatK K 16 * ((S2 - r) * (r * sq r)) := by
    have hzx : sq (z i0) = S2 - r := by
      change sq (z i0) = normSq z - remSumSq z i0
      rw [remSumSq_eq, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg,
          ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    have hX_eq : sq X = ofNatK K 16 * (sq (z i0) * sq (remSumCube z i0)) := by
      unfold X sq
      have h16 : ofNatK K 4 * ofNatK K 4 = ofNatK K 16 := by rw [← ofNatK_mul]
      rw [neg_mul_neg, mul4_comm (ofNatK K 4 * z i0) (remSumCube z i0),
          mul4_comm (ofNatK K 4) (z i0), h16, F.mul_assoc (ofNatK K 16)]
    rw [hX_eq, hzx]
    have hcube : sq (remSumCube z i0) ≤ r * sq r :=
      F.le_trans _ _ _ (sq_remSumCube_le z i0)
        (mul_le_mul_of_nonneg_left (remSumPow4_le_sq_remSumSq z i0)
          (finSum_nonneg (fun j => by
            by_cases h : j = i0
            · simp [h, F.le_refl]
            · rw [ite_eq_right h]; exact sq_nonneg _)))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcube (by rw [← hzx]; exact sq_nonneg _)) (ofNatK_nonneg 16)
  have h8S2_pos : 0 < ofNatK K 8 * S2 := mul_pos (ofNatK_pos (by decide)) hS2
  have hcoeff_nn : 0 ≤ ofNatK K n / (ofNatK K 8 * S2) := div_nonneg (ofNatK_nonneg n) h8S2_pos
  have hX_lt : (ofNatK K n / (ofNatK K 8 * S2)) * X < L := by
    by_cases hle : L ≤ (ofNatK K n / (ofNatK K 8 * S2)) * X
    · exfalso
      have hsq_le : sq L ≤ sq ((ofNatK K n / (ofNatK K 8 * S2)) * X) := by
        unfold sq
        exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hle (le_of_lt hL_pos))
          (mul_le_mul_of_nonneg_right hle (F.le_trans _ _ _ (le_of_lt hL_pos) hle))
      have hmul : ofNatK K 4 * sq S2 * sq L ≤ ofNatK K 4 * sq S2 * sq ((ofNatK K n / (ofNatK K 8 * S2)) * X) :=
        mul_le_mul_of_nonneg_left hsq_le (F.mul_nonneg _ _ (ofNatK_nonneg 4) (sq_nonneg S2))
      have hRHS_eq : ofNatK K 4 * sq S2 * sq ((ofNatK K n / (ofNatK K 8 * S2)) * X) =
          sq (ofNatK K n) * (sq X / ofNatK K 16) := by
        have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt h8S2_pos
        have h16_ne : ofNatK K 16 ≠ 0 := ne_of_gt (ofNatK_pos (by decide))
        have h64 : ofNatK K 8 * ofNatK K 8 = ofNatK K 64 := by rw [← ofNatK_mul]
        have h416 : ofNatK K 4 * ofNatK K 16 = ofNatK K 64 := by rw [← ofNatK_mul]
        have hsq_div : sq (ofNatK K n / (ofNatK K 8 * S2)) = sq (ofNatK K n) / (ofNatK K 64 * sq S2) := by
          unfold sq
          rw [div_mul_div h8S2_ne h8S2_ne, mul4_comm (ofNatK K 8) S2 (ofNatK K 8) S2, h64]
        have hsq_mul : sq ((ofNatK K n / (ofNatK K 8 * S2)) * X) =
            sq (ofNatK K n / (ofNatK K 8 * S2)) * sq X := by
          unfold sq; exact mul4_comm _ _ _ _
        rw [hsq_mul, hsq_div, F.mul_comm (sq (ofNatK K n) / _), ← mul_div_assoc, ← mul_div_assoc,
            ← mul_div_assoc (sq (ofNatK K n))]
        have h64S2_ne : ofNatK K 64 * sq S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) (mul_pos hS2 hS2))
        rw [div_eq_div_iff h64S2_ne h16_ne]
        rw [F.mul_comm (ofNatK K 4 * sq S2) (sq X * sq (ofNatK K n)),
            F.mul_assoc (sq X * sq (ofNatK K n)), F.mul_comm (sq X) (sq (ofNatK K n)),
            F.mul_assoc (sq (ofNatK K n)), F.mul_assoc (sq (ofNatK K n))]
        congr 1
        congr 1
        rw [F.mul_assoc (ofNatK K 4), F.mul_comm (sq S2), ← F.mul_assoc, h416]
      rw [hRHS_eq] at hmul
      have hX_div : sq X / ofNatK K 16 ≤ (S2 - r) * (r * sq r) := by
        apply (div_le_iff (ofNatK_pos (by decide))).mpr
        rw [F.mul_comm _ (ofNatK K 16)]; exact hX_sq
      have hbound := F.le_trans _ _ _ hmul (mul_le_mul_of_nonneg_left hX_div (sq_nonneg _))
      exact not_le_of_lt hsq hbound
    · exact lt_of_not_le hle
  have hPsi2 := Psi2_ge_linear_sub_quartic hn z i0 hS2
  have h1 := F.add_le_add_left _ _ (S2_2 z i0) (neg_le_neg (mul_le_mul_of_nonneg_left hS4_le hcoeff_nn))
  rw [← F.sub_eq_add_neg (S2_2 z i0) ((ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r + X)),
      ← F.sub_eq_add_neg (S2_2 z i0) ((ofNatK K n / (ofNatK K 8 * S2)) * S4_2 z i0),
      F.left_distrib] at h1
  have h2 : T < S2_2 z i0 - ((ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r) +
      (ofNatK K n / (ofNatK K 8 * S2)) * X) := by
    apply sub_pos.mp
    have heq : (S2_2 z i0 - ((ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r) +
        (ofNatK K n / (ofNatK K 8 * S2)) * X)) - T = L - (ofNatK K n / (ofNatK K 8 * S2)) * X := by
      unfold L
      simp only [F.sub_eq_add_neg, neg_add]
      rw [F.add_assoc (S2_2 z i0), F.add_assoc (S2_2 z i0),
          F.add_assoc (-(ofNatK K n / (ofNatK K 8 * S2) * (ofNatK K (n - 6) * sq r))),
          F.add_comm (-(ofNatK K n / (ofNatK K 8 * S2) * X)) (-T),
          ← F.add_assoc (-(ofNatK K n / (ofNatK K 8 * S2) * (ofNatK K (n - 6) * sq r))),
          F.add_comm (-(ofNatK K n / (ofNatK K 8 * S2) * (ofNatK K (n - 6) * sq r))) (-T),
          ← F.add_assoc (S2_2 z i0)]
    rw [heq]; exact sub_pos.mpr hX_lt
  exact lt_of_lt_of_le h2 (F.le_trans _ _ _ h1 hPsi2)

-- Helper 5d.3: Pairwise maximum bound on Psi2
theorem Psi2_ge_of_pair_max {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n) (M : K)
    (hS2 : 0 < normSq z) (hM_pos : 0 < M)
    (hmax : ∀ u v : Fin n, u ≠ i0 → v ≠ i0 → u ≠ v → sq (z u + z v) ≤ M) :
    (if M ≤ ofNatK K 2 * normSq z / ofNatK K n then S2_2 z i0
     else (ofNatK K 2 * normSq z / (ofNatK K n * M)) * S2_2 z i0) ≤ Psi2 z i0 := by
  let S2 := normSq z
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  let thr := ofNatK K 2 * S2 / ofNatK K n
  by_cases hle : M ≤ thr
  · rw [ite_eq_left hle]
    unfold S2_2 Psi2
    apply pairSum_le_pairSum; intro u v huv
    by_cases hu : u = i0
    · simp [hu, F.le_refl]
    · by_cases hv : v = i0
      · simp [hu, hv, F.le_refl]
      · have h : ¬(u = i0 ∨ v = i0) := by intro h; cases h with | inl h => exact hu h | inr h => exact hv h
        simp only [ite_eq_right h]
        have hne : u ≠ v := by intro h; subst h; exact Nat.lt_irrefl _ huv
        have hle_thr : sq (z u + z v) ≤ thr := F.le_trans _ _ _ (hmax u v hu hv hne) hle
        unfold minK; rw [ite_eq_left hle_thr]; exact F.le_refl _
  · rw [ite_eq_right hle]
    have hthr_lt : thr < M := lt_of_not_le hle
    have hcoeff_le1 : ofNatK K 2 * S2 / (ofNatK K n * M) ≤ 1 := by
      apply (div_le_iff (mul_pos hn_pos hM_pos)).mpr
      rw [F.one_mul, F.mul_comm (ofNatK K n) M]
      exact le_of_lt ((div_lt_iff hn_pos).mp hthr_lt)
    unfold S2_2 Psi2
    rw [← pairSum_mul_left]
    apply pairSum_le_pairSum; intro u v huv
    by_cases hu : u = i0
    · simp [hu, mul_zero, F.le_refl]
    · by_cases hv : v = i0
      · simp [hu, hv, mul_zero, F.le_refl]
      · have h : ¬(u = i0 ∨ v = i0) := by intro h; cases h with | inl h => exact hu h | inr h => exact hv h
        simp only [ite_eq_right h]
        have hne : u ≠ v := by intro h; subst h; exact Nat.lt_irrefl _ huv
        have hleM := hmax u v hu hv hne
        unfold minK
        by_cases h1 : sq (z u + z v) ≤ thr
        · rw [ite_eq_left h1]
          have h := mul_le_mul_of_nonneg_right hcoeff_le1 (sq_nonneg (z u + z v))
          rw [F.one_mul] at h; exact h
        · rw [ite_eq_right h1]
          have h2 := mul_le_mul_of_nonneg_left hleM (div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2)) (mul_pos hn_pos hM_pos))
          have heq : (ofNatK K 2 * S2 / (ofNatK K n * M)) * M = thr := by
            unfold thr
            rw [F.mul_comm _ M, ← mul_div_assoc]
            rw [div_eq_div_iff (ne_of_gt (mul_pos hn_pos hM_pos)) (ne_of_gt hn_pos)]
            rw [F.mul_assoc M, F.mul_comm (ofNatK K 2 * S2) (ofNatK K n), ← F.mul_assoc M,
                F.mul_comm M (ofNatK K n), F.mul_comm (ofNatK K n * M)]
          rw [heq] at h2; exact h2

-- Helper 5d.4: Centered Young pairwise max bound:
-- For u, v != i0 with u != v:
--   (z u + z v)^2 <= 3 * (n * r - S2) / (n - 1) + 12 * S2 / (n - 1)^2
theorem pair_sq_le_centered_young {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (u v : Fin n) (hu : u ≠ i0) (hv : v ≠ i0) (huv : u ≠ v) :
    sq (z u + z v) ≤ ofNatK K 3 * (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) +
      ofNatK K 12 * normSq z / sq (ofNatK K (n - 1)) := by
  have hn1_pos : (0 : K) < ofNatK K (n - 1) := ofNatK_pos (by omega)
  have hn1_ne : ofNatK K (n - 1) ≠ 0 := ne_of_gt hn1_pos
  let c0 := z i0 / ofNatK K (n - 1)
  let w : Fin n → K := fun i => z i + c0
  -- Sum of w_i^2 over i != i0 is (n * r - S2) / (n - 1)
  have hw_sum : finSum n (fun i => if i = i0 then (0 : K) else sq (w i)) =
      (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) := by
    have hrem_z : finSum n (fun i => if i = i0 then (0 : K) else z i) = -z i0 := by
      have hsp := finSum_split i0 z
      rw [hsum] at hsp
      have h : z i0 + finSum n (fun i => if i = i0 then (0 : K) else z i) = z i0 + (-z i0) := by
        rw [F.add_neg_cancel]; exact hsp.symm
      exact add_left_cancel h
    have hrem_1 : finSum n (fun i => if i = i0 then (0 : K) else (1 : K)) = ofNatK K (n - 1) := by
      have hsp := finSum_split i0 (fun _ : Fin n => (1 : K))
      rw [finSum_const, mul_one] at hsp
      have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
        have : n = (n - 1) + 1 := by omega
        rw [this]; rfl
      rw [hn1, F.add_comm (1 : K)] at hsp
      exact (add_right_cancel hsp).symm
    have hexp : finSum n (fun i => if i = i0 then (0 : K) else sq (w i)) =
        remSumSq z i0 + ofNatK K 2 * c0 * finSum n (fun i => if i = i0 then (0 : K) else z i) +
        sq c0 * finSum n (fun i => if i = i0 then (0 : K) else (1 : K)) := by
      unfold remSumSq
      rw [← finSum_mul_left, ← finSum_mul_left, ← finSum_add, ← finSum_add]
      apply finSum_congr; intro i
      by_cases hi : i = i0
      · simp [hi, mul_zero, add_zero]
      · simp only [ite_eq_right hi]
        unfold w; rw [sq_add, mul_one, F.add_assoc (sq (z i)), F.add_comm (sq c0), ← F.add_assoc (sq (z i))]
        congr 1; congr 1
        rw [F.mul_assoc (ofNatK K 2), F.mul_comm c0 (z i)]
    rw [hexp, hrem_z, hrem_1]
    have ht1 : ofNatK K 2 * c0 * (-z i0) = -(ofNatK K 2 * sq (z i0) / ofNatK K (n - 1)) := by
      unfold c0 sq
      rw [mul_neg, F.mul_assoc (ofNatK K 2), F.mul_comm (z i0 / _), ← mul_div_assoc, ← mul_div_assoc]
    have ht2 : sq c0 * ofNatK K (n - 1) = sq (z i0) / ofNatK K (n - 1) := by
      unfold c0 sq
      rw [div_mul_div hn1_ne hn1_ne, F.mul_comm _ (ofNatK K (n - 1)), ← mul_div_assoc]
      rw [div_eq_div_iff (ne_of_gt (mul_pos hn1_pos hn1_pos)) hn1_ne]
      rw [F.mul_comm (ofNatK K (n - 1)) (z i0 * z i0), F.mul_assoc (z i0 * z i0)]
    rw [ht1, ht2, F.add_assoc, F.add_comm (-(ofNatK K 2 * sq (z i0) / ofNatK K (n - 1)))]
    have hsub_c : sq (z i0) / ofNatK K (n - 1) + -(ofNatK K 2 * sq (z i0) / ofNatK K (n - 1)) =
        -(sq (z i0) / ofNatK K (n - 1)) := by
      rw [← F.sub_eq_add_neg, ← sub_div, two_mul_eq_add, F.sub_eq_add_neg, neg_add,
          ← F.add_assoc, F.add_neg_cancel, F.zero_add, neg_div]
    rw [hsub_c, ← F.sub_eq_add_neg]
    have hzx : sq (z i0) = normSq z - remSumSq z i0 := by
      rw [remSumSq_eq, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg,
          ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    rw [hzx]
    suffices h : (remSumSq z i0 - (normSq z - remSumSq z i0) / ofNatK K (n - 1)) * ofNatK K (n - 1) =
        (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) * ofNatK K (n - 1) by
      have h1 := congrArg (fun t => t / ofNatK K (n - 1)) h
      rw [mul_div_cancel hn1_ne, mul_div_cancel hn1_ne] at h1; exact h1
    rw [sub_mul, div_mul_cancel hn1_ne, div_mul_cancel hn1_ne]
    have hn1 : ofNatK K n = ofNatK K (n - 1) + 1 := by
      have : n = (n - 1) + 1 := by omega
      rw [this]; rfl
    rw [hn1, right_distrib, F.one_mul, F.mul_comm (remSumSq z i0) (ofNatK K (n - 1))]
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_assoc, F.add_comm (-normSq z) (remSumSq z i0), ← F.add_assoc]
  -- w_u^2 + w_v^2 <= hw_sum
  have hw_uv : sq (w u) + sq (w v) ≤ (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) := by
    rw [← hw_sum]
    have hsp1 := finSum_split u (fun i => if i = i0 then (0 : K) else sq (w i))
    rw [ite_eq_right hu] at hsp1
    have hsp2 := finSum_split v (fun i => if i = u then (0 : K) else if i = i0 then (0 : K) else sq (w i))
    rw [ite_eq_right huv.symm, ite_eq_right hv] at hsp2
    rw [hsp1, hsp2, ← F.add_assoc]
    have hnn : 0 ≤ finSum n (fun i => if i = v then (0 : K) else if i = u then 0 else if i = i0 then 0 else sq (w i)) := by
      apply finSum_nonneg; intro i
      by_cases h1 : i = v
      · simp [h1, F.le_refl]
      · by_cases h2 : i = u
        · simp [h2, F.le_refl]
        · by_cases h3 : i = i0
          · simp [h3, F.le_refl]
          · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; exact sq_nonneg _
    have hle := F.add_le_add_left _ _ (sq (w u) + sq (w v)) hnn
    rw [add_zero] at hle; exact hle
  -- (w_u + w_v)^2 <= 2 * (w_u^2 + w_v^2)
  have hw_add : sq (w u + w v) ≤ ofNatK K 2 * ((ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1)) := by
    have h1 : sq (w u + w v) ≤ ofNatK K 2 * (sq (w u) + sq (w v)) := by
      apply sub_nonneg.mp
      have heq : ofNatK K 2 * (sq (w u) + sq (w v)) - sq (w u + w v) = sq (w u - w v) := by
        let X := w u
        let Y := w v
        change ofNatK K 2 * (sq X + sq Y) - sq (X + Y) = sq (X - Y)
        apply sub_eq_of_eq_add
        rw [F.left_distrib, sq_add X Y, sq_sub X Y, two_mul_eq_add (sq X), two_mul_eq_add (sq Y),
            F.sub_eq_add_neg (sq X + sq Y), add4_comm (sq X + sq Y) (-(ofNatK K 2 * (X * Y))) (sq X + sq Y) (ofNatK K 2 * (X * Y)),
            neg_add_cancel, add_zero, add4_comm (sq X) (sq Y) (sq X) (sq Y)]
      rw [heq]; exact sq_nonneg _
    exact F.le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left hw_uv (ofNatK_nonneg 2))
  -- Young (gamma = 1/2): (A - B)^2 <= (3/2) * A^2 + 3 * B^2  <=>  (A + 2B)^2 >= 0
  have hyoung : ∀ A B : K, sq (A - B) ≤ (ofNatK K 3 / ofNatK K 2) * sq A + ofNatK K 3 * sq B := by
    intro A B
    have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
    have h2_ne : ofNatK K 2 ≠ 0 := ne_of_gt h2_pos
    suffices h : ofNatK K 2 * sq (A - B) ≤ ofNatK K 3 * sq A + ofNatK K 6 * sq B by
      have hm := mul_le_mul_of_nonneg_right h (div_nonneg (le_of_lt zero_lt_one) h2_pos)
      have hL : ofNatK K 2 * sq (A - B) * (1 / ofNatK K 2) = sq (A - B) := by
        rw [← mul_div_assoc, mul_one, F.mul_comm (ofNatK K 2), mul_div_cancel h2_ne]
      have hR : (ofNatK K 3 * sq A + ofNatK K 6 * sq B) * (1 / ofNatK K 2) =
          (ofNatK K 3 / ofNatK K 2) * sq A + ofNatK K 3 * sq B := by
        rw [right_distrib]
        congr 1
        · rw [← mul_div_assoc, mul_one, F.mul_comm (ofNatK K 3) (sq A), mul_div_assoc, F.mul_comm (sq A)]
        · have h6 : ofNatK K 6 = ofNatK K 3 * ofNatK K 2 := by rw [← ofNatK_mul]
          rw [← mul_div_assoc, mul_one, h6, F.mul_assoc (ofNatK K 3), F.mul_comm (ofNatK K 2) (sq B),
              ← F.mul_assoc (ofNatK K 3), mul_div_cancel h2_ne]
      rw [hL, hR] at hm; exact hm
    apply sub_nonneg.mp
    have heq : ofNatK K 3 * sq A + ofNatK K 6 * sq B - ofNatK K 2 * sq (A - B) =
        sq (A + ofNatK K 2 * B) := by
      rw [sq_sub, sq_add, mul_sub, F.left_distrib]
      have h4B : sq (ofNatK K 2 * B) = ofNatK K 4 * sq B := by
        unfold sq; have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [mul4_comm, h4]
      have h4AB : ofNatK K 2 * (A * (ofNatK K 2 * B)) = ofNatK K 4 * (A * B) := by
        have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [F.mul_comm A (ofNatK K 2 * B), ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2),
            h4, F.mul_assoc (ofNatK K 4), F.mul_comm B A]
      have h4AB' : ofNatK K 2 * (ofNatK K 2 * (A * B)) = ofNatK K 4 * (A * B) := by
        have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [← F.mul_assoc, h4]
      have h32A : ofNatK K 3 * sq A - ofNatK K 2 * sq A = sq A := by
        rw [← sub_mul]
        have : ofNatK K 3 = 1 + ofNatK K 2 := by
          have h12 : ofNatK K 3 = ofNatK K 1 + ofNatK K 2 := ofNatK_add 1 2
          have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
          rw [h1] at h12; exact h12
        rw [this, add_sub_cancel, F.one_mul]
      have h62B : ofNatK K 6 * sq B - ofNatK K 2 * sq B = ofNatK K 4 * sq B := by
        rw [← sub_mul]
        have : ofNatK K 6 = ofNatK K 4 + ofNatK K 2 := by rw [← ofNatK_add]
        rw [this, add_sub_cancel]
      rw [h4B, h4AB, h4AB']
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_assoc (-(ofNatK K 2 * sq A)),
          add4_comm (ofNatK K 3 * sq A) (ofNatK K 6 * sq B) (-(ofNatK K 2 * sq A)) (-(ofNatK K 2 * sq B) + ofNatK K 4 * (A * B)),
          ← F.sub_eq_add_neg (ofNatK K 3 * sq A), h32A,
          ← F.add_assoc (ofNatK K 6 * sq B), ← F.sub_eq_add_neg (ofNatK K 6 * sq B), h62B,
          ← F.add_assoc]
    rw [heq]; exact sq_nonneg _
  -- Apply hyoung to A = w u + w v, B = 2 * c0 (so A - B = z u + z v):
  have hzu : z u + z v = (w u + w v) - ofNatK K 2 * c0 := by
    unfold w; rw [two_mul_eq_add]
    simp only [F.sub_eq_add_neg, neg_add]
    rw [add4_comm (z u) c0 (z v) c0, F.add_assoc (z u + z v),
        ← neg_add, F.add_neg_cancel, add_zero]
  rw [hzu]
  have hy := hyoung (w u + w v) (ofNatK K 2 * c0)
  have h1 : (ofNatK K 3 / ofNatK K 2) * sq (w u + w v) ≤
      ofNatK K 3 * (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) := by
    have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
    have hm := mul_le_mul_of_nonneg_left hw_add (div_nonneg (ofNatK_nonneg 3) h2_pos)
    have heq : (ofNatK K 3 / ofNatK K 2) * (ofNatK K 2 * ((ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1))) =
        ofNatK K 3 * (ofNatK K n * remSumSq z i0 - normSq z) / ofNatK K (n - 1) := by
      rw [← F.mul_assoc, div_mul_cancel (ne_of_gt h2_pos), mul_div_assoc]
    rw [heq] at hm; exact hm
  have h2 : ofNatK K 3 * sq (ofNatK K 2 * c0) ≤ ofNatK K 12 * normSq z / sq (ofNatK K (n - 1)) := by
    have hsq_eq : ofNatK K 3 * sq (ofNatK K 2 * c0) = ofNatK K 12 * sq (z i0) / sq (ofNatK K (n - 1)) := by
      unfold c0 sq
      have h4 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
      have h12 : ofNatK K 3 * ofNatK K 4 = ofNatK K 12 := by rw [← ofNatK_mul]
      rw [mul4_comm (ofNatK K 2), h4, div_mul_div hn1_ne hn1_ne, ← F.mul_assoc (ofNatK K 3), h12,
          ← mul_div_assoc]
    rw [hsq_eq]
    have hzx_le : sq (z i0) ≤ normSq z := by
      have hsp := finSum_split i0 (fun i => sq (z i))
      have hnn : 0 ≤ finSum n (fun i => if i = i0 then (0 : K) else sq (z i)) :=
        finSum_nonneg (fun i => by
          by_cases h : i = i0
          · simp [h, F.le_refl]
          · rw [ite_eq_right h]; exact sq_nonneg _)
      have h := F.add_le_add_left _ _ (sq (z i0)) hnn
      rw [add_zero, ← hsp] at h; exact h
    have hsq_pos : 0 < sq (ofNatK K (n - 1)) := mul_pos hn1_pos hn1_pos
    apply (div_le_iff hsq_pos).mpr
    rw [div_mul_cancel (ne_of_gt hsq_pos)]
    exact mul_le_mul_of_nonneg_left hzx_le (ofNatK_nonneg 12)
  exact F.le_trans _ _ _ hy (add_le_add h1 h2)

-- Helper 5d.5: Pure algebraic identity for k0 = 1:
-- For n >= 9, S2 > 0, S2 <= c < 4 * S2 (where c = n * r):
--   4 * (n * S2 - 2 * c)^2 + 8 * n * ((n - 4) * c + n * S2) * S2
--     - n * ((n - 6) * c^2 + 2 * n * c * S2) - 8 * n * (2 * n - 4) * S2^2
--   > 0!
-- Multiply by 3 to stay completely integer-free of divisions:
--   3 * LHS = 3 * (n - 8) * (n + 2) * (c - S2) * (4 * S2 - c)
--           + (4 * S2 - c) * (n - 2) * (n - 8) * S2
--           + (c - S2) * 4 * (n - 8)^2 * S2 > 0!
theorem k0_one_poly_pos {n : Nat} (hn : 9 ≤ n) (c S2 : K) (hS2 : 0 < S2)
    (hc_lo : S2 ≤ c) (hc_hi : c < ofNatK K 4 * S2) :
    0 < ofNatK K 4 * sq (ofNatK K n * S2 - ofNatK K 2 * c) +
        ofNatK K 8 * ofNatK K n * (ofNatK K (n - 4) * c + ofNatK K n * S2) * S2 -
        ofNatK K n * (ofNatK K (n - 6) * sq c + ofNatK K 2 * ofNatK K n * c * S2) -
        ofNatK K 8 * ofNatK K n * ofNatK K (2 * n - 4) * sq S2 := by
  let x := c - S2
  let y := ofNatK K 4 * S2 - c
  have hx_nn : 0 ≤ x := sub_nonneg.mpr hc_lo
  have hy_pos : 0 < y := sub_pos.mpr hc_hi
  have hRHS_pos : 0 < ofNatK K (3 * (n - 8) * (n + 2)) * (x * y) +
      ofNatK K ((n - 2) * (n - 8)) * (y * S2) +
      ofNatK K (4 * (n - 8) * (n - 8)) * (x * S2) := by
    have h1 : 0 ≤ ofNatK K (3 * (n - 8) * (n + 2)) * (x * y) :=
      F.mul_nonneg _ _ (ofNatK_nonneg _) (F.mul_nonneg _ _ hx_nn (le_of_lt hy_pos))
    have h2 : 0 < ofNatK K ((n - 2) * (n - 8)) * (y * S2) :=
      mul_pos (ofNatK_pos (Nat.mul_pos (by omega) (by omega))) (mul_pos hy_pos hS2)
    have h3 : 0 ≤ ofNatK K (4 * (n - 8) * (n - 8)) * (x * S2) :=
      F.mul_nonneg _ _ (ofNatK_nonneg _) (F.mul_nonneg _ _ hx_nn (le_of_lt hS2))
    have h12 := add_lt_add_of_le_of_lt h1 h2
    rw [F.zero_add] at h12
    have h123 := add_lt_add_of_lt_of_le h12 h3
    rw [add_zero] at h123; exact h123
  -- Prove LHS = 6*n*(n-8)*(c*S2) - (n-8)*(n+2)*sq c - 4*n*(n-8)*sq S2
  have hLHS_simp : ofNatK K 4 * sq (ofNatK K n * S2 - ofNatK K 2 * c) +
      ofNatK K 8 * ofNatK K n * (ofNatK K (n - 4) * c + ofNatK K n * S2) * S2 -
      ofNatK K n * (ofNatK K (n - 6) * sq c + ofNatK K 2 * ofNatK K n * c * S2) -
      ofNatK K 8 * ofNatK K n * ofNatK K (2 * n - 4) * sq S2 =
      ofNatK K (6 * n * (n - 8)) * (c * S2) -
      ofNatK K ((n - 8) * (n + 2)) * sq c -
      ofNatK K (4 * n * (n - 8)) * sq S2 := by
    rw [sq_sub, mul_sub, F.left_distrib (ofNatK K 4),
        F.left_distrib (ofNatK K 8 * ofNatK K n), right_distrib,
        F.left_distrib (ofNatK K n)]
    have h4n2 : ofNatK K 4 * sq (ofNatK K n * S2) = ofNatK K (4 * n * n) * sq S2 := by
      unfold sq; rw [mul4_comm (ofNatK K n) S2, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul, Nat.mul_assoc]
    have h4c2 : ofNatK K 4 * sq (ofNatK K 2 * c) = ofNatK K 16 * sq c := by
      unfold sq; rw [mul4_comm (ofNatK K 2) c, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul]
    have h4m : ofNatK K 4 * (ofNatK K 2 * (ofNatK K n * S2 * (ofNatK K 2 * c))) =
        ofNatK K (16 * n) * (c * S2) := by
      rw [mul4_comm (ofNatK K n) S2 (ofNatK K 2) c, F.mul_comm S2 c,
          ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 4),
          ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_mul]
      congr 1; congr 1; omega
    have h8c : ofNatK K 8 * ofNatK K n * (ofNatK K (n - 4) * c) * S2 =
        ofNatK K (8 * n * (n - 4)) * (c * S2) := by
      rw [← F.mul_assoc (ofNatK K 8 * ofNatK K n), F.mul_assoc _ c S2, ← ofNatK_mul, ← ofNatK_mul]
    have h8S : ofNatK K 8 * ofNatK K n * (ofNatK K n * S2) * S2 =
        ofNatK K (8 * n * n) * sq S2 := by
      unfold sq
      rw [← F.mul_assoc (ofNatK K 8 * ofNatK K n), F.mul_assoc _ S2 S2, ← ofNatK_mul, ← ofNatK_mul]
    have hnc2 : ofNatK K n * (ofNatK K (n - 6) * sq c) = ofNatK K (n * (n - 6)) * sq c := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have h2nc : ofNatK K n * (ofNatK K 2 * ofNatK K n * c * S2) = ofNatK K (2 * n * n) * (c * S2) := by
      rw [← F.mul_assoc (ofNatK K n), ← F.mul_assoc (ofNatK K n), F.mul_assoc _ c S2,
          ← ofNatK_mul, ← ofNatK_mul]
      congr 1; congr 1; rw [← Nat.mul_assoc, Nat.mul_comm n 2]
    have h82n : ofNatK K 8 * ofNatK K n * ofNatK K (2 * n - 4) * sq S2 =
        ofNatK K (8 * n * (2 * n - 4)) * sq S2 := by
      rw [← ofNatK_mul, ← ofNatK_mul]
    rw [h4n2, h4c2, h4m, h8c, h8S, hnc2, h2nc, h82n]
    have hnat_cs : 8 * n * (n - 4) = 6 * n * (n - 8) + 16 * n + 2 * n * n := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h1 : m + 8 - 4 = m + 4 := by omega
      have h2 : m + 8 - 8 = m := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have hcomm : m * (m * 2) = 2 * (m * m) := by rw [Nat.mul_comm m 2, ← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      have h8m : m * (m * 8) = 8 * (m * m) := by rw [Nat.mul_comm m 8, ← Nat.mul_assoc, Nat.mul_comm m 8, Nat.mul_assoc]
      omega
    have hnat_c2 : n * (n - 6) = (n - 8) * (n + 2) + 16 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h1 : m + 8 - 6 = m + 2 := by omega
      have h2 : m + 8 - 8 = m := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    have hnat_S2 : 4 * n * n + 8 * n * n + 4 * n * (n - 8) = 8 * n * (2 * n - 4) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h1 : m + 8 - 8 = m := by omega
      have h2 : 2 * (m + 8) - 4 = 2 * m + 12 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc]
      have hc1 : m * (2 * m) = 2 * (m * m) := by rw [← Nat.mul_assoc, Nat.mul_comm m 2, Nat.mul_assoc]
      rw [hc1]; omega
    have hcs : ofNatK K (8 * n * (n - 4)) * (c * S2) =
        ofNatK K (6 * n * (n - 8)) * (c * S2) + ofNatK K (16 * n) * (c * S2) + ofNatK K (2 * n * n) * (c * S2) := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add, hnat_cs]
    have hc2 : ofNatK K (n * (n - 6)) * sq c =
        ofNatK K ((n - 8) * (n + 2)) * sq c + ofNatK K 16 * sq c := by
      rw [← right_distrib, ← ofNatK_add, hnat_c2]
    have hS2c : ofNatK K (8 * n * (2 * n - 4)) * sq S2 =
        ofNatK K (4 * n * n) * sq S2 + ofNatK K (8 * n * n) * sq S2 + ofNatK K (4 * n * (n - 8)) * sq S2 := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add, hnat_S2]
    rw [hcs, hc2, hS2c]
    let A1 := ofNatK K (4 * n * n) * sq S2
    let A2 := ofNatK K (8 * n * n) * sq S2
    let A3 := ofNatK K (4 * n * (n - 8)) * sq S2
    let B1 := ofNatK K 16 * sq c
    let B2 := ofNatK K ((n - 8) * (n + 2)) * sq c
    let C1 := ofNatK K (6 * n * (n - 8)) * (c * S2)
    let C2 := ofNatK K (16 * n) * (c * S2)
    let C3 := ofNatK K (2 * n * n) * (c * S2)
    change (A1 + B1 - C2 + (C1 + C2 + C3 + A2) - (B2 + B1 + C3) - (A1 + A2 + A3)) = C1 - B2 - A3
    apply sub_eq_of_eq_add
    apply sub_eq_of_eq_add
    simp only [F.sub_eq_add_neg]
    have hL : A1 + B1 + -C2 + (C1 + C2 + C3 + A2) = A1 + A2 + B1 + C1 + C3 := by
      rw [F.add_assoc C1 C2 C3, F.add_comm C1 (C2 + C3),
          F.add_assoc (C2 + C3) C1 A2, F.add_assoc C2 C3 (C1 + A2),
          F.add_assoc (A1 + B1) (-C2), ← F.add_assoc (-C2) C2, neg_add_cancel, F.zero_add,
          F.add_comm C3 (C1 + A2), ← F.add_assoc (A1 + B1),
          F.add_assoc A1 B1 (C1 + A2), F.add_comm B1 (C1 + A2), F.add_assoc C1 A2 B1,
          F.add_comm C1 (A2 + B1), ← F.add_assoc A1 (A2 + B1), ← F.add_assoc A1 A2 B1]
    have hR : C1 + -B2 + -A3 + (A1 + A2 + A3) + (B2 + B1 + C3) = A1 + A2 + B1 + C1 + C3 := by
      rw [F.add_assoc (C1 + -B2) (-A3), F.add_comm (A1 + A2) A3, ← F.add_assoc (-A3) A3,
          neg_add_cancel, F.zero_add,
          F.add_assoc (C1 + -B2) (A1 + A2), F.add_comm (A1 + A2) (B2 + B1 + C3),
          ← F.add_assoc (C1 + -B2) (B2 + B1 + C3),
          F.add_assoc C1 (-B2) (B2 + B1 + C3), F.add_assoc B2 B1 C3, ← F.add_assoc (-B2) B2,
          neg_add_cancel, F.zero_add,
          F.add_comm (C1 + (B1 + C3)) (A1 + A2), ← F.add_assoc (A1 + A2) C1 (B1 + C3),
          ← F.add_assoc (A1 + A2 + C1) B1 C3,
          F.add_assoc (A1 + A2) C1 B1, F.add_comm C1 B1, ← F.add_assoc (A1 + A2) B1 C1]
    rw [hL, hR]
  -- Now prove RHS = 3 * (6*n*(n-8)*(c*S2) - (n-8)*(n+2)*sq c - 4*n*(n-8)*sq S2)
  have hRHS_eq : ofNatK K (3 * (n - 8) * (n + 2)) * (x * y) +
      ofNatK K ((n - 2) * (n - 8)) * (y * S2) +
      ofNatK K (4 * (n - 8) * (n - 8)) * (x * S2) =
      ofNatK K 3 * (ofNatK K (6 * n * (n - 8)) * (c * S2) -
        ofNatK K ((n - 8) * (n + 2)) * sq c -
        ofNatK K (4 * n * (n - 8)) * sq S2) := by
    have hxy_exp : x * y = ofNatK K 5 * (c * S2) - sq c - ofNatK K 4 * sq S2 := by
      unfold x y
      rw [sub_mul, mul_sub, mul_sub]
      have h4cs : c * (ofNatK K 4 * S2) = ofNatK K 4 * (c * S2) := by
        rw [F.mul_comm c (ofNatK K 4 * S2), F.mul_assoc (ofNatK K 4), F.mul_comm S2 c]
      have h4ss : S2 * (ofNatK K 4 * S2) = ofNatK K 4 * sq S2 := by
        unfold sq; rw [F.mul_comm S2 (ofNatK K 4 * S2), F.mul_assoc (ofNatK K 4)]
      have h5 : ofNatK K 4 * (c * S2) + c * S2 = ofNatK K 5 * (c * S2) := by
        have h41 : ofNatK K 4 + 1 = ofNatK K 5 := by
          have := ofNatK_add (K := K) 4 1
          have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
          rw [h1] at this; exact this.symm
        rw [← h41, right_distrib, F.one_mul]
      rw [h4cs, h4ss, F.mul_comm S2 c]
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_assoc (ofNatK K 4 * (c * S2)),
          F.add_comm (-(c * c)) (-(ofNatK K 4 * sq S2) + c * S2),
          F.add_assoc (-(ofNatK K 4 * sq S2)) (c * S2) (-(c * c)),
          F.add_comm (-(ofNatK K 4 * sq S2)) (c * S2 + -(c * c)),
          ← F.add_assoc (ofNatK K 4 * (c * S2)), ← F.add_assoc (ofNatK K 4 * (c * S2)),
          h5]
      unfold sq; rfl
    have hyS : y * S2 = ofNatK K 4 * sq S2 - c * S2 := by
      unfold y sq; rw [sub_mul, F.mul_assoc (ofNatK K 4)]
    have hxS : x * S2 = c * S2 - sq S2 := by
      unfold x sq; rw [sub_mul]
    rw [hxy_exp, hyS, hxS, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub, mul_sub]
    have hnat_c2 : 3 * (n - 8) * (n + 2) = 3 * ((n - 8) * (n + 2)) := Nat.mul_assoc 3 (n - 8) (n + 2)
    have hnat_cs : 3 * (n - 8) * (n + 2) * 5 + 4 * (n - 8) * (n - 8) =
        3 * (6 * n * (n - 8)) + (n - 2) * (n - 8) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h1 : m + 8 - 8 = m := by omega
      have h2 : m + 8 - 2 = m + 6 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add]
      have h15 : 3 * m * m * 5 = 15 * (m * m) := by
        rw [Nat.mul_assoc 3 m m, Nat.mul_comm (3 * (m * m)) 5, ← Nat.mul_assoc 5 3 (m * m)]
      have h4m : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
      have h18 : 3 * (6 * m * m) = 18 * (m * m) := by
        rw [Nat.mul_assoc 6 m m, ← Nat.mul_assoc 3 6 (m * m)]
      rw [h15, h4m, h18]; omega
    have hnat_S2 : 3 * (n - 8) * (n + 2) * 4 + 4 * (n - 8) * (n - 8) =
        3 * (4 * n * (n - 8)) + (n - 2) * (n - 8) * 4 := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
      have h1 : m + 8 - 8 = m := by omega
      have h2 : m + 8 - 2 = m + 6 := by omega
      rw [h1, h2]
      simp only [Nat.add_mul, Nat.mul_add]
      have h12a : 3 * m * m * 4 = 12 * (m * m) := by
        rw [Nat.mul_assoc 3 m m, Nat.mul_comm (3 * (m * m)) 4, ← Nat.mul_assoc 4 3 (m * m)]
      have h4m : 4 * m * m = 4 * (m * m) := Nat.mul_assoc 4 m m
      have h12b : 3 * (4 * (m * m)) = 12 * (m * m) := (Nat.mul_assoc 3 4 (m * m)).symm
      have h4m2 : m * m * 4 = 4 * (m * m) := Nat.mul_comm (m * m) 4
      rw [h12a, h4m, h12b, h4m2]; omega
    rw [← F.mul_assoc (ofNatK K (3 * (n - 8) * (n + 2))) (ofNatK K 5), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K (3 * (n - 8) * (n + 2))) (ofNatK K 4), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K ((n - 2) * (n - 8))) (ofNatK K 4), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul]
    have hcs_eq : ofNatK K (3 * (n - 8) * (n + 2) * 5) * (c * S2) + ofNatK K (4 * (n - 8) * (n - 8)) * (c * S2) =
        ofNatK K (3 * (6 * n * (n - 8))) * (c * S2) + ofNatK K ((n - 2) * (n - 8)) * (c * S2) := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add, hnat_cs]
    have hS2_eq : ofNatK K (3 * (n - 8) * (n + 2) * 4) * sq S2 + ofNatK K (4 * (n - 8) * (n - 8)) * sq S2 =
        ofNatK K (3 * (4 * n * (n - 8))) * sq S2 + ofNatK K ((n - 2) * (n - 8) * 4) * sq S2 := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add, hnat_S2]
    let P1 := ofNatK K (3 * (n - 8) * (n + 2) * 5) * (c * S2)
    let P2 := ofNatK K (4 * (n - 8) * (n - 8)) * (c * S2)
    let P3 := ofNatK K (3 * (6 * n * (n - 8))) * (c * S2)
    let P4 := ofNatK K ((n - 2) * (n - 8)) * (c * S2)
    let Q := ofNatK K (3 * ((n - 8) * (n + 2))) * sq c
    let R1 := ofNatK K (3 * (n - 8) * (n + 2) * 4) * sq S2
    let R2 := ofNatK K (4 * (n - 8) * (n - 8)) * sq S2
    let R3 := ofNatK K (3 * (4 * n * (n - 8))) * sq S2
    let R4 := ofNatK K ((n - 2) * (n - 8) * 4) * sq S2
    have hQeq : ofNatK K (3 * (n - 8) * (n + 2)) * sq c = Q := by unfold Q; rw [hnat_c2]
    rw [hQeq]
    change P1 - Q - R1 + (R4 - P4) + (P2 - R2) = P3 - Q - R3
    have hL : (P1 - Q - R1 + (R4 - P4) + (P2 - R2)) + (P4 + R1 + R2) = (P1 + P2) + R4 - Q := by
      simp only [F.sub_eq_add_neg]
      rw [F.add_assoc (P1 + -Q + -R1) (R4 + -P4) (P2 + -R2),
          F.add_assoc (P1 + -Q + -R1),
          add4_comm (R4 + -P4) (P2 + -R2) (P4 + R1) R2,
          F.add_assoc P2 (-R2) R2, neg_add_cancel, add_zero,
          F.add_assoc R4 (-P4) (P4 + R1), ← F.add_assoc (-P4) P4 R1, neg_add_cancel, F.zero_add,
          F.add_comm (R4 + R1) P2, ← F.add_assoc (P1 + -Q + -R1) P2 (R4 + R1),
          F.add_assoc (P1 + -Q) (-R1) P2, F.add_comm (-R1) P2, ← F.add_assoc (P1 + -Q) P2 (-R1),
          F.add_assoc (P1 + -Q + P2) (-R1) (R4 + R1), F.add_comm R4 R1, ← F.add_assoc (-R1) R1 R4,
          neg_add_cancel, F.zero_add,
          F.add_assoc P1 (-Q) P2, F.add_comm (-Q) P2, ← F.add_assoc P1 P2 (-Q),
          F.add_assoc (P1 + P2) (-Q) R4, F.add_comm (-Q) R4, ← F.add_assoc (P1 + P2) R4 (-Q)]
    have hR : (P3 - Q - R3) + (P4 + R1 + R2) = (P1 + P2) + R4 - Q := by
      have h1 : (P3 - Q - R3) + (P4 + R1 + R2) = (P3 + P4) + (R1 + R2) - R3 - Q := by
        simp only [F.sub_eq_add_neg]
        rw [F.add_assoc P3 (-Q) (-R3), F.add_comm (-Q) (-R3), ← F.add_assoc P3 (-R3) (-Q),
            F.add_assoc (P3 + -R3) (-Q) (P4 + R1 + R2), F.add_comm (-Q) (P4 + R1 + R2),
            ← F.add_assoc (P3 + -R3) (P4 + R1 + R2) (-Q)]
        congr 1
        rw [F.add_assoc P3 (-R3) (P4 + R1 + R2), F.add_comm (-R3) (P4 + R1 + R2),
            ← F.add_assoc P3 (P4 + R1 + R2) (-R3)]
        congr 1
        rw [F.add_assoc P4 R1 R2, ← F.add_assoc P3 P4 (R1 + R2)]
      rw [h1, ← hcs_eq, hS2_eq, ← F.add_assoc (P1 + P2) R3 R4,
          F.add_comm (P1 + P2 + R3) R4,
          F.sub_eq_add_neg (R4 + (P1 + P2 + R3)) R3, F.add_assoc R4 (P1 + P2 + R3) (-R3),
          F.add_assoc (P1 + P2) R3 (-R3), F.add_neg_cancel, add_zero, F.add_comm R4 (P1 + P2)]
    exact add_right_cancel (hL.trans hR.symm)
  rw [hLHS_simp]
  rw [hRHS_eq] at hRHS_pos
  have h3_pos : (0 : K) < ofNatK K 3 := ofNatK_pos (by decide)
  by_cases hle : ofNatK K (6 * n * (n - 8)) * (c * S2) -
      ofNatK K ((n - 8) * (n + 2)) * sq c - ofNatK K (4 * n * (n - 8)) * sq S2 ≤ 0
  · have h := mul_le_mul_of_nonneg_left hle (le_of_lt h3_pos)
    rw [mul_zero] at h
    exact False.elim (not_le_of_lt hRHS_pos h)
  · exact lt_of_not_le hle

-- Lemma 5 (Case k0 = 1): If there is a unique j0 != i0 with (z i0 + z j0)^2 < thr,
-- and all other j != i0 have (z i0 + z j)^2 >= thr, with n * r < 4 * S2 and 2 * r < S2,
-- then (4 - 8/n) * S2 < Psi z!
theorem Psi_gt_k0_one {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 j0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hr_lt : ofNatK K 2 * remSumSq z i0 < normSq z)
    (hnr_lt : ofNatK K n * remSumSq z i0 < ofNatK K 4 * normSq z)
    (hj0_ne : j0 ≠ i0)
    (hlt_j0 : sq (z i0 + z j0) < ofNatK K 2 * normSq z / ofNatK K n)
    (hother : ∀ j : Fin n, j ≠ i0 → j ≠ j0 → ofNatK K 2 * normSq z / ofNatK K n ≤ sq (z i0 + z j)) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z < Psi z := by
  let S2 := normSq z
  let r := remSumSq z i0
  let thr := ofNatK K 2 * S2 / ofNatK K n
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  have h2S2_pos : 0 < ofNatK K 2 * S2 := mul_pos (ofNatK_pos (by decide)) hS2
  have h2S2_ne : ofNatK K 2 * S2 ≠ 0 := ne_of_gt h2S2_pos
  -- Step 1: Psi1 z i0 = (2 - 4/n) * S2 + sq (z i0 + z j0)
  have hPsi1_eq : Psi1 z i0 = (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 + sq (z i0 + z j0) := by
    have hsp := finSum_split j0 (fun j => if j = i0 then (0 : K) else minK (sq (z i0 + z j)) thr)
    have hPsi1_def : Psi1 z i0 = finSum n (fun j => if j = i0 then (0 : K) else minK (sq (z i0 + z j)) thr) := rfl
    rw [hPsi1_def, hsp, ite_eq_right hj0_ne]
    have hmin_j0 : minK (sq (z i0 + z j0)) thr = sq (z i0 + z j0) := by
      unfold minK; exact ite_eq_left (le_of_lt hlt_j0)
    rw [hmin_j0, F.add_comm]
    congr 1
    have hrest : finSum n (fun j => if j = j0 then (0 : K) else if j = i0 then 0 else minK (sq (z i0 + z j)) thr) =
        ofNatK K (n - 2) * thr := by
      have hcnt : finSum n (fun j => if j = j0 then (0 : K) else if j = i0 then 0 else (1 : K)) = ofNatK K (n - 2) := by
        have h1 := finSum_split i0 (fun _ : Fin n => (1 : K))
        rw [finSum_const, mul_one] at h1
        have h2 := finSum_split j0 (fun j => if j = i0 then (0 : K) else (1 : K))
        rw [ite_eq_right hj0_ne] at h2
        rw [h2] at h1
        have hn2 : ofNatK K n = 1 + (1 + ofNatK K (n - 2)) := by
          have hne : n = (n - 2) + 2 := by omega
          have h2eq : ofNatK K 2 = (1 : K) + 1 := by simp only [ofNatK, F.zero_add]
          have hstep : ofNatK K n = ofNatK K (n - 2) + ofNatK K 2 := by
            rw [← ofNatK_add, ← hne]
          rw [hstep, h2eq, F.add_comm (ofNatK K (n - 2)), F.add_assoc]
        rw [hn2] at h1
        exact (add_left_cancel (add_left_cancel h1)).symm
      rw [← hcnt, ← finSum_mul_right]
      apply finSum_congr; intro j
      by_cases h1 : j = j0
      · simp [h1, zero_mul]
      · by_cases h2 : j = i0
        · simp [h2, zero_mul]
        · simp only [ite_eq_right h1, ite_eq_right h2, F.one_mul]
          unfold minK
          by_cases hle : sq (z i0 + z j) ≤ thr
          · rw [ite_eq_left hle]; exact F.le_antisymm _ _ hle (hother j h2 h1)
          · exact ite_eq_right hle
    rw [hrest]
    suffices h : ofNatK K (n - 2) * thr * ofNatK K n = (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 * ofNatK K n by
      have h1 := congrArg (fun t => t / ofNatK K n) h
      rw [mul_div_cancel hn_ne, mul_div_cancel hn_ne] at h1; exact h1
    rw [F.mul_assoc (ofNatK K (n - 2)), div_mul_cancel hn_ne, ← F.mul_assoc,
        F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K n), ← F.mul_assoc _ (ofNatK K n),
        sub_mul, div_mul_cancel hn_ne]
    congr 1
    apply (sub_eq_of_eq_add _).symm
    rw [← ofNatK_mul, ← ofNatK_mul, ← ofNatK_add]; congr 1; omega
  -- Step 2: sq (S2 - 2 * r) / (2 * S2) <= sq (z i0 + z j0)
  have hsq_j0_ge : sq (S2 - ofNatK K 2 * r) / (ofNatK K 2 * S2) ≤ sq (z i0 + z j0) := by
    apply (div_le_iff h2S2_pos).mpr
    have hzx : sq (z i0) = S2 - r := by
      change sq (z i0) = normSq z - remSumSq z i0
      rw [remSumSq_eq, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg,
          ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    have hzj_le : sq (z j0) ≤ r := by
      change sq (z j0) ≤ remSumSq z i0
      unfold remSumSq
      have hsp := finSum_split j0 (fun j => if j = i0 then (0 : K) else sq (z j))
      rw [ite_eq_right hj0_ne] at hsp
      rw [hsp]
      have hnn : 0 ≤ finSum n (fun j => if j = j0 then (0 : K) else if j = i0 then 0 else sq (z j)) := by
        apply finSum_nonneg; intro j
        by_cases h1 : j = j0
        · simp [h1, F.le_refl]
        · by_cases h2 : j = i0
          · simp [h2, F.le_refl]
          · simp only [ite_eq_right h1, ite_eq_right h2]; exact sq_nonneg _
      have h := F.add_le_add_left _ _ (sq (z j0)) hnn
      rw [add_zero] at h; exact h
    have hdiff_ge : S2 - ofNatK K 2 * r ≤ sq (z i0) - sq (z j0) := by
      rw [hzx, two_mul_eq_add]
      simp only [F.sub_eq_add_neg, neg_add]
      rw [← F.add_assoc]
      exact F.add_le_add_left _ _ (S2 + -r) (neg_le_neg hzj_le)
    have hdiff_nn : 0 ≤ S2 - ofNatK K 2 * r := le_of_lt (sub_pos.mpr hr_lt)
    have hsq_diff : sq (S2 - ofNatK K 2 * r) ≤ sq (sq (z i0) - sq (z j0)) := by
      unfold sq
      exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hdiff_ge hdiff_nn)
        (mul_le_mul_of_nonneg_right hdiff_ge (F.le_trans _ _ _ hdiff_nn hdiff_ge))
    have hprod : sq (sq (z i0) - sq (z j0)) = sq (z i0 + z j0) * sq (z i0 - z j0) := by
      have h1 : sq (z i0) - sq (z j0) = (z i0 + z j0) * (z i0 - z j0) := by
        rw [right_distrib, mul_sub, mul_sub]
        unfold sq
        rw [F.mul_comm (z j0) (z i0)]
        simp only [F.sub_eq_add_neg]
        rw [F.add_assoc (z i0 * z i0), ← F.add_assoc (-(z i0 * z j0)), neg_add_cancel, F.zero_add]
      rw [h1]; unfold sq; exact mul4_comm _ _ _ _
    have hsub_le : sq (z i0 - z j0) ≤ ofNatK K 2 * S2 := by
      have h1 : sq (z i0 - z j0) ≤ ofNatK K 2 * (sq (z i0) + sq (z j0)) := by
        apply sub_nonneg.mp
        have heq : ofNatK K 2 * (sq (z i0) + sq (z j0)) - sq (z i0 - z j0) = sq (z i0 + z j0) := by
          apply sub_eq_of_eq_add
          rw [F.left_distrib, sq_add, sq_sub, two_mul_eq_add (sq (z i0)), two_mul_eq_add (sq (z j0)),
              F.sub_eq_add_neg (sq (z i0) + sq (z j0)),
              add4_comm (sq (z i0) + sq (z j0)) (ofNatK K 2 * (z i0 * z j0)) (sq (z i0) + sq (z j0)) (-(ofNatK K 2 * (z i0 * z j0))),
              F.add_neg_cancel, add_zero, add4_comm (sq (z i0)) (sq (z j0)) (sq (z i0)) (sq (z j0))]
        rw [heq]; exact sq_nonneg _
      have h2 : sq (z i0) + sq (z j0) ≤ S2 := by
        rw [hzx]
        have h := F.add_le_add_left _ _ (S2 - r) hzj_le
        rw [sub_add_cancel] at h; exact h
      exact F.le_trans _ _ _ h1 (mul_le_mul_of_nonneg_left h2 (ofNatK_nonneg 2))
    exact F.le_trans _ _ _ hsq_diff (by rw [hprod]; exact mul_le_mul_of_nonneg_left hsub_le (sq_nonneg _))
  -- Step 3: Combine Psi1 + Psi2 and apply k0_one_poly_pos!
  rw [Psi_eq_Psi1_add_Psi2 z i0, hPsi1_eq]
  have hPsi2_lb := Psi2_ge_U_tilde_lb hn z i0 hsum hS2
  rw [S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum] at hPsi2_lb
  have h48 : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 =
      (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 + (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 := by
    rw [← two_mul_eq_add, ← F.mul_assoc, mul_sub, ← ofNatK_mul, ← mul_div_assoc, ← ofNatK_mul]
  rw [h48, F.add_assoc]
  apply add_lt_add_left
  -- Need: (2 - 4/n) * S2 < sq (z i0 + z j0) + Psi2 z i0
  -- Enough to show: (2 - 4/n) * S2 < sq (S2 - 2*r) / (2*S2) + ((n-4)*r + S2 - n/(8*S2)*((n-6)*r^2 + 2*r*S2))
  suffices hstrict : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 <
      sq (S2 - ofNatK K 2 * r) / (ofNatK K 2 * S2) +
      ((ofNatK K (n - 4) * r + S2) - (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2)) by
    exact lt_of_lt_of_le hstrict (add_le_add hsq_j0_ge hPsi2_lb)
  -- Clear denominator 8 * n^2 * S2 > 0!
  have hden_pos : 0 < ofNatK K 8 * sq (ofNatK K n) * S2 :=
    mul_pos (mul_pos (ofNatK_pos (by decide)) (mul_pos hn_pos hn_pos)) hS2
  have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2)
  have hpoly := k0_one_poly_pos hn (ofNatK K n * r) S2 hS2 (normSq_le_n_mul_remSumSq (Nat.le_trans (by decide) hn) z i0 hsum) hnr_lt
  -- Multiply both sides of desired inequality by 8 * n^2 * S2 and show RHS - LHS = poly > 0!
  apply sub_pos.mp
  have hmul_eq : (sq (S2 - ofNatK K 2 * r) / (ofNatK K 2 * S2) +
      ((ofNatK K (n - 4) * r + S2) - (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2)) -
      (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2) * (ofNatK K 8 * sq (ofNatK K n) * S2) =
      ofNatK K 4 * sq (ofNatK K n * S2 - ofNatK K 2 * (ofNatK K n * r)) +
      ofNatK K 8 * ofNatK K n * (ofNatK K (n - 4) * (ofNatK K n * r) + ofNatK K n * S2) * S2 -
      ofNatK K n * (ofNatK K (n - 6) * sq (ofNatK K n * r) + ofNatK K 2 * ofNatK K n * (ofNatK K n * r) * S2) -
      ofNatK K 8 * ofNatK K n * ofNatK K (2 * n - 4) * sq S2 := by
    rw [sub_mul, right_distrib, sub_mul]
    -- Term 1: sq(S2 - 2r)/(2*S2) * (8 * n^2 * S2) = 4 * sq(n*S2 - 2*(n*r))
    have ht1 : sq (S2 - ofNatK K 2 * r) / (ofNatK K 2 * S2) * (ofNatK K 8 * sq (ofNatK K n) * S2) =
        ofNatK K 4 * sq (ofNatK K n * S2 - ofNatK K 2 * (ofNatK K n * r)) := by
      have h8 : ofNatK K 8 = ofNatK K 2 * ofNatK K 4 := by rw [← ofNatK_mul]
      have hden_eq : ofNatK K 8 * sq (ofNatK K n) * S2 = (ofNatK K 2 * S2) * (ofNatK K 4 * sq (ofNatK K n)) := by
        rw [h8, F.mul_assoc (ofNatK K 2), F.mul_assoc (ofNatK K 2), F.mul_comm (ofNatK K 4 * sq (ofNatK K n)) S2,
            ← F.mul_assoc (ofNatK K 2)]
      rw [hden_eq, ← F.mul_assoc, div_mul_cancel h2S2_ne]
      have hfac : ofNatK K n * S2 - ofNatK K 2 * (ofNatK K n * r) = ofNatK K n * (S2 - ofNatK K 2 * r) := by
        rw [mul_sub, F.mul_comm (ofNatK K 2) (ofNatK K n * r), F.mul_assoc (ofNatK K n), F.mul_comm r (ofNatK K 2)]
      rw [hfac]; unfold sq
      rw [mul4_comm (ofNatK K n) (S2 - ofNatK K 2 * r), F.mul_comm _ (ofNatK K 4 * _),
          F.mul_assoc (ofNatK K 4)]
    -- Term 2: ((n-4)*r + S2) * (8 * n^2 * S2) = 8 * n * ((n-4)*(n*r) + n*S2) * S2
    have ht2 : (ofNatK K (n - 4) * r + S2) * (ofNatK K 8 * sq (ofNatK K n) * S2) =
        ofNatK K 8 * ofNatK K n * (ofNatK K (n - 4) * (ofNatK K n * r) + ofNatK K n * S2) * S2 := by
      unfold sq
      rw [F.mul_comm (ofNatK K (n - 4) * r + S2),
          F.mul_assoc (ofNatK K 8 * (ofNatK K n * ofNatK K n)) S2,
          F.mul_comm S2 (ofNatK K (n - 4) * r + S2),
          ← F.mul_assoc (ofNatK K 8 * (ofNatK K n * ofNatK K n))]
      congr 1
      rw [← F.mul_assoc (ofNatK K 8), F.mul_assoc (ofNatK K 8 * ofNatK K n)]
      congr 1
      rw [F.left_distrib (ofNatK K n)]
      congr 1
      rw [← F.mul_assoc, F.mul_comm (ofNatK K n) (ofNatK K (n - 4)), F.mul_assoc]
    -- Term 3: (n / (8*S2)) * ((n-6)*r^2 + 2*r*S2) * (8*n^2*S2) = n * ((n-6)*(n*r)^2 + 2*n*(n*r)*S2)
    have ht3 : (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2) *
        (ofNatK K 8 * sq (ofNatK K n) * S2) =
        ofNatK K n * (ofNatK K (n - 6) * sq (ofNatK K n * r) + ofNatK K 2 * ofNatK K n * (ofNatK K n * r) * S2) := by
      have hden_eq : ofNatK K 8 * sq (ofNatK K n) * S2 = (ofNatK K 8 * S2) * sq (ofNatK K n) := by
        rw [F.mul_assoc (ofNatK K 8), F.mul_comm (sq (ofNatK K n)) S2, ← F.mul_assoc (ofNatK K 8)]
      rw [hden_eq, F.mul_comm (ofNatK K n / _) _, F.mul_assoc _ (ofNatK K n / _),
          ← F.mul_assoc (ofNatK K n / _), div_mul_cancel h8S2_ne,
          F.mul_comm (ofNatK K (n - 6) * sq r + _) _, F.mul_assoc (ofNatK K n) (sq (ofNatK K n))]
      congr 1
      rw [F.left_distrib (sq (ofNatK K n))]
      congr 1
      · unfold sq
        rw [← F.mul_assoc, F.mul_comm (ofNatK K n * ofNatK K n) (ofNatK K (n - 6)),
            F.mul_assoc (ofNatK K (n - 6)), mul4_comm (ofNatK K n) r (ofNatK K n) r]
      · unfold sq
        rw [← F.mul_assoc (ofNatK K n * ofNatK K n), ← F.mul_assoc (ofNatK K n * ofNatK K n)]
        congr 1
        rw [F.mul_assoc (ofNatK K n * ofNatK K n),
            mul4_comm (ofNatK K n) (ofNatK K n) (ofNatK K 2) r,
            F.mul_comm (ofNatK K n) (ofNatK K 2)]
    -- Term 4: (2 - 4/n) * S2 * (8*n^2*S2) = 8 * n * (2*n - 4) * sq S2
    have ht4 : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 * (ofNatK K 8 * sq (ofNatK K n) * S2) =
        ofNatK K 8 * ofNatK K n * ofNatK K (2 * n - 4) * sq S2 := by
      have h2n4 : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * ofNatK K n = ofNatK K (2 * n - 4) := by
        rw [sub_mul, div_mul_cancel hn_ne]
        apply sub_eq_of_eq_add
        rw [← ofNatK_mul, ← ofNatK_add]; congr 1; omega
      unfold sq
      rw [F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K 8 * (ofNatK K n * ofNatK K n) * S2),
          F.mul_assoc (ofNatK K 8 * (ofNatK K n * ofNatK K n)), ← F.mul_assoc _ _ (S2 * S2)]
      congr 1
      rw [← F.mul_assoc (ofNatK K 8), F.mul_comm (ofNatK K 8 * ofNatK K n) (ofNatK K n),
          ← F.mul_assoc _ (ofNatK K n), h2n4, F.mul_comm]
    rw [ht1, ht2, ht3, ht4]
    simp only [F.sub_eq_add_neg, F.add_assoc]
  -- Since diff * den = poly > 0 and den > 0, diff > 0!
  by_cases hle : (sq (S2 - ofNatK K 2 * r) / (ofNatK K 2 * S2) +
      ((ofNatK K (n - 4) * r + S2) - (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2)) -
      (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2) ≤ 0
  · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
    rw [zero_mul, hmul_eq] at h
    exact False.elim (not_le_of_lt hpoly h)
  · exact lt_of_not_le hle

-- Helper 5d.6: If two distinct j1, j2 != i0 have (z i0 + z j)^2 < 2*S2/n, then (2n - 6)*S2 < 5*(n*r).
theorem k0_ge2_nr_lower {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 j1 j2 : Fin n)
    (hj1 : j1 ≠ i0) (hj2 : j2 ≠ i0) (h12 : j1 ≠ j2)
    (hlt1 : sq (z i0 + z j1) < ofNatK K 2 * normSq z / ofNatK K n)
    (hlt2 : sq (z i0 + z j2) < ofNatK K 2 * normSq z / ofNatK K n) :
    ofNatK K (2 * n - 6) * normSq z < ofNatK K 5 * (ofNatK K n * remSumSq z i0) := by
  let S2 := normSq z
  let r := remSumSq z i0
  let thr := ofNatK K 2 * S2 / ofNatK K n
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  have hzx : sq (z i0) = S2 - r := by
    change sq (z i0) = normSq z - remSumSq z i0
    rw [remSumSq_eq, F.sub_eq_add_neg, F.sub_eq_add_neg, neg_add, neg_neg,
        ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  have hy_one : ∀ j : Fin n, sq (z i0 + z j) < thr →
      ofNatK K 2 * sq (z i0) - ofNatK K 3 * thr < ofNatK K 6 * sq (z j) := by
    intro j hlt
    have hy := young_sub_twothirds (z i0) (z i0 + z j)
    have hsub_eq : z i0 - (z i0 + z j) = -z j := by
      simp only [F.sub_eq_add_neg, neg_add, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    have hsq_neg : sq (-z j) = sq (z j) := by unfold sq; exact neg_mul_neg _ _
    rw [hsub_eq, hsq_neg] at hy
    have hlt3 := mul_lt_mul_of_pos_left hlt (ofNatK_pos (by decide : 0 < 3))
    have hneg : -(ofNatK K 3 * thr) < -(ofNatK K 3 * sq (z i0 + z j)) := by
      apply sub_pos.mp
      rw [F.sub_eq_add_neg, neg_neg, F.add_comm, ← F.sub_eq_add_neg]
      exact sub_pos.mpr hlt3
    have hadd := add_lt_add_left hneg (ofNatK K 2 * sq (z i0))
    rw [← F.sub_eq_add_neg, ← F.sub_eq_add_neg] at hadd
    exact lt_of_lt_of_le hadd hy
  have h1 := hy_one j1 hlt1
  have h2 := hy_one j2 hlt2
  have hsum_j : sq (z j1) + sq (z j2) ≤ r := by
    change sq (z j1) + sq (z j2) ≤ remSumSq z i0
    unfold remSumSq
    have hsp1 := finSum_split j1 (fun j => if j = i0 then (0 : K) else sq (z j))
    rw [ite_eq_right hj1] at hsp1
    have hsp2 := finSum_split j2 (fun j => if j = j1 then (0 : K) else if j = i0 then 0 else sq (z j))
    rw [ite_eq_right h12.symm, ite_eq_right hj2] at hsp2
    rw [hsp1, hsp2, ← F.add_assoc]
    have hnn : 0 ≤ finSum n (fun j => if j = j2 then (0 : K) else if j = j1 then 0 else if j = i0 then 0 else sq (z j)) := by
      apply finSum_nonneg; intro j
      by_cases a : j = j2
      · simp [a, F.le_refl]
      · by_cases b : j = j1
        · simp [b, F.le_refl]
        · by_cases c : j = i0
          · simp [c, F.le_refl]
          · simp only [ite_eq_right a, ite_eq_right b, ite_eq_right c]; exact sq_nonneg _
    have hle := F.add_le_add_left _ _ (sq (z j1) + sq (z j2)) hnn
    rw [add_zero] at hle; exact hle
  have hcomb : (ofNatK K 2 * sq (z i0) - ofNatK K 3 * thr) + (ofNatK K 2 * sq (z i0) - ofNatK K 3 * thr) <
      ofNatK K 6 * r := by
    have hlt12 := add_lt_add h1 h2
    rw [← F.left_distrib] at hlt12
    exact lt_of_lt_of_le hlt12 (mul_le_mul_of_nonneg_left hsum_j (ofNatK_nonneg 6))
  -- LHS = 4 * (S2 - r) - 6 * thr = 4*S2 - 4*r - 12*S2/n < 6*r  =>  (4 - 12/n)*S2 < 10*r  =>  (2n - 6)*S2 < 5*n*r!
  have hmul_n := mul_lt_mul_of_pos_right hcomb hn_pos
  have hLHS : ((ofNatK K 2 * sq (z i0) - ofNatK K 3 * thr) + (ofNatK K 2 * sq (z i0) - ofNatK K 3 * thr)) * ofNatK K n =
      ofNatK K (4 * n - 12) * S2 - ofNatK K 4 * (ofNatK K n * r) := by
    rw [← two_mul_eq_add, mul_sub, ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
        ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul, hzx, mul_sub, sub_mul, sub_mul]
    have ht1 : ofNatK K 6 * thr * ofNatK K n = ofNatK K 12 * S2 := by
      unfold thr; rw [F.mul_assoc (ofNatK K 6), div_mul_cancel hn_ne, ← F.mul_assoc, ← ofNatK_mul]
    have ht2 : ofNatK K 4 * S2 * ofNatK K n = ofNatK K (4 * n) * S2 := by
      rw [F.mul_assoc (ofNatK K 4), F.mul_comm S2 (ofNatK K n), ← F.mul_assoc, ← ofNatK_mul]
    have ht3 : ofNatK K 4 * r * ofNatK K n = ofNatK K 4 * (ofNatK K n * r) := by
      rw [F.mul_assoc (ofNatK K 4), F.mul_comm r (ofNatK K n)]
    rw [ht1, ht2, ht3]
    have h4n12 : ofNatK K (4 * n) * S2 - ofNatK K 12 * S2 = ofNatK K (4 * n - 12) * S2 := by
      rw [← sub_mul]
      congr 1; apply sub_eq_of_eq_add; rw [← ofNatK_add]; congr 1; omega
    simp only [F.sub_eq_add_neg]
    rw [F.add_assoc (ofNatK K (4 * n) * S2), F.add_comm (-(ofNatK K 4 * (ofNatK K n * r))),
        ← F.add_assoc (ofNatK K (4 * n) * S2), ← F.sub_eq_add_neg (ofNatK K (4 * n) * S2), h4n12]
  have hRHS : ofNatK K 6 * r * ofNatK K n = ofNatK K 6 * (ofNatK K n * r) := by
    rw [F.mul_assoc (ofNatK K 6), F.mul_comm r (ofNatK K n)]
  rw [hLHS, hRHS] at hmul_n
  have hadd := add_lt_add_right hmul_n (ofNatK K 4 * (ofNatK K n * r))
  rw [sub_add_cancel, ← right_distrib, ← ofNatK_add] at hadd
  -- Now ofNatK (4n - 12) * S2 < ofNatK 10 * (n * r), cancel 2!
  have h2L : ofNatK K (4 * n - 12) * S2 = ofNatK K 2 * (ofNatK K (2 * n - 6) * S2) := by
    rw [← F.mul_assoc, ← ofNatK_mul]; congr 1; congr 1; omega
  have h2R : ofNatK K (6 + 4) * (ofNatK K n * r) = ofNatK K 2 * (ofNatK K 5 * (ofNatK K n * r)) := by
    rw [← F.mul_assoc (ofNatK K 2), ← ofNatK_mul]
  rw [h2L, h2R] at hadd
  by_cases hle : ofNatK K 5 * (ofNatK K n * r) ≤ ofNatK K (2 * n - 6) * S2
  · exact False.elim (not_le_of_lt hadd (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 2)))
  · exact lt_of_not_le hle

-- Helper 5d.7a: Clean 5-term degree-4 polynomial comparison helper
-- If A0 + A1 + A2 + A3 + A4 = B0 + B1 + B2 + B3 + B4 term-by-term, they're equal.
-- Helper: (a - b) * c = a * c - b * c is `sub_mul`, and `c * (a - b) = c * a - c * b` is `mul_sub`.
-- Helper: cancel (a + b) - b = a is `add_sub_cancel`.

-- Helper 5d.7: Degree-4 polynomial positivity for k0 >= 2 at n = 10
-- For 14*S2 < 5*c and c < 4*S2, L80 = 48*c - 48*S2 - 4*c^2/S2 satisfies:
--   0 < L80  AND  16 * (10*S2 - c) * c^3 < S2^2 * L80^2.
theorem k0_ge2_n10_poly (c S2 : K) (hS2 : 0 < S2)
    (hc_lo : ofNatK K 14 * S2 < ofNatK K 5 * c) (hc_hi : c < ofNatK K 4 * S2) :
    let L80 := ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2)
    0 < L80 ∧ ofNatK K 16 * (ofNatK K 10 * S2 - c) * (c * sq c) < sq S2 * sq L80 := by
  let u := ofNatK K 4 * S2 - c
  have hu_pos : 0 < u := sub_pos.mpr hc_hi
  have hu_hi : ofNatK K 5 * u < ofNatK K 6 * S2 := by
    unfold u; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
    apply sub_pos.mp
    have heq : ofNatK K 6 * S2 - (ofNatK K (5 * 4) * S2 - ofNatK K 5 * c) = ofNatK K 5 * c - ofNatK K 14 * S2 := by
      have h54 : ofNatK K (5 * 4) * S2 = ofNatK K 6 * S2 + ofNatK K 14 * S2 := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h54]
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [← F.add_assoc (ofNatK K 6 * S2), ← F.add_assoc (ofNatK K 6 * S2),
          F.add_neg_cancel, F.zero_add, F.add_comm]
    rw [heq]; exact sub_pos.mpr hc_lo
  have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
  have hc_eq : c = ofNatK K 4 * S2 - u := by
    unfold u; simp only [F.sub_eq_add_neg, neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  have hu_lt2 : u < ofNatK K 2 * S2 := by
    have h6_lt10 : ofNatK K 6 * S2 < ofNatK K 10 * S2 :=
      mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide)) hS2
    have h10 : ofNatK K 10 * S2 = ofNatK K 5 * (ofNatK K 2 * S2) := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have hlt := lt_trans hu_hi h6_lt10
    rw [h10] at hlt
    by_cases hle : ofNatK K 2 * S2 ≤ u
    · exact False.elim (not_le_of_lt hlt (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 5)))
    · exact lt_of_not_le hle
  -- Define Q := 20*S2^2 - 4*u*S2 - u^2, and show L80 * S2 = 4 * Q!
  let Q := ofNatK K 20 * sq S2 - ofNatK K 4 * (u * S2) - sq u
  have hL80_S2 : (ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2)) * S2 = ofNatK K 4 * Q := by
    have h4Q : ofNatK K 4 * Q = ofNatK K 80 * sq S2 - ofNatK K 16 * (u * S2) - ofNatK K 4 * sq u := by
      unfold Q; rw [mul_sub, mul_sub, ← F.mul_assoc, ← ofNatK_mul, ← F.mul_assoc, ← ofNatK_mul]
    rw [h4Q, sub_mul, sub_mul, F.mul_assoc (ofNatK K 4), div_mul_cancel hS2_ne, hc_eq, sq_sub]
    have h4S : sq (ofNatK K 4 * S2) = ofNatK K 16 * sq S2 := by
      unfold sq; rw [mul4_comm (ofNatK K 4) S2, ← ofNatK_mul]
    have h24u : ofNatK K 2 * (ofNatK K 4 * S2 * u) = ofNatK K 8 * (u * S2) := by
      rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
          F.mul_assoc (ofNatK K 8), F.mul_comm S2 u]
    rw [h4S, h24u, mul_sub (ofNatK K 48), sub_mul, mul_sub (ofNatK K 4), F.left_distrib (ofNatK K 4)]
    have h192 : ofNatK K 48 * (ofNatK K 4 * S2) * S2 = ofNatK K 192 * sq S2 := by
      unfold sq; rw [← F.mul_assoc (ofNatK K 48), ← ofNatK_mul, F.mul_assoc (ofNatK K 192)]
    have h48S : ofNatK K 48 * S2 * S2 = ofNatK K 48 * sq S2 := by unfold sq; rw [F.mul_assoc]
    have h48u : ofNatK K 48 * u * S2 = ofNatK K 48 * (u * S2) := F.mul_assoc _ _ _
    have h64S : ofNatK K 4 * (ofNatK K 16 * sq S2) = ofNatK K 64 * sq S2 := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have h32u : ofNatK K 4 * (ofNatK K 8 * (u * S2)) = ofNatK K 32 * (u * S2) := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    rw [h192, h48S, h48u, h64S, h32u]
    -- Show LHS + 48*S2^2 + 64*S2^2 + 48*u*S2 + 4*u^2 = RHS + 48*S2^2 + 64*S2^2 + 48*u*S2 + 4*u^2!
    -- Even simpler: rewrite 192 = 80 + 48 + 64 and 48 = 16 + 32, then cancel!
    apply sub_eq_of_eq_add
    apply sub_eq_of_eq_add
    -- Now goal: 192*S2^2 - 48*uS = (80*S2^2 - 16*uS - 4*u^2) + (64*S2^2 + 4*u^2 - 32*uS) + 48*S2^2
    have h192_eq : ofNatK K 192 * sq S2 = ofNatK K 80 * sq S2 + ofNatK K 64 * sq S2 + ofNatK K 48 * sq S2 := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
    have h48_eq : ofNatK K 48 * (u * S2) = ofNatK K 16 * (u * S2) + ofNatK K 32 * (u * S2) := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h192_eq, h48_eq]
    let A := ofNatK K 80 * sq S2
    let B := ofNatK K 64 * sq S2
    let C := ofNatK K 48 * sq S2
    let D := ofNatK K 16 * (u * S2)
    let E := ofNatK K 32 * (u * S2)
    let G := ofNatK K 4 * sq u
    change A + B + C - (D + E) = A - D - G + (B + G - E) + C
    simp only [F.sub_eq_add_neg, neg_add]
    rw [F.add_assoc (A + -D) (-G) (B + G + -E),
        F.add_comm B G, F.add_assoc G B (-E), ← F.add_assoc (-G) G (B + -E),
        neg_add_cancel, F.zero_add,
        add4_comm A (-D) B (-E), F.add_assoc (A + B) (-D + -E) C,
        F.add_comm (-D + -E) C, ← F.add_assoc (A + B) C (-D + -E)]
  -- Part 1: Q > 0 (since 4*u*S2 + u^2 < 8*S2^2 + 4*S2^2 = 12*S2^2 < 20*S2^2)
  have hQ_pos : 0 < Q := by
    unfold Q
    have h1 : ofNatK K 4 * (u * S2) < ofNatK K 8 * sq S2 := by
      unfold sq
      have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu_lt2 hS2) (ofNatK_pos (by decide : 0 < 4))
      rw [← F.mul_assoc (ofNatK K 4) (ofNatK K 2 * S2), ← F.mul_assoc (ofNatK K 4) (ofNatK K 2),
          ← ofNatK_mul, F.mul_assoc (ofNatK K 8)] at h
      exact h
    have h2 : sq u < ofNatK K 4 * sq S2 := by
      unfold sq
      have h := lt_trans (mul_lt_mul_of_pos_left hu_lt2 hu_pos)
        (mul_lt_mul_of_pos_right hu_lt2 (mul_pos (ofNatK_pos (by decide)) hS2))
      rw [mul4_comm (ofNatK K 2) S2 (ofNatK K 2) S2, ← ofNatK_mul] at h; exact h
    have hsum := add_lt_add h1 h2
    rw [← right_distrib, ← ofNatK_add] at hsum
    have h12_lt20 : ofNatK K (8 + 4) * sq S2 < ofNatK K 20 * sq S2 :=
      mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide)) (mul_pos hS2 hS2)
    have hlt := lt_trans hsum h12_lt20
    have hsub := sub_pos.mpr hlt
    simp only [F.sub_eq_add_neg, neg_add, ← F.add_assoc] at hsub
    simp only [F.sub_eq_add_neg]; exact hsub
  have hL80_pos : 0 < ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2) := by
    by_cases hle : ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2) ≤ 0
    · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hS2)
      rw [zero_mul, hL80_S2] at h
      exact False.elim (not_le_of_lt (mul_pos (ofNatK_pos (by decide)) hQ_pos) h)
    · exact lt_of_not_le hle
  -- Part 2: 16 * (10*S2 - c) * c^3 < S2^2 * L80^2 = 16 * Q^2
  -- Equivalently: (6*S2 + u) * (4*S2 - u)^3 < Q^2!
  have hsq_lt : (ofNatK K 6 * S2 + u) * ((ofNatK K 4 * S2 - u) * sq (ofNatK K 4 * S2 - u)) < sq Q := by
    -- Show Q^2 - (6*S2 + u)*(4*S2 - u)^3 = 16*S2^4 + u*(64*S2 - 48*u)*S2^2 + 2*u^3*S2 + 2*u^4 > 0!
    -- Even easier: compute both sides in powers of u and S2!
    let s4 := sq (sq S2)
    let s3 := u * (S2 * sq S2)
    let s2 := sq u * sq S2
    let s1 := (u * sq u) * S2
    let s0 := sq (sq u)
    have hQ2 : sq Q = ofNatK K 400 * s4 - ofNatK K 160 * s3 - ofNatK K 24 * s2 + ofNatK K 8 * s1 + s0 := by
      -- Q = (20*S2^2 - 4*u*S2) - u^2
      unfold Q
      rw [sq_sub, sq_sub]
      have ha : sq (ofNatK K 20 * sq S2) = ofNatK K 400 * s4 := by
        unfold s4; unfold sq; rw [mul4_comm (ofNatK K 20) (S2 * S2), ← ofNatK_mul]
      have hb : sq (ofNatK K 4 * (u * S2)) = ofNatK K 16 * s2 := by
        unfold s2; unfold sq; rw [mul4_comm (ofNatK K 4) (u * S2), ← ofNatK_mul, mul4_comm u S2 u S2]
      have hc : ofNatK K 2 * (ofNatK K 20 * sq S2 * (ofNatK K 4 * (u * S2))) = ofNatK K 160 * s3 := by
        unfold s3
        rw [mul4_comm (ofNatK K 20) (sq S2) (ofNatK K 4) (u * S2), ← F.mul_assoc (ofNatK K 2),
            ← ofNatK_mul, ← ofNatK_mul, F.mul_comm (sq S2) (u * S2), F.mul_assoc u S2 (sq S2)]
      have hd : ofNatK K 2 * ((ofNatK K 20 * sq S2 - ofNatK K 4 * (u * S2)) * sq u) =
          ofNatK K 40 * s2 - ofNatK K 8 * s1 := by
        rw [sub_mul, mul_sub]
        congr 1
        · unfold s2; rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
            F.mul_assoc (ofNatK K 40), F.mul_comm (sq S2) (sq u)]
        · unfold s1; rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
            F.mul_assoc (ofNatK K 8), F.mul_assoc u S2 (sq u), F.mul_comm S2 (sq u),
            ← F.mul_assoc u (sq u) S2]
      rw [ha, hb, hc, hd]
      -- Now: (400*s4 + 16*s2 - 160*s3) + s0 - (40*s2 - 8*s1) = 400*s4 - 160*s3 - 24*s2 + 8*s1 + s0
      have h40 : ofNatK K 40 * s2 = ofNatK K 16 * s2 + ofNatK K 24 * s2 := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h40]
      let P0 := ofNatK K 400 * s4
      let P1 := ofNatK K 160 * s3
      let P2a := ofNatK K 16 * s2
      let P2b := ofNatK K 24 * s2
      let P3 := ofNatK K 8 * s1
      change P0 + P2a - P1 + s0 - (P2a + P2b - P3) = P0 - P1 - P2b + P3 + s0
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_assoc P0 P2a (-P1), F.add_comm P2a (-P1), ← F.add_assoc P0 (-P1) P2a,
          F.add_assoc (P0 + -P1) P2a s0, F.add_comm P2a s0, ← F.add_assoc (P0 + -P1) s0 P2a,
          F.add_assoc (P0 + -P1 + s0) P2a ((-P2a + -P2b) + P3),
          ← F.add_assoc P2a (-P2a + -P2b) P3, ← F.add_assoc P2a (-P2a) (-P2b),
          F.add_neg_cancel, F.zero_add,
          F.add_assoc (P0 + -P1) s0 (-P2b + P3), F.add_comm s0 (-P2b + P3),
          ← F.add_assoc (P0 + -P1) (-P2b + P3) s0, ← F.add_assoc (P0 + -P1) (-P2b) P3]
    have hP3 : (ofNatK K 6 * S2 + u) * ((ofNatK K 4 * S2 - u) * sq (ofNatK K 4 * S2 - u)) =
        ofNatK K 384 * s4 - ofNatK K 224 * s3 + ofNatK K 24 * s2 + ofNatK K 6 * s1 - s0 := by
      -- First expand (4*S2 - u)^3 = 64*S2^3 - 48*u*S2^2 + 12*u^2*S2 - u^3
      have hcub : (ofNatK K 4 * S2 - u) * sq (ofNatK K 4 * S2 - u) =
          ofNatK K 64 * (S2 * sq S2) - ofNatK K 48 * (u * sq S2) + ofNatK K 12 * (sq u * S2) - u * sq u := by
        rw [sq_sub]
        have h4S : sq (ofNatK K 4 * S2) = ofNatK K 16 * sq S2 := by
          unfold sq; rw [mul4_comm (ofNatK K 4) S2, ← ofNatK_mul]
        have h24u : ofNatK K 2 * (ofNatK K 4 * S2 * u) = ofNatK K 8 * (u * S2) := by
          rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
              F.mul_assoc (ofNatK K 8), F.mul_comm S2 u]
        rw [h4S, h24u, sub_mul, mul_sub, mul_sub, F.left_distrib, F.left_distrib]
        have t1 : ofNatK K 4 * S2 * (ofNatK K 16 * sq S2) = ofNatK K 64 * (S2 * sq S2) := by
          rw [mul4_comm (ofNatK K 4) S2 (ofNatK K 16) (sq S2), ← ofNatK_mul]
        have t2 : ofNatK K 4 * S2 * sq u = ofNatK K 4 * (sq u * S2) := by
          rw [F.mul_assoc (ofNatK K 4), F.mul_comm S2 (sq u)]
        have t3 : ofNatK K 4 * S2 * (ofNatK K 8 * (u * S2)) = ofNatK K 32 * (u * sq S2) := by
          unfold sq; rw [mul4_comm (ofNatK K 4) S2 (ofNatK K 8) (u * S2), ← ofNatK_mul,
              F.mul_comm S2 (u * S2), F.mul_assoc u S2 S2]
        have t4 : u * (ofNatK K 16 * sq S2) = ofNatK K 16 * (u * sq S2) := by
          rw [F.mul_comm u, F.mul_assoc (ofNatK K 16), F.mul_comm (sq S2) u]
        have t5 : u * (ofNatK K 8 * (u * S2)) = ofNatK K 8 * (sq u * S2) := by
          unfold sq; rw [F.mul_comm u, F.mul_assoc (ofNatK K 8), F.mul_comm (u * S2) u, ← F.mul_assoc u u S2]
        rw [t1, t2, t3, t4, t5]
        have h48 : ofNatK K 48 * (u * sq S2) = ofNatK K 32 * (u * sq S2) + ofNatK K 16 * (u * sq S2) := by
          rw [← right_distrib, ← ofNatK_add]
        have h12 : ofNatK K 12 * (sq u * S2) = ofNatK K 4 * (sq u * S2) + ofNatK K 8 * (sq u * S2) := by
          rw [← right_distrib, ← ofNatK_add]
        rw [h48, h12]
        let A := ofNatK K 64 * (S2 * sq S2)
        let B1 := ofNatK K 32 * (u * sq S2)
        let B2 := ofNatK K 16 * (u * sq S2)
        let C1 := ofNatK K 4 * (sq u * S2)
        let C2 := ofNatK K 8 * (sq u * S2)
        let D := u * sq u
        change A + C1 - B1 - (B2 + D - C2) = A - (B1 + B2) + (C1 + C2) - D
        simp only [F.sub_eq_add_neg, neg_add, neg_neg]
        rw [F.add_assoc A C1 (-B1), F.add_comm C1 (-B1), ← F.add_assoc A (-B1) C1,
            F.add_assoc (A + -B1) C1 ((-B2 + -D) + C2),
            F.add_assoc (-B2) (-D) C2, F.add_comm (-D) C2, ← F.add_assoc (-B2) C2 (-D),
            ← F.add_assoc C1 (-B2 + C2) (-D), F.add_comm (-B2) C2, ← F.add_assoc C1 C2 (-B2),
            F.add_comm (C1 + C2) (-B2), ← F.add_assoc (A + -B1) (-B2 + (C1 + C2)) (-D),
            ← F.add_assoc (A + -B1) (-B2) (C1 + C2), F.add_assoc A (-B1) (-B2)]
      rw [hcub, right_distrib, mul_sub, mul_sub, F.left_distrib, F.left_distrib, mul_sub, mul_sub]
      have m1 : ofNatK K 6 * S2 * (ofNatK K 64 * (S2 * sq S2)) = ofNatK K 384 * s4 := by
        unfold s4 sq; rw [mul4_comm (ofNatK K 6) S2 (ofNatK K 64) (S2 * (S2 * S2)), ← ofNatK_mul, F.mul_assoc S2 S2]
      have m2 : ofNatK K 6 * S2 * (ofNatK K 48 * (u * sq S2)) = ofNatK K 288 * s3 := by
        unfold s3; rw [mul4_comm (ofNatK K 6) S2 (ofNatK K 48) (u * sq S2), ← ofNatK_mul,
            F.mul_comm S2 (u * sq S2), F.mul_assoc u (sq S2) S2, F.mul_comm (sq S2) S2]
      have m3 : ofNatK K 6 * S2 * (ofNatK K 12 * (sq u * S2)) = ofNatK K 72 * s2 := by
        unfold s2 sq; rw [mul4_comm (ofNatK K 6) S2 (ofNatK K 12) (u * u * S2), ← ofNatK_mul,
            F.mul_comm S2 (u * u * S2), F.mul_assoc (u * u) S2 S2]
      have m4 : ofNatK K 6 * S2 * (u * sq u) = ofNatK K 6 * s1 := by
        unfold s1; rw [F.mul_assoc (ofNatK K 6), F.mul_comm S2 (u * sq u)]
      have m5 : u * (ofNatK K 64 * (S2 * sq S2)) = ofNatK K 64 * s3 := by
        unfold s3; rw [F.mul_comm u, F.mul_assoc (ofNatK K 64), F.mul_comm (S2 * sq S2) u]
      have m6 : u * (ofNatK K 48 * (u * sq S2)) = ofNatK K 48 * s2 := by
        unfold s2 sq; rw [F.mul_comm u, F.mul_assoc (ofNatK K 48), F.mul_comm (u * (S2 * S2)) u, ← F.mul_assoc u u]
      have m7 : u * (ofNatK K 12 * (sq u * S2)) = ofNatK K 12 * s1 := by
        unfold s1; rw [F.mul_comm u, F.mul_assoc (ofNatK K 12), F.mul_comm (sq u * S2) u, ← F.mul_assoc u (sq u) S2]
      have m8 : u * (u * sq u) = s0 := by
        unfold s0 sq; rw [← F.mul_assoc u u (u * u)]
      rw [m1, m2, m3, m4, m5, m6, m7, m8]
      -- (384*s4 - 288*s3 + 72*s2 - 6*s1) + (64*s3 - 48*s2 + 12*s1 - s0)
      -- = 384*s4 - 224*s3 + 24*s2 + 6*s1 - s0!
      have h288 : ofNatK K 288 * s3 = ofNatK K 224 * s3 + ofNatK K 64 * s3 := by
        rw [← right_distrib, ← ofNatK_add]
      have h72 : ofNatK K 72 * s2 = ofNatK K 24 * s2 + ofNatK K 48 * s2 := by
        rw [← right_distrib, ← ofNatK_add]
      have h12 : ofNatK K 12 * s1 = ofNatK K 6 * s1 + ofNatK K 6 * s1 := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h288, h72, h12]
      let A := ofNatK K 384 * s4
      let B1 := ofNatK K 224 * s3
      let B2 := ofNatK K 64 * s3
      let C1 := ofNatK K 24 * s2
      let C2 := ofNatK K 48 * s2
      let D := ofNatK K 6 * s1
      change A - (B1 + B2) + (C1 + C2) - D + (B2 - C2 + (D + D) - s0) = A - B1 + C1 + D - s0
      simp only [F.sub_eq_add_neg, neg_add]
      -- Cancel B2, C2, D:
      have hstep : (A + (-B1 + -B2) + (C1 + C2) + -D) + (B2 + -C2 + (D + D) + -s0) =
          (A + -B1 + C1 + D + -s0) := by
        -- Add B2 + C2 + D to both sides? Even simpler: group pairs!
        have hl : (A + (-B1 + -B2) + (C1 + C2) + -D) + (B2 + -C2 + (D + D) + -s0) =
            (A + -B1) + (-B2 + B2) + (C1 + (C2 + -C2)) + (-D + D + D) + -s0 := by
          -- Step-by-step associativity
          rw [← F.add_assoc (A + (-B1 + -B2) + (C1 + C2) + -D) (B2 + -C2 + (D + D)) (-s0)]
          congr 1
          rw [← F.add_assoc A (-B1) (-B2), F.add_assoc (A + -B1) (-B2) (C1 + C2),
              F.add_assoc (A + -B1) (-B2 + (C1 + C2)) (-D),
              F.add_assoc (A + -B1) (-B2 + (C1 + C2) + -D) (B2 + -C2 + (D + D)),
              F.add_assoc (A + -B1) (-B2 + B2) (C1 + (C2 + -C2)),
              F.add_assoc (A + -B1) (-B2 + B2 + (C1 + (C2 + -C2))) (-D + D + D)]
          congr 1
          rw [F.add_assoc (-B2) (C1 + C2) (-D),
              F.add_assoc B2 (-C2) (D + D),
              add4_comm (-B2) (C1 + C2 + -D) B2 (-C2 + (D + D)),
              F.add_assoc (-B2 + B2) (C1 + (C2 + -C2)) (-D + D + D)]
          congr 1
          rw [add4_comm (C1 + C2) (-D) (-C2) (D + D),
              F.add_assoc C1 C2 (-C2), ← F.add_assoc (-D) D D]
        rw [hl, neg_add_cancel, add_zero, F.add_neg_cancel, add_zero, neg_add_cancel, F.zero_add]
      exact hstep
    -- Now prove Q^2 - P3 = 16*s4 + (64*s3 - 48*s2) + 2*s1 + 2*s0 > 0!
    apply sub_pos.mp
    rw [hQ2, hP3]
    have h400 : ofNatK K 400 * s4 = ofNatK K 384 * s4 + ofNatK K 16 * s4 := by
      rw [← right_distrib, ← ofNatK_add]
    have h224 : ofNatK K 224 * s3 = ofNatK K 160 * s3 + ofNatK K 64 * s3 := by
      rw [← right_distrib, ← ofNatK_add]
    have h48 : ofNatK K 48 * s2 = ofNatK K 24 * s2 + ofNatK K 24 * s2 := by
      rw [← right_distrib, ← ofNatK_add]
    have h8 : ofNatK K 8 * s1 = ofNatK K 6 * s1 + ofNatK K 2 * s1 := by
      rw [← right_distrib, ← ofNatK_add]
    have hdiff : (ofNatK K 400 * s4 - ofNatK K 160 * s3 - ofNatK K 24 * s2 + ofNatK K 8 * s1 + s0) -
        (ofNatK K 384 * s4 - ofNatK K 224 * s3 + ofNatK K 24 * s2 + ofNatK K 6 * s1 - s0) =
        ofNatK K 16 * s4 + (ofNatK K 64 * s3 - ofNatK K 48 * s2) + ofNatK K 2 * s1 + ofNatK K 2 * s0 := by
      rw [h400, h224, h48, h8, two_mul_eq_add s0]
      let A1 := ofNatK K 384 * s4
      let A2 := ofNatK K 16 * s4
      let B1 := ofNatK K 160 * s3
      let B2 := ofNatK K 64 * s3
      let C := ofNatK K 24 * s2
      let D1 := ofNatK K 6 * s1
      let D2 := ofNatK K 2 * s1
      change (A1 + A2 - B1 - C + (D1 + D2) + s0) - (A1 - (B1 + B2) + C + D1 - s0) =
          A2 + (B2 - (C + C)) + D2 + (s0 + s0)
      apply sub_eq_of_eq_add
      simp only [F.sub_eq_add_neg, neg_add]
      -- Both sides equal A1 + A2 - B1 - C + D1 + D2 + s0!
      have hR : A2 + (B2 + (-C + -C)) + D2 + (s0 + s0) + (A1 + (-B1 + -B2) + C + D1 + -s0) =
          A1 + A2 + -B1 + -C + (D1 + D2) + s0 := by
        rw [F.add_assoc (A2 + (B2 + (-C + -C)) + D2) (s0 + s0),
            F.add_comm (A1 + (-B1 + -B2) + C + D1) (-s0),
            ← F.add_assoc (s0 + s0) (-s0), F.add_assoc s0 s0 (-s0), F.add_neg_cancel, add_zero,
            F.add_comm s0 (A1 + (-B1 + -B2) + C + D1),
            ← F.add_assoc (A2 + (B2 + (-C + -C)) + D2) _ s0]
        congr 1
        rw [add4_comm (A2 + (B2 + (-C + -C))) D2 (A1 + (-B1 + -B2) + C) D1,
            F.add_comm D2 D1]
        congr 1
        rw [add4_comm A2 (B2 + (-C + -C)) (A1 + (-B1 + -B2)) C,
            F.add_comm A2 (A1 + (-B1 + -B2)), F.add_assoc A1 (-B1 + -B2) A2,
            F.add_comm (-B1 + -B2) A2, ← F.add_assoc A1 A2 (-B1 + -B2),
            F.add_assoc (A1 + A2) (-B1 + -B2),
            F.add_assoc B2 (-C + -C) C,
            F.add_assoc (-C) (-C) C, neg_add_cancel, add_zero,
            F.add_assoc (-B1) (-B2) (B2 + -C), ← F.add_assoc (-B2) B2 (-C),
            neg_add_cancel, F.zero_add, ← F.add_assoc (A1 + A2) (-B1) (-C)]
      rw [hR]
    rw [hdiff]
    have ht1 : 0 < ofNatK K 16 * s4 := mul_pos (ofNatK_pos (by decide)) (mul_pos (mul_pos hS2 hS2) (mul_pos hS2 hS2))
    have ht2 : 0 ≤ ofNatK K 64 * s3 - ofNatK K 48 * s2 := by
      apply sub_nonneg.mpr
      -- 48 * u^2 * S2^2 <= 64 * u * S2^3  <=>  48 * u <= 64 * S2 (since 5*u < 6*S2 => 48*u < 57.6*S2 < 64*S2!)
      have h48u : ofNatK K 48 * u ≤ ofNatK K 64 * S2 := by
        have h1 := mul_le_mul_of_nonneg_left (le_of_lt hu_hi) (ofNatK_nonneg 48)
        rw [← F.mul_assoc, ← ofNatK_mul, ← F.mul_assoc, ← ofNatK_mul] at h1
        have h2 : ofNatK K (48 * 6) * S2 ≤ ofNatK K (5 * 64) * S2 :=
          mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide)) (le_of_lt hS2)
        have h3 := F.le_trans _ _ _ h1 h2
        have hL5 : ofNatK K (48 * 5) * u = ofNatK K 5 * (ofNatK K 48 * u) := by
          rw [← F.mul_assoc, ← ofNatK_mul, Nat.mul_comm]
        have hR5 : ofNatK K (5 * 64) * S2 = ofNatK K 5 * (ofNatK K 64 * S2) := by
          rw [← F.mul_assoc, ← ofNatK_mul]
        rw [hL5, hR5] at h3
        by_cases hlt : ofNatK K 64 * S2 < ofNatK K 48 * u
        · exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_left hlt (ofNatK_pos (by decide : 0 < 5))) h3)
        · exact le_of_not_lt hlt
      have hm : ofNatK K 48 * u * (u * sq S2) ≤ ofNatK K 64 * S2 * (u * sq S2) :=
        mul_le_mul_of_nonneg_right h48u (F.mul_nonneg _ _ (le_of_lt hu_pos) (sq_nonneg S2))
      have hL : ofNatK K 48 * u * (u * sq S2) = ofNatK K 48 * s2 := by
        unfold s2 sq; rw [F.mul_assoc (ofNatK K 48), ← F.mul_assoc u u (S2 * S2)]
      have hR : ofNatK K 64 * S2 * (u * sq S2) = ofNatK K 64 * s3 := by
        unfold s3; rw [F.mul_assoc (ofNatK K 64), F.mul_comm S2 (u * sq S2),
            F.mul_assoc u (sq S2) S2, F.mul_comm (sq S2) S2]
      rw [hL, hR] at hm; exact hm
    have ht3 : 0 ≤ ofNatK K 2 * s1 :=
      F.mul_nonneg _ _ (ofNatK_nonneg 2) (F.mul_nonneg _ _ (F.mul_nonneg _ _ (le_of_lt hu_pos) (sq_nonneg u)) (le_of_lt hS2))
    have ht4 : 0 ≤ ofNatK K 2 * s0 := F.mul_nonneg _ _ (ofNatK_nonneg 2) (sq_nonneg _)
    have h12 := add_lt_add_of_lt_of_le ht1 ht2
    rw [add_zero] at h12
    have h123 := add_lt_add_of_lt_of_le h12 ht3
    rw [add_zero] at h123
    have h1234 := add_lt_add_of_lt_of_le h123 ht4
    rw [add_zero] at h1234; exact h1234
  refine ⟨hL80_pos, ?_⟩
  have h10c : ofNatK K 10 * S2 - c = ofNatK K 6 * S2 + u := by
    rw [hc_eq]
    have h10 : ofNatK K 10 * S2 = ofNatK K 6 * S2 + ofNatK K 4 * S2 := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h10]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [← F.add_assoc (ofNatK K 6 * S2 + ofNatK K 4 * S2),
        F.add_assoc (ofNatK K 6 * S2) (ofNatK K 4 * S2) (-(ofNatK K 4 * S2)),
        F.add_neg_cancel, add_zero]
  have hR_eq : sq S2 * sq (ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2)) =
      ofNatK K 16 * sq Q := by
    have hsq_prod : sq S2 * sq (ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2)) =
        sq ((ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2)) * S2) := by
      unfold sq; rw [mul4_comm _ S2 _ S2, F.mul_comm (S2 * S2)]
    rw [hsq_prod, hL80_S2]
    unfold sq; rw [mul4_comm (ofNatK K 4) Q (ofNatK K 4) Q, ← ofNatK_mul]
  rw [hR_eq, h10c, hc_eq, F.mul_assoc (ofNatK K 16)]
  exact mul_lt_mul_of_pos_left hsq_lt (ofNatK_pos (by decide))

-- =========================================================================
-- Reusable Int-coefficient homogeneous polynomial engine (degree 2 & 4)
-- =========================================================================

def ofIntK (K : Type) [LinearOrderedField K] : Int → K
  | Int.ofNat n => ofNatK K n
  | Int.negSucc n => -ofNatK K (n + 1)

theorem ofIntK_neg (a : Int) : ofIntK K (-a) = -ofIntK K a := by
  cases a with
  | ofNat n =>
    cases n with
    | zero =>
      show ofNatK K 0 = -ofNatK K 0
      change (0 : K) = -(0 : K)
      have h : (0 : K) + -(0 : K) = (0 : K) + 0 := by rw [F.add_neg_cancel, add_zero]
      exact (add_left_cancel h).symm
    | succ m => rfl
  | negSucc m =>
    show ofNatK K (m + 1) = -(-ofNatK K (m + 1))
    rw [neg_neg]

theorem ofNatK_sub_eq {a b : Nat} (h : b ≤ a) : ofNatK K (a - b) = ofNatK K a - ofNatK K b := by
  apply (sub_eq_of_eq_add _).symm
  rw [← ofNatK_add, Nat.sub_add_cancel h]

theorem ofIntK_add (a b : Int) : ofIntK K (a + b) = ofIntK K a + ofIntK K b := by
  have hsub : ∀ m n : Nat, ofIntK K (Int.ofNat m + Int.negSucc n) = ofNatK K m + -ofNatK K (n + 1) := by
    intro m n
    by_cases h : n + 1 ≤ m
    · have heq : Int.ofNat m + Int.negSucc n = Int.ofNat (m - (n + 1)) := by
        change Int.subNatNat m (n + 1) = Int.ofNat (m - (n + 1))
        unfold Int.subNatNat
        have h0 : n + 1 - m = 0 := by omega
        rw [h0]
      rw [heq]; show ofNatK K (m - (n + 1)) = ofNatK K m + -ofNatK K (n + 1)
      rw [ofNatK_sub_eq h, F.sub_eq_add_neg]
    · have heq : Int.ofNat m + Int.negSucc n = Int.negSucc (n - m) := by
        change Int.subNatNat m (n + 1) = Int.negSucc (n - m)
        unfold Int.subNatNat
        have hpos : n + 1 - m = (n - m) + 1 := by omega
        rw [hpos]
      rw [heq]; show -ofNatK K (n - m + 1) = ofNatK K m + -ofNatK K (n + 1)
      have hnm : n - m + 1 = (n + 1) - m := by omega
      rw [hnm, ofNatK_sub_eq (by omega), F.sub_eq_add_neg, neg_add, neg_neg, F.add_comm]
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have heq : Int.ofNat m + Int.ofNat n = Int.ofNat (m + n) := rfl
      rw [heq]; exact ofNatK_add m n
    | negSucc n => exact hsub m n
  | negSucc m =>
    cases b with
    | ofNat n =>
      rw [Int.add_comm, hsub n m, F.add_comm]; rfl
    | negSucc n =>
      have heq : Int.negSucc m + Int.negSucc n = Int.negSucc (m + n + 1) := rfl
      rw [heq]; show -ofNatK K (m + n + 1 + 1) = -ofNatK K (m + 1) + -ofNatK K (n + 1)
      have hmn : m + n + 1 + 1 = (m + 1) + (n + 1) := by omega
      rw [hmn, ofNatK_add, neg_add]

theorem ofIntK_sub (a b : Int) : ofIntK K (a - b) = ofIntK K a - ofIntK K b := by
  have : a - b = a + (-b) := by omega
  rw [this, ofIntK_add, ofIntK_neg, F.sub_eq_add_neg]

theorem ofIntK_mul (a b : Int) : ofIntK K (a * b) = ofIntK K a * ofIntK K b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have heq : Int.ofNat m * Int.ofNat n = Int.ofNat (m * n) := rfl
      rw [heq]; exact ofNatK_mul m n
    | negSucc n =>
      have heq : Int.ofNat m * Int.negSucc n = -(Int.ofNat (m * (n + 1))) := by
        change Int.negOfNat (m * (n + 1)) = -(Int.ofNat (m * (n + 1))); rfl
      rw [heq, ofIntK_neg]; show -ofNatK K (m * (n + 1)) = ofNatK K m * (-ofNatK K (n + 1))
      rw [ofNatK_mul, mul_neg]
  | negSucc m =>
    cases b with
    | ofNat n =>
      have heq : Int.negSucc m * Int.ofNat n = -(Int.ofNat ((m + 1) * n)) := by
        change Int.negOfNat ((m + 1) * n) = -(Int.ofNat ((m + 1) * n)); rfl
      rw [heq, ofIntK_neg]; show -ofNatK K ((m + 1) * n) = (-ofNatK K (m + 1)) * ofNatK K n
      rw [ofNatK_mul, neg_mul]
    | negSucc n =>
      have heq : Int.negSucc m * Int.negSucc n = Int.ofNat ((m + 1) * (n + 1)) := rfl
      rw [heq]; show ofNatK K ((m + 1) * (n + 1)) = (-ofNatK K (m + 1)) * (-ofNatK K (n + 1))
      rw [ofNatK_mul, neg_mul_neg]

def evalP2 (a b c : Int) (u S2 : K) : K :=
  ofIntK K a * sq S2 + ofIntK K b * (u * S2) + ofIntK K c * sq u

def evalP4 (a0 a1 a2 a3 a4 : Int) (u S2 : K) : K :=
  ofIntK K a0 * sq (sq S2) + ofIntK K a1 * (u * (S2 * sq S2)) +
  ofIntK K a2 * (sq u * sq S2) + ofIntK K a3 * ((u * sq u) * S2) +
  ofIntK K a4 * sq (sq u)

theorem evalP4_add (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Int) (u S2 : K) :
    evalP4 a0 a1 a2 a3 a4 u S2 + evalP4 b0 b1 b2 b3 b4 u S2 =
    evalP4 (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) (a4 + b4) u S2 := by
  unfold evalP4
  simp only [ofIntK_add, right_distrib]
  let A0 := ofIntK K a0 * sq (sq S2); let B0 := ofIntK K b0 * sq (sq S2)
  let A1 := ofIntK K a1 * (u * (S2 * sq S2)); let B1 := ofIntK K b1 * (u * (S2 * sq S2))
  let A2 := ofIntK K a2 * (sq u * sq S2); let B2 := ofIntK K b2 * (sq u * sq S2)
  let A3 := ofIntK K a3 * ((u * sq u) * S2); let B3 := ofIntK K b3 * ((u * sq u) * S2)
  let A4 := ofIntK K a4 * sq (sq u); let B4 := ofIntK K b4 * sq (sq u)
  change (A0 + A1 + A2 + A3 + A4) + (B0 + B1 + B2 + B3 + B4) =
      (A0 + B0) + (A1 + B1) + (A2 + B2) + (A3 + B3) + (A4 + B4)
  rw [add4_comm (A0 + A1 + A2 + A3) A4 (B0 + B1 + B2 + B3) B4]
  congr 1
  rw [add4_comm (A0 + A1 + A2) A3 (B0 + B1 + B2) B3]
  congr 1
  rw [add4_comm (A0 + A1) A2 (B0 + B1) B2]
  congr 1
  exact add4_comm A0 A1 B0 B1

theorem evalP4_sub (a0 a1 a2 a3 a4 b0 b1 b2 b3 b4 : Int) (u S2 : K) :
    evalP4 a0 a1 a2 a3 a4 u S2 - evalP4 b0 b1 b2 b3 b4 u S2 =
    evalP4 (a0 - b0) (a1 - b1) (a2 - b2) (a3 - b3) (a4 - b4) u S2 := by
  apply sub_eq_of_eq_add
  rw [evalP4_add]
  have h0 : a0 - b0 + b0 = a0 := by omega
  have h1 : a1 - b1 + b1 = a1 := by omega
  have h2 : a2 - b2 + b2 = a2 := by omega
  have h3 : a3 - b3 + b3 = a3 := by omega
  have h4 : a4 - b4 + b4 = a4 := by omega
  rw [h0, h1, h2, h3, h4]

theorem evalP2_sq (a b c : Int) (u S2 : K) :
    sq (evalP2 a b c u S2) = evalP4 (a * a) (2 * a * b) (b * b + 2 * a * c) (2 * b * c) (c * c) u S2 := by
  unfold evalP2 evalP4
  rw [sq_add, sq_add]
  have t0 : sq (ofIntK K a * sq S2) = ofIntK K (a * a) * sq (sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K a) (S2 * S2), ← ofIntK_mul]
  have t1 : sq (ofIntK K b * (u * S2)) = ofIntK K (b * b) * (sq u * sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K b) (u * S2), ← ofIntK_mul, mul4_comm u S2 u S2]
  have t2 : sq (ofIntK K c * sq u) = ofIntK K (c * c) * sq (sq u) := by
    unfold sq; rw [mul4_comm (ofIntK K c) (u * u), ← ofIntK_mul]
  have t3 : ofIntK K 2 * (ofIntK K a * sq S2 * (ofIntK K b * (u * S2))) =
      ofIntK K (2 * a * b) * (u * (S2 * sq S2)) := by
    rw [mul4_comm (ofIntK K a) (sq S2) (ofIntK K b) (u * S2), ← F.mul_assoc (ofIntK K 2),
        ← ofIntK_mul, ← ofIntK_mul, Int.mul_assoc, F.mul_comm (sq S2) (u * S2), F.mul_assoc u S2 (sq S2)]
  have t4 : ofIntK K 2 * ((ofIntK K a * sq S2 + ofIntK K b * (u * S2)) * (ofIntK K c * sq u)) =
      ofIntK K (2 * a * c) * (sq u * sq S2) + ofIntK K (2 * b * c) * ((u * sq u) * S2) := by
    rw [right_distrib, F.left_distrib]
    congr 1
    · rw [mul4_comm (ofIntK K a) (sq S2) (ofIntK K c) (sq u), ← F.mul_assoc (ofIntK K 2),
          ← ofIntK_mul, ← ofIntK_mul, Int.mul_assoc, F.mul_comm (sq S2) (sq u)]
    · rw [mul4_comm (ofIntK K b) (u * S2) (ofIntK K c) (sq u), ← F.mul_assoc (ofIntK K 2),
          ← ofIntK_mul, ← ofIntK_mul, Int.mul_assoc, F.mul_assoc u S2 (sq u), F.mul_comm S2 (sq u),
          ← F.mul_assoc u (sq u) S2]
  have h2eq : ofNatK K 2 = ofIntK K 2 := rfl
  rw [h2eq] at *
  rw [t0, t1, t2, t3, t4, ofIntK_add, right_distrib]
  let X0 := ofIntK K (a * a) * sq (sq S2)
  let X1 := ofIntK K (2 * a * b) * (u * (S2 * sq S2))
  let X2a := ofIntK K (b * b) * (sq u * sq S2)
  let X2b := ofIntK K (2 * a * c) * (sq u * sq S2)
  let X3 := ofIntK K (2 * b * c) * ((u * sq u) * S2)
  let X4 := ofIntK K (c * c) * sq (sq u)
  change X0 + X2a + X1 + X4 + (X2b + X3) = X0 + X1 + (X2a + X2b) + X3 + X4
  rw [F.add_assoc X0 X2a X1, F.add_comm X2a X1, ← F.add_assoc X0 X1 X2a,
      F.add_assoc (X0 + X1 + X2a) X4 (X2b + X3), F.add_comm X4 (X2b + X3),
      ← F.add_assoc (X0 + X1 + X2a) (X2b + X3) X4,
      ← F.add_assoc (X0 + X1 + X2a) X2b X3, F.add_assoc (X0 + X1) X2a X2b]

theorem evalP1_mul_cube (p q r s : Int) (u S2 : K) :
    (ofIntK K p * S2 + ofIntK K q * u) *
      ((ofIntK K r * S2 + ofIntK K s * u) * sq (ofIntK K r * S2 + ofIntK K s * u)) =
    evalP4 (p * r * r * r) (3 * p * r * r * s + q * r * r * r)
      (3 * p * r * s * s + 3 * q * r * r * s) (p * s * s * s + 3 * q * r * s * s)
      (q * s * s * s) u S2 := by
  have h2eq : ofNatK K 2 = ofIntK K 2 := rfl
  have hcub : (ofIntK K r * S2 + ofIntK K s * u) * sq (ofIntK K r * S2 + ofIntK K s * u) =
      ofIntK K (r * r * r) * (S2 * sq S2) + ofIntK K (3 * r * r * s) * (u * sq S2) +
      ofIntK K (3 * r * s * s) * (sq u * S2) + ofIntK K (s * s * s) * (u * sq u) := by
    rw [sq_add, h2eq]
    have ha : sq (ofIntK K r * S2) = ofIntK K (r * r) * sq S2 := by
      unfold sq; rw [mul4_comm (ofIntK K r) S2, ← ofIntK_mul]
    have hb : sq (ofIntK K s * u) = ofIntK K (s * s) * sq u := by
      unfold sq; rw [mul4_comm (ofIntK K s) u, ← ofIntK_mul]
    have hc : ofIntK K 2 * (ofIntK K r * S2 * (ofIntK K s * u)) = ofIntK K (2 * r * s) * (u * S2) := by
      rw [mul4_comm (ofIntK K r) S2 (ofIntK K s) u, ← F.mul_assoc (ofIntK K 2),
          ← ofIntK_mul, ← ofIntK_mul, Int.mul_assoc, F.mul_comm S2 u]
    rw [ha, hb, hc, right_distrib, F.left_distrib, F.left_distrib, F.left_distrib, F.left_distrib]
    have c1 : ofIntK K r * S2 * (ofIntK K (r * r) * sq S2) = ofIntK K (r * r * r) * (S2 * sq S2) := by
      rw [mul4_comm (ofIntK K r) S2 (ofIntK K (r * r)) (sq S2), ← ofIntK_mul, Int.mul_assoc]
    have c2 : ofIntK K r * S2 * (ofIntK K (s * s) * sq u) = ofIntK K (r * s * s) * (sq u * S2) := by
      rw [mul4_comm (ofIntK K r) S2 (ofIntK K (s * s)) (sq u), ← ofIntK_mul, Int.mul_assoc, F.mul_comm S2 (sq u)]
    have c3 : ofIntK K r * S2 * (ofIntK K (2 * r * s) * (u * S2)) = ofIntK K (2 * r * r * s) * (u * sq S2) := by
      unfold sq; rw [mul4_comm (ofIntK K r) S2 (ofIntK K (2 * r * s)) (u * S2), ← ofIntK_mul,
          F.mul_comm S2 (u * S2), F.mul_assoc u S2 S2]
      congr 1; congr 1
      rw [← Int.mul_assoc r (2 * r) s, ← Int.mul_assoc r 2 r, Int.mul_comm r 2]
    have c4 : ofIntK K s * u * (ofIntK K (r * r) * sq S2) = ofIntK K (r * r * s) * (u * sq S2) := by
      rw [mul4_comm (ofIntK K s) u (ofIntK K (r * r)) (sq S2), ← ofIntK_mul, Int.mul_comm s (r * r)]
    have c5 : ofIntK K s * u * (ofIntK K (s * s) * sq u) = ofIntK K (s * s * s) * (u * sq u) := by
      rw [mul4_comm (ofIntK K s) u (ofIntK K (s * s)) (sq u), ← ofIntK_mul, Int.mul_assoc]
    have c6 : ofIntK K s * u * (ofIntK K (2 * r * s) * (u * S2)) = ofIntK K (2 * r * s * s) * (sq u * S2) := by
      unfold sq; rw [mul4_comm (ofIntK K s) u (ofIntK K (2 * r * s)) (u * S2), ← ofIntK_mul,
          ← F.mul_assoc u u S2, Int.mul_comm s (2 * r * s)]
    rw [c1, c2, c3, c4, c5, c6]
    have h3a : ofIntK K (2 * r * r * s) * (u * sq S2) + ofIntK K (r * r * s) * (u * sq S2) =
        ofIntK K (3 * r * r * s) * (u * sq S2) := by
      rw [← right_distrib, ← ofIntK_add]; congr 1; congr 1
      rw [Int.mul_assoc 2 r r, Int.mul_assoc 3 r r, ← Int.add_mul (2 * (r * r)) (r * r) s]
      congr 1
      have h21 : (2 : Int) * (r * r) + (1 : Int) * (r * r) = (3 : Int) * (r * r) := by
        rw [← Int.add_mul]; rfl
      rw [Int.one_mul] at h21; exact h21
    have h3b : ofIntK K (r * s * s) * (sq u * S2) + ofIntK K (2 * r * s * s) * (sq u * S2) =
        ofIntK K (3 * r * s * s) * (sq u * S2) := by
      rw [← right_distrib, ← ofIntK_add]; congr 1; congr 1
      rw [Int.mul_assoc 2 r s, Int.mul_assoc 2 (r * s) s, Int.mul_assoc 3 r s, Int.mul_assoc 3 (r * s) s]
      have h12 : (1 : Int) * (r * s * s) + (2 : Int) * (r * s * s) = (3 : Int) * (r * s * s) := by
        rw [← Int.add_mul]; rfl
      rw [Int.one_mul] at h12; exact h12
    rw [← h3a, ← h3b]
    let A := ofIntK K (r * r * r) * (S2 * sq S2)
    let B1 := ofIntK K (2 * r * r * s) * (u * sq S2)
    let B2 := ofIntK K (r * r * s) * (u * sq S2)
    let C1 := ofIntK K (r * s * s) * (sq u * S2)
    let C2 := ofIntK K (2 * r * s * s) * (sq u * S2)
    let D := ofIntK K (s * s * s) * (u * sq u)
    change A + C1 + B1 + (B2 + D + C2) = A + (B1 + B2) + (C1 + C2) + D
    rw [F.add_assoc A C1 B1, F.add_comm C1 B1, ← F.add_assoc A B1 C1,
        F.add_assoc B2 D C2, F.add_comm D C2, ← F.add_assoc B2 C2 D,
        ← F.add_assoc (A + B1 + C1) (B2 + C2) D,
        F.add_assoc (A + B1) C1 (B2 + C2), F.add_comm B2 C2,
        ← F.add_assoc C1 C2 B2, F.add_comm (C1 + C2) B2,
        ← F.add_assoc (A + B1) B2 (C1 + C2), F.add_assoc A B1 B2]
  rw [hcub, right_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
      F.left_distrib, F.left_distrib, F.left_distrib]
  have d1 : ofIntK K p * S2 * (ofIntK K (r * r * r) * (S2 * sq S2)) = ofIntK K (p * r * r * r) * sq (sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K p) S2 (ofIntK K (r * r * r)) (S2 * (S2 * S2)), ← ofIntK_mul, F.mul_assoc S2 S2]
    congr 1; congr 1; rw [← Int.mul_assoc, ← Int.mul_assoc]
  have d2 : ofIntK K p * S2 * (ofIntK K (3 * r * r * s) * (u * sq S2)) = ofIntK K (3 * p * r * r * s) * (u * (S2 * sq S2)) := by
    rw [mul4_comm (ofIntK K p) S2 (ofIntK K (3 * r * r * s)) (u * sq S2), ← ofIntK_mul,
        F.mul_comm S2 (u * sq S2), F.mul_assoc u (sq S2) S2, F.mul_comm (sq S2) S2]
    congr 1; congr 1
    rw [← Int.mul_assoc p (3 * r * r) s, ← Int.mul_assoc p (3 * r) r, ← Int.mul_assoc p 3 r, Int.mul_comm p 3]
  have d3 : ofIntK K p * S2 * (ofIntK K (3 * r * s * s) * (sq u * S2)) = ofIntK K (3 * p * r * s * s) * (sq u * sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K p) S2 (ofIntK K (3 * r * s * s)) (u * u * S2), ← ofIntK_mul,
        F.mul_comm S2 (u * u * S2), F.mul_assoc (u * u) S2 S2]
    congr 1; congr 1
    rw [← Int.mul_assoc p (3 * r * s) s, ← Int.mul_assoc p (3 * r) s, ← Int.mul_assoc p 3 r, Int.mul_comm p 3]
  have d4 : ofIntK K p * S2 * (ofIntK K (s * s * s) * (u * sq u)) = ofIntK K (p * s * s * s) * ((u * sq u) * S2) := by
    rw [mul4_comm (ofIntK K p) S2 (ofIntK K (s * s * s)) (u * sq u), ← ofIntK_mul, F.mul_comm S2 (u * sq u)]
    congr 1; congr 1; rw [← Int.mul_assoc, ← Int.mul_assoc]
  have d5 : ofIntK K q * u * (ofIntK K (r * r * r) * (S2 * sq S2)) = ofIntK K (q * r * r * r) * (u * (S2 * sq S2)) := by
    rw [mul4_comm (ofIntK K q) u (ofIntK K (r * r * r)) (S2 * sq S2), ← ofIntK_mul]
    congr 1; congr 1; rw [← Int.mul_assoc, ← Int.mul_assoc]
  have d6 : ofIntK K q * u * (ofIntK K (3 * r * r * s) * (u * sq S2)) = ofIntK K (3 * q * r * r * s) * (sq u * sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K q) u (ofIntK K (3 * r * r * s)) (u * (S2 * S2)), ← ofIntK_mul, ← F.mul_assoc u u]
    congr 1; congr 1
    rw [← Int.mul_assoc q (3 * r * r) s, ← Int.mul_assoc q (3 * r) r, ← Int.mul_assoc q 3 r, Int.mul_comm q 3]
  have d7 : ofIntK K q * u * (ofIntK K (3 * r * s * s) * (sq u * S2)) = ofIntK K (3 * q * r * s * s) * ((u * sq u) * S2) := by
    rw [mul4_comm (ofIntK K q) u (ofIntK K (3 * r * s * s)) (sq u * S2), ← ofIntK_mul, ← F.mul_assoc u (sq u) S2]
    congr 1; congr 1
    rw [← Int.mul_assoc q (3 * r * s) s, ← Int.mul_assoc q (3 * r) s, ← Int.mul_assoc q 3 r, Int.mul_comm q 3]
  have d8 : ofIntK K q * u * (ofIntK K (s * s * s) * (u * sq u)) = ofIntK K (q * s * s * s) * sq (sq u) := by
    unfold sq; rw [mul4_comm (ofIntK K q) u (ofIntK K (s * s * s)) (u * (u * u)), ← ofIntK_mul, ← F.mul_assoc u u]
    congr 1; congr 1; rw [← Int.mul_assoc, ← Int.mul_assoc]
  rw [d1, d2, d3, d4, d5, d6, d7, d8]
  unfold evalP4
  simp only [ofIntK_add, right_distrib]
  let A0 := ofIntK K (p * r * r * r) * sq (sq S2)
  let A1 := ofIntK K (3 * p * r * r * s) * (u * (S2 * sq S2))
  let B1 := ofIntK K (q * r * r * r) * (u * (S2 * sq S2))
  let A2 := ofIntK K (3 * p * r * s * s) * (sq u * sq S2)
  let B2 := ofIntK K (3 * q * r * r * s) * (sq u * sq S2)
  let A3 := ofIntK K (p * s * s * s) * ((u * sq u) * S2)
  let B3 := ofIntK K (3 * q * r * s * s) * ((u * sq u) * S2)
  let B4 := ofIntK K (q * s * s * s) * sq (sq u)
  change A0 + A1 + A2 + A3 + (B1 + B2 + B3 + B4) = A0 + (A1 + B1) + (A2 + B2) + (A3 + B3) + B4
  rw [← F.add_assoc (A0 + A1 + A2 + A3) (B1 + B2 + B3) B4]
  congr 1
  rw [add4_comm (A0 + A1 + A2) A3 (B1 + B2) B3]
  congr 1
  rw [add4_comm (A0 + A1) A2 B1 B2, F.add_assoc A0 A1 B1]

theorem evalP4_scale (k a0 a1 a2 a3 a4 : Int) (u S2 : K) :
    ofIntK K k * evalP4 a0 a1 a2 a3 a4 u S2 =
    evalP4 (k * a0) (k * a1) (k * a2) (k * a3) (k * a4) u S2 := by
  unfold evalP4
  simp only [F.left_distrib, ← F.mul_assoc (ofIntK K k), ← ofIntK_mul]

theorem evalP2_lincomb (p q a b c d e f : Int) (u S2 : K) :
    ofIntK K p * evalP2 a b c u S2 + ofIntK K q * evalP2 d e f u S2 =
    evalP2 (p * a + q * d) (p * b + q * e) (p * c + q * f) u S2 := by
  unfold evalP2
  simp only [F.left_distrib, ← F.mul_assoc (ofIntK K p), ← F.mul_assoc (ofIntK K q), ← ofIntK_mul,
      ofIntK_add, right_distrib]
  let A1 := ofIntK K (p * a) * sq S2; let B1 := ofIntK K (p * b) * (u * S2); let C1 := ofIntK K (p * c) * sq u
  let A2 := ofIntK K (q * d) * sq S2; let B2 := ofIntK K (q * e) * (u * S2); let C2 := ofIntK K (q * f) * sq u
  change (A1 + B1 + C1) + (A2 + B2 + C2) = (A1 + A2) + (B1 + B2) + (C1 + C2)
  rw [add4_comm (A1 + B1) C1 (A2 + B2) C2]
  congr 1
  exact add4_comm A1 B1 A2 B2

theorem evalP2_mul (a b c d e f : Int) (u S2 : K) :
    evalP2 a b c u S2 * evalP2 d e f u S2 =
    evalP4 (a * d) (a * e + b * d) (a * f + b * e + c * d) (b * f + c * e) (c * f) u S2 := by
  unfold evalP2 evalP4
  rw [right_distrib, right_distrib, F.left_distrib, F.left_distrib, F.left_distrib,
      F.left_distrib, F.left_distrib, F.left_distrib]
  have m1 : ofIntK K a * sq S2 * (ofIntK K d * sq S2) = ofIntK K (a * d) * sq (sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K a) (S2 * S2), ← ofIntK_mul]
  have m2 : ofIntK K a * sq S2 * (ofIntK K e * (u * S2)) = ofIntK K (a * e) * (u * (S2 * sq S2)) := by
    rw [mul4_comm (ofIntK K a) (sq S2) (ofIntK K e) (u * S2), ← ofIntK_mul,
        F.mul_comm (sq S2) (u * S2), F.mul_assoc u S2 (sq S2)]
  have m3 : ofIntK K a * sq S2 * (ofIntK K f * sq u) = ofIntK K (a * f) * (sq u * sq S2) := by
    rw [mul4_comm (ofIntK K a) (sq S2) (ofIntK K f) (sq u), ← ofIntK_mul, F.mul_comm (sq S2) (sq u)]
  have m4 : ofIntK K b * (u * S2) * (ofIntK K d * sq S2) = ofIntK K (b * d) * (u * (S2 * sq S2)) := by
    rw [mul4_comm (ofIntK K b) (u * S2) (ofIntK K d) (sq S2), ← ofIntK_mul, F.mul_assoc u S2 (sq S2)]
  have m5 : ofIntK K b * (u * S2) * (ofIntK K e * (u * S2)) = ofIntK K (b * e) * (sq u * sq S2) := by
    unfold sq; rw [mul4_comm (ofIntK K b) (u * S2) (ofIntK K e) (u * S2), ← ofIntK_mul, mul4_comm u S2 u S2]
  have m6 : ofIntK K b * (u * S2) * (ofIntK K f * sq u) = ofIntK K (b * f) * ((u * sq u) * S2) := by
    rw [mul4_comm (ofIntK K b) (u * S2) (ofIntK K f) (sq u), ← ofIntK_mul,
        F.mul_assoc u S2 (sq u), F.mul_comm S2 (sq u), ← F.mul_assoc u (sq u) S2]
  have m7 : ofIntK K c * sq u * (ofIntK K d * sq S2) = ofIntK K (c * d) * (sq u * sq S2) := by
    rw [mul4_comm (ofIntK K c) (sq u) (ofIntK K d) (sq S2), ← ofIntK_mul]
  have m8 : ofIntK K c * sq u * (ofIntK K e * (u * S2)) = ofIntK K (c * e) * ((u * sq u) * S2) := by
    rw [mul4_comm (ofIntK K c) (sq u) (ofIntK K e) (u * S2), ← ofIntK_mul,
        ← F.mul_assoc (sq u) u S2, F.mul_comm (sq u) u]
  have m9 : ofIntK K c * sq u * (ofIntK K f * sq u) = ofIntK K (c * f) * sq (sq u) := by
    unfold sq; rw [mul4_comm (ofIntK K c) (u * u), ← ofIntK_mul]
  rw [m1, m2, m3, m4, m5, m6, m7, m8, m9]
  simp only [ofIntK_add, right_distrib]
  let X0 := ofIntK K (a * d) * sq (sq S2)
  let X1a := ofIntK K (a * e) * (u * (S2 * sq S2))
  let X1b := ofIntK K (b * d) * (u * (S2 * sq S2))
  let X2a := ofIntK K (a * f) * (sq u * sq S2)
  let X2b := ofIntK K (b * e) * (sq u * sq S2)
  let X2c := ofIntK K (c * d) * (sq u * sq S2)
  let X3a := ofIntK K (b * f) * ((u * sq u) * S2)
  let X3b := ofIntK K (c * e) * ((u * sq u) * S2)
  let X4 := ofIntK K (c * f) * sq (sq u)
  change (X0 + X1a + X2a + (X1b + X2b + X3a)) + (X2c + X3b + X4) =
      X0 + (X1a + X1b) + (X2a + X2b + X2c) + (X3a + X3b) + X4
  have h1 : (X0 + X1a + X2a) + (X1b + X2b + X3a) = X0 + (X1a + X1b) + (X2a + X2b) + X3a := by
    rw [← F.add_assoc (X0 + X1a + X2a) (X1b + X2b) X3a]
    congr 1
    rw [add4_comm (X0 + X1a) X2a X1b X2b, F.add_assoc X0 X1a X1b]
  rw [h1, ← F.add_assoc (X0 + (X1a + X1b) + (X2a + X2b) + X3a) (X2c + X3b) X4]
  congr 1
  rw [add4_comm (X0 + (X1a + X1b) + (X2a + X2b)) X3a X2c X3b,
      F.add_assoc (X0 + (X1a + X1b)) (X2a + X2b) X2c]

-- Helper 5d.8: Degree-4 polynomial positivity for k0 >= 2 at n = 9
-- For 12*S2 < 5*c and c < 4*S2, L72 = 40*c - 40*S2 - 3*c^2/S2 satisfies:
--   0 < L72  AND  16 * (9*S2 - c) * c^3 < S2^2 * L72^2.
theorem k0_ge2_n9_poly (c S2 : K) (hS2 : 0 < S2)
    (hc_lo : ofNatK K 12 * S2 < ofNatK K 5 * c) (hc_hi : c < ofNatK K 4 * S2) :
    let L72 := ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2)
    0 < L72 ∧ ofNatK K 16 * (ofNatK K 9 * S2 - c) * (c * sq c) < sq S2 * sq L72 := by
  have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
  have hS4_pos : 0 < sq (sq S2) := mul_pos (mul_pos hS2 hS2) (mul_pos hS2 hS2)
  -- Express L72 * S2 as evalP2 in (u, S2) where u = 4*S2 - c (0 < u < 8/5*S2):
  let u := ofNatK K 4 * S2 - c
  have hu_pos : 0 < u := sub_pos.mpr hc_hi
  have hu_hi : ofNatK K 5 * u < ofNatK K 8 * S2 := by
    unfold u; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
    apply sub_pos.mp
    have heq : ofNatK K 8 * S2 - (ofNatK K (5 * 4) * S2 - ofNatK K 5 * c) = ofNatK K 5 * c - ofNatK K 12 * S2 := by
      have h54 : ofNatK K (5 * 4) * S2 = ofNatK K 8 * S2 + ofNatK K 12 * S2 := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h54]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [← F.add_assoc (ofNatK K 8 * S2), ← F.add_assoc (ofNatK K 8 * S2),
          F.add_neg_cancel, F.zero_add, F.add_comm]
    rw [heq]; exact sub_pos.mpr hc_lo
  have hu_lt2 : u < ofNatK K 2 * S2 := by
    have h8_lt10 : ofNatK K 8 * S2 < ofNatK K 10 * S2 :=
      mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide)) hS2
    have h10 : ofNatK K 10 * S2 = ofNatK K 5 * (ofNatK K 2 * S2) := by rw [← F.mul_assoc, ← ofNatK_mul]
    have hlt := lt_trans hu_hi h8_lt10
    rw [h10] at hlt
    by_cases hle : ofNatK K 2 * S2 ≤ u
    · exact False.elim (not_le_of_lt hlt (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 5)))
    · exact lt_of_not_le hle
  have hc_eq : c = ofNatK K 4 * S2 - u := by
    unfold u; simp only [F.sub_eq_add_neg, neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  have hL72_S2 : (ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2)) * S2 =
      evalP2 72 (-16) (-3) u S2 := by
    unfold evalP2
    change (ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2)) * S2 =
      ofNatK K 72 * sq S2 + -(ofNatK K 16) * (u * S2) + -(ofNatK K 3) * sq u
    rw [sub_mul, sub_mul, F.mul_assoc (ofNatK K 3), div_mul_cancel hS2_ne, hc_eq, sq_sub]
    have h4S : sq (ofNatK K 4 * S2) = ofNatK K 16 * sq S2 := by
      unfold sq; rw [mul4_comm (ofNatK K 4) S2, ← ofNatK_mul]
    have h24u : ofNatK K 2 * (ofNatK K 4 * S2 * u) = ofNatK K 8 * (u * S2) := by
      rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
          F.mul_assoc (ofNatK K 8), F.mul_comm S2 u]
    rw [h4S, h24u, mul_sub (ofNatK K 40), sub_mul, mul_sub (ofNatK K 3), F.left_distrib (ofNatK K 3)]
    have h160 : ofNatK K 40 * (ofNatK K 4 * S2) * S2 = ofNatK K 160 * sq S2 := by
      unfold sq; rw [← F.mul_assoc (ofNatK K 40), ← ofNatK_mul, F.mul_assoc (ofNatK K 160)]
    have h40S : ofNatK K 40 * S2 * S2 = ofNatK K 40 * sq S2 := by unfold sq; rw [F.mul_assoc]
    have h40u : ofNatK K 40 * u * S2 = ofNatK K 40 * (u * S2) := F.mul_assoc _ _ _
    have h48S : ofNatK K 3 * (ofNatK K 16 * sq S2) = ofNatK K 48 * sq S2 := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have h24u' : ofNatK K 3 * (ofNatK K 8 * (u * S2)) = ofNatK K 24 * (u * S2) := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    rw [h160, h40S, h40u, h48S, h24u']
    apply sub_eq_of_eq_add; apply sub_eq_of_eq_add
    have h160_eq : ofNatK K 160 * sq S2 = ofNatK K 72 * sq S2 + ofNatK K 48 * sq S2 + ofNatK K 40 * sq S2 := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
    have h40_eq : ofNatK K 40 * (u * S2) = ofNatK K 16 * (u * S2) + ofNatK K 24 * (u * S2) := by
      rw [← right_distrib, ← ofNatK_add]
    rw [h160_eq, h40_eq, neg_mul, neg_mul]
    let A := ofNatK K 72 * sq S2; let B := ofNatK K 48 * sq S2; let C := ofNatK K 40 * sq S2
    let D := ofNatK K 16 * (u * S2); let E := ofNatK K 24 * (u * S2); let G := ofNatK K 3 * sq u
    change A + B + C - (D + E) = A + -D + -G + (B + G - E) + C
    simp only [F.sub_eq_add_neg, neg_add]
    rw [F.add_assoc (A + -D) (-G) (B + G + -E),
        F.add_comm B G, F.add_assoc G B (-E), ← F.add_assoc (-G) G (B + -E),
        neg_add_cancel, F.zero_add,
        add4_comm A (-D) B (-E), F.add_assoc (A + B) (-D + -E) C,
        F.add_comm (-D + -E) C, ← F.add_assoc (A + B) C (-D + -E)]
  -- Part 1: L72 > 0 (since 16*u*S2 + 3*u^2 < 32*S2^2 + 12*S2^2 = 44*S2^2 < 72*S2^2)
  have hL72_pos : 0 < ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2) := by
    have hpos_prod : 0 < evalP2 72 (-16) (-3) u S2 := by
      unfold evalP2
      change 0 < ofNatK K 72 * sq S2 + -(ofNatK K 16) * (u * S2) + -(ofNatK K 3) * sq u
      rw [neg_mul, neg_mul]
      have h1 : ofNatK K 16 * (u * S2) < ofNatK K 32 * sq S2 := by
        unfold sq
        have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hu_lt2 hS2) (ofNatK_pos (by decide : 0 < 16))
        rw [← F.mul_assoc (ofNatK K 16) (ofNatK K 2 * S2), ← F.mul_assoc (ofNatK K 16) (ofNatK K 2),
            ← ofNatK_mul, F.mul_assoc (ofNatK K 32)] at h; exact h
      have h2 : ofNatK K 3 * sq u < ofNatK K 12 * sq S2 := by
        unfold sq
        have hu2 : u * u < ofNatK K 4 * (S2 * S2) := by
          have h := lt_trans (mul_lt_mul_of_pos_left hu_lt2 hu_pos)
            (mul_lt_mul_of_pos_right hu_lt2 (mul_pos (ofNatK_pos (by decide)) hS2))
          rw [mul4_comm (ofNatK K 2) S2 (ofNatK K 2) S2, ← ofNatK_mul] at h; exact h
        have h := mul_lt_mul_of_pos_left hu2 (ofNatK_pos (by decide : 0 < 3))
        rw [← F.mul_assoc (ofNatK K 3) (ofNatK K 4), ← ofNatK_mul] at h; exact h
      have hlt := lt_trans (add_lt_add h1 h2)
        (by rw [← right_distrib, ← ofNatK_add]; exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide)) (mul_pos hS2 hS2) :
          ofNatK K 32 * sq S2 + ofNatK K 12 * sq S2 < ofNatK K 72 * sq S2)
      have hsub := sub_pos.mpr hlt
      simp only [F.sub_eq_add_neg, neg_add, ← F.add_assoc] at hsub; exact hsub
    by_cases hle : ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2) ≤ 0
    · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hS2)
      rw [zero_mul, hL72_S2] at h; exact False.elim (not_le_of_lt hpos_prod h)
    · exact lt_of_not_le hle
  refine ⟨hL72_pos, ?_⟩
  -- Part 2: sq (L72 * S2) - 16 * (9*S2 - c) * c^3 = evalP4 64 512 (-368) (-16) 25 u S2 > 0!
  have hsq_eq : sq S2 * sq (ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2)) =
      sq (evalP2 72 (-16) (-3) u S2) := by
    rw [← hL72_S2]; unfold sq; rw [mul4_comm _ S2 _ S2, F.mul_comm (S2 * S2)]
  have h9c : ofNatK K 9 * S2 - c = ofIntK K 5 * S2 + ofIntK K 1 * u := by
    rw [hc_eq]
    have h9 : ofNatK K 9 * S2 = ofNatK K 5 * S2 + ofNatK K 4 * S2 := by rw [← right_distrib, ← ofNatK_add]
    have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
    rw [h9, h1, F.one_mul]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [← F.add_assoc (ofNatK K 5 * S2 + ofNatK K 4 * S2),
        F.add_assoc (ofNatK K 5 * S2) (ofNatK K 4 * S2) (-(ofNatK K 4 * S2)),
        F.add_neg_cancel, add_zero]; rfl
  have hc_int : c = ofIntK K 4 * S2 + ofIntK K (-1) * u := by
    rw [hc_eq]
    have hm1 : ofIntK K (-1) = -(1 : K) := by show -ofNatK K 1 = -1; simp only [ofNatK, F.zero_add]
    rw [hm1, neg_mul, F.one_mul, ← F.sub_eq_add_neg]; rfl
  rw [hsq_eq, h9c, hc_int, F.mul_assoc (ofNatK K 16)]
  apply sub_pos.mp
  have h16eq : ofNatK K 16 = ofIntK K 16 := rfl
  rw [h16eq, evalP2_sq, evalP1_mul_cube, evalP4_scale, evalP4_sub]
  -- Now goal is literally: 0 < evalP4 64 512 (-368) (-16) 25 u S2!
  by_cases hu1 : u ≤ S2
  · -- On 0 < u <= S2: 64*S2^4 + (512 - 368 - 16)*u*S2^3 + 25*u^4 > 0!
    change 0 < ofNatK K 64 * sq (sq S2) + ofNatK K 512 * (u * (S2 * sq S2)) +
        -(ofNatK K 368) * (sq u * sq S2) + -(ofNatK K 16) * ((u * sq u) * S2) +
        ofNatK K 25 * sq (sq u)
    rw [neg_mul, neg_mul]
    have hs2_le : sq u * sq S2 ≤ u * (S2 * sq S2) := by
      unfold sq
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu1 (sq_nonneg S2)) (le_of_lt hu_pos)
      rw [← F.mul_assoc u u (S2 * S2)] at h; exact h
    have hs1_le : (u * sq u) * S2 ≤ u * (S2 * sq S2) := by
      have hu2 : sq u ≤ sq S2 := by
        unfold sq; exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hu1 (le_of_lt hu_pos)) (mul_le_mul_of_nonneg_right hu1 (le_of_lt hS2))
      have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (le_of_lt hS2)) (le_of_lt hu_pos)
      rw [← F.mul_assoc u (sq u) S2, F.mul_comm (sq S2) S2] at h; exact h
    have hmid : 0 ≤ ofNatK K 512 * (u * (S2 * sq S2)) + -(ofNatK K 368 * (sq u * sq S2)) +
        -(ofNatK K 16 * ((u * sq u) * S2)) := by
      have h1 := mul_le_mul_of_nonneg_left hs2_le (ofNatK_nonneg 368)
      have h2 := mul_le_mul_of_nonneg_left hs1_le (ofNatK_nonneg 16)
      have h12 := add_le_add h1 h2
      rw [← right_distrib, ← ofNatK_add] at h12
      have h384 : ofNatK K (368 + 16) * (u * (S2 * sq S2)) ≤ ofNatK K 512 * (u * (S2 * sq S2)) :=
        mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide)) (F.mul_nonneg _ _ (le_of_lt hu_pos) (F.mul_nonneg _ _ (le_of_lt hS2) (sq_nonneg S2)))
      have hsub := sub_nonneg.mpr (F.le_trans _ _ _ h12 h384)
      simp only [F.sub_eq_add_neg, neg_add, ← F.add_assoc] at hsub; exact hsub
    have ht1 : 0 < ofNatK K 64 * sq (sq S2) := mul_pos (ofNatK_pos (by decide)) hS4_pos
    have ht5 : 0 ≤ ofNatK K 25 * sq (sq u) := F.mul_nonneg _ _ (ofNatK_nonneg 25) (sq_nonneg _)
    rw [F.add_assoc (ofNatK K 64 * sq (sq S2)), F.add_assoc (ofNatK K 64 * sq (sq S2))]
    have h12 := add_lt_add_of_lt_of_le ht1 hmid
    rw [add_zero] at h12
    have h123 := add_lt_add_of_lt_of_le h12 ht5
    rw [add_zero] at h123; exact h123
  · -- On S2 < u < 8/5 * S2: substitute w = u - S2 (0 < w < 3/5 * S2, so c = 3*S2 - w)!
    -- Recompute in terms of w using evalP2_sq + evalP1_mul_cube + evalP4_sub!
    -- Even simpler: go back to original goal BEFORE rewriting u!
    -- Wait: we are already at `0 < evalP4 64 512 (-368) (-16) 25 u S2`, where u = S2 + w!
    -- Let's shift directly: write evalP4 64 512 (-368) (-16) 25 (S2 + w) S2 = evalP4 217 (-172) (-266) 84 25 w S2!
    -- Even faster: undo back via `rw [← evalP4_sub, ← evalP4_scale, ← evalP1_mul_cube, ← evalP2_sq]`?
    -- NO! Just use `let w := u - S2` and note:
    --   evalP2 72 (-16) (-3) (S2 + w) S2 = evalP2 53 (-22) (-3) w S2
    --   5*S2 + (S2 + w) = 6*S2 + w,  4*S2 - (S2 + w) = 3*S2 - w!
    -- Check: 53^2 - 16*6*27 = 2809 - 2592 = 217!!
    let w := u - S2
    have hw_pos : 0 < w := sub_pos.mpr (lt_of_not_le hu1)
    have hw_hi : ofNatK K 5 * w < ofNatK K 3 * S2 := by
      unfold w; rw [mul_sub]
      apply sub_pos.mp
      have heq : ofNatK K 3 * S2 - (ofNatK K 5 * u - ofNatK K 5 * S2) = ofNatK K 8 * S2 - ofNatK K 5 * u := by
        have h8 : ofNatK K 8 * S2 = ofNatK K 3 * S2 + ofNatK K 5 * S2 := by rw [← right_distrib, ← ofNatK_add]
        rw [h8]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
        rw [F.add_assoc (ofNatK K 3 * S2), F.add_comm (-(ofNatK K 5 * u)) (ofNatK K 5 * S2),
            ← F.add_assoc (ofNatK K 3 * S2)]
      rw [heq]; exact sub_pos.mpr hu_hi
    have hu_eq : u = S2 + w := by unfold w; rw [F.add_comm, sub_add_cancel]
    have hshift : evalP4 (72 * 72 - 16 * (5 * 4 * 4 * 4))
        (2 * 72 * -16 - 16 * (3 * 5 * 4 * 4 * -1 + 1 * 4 * 4 * 4))
        (-16 * -16 + 2 * 72 * -3 - 16 * (3 * 5 * 4 * -1 * -1 + 3 * 1 * 4 * 4 * -1))
        (2 * -16 * -3 - 16 * (5 * -1 * -1 * -1 + 3 * 1 * 4 * -1 * -1))
        (-3 * -3 - 16 * (1 * -1 * -1 * -1)) u S2 =
        evalP4 217 (-172) (-266) 84 25 w S2 := by
      rw [← evalP4_sub, ← evalP4_scale, ← evalP1_mul_cube, ← evalP2_sq]
      have hP2_shift : evalP2 72 (-16) (-3) u S2 = evalP2 53 (-22) (-3) w S2 := by
        unfold evalP2; rw [hu_eq, sq_add, right_distrib]
        change ofNatK K 72 * sq S2 + -(ofNatK K 16) * (sq S2 + w * S2) + -(ofNatK K 3) * (sq S2 + sq w + ofNatK K 2 * (S2 * w)) =
          ofNatK K 53 * sq S2 + -(ofNatK K 22) * (w * S2) + -(ofNatK K 3) * sq w
        simp only [neg_mul, F.left_distrib, ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul, F.mul_comm S2 w]
        have h72 : ofNatK K 72 * sq S2 = ofNatK K 53 * sq S2 + ofNatK K 16 * sq S2 + ofNatK K 3 * sq S2 := by
          rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
        have h22 : ofNatK K 22 * (w * S2) = ofNatK K 16 * (w * S2) + ofNatK K 6 * (w * S2) := by
          rw [← right_distrib, ← ofNatK_add]
        rw [h72, h22, neg_add]
        let A := ofNatK K 53 * sq S2; let B := ofNatK K 16 * sq S2; let C := ofNatK K 3 * sq S2
        let D := ofNatK K 16 * (w * S2); let E := ofNatK K 6 * (w * S2); let G := ofNatK K 3 * sq w
        change A + B + C + (-B + -D) + (-C + -G + -E) = A + (-D + -E) + -G
        rw [F.add_assoc (A + B) C (-B + -D), F.add_comm C (-B + -D), ← F.add_assoc (A + B) (-B + -D) C,
            F.add_assoc A B (-B + -D), ← F.add_assoc B (-B) (-D), F.add_neg_cancel, F.zero_add,
            F.add_assoc (A + -D) C (-C + -G + -E),
            F.add_assoc (-C) (-G) (-E), ← F.add_assoc C (-C) (-G + -E), F.add_neg_cancel, F.zero_add,
            F.add_comm (-G) (-E), ← F.add_assoc (A + -D) (-E) (-G), F.add_assoc A (-D) (-E)]
      have hlin1 : ofIntK K 5 * S2 + ofIntK K 1 * u = ofIntK K 6 * S2 + ofIntK K 1 * w := by
        rw [hu_eq, F.left_distrib, ← F.add_assoc]
        congr 1; rw [← right_distrib, ← ofIntK_add]; rfl
      have hlin2 : ofIntK K 4 * S2 + ofIntK K (-1) * u = ofIntK K 3 * S2 + ofIntK K (-1) * w := by
        rw [hu_eq, F.left_distrib, ← F.add_assoc]
        congr 1; rw [← right_distrib, ← ofIntK_add]; rfl
      rw [hP2_shift, hlin1, hlin2, evalP2_sq, evalP1_mul_cube, evalP4_scale, evalP4_sub]; rfl
    rw [hshift]
    -- Now goal: 0 < evalP4 217 (-172) (-266) 84 25 w S2 on 0 < w < 3/5 * S2!
    -- Rewrite as: (217*S2 - 360*w)*S2^3 + (188*S2 - 266*w)*w*S2^2 + 84*w^3*S2 + 25*w^4 > 0!
    change 0 < ofNatK K 217 * sq (sq S2) + -(ofNatK K 172) * (w * (S2 * sq S2)) +
        -(ofNatK K 266) * (sq w * sq S2) + ofNatK K 84 * ((w * sq w) * S2) +
        ofNatK K 25 * sq (sq w)
    rw [neg_mul, neg_mul]
    -- Check: 360 * w < 217 * S2 (since 5*w < 3*S2 => 360*w < 216*S2 < 217*S2)
    have h360 : ofNatK K 360 * w < ofNatK K 217 * S2 := by
      have h1 := mul_lt_mul_of_pos_left hw_hi (ofNatK_pos (by decide : 0 < 72))
      rw [← F.mul_assoc, ← ofNatK_mul, ← F.mul_assoc, ← ofNatK_mul] at h1
      exact lt_trans h1 (mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide)) hS2)
    -- Check: 266 * w < 188 * S2 (since 5*w < 3*S2 => 5*266*w = 1330*w < 798*S2 < 940*S2 = 5*188*S2)
    have h266 : ofNatK K 266 * w < ofNatK K 188 * S2 := by
      have h1 := mul_lt_mul_of_pos_left hw_hi (ofNatK_pos (by decide : 0 < 266))
      rw [← F.mul_assoc, ← ofNatK_mul, ← F.mul_assoc, ← ofNatK_mul] at h1
      have h2 := lt_trans h1 (mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 266 * 3 < 5 * 188)) hS2)
      have hL : ofNatK K (266 * 5) * w = ofNatK K 5 * (ofNatK K 266 * w) := by
        rw [← F.mul_assoc, ← ofNatK_mul, Nat.mul_comm]
      have hR : ofNatK K (5 * 188) * S2 = ofNatK K 5 * (ofNatK K 188 * S2) := by
        rw [← F.mul_assoc, ← ofNatK_mul]
      rw [hL, hR] at h2
      by_cases hle : ofNatK K 188 * S2 ≤ ofNatK K 266 * w
      · exact False.elim (not_le_of_lt h2 (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 5)))
      · exact lt_of_not_le hle
    have hp1 : 0 < ofNatK K 217 * sq (sq S2) - ofNatK K 360 * (w * (S2 * sq S2)) := by
      apply sub_pos.mpr
      have h : ofNatK K 360 * w * (S2 * sq S2) < ofNatK K 217 * S2 * (S2 * sq S2) :=
        mul_lt_mul_of_pos_right h360 (mul_pos hS2 (mul_pos hS2 hS2))
      have hL : ofNatK K 360 * w * (S2 * sq S2) = ofNatK K 360 * (w * (S2 * sq S2)) := F.mul_assoc _ _ _
      have hR : ofNatK K 217 * S2 * (S2 * sq S2) = ofNatK K 217 * sq (sq S2) := by
        unfold sq; rw [F.mul_assoc (ofNatK K 217), ← F.mul_assoc S2 S2]
      rw [hL, hR] at h; exact h
    have hp2 : 0 < ofNatK K 188 * (w * (S2 * sq S2)) - ofNatK K 266 * (sq w * sq S2) := by
      apply sub_pos.mpr
      have h : ofNatK K 266 * w * (w * sq S2) < ofNatK K 188 * S2 * (w * sq S2) :=
        mul_lt_mul_of_pos_right h266 (mul_pos hw_pos (mul_pos hS2 hS2))
      have hL : ofNatK K 266 * w * (w * sq S2) = ofNatK K 266 * (sq w * sq S2) := by
        unfold sq; rw [F.mul_assoc (ofNatK K 266), ← F.mul_assoc w w]
      have hR : ofNatK K 188 * S2 * (w * sq S2) = ofNatK K 188 * (w * (S2 * sq S2)) := by
        rw [F.mul_assoc (ofNatK K 188), F.mul_comm S2 (w * sq S2), F.mul_assoc w (sq S2) S2, F.mul_comm (sq S2) S2]
      rw [hL, hR] at h; exact h
    have hsplit : ofNatK K 217 * sq (sq S2) + -(ofNatK K 172 * (w * (S2 * sq S2))) +
        -(ofNatK K 266 * (sq w * sq S2)) =
        (ofNatK K 217 * sq (sq S2) - ofNatK K 360 * (w * (S2 * sq S2))) +
        (ofNatK K 188 * (w * (S2 * sq S2)) - ofNatK K 266 * (sq w * sq S2)) := by
      have h360_eq : ofNatK K 360 * (w * (S2 * sq S2)) =
          ofNatK K 172 * (w * (S2 * sq S2)) + ofNatK K 188 * (w * (S2 * sq S2)) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h360_eq]
      let A := ofNatK K 217 * sq (sq S2); let B1 := ofNatK K 172 * (w * (S2 * sq S2))
      let B2 := ofNatK K 188 * (w * (S2 * sq S2)); let C := ofNatK K 266 * (sq w * sq S2)
      change A + -B1 + -C = A - (B1 + B2) + (B2 - C)
      simp only [F.sub_eq_add_neg, neg_add]
      rw [← F.add_assoc (A + (-B1 + -B2)) B2 (-C)]
      congr 1
      rw [← F.add_assoc A (-B1) (-B2), F.add_assoc (A + -B1) (-B2) B2, neg_add_cancel, add_zero]
    rw [hsplit]
    have h12 := add_lt_add hp1 hp2
    rw [F.zero_add] at h12
    have h3 : 0 ≤ ofNatK K 84 * ((w * sq w) * S2) :=
      F.mul_nonneg _ _ (ofNatK_nonneg 84) (F.mul_nonneg _ _ (F.mul_nonneg _ _ (le_of_lt hw_pos) (sq_nonneg w)) (le_of_lt hS2))
    have h4 : 0 ≤ ofNatK K 25 * sq (sq w) := F.mul_nonneg _ _ (ofNatK_nonneg 25) (sq_nonneg _)
    have h123 := add_lt_add_of_lt_of_le h12 h3
    rw [add_zero] at h123
    have h1234 := add_lt_add_of_lt_of_le h123 h4
    rw [add_zero] at h1234; exact h1234

-- Lemma 5 (Case k0 >= 2): For ALL n >= 9, if n * U_tilde < 4 * S2_2 * S2 and two distinct
-- j1, j2 != i0 satisfy (z i0 + z j)^2 < 2*S2/n, then (4 - 8/n) * S2 < Psi z!
theorem Psi_gt_k0_ge2 {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 j1 j2 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hS4 : sq (normSq z) < ofNatK K 2 * sumPow4 z)
    (hmax : ∀ i : Fin n, sq (z i) ≤ sq (z i0))
    (hU_lt : ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) <
      ofNatK K 4 * S2_2 z i0 * normSq z)
    (hj1 : j1 ≠ i0) (hj2 : j2 ≠ i0) (h12 : j1 ≠ j2)
    (hlt1 : sq (z i0 + z j1) < ofNatK K 2 * normSq z / ofNatK K n)
    (hlt2 : sq (z i0 + z j2) < ofNatK K 2 * normSq z / ofNatK K n) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z < Psi z := by
  let S2 := normSq z
  let r := remSumSq z i0
  let c := ofNatK K n * r
  have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  have hS2_2_eq := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
  have hU_lt' : ofNatK K n * (ofNatK K (n - 6) * sq r + ofNatK K 2 * r * S2) <
      ofNatK K 4 * (ofNatK K (n - 4) * r + S2) * S2 := by
    rw [← hS2_2_eq]; exact hU_lt
  have hc_hi : c < ofNatK K 4 * S2 := nr_lt_four_S2 hn r S2 hS2 hU_lt'
  have hc_lo : ofNatK K (2 * n - 6) * S2 < ofNatK K 5 * c := k0_ge2_nr_lower hn z i0 j1 j2 hj1 hj2 h12 hlt1 hlt2
  -- By Lemma 3 (Psi1_ge_of_S4_gt), Psi1 >= (2 - 4/n) * S2, so it suffices to prove Psi2 > (2 - 4/n) * S2!
  have hPsi1_ge : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 ≤ Psi1 z i0 :=
    Psi1_ge_of_S4_gt hn z i0 hS2 hS4 hmax
  suffices hPsi2_gt : (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 < Psi2 z i0 by
    rw [Psi_eq_Psi1_add_Psi2 z i0]
    have h48 : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 =
        (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 + (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * S2 := by
      rw [← two_mul_eq_add, ← F.mul_assoc, mul_sub, ← ofNatK_mul, ← mul_div_assoc, ← ofNatK_mul]
    rw [h48]
    exact add_lt_add_of_le_of_lt hPsi1_ge hPsi2_gt
  -- Split on n: n >= 13, n = 12, n = 11, n = 10, n = 9!
  by_cases hn13 : 13 ≤ n
  · -- n >= 13: 20*S2 <= (2n - 6)*S2 < 5*c < 20*S2, immediate contradiction!
    exfalso
    have h1 : ofNatK K 20 * S2 ≤ ofNatK K (2 * n - 6) * S2 :=
      mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by omega)) (le_of_lt hS2)
    have h2 : ofNatK K 5 * c < ofNatK K 20 * S2 := by
      have h : ofNatK K 5 * c < ofNatK K 5 * (ofNatK K 4 * S2) :=
        mul_lt_mul_of_pos_left hc_hi (ofNatK_pos (by decide : 0 < 5))
      rw [← F.mul_assoc (ofNatK K 5) (ofNatK K 4), ← ofNatK_mul] at h; exact h
    exact not_le_of_lt (lt_trans hc_lo h2) h1
  · have hn_cases : n = 9 ∨ n = 10 ∨ n = 11 ∨ n = 12 := by omega
    rcases hn_cases with rfl | rfl | rfl | rfl
    · -- Case n = 9: use Psi2_gt_of_sq_gap + k0_ge2_n9_poly!
      have ⟨hL72_pos, hsq72⟩ := k0_ge2_n9_poly c S2 hS2 hc_lo hc_hi
      let L := S2_2 z i0 - (ofNatK K 2 - ofNatK K 4 / ofNatK K 9) * S2 -
          (ofNatK K 9 / (ofNatK K 8 * S2)) * (ofNatK K 3 * sq r)
      have hL_eq : ofNatK K 72 * L = ofNatK K 40 * c - ofNatK K 40 * S2 - ofNatK K 3 * (sq c / S2) := by
        unfold L; rw [hS2_2_eq, mul_sub, mul_sub]
        have t1 : ofNatK K 72 * (ofNatK K 5 * r + S2) = ofNatK K 40 * c + ofNatK K 72 * S2 := by
          unfold c; rw [F.left_distrib]; congr 1
          have h72 : ofNatK K 72 = ofNatK K 8 * ofNatK K 9 := by rw [← ofNatK_mul]
          have h40 : ofNatK K 8 * ofNatK K 5 = ofNatK K 40 := by rw [← ofNatK_mul]
          rw [h72, F.mul_assoc (ofNatK K 8), F.mul_comm (ofNatK K 9) (ofNatK K 5 * r),
              ← F.mul_assoc (ofNatK K 8), ← F.mul_assoc (ofNatK K 8), h40,
              F.mul_assoc (ofNatK K 40), F.mul_comm r (ofNatK K 9)]
        have t2 : ofNatK K 72 * ((ofNatK K 2 - ofNatK K 4 / ofNatK K 9) * S2) = ofNatK K 112 * S2 := by
          have h72 : ofNatK K 72 = ofNatK K 8 * ofNatK K 9 := by rw [← ofNatK_mul]
          have h14 : (ofNatK K 2 - ofNatK K 4 / ofNatK K 9) * ofNatK K 9 = ofNatK K 14 := by
            rw [sub_mul, div_mul_cancel hn_ne]; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]
          rw [← F.mul_assoc (ofNatK K 72), h72, F.mul_assoc (ofNatK K 8),
              F.mul_comm (ofNatK K 9), h14, ← ofNatK_mul]
        have t3 : ofNatK K 72 * ((ofNatK K 9 / (ofNatK K 8 * S2)) * (ofNatK K 3 * sq r)) =
            ofNatK K 3 * (sq c / S2) := by
          have h72 : ofNatK K 72 = ofNatK K 9 * ofNatK K 8 := by rw [← ofNatK_mul]
          have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2)
          rw [← F.mul_assoc (ofNatK K 72), ← mul_div_assoc, F.mul_comm _ (ofNatK K 3 * sq r),
              ← mul_div_assoc, ← mul_div_assoc (ofNatK K 3), div_eq_div_iff h8S2_ne hS2_ne]
          unfold c sq
          rw [h72, mul4_comm (ofNatK K 9) r (ofNatK K 9) r]
          rw [F.mul_assoc (ofNatK K 9) (ofNatK K 8) (ofNatK K 9), F.mul_comm (ofNatK K 8) (ofNatK K 9),
              ← F.mul_assoc (ofNatK K 9) (ofNatK K 9) (ofNatK K 8),
              ← F.mul_assoc (ofNatK K 3 * (r * r)) (ofNatK K 9 * ofNatK K 9) (ofNatK K 8),
              F.mul_assoc (ofNatK K 3 * (r * r) * (ofNatK K 9 * ofNatK K 9)) (ofNatK K 8) S2]
          congr 1
          rw [F.mul_assoc (ofNatK K 3) (r * r), F.mul_comm (r * r) (ofNatK K 9 * ofNatK K 9)]
        rw [t1, t2, t3]
        have h112 : ofNatK K 112 * S2 = ofNatK K 72 * S2 + ofNatK K 40 * S2 := by
          rw [← right_distrib, ← ofNatK_add]
        rw [h112]
        simp only [F.sub_eq_add_neg, neg_add]
        rw [F.add_assoc (ofNatK K 40 * c) (ofNatK K 72 * S2),
            ← F.add_assoc (ofNatK K 72 * S2) (-(ofNatK K 72 * S2)),
            F.add_neg_cancel, F.zero_add]
      have hL_pos : 0 < L := by
        by_cases hle : L ≤ 0
        · have h := mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 72)
          rw [mul_zero, hL_eq] at h; exact False.elim (not_le_of_lt hL72_pos h)
        · exact lt_of_not_le hle
      apply Psi2_gt_of_sq_gap (by decide : 9 ≤ 9) z i0 ((ofNatK K 2 - ofNatK K 4 / ofNatK K 9) * S2) hsum hS2 hL_pos
      have hfac_pos : (0 : K) < ofNatK K 16 * sq (ofNatK K 9) :=
        mul_pos (ofNatK_pos (by decide)) (mul_pos hn_pos hn_pos)
      have hLHS_mul : sq (ofNatK K 9) * ((S2 - r) * (r * sq r)) * (ofNatK K 16 * sq (ofNatK K 9)) =
          ofNatK K 16 * (ofNatK K 9 * S2 - c) * (c * sq c) := by
        unfold c sq
        rw [F.mul_comm _ (ofNatK K 16 * (ofNatK K 9 * ofNatK K 9)),
            F.mul_assoc (ofNatK K 16), F.mul_assoc (ofNatK K 16)]
        congr 1
        have h9r3 : (ofNatK K 9 * r) * ((ofNatK K 9 * r) * (ofNatK K 9 * r)) =
            ofNatK K 9 * (ofNatK K 9 * ofNatK K 9) * (r * (r * r)) := by
          rw [mul4_comm (ofNatK K 9) r (ofNatK K 9) r, mul4_comm (ofNatK K 9) r (ofNatK K 9 * ofNatK K 9) (r * r)]
        have h9sub : ofNatK K 9 * S2 - ofNatK K 9 * r = ofNatK K 9 * (S2 - r) := (mul_sub _ _ _).symm
        rw [h9r3, h9sub, mul4_comm (ofNatK K 9) (S2 - r) (ofNatK K 9 * (ofNatK K 9 * ofNatK K 9)) (r * (r * r)),
            ← F.mul_assoc (ofNatK K 9 * ofNatK K 9)]
        congr 1
        rw [F.mul_assoc (ofNatK K 9) (ofNatK K 9) (ofNatK K 9 * ofNatK K 9)]
      have hRHS_mul : ofNatK K 4 * sq S2 * sq L * (ofNatK K 16 * sq (ofNatK K 9)) =
          sq S2 * sq (ofNatK K 72 * L) := by
        have h72 : ofNatK K 72 = ofNatK K 8 * ofNatK K 9 := by rw [← ofNatK_mul]
        have h64 : ofNatK K 4 * ofNatK K 16 = ofNatK K 64 := by rw [← ofNatK_mul]
        have h88 : ofNatK K 8 * ofNatK K 8 = ofNatK K 64 := by rw [← ofNatK_mul]
        unfold sq
        rw [h72, mul4_comm (ofNatK K 8 * ofNatK K 9) L, mul4_comm (ofNatK K 8) (ofNatK K 9), h88]
        rw [F.mul_assoc (ofNatK K 4) (S2 * S2) (L * L),
            mul4_comm (ofNatK K 4) (S2 * S2 * (L * L)) (ofNatK K 16) (ofNatK K 9 * ofNatK K 9), h64,
            F.mul_comm (ofNatK K 64), F.mul_assoc (S2 * S2),
            F.mul_comm (L * L) (ofNatK K 9 * ofNatK K 9), F.mul_assoc (S2 * S2)]
        congr 1
        rw [F.mul_comm _ (ofNatK K 64), ← F.mul_assoc (ofNatK K 64), ← F.mul_assoc (ofNatK K 64)]
      by_cases hle : ofNatK K 4 * sq S2 * sq L ≤ sq (ofNatK K 9) * ((S2 - r) * (r * sq r))
      · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hfac_pos)
        rw [hLHS_mul, hRHS_mul, hL_eq] at h
        exact False.elim (not_le_of_lt hsq72 h)
      · exact lt_of_not_le hle
    · -- Case n = 10: use Psi2_gt_of_sq_gap + k0_ge2_n10_poly!
      have ⟨hL80_pos, hsq80⟩ := k0_ge2_n10_poly c S2 hS2 hc_lo hc_hi
      let L := S2_2 z i0 - (ofNatK K 2 - ofNatK K 4 / ofNatK K 10) * S2 -
          (ofNatK K 10 / (ofNatK K 8 * S2)) * (ofNatK K 4 * sq r)
      have hL_eq : ofNatK K 80 * L = ofNatK K 48 * c - ofNatK K 48 * S2 - ofNatK K 4 * (sq c / S2) := by
        unfold L; rw [hS2_2_eq, mul_sub, mul_sub]
        have t1 : ofNatK K 80 * (ofNatK K 6 * r + S2) = ofNatK K 48 * c + ofNatK K 80 * S2 := by
          unfold c; rw [F.left_distrib]; congr 1
          have h80 : ofNatK K 80 = ofNatK K 8 * ofNatK K 10 := by rw [← ofNatK_mul]
          have h48 : ofNatK K 8 * ofNatK K 6 = ofNatK K 48 := by rw [← ofNatK_mul]
          rw [h80, F.mul_assoc (ofNatK K 8), F.mul_comm (ofNatK K 10) (ofNatK K 6 * r),
              ← F.mul_assoc (ofNatK K 8), ← F.mul_assoc (ofNatK K 8), h48,
              F.mul_assoc (ofNatK K 48), F.mul_comm r (ofNatK K 10)]
        have t2 : ofNatK K 80 * ((ofNatK K 2 - ofNatK K 4 / ofNatK K 10) * S2) = ofNatK K 128 * S2 := by
          have h80 : ofNatK K 80 = ofNatK K 8 * ofNatK K 10 := by rw [← ofNatK_mul]
          have h16 : (ofNatK K 2 - ofNatK K 4 / ofNatK K 10) * ofNatK K 10 = ofNatK K 16 := by
            rw [sub_mul, div_mul_cancel hn_ne]; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]
          rw [← F.mul_assoc (ofNatK K 80), h80, F.mul_assoc (ofNatK K 8),
              F.mul_comm (ofNatK K 10), h16, ← ofNatK_mul]
        have t3 : ofNatK K 80 * ((ofNatK K 10 / (ofNatK K 8 * S2)) * (ofNatK K 4 * sq r)) =
            ofNatK K 4 * (sq c / S2) := by
          have h80 : ofNatK K 80 = ofNatK K 10 * ofNatK K 8 := by rw [← ofNatK_mul]
          have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2)
          rw [← F.mul_assoc (ofNatK K 80), ← mul_div_assoc, F.mul_comm _ (ofNatK K 4 * sq r),
              ← mul_div_assoc, ← mul_div_assoc (ofNatK K 4), div_eq_div_iff h8S2_ne hS2_ne]
          unfold c sq
          rw [h80, mul4_comm (ofNatK K 10) r (ofNatK K 10) r]
          rw [F.mul_assoc (ofNatK K 10) (ofNatK K 8) (ofNatK K 10), F.mul_comm (ofNatK K 8) (ofNatK K 10),
              ← F.mul_assoc (ofNatK K 10) (ofNatK K 10) (ofNatK K 8),
              ← F.mul_assoc (ofNatK K 4 * (r * r)) (ofNatK K 10 * ofNatK K 10) (ofNatK K 8),
              F.mul_assoc (ofNatK K 4 * (r * r) * (ofNatK K 10 * ofNatK K 10)) (ofNatK K 8) S2]
          congr 1
          rw [F.mul_assoc (ofNatK K 4) (r * r), F.mul_comm (r * r) (ofNatK K 10 * ofNatK K 10)]
        rw [t1, t2, t3]
        have h128 : ofNatK K 128 * S2 = ofNatK K 80 * S2 + ofNatK K 48 * S2 := by
          rw [← right_distrib, ← ofNatK_add]
        rw [h128]
        simp only [F.sub_eq_add_neg, neg_add]
        rw [F.add_assoc (ofNatK K 48 * c) (ofNatK K 80 * S2),
            ← F.add_assoc (ofNatK K 80 * S2) (-(ofNatK K 80 * S2)),
            F.add_neg_cancel, F.zero_add]
      have hL_pos : 0 < L := by
        by_cases hle : L ≤ 0
        · have h := mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 80)
          rw [mul_zero, hL_eq] at h; exact False.elim (not_le_of_lt hL80_pos h)
        · exact lt_of_not_le hle
      apply Psi2_gt_of_sq_gap (by decide : 9 ≤ 10) z i0 ((ofNatK K 2 - ofNatK K 4 / ofNatK K 10) * S2) hsum hS2 hL_pos
      have hfac_pos : (0 : K) < ofNatK K 16 * sq (ofNatK K 10) :=
        mul_pos (ofNatK_pos (by decide)) (mul_pos hn_pos hn_pos)
      have hLHS_mul : sq (ofNatK K 10) * ((S2 - r) * (r * sq r)) * (ofNatK K 16 * sq (ofNatK K 10)) =
          ofNatK K 16 * (ofNatK K 10 * S2 - c) * (c * sq c) := by
        unfold c sq
        rw [F.mul_comm _ (ofNatK K 16 * (ofNatK K 10 * ofNatK K 10)),
            F.mul_assoc (ofNatK K 16), F.mul_assoc (ofNatK K 16)]
        congr 1
        have h10r3 : (ofNatK K 10 * r) * ((ofNatK K 10 * r) * (ofNatK K 10 * r)) =
            ofNatK K 10 * (ofNatK K 10 * ofNatK K 10) * (r * (r * r)) := by
          rw [mul4_comm (ofNatK K 10) r (ofNatK K 10) r, mul4_comm (ofNatK K 10) r (ofNatK K 10 * ofNatK K 10) (r * r)]
        have h10sub : ofNatK K 10 * S2 - ofNatK K 10 * r = ofNatK K 10 * (S2 - r) := (mul_sub _ _ _).symm
        rw [h10r3, h10sub, mul4_comm (ofNatK K 10) (S2 - r) (ofNatK K 10 * (ofNatK K 10 * ofNatK K 10)) (r * (r * r)),
            ← F.mul_assoc (ofNatK K 10 * ofNatK K 10)]
        congr 1
        rw [F.mul_assoc (ofNatK K 10) (ofNatK K 10) (ofNatK K 10 * ofNatK K 10)]
      have hRHS_mul : ofNatK K 4 * sq S2 * sq L * (ofNatK K 16 * sq (ofNatK K 10)) =
          sq S2 * sq (ofNatK K 80 * L) := by
        have h80 : ofNatK K 80 = ofNatK K 8 * ofNatK K 10 := by rw [← ofNatK_mul]
        have h64 : ofNatK K 4 * ofNatK K 16 = ofNatK K 64 := by rw [← ofNatK_mul]
        have h88 : ofNatK K 8 * ofNatK K 8 = ofNatK K 64 := by rw [← ofNatK_mul]
        unfold sq
        rw [h80, mul4_comm (ofNatK K 8 * ofNatK K 10) L, mul4_comm (ofNatK K 8) (ofNatK K 10), h88]
        rw [F.mul_assoc (ofNatK K 4) (S2 * S2) (L * L),
            mul4_comm (ofNatK K 4) (S2 * S2 * (L * L)) (ofNatK K 16) (ofNatK K 10 * ofNatK K 10), h64,
            F.mul_comm (ofNatK K 64), F.mul_assoc (S2 * S2),
            F.mul_comm (L * L) (ofNatK K 10 * ofNatK K 10), F.mul_assoc (S2 * S2)]
        congr 1
        rw [F.mul_comm _ (ofNatK K 64), ← F.mul_assoc (ofNatK K 64), ← F.mul_assoc (ofNatK K 64)]
      by_cases hle : ofNatK K 4 * sq S2 * sq L ≤ sq (ofNatK K 10) * ((S2 - r) * (r * sq r))
      · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hfac_pos)
        rw [hLHS_mul, hRHS_mul, hL_eq] at h
        exact False.elim (not_le_of_lt hsq80 h)
      · exact lt_of_not_le hle
    · -- Case n = 11: Psi2 >= S2_2 - (11/(8*S2))*U_tilde > (2 - 4/11)*S2 via (4*S2 - c)*(5*c - 14*S2) > 0!
      have hlb := Psi2_ge_U_tilde_lb (by decide : 9 ≤ 11) z i0 hsum hS2
      rw [hS2_2_eq] at hlb
      suffices hlt : (ofNatK K 2 - ofNatK K 4 / ofNatK K 11) * S2 <
          (ofNatK K 7 * r + S2) - (ofNatK K 11 / (ofNatK K 8 * S2)) * (ofNatK K 5 * sq r + ofNatK K 2 * r * S2) by
        exact lt_of_lt_of_le hlt hlb
      have hden_pos : 0 < ofNatK K 88 * S2 := mul_pos (ofNatK_pos (by decide)) hS2
      have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2)
      have hprod_pos : 0 < (ofNatK K 4 * S2 - c) * (ofNatK K 5 * c - ofNatK K 14 * S2) := by
        have h1 : 0 < ofNatK K 4 * S2 - c := sub_pos.mpr hc_hi
        have h14_lt : ofNatK K 14 * S2 < ofNatK K 5 * c :=
          lt_trans (mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 14 < 16)) hS2) hc_lo
        exact mul_pos h1 (sub_pos.mpr h14_lt)
      apply sub_pos.mp
      have hmul_eq : ((ofNatK K 7 * r + S2) -
          (ofNatK K 11 / (ofNatK K 8 * S2)) * (ofNatK K 5 * sq r + ofNatK K 2 * r * S2) -
          (ofNatK K 2 - ofNatK K 4 / ofNatK K 11) * S2) * (ofNatK K 88 * S2) =
          (ofNatK K 4 * S2 - c) * (ofNatK K 5 * c - ofNatK K 14 * S2) := by
        rw [sub_mul, sub_mul]
        have h88 : ofNatK K 88 = ofNatK K 8 * ofNatK K 11 := by rw [← ofNatK_mul]
        have t1 : (ofNatK K 7 * r + S2) * (ofNatK K 88 * S2) = ofNatK K 56 * (c * S2) + ofNatK K 88 * sq S2 := by
          unfold c sq; rw [right_distrib]; congr 1
          · rw [h88, F.mul_assoc (ofNatK K 7) r, F.mul_comm r (ofNatK K 8 * ofNatK K 11 * S2),
                ← F.mul_assoc (ofNatK K 7), ← F.mul_assoc (ofNatK K 7), ← F.mul_assoc (ofNatK K 7),
                ← ofNatK_mul, F.mul_assoc (ofNatK K 56), F.mul_assoc (ofNatK K 56),
                F.mul_assoc (ofNatK K 11) S2 r, F.mul_comm S2 r, ← F.mul_assoc (ofNatK K 11) r S2]
          · rw [F.mul_comm S2 (ofNatK K 88 * S2), F.mul_assoc (ofNatK K 88)]
        have t2 : (ofNatK K 11 / (ofNatK K 8 * S2)) * (ofNatK K 5 * sq r + ofNatK K 2 * r * S2) * (ofNatK K 88 * S2) =
            ofNatK K 5 * sq c + ofNatK K 22 * (c * S2) := by
          have hden : ofNatK K 88 * S2 = (ofNatK K 8 * S2) * ofNatK K 11 := by
            rw [h88, F.mul_assoc (ofNatK K 8), F.mul_comm (ofNatK K 11) S2, ← F.mul_assoc (ofNatK K 8)]
          rw [hden, F.mul_comm (ofNatK K 11 / _) _, F.mul_assoc _ (ofNatK K 11 / _),
              ← F.mul_assoc (ofNatK K 11 / _), div_mul_cancel h8S2_ne,
              F.mul_comm (ofNatK K 5 * sq r + _) _, F.left_distrib (ofNatK K 11 * ofNatK K 11)]
          congr 1
          · unfold c sq; rw [← F.mul_assoc, F.mul_comm (ofNatK K 11 * ofNatK K 11) (ofNatK K 5),
                F.mul_assoc (ofNatK K 5), mul4_comm (ofNatK K 11) r (ofNatK K 11) r]
          · unfold c
            have h22 : ofNatK K 11 * ofNatK K 2 = ofNatK K 22 := by rw [← ofNatK_mul]
            rw [← F.mul_assoc (ofNatK K 11 * ofNatK K 11) (ofNatK K 2 * r) S2,
                ← F.mul_assoc (ofNatK K 22) (ofNatK K 11 * r) S2]
            congr 1
            rw [mul4_comm (ofNatK K 11) (ofNatK K 11) (ofNatK K 2) r, h22]
        have t3 : (ofNatK K 2 - ofNatK K 4 / ofNatK K 11) * S2 * (ofNatK K 88 * S2) = ofNatK K 144 * sq S2 := by
          have h18 : (ofNatK K 2 - ofNatK K 4 / ofNatK K 11) * ofNatK K 11 = ofNatK K 18 := by
            rw [sub_mul, div_mul_cancel hn_ne]; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]
          unfold sq; rw [h88, F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K 8 * ofNatK K 11 * S2),
              F.mul_assoc (ofNatK K 8 * ofNatK K 11), ← F.mul_assoc _ _ (S2 * S2)]
          congr 1
          rw [F.mul_comm (ofNatK K 8) (ofNatK K 11), ← F.mul_assoc _ (ofNatK K 11), h18, ← ofNatK_mul]
        rw [t1, t2, t3, sub_mul, mul_sub, mul_sub]
        have r1 : ofNatK K 4 * S2 * (ofNatK K 5 * c) = ofNatK K 20 * (c * S2) := by
          rw [mul4_comm (ofNatK K 4) S2 (ofNatK K 5) c, ← ofNatK_mul, F.mul_comm S2 c]
        have r2 : ofNatK K 4 * S2 * (ofNatK K 14 * S2) = ofNatK K 56 * sq S2 := by
          unfold sq; rw [mul4_comm (ofNatK K 4) S2 (ofNatK K 14) S2, ← ofNatK_mul]
        have r3 : c * (ofNatK K 5 * c) = ofNatK K 5 * sq c := by
          unfold sq; rw [F.mul_comm c, F.mul_assoc]
        have r4 : c * (ofNatK K 14 * S2) = ofNatK K 14 * (c * S2) := by
          rw [F.mul_comm c, F.mul_assoc (ofNatK K 14), F.mul_comm S2 c]
        rw [r1, r2, r3, r4]
        have h56 : ofNatK K 56 * (c * S2) = ofNatK K 20 * (c * S2) + ofNatK K 14 * (c * S2) + ofNatK K 22 * (c * S2) := by
          rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
        have h144 : ofNatK K 144 * sq S2 = ofNatK K 88 * sq S2 + ofNatK K 56 * sq S2 := by
          rw [← right_distrib, ← ofNatK_add]
        rw [h56, h144]
        let A := ofNatK K 20 * (c * S2); let B := ofNatK K 14 * (c * S2); let C := ofNatK K 22 * (c * S2)
        let D := ofNatK K 88 * sq S2; let E := ofNatK K 56 * sq S2; let G := ofNatK K 5 * sq c
        change A + B + C + D - (G + C) - (D + E) = A - E - (G - B)
        simp only [F.sub_eq_add_neg, neg_add, neg_neg]
        rw [F.add_assoc (A + B) C D, F.add_comm C D, ← F.add_assoc (A + B) D C,
            F.add_assoc (A + B + D) C (-G + -C), F.add_comm (-G) (-C), ← F.add_assoc C (-C) (-G),
            F.add_neg_cancel, F.zero_add,
            F.add_assoc (A + B + D) (-G) (-D + -E), F.add_comm (-G) (-D + -E),
            ← F.add_assoc (A + B + D) (-D + -E) (-G),
            F.add_assoc (A + B) D (-D + -E), ← F.add_assoc D (-D) (-E), F.add_neg_cancel, F.zero_add,
            F.add_assoc A B (-E), F.add_comm B (-E), ← F.add_assoc A (-E) B,
            F.add_assoc (A + -E) B (-G), F.add_comm B (-G)]
      by_cases hle : (ofNatK K 7 * r + S2) -
          (ofNatK K 11 / (ofNatK K 8 * S2)) * (ofNatK K 5 * sq r + ofNatK K 2 * r * S2) -
          (ofNatK K 2 - ofNatK K 4 / ofNatK K 11) * S2 ≤ 0
      · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)
        rw [zero_mul, hmul_eq] at h; exact False.elim (not_le_of_lt hprod_pos h)
      · exact lt_of_not_le hle
    · -- Case n = 12: 18*S2 < 5*c contradicts 12 * (6*r^2 + 2*r*S2) < 4 * (8*r + S2) * S2!
      -- Cancel 4: 18*r^2 + 6*r*S2 < 8*r*S2 + S2^2  =>  18*r^2 < 2*r*S2 + S2^2!
      -- Multiply by 200 = 8 * 25: 25 * (12*r)^2 * ... wait: 25 * 144 * r^2 = (5*c)^2!
      -- So multiply 18*r^2 < 2*r*S2 + S2^2 by 24: 3 * (12*r)^2 < 4 * (12*r) * S2 + 24 * S2^2!
      -- Multiply by 25: 3 * (5*c)^2 < 20 * (5*c) * S2 + 600 * S2^2 (all coefficients small, no large ofNatK)!
      exfalso
      -- First cancel factor 4 from hU_lt':
      have h18 : ofNatK K 18 * sq r + ofNatK K 6 * r * S2 < ofNatK K 8 * r * S2 + sq S2 := by
        have hL4 : ofNatK K 12 * (ofNatK K 6 * sq r + ofNatK K 2 * r * S2) =
            ofNatK K 4 * (ofNatK K 18 * sq r + ofNatK K 6 * r * S2) := by
          have h12 : ofNatK K 12 = ofNatK K 4 * ofNatK K 3 := by rw [← ofNatK_mul]
          rw [h12, F.mul_assoc (ofNatK K 4), F.left_distrib (ofNatK K 3)]
          congr 1; congr 1
          · rw [← F.mul_assoc, ← ofNatK_mul]
          · rw [← F.mul_assoc, ← F.mul_assoc, ← ofNatK_mul]
        have hR4 : ofNatK K 4 * (ofNatK K 8 * r + S2) * S2 =
            ofNatK K 4 * (ofNatK K 8 * r * S2 + sq S2) := by
          unfold sq; rw [F.mul_assoc (ofNatK K 4), right_distrib]
        rw [hL4, hR4] at hU_lt'
        by_cases hle : ofNatK K 8 * r * S2 + sq S2 ≤ ofNatK K 18 * sq r + ofNatK K 6 * r * S2
        · exact False.elim (not_le_of_lt hU_lt' (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 4)))
        · exact lt_of_not_le hle
      -- Multiply by 24: 3 * c^2 + 12 * c * S2 < 16 * c * S2 + 24 * S2^2 => 3 * c^2 < 4 * c * S2 + 24 * S2^2
      have h3c : ofNatK K 3 * sq c < ofNatK K 4 * c * S2 + ofNatK K 24 * sq S2 := by
        have h24 := mul_lt_mul_of_pos_left h18 (ofNatK_pos (by decide : 0 < 24))
        have hL : ofNatK K 24 * (ofNatK K 18 * sq r + ofNatK K 6 * r * S2) =
            ofNatK K 3 * sq c + ofNatK K 12 * c * S2 := by
          rw [F.left_distrib]; congr 1
          · unfold c sq
            have h24 : ofNatK K 24 = ofNatK K 12 * ofNatK K 2 := by rw [← ofNatK_mul]
            have h18 : ofNatK K 18 = ofNatK K 6 * ofNatK K 3 := by rw [← ofNatK_mul]
            have h26 : ofNatK K 2 * ofNatK K 6 = ofNatK K 12 := by rw [← ofNatK_mul]
            rw [h24, h18, mul4_comm (ofNatK K 12) r (ofNatK K 12) r,
                ← F.mul_assoc (ofNatK K 12 * ofNatK K 2), F.mul_assoc (ofNatK K 12) (ofNatK K 2),
                ← F.mul_assoc (ofNatK K 2) (ofNatK K 6) (ofNatK K 3), h26,
                F.mul_comm (ofNatK K 12) (ofNatK K 3), ← F.mul_assoc (ofNatK K 12) (ofNatK K 3),
                F.mul_comm (ofNatK K 12) (ofNatK K 3), F.mul_assoc (ofNatK K 3), F.mul_assoc (ofNatK K 3)]
          · unfold c
            have h24 : ofNatK K 24 = ofNatK K 12 * ofNatK K 2 := by rw [← ofNatK_mul]
            have h26 : ofNatK K 2 * ofNatK K 6 = ofNatK K 12 := by rw [← ofNatK_mul]
            rw [h24, ← F.mul_assoc (ofNatK K 12 * ofNatK K 2), ← F.mul_assoc (ofNatK K 12 * ofNatK K 2),
                F.mul_assoc (ofNatK K 12) (ofNatK K 2) (ofNatK K 6), h26,
                F.mul_assoc (ofNatK K 12) (ofNatK K 12) r]
        have hR : ofNatK K 24 * (ofNatK K 8 * r * S2 + sq S2) =
            ofNatK K 16 * c * S2 + ofNatK K 24 * sq S2 := by
          rw [F.left_distrib]; congr 1
          unfold c
          have h24 : ofNatK K 24 = ofNatK K 2 * ofNatK K 12 := by rw [← ofNatK_mul]
          have h28 : ofNatK K 2 * ofNatK K 8 = ofNatK K 16 := by rw [← ofNatK_mul]
          rw [h24, ← F.mul_assoc (ofNatK K 2 * ofNatK K 12), ← F.mul_assoc (ofNatK K 2 * ofNatK K 12),
              F.mul_assoc (ofNatK K 2) (ofNatK K 12) (ofNatK K 8), F.mul_comm (ofNatK K 12) (ofNatK K 8),
              ← F.mul_assoc (ofNatK K 2) (ofNatK K 8) (ofNatK K 12), h28,
              F.mul_assoc (ofNatK K 16) (ofNatK K 12) r]
        rw [hL, hR] at h24
        have h16 : ofNatK K 16 * c * S2 = ofNatK K 12 * c * S2 + ofNatK K 4 * c * S2 := by
          rw [← right_distrib, ← right_distrib, ← ofNatK_add]
        rw [h16, F.add_assoc (ofNatK K 12 * c * S2), F.add_comm (ofNatK K 12 * c * S2)] at h24
        have hsub := add_lt_add_right h24 (-(ofNatK K 12 * c * S2))
        rw [F.add_assoc (ofNatK K 3 * sq c), F.add_neg_cancel, add_zero,
            F.add_assoc (ofNatK K 4 * c * S2 + ofNatK K 24 * sq S2), F.add_neg_cancel, add_zero] at hsub
        exact hsub
      -- Now 3 * (5*c)^2 < 20 * (5*c) * S2 + 600 * S2^2, while 5*c > 18*S2 implies:
      --   3 * (5*c)^2 > 3 * 18 * S2 * (5*c) = 54 * (5*c) * S2 = 20 * (5*c) * S2 + 34 * (5*c) * S2
      --   > 20 * (5*c) * S2 + 34 * 18 * S2^2 = 20 * (5*c) * S2 + 612 * S2^2 > 20 * (5*c) * S2 + 600 * S2^2!
      -- WHOA!! TWO LINES!! NO SQUARING OF d NEEDED!!
      have h25 := mul_lt_mul_of_pos_left h3c (ofNatK_pos (by decide : 0 < 25))
      have hL25 : ofNatK K 25 * (ofNatK K 3 * sq c) = ofNatK K 3 * sq (ofNatK K 5 * c) := by
        unfold sq
        have h25 : ofNatK K 25 = ofNatK K 5 * ofNatK K 5 := by rw [← ofNatK_mul]
        rw [h25, mul4_comm (ofNatK K 5) c (ofNatK K 5) c, ← F.mul_assoc (ofNatK K 5 * ofNatK K 5),
            F.mul_comm (ofNatK K 5 * ofNatK K 5) (ofNatK K 3), F.mul_assoc (ofNatK K 3)]
      have hR25 : ofNatK K 25 * (ofNatK K 4 * c * S2 + ofNatK K 24 * sq S2) =
          ofNatK K 20 * (ofNatK K 5 * c) * S2 + ofNatK K 25 * (ofNatK K 24 * sq S2) := by
        rw [F.left_distrib]; congr 1
        have h25 : ofNatK K 25 = ofNatK K 5 * ofNatK K 5 := by rw [← ofNatK_mul]
        have h20 : ofNatK K 5 * ofNatK K 4 = ofNatK K 20 := by rw [← ofNatK_mul]
        rw [h25, ← F.mul_assoc (ofNatK K 5 * ofNatK K 5), ← F.mul_assoc (ofNatK K 5 * ofNatK K 5),
            F.mul_assoc (ofNatK K 5) (ofNatK K 5) (ofNatK K 4), F.mul_comm (ofNatK K 5) (ofNatK K 4),
            ← F.mul_assoc (ofNatK K 5) (ofNatK K 4) (ofNatK K 5), h20,
            F.mul_assoc (ofNatK K 20) (ofNatK K 5) c]
      rw [hL25, hR25] at h25
      have h5c_pos : 0 < ofNatK K 5 * c := lt_trans (mul_pos (ofNatK_pos (by decide)) hS2) hc_lo
      have hlb1 : ofNatK K 54 * (ofNatK K 5 * c) * S2 < ofNatK K 3 * sq (ofNatK K 5 * c) := by
        unfold sq
        have h := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hc_lo h5c_pos) (ofNatK_pos (by decide : 0 < 3))
        have h54 : ofNatK K 3 * ofNatK K 18 = ofNatK K 54 := by rw [← ofNatK_mul]
        rw [← F.mul_assoc (ofNatK K 3), ← F.mul_assoc (ofNatK K 3), h54,
            F.mul_assoc (ofNatK K 54), F.mul_comm S2 (ofNatK K 5 * c), ← F.mul_assoc (ofNatK K 54)] at h
        exact h
      have hlb2 : ofNatK K 20 * (ofNatK K 5 * c) * S2 + ofNatK K 25 * (ofNatK K 24 * sq S2) <
          ofNatK K 54 * (ofNatK K 5 * c) * S2 := by
        have h54 : ofNatK K 54 * (ofNatK K 5 * c) * S2 =
            ofNatK K 20 * (ofNatK K 5 * c) * S2 + ofNatK K 34 * (ofNatK K 5 * c) * S2 := by
          rw [← right_distrib, ← right_distrib, ← ofNatK_add]
        rw [h54]
        apply add_lt_add_left
        have h1 : ofNatK K 34 * (ofNatK K 18 * S2) * S2 < ofNatK K 34 * (ofNatK K 5 * c) * S2 :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc_lo (ofNatK_pos (by decide : 0 < 34))) hS2
        have h2 : ofNatK K 25 * (ofNatK K 24 * sq S2) ≤ ofNatK K 34 * (ofNatK K 18 * S2) * S2 := by
          unfold sq
          rw [← F.mul_assoc (ofNatK K 25), ← F.mul_assoc (ofNatK K 34), F.mul_assoc (ofNatK K 34 * ofNatK K 18)]
          have hcmp : ofNatK K 25 * ofNatK K 24 ≤ ofNatK K 34 * ofNatK K 18 := by
            rw [← ofNatK_mul, ← ofNatK_mul]; exact ofNatK_le_ofNatK (by decide : 25 * 24 ≤ 34 * 18)
          exact mul_le_mul_of_nonneg_right hcmp (sq_nonneg S2)
        exact lt_of_le_of_lt h2 h1
      exact not_le_of_lt (lt_trans hlb2 hlb1) (le_of_lt h25)

-- Pure Nat helper for k0_zero_small_c (fast, no cubic expansion!)
theorem k0_zero_small_c_nat_11 (n : Nat) (hn : 11 ≤ n) :
    (2 * n - 6) * n * 3 * (n - 1) + 3 * ((2 * n - 6) * n * 12) <
    3 * (2 * (n - 1) * (n - 1) * (2 * n - 4)) + 2 * (n - 1) * (n - 1) * (n - 4) := by
  by_cases hn15 : 15 ≤ n
  · -- For n >= 15: LHS = 3*(2n-6) * (n*(n+11)) < (7n-16) * (2*(n-1)*(n-1)) = RHS!
    have hL : (2 * n - 6) * n * 3 * (n - 1) + 3 * ((2 * n - 6) * n * 12) =
        (3 * (2 * n - 6)) * (n * (n + 11)) := by
      have ha : (2 * n - 6) * n * 3 * (n - 1) = (3 * (2 * n - 6)) * (n * (n - 1)) := by
        rw [Nat.mul_assoc (2 * n - 6) n 3, Nat.mul_comm n 3, ← Nat.mul_assoc (2 * n - 6) 3 n,
            Nat.mul_comm (2 * n - 6) 3, Nat.mul_assoc (3 * (2 * n - 6)) n (n - 1)]
      have hb : 3 * ((2 * n - 6) * n * 12) = (3 * (2 * n - 6)) * (n * 12) := by
        rw [Nat.mul_assoc (2 * n - 6) n 12, ← Nat.mul_assoc 3 (2 * n - 6) (n * 12)]
      rw [ha, hb, ← Nat.mul_add, ← Nat.mul_add]
      congr 2; omega
    have hR : 3 * (2 * (n - 1) * (n - 1) * (2 * n - 4)) + 2 * (n - 1) * (n - 1) * (n - 4) =
        (7 * n - 16) * (2 * (n - 1) * (n - 1)) := by
      have ha : 3 * (2 * (n - 1) * (n - 1) * (2 * n - 4)) =
          (3 * (2 * n - 4)) * (2 * (n - 1) * (n - 1)) := by
        rw [Nat.mul_comm (2 * (n - 1) * (n - 1)) (2 * n - 4), ← Nat.mul_assoc 3 (2 * n - 4)]
      have hb : 2 * (n - 1) * (n - 1) * (n - 4) = (n - 4) * (2 * (n - 1) * (n - 1)) :=
        Nat.mul_comm _ _
      rw [ha, hb, ← Nat.add_mul]
      congr 1; omega
    rw [hL, hR]
    have h1 : 3 * (2 * n - 6) < 7 * n - 16 := by omega
    have h2 : n * (n + 11) ≤ 2 * (n - 1) * (n - 1) := by
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 15 := ⟨n - 15, by omega⟩
      have hm1 : m + 15 - 1 = m + 14 := by omega
      rw [hm1]
      simp only [Nat.add_mul, Nat.mul_add]
      have h2m : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
      rw [h2m]; omega
    have hpos : 0 < n * (n + 11) := Nat.mul_pos (by omega) (by omega)
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h1 hpos) (Nat.mul_le_mul_left _ h2)
  · have hcases : n = 11 ∨ n = 12 ∨ n = 13 ∨ n = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl <;> decide

-- Helper 5d.9: k0 = 0, small c (SubA):
-- If n >= 11 and 3*c <= 4*S2, OR n in {9, 10} and 5*c <= 6*S2,
-- then (2 - 6/n) * S2 < Psi2 z i0 via centered Young pairwise max bound!
theorem k0_zero_small_c {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hsmall : (11 ≤ n ∧ ofNatK K 3 * (ofNatK K n * remSumSq z i0) ≤ ofNatK K 4 * normSq z) ∨
              ((n = 9 ∨ n = 10) ∧ ofNatK K 5 * (ofNatK K n * remSumSq z i0) ≤ ofNatK K 6 * normSq z)) :
    (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * normSq z < Psi2 z i0 := by
  let S2 := normSq z
  let r := remSumSq z i0
  let c := ofNatK K n * r
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  have hn1_pos : (0 : K) < ofNatK K (n - 1) := ofNatK_pos (by omega)
  have hn1_ne : ofNatK K (n - 1) ≠ 0 := ne_of_gt hn1_pos
  have hc_ge : S2 ≤ c := normSq_le_n_mul_remSumSq (Nat.le_trans (by decide) hn) z i0 hsum
  let d := c - S2
  have hd_nn : 0 ≤ d := sub_nonneg.mpr hc_ge
  have hc_eq : c = S2 + d := by unfold d; rw [F.add_comm, sub_add_cancel]
  let M := ofNatK K 3 * (c - S2) / ofNatK K (n - 1) + ofNatK K 12 * S2 / sq (ofNatK K (n - 1))
  have hM_pos : 0 < M := by
    have h1 : 0 ≤ ofNatK K 3 * (c - S2) / ofNatK K (n - 1) :=
      div_nonneg (F.mul_nonneg _ _ (ofNatK_nonneg 3) hd_nn) hn1_pos
    have h2 : 0 < ofNatK K 12 * S2 / sq (ofNatK K (n - 1)) :=
      div_pos (mul_pos (ofNatK_pos (by decide)) hS2) (mul_pos hn1_pos hn1_pos)
    have h := add_lt_add_of_le_of_lt h1 h2; rw [F.zero_add] at h; exact h
  have hmax_pair := Psi2_ge_of_pair_max hn z i0 M hS2 hM_pos
    (fun u v hu hv huv => pair_sq_le_centered_young hn z i0 hsum u v hu hv huv)
  have hS2_2_eq := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
  have hlt1 : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 < S2_2 z i0 := by
    rw [hS2_2_eq]
    have hmul : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 * ofNatK K n <
        (ofNatK K (n - 4) * r + S2) * ofNatK K n := by
      have hL : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 * ofNatK K n = ofNatK K (2 * n - 6) * S2 := by
        rw [F.mul_assoc _ S2, F.mul_comm S2 (ofNatK K n), ← F.mul_assoc _ (ofNatK K n),
            sub_mul, div_mul_cancel hn_ne]
        congr 1; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]; congr 1; omega
      have hR : (ofNatK K (n - 4) * r + S2) * ofNatK K n = ofNatK K (n - 4) * c + ofNatK K n * S2 := by
        unfold c; rw [right_distrib, F.mul_comm S2 (ofNatK K n), F.mul_assoc (ofNatK K (n - 4)), F.mul_comm r (ofNatK K n)]
      rw [hL, hR]
      have h1 : ofNatK K (n - 4) * S2 ≤ ofNatK K (n - 4) * c :=
        mul_le_mul_of_nonneg_left hc_ge (ofNatK_nonneg (n - 4))
      have h2 : ofNatK K (2 * n - 6) * S2 < ofNatK K (n - 4) * S2 + ofNatK K n * S2 := by
        rw [← right_distrib, ← ofNatK_add]
        exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by omega)) hS2
      exact lt_of_lt_of_le h2 (add_le_add_right h1 _)
    by_cases hle : ofNatK K (n - 4) * r + S2 ≤ (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2
    · exact False.elim (not_le_of_lt hmul (mul_le_mul_of_nonneg_right hle (le_of_lt hn_pos)))
    · exact lt_of_not_le hle
  have hlt2 : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 <
      (ofNatK K 2 * S2 / (ofNatK K n * M)) * S2_2 z i0 := by
    rw [hS2_2_eq]
    have hnM_pos : 0 < ofNatK K n * M := mul_pos hn_pos hM_pos
    rw [F.mul_comm _ (ofNatK K (n - 4) * r + S2), ← mul_div_assoc]
    apply (lt_div_iff hnM_pos).mpr
    suffices hcore : (ofNatK K (2 * n - 6) * ofNatK K n) *
        (ofNatK K 3 * ofNatK K (n - 1) * d + ofNatK K 12 * S2) <
        ofNatK K 2 * sq (ofNatK K (n - 1)) * (ofNatK K (n - 4) * c + ofNatK K n * S2) by
      have hden_pos : 0 < ofNatK K n * sq (ofNatK K (n - 1)) := mul_pos hn_pos (mul_pos hn1_pos hn1_pos)
      have hL_eq : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 * (ofNatK K n * M) *
          (ofNatK K n * sq (ofNatK K (n - 1))) =
          S2 * ((ofNatK K (2 * n - 6) * ofNatK K n) * (ofNatK K 3 * ofNatK K (n - 1) * d + ofNatK K 12 * S2)) := by
        have h2n6 : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * ofNatK K n = ofNatK K (2 * n - 6) := by
          rw [sub_mul, div_mul_cancel hn_ne]; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]; congr 1; omega
        have hM_mul : M * sq (ofNatK K (n - 1)) = ofNatK K 3 * ofNatK K (n - 1) * d + ofNatK K 12 * S2 := by
          unfold M d
          have hsq_ne : sq (ofNatK K (n - 1)) ≠ 0 := ne_of_gt (mul_pos hn1_pos hn1_pos)
          rw [right_distrib, div_mul_cancel hsq_ne]
          congr 1
          unfold sq; rw [← F.mul_assoc, div_mul_cancel hn1_ne,
              F.mul_assoc (ofNatK K 3), F.mul_comm (c - S2) (ofNatK K (n - 1)), ← F.mul_assoc (ofNatK K 3)]
        have h1 : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 * (ofNatK K n * M) =
            S2 * (ofNatK K (2 * n - 6) * M) := by
          rw [F.mul_comm _ S2, F.mul_assoc S2]
          congr 1
          rw [← F.mul_assoc _ (ofNatK K n) M, h2n6]
        rw [h1, F.mul_assoc S2, ← F.mul_assoc (ofNatK K (2 * n - 6) * M),
            F.mul_assoc (ofNatK K (2 * n - 6)) M (ofNatK K n), F.mul_comm M (ofNatK K n),
            ← F.mul_assoc (ofNatK K (2 * n - 6)) (ofNatK K n) M,
            F.mul_assoc (ofNatK K (2 * n - 6) * ofNatK K n) M (sq (ofNatK K (n - 1))), hM_mul]
      have hR_eq : (ofNatK K (n - 4) * r + S2) * (ofNatK K 2 * S2) *
          (ofNatK K n * sq (ofNatK K (n - 1))) =
          S2 * (ofNatK K 2 * sq (ofNatK K (n - 1)) * (ofNatK K (n - 4) * c + ofNatK K n * S2)) := by
        have hnc : (ofNatK K (n - 4) * r + S2) * ofNatK K n = ofNatK K (n - 4) * c + ofNatK K n * S2 := by
          unfold c; rw [right_distrib, F.mul_assoc (ofNatK K (n - 4)), F.mul_comm r (ofNatK K n), F.mul_comm S2 (ofNatK K n)]
        rw [F.mul_comm (ofNatK K 2) S2, ← F.mul_assoc (ofNatK K (n - 4) * r + S2) S2 (ofNatK K 2),
            F.mul_comm (ofNatK K (n - 4) * r + S2) S2, F.mul_assoc S2, F.mul_assoc S2]
        congr 1
        rw [F.mul_assoc (ofNatK K (n - 4) * r + S2) (ofNatK K 2),
            F.mul_comm (ofNatK K 2) (ofNatK K n * sq (ofNatK K (n - 1))),
            ← F.mul_assoc (ofNatK K (n - 4) * r + S2), ← F.mul_assoc (ofNatK K (n - 4) * r + S2), hnc,
            F.mul_comm (ofNatK K (n - 4) * c + ofNatK K n * S2) (sq (ofNatK K (n - 1))),
            F.mul_comm _ (ofNatK K 2), ← F.mul_assoc (ofNatK K 2)]
      have hmul := mul_lt_mul_of_pos_left hcore hS2
      rw [← hL_eq, ← hR_eq] at hmul
      by_cases hle : (ofNatK K (n - 4) * r + S2) * (ofNatK K 2 * S2) ≤
          (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 * (ofNatK K n * M)
      · exact False.elim (not_le_of_lt hmul (mul_le_mul_of_nonneg_right hle (le_of_lt hden_pos)))
      · exact lt_of_not_le hle
    let Ld := (2 * n - 6) * n * 3 * (n - 1)
    let Rd := 2 * (n - 1) * (n - 1) * (n - 4)
    let LS := (2 * n - 6) * n * 12
    let RS := 2 * (n - 1) * (n - 1) * (2 * n - 4)
    have hLd_ge : Rd ≤ Ld := by
      unfold Ld Rd
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 9 := ⟨n - 9, by omega⟩
      have h1 : m + 9 - 1 = m + 8 := by omega
      have h2 : m + 9 - 4 = m + 5 := by omega
      have h3 : 2 * (m + 9) - 6 = 2 * m + 12 := by omega
      rw [h1, h2, h3]
      have hstep : 2 * (m + 8) * (m + 5) ≤ (2 * m + 12) * (m + 9) * 3 := by
        simp only [Nat.add_mul, Nat.mul_add]
        have hm1 : 2 * m * m = 2 * (m * m) := Nat.mul_assoc 2 m m
        rw [hm1]; omega
      have hmul := Nat.mul_le_mul_right (m + 8) hstep
      have hL : 2 * (m + 8) * (m + 8) * (m + 5) = 2 * (m + 8) * (m + 5) * (m + 8) := by
        rw [Nat.mul_assoc (2 * (m + 8)), Nat.mul_comm (m + 8) (m + 5), ← Nat.mul_assoc (2 * (m + 8))]
      rw [hL]; exact hmul
    have hLHS_eq : (ofNatK K (2 * n - 6) * ofNatK K n) *
        (ofNatK K 3 * ofNatK K (n - 1) * d + ofNatK K 12 * S2) =
        ofNatK K Ld * d + ofNatK K LS * S2 := by
      rw [F.left_distrib]; congr 1
      · unfold Ld; rw [← F.mul_assoc, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_mul]
      · unfold LS; rw [← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul]
    have hRHS_eq : ofNatK K 2 * sq (ofNatK K (n - 1)) * (ofNatK K (n - 4) * c + ofNatK K n * S2) =
        ofNatK K Rd * d + ofNatK K RS * S2 := by
      rw [hc_eq, F.left_distrib (ofNatK K (n - 4)), F.add_assoc (ofNatK K (n - 4) * S2),
          F.add_comm (ofNatK K (n - 4) * d) (ofNatK K n * S2), ← F.add_assoc (ofNatK K (n - 4) * S2),
          ← right_distrib, ← ofNatK_add, F.add_comm _ (ofNatK K (n - 4) * d), F.left_distrib]
      have h2n4 : n - 4 + n = 2 * n - 4 := by omega
      rw [h2n4]; congr 1
      · unfold Rd sq; rw [← F.mul_assoc, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_mul]
      · unfold RS sq; rw [← F.mul_assoc, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_mul]
    rw [hLHS_eq, hRHS_eq]
    rcases hsmall with ⟨hn11, hc34⟩ | ⟨hn910, hc56⟩
    · have h3d : ofNatK K 3 * d ≤ S2 := by
        unfold d; rw [mul_sub]
        have h3S : ofNatK K 3 * c - ofNatK K 3 * S2 ≤ ofNatK K 4 * S2 - ofNatK K 3 * S2 := by
          simp only [F.sub_eq_add_neg]; exact add_le_add_right hc34 _
        have h43 : ofNatK K 4 * S2 - ofNatK K 3 * S2 = S2 := by
          rw [← sub_mul]; have h4 : ofNatK K 4 = 1 + ofNatK K 3 := by
            have h13 : ofNatK K 4 = ofNatK K 1 + ofNatK K 3 := ofNatK_add (K := K) 1 3
            have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
            rw [h1] at h13; exact h13
          rw [h4, add_sub_cancel, F.one_mul]
        rw [h43] at h3S; exact h3S
      have hnat : (Ld - Rd) + 3 * LS < 3 * RS := by
        have h := k0_zero_small_c_nat_11 n hn11
        unfold Ld Rd LS RS; omega
      have h1 : ofNatK K (Ld - Rd) * (ofNatK K 3 * d) ≤ ofNatK K (Ld - Rd) * S2 :=
        mul_le_mul_of_nonneg_left h3d (ofNatK_nonneg _)
      have h2 : ofNatK K (Ld - Rd) * S2 + ofNatK K (3 * LS) * S2 < ofNatK K (3 * RS) * S2 := by
        rw [← right_distrib, ← ofNatK_add]
        exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK hnat) hS2
      have h3 := lt_of_le_of_lt (add_le_add_right h1 _) h2
      have h4 := add_lt_add_right h3 (ofNatK K Rd * (ofNatK K 3 * d))
      have hL3 : ofNatK K (Ld - Rd) * (ofNatK K 3 * d) + ofNatK K (3 * LS) * S2 + ofNatK K Rd * (ofNatK K 3 * d) =
          ofNatK K 3 * (ofNatK K Ld * d + ofNatK K LS * S2) := by
        rw [F.add_comm _ (ofNatK K (3 * LS) * S2), F.add_assoc (ofNatK K (3 * LS) * S2),
            ← right_distrib (ofNatK K (Ld - Rd)) (ofNatK K Rd), ← ofNatK_add, Nat.sub_add_cancel hLd_ge,
            F.add_comm (ofNatK K (3 * LS) * S2), F.left_distrib (ofNatK K 3)]
        congr 1
        · rw [← F.mul_assoc (ofNatK K Ld), F.mul_comm (ofNatK K Ld) (ofNatK K 3), F.mul_assoc (ofNatK K 3)]
        · rw [ofNatK_mul, F.mul_assoc (ofNatK K 3)]
      have hR3 : ofNatK K (3 * RS) * S2 + ofNatK K Rd * (ofNatK K 3 * d) =
          ofNatK K 3 * (ofNatK K Rd * d + ofNatK K RS * S2) := by
        rw [F.add_comm, F.left_distrib (ofNatK K 3)]
        congr 1
        · rw [← F.mul_assoc (ofNatK K Rd), F.mul_comm (ofNatK K Rd) (ofNatK K 3), F.mul_assoc (ofNatK K 3)]
        · rw [ofNatK_mul, F.mul_assoc (ofNatK K 3)]
      rw [hL3, hR3] at h4
      by_cases hle : ofNatK K Rd * d + ofNatK K RS * S2 ≤ ofNatK K Ld * d + ofNatK K LS * S2
      · exact False.elim (not_le_of_lt h4 (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 3)))
      · exact lt_of_not_le hle
    · have h5d : ofNatK K 5 * d ≤ S2 := by
        unfold d; rw [mul_sub]
        have h5S : ofNatK K 5 * c - ofNatK K 5 * S2 ≤ ofNatK K 6 * S2 - ofNatK K 5 * S2 := by
          simp only [F.sub_eq_add_neg]; exact add_le_add_right hc56 _
        have h65 : ofNatK K 6 * S2 - ofNatK K 5 * S2 = S2 := by
          rw [← sub_mul]; have h6 : ofNatK K 6 = 1 + ofNatK K 5 := by
            have h15 : ofNatK K 6 = ofNatK K 1 + ofNatK K 5 := ofNatK_add (K := K) 1 5
            have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
            rw [h1] at h15; exact h15
          rw [h6, add_sub_cancel, F.one_mul]
        rw [h65] at h5S; exact h5S
      have hnat : (Ld - Rd) + 5 * LS < 5 * RS := by
        unfold Ld Rd LS RS
        rcases hn910 with rfl | rfl <;> decide
      have h1 : ofNatK K (Ld - Rd) * (ofNatK K 5 * d) ≤ ofNatK K (Ld - Rd) * S2 :=
        mul_le_mul_of_nonneg_left h5d (ofNatK_nonneg _)
      have h2 : ofNatK K (Ld - Rd) * S2 + ofNatK K (5 * LS) * S2 < ofNatK K (5 * RS) * S2 := by
        rw [← right_distrib, ← ofNatK_add]
        exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK hnat) hS2
      have h3 := lt_of_le_of_lt (add_le_add_right h1 _) h2
      have h4 := add_lt_add_right h3 (ofNatK K Rd * (ofNatK K 5 * d))
      have hL5 : ofNatK K (Ld - Rd) * (ofNatK K 5 * d) + ofNatK K (5 * LS) * S2 + ofNatK K Rd * (ofNatK K 5 * d) =
          ofNatK K 5 * (ofNatK K Ld * d + ofNatK K LS * S2) := by
        rw [F.add_comm _ (ofNatK K (5 * LS) * S2), F.add_assoc (ofNatK K (5 * LS) * S2),
            ← right_distrib (ofNatK K (Ld - Rd)) (ofNatK K Rd), ← ofNatK_add, Nat.sub_add_cancel hLd_ge,
            F.add_comm (ofNatK K (5 * LS) * S2), F.left_distrib (ofNatK K 5)]
        congr 1
        · rw [← F.mul_assoc (ofNatK K Ld), F.mul_comm (ofNatK K Ld) (ofNatK K 5), F.mul_assoc (ofNatK K 5)]
        · rw [ofNatK_mul, F.mul_assoc (ofNatK K 5)]
      have hR5 : ofNatK K (5 * RS) * S2 + ofNatK K Rd * (ofNatK K 5 * d) =
          ofNatK K 5 * (ofNatK K Rd * d + ofNatK K RS * S2) := by
        rw [F.add_comm, F.left_distrib (ofNatK K 5)]
        congr 1
        · rw [← F.mul_assoc (ofNatK K Rd), F.mul_comm (ofNatK K Rd) (ofNatK K 5), F.mul_assoc (ofNatK K 5)]
        · rw [ofNatK_mul, F.mul_assoc (ofNatK K 5)]
      rw [hL5, hR5] at h4
      by_cases hle : ofNatK K Rd * d + ofNatK K RS * S2 ≤ ofNatK K Ld * d + ofNatK K LS * S2
      · exact False.elim (not_le_of_lt h4 (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 5)))
      · exact lt_of_not_le hle
  by_cases hM : M ≤ ofNatK K 2 * S2 / ofNatK K n
  · rw [ite_eq_left hM] at hmax_pair
    exact lt_of_lt_of_le hlt1 hmax_pair
  · rw [ite_eq_right hM] at hmax_pair
    exact lt_of_lt_of_le hlt2 hmax_pair

-- Helper 5d.10: k0 = 0, mid c (SubB):
-- For ALL n >= 9, if c <= 3*S2 and either (11 <= n ∧ 4*S2 <= 3*c) or ((n = 9 ∨ n = 10) ∧ 6*S2 <= 5*c),
-- then (2 - 6/n) * S2 < Psi2 z i0!
theorem k0_zero_mid_c {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hc_lo : (11 ≤ n ∧ ofNatK K 4 * normSq z ≤ ofNatK K 3 * (ofNatK K n * remSumSq z i0)) ∨
             ((n = 9 ∨ n = 10) ∧ ofNatK K 6 * normSq z ≤ ofNatK K 5 * (ofNatK K n * remSumSq z i0)))
    (hc_hi : ofNatK K n * remSumSq z i0 ≤ ofNatK K 3 * normSq z) :
    (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * normSq z < Psi2 z i0 := by
  let S2 := normSq z
  let r := remSumSq z i0
  let c := ofNatK K n * r
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  have hS2_ne : S2 ≠ 0 := ne_of_gt hS2
  have hS2_2_eq := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
  have hc_pos : 0 < c := by
    have hge := normSq_le_n_mul_remSumSq (Nat.le_trans (by decide) hn) z i0 hsum
    exact lt_of_lt_of_le hS2 hge
  let L := S2_2 z i0 - (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 -
      (ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r)
  let A8 := ofNatK K 8 * (c * S2) - ofNatK K 8 * sq S2 - sq c
  let B4 := ofNatK K 24 * sq S2 - ofNatK K 16 * (c * S2) + ofNatK K 3 * sq c
  have h8nS2_pos : 0 < ofNatK K 8 * ofNatK K n * S2 :=
    mul_pos (mul_pos (ofNatK_pos (by decide)) hn_pos) hS2
  have h8nS2_L : ofNatK K 8 * ofNatK K n * S2 * L = ofNatK K n * A8 + ofNatK K 2 * B4 := by
    unfold L A8 B4; rw [hS2_2_eq, mul_sub, mul_sub]
    have h8S2_ne : ofNatK K 8 * S2 ≠ 0 := ne_of_gt (mul_pos (ofNatK_pos (by decide)) hS2)
    have t1 : ofNatK K 8 * ofNatK K n * S2 * (ofNatK K (n - 4) * r + S2) =
        ofNatK K (8 * (n - 4)) * (c * S2) + ofNatK K (8 * n) * sq S2 := by
      unfold c sq; rw [F.left_distrib]; congr 1
      · rw [F.mul_assoc (ofNatK K 8 * ofNatK K n) S2, F.mul_comm S2 (ofNatK K (n - 4) * r),
            ← F.mul_assoc (ofNatK K 8 * ofNatK K n), F.mul_assoc (ofNatK K 8) (ofNatK K n),
            F.mul_comm (ofNatK K n) (ofNatK K (n - 4) * r),
            ← F.mul_assoc (ofNatK K 8), ← F.mul_assoc (ofNatK K 8), ← ofNatK_mul,
            F.mul_assoc (ofNatK K (8 * (n - 4))), F.mul_assoc (ofNatK K (8 * (n - 4))),
            F.mul_comm r (ofNatK K n)]
      · rw [F.mul_assoc (ofNatK K 8 * ofNatK K n), ← ofNatK_mul]
    have t2 : ofNatK K 8 * ofNatK K n * S2 * ((ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2) =
        ofNatK K (16 * n - 48) * sq S2 := by
      have h2n6 : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * ofNatK K n = ofNatK K (2 * n - 6) := by
        rw [sub_mul, div_mul_cancel hn_ne]; apply sub_eq_of_eq_add; rw [← ofNatK_mul, ← ofNatK_add]; congr 1; omega
      unfold sq
      rw [← F.mul_assoc (ofNatK K 8 * ofNatK K n * S2),
          F.mul_assoc (ofNatK K 8 * ofNatK K n) S2, F.mul_comm S2 (ofNatK K 2 - ofNatK K 6 / ofNatK K n),
          ← F.mul_assoc (ofNatK K 8 * ofNatK K n), F.mul_assoc (ofNatK K 8) (ofNatK K n),
          F.mul_comm (ofNatK K n), h2n6, ← ofNatK_mul, F.mul_assoc (ofNatK K (8 * (2 * n - 6)))]
      congr 1; congr 1; omega
    have t3 : ofNatK K 8 * ofNatK K n * S2 * ((ofNatK K n / (ofNatK K 8 * S2)) * (ofNatK K (n - 6) * sq r)) =
        ofNatK K (n - 6) * sq c := by
      have hre : ofNatK K 8 * ofNatK K n * S2 = ofNatK K n * (ofNatK K 8 * S2) := by
        rw [F.mul_comm (ofNatK K 8) (ofNatK K n), F.mul_assoc (ofNatK K n)]
      rw [hre, ← F.mul_assoc (ofNatK K n * (ofNatK K 8 * S2)),
          F.mul_assoc (ofNatK K n) (ofNatK K 8 * S2), F.mul_comm (ofNatK K 8 * S2),
          div_mul_cancel h8S2_ne, F.mul_assoc (ofNatK K n) (ofNatK K n)]
      unfold c sq
      rw [← F.mul_assoc (ofNatK K n) (ofNatK K n), ← F.mul_assoc (ofNatK K n * ofNatK K n),
          F.mul_comm (ofNatK K n * ofNatK K n) (ofNatK K (n - 6)),
          F.mul_assoc (ofNatK K (n - 6)), mul4_comm (ofNatK K n) r (ofNatK K n) r]
    rw [t1, t2, t3, mul_sub, mul_sub, F.left_distrib (ofNatK K 2), mul_sub]
    have r1 : ofNatK K n * (ofNatK K 8 * (c * S2)) = ofNatK K (8 * n) * (c * S2) := by
      rw [← F.mul_assoc, F.mul_comm (ofNatK K n) (ofNatK K 8), ← ofNatK_mul]
    have r2 : ofNatK K n * (ofNatK K 8 * sq S2) = ofNatK K (8 * n) * sq S2 := by
      rw [← F.mul_assoc, F.mul_comm (ofNatK K n) (ofNatK K 8), ← ofNatK_mul]
    have r3 : ofNatK K 2 * (ofNatK K 24 * sq S2) = ofNatK K 48 * sq S2 := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have r4 : ofNatK K 2 * (ofNatK K 16 * (c * S2)) = ofNatK K 32 * (c * S2) := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    have r5 : ofNatK K 2 * (ofNatK K 3 * sq c) = ofNatK K 6 * sq c := by
      rw [← F.mul_assoc, ← ofNatK_mul]
    rw [r1, r2, r3, r4, r5]
    have hcs : ofNatK K (8 * n) * (c * S2) = ofNatK K (8 * (n - 4)) * (c * S2) + ofNatK K 32 * (c * S2) := by
      rw [← right_distrib, ← ofNatK_add]; congr 1; congr 1; omega
    have hss : ofNatK K (16 * n - 48) * sq S2 + ofNatK K 48 * sq S2 =
        ofNatK K (8 * n) * sq S2 + ofNatK K (8 * n) * sq S2 := by
      rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]; congr 1; congr 1; omega
    have hcc : ofNatK K n * sq c = ofNatK K (n - 6) * sq c + ofNatK K 6 * sq c := by
      rw [← right_distrib, ← ofNatK_add]; congr 1; congr 1; omega
    rw [hcs, hcc]
    let X1 := ofNatK K (8 * (n - 4)) * (c * S2); let X2 := ofNatK K 32 * (c * S2)
    let Y1 := ofNatK K (8 * n) * sq S2; let Y2 := ofNatK K (16 * n - 48) * sq S2; let Y3 := ofNatK K 48 * sq S2
    let Z1 := ofNatK K (n - 6) * sq c; let Z2 := ofNatK K 6 * sq c
    change X1 + Y1 - Y2 - Z1 = (X1 + X2) - Y1 - (Z1 + Z2) + (Y3 - X2 + Z2)
    have hY : Y2 + Y3 = Y1 + Y1 := hss
    apply sub_eq_of_eq_add; apply sub_eq_of_eq_add
    simp only [F.sub_eq_add_neg, neg_add]
    have hR1 : (X1 + X2 + -Y1 + (-Z1 + -Z2) + (Y3 + -X2 + Z2)) + Z1 + Y2 =
        X1 + -Y1 + (Y2 + Y3) := by
      rw [F.add_assoc (X1 + X2 + -Y1) (-Z1 + -Z2) (Y3 + -X2 + Z2),
          F.add_assoc (X1 + X2 + -Y1) ((-Z1 + -Z2) + (Y3 + -X2 + Z2)) Z1,
          F.add_assoc (X1 + X2 + -Y1) (((-Z1 + -Z2) + (Y3 + -X2 + Z2)) + Z1) Y2]
      have hmid : ((-Z1 + -Z2) + (Y3 + -X2 + Z2)) + Z1 + Y2 = -X2 + (Y2 + Y3) := by
        rw [F.add_assoc (-Z1) (-Z2) (Y3 + -X2 + Z2), F.add_comm (-Z2) (Y3 + -X2 + Z2),
            F.add_assoc (Y3 + -X2) Z2 (-Z2), F.add_neg_cancel, add_zero,
            F.add_comm (-Z1) (Y3 + -X2),
            F.add_assoc (Y3 + -X2) (-Z1) Z1, neg_add_cancel, add_zero,
            F.add_comm Y3 (-X2), F.add_assoc (-X2) Y3 Y2, F.add_comm Y3 Y2]
      rw [← F.add_assoc (X1 + X2 + -Y1) (((-Z1 + -Z2) + (Y3 + -X2 + Z2)) + Z1) Y2,
          F.add_assoc (X1 + X2 + -Y1) (((-Z1 + -Z2) + (Y3 + -X2 + Z2)) + Z1) Y2,
          hmid, F.add_assoc X1 X2 (-Y1), F.add_comm X2 (-Y1), ← F.add_assoc X1 (-Y1) X2,
          F.add_assoc (X1 + -Y1) X2 (-X2 + (Y2 + Y3)), ← F.add_assoc X2 (-X2) (Y2 + Y3),
          F.add_neg_cancel, F.zero_add]
    rw [hR1, hY, F.add_assoc X1 (-Y1) (Y1 + Y1), ← F.add_assoc (-Y1) Y1 Y1, neg_add_cancel, F.zero_add]
  suffices hmain : 0 < ofNatK K n * A8 + ofNatK K 2 * B4 ∧
      ofNatK K 16 * (ofNatK K n * S2 - c) * (c * sq c) < sq (ofNatK K n * A8 + ofNatK K 2 * B4) by
    have ⟨hprod_pos, hsq_strict⟩ := hmain
    have hL_pos : 0 < L := by
      by_cases hle : L ≤ 0
      · have h := mul_le_mul_of_nonneg_left hle (le_of_lt h8nS2_pos)
        rw [mul_zero, h8nS2_L] at h; exact False.elim (not_le_of_lt hprod_pos h)
      · exact lt_of_not_le hle
    apply Psi2_gt_of_sq_gap hn z i0 ((ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2) hsum hS2 hL_pos
    have hfac_pos : (0 : K) < ofNatK K 16 * sq (ofNatK K n) :=
      mul_pos (ofNatK_pos (by decide)) (mul_pos hn_pos hn_pos)
    have hLHS_eq : sq (ofNatK K n) * ((S2 - r) * (r * sq r)) * (ofNatK K 16 * sq (ofNatK K n)) =
        ofNatK K 16 * (ofNatK K n * S2 - c) * (c * sq c) := by
      unfold c sq
      rw [F.mul_comm _ (ofNatK K 16 * (ofNatK K n * ofNatK K n)),
          F.mul_assoc (ofNatK K 16), F.mul_assoc (ofNatK K 16)]
      congr 1
      have hnr3 : (ofNatK K n * r) * ((ofNatK K n * r) * (ofNatK K n * r)) =
          ofNatK K n * (ofNatK K n * ofNatK K n) * (r * (r * r)) := by
        rw [mul4_comm (ofNatK K n) r (ofNatK K n) r, mul4_comm (ofNatK K n) r (ofNatK K n * ofNatK K n) (r * r)]
      have hnsub : ofNatK K n * S2 - ofNatK K n * r = ofNatK K n * (S2 - r) := (mul_sub _ _ _).symm
      rw [hnr3, hnsub, mul4_comm (ofNatK K n) (S2 - r) (ofNatK K n * (ofNatK K n * ofNatK K n)) (r * (r * r)),
          ← F.mul_assoc (ofNatK K n * ofNatK K n)]
      congr 1
      rw [F.mul_assoc (ofNatK K n) (ofNatK K n) (ofNatK K n * ofNatK K n)]
    have hRHS_eq : ofNatK K 4 * sq S2 * sq L * (ofNatK K 16 * sq (ofNatK K n)) =
        sq (ofNatK K n * A8 + ofNatK K 2 * B4) := by
      rw [← h8nS2_L]; unfold sq
      have h64 : ofNatK K 4 * ofNatK K 16 = ofNatK K 64 := by rw [← ofNatK_mul]
      have h88 : ofNatK K 8 * ofNatK K 8 = ofNatK K 64 := by rw [← ofNatK_mul]
      rw [mul4_comm (ofNatK K 8 * ofNatK K n * S2) L, mul4_comm (ofNatK K 8 * ofNatK K n) S2,
          mul4_comm (ofNatK K 8) (ofNatK K n), h88]
      rw [F.mul_assoc (ofNatK K 4) (S2 * S2) (L * L),
          mul4_comm (ofNatK K 4) (S2 * S2 * (L * L)) (ofNatK K 16) (ofNatK K n * ofNatK K n), h64,
          F.mul_comm (S2 * S2 * (L * L)) (ofNatK K n * ofNatK K n),
          ← F.mul_assoc (ofNatK K 64) (ofNatK K n * ofNatK K n),
          ← F.mul_assoc (ofNatK K 64 * (ofNatK K n * ofNatK K n)) (S2 * S2) (L * L)]
    by_cases hle : ofNatK K 4 * sq S2 * sq L ≤ sq (ofNatK K n) * ((S2 - r) * (r * sq r))
    · have h := mul_le_mul_of_nonneg_right hle (le_of_lt hfac_pos)
      rw [hLHS_eq, hRHS_eq] at h
      exact False.elim (not_le_of_lt hsq_strict h)
    · exact lt_of_not_le hle
  -- Now split at c <= 2*S2 vs 2*S2 < c!
  by_cases hc2 : c ≤ ofNatK K 2 * S2
  · -- Subcase B1: c <= 2*S2; let t = 2*S2 - c (0 <= t)!
    let t := ofNatK K 2 * S2 - c
    have ht_nn : 0 ≤ t := sub_nonneg.mpr hc2
    have hc_eq : c = ofNatK K 2 * S2 - t := by
      unfold t; simp only [F.sub_eq_add_neg, neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]
    have hA8_eq : A8 = evalP2 4 (-4) (-1) t S2 := by
      unfold A8 evalP2; rw [hc_eq, sq_sub, sub_mul, mul_sub]
      change ofNatK K 8 * (ofNatK K 2 * S2 * S2) - ofNatK K 8 * (t * S2) - ofNatK K 8 * sq S2 -
          (sq (ofNatK K 2 * S2) + sq t - ofNatK K 2 * (ofNatK K 2 * S2 * t)) =
          ofNatK K 4 * sq S2 + -(ofNatK K 4) * (t * S2) + -(ofNatK K 1) * sq t
      have h2S : sq (ofNatK K 2 * S2) = ofNatK K 4 * sq S2 := by
        unfold sq; rw [mul4_comm (ofNatK K 2) S2, ← ofNatK_mul]
      have h16 : ofNatK K 8 * (ofNatK K 2 * S2 * S2) = ofNatK K 16 * sq S2 := by
        unfold sq; rw [F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 8), ← ofNatK_mul]
      have h4t : ofNatK K 2 * (ofNatK K 2 * S2 * t) = ofNatK K 4 * (t * S2) := by
        rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul, F.mul_assoc (ofNatK K 4), F.mul_comm S2 t]
      have h1t : -(ofNatK K 1) * sq t = -sq t := by
        have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
        rw [h1, neg_mul, F.one_mul]
      rw [h2S, h16, h4t, h1t, neg_mul]
      apply sub_eq_of_eq_add; apply sub_eq_of_eq_add
      have h16_eq : ofNatK K 16 * sq S2 = ofNatK K 4 * sq S2 + ofNatK K 4 * sq S2 + ofNatK K 8 * sq S2 := by
        rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
      have h8_eq : ofNatK K 8 * (t * S2) = ofNatK K 4 * (t * S2) + ofNatK K 4 * (t * S2) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h16_eq, h8_eq]
      let P := ofNatK K 4 * sq S2; let Q := ofNatK K 8 * sq S2; let R := ofNatK K 4 * (t * S2); let U := sq t
      change P + P + Q - (R + R) = P + -R + -U + (P + U - R) + Q
      simp only [F.sub_eq_add_neg, neg_add]
      rw [F.add_assoc (P + -R) (-U) (P + U + -R), F.add_comm P U, F.add_assoc U P (-R),
          ← F.add_assoc (-U) U (P + -R), neg_add_cancel, F.zero_add,
          add4_comm P (-R) P (-R), F.add_assoc (P + P) (-R + -R) Q, F.add_comm (-R + -R) Q,
          ← F.add_assoc (P + P) Q (-R + -R)]
    have hB4_eq : B4 = evalP2 4 4 3 t S2 := by
      unfold B4 evalP2; rw [hc_eq, sq_sub, sub_mul, mul_sub, mul_sub, F.left_distrib (ofNatK K 3)]
      change ofNatK K 24 * sq S2 - (ofNatK K 16 * (ofNatK K 2 * S2 * S2) - ofNatK K 16 * (t * S2)) +
          (ofNatK K 3 * sq (ofNatK K 2 * S2) + ofNatK K 3 * sq t - ofNatK K 3 * (ofNatK K 2 * (ofNatK K 2 * S2 * t))) =
          ofNatK K 4 * sq S2 + ofNatK K 4 * (t * S2) + ofNatK K 3 * sq t
      have h2S : ofNatK K 3 * sq (ofNatK K 2 * S2) = ofNatK K 12 * sq S2 := by
        unfold sq; rw [mul4_comm (ofNatK K 2) S2, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul]
      have h32 : ofNatK K 16 * (ofNatK K 2 * S2 * S2) = ofNatK K 32 * sq S2 := by
        unfold sq; rw [F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 16), ← ofNatK_mul]
      have h12t : ofNatK K 3 * (ofNatK K 2 * (ofNatK K 2 * S2 * t)) = ofNatK K 12 * (t * S2) := by
        rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 3),
            ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul, ← ofNatK_mul, F.mul_assoc (ofNatK K 12), F.mul_comm S2 t]
      rw [h2S, h32, h12t]
      have h36 : ofNatK K 24 * sq S2 + ofNatK K 12 * sq S2 = ofNatK K 32 * sq S2 + ofNatK K 4 * sq S2 := by
        rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
      have h16t : ofNatK K 16 * (t * S2) = ofNatK K 4 * (t * S2) + ofNatK K 12 * (t * S2) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h16t]
      let P1 := ofNatK K 24 * sq S2; let P2 := ofNatK K 12 * sq S2; let P3 := ofNatK K 32 * sq S2; let P4 := ofNatK K 4 * sq S2
      let Q1 := ofNatK K 4 * (t * S2); let Q2 := ofNatK K 12 * (t * S2); let R := ofNatK K 3 * sq t
      change P1 - (P3 - (Q1 + Q2)) + (P2 + R - Q2) = P4 + Q1 + R
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [← F.add_assoc P1 (-P3) (Q1 + Q2), F.add_assoc P2 R (-Q2), add4_comm (P1 + -P3) (Q1 + Q2) P2 (R + -Q2),
          F.add_assoc P1 (-P3) P2, F.add_comm (-P3) P2, ← F.add_assoc P1 P2 (-P3), h36,
          F.add_comm P3 P4, F.add_assoc P4 P3 (-P3), F.add_neg_cancel, add_zero,
          F.add_assoc Q1 Q2 (R + -Q2), F.add_comm R (-Q2), ← F.add_assoc Q2 (-Q2) R,
          F.add_neg_cancel, F.zero_add, ← F.add_assoc P4 Q1 R]
    have hB4_pos : 0 < B4 := by
      rw [hB4_eq]; unfold evalP2
      change 0 < ofNatK K 4 * sq S2 + ofNatK K 4 * (t * S2) + ofNatK K 3 * sq t
      have h1 : 0 < ofNatK K 4 * sq S2 := mul_pos (ofNatK_pos (by decide)) (mul_pos hS2 hS2)
      have h2 : 0 ≤ ofNatK K 4 * (t * S2) := F.mul_nonneg _ _ (ofNatK_nonneg 4) (F.mul_nonneg _ _ ht_nn (le_of_lt hS2))
      have h3 : 0 ≤ ofNatK K 3 * sq t := F.mul_nonneg _ _ (ofNatK_nonneg 3) (sq_nonneg t)
      have h12 := add_lt_add_of_lt_of_le h1 h2; rw [add_zero] at h12
      have h123 := add_lt_add_of_lt_of_le h12 h3; rw [add_zero] at h123; exact h123
    -- Note 5*t <= 4*S2 ALWAYS holds (since either 3*t <= 2*S2 or 5*t <= 4*S2), so A8 > 0 ALWAYS!
    have ht_54 : ofNatK K 5 * t ≤ ofNatK K 4 * S2 := by
      rcases hc_lo with ⟨_, hc34⟩ | ⟨_, hc56⟩
      · have h3t : ofNatK K 3 * t ≤ ofNatK K 2 * S2 := by
          unfold t; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
          apply sub_nonneg.mp
          have heq : ofNatK K 2 * S2 - (ofNatK K (3 * 2) * S2 - ofNatK K 3 * c) = ofNatK K 3 * c - ofNatK K 4 * S2 := by
            have h6 : ofNatK K (3 * 2) * S2 = ofNatK K 2 * S2 + ofNatK K 4 * S2 := by rw [← right_distrib, ← ofNatK_add]
            rw [h6]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
            rw [← F.add_assoc (ofNatK K 2 * S2), ← F.add_assoc (ofNatK K 2 * S2), F.add_neg_cancel, F.zero_add, F.add_comm]
          rw [heq]; exact sub_nonneg.mpr hc34
        have h15 : ofNatK K 3 * (ofNatK K 5 * t) ≤ ofNatK K 3 * (ofNatK K 4 * S2) := by
          have h := mul_le_mul_of_nonneg_left h3t (ofNatK_nonneg 5)
          rw [← F.mul_assoc (ofNatK K 5), ← ofNatK_mul, ← F.mul_assoc (ofNatK K 5), ← ofNatK_mul] at h
          have hle := F.le_trans _ _ _ h (mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide : 5 * 2 ≤ 3 * 4)) (le_of_lt hS2))
          rw [← F.mul_assoc (ofNatK K 3), ← ofNatK_mul, ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul, Nat.mul_comm 3 5]
          exact hle
        by_cases hlt : ofNatK K 4 * S2 < ofNatK K 5 * t
        · exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_left hlt (ofNatK_pos (by decide : 0 < 3))) h15)
        · exact le_of_not_lt hlt
      · unfold t; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
        apply sub_nonneg.mp
        have heq : ofNatK K 4 * S2 - (ofNatK K (5 * 2) * S2 - ofNatK K 5 * c) = ofNatK K 5 * c - ofNatK K 6 * S2 := by
          have h10 : ofNatK K (5 * 2) * S2 = ofNatK K 4 * S2 + ofNatK K 6 * S2 := by rw [← right_distrib, ← ofNatK_add]
          rw [h10]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
          rw [← F.add_assoc (ofNatK K 4 * S2), ← F.add_assoc (ofNatK K 4 * S2), F.add_neg_cancel, F.zero_add, F.add_comm]
        rw [heq]; exact sub_nonneg.mpr hc56
    have hA8_pos : 0 < A8 := by
      rw [hA8_eq]; unfold evalP2
      change 0 < ofNatK K 4 * sq S2 + -(ofNatK K 4) * (t * S2) + -(ofNatK K 1) * sq t
      have h1t : -(ofNatK K 1) * sq t = -sq t := by
        have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
        rw [h1, neg_mul, F.one_mul]
      rw [neg_mul, h1t]
      -- Multiply by 25: 100*S2^2 - 100*t*S2 - 25*t^2 >= 100 - 80 - 16 = 4 > 0!
      have h25t2 : ofNatK K 25 * sq t ≤ ofNatK K 16 * sq S2 := by
        unfold sq
        have h := F.le_trans _ _ _ (mul_le_mul_of_nonneg_left ht_54 (F.mul_nonneg _ _ (ofNatK_nonneg 5) ht_nn))
          (mul_le_mul_of_nonneg_right ht_54 (F.mul_nonneg _ _ (ofNatK_nonneg 4) (le_of_lt hS2)))
        rw [mul4_comm (ofNatK K 5) t (ofNatK K 5) t, ← ofNatK_mul,
            mul4_comm (ofNatK K 4) S2 (ofNatK K 4) S2, ← ofNatK_mul] at h; exact h
      have h100t : ofNatK K 100 * (t * S2) ≤ ofNatK K 80 * sq S2 := by
        unfold sq
        have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_54 (ofNatK_nonneg 20)) (le_of_lt hS2)
        rw [← F.mul_assoc (ofNatK K 20), ← ofNatK_mul, F.mul_assoc (ofNatK K 100),
            ← F.mul_assoc (ofNatK K 20), ← ofNatK_mul, F.mul_assoc (ofNatK K 80)] at h; exact h
      have hsum_le := add_le_add h100t h25t2
      rw [← right_distrib, ← ofNatK_add] at hsum_le
      have hlt : ofNatK K 100 * (t * S2) + ofNatK K 25 * sq t < ofNatK K 100 * sq S2 :=
        lt_of_le_of_lt hsum_le (mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 80 + 16 < 100)) (mul_pos hS2 hS2))
      have hsub := sub_pos.mpr hlt
      have h25fac : ofNatK K 100 * sq S2 - (ofNatK K 100 * (t * S2) + ofNatK K 25 * sq t) =
          ofNatK K 25 * (ofNatK K 4 * sq S2 + -(ofNatK K 4 * (t * S2)) + -sq t) := by
        simp only [F.sub_eq_add_neg, neg_add, F.left_distrib (ofNatK K 25), mul_neg,
            ← F.mul_assoc (ofNatK K 25), ← ofNatK_mul, ← F.add_assoc]
      rw [h25fac] at hsub
      by_cases hle : ofNatK K 4 * sq S2 + -(ofNatK K 4 * (t * S2)) + -sq t ≤ 0
      · exact False.elim (not_le_of_lt hsub (by rw [← mul_zero (ofNatK K 25)]; exact mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 25)))
      · exact lt_of_not_le hle
    refine ⟨add_pos (mul_pos hn_pos hA8_pos) (mul_pos (ofNatK_pos (by decide)) hB4_pos), ?_⟩
    -- Split on n >= 12 vs n in {9, 10, 11}!
    by_cases hn12 : 12 ≤ n
    · -- For n >= 12: 3*t <= 2*S2, and 12*A8^2 + 4*A8*B4 - 16*S2*c^3 = 16*(2*S2 - 3*t)*(4*S2^2 - t^2) >= 0!
      have ht_32 : ofNatK K 3 * t ≤ ofNatK K 2 * S2 := by
        rcases hc_lo with ⟨_, hc34⟩ | ⟨hn910, _⟩
        · unfold t; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
          apply sub_nonneg.mp
          have heq : ofNatK K 2 * S2 - (ofNatK K (3 * 2) * S2 - ofNatK K 3 * c) = ofNatK K 3 * c - ofNatK K 4 * S2 := by
            have h6 : ofNatK K (3 * 2) * S2 = ofNatK K 2 * S2 + ofNatK K 4 * S2 := by rw [← right_distrib, ← ofNatK_add]
            rw [h6]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
            rw [← F.add_assoc (ofNatK K 2 * S2), ← F.add_assoc (ofNatK K 2 * S2), F.add_neg_cancel, F.zero_add, F.add_comm]
          rw [heq]; exact sub_nonneg.mpr hc34
        · omega
      have h12_ge : ofNatK K 16 * S2 * (c * sq c) ≤ ofNatK K 12 * sq A8 + ofNatK K 4 * (A8 * B4) := by
        apply sub_nonneg.mp
        rw [hA8_eq, hB4_eq, evalP2_sq, evalP2_mul]
        have h16c3 : ofNatK K 16 * S2 * (c * sq c) =
            ofIntK K 16 * ((ofIntK K 1 * S2 + ofIntK K 0 * t) *
              ((ofIntK K 2 * S2 + ofIntK K (-1) * t) * sq (ofIntK K 2 * S2 + ofIntK K (-1) * t))) := by
          have h0 : ofIntK K 0 * t = 0 := zero_mul t
          have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
          have hm1 : ofIntK K (-1) * t = -t := by
            have h1' : ofIntK K (-1) = -(1 : K) := by show -ofNatK K 1 = -1; simp only [ofNatK, F.zero_add]
            rw [h1', neg_mul, F.one_mul]
          rw [h0, add_zero, h1, F.one_mul, hm1, ← F.sub_eq_add_neg]
          change ofNatK K 16 * S2 * (c * sq c) = ofNatK K 16 * (S2 * ((ofNatK K 2 * S2 - t) * sq (ofNatK K 2 * S2 - t)))
          rw [← hc_eq, F.mul_assoc (ofNatK K 16)]
        have h12eq : ofNatK K 12 = ofIntK K 12 := rfl
        have h4eq : ofNatK K 4 = ofIntK K 4 := rfl
        rw [h12eq, h4eq, h16c3, evalP1_mul_cube, evalP4_scale, evalP4_scale, evalP4_scale, evalP4_add, evalP4_sub]
        -- Goal: 0 <= evalP4 128 (-192) (-32) 48 0 t S2 = 16 * (2*S2 - 3*t) * (4*S2^2 - t^2) * S2!
        have hfac : evalP4 (12 * (4 * 4) + 4 * (4 * 4) - 16 * (1 * 2 * 2 * 2))
            (12 * (2 * 4 * -4) + 4 * (4 * 4 + -4 * 4) - 16 * (3 * 1 * 2 * 2 * -1 + 0 * 2 * 2 * 2))
            (12 * (-4 * -4 + 2 * 4 * -1) + 4 * (4 * 3 + -4 * 4 + -1 * 4) - 16 * (3 * 1 * 2 * -1 * -1 + 3 * 0 * 2 * 2 * -1))
            (12 * (2 * -4 * -1) + 4 * (-4 * 3 + -1 * 4) - 16 * (1 * -1 * -1 * -1 + 3 * 0 * 2 * -1 * -1))
            (12 * (-1 * -1) + 4 * (-1 * 3) - 16 * (0 * -1 * -1 * -1)) t S2 =
            ofIntK K 16 * (evalP2 2 (-3) 0 t S2 * evalP2 4 0 (-1) t S2) := by
          rw [evalP2_mul, evalP4_scale]; rfl
        rw [hfac]
        apply F.mul_nonneg _ _ (ofNatK_nonneg 16)
        apply F.mul_nonneg
        · unfold evalP2
          change 0 ≤ ofNatK K 2 * sq S2 + -(ofNatK K 3) * (t * S2) + 0 * sq t
          rw [zero_mul, add_zero, neg_mul, ← F.sub_eq_add_neg]
          apply sub_nonneg.mpr
          have h := mul_le_mul_of_nonneg_right ht_32 (le_of_lt hS2)
          unfold sq; rw [F.mul_assoc (ofNatK K 3), F.mul_assoc (ofNatK K 2)] at h; exact h
        · unfold evalP2
          change 0 ≤ ofNatK K 4 * sq S2 + 0 * (t * S2) + -(ofNatK K 1) * sq t
          have h1t : -(ofNatK K 1) * sq t = -sq t := by
            have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
            rw [h1, neg_mul, F.one_mul]
          rw [zero_mul, add_zero, h1t, ← F.sub_eq_add_neg]
          apply sub_nonneg.mpr
          have ht_le2 : t ≤ ofNatK K 2 * S2 := by
            have ht1 : t = ofNatK K 1 * t := by
              have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
              rw [h1, F.one_mul]
            rw [ht1]
            exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK (by decide : 1 ≤ 3)) ht_nn) ht_32
          unfold sq
          have h := F.le_trans _ _ _ (mul_le_mul_of_nonneg_left ht_le2 ht_nn)
            (mul_le_mul_of_nonneg_right ht_le2 (F.mul_nonneg _ _ (ofNatK_nonneg 2) (le_of_lt hS2)))
          rw [mul4_comm (ofNatK K 2) S2 (ofNatK K 2) S2, ← ofNatK_mul] at h; exact h
      -- Now: 16*(n*S2 - c)*c^3 < 16*n*S2*c^3 <= n*(12*A8^2 + 4*A8*B4) <= n^2*A8^2 + 4*n*A8*B4 < (n*A8 + 2*B4)^2!
      have hlt1 : ofNatK K 16 * (ofNatK K n * S2 - c) * (c * sq c) < ofNatK K 16 * ofNatK K n * S2 * (c * sq c) := by
        have hsub : ofNatK K n * S2 - c < ofNatK K n * S2 := by
          apply sub_pos.mp; simp only [F.sub_eq_add_neg, neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]; exact hc_pos
        have h := mul_lt_mul_of_pos_left hsub (ofNatK_pos (by decide : 0 < 16))
        rw [← F.mul_assoc (ofNatK K 16)] at h
        exact mul_lt_mul_of_pos_right h (mul_pos hc_pos (mul_pos hc_pos hc_pos))
      have hle2 : ofNatK K 16 * ofNatK K n * S2 * (c * sq c) ≤
          sq (ofNatK K n * A8) + ofNatK K 4 * ofNatK K n * (A8 * B4) := by
        have hm := mul_le_mul_of_nonneg_left h12_ge (le_of_lt hn_pos)
        have hL : ofNatK K n * (ofNatK K 16 * S2 * (c * sq c)) = ofNatK K 16 * ofNatK K n * S2 * (c * sq c) := by
          rw [← F.mul_assoc (ofNatK K n), ← F.mul_assoc (ofNatK K n), F.mul_comm (ofNatK K n) (ofNatK K 16)]
        rw [hL, F.left_distrib] at hm
        have h1 : ofNatK K n * (ofNatK K 12 * sq A8) ≤ sq (ofNatK K n * A8) := by
          unfold sq; rw [mul4_comm (ofNatK K n) A8 (ofNatK K n) A8, ← F.mul_assoc (ofNatK K n)]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ofNatK_le_ofNatK hn12) (le_of_lt hn_pos)) (sq_nonneg A8)
        have h2 : ofNatK K n * (ofNatK K 4 * (A8 * B4)) = ofNatK K 4 * ofNatK K n * (A8 * B4) := by
          rw [← F.mul_assoc, F.mul_comm (ofNatK K n) (ofNatK K 4)]
        rw [h2] at hm
        exact F.le_trans _ _ _ hm (add_le_add_right h1 _)
      have hlt3 : sq (ofNatK K n * A8) + ofNatK K 4 * ofNatK K n * (A8 * B4) <
          sq (ofNatK K n * A8 + ofNatK K 2 * B4) := by
        rw [sq_add]
        have h4nAB : ofNatK K 2 * (ofNatK K n * A8 * (ofNatK K 2 * B4)) = ofNatK K 4 * ofNatK K n * (A8 * B4) := by
          rw [mul4_comm (ofNatK K n) A8 (ofNatK K 2) B4, ← F.mul_assoc (ofNatK K 2),
              F.mul_comm (ofNatK K n) (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul]
        rw [h4nAB, F.add_assoc (sq (ofNatK K n * A8)), F.add_comm (sq (ofNatK K 2 * B4)),
            ← F.add_assoc (sq (ofNatK K n * A8))]
        have hB2 : 0 < sq (ofNatK K 2 * B4) :=
          mul_pos (mul_pos (ofNatK_pos (by decide)) hB4_pos) (mul_pos (ofNatK_pos (by decide)) hB4_pos)
        have h := add_lt_add_left hB2 (sq (ofNatK K n * A8) + ofNatK K 4 * ofNatK K n * (A8 * B4))
        rw [add_zero] at h; exact h
      exact lt_trans (lt_of_lt_of_le hlt1 hle2) hlt3
    · -- n in {9, 10, 11}: use evalP2_lincomb + evalP2_sq + evalP1_mul_cube + evalP4_sub!
      have hn_cases : n = 9 ∨ n = 10 ∨ n = 11 := by omega
      have h16eq : ofNatK K 16 = ofIntK K 16 := rfl
      have h2eq : ofNatK K 2 = ofIntK K 2 := rfl
      have hc_int : c = ofIntK K 2 * S2 + ofIntK K (-1) * t := by
        rw [hc_eq]
        have hm1 : ofIntK K (-1) = -(1 : K) := by show -ofNatK K 1 = -1; simp only [ofNatK, F.zero_add]
        rw [hm1, neg_mul, F.one_mul, ← F.sub_eq_add_neg]; rfl
      rcases hn_cases with rfl | rfl | rfl
      · -- n = 9: evalP4 1040 (-1248) 40 184 25 t S2 > 0 on 5*t <= 4*S2!
        have h9eq : ofNatK K 9 = ofIntK K 9 := rfl
        have h9c : ofNatK K 9 * S2 - c = ofIntK K 7 * S2 + ofIntK K 1 * t := by
          rw [hc_eq]
          have h9 : ofNatK K 9 * S2 = ofNatK K 7 * S2 + ofNatK K 2 * S2 := by rw [← right_distrib, ← ofNatK_add]
          have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
          rw [h9, h1, F.one_mul]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
          rw [← F.add_assoc (ofNatK K 7 * S2 + ofNatK K 2 * S2),
              F.add_assoc (ofNatK K 7 * S2) (ofNatK K 2 * S2) (-(ofNatK K 2 * S2)),
              F.add_neg_cancel, add_zero]; rfl
        rw [h9c, h9eq, h2eq, hA8_eq, hB4_eq, evalP2_lincomb, hc_int, F.mul_assoc (ofNatK K 16)]
        apply sub_pos.mp
        rw [h16eq, evalP2_sq, evalP1_mul_cube, evalP4_scale, evalP4_sub]
        change 0 < ofNatK K 1040 * sq (sq S2) + -(ofNatK K 1248) * (t * (S2 * sq S2)) +
            ofNatK K 40 * (sq t * sq S2) + ofNatK K 184 * ((t * sq t) * S2) + ofNatK K 25 * sq (sq t)
        rw [neg_mul]
        -- 1248 * t * S2^3 < 1040 * S2^4 (since 5*t <= 4*S2 => 5*1248*t <= 4992*S2 < 5200*S2 = 5*1040*S2!)
        have h12 : 0 < ofNatK K 1040 * sq (sq S2) + -(ofNatK K 1248 * (t * (S2 * sq S2))) := by
          rw [← F.sub_eq_add_neg]; apply sub_pos.mpr
          have h5 : ofNatK K 5 * (ofNatK K 1248 * t) < ofNatK K 5 * (ofNatK K 1040 * S2) := by
            have h := mul_le_mul_of_nonneg_left ht_54 (ofNatK_nonneg 1248)
            have hL : ofNatK K 1248 * (ofNatK K 5 * t) = ofNatK K 5 * (ofNatK K 1248 * t) := by
              rw [← F.mul_assoc, F.mul_comm (ofNatK K 1248) (ofNatK K 5), F.mul_assoc]
            rw [hL] at h
            have hlt : ofNatK K 1248 * (ofNatK K 4 * S2) < ofNatK K 5 * (ofNatK K 1040 * S2) := by
              rw [← F.mul_assoc, ← F.mul_assoc]
              have hcmp : ofNatK K 1248 * ofNatK K 4 < ofNatK K 5 * ofNatK K 1040 := by
                rw [← ofNatK_mul, ← ofNatK_mul]; exact ofNatK_lt_ofNatK (by decide : 1248 * 4 < 5 * 1040)
              exact mul_lt_mul_of_pos_right hcmp hS2
            exact lt_of_le_of_lt h hlt
          have hlt_t : ofNatK K 1248 * t < ofNatK K 1040 * S2 := by
            by_cases hle : ofNatK K 1040 * S2 ≤ ofNatK K 1248 * t
            · exact False.elim (not_le_of_lt h5 (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 5)))
            · exact lt_of_not_le hle
          have hm : ofNatK K 1248 * t * (S2 * sq S2) < ofNatK K 1040 * S2 * (S2 * sq S2) :=
            mul_lt_mul_of_pos_right hlt_t (mul_pos hS2 (mul_pos hS2 hS2))
          have hL : ofNatK K 1248 * t * (S2 * sq S2) = ofNatK K 1248 * (t * (S2 * sq S2)) := F.mul_assoc _ _ _
          have hR : ofNatK K 1040 * S2 * (S2 * sq S2) = ofNatK K 1040 * sq (sq S2) := by
            unfold sq; rw [F.mul_assoc (ofNatK K 1040), ← F.mul_assoc S2 S2]
          rw [hL, hR] at hm; exact hm
        have h3 : 0 ≤ ofNatK K 40 * (sq t * sq S2) := F.mul_nonneg _ _ (ofNatK_nonneg 40) (F.mul_nonneg _ _ (sq_nonneg t) (sq_nonneg S2))
        have h4 : 0 ≤ ofNatK K 184 * ((t * sq t) * S2) := F.mul_nonneg _ _ (ofNatK_nonneg 184) (F.mul_nonneg _ _ (F.mul_nonneg _ _ ht_nn (sq_nonneg t)) (le_of_lt hS2))
        have h5 : 0 ≤ ofNatK K 25 * sq (sq t) := F.mul_nonneg _ _ (ofNatK_nonneg 25) (sq_nonneg _)
        have ha := add_lt_add_of_lt_of_le h12 h3; rw [add_zero] at ha
        have hb := add_lt_add_of_lt_of_le ha h4; rw [add_zero] at hb
        have hc' := add_lt_add_of_lt_of_le hb h5; rw [add_zero] at hc'; exact hc'
      · -- n = 10: 16 * evalP4 80 (-104) 4 18 2 t S2 > 0 on 5*t <= 4*S2!
        have h10eq : ofNatK K 10 = ofIntK K 10 := rfl
        have h10c : ofNatK K 10 * S2 - c = ofIntK K 8 * S2 + ofIntK K 1 * t := by
          rw [hc_eq]
          have h10 : ofNatK K 10 * S2 = ofNatK K 8 * S2 + ofNatK K 2 * S2 := by rw [← right_distrib, ← ofNatK_add]
          have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
          rw [h10, h1, F.one_mul]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
          rw [← F.add_assoc (ofNatK K 8 * S2 + ofNatK K 2 * S2),
              F.add_assoc (ofNatK K 8 * S2) (ofNatK K 2 * S2) (-(ofNatK K 2 * S2)),
              F.add_neg_cancel, add_zero]; rfl
        rw [h10c, h10eq, h2eq, hA8_eq, hB4_eq, evalP2_lincomb, hc_int, F.mul_assoc (ofNatK K 16)]
        apply sub_pos.mp
        rw [h16eq, evalP2_sq, evalP1_mul_cube, evalP4_scale, evalP4_sub]
        -- Factor out 16: evalP4 1280 (-1664) 64 288 32 = 16 * evalP4 80 (-104) 4 18 2!
        have hfac16 : evalP4 ((10 * 4 + 2 * 4) * (10 * 4 + 2 * 4) - 16 * (8 * 2 * 2 * 2))
            (2 * (10 * 4 + 2 * 4) * (10 * -4 + 2 * 4) - 16 * (3 * 8 * 2 * 2 * -1 + 1 * 2 * 2 * 2))
            ((10 * -4 + 2 * 4) * (10 * -4 + 2 * 4) + 2 * (10 * 4 + 2 * 4) * (10 * -1 + 2 * 3) -
              16 * (3 * 8 * 2 * -1 * -1 + 3 * 1 * 2 * 2 * -1))
            (2 * (10 * -4 + 2 * 4) * (10 * -1 + 2 * 3) - 16 * (8 * -1 * -1 * -1 + 3 * 1 * 2 * -1 * -1))
            ((10 * -1 + 2 * 3) * (10 * -1 + 2 * 3) - 16 * (1 * -1 * -1 * -1)) t S2 =
            ofIntK K 16 * evalP4 80 (-104) 4 18 2 t S2 := by
          rw [evalP4_scale]; rfl
        rw [hfac16]
        apply mul_pos (ofNatK_pos (by decide : 0 < 16))
        change 0 < ofNatK K 80 * sq (sq S2) + -(ofNatK K 104) * (t * (S2 * sq S2)) +
            ofNatK K 4 * (sq t * sq S2) + ofNatK K 18 * ((t * sq t) * S2) + ofNatK K 2 * sq (sq t)
        rw [neg_mul]
        have h3 : 0 ≤ ofNatK K 4 * (sq t * sq S2) := F.mul_nonneg _ _ (ofNatK_nonneg 4) (F.mul_nonneg _ _ (sq_nonneg t) (sq_nonneg S2))
        have h5 : 0 ≤ ofNatK K 2 * sq (sq t) := F.mul_nonneg _ _ (ofNatK_nonneg 2) (sq_nonneg _)
        by_cases ht32 : ofNatK K 3 * t ≤ ofNatK K 2 * S2
        · -- 104 * t < 80 * S2 (since 3*104*t <= 208*S2 < 240*S2 = 3*80*S2)!
          have h12 : 0 < ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2))) := by
            rw [← F.sub_eq_add_neg]; apply sub_pos.mpr
            have h3lt : ofNatK K 3 * (ofNatK K 104 * t) < ofNatK K 3 * (ofNatK K 80 * S2) := by
              have h := mul_le_mul_of_nonneg_left ht32 (ofNatK_nonneg 104)
              have hL : ofNatK K 104 * (ofNatK K 3 * t) = ofNatK K 3 * (ofNatK K 104 * t) := by
                rw [← F.mul_assoc, F.mul_comm (ofNatK K 104) (ofNatK K 3), F.mul_assoc]
              rw [hL] at h
              have hlt : ofNatK K 104 * (ofNatK K 2 * S2) < ofNatK K 3 * (ofNatK K 80 * S2) := by
                rw [← F.mul_assoc, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul]
                exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 104 * 2 < 3 * 80)) hS2
              exact lt_of_le_of_lt h hlt
            have hlt_t : ofNatK K 104 * t < ofNatK K 80 * S2 := by
              by_cases hle : ofNatK K 80 * S2 ≤ ofNatK K 104 * t
              · exact False.elim (not_le_of_lt h3lt (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 3)))
              · exact lt_of_not_le hle
            have hm : ofNatK K 104 * t * (S2 * sq S2) < ofNatK K 80 * S2 * (S2 * sq S2) :=
              mul_lt_mul_of_pos_right hlt_t (mul_pos hS2 (mul_pos hS2 hS2))
            have hL : ofNatK K 104 * t * (S2 * sq S2) = ofNatK K 104 * (t * (S2 * sq S2)) := F.mul_assoc _ _ _
            have hR : ofNatK K 80 * S2 * (S2 * sq S2) = ofNatK K 80 * sq (sq S2) := by
              unfold sq; rw [F.mul_assoc (ofNatK K 80), ← F.mul_assoc S2 S2]
            rw [hL, hR] at hm; exact hm
          have h4 : 0 ≤ ofNatK K 18 * ((t * sq t) * S2) := F.mul_nonneg _ _ (ofNatK_nonneg 18) (F.mul_nonneg _ _ (F.mul_nonneg _ _ ht_nn (sq_nonneg t)) (le_of_lt hS2))
          have ha := add_lt_add_of_lt_of_le h12 h3; rw [add_zero] at ha
          have hb := add_lt_add_of_lt_of_le ha h4; rw [add_zero] at hb
          have hc' := add_lt_add_of_lt_of_le hb h5; rw [add_zero] at hc'; exact hc'
        · -- 2*S2 < 3*t and 5*t <= 4*S2: 80*S2^4 - 104*t*S2^3 + 18*t^3*S2 > 0!
          -- Multiply by 15: 1200*S2^4 - 1560*t*S2^3 + 270*t^3*S2 > (1200 - 1248 + 80)*S2^4 = 32*S2^4 > 0!
          have ht_lo : ofNatK K 2 * S2 < ofNatK K 3 * t := lt_of_not_le ht32
          have ht_pos : 0 < t := by
            by_cases hle : t ≤ 0
            · exact False.elim (not_le_of_lt (lt_trans (mul_pos (ofNatK_pos (by decide)) hS2) ht_lo)
                (by rw [← mul_zero (ofNatK K 3)]; exact mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 3)))
            · exact lt_of_not_le hle
          have h104 : ofNatK K 5 * (ofNatK K 104 * (t * (S2 * sq S2))) ≤ ofNatK K 416 * sq (sq S2) := by
            have h : ofNatK K 104 * (ofNatK K 5 * t) * (S2 * sq S2) ≤ ofNatK K 104 * (ofNatK K 4 * S2) * (S2 * sq S2) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_54 (ofNatK_nonneg 104)) (F.mul_nonneg _ _ (le_of_lt hS2) (sq_nonneg S2))
            have hL : ofNatK K 104 * (ofNatK K 5 * t) * (S2 * sq S2) = ofNatK K 5 * (ofNatK K 104 * (t * (S2 * sq S2))) := by
              rw [← F.mul_assoc (ofNatK K 104), F.mul_comm (ofNatK K 104) (ofNatK K 5),
                  F.mul_assoc (ofNatK K 5), F.mul_assoc (ofNatK K 5), F.mul_assoc (ofNatK K 104)]
            have hR : ofNatK K 104 * (ofNatK K 4 * S2) * (S2 * sq S2) = ofNatK K 416 * sq (sq S2) := by
              unfold sq; rw [← F.mul_assoc (ofNatK K 104), ← ofNatK_mul, F.mul_assoc (ofNatK K 416), ← F.mul_assoc S2 S2]
            rw [hL, hR] at h; exact h
          have h18 : ofNatK K 80 * sq (sq S2) < ofNatK K 15 * (ofNatK K 18 * ((t * sq t) * S2)) := by
            -- 27 * t^3 > 8 * S2^3, multiply by 10 * S2: 270 * t^3 * S2 > 80 * S2^4!
            have ht2 : ofNatK K 4 * sq S2 < ofNatK K 9 * sq t := by
              unfold sq
              have h := lt_trans (mul_lt_mul_of_pos_left ht_lo (mul_pos (ofNatK_pos (by decide)) hS2))
                (mul_lt_mul_of_pos_right ht_lo (mul_pos (ofNatK_pos (by decide)) ht_pos))
              rw [mul4_comm (ofNatK K 2) S2 (ofNatK K 2) S2, ← ofNatK_mul,
                  mul4_comm (ofNatK K 3) t (ofNatK K 3) t, ← ofNatK_mul] at h; exact h
            have ht3 : ofNatK K 8 * (S2 * sq S2) < ofNatK K 27 * (t * sq t) := by
              have h := lt_trans (mul_lt_mul_of_pos_left ht2 (mul_pos (ofNatK_pos (by decide)) hS2))
                (mul_lt_mul_of_pos_right ht_lo (mul_pos (ofNatK_pos (by decide)) (mul_pos ht_pos ht_pos)))
              rw [mul4_comm (ofNatK K 2) S2 (ofNatK K 4) (sq S2), ← ofNatK_mul,
                  mul4_comm (ofNatK K 3) t (ofNatK K 9) (sq t), ← ofNatK_mul] at h; exact h
            have hm := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left ht3 (ofNatK_pos (by decide : 0 < 10))) hS2
            have hL : ofNatK K 10 * (ofNatK K 8 * (S2 * sq S2)) * S2 = ofNatK K 80 * sq (sq S2) := by
              unfold sq; rw [← F.mul_assoc (ofNatK K 10), ← ofNatK_mul, F.mul_assoc (ofNatK K 80),
                  F.mul_comm (S2 * (S2 * S2)) S2, ← F.mul_assoc S2 S2]
            have hR : ofNatK K 10 * (ofNatK K 27 * (t * sq t)) * S2 = ofNatK K 15 * (ofNatK K 18 * ((t * sq t) * S2)) := by
              rw [← F.mul_assoc (ofNatK K 10), ← ofNatK_mul, F.mul_assoc (ofNatK K 270),
                  ← F.mul_assoc (ofNatK K 15), ← ofNatK_mul]
            rw [hL, hR] at hm; exact hm
          have h124 : 0 < ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2))) + ofNatK K 18 * ((t * sq t) * S2) := by
            have h15_104 : ofNatK K 15 * (ofNatK K 104 * (t * (S2 * sq S2))) ≤ ofNatK K 3 * (ofNatK K 416 * sq (sq S2)) := by
              have h := mul_le_mul_of_nonneg_left h104 (ofNatK_nonneg 3)
              rw [← F.mul_assoc (ofNatK K 3), ← ofNatK_mul] at h; exact h
            have h15_80 : ofNatK K 3 * (ofNatK K 416 * sq (sq S2)) < ofNatK K 15 * (ofNatK K 80 * sq (sq S2)) + ofNatK K 80 * sq (sq S2) := by
              rw [← F.mul_assoc (ofNatK K 3), ← F.mul_assoc (ofNatK K 15), ← ofNatK_mul, ← ofNatK_mul, ← right_distrib, ← ofNatK_add]
              exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 3 * 416 < 15 * 80 + 80)) (mul_pos (mul_pos hS2 hS2) (mul_pos hS2 hS2))
            have hlt15 := lt_trans (lt_of_le_of_lt h15_104 h15_80) (add_lt_add_left h18 _)
            have hsub := sub_pos.mpr hlt15
            have hfac : ofNatK K 15 * (ofNatK K 80 * sq (sq S2)) + ofNatK K 15 * (ofNatK K 18 * ((t * sq t) * S2)) -
                ofNatK K 15 * (ofNatK K 104 * (t * (S2 * sq S2))) =
                ofNatK K 15 * (ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2))) + ofNatK K 18 * ((t * sq t) * S2)) := by
              simp only [F.sub_eq_add_neg, F.left_distrib (ofNatK K 15), mul_neg]
              rw [F.add_assoc (ofNatK K 15 * (ofNatK K 80 * sq (sq S2))),
                  F.add_comm (ofNatK K 15 * (ofNatK K 18 * ((t * sq t) * S2))),
                  ← F.add_assoc (ofNatK K 15 * (ofNatK K 80 * sq (sq S2)))]
            rw [hfac] at hsub
            by_cases hle : ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2))) + ofNatK K 18 * ((t * sq t) * S2) ≤ 0
            · exact False.elim (not_le_of_lt hsub (by rw [← mul_zero (ofNatK K 15)]; exact mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 15)))
            · exact lt_of_not_le hle
          rw [F.add_assoc (ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2)))),
              F.add_comm (ofNatK K 4 * (sq t * sq S2)),
              ← F.add_assoc (ofNatK K 80 * sq (sq S2) + -(ofNatK K 104 * (t * (S2 * sq S2))))]
          have ha := add_lt_add_of_lt_of_le h124 h3; rw [add_zero] at ha
          have hb := add_lt_add_of_lt_of_le ha h5; rw [add_zero] at hb; exact hb
      · -- n = 11: evalP4 1552 (-2144) 104 408 41 t S2 > 0 on 3*t <= 2*S2!
        have ht_32 : ofNatK K 3 * t ≤ ofNatK K 2 * S2 := by
          rcases hc_lo with ⟨_, hc34⟩ | ⟨hn910, _⟩
          · unfold t; rw [mul_sub, ← F.mul_assoc, ← ofNatK_mul]
            apply sub_nonneg.mp
            have heq : ofNatK K 2 * S2 - (ofNatK K (3 * 2) * S2 - ofNatK K 3 * c) = ofNatK K 3 * c - ofNatK K 4 * S2 := by
              have h6 : ofNatK K (3 * 2) * S2 = ofNatK K 2 * S2 + ofNatK K 4 * S2 := by rw [← right_distrib, ← ofNatK_add]
              rw [h6]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
              rw [← F.add_assoc (ofNatK K 2 * S2), ← F.add_assoc (ofNatK K 2 * S2), F.add_neg_cancel, F.zero_add, F.add_comm]
            rw [heq]; exact sub_nonneg.mpr hc34
          · omega
        have h11eq : ofNatK K 11 = ofIntK K 11 := rfl
        have h11c : ofNatK K 11 * S2 - c = ofIntK K 9 * S2 + ofIntK K 1 * t := by
          rw [hc_eq]
          have h11 : ofNatK K 11 * S2 = ofNatK K 9 * S2 + ofNatK K 2 * S2 := by rw [← right_distrib, ← ofNatK_add]
          have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
          rw [h11, h1, F.one_mul]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
          rw [← F.add_assoc (ofNatK K 9 * S2 + ofNatK K 2 * S2),
              F.add_assoc (ofNatK K 9 * S2) (ofNatK K 2 * S2) (-(ofNatK K 2 * S2)),
              F.add_neg_cancel, add_zero]; rfl
        rw [h11c, h11eq, h2eq, hA8_eq, hB4_eq, evalP2_lincomb, hc_int, F.mul_assoc (ofNatK K 16)]
        apply sub_pos.mp
        rw [h16eq, evalP2_sq, evalP1_mul_cube, evalP4_scale, evalP4_sub]
        change 0 < ofNatK K 1552 * sq (sq S2) + -(ofNatK K 2144) * (t * (S2 * sq S2)) +
            ofNatK K 104 * (sq t * sq S2) + ofNatK K 408 * ((t * sq t) * S2) + ofNatK K 41 * sq (sq t)
        rw [neg_mul]
        -- 2144 * t < 1552 * S2 (since 3*t <= 2*S2 => 3*2144*t <= 4288*S2 < 4656*S2 = 3*1552*S2!)
        have h12 : 0 < ofNatK K 1552 * sq (sq S2) + -(ofNatK K 2144 * (t * (S2 * sq S2))) := by
          rw [← F.sub_eq_add_neg]; apply sub_pos.mpr
          have h3lt : ofNatK K 3 * (ofNatK K 2144 * t) < ofNatK K 3 * (ofNatK K 1552 * S2) := by
            have h := mul_le_mul_of_nonneg_left ht_32 (ofNatK_nonneg 2144)
            have hL : ofNatK K 2144 * (ofNatK K 3 * t) = ofNatK K 3 * (ofNatK K 2144 * t) := by
              rw [← F.mul_assoc, F.mul_comm (ofNatK K 2144) (ofNatK K 3), F.mul_assoc]
            rw [hL] at h
            have hlt : ofNatK K 2144 * (ofNatK K 2 * S2) < ofNatK K 3 * (ofNatK K 1552 * S2) := by
              rw [← F.mul_assoc, ← F.mul_assoc]
              have hcmp : ofNatK K 2144 * ofNatK K 2 < ofNatK K 3 * ofNatK K 1552 := by
                rw [← ofNatK_mul, ← ofNatK_mul]; exact ofNatK_lt_ofNatK (by decide : 2144 * 2 < 3 * 1552)
              exact mul_lt_mul_of_pos_right hcmp hS2
            exact lt_of_le_of_lt h hlt
          have hlt_t : ofNatK K 2144 * t < ofNatK K 1552 * S2 := by
            by_cases hle : ofNatK K 1552 * S2 ≤ ofNatK K 2144 * t
            · exact False.elim (not_le_of_lt h3lt (mul_le_mul_of_nonneg_left hle (ofNatK_nonneg 3)))
            · exact lt_of_not_le hle
          have hm : ofNatK K 2144 * t * (S2 * sq S2) < ofNatK K 1552 * S2 * (S2 * sq S2) :=
            mul_lt_mul_of_pos_right hlt_t (mul_pos hS2 (mul_pos hS2 hS2))
          have hL : ofNatK K 2144 * t * (S2 * sq S2) = ofNatK K 2144 * (t * (S2 * sq S2)) := F.mul_assoc _ _ _
          have hR : ofNatK K 1552 * S2 * (S2 * sq S2) = ofNatK K 1552 * sq (sq S2) := by
            unfold sq; rw [F.mul_assoc (ofNatK K 1552), ← F.mul_assoc S2 S2]
          rw [hL, hR] at hm; exact hm
        have h3 : 0 ≤ ofNatK K 104 * (sq t * sq S2) := F.mul_nonneg _ _ (ofNatK_nonneg 104) (F.mul_nonneg _ _ (sq_nonneg t) (sq_nonneg S2))
        have h4 : 0 ≤ ofNatK K 408 * ((t * sq t) * S2) := F.mul_nonneg _ _ (ofNatK_nonneg 408) (F.mul_nonneg _ _ (F.mul_nonneg _ _ ht_nn (sq_nonneg t)) (le_of_lt hS2))
        have h5 : 0 ≤ ofNatK K 41 * sq (sq t) := F.mul_nonneg _ _ (ofNatK_nonneg 41) (sq_nonneg _)
        have ha := add_lt_add_of_lt_of_le h12 h3; rw [add_zero] at ha
        have hb := add_lt_add_of_lt_of_le ha h4; rw [add_zero] at hb
        have hc' := add_lt_add_of_lt_of_le hb h5; rw [add_zero] at hc'; exact hc'
  · -- Subcase B2: 2*S2 < c <= 3*S2; let u = c - 2*S2 (0 < u <= S2)!
    let u := c - ofNatK K 2 * S2
    have hu_pos : 0 < u := sub_pos.mpr (lt_of_not_le hc2)
    have hu_le : u ≤ S2 := by
      unfold u
      have h1 : c - ofNatK K 2 * S2 ≤ ofNatK K 3 * S2 - ofNatK K 2 * S2 := by
        simp only [F.sub_eq_add_neg]; exact add_le_add_right hc_hi _
      have h32 : ofNatK K 3 * S2 - ofNatK K 2 * S2 = S2 := by
        rw [← sub_mul]; have h3 : ofNatK K 3 = 1 + ofNatK K 2 := by
          have h12 : ofNatK K 3 = ofNatK K 1 + ofNatK K 2 := ofNatK_add (K := K) 1 2
          have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
          rw [h1] at h12; exact h12
        rw [h3, add_sub_cancel, F.one_mul]
      rw [h32] at h1; exact h1
    have hc_eq : c = ofNatK K 2 * S2 + u := by unfold u; rw [F.add_comm, sub_add_cancel]
    have hA8_eq : A8 = evalP2 4 4 (-1) u S2 := by
      unfold A8 evalP2; rw [hc_eq, sq_add, right_distrib, F.left_distrib (ofNatK K 8)]
      change ofNatK K 8 * (ofNatK K 2 * S2 * S2) + ofNatK K 8 * (u * S2) - ofNatK K 8 * sq S2 -
          (sq (ofNatK K 2 * S2) + sq u + ofNatK K 2 * (ofNatK K 2 * S2 * u)) =
          ofNatK K 4 * sq S2 + ofNatK K 4 * (u * S2) + -(ofNatK K 1) * sq u
      have h2S : sq (ofNatK K 2 * S2) = ofNatK K 4 * sq S2 := by
        unfold sq; rw [mul4_comm (ofNatK K 2) S2, ← ofNatK_mul]
      have h16 : ofNatK K 8 * (ofNatK K 2 * S2 * S2) = ofNatK K 16 * sq S2 := by
        unfold sq; rw [F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 8), ← ofNatK_mul]
      have h4u : ofNatK K 2 * (ofNatK K 2 * S2 * u) = ofNatK K 4 * (u * S2) := by
        rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul, F.mul_assoc (ofNatK K 4), F.mul_comm S2 u]
      have h1u : -(ofNatK K 1) * sq u = -sq u := by
        have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
        rw [h1, neg_mul, F.one_mul]
      rw [h2S, h16, h4u, h1u]
      apply sub_eq_of_eq_add; apply sub_eq_of_eq_add
      have h16_eq : ofNatK K 16 * sq S2 = ofNatK K 4 * sq S2 + ofNatK K 4 * sq S2 + ofNatK K 8 * sq S2 := by
        rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
      have h8_eq : ofNatK K 8 * (u * S2) = ofNatK K 4 * (u * S2) + ofNatK K 4 * (u * S2) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h16_eq, h8_eq]
      let P := ofNatK K 4 * sq S2; let Q := ofNatK K 8 * sq S2; let R := ofNatK K 4 * (u * S2); let U := sq u
      change P + P + Q + (R + R) = P + R + -U + (P + U + R) + Q
      rw [F.add_assoc (P + R) (-U) (P + U + R), F.add_comm P U, F.add_assoc U P R,
          ← F.add_assoc (-U) U (P + R), neg_add_cancel, F.zero_add,
          add4_comm P R P R, F.add_assoc (P + P) (R + R) Q, F.add_comm (R + R) Q,
          ← F.add_assoc (P + P) Q (R + R)]
    have hB4_eq : B4 = evalP2 4 (-4) 3 u S2 := by
      unfold B4 evalP2; rw [hc_eq, sq_add, right_distrib, F.left_distrib (ofNatK K 16), F.left_distrib (ofNatK K 3), F.left_distrib (ofNatK K 3)]
      change ofNatK K 24 * sq S2 - (ofNatK K 16 * (ofNatK K 2 * S2 * S2) + ofNatK K 16 * (u * S2)) +
          (ofNatK K 3 * sq (ofNatK K 2 * S2) + ofNatK K 3 * sq u + ofNatK K 3 * (ofNatK K 2 * (ofNatK K 2 * S2 * u))) =
          ofNatK K 4 * sq S2 + -(ofNatK K 4) * (u * S2) + ofNatK K 3 * sq u
      have h2S : ofNatK K 3 * sq (ofNatK K 2 * S2) = ofNatK K 12 * sq S2 := by
        unfold sq; rw [mul4_comm (ofNatK K 2) S2, ← F.mul_assoc, ← ofNatK_mul, ← ofNatK_mul]
      have h32 : ofNatK K 16 * (ofNatK K 2 * S2 * S2) = ofNatK K 32 * sq S2 := by
        unfold sq; rw [F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 16), ← ofNatK_mul]
      have h12u : ofNatK K 3 * (ofNatK K 2 * (ofNatK K 2 * S2 * u)) = ofNatK K 12 * (u * S2) := by
        rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 3),
            ← F.mul_assoc (ofNatK K 3), ← ofNatK_mul, ← ofNatK_mul, F.mul_assoc (ofNatK K 12), F.mul_comm S2 u]
      rw [h2S, h32, h12u, neg_mul]
      have h36 : ofNatK K 24 * sq S2 + ofNatK K 12 * sq S2 = ofNatK K 32 * sq S2 + ofNatK K 4 * sq S2 := by
        rw [← right_distrib, ← right_distrib, ← ofNatK_add, ← ofNatK_add]
      have h16u : ofNatK K 16 * (u * S2) = ofNatK K 4 * (u * S2) + ofNatK K 12 * (u * S2) := by
        rw [← right_distrib, ← ofNatK_add]
      rw [h16u]
      let P1 := ofNatK K 24 * sq S2; let P2 := ofNatK K 12 * sq S2; let P3 := ofNatK K 32 * sq S2; let P4 := ofNatK K 4 * sq S2
      let Q1 := ofNatK K 4 * (u * S2); let Q2 := ofNatK K 12 * (u * S2); let R := ofNatK K 3 * sq u
      change P1 - (P3 + (Q1 + Q2)) + (P2 + R + Q2) = P4 + -Q1 + R
      simp only [F.sub_eq_add_neg, neg_add]
      rw [← F.add_assoc P1 (-P3) (-Q1 + -Q2), F.add_assoc P2 R Q2, add4_comm (P1 + -P3) (-Q1 + -Q2) P2 (R + Q2),
          F.add_assoc P1 (-P3) P2, F.add_comm (-P3) P2, ← F.add_assoc P1 P2 (-P3), h36,
          F.add_comm P3 P4, F.add_assoc P4 P3 (-P3), F.add_neg_cancel, add_zero,
          F.add_assoc (-Q1) (-Q2) (R + Q2), F.add_comm R Q2, ← F.add_assoc (-Q2) Q2 R,
          neg_add_cancel, F.zero_add, ← F.add_assoc P4 (-Q1) R]
    have hA8_pos : 0 < A8 := by
      rw [hA8_eq]; unfold evalP2
      change 0 < ofNatK K 4 * sq S2 + ofNatK K 4 * (u * S2) + -(ofNatK K 1) * sq u
      have h1u : -(ofNatK K 1) * sq u = -sq u := by
        have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
        rw [h1, neg_mul, F.one_mul]
      rw [h1u]
      have hu2 : sq u ≤ sq S2 := by
        unfold sq; exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hu_le (le_of_lt hu_pos)) (mul_le_mul_of_nonneg_right hu_le (le_of_lt hS2))
      have hlt : sq u < ofNatK K 4 * sq S2 := by
        have h14 : ofNatK K 1 * sq S2 < ofNatK K 4 * sq S2 :=
          mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 1 < 4)) (mul_pos hS2 hS2)
        have h1eq : ofNatK K 1 * sq S2 = sq S2 := by
          have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
          rw [h1, F.one_mul]
        rw [h1eq] at h14; exact lt_of_le_of_lt hu2 h14
      have h1 := sub_pos.mpr hlt
      rw [F.sub_eq_add_neg] at h1
      have h2 : 0 ≤ ofNatK K 4 * (u * S2) := F.mul_nonneg _ _ (ofNatK_nonneg 4) (F.mul_nonneg _ _ (le_of_lt hu_pos) (le_of_lt hS2))
      have h12 := add_lt_add_of_lt_of_le h1 h2; rw [add_zero] at h12
      rw [F.add_assoc (ofNatK K 4 * sq S2), F.add_comm (-sq u), ← F.add_assoc] at h12; exact h12
    have hB4_pos : 0 < B4 := by
      rw [hB4_eq]; unfold evalP2
      change 0 < ofNatK K 4 * sq S2 + -(ofNatK K 4) * (u * S2) + ofNatK K 3 * sq u
      have hsq : ofNatK K 4 * sq S2 + -(ofNatK K 4) * (u * S2) + ofNatK K 3 * sq u =
          sq (ofNatK K 2 * S2 - u) + ofNatK K 2 * sq u := by
        rw [sq_sub (ofNatK K 2 * S2) u, neg_mul]
        have h2S : sq (ofNatK K 2 * S2) = ofNatK K 4 * sq S2 := by
          unfold sq; rw [mul4_comm (ofNatK K 2) S2, ← ofNatK_mul]
        have h4u : ofNatK K 2 * (ofNatK K 2 * S2 * u) = ofNatK K 4 * (u * S2) := by
          rw [← F.mul_assoc (ofNatK K 2), ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul, F.mul_assoc (ofNatK K 4), F.mul_comm S2 u]
        have h3u : ofNatK K 3 * sq u = sq u + ofNatK K 2 * sq u := by
          have h3 : ofNatK K 3 = 1 + ofNatK K 2 := by
            have h12 : ofNatK K 3 = ofNatK K 1 + ofNatK K 2 := ofNatK_add (K := K) 1 2
            have h1 : ofNatK K 1 = (1 : K) := by simp only [ofNatK, F.zero_add]
            rw [h1] at h12; exact h12
          rw [h3, right_distrib, F.one_mul]
        rw [h2S, h4u, h3u]
        simp only [F.sub_eq_add_neg]
        rw [F.add_assoc (ofNatK K 4 * sq S2) (sq u) (-(ofNatK K 4 * (u * S2))),
            F.add_comm (sq u) (-(ofNatK K 4 * (u * S2))),
            ← F.add_assoc (ofNatK K 4 * sq S2) (-(ofNatK K 4 * (u * S2))) (sq u),
            F.add_assoc (ofNatK K 4 * sq S2 + -(ofNatK K 4 * (u * S2))) (sq u) (ofNatK K 2 * sq u)]
      rw [hsq]
      have h1 : 0 ≤ sq (ofNatK K 2 * S2 - u) := sq_nonneg _
      have h2 : 0 < ofNatK K 2 * sq u := mul_pos (ofNatK_pos (by decide)) (mul_pos hu_pos hu_pos)
      have h12 := add_lt_add_of_le_of_lt h1 h2; rw [F.zero_add] at h12; exact h12
    refine ⟨add_pos (mul_pos hn_pos hA8_pos) (mul_pos (ofNatK_pos (by decide)) hB4_pos), ?_⟩
    have h9A8 : ofNatK K 16 * S2 * (c * sq c) < ofNatK K 9 * sq A8 := by
      apply sub_pos.mp
      rw [hA8_eq, evalP2_sq]
      have h16c3 : ofNatK K 16 * S2 * (c * sq c) =
          ofIntK K 16 * ((ofIntK K 1 * S2 + ofIntK K 0 * u) *
            ((ofIntK K 2 * S2 + ofIntK K 1 * u) * sq (ofIntK K 2 * S2 + ofIntK K 1 * u))) := by
        have h0 : ofIntK K 0 * u = 0 := zero_mul u
        have h1 : ofIntK K 1 = (1 : K) := by show ofNatK K 1 = 1; simp only [ofNatK, F.zero_add]
        rw [h0, add_zero, h1, F.one_mul, F.one_mul]
        change ofNatK K 16 * S2 * (c * sq c) = ofNatK K 16 * (S2 * ((ofNatK K 2 * S2 + u) * sq (ofNatK K 2 * S2 + u)))
        rw [← hc_eq, F.mul_assoc (ofNatK K 16)]
      have h9eq : ofNatK K 9 = ofIntK K 9 := rfl
      rw [h9eq, h16c3, evalP1_mul_cube, evalP4_scale, evalP4_scale, evalP4_sub]
      change 0 < ofNatK K 16 * sq (sq S2) + ofNatK K 96 * (u * (S2 * sq S2)) +
          -(ofNatK K 24) * (sq u * sq S2) + -(ofNatK K 88) * ((u * sq u) * S2) +
          ofNatK K 9 * sq (sq u)
      rw [neg_mul, neg_mul]
      have hs4_ge : u * (S2 * sq S2) ≤ sq (sq S2) := by
        unfold sq
        have h := mul_le_mul_of_nonneg_right hu_le (F.mul_nonneg _ _ (le_of_lt hS2) (sq_nonneg S2))
        rw [← F.mul_assoc S2 S2 (S2 * S2)] at h; exact h
      have hs2_le : sq u * sq S2 ≤ u * (S2 * sq S2) := by
        unfold sq
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu_le (sq_nonneg S2)) (le_of_lt hu_pos)
        rw [← F.mul_assoc u u (S2 * S2)] at h; exact h
      have hs1_le : (u * sq u) * S2 ≤ u * (S2 * sq S2) := by
        have hu2 : sq u ≤ sq S2 := by
          unfold sq; exact F.le_trans _ _ _ (mul_le_mul_of_nonneg_left hu_le (le_of_lt hu_pos)) (mul_le_mul_of_nonneg_right hu_le (le_of_lt hS2))
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu2 (le_of_lt hS2)) (le_of_lt hu_pos)
        rw [← F.mul_assoc u (sq u) S2, F.mul_comm (sq S2) S2] at h; exact h
      have hfirst4 : 0 ≤ ofNatK K 16 * sq (sq S2) + ofNatK K 96 * (u * (S2 * sq S2)) +
          -(ofNatK K 24 * (sq u * sq S2)) + -(ofNatK K 88 * ((u * sq u) * S2)) := by
        have h1 := mul_le_mul_of_nonneg_left hs4_ge (ofNatK_nonneg 16)
        have h2 := mul_le_mul_of_nonneg_left hs2_le (ofNatK_nonneg 24)
        have h3 := mul_le_mul_of_nonneg_left hs1_le (ofNatK_nonneg 88)
        have hneg := add_le_add h2 h3
        have hpos := add_le_add_right h1 (ofNatK K 96 * (u * (S2 * sq S2)))
        rw [← right_distrib, ← ofNatK_add] at hneg
        rw [← right_distrib, ← ofNatK_add] at hpos
        have hle := F.le_trans _ _ _ hneg hpos
        have hsub := sub_nonneg.mpr hle
        simp only [F.sub_eq_add_neg, neg_add, ← F.add_assoc] at hsub; exact hsub
      have h9pos : 0 < ofNatK K 9 * sq (sq u) :=
        mul_pos (ofNatK_pos (by decide)) (mul_pos (mul_pos hu_pos hu_pos) (mul_pos hu_pos hu_pos))
      have hfin := add_lt_add_of_le_of_lt hfirst4 h9pos
      rw [F.zero_add] at hfin; exact hfin
    have hlt0 : ofNatK K 16 * (ofNatK K n * S2 - c) * (c * sq c) < ofNatK K 16 * ofNatK K n * S2 * (c * sq c) := by
      have hsub : ofNatK K n * S2 - c < ofNatK K n * S2 := by
        apply sub_pos.mp; simp only [F.sub_eq_add_neg, neg_add, neg_neg, ← F.add_assoc, F.add_neg_cancel, F.zero_add]; exact hc_pos
      have h := mul_lt_mul_of_pos_left hsub (ofNatK_pos (by decide : 0 < 16))
      rw [← F.mul_assoc (ofNatK K 16)] at h
      exact mul_lt_mul_of_pos_right h (mul_pos hc_pos (mul_pos hc_pos hc_pos))
    have hstep1 : ofNatK K 16 * ofNatK K n * S2 * (c * sq c) < ofNatK K 9 * ofNatK K n * sq A8 := by
      have hm := mul_lt_mul_of_pos_left h9A8 hn_pos
      have hL : ofNatK K n * (ofNatK K 16 * S2 * (c * sq c)) = ofNatK K 16 * ofNatK K n * S2 * (c * sq c) := by
        rw [← F.mul_assoc (ofNatK K n), ← F.mul_assoc (ofNatK K n), F.mul_comm (ofNatK K n) (ofNatK K 16)]
      have hR : ofNatK K n * (ofNatK K 9 * sq A8) = ofNatK K 9 * ofNatK K n * sq A8 := by
        rw [← F.mul_assoc, F.mul_comm (ofNatK K n) (ofNatK K 9)]
      rw [hL, hR] at hm; exact hm
    have hstep2 : ofNatK K 9 * ofNatK K n * sq A8 ≤ sq (ofNatK K n * A8) := by
      unfold sq; rw [mul4_comm (ofNatK K n) A8 (ofNatK K n) A8]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK hn) (le_of_lt hn_pos)) (sq_nonneg A8)
    have hstep3 : sq (ofNatK K n * A8) < sq (ofNatK K n * A8 + ofNatK K 2 * B4) := by
      rw [sq_add]
      have hpos : 0 < sq (ofNatK K 2 * B4) + ofNatK K 2 * (ofNatK K n * A8 * (ofNatK K 2 * B4)) :=
        add_pos (mul_pos (mul_pos (ofNatK_pos (by decide)) hB4_pos) (mul_pos (ofNatK_pos (by decide)) hB4_pos))
          (mul_pos (ofNatK_pos (by decide)) (mul_pos (mul_pos hn_pos hA8_pos) (mul_pos (ofNatK_pos (by decide)) hB4_pos)))
      have h := add_lt_add_left hpos (sq (ofNatK K n * A8))
      rw [add_zero, ← F.add_assoc] at h; exact h
    exact lt_trans (lt_trans hlt0 (lt_of_lt_of_le hstep1 hstep2)) hstep3

-- Helper 5d.11: k0 = 0 complete (ALL n >= 9):
-- If n*U_tilde < 4*S2_2*S2 and no j != i0 has (z i0 + z j)^2 < 2*S2/n, then (4 - 8/n)*S2 < Psi z!
theorem Psi_gt_k0_zero {n : Nat} (hn : 9 ≤ n) (z : Fin n → K) (i0 : Fin n)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hU_lt : ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) <
      ofNatK K 4 * S2_2 z i0 * normSq z)
    (hnone : ∀ j : Fin n, j ≠ i0 → ofNatK K 2 * normSq z / ofNatK K n ≤ sq (z i0 + z j)) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z < Psi z := by
  let S2 := normSq z
  let r := remSumSq z i0
  let c := ofNatK K n * r
  let thr := ofNatK K 2 * S2 / ofNatK K n
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
  -- Step 1: Psi1 z i0 = (2 - 2/n) * S2
  have hPsi1_eq : Psi1 z i0 = (ofNatK K 2 - ofNatK K 2 / ofNatK K n) * S2 := by
    have h1 : Psi1 z i0 = finSum n (fun j => if j = i0 then (0 : K) else thr) := by
      unfold Psi1
      apply finSum_congr; intro j
      by_cases hj : j = i0
      · simp [hj]
      · simp only [ite_eq_right hj]
        unfold minK
        by_cases hle : sq (z i0 + z j) ≤ thr
        · rw [ite_eq_left hle]; exact F.le_antisymm _ _ hle (hnone j hj)
        · rw [ite_eq_right hle]
    rw [h1]
    have hsp := finSum_split i0 (fun _ : Fin n => thr)
    rw [finSum_const] at hsp
    have hrem : finSum n (fun j => if j = i0 then (0 : K) else thr) = ofNatK K n * thr - thr := by
      rw [hsp, F.add_comm thr, add_sub_cancel]
    rw [hrem]
    have hnthr : ofNatK K n * thr = ofNatK K 2 * S2 := by
      unfold thr; rw [F.mul_comm, div_mul_cancel hn_ne]
    rw [hnthr, sub_mul]; congr 1; unfold thr; rw [F.mul_comm (ofNatK K 2 / ofNatK K n), ← mul_div_assoc, F.mul_comm S2]
  -- Step 2: It suffices to prove (2 - 6/n) * S2 < Psi2 z i0
  suffices hPsi2_gt : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 < Psi2 z i0 by
    rw [Psi_eq_Psi1_add_Psi2 z i0, hPsi1_eq]
    have hadd : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 =
        (ofNatK K 2 - ofNatK K 2 / ofNatK K n) * S2 + (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 := by
      rw [← right_distrib]
      congr 1
      simp only [F.sub_eq_add_neg]
      rw [add4_comm (ofNatK K 2) (-(ofNatK K 2 / ofNatK K n)) (ofNatK K 2) (-(ofNatK K 6 / ofNatK K n)),
          ← ofNatK_add, ← neg_add, ← add_div, ← ofNatK_add]
    rw [hadd]
    exact add_lt_add_left hPsi2_gt _
  -- Step 3: Split on c <= 3*S2
  by_cases hc3 : c ≤ ofNatK K 3 * S2
  · by_cases h11 : 11 ≤ n
    · by_cases h34 : ofNatK K 3 * c ≤ ofNatK K 4 * S2
      · exact k0_zero_small_c hn z i0 hsum hS2 (Or.inl ⟨h11, h34⟩)
      · exact k0_zero_mid_c hn z i0 hsum hS2 (Or.inl ⟨h11, le_of_lt (lt_of_not_le h34)⟩) hc3
    · have h910 : n = 9 ∨ n = 10 := by omega
      by_cases h56 : ofNatK K 5 * c ≤ ofNatK K 6 * S2
      · exact k0_zero_small_c hn z i0 hsum hS2 (Or.inr ⟨h910, h56⟩)
      · exact k0_zero_mid_c hn z i0 hsum hS2 (Or.inr ⟨h910, le_of_lt (lt_of_not_le h56)⟩) hc3
  · -- c > 3*S2: Psi2 > S2_2 / 2 > (2 - 6/n) * S2!
    have hc_gt : ofNatK K 3 * S2 < c := lt_of_not_le hc3
    have hhalf := Psi2_gt_half_S2_2 hn z i0 hsum hS2 hU_lt
    have hS2_2_eq := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
    suffices hlt : (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2 < S2_2 z i0 / ofNatK K 2 by
      exact lt_trans hlt hhalf
    have h2n_pos : 0 < ofNatK K 2 * ofNatK K n := mul_pos (ofNatK_pos (by decide)) hn_pos
    have hL : ofNatK K 2 * ofNatK K n * ((ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2) =
        ofNatK K (4 * n - 12) * S2 := by
      rw [← F.mul_assoc (ofNatK K 2 * ofNatK K n), F.mul_assoc (ofNatK K 2),
          mul_sub (ofNatK K n), F.mul_comm (ofNatK K n) (ofNatK K 6 / ofNatK K n),
          div_mul_cancel hn_ne, mul_sub, ← F.mul_assoc (ofNatK K 2), ← ofNatK_mul,
          ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_sub_eq (by omega : 2 * 6 ≤ 2 * n * 2)]
      congr 2; omega
    have hR : ofNatK K 2 * ofNatK K n * (S2_2 z i0 / ofNatK K 2) =
        ofNatK K (n - 4) * c + ofNatK K n * S2 := by
      rw [F.mul_comm (ofNatK K 2) (ofNatK K n), F.mul_assoc (ofNatK K n),
          F.mul_comm (ofNatK K 2) (S2_2 z i0 / ofNatK K 2), div_mul_cancel (ne_of_gt (ofNatK_pos (by decide : 0 < 2))),
          hS2_2_eq, F.left_distrib, ← F.mul_assoc (ofNatK K n), F.mul_comm (ofNatK K n) (ofNatK K (n - 4)),
          F.mul_assoc (ofNatK K (n - 4))]
    have hmul_lt : ofNatK K 2 * ofNatK K n * ((ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2) <
        ofNatK K 2 * ofNatK K n * (S2_2 z i0 / ofNatK K 2) := by
      rw [hL, hR]
      have h1 := mul_lt_mul_of_pos_left hc_gt (ofNatK_pos (by omega : 0 < n - 4))
      rw [← F.mul_assoc, ← ofNatK_mul] at h1
      have h2 := add_lt_add_right h1 (ofNatK K n * S2)
      rw [← right_distrib, ← ofNatK_add] at h2
      have hnat : (n - 4) * 3 + n = 4 * n - 12 := by omega
      rw [hnat] at h2; exact h2
    by_cases hle : S2_2 z i0 / ofNatK K 2 ≤ (ofNatK K 2 - ofNatK K 6 / ofNatK K n) * S2
    · exact False.elim (not_le_of_lt hmul_lt (mul_le_mul_of_nonneg_left hle (le_of_lt h2n_pos)))
    · exact lt_of_not_le hle

-- Existence of a maximizer on Fin n for n >= 1
theorem exists_max_fin {n : Nat} (hn : 0 < n) (f : Fin n → K) :
    ∃ i0 : Fin n, ∀ i : Fin n, f i ≤ f i0 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      refine ⟨⟨0, by omega⟩, fun i => ?_⟩
      have hi : i = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hi]; exact F.le_refl _
    | succ k =>
      let f' : Fin (k + 1) → K := fun j => f ⟨j.val, by omega⟩
      obtain ⟨j0, hj0⟩ := ih (by omega) f'
      let last : Fin (k + 2) := ⟨k + 1, by omega⟩
      let i0' : Fin (k + 2) := ⟨j0.val, by omega⟩
      by_cases hcmp : f i0' ≤ f last
      · refine ⟨last, fun i => ?_⟩
        by_cases hi : i.val < k + 1
        · exact F.le_trans _ _ _ (hj0 ⟨i.val, hi⟩) hcmp
        · have heq : i = last := Fin.ext (by have := i.isLt; simp only [last]; omega)
          rw [heq]; exact F.le_refl _
      · refine ⟨i0', fun i => ?_⟩
        by_cases hi : i.val < k + 1
        · exact hj0 ⟨i.val, hi⟩
        · have heq : i = last := Fin.ext (by have := i.isLt; simp only [last]; omega)
          rw [heq]; exact le_of_lt (lt_of_not_le hcmp)

-- Case 2 of Master Analytic Inequality (STRICT inequality for n >= 9 and 2 * S4 > S2^2)!
theorem Psi_gt_case2 {n : Nat} (hn : 9 ≤ n) (z : Fin n → K)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hS4 : sq (normSq z) < ofNatK K 2 * sumPow4 z) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z < Psi z := by
  obtain ⟨i0, hmax⟩ := exists_max_fin (by omega : 0 < n) (fun i => sq (z i))
  have hx_gt : normSq z < ofNatK K 2 * sq (z i0) := by
    have hS4_le : sumPow4 z ≤ sq (z i0) * normSq z := by
      unfold sumPow4 normSq
      rw [← finSum_mul_left]
      apply finSum_le_finSum; intro i
      unfold pow4 sq
      exact mul_le_mul_of_nonneg_right (hmax i) (sq_nonneg (z i))
    have h1 : sq (normSq z) < ofNatK K 2 * (sq (z i0) * normSq z) :=
      lt_of_lt_of_le hS4 (mul_le_mul_of_nonneg_left hS4_le (ofNatK_nonneg 2))
    rw [← F.mul_assoc] at h1
    by_cases hle : ofNatK K 2 * sq (z i0) ≤ normSq z
    · exact False.elim (not_le_of_lt h1 (mul_le_mul_of_nonneg_right hle (le_of_lt hS2)))
    · exact lt_of_not_le hle
  have hr_lt : ofNatK K 2 * remSumSq z i0 < normSq z := by
    rw [remSumSq_eq, mul_sub]
    have h2S : ofNatK K 2 * normSq z = normSq z + normSq z := by
      simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
    rw [h2S]
    apply sub_pos.mp
    simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [← F.add_assoc, F.add_comm (normSq z) (-(normSq z) + -(normSq z)),
        F.add_assoc (-(normSq z)) (-(normSq z)) (normSq z), neg_add_cancel, add_zero,
        F.add_comm (-(normSq z)), ← F.sub_eq_add_neg]
    exact sub_pos.mpr hx_gt
  by_cases hU : ofNatK K 4 * S2_2 z i0 * normSq z ≤
      ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z)
  · -- Lemma 3 + Lemma 4!
    have h1 := Psi1_ge_of_S4_gt hn z i0 hS2 hS4 hmax
    have h2 := Psi2_gt_of_U_tilde_ge hn z i0 hsum hS2 hr_lt hU
    rw [Psi_eq_Psi1_add_Psi2 z i0]
    have hadd : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z =
        (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * normSq z + (ofNatK K 2 - ofNatK K 4 / ofNatK K n) * normSq z := by
      rw [← right_distrib]; congr 1
      simp only [F.sub_eq_add_neg]
      rw [add4_comm (ofNatK K 2) (-(ofNatK K 4 / ofNatK K n)) (ofNatK K 2) (-(ofNatK K 4 / ofNatK K n)),
          ← ofNatK_add, ← neg_add, ← add_div, ← ofNatK_add]
    rw [hadd]
    exact add_lt_add_of_le_of_lt h1 h2
  · have hU_lt := lt_of_not_le hU
    have hS2_2_eq := S2_2_eq (Nat.le_trans (by decide) hn) z i0 hsum
    have hU_lt' : ofNatK K n * (ofNatK K (n - 6) * sq (remSumSq z i0) + ofNatK K 2 * remSumSq z i0 * normSq z) <
        ofNatK K 4 * (ofNatK K (n - 4) * remSumSq z i0 + normSq z) * normSq z := by
      rw [← hS2_2_eq]; exact hU_lt
    have hnr_lt := nr_lt_four_S2 hn (remSumSq z i0) (normSq z) hS2 hU_lt'
    by_cases hex1 : ∃ j1 : Fin n, j1 ≠ i0 ∧ sq (z i0 + z j1) < ofNatK K 2 * normSq z / ofNatK K n
    · obtain ⟨j1, hj1, hlt1⟩ := hex1
      by_cases hex2 : ∃ j2 : Fin n, j2 ≠ i0 ∧ j2 ≠ j1 ∧ sq (z i0 + z j2) < ofNatK K 2 * normSq z / ofNatK K n
      · obtain ⟨j2, hj2, h12, hlt2⟩ := hex2
        exact Psi_gt_k0_ge2 hn z i0 j1 j2 hsum hS2 hS4 hmax hU_lt hj1 hj2 (Ne.symm h12) hlt1 hlt2
      · have hother : ∀ j : Fin n, j ≠ i0 → j ≠ j1 → ofNatK K 2 * normSq z / ofNatK K n ≤ sq (z i0 + z j) := by
          intro j hji hjj1
          by_cases hlt : sq (z i0 + z j) < ofNatK K 2 * normSq z / ofNatK K n
          · exact False.elim (hex2 ⟨j, hji, hjj1, hlt⟩)
          · exact le_of_not_lt hlt
        exact Psi_gt_k0_one hn z i0 j1 hsum hS2 hr_lt hnr_lt hj1 hlt1 hother
    · have hnone : ∀ j : Fin n, j ≠ i0 → ofNatK K 2 * normSq z / ofNatK K n ≤ sq (z i0 + z j) := by
        intro j hji
        by_cases hlt : sq (z i0 + z j) < ofNatK K 2 * normSq z / ofNatK K n
        · exact False.elim (hex1 ⟨j, hji, hlt⟩)
        · exact le_of_not_lt hlt
      exact Psi_gt_k0_zero hn z i0 hsum hS2 hU_lt hnone

-- MASTER ANALYTIC INEQUALITY (ALL n >= 8, ALL z in 1^perp \ {0})!
theorem Psi_ge_master {n : Nat} (hn : 8 ≤ n) (z : Fin n → K)
    (hsum : finSum n z = 0) (hS2 : 0 < normSq z) :
    (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z ≤ Psi z := by
  by_cases hcase : n = 8 ∨ ofNatK K 2 * sumPow4 z ≤ sq (normSq z)
  · exact Psi_ge_case1 hn z hsum hS2 hcase
  · have hn9 : 9 ≤ n := by
      have hne8 : n ≠ 8 := fun h => hcase (Or.inl h)
      omega
    have hS4 : sq (normSq z) < ofNatK K 2 * sumPow4 z :=
      lt_of_not_le (fun h => hcase (Or.inr h))
    exact le_of_lt (Psi_gt_case2 hn9 z hsum hS2 hS4)

end MasterAnalytic

/-! ### Section 6: Main Theorems — CRS Conjecture 14 (Upper Bound) & Equality Characterization -/

section MainTheorems

variable {K : Type} [F : LinearOrderedField K]
local instance : DecidableRel (α := K) (· ≤ ·) := F.leDec

-- Main Theorem 1: Cvetkovic-Rowlinson-Simic Conjecture 14 (Upper Bound) for ALL n >= 8!
-- For every simple graph G on n >= 8 vertices and any two orthogonal nonzero eigenvectors
-- u1, u2 of Q(G) with eigenvalues lam1 >= lam2:
--   lam2 - avgDeg(G) <= (n - 6) + 8 / n.
theorem crs_conj14_upper_n_ge_8 {n : Nat} (hn : 8 ≤ n) (G : SimpleGraph n)
    (u1 u2 : Fin n → K) (lam1 lam2 : K)
    (he1 : IsEigenvector G u1 lam1) (he2 : IsEigenvector G u2 lam2)
    (horth : dotProd u1 u2 = 0) (hlam : lam2 ≤ lam1) :
    lam2 - avgDegK G ≤ ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n := by
  obtain ⟨z, hS2, hsum, hcf⟩ := courant_fischer_one_perp G u1 u2 lam1 lam2 he1 he2 horth hlam
  have h1 := qf_sub_avgDeg_le_via_Psi (Nat.le_trans (by decide) hn) G z hsum
  have h2 := Psi_ge_master hn z hsum hS2
  have hdiff : (lam2 - avgDegK G) * normSq z ≤
      (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * normSq z := by
    have hL : (lam2 - avgDegK G) * normSq z ≤ signlessLaplacianQF G z - avgDegK G * normSq z := by
      rw [sub_mul]; simp only [F.sub_eq_add_neg]; exact add_le_add_right hcf _
    have hR : ofNatK K (n - 2) * normSq z - Psi z ≤
        ofNatK K (n - 2) * normSq z - (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z := by
      rw [F.sub_eq_add_neg (ofNatK K (n - 2) * normSq z), F.sub_eq_add_neg (ofNatK K (n - 2) * normSq z)]
      exact add_le_add (F.le_refl _) (neg_le_neg h2)
    have hR_eq : ofNatK K (n - 2) * normSq z - (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * normSq z =
        (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * normSq z := by
      rw [← sub_mul]; congr 1
      have hn2 : ofNatK K (n - 2) = ofNatK K (n - 6) + ofNatK K 4 := by
        rw [← ofNatK_add]; congr 1; omega
      rw [hn2]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_assoc (ofNatK K (n - 6)) (ofNatK K 4),
          ← F.add_assoc (ofNatK K 4) (-(ofNatK K 4)), F.add_neg_cancel, F.zero_add]
    rw [hR_eq] at hR
    exact F.le_trans _ _ _ hL (F.le_trans _ _ _ h1 hR)
  by_cases hle : lam2 - avgDegK G ≤ ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n
  · exact hle
  · exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_right (lt_of_not_le hle) hS2) hdiff)

-- Main Theorem 2: n = 7, m >= 10 (exact upper bound q2 - avgDeg <= 1 + 8/7 = 15/7)!
theorem crs_conj14_upper_n7_m_ge_10 (G : SimpleGraph 7)
    (hm : ofNatK K 10 ≤ edgeCountK G)
    (u1 u2 : Fin 7 → K) (lam1 lam2 : K)
    (he1 : IsEigenvector G u1 lam1) (he2 : IsEigenvector G u2 lam2)
    (horth : dotProd u1 u2 = 0) (hlam : lam2 ≤ lam1) :
    lam2 - avgDegK G ≤ ofNatK K (7 - 6) + ofNatK K 8 / ofNatK K 7 := by
  obtain ⟨z, hS2, hsum, hcf⟩ := courant_fischer_one_perp G u1 u2 lam1 lam2 he1 he2 horth hlam
  -- z^T Q(G) z <= pairSum (z u + z v)^2 = 5 * normSq z
  have hqf_le : signlessLaplacianQF G z ≤ ofNatK K 5 * normSq z := by
    have h1 : signlessLaplacianQF G z ≤ pairSum 7 (fun u v => sq (z u + z v)) := by
      unfold signlessLaplacianQF
      apply pairSum_le_pairSum; intro u v _
      by_cases hadj : G.adj u v = true
      · simp only [ite_eq_left hadj]; exact F.le_refl _
      · simp only [ite_eq_right hadj]; exact sq_nonneg _
    have h2 := pairSum_sq_add (by decide : 2 ≤ 7) z hsum
    rw [h2] at h1; exact h1
  have hlam2_le5 : lam2 ≤ ofNatK K 5 := by
    have hle := F.le_trans _ _ _ hcf hqf_le
    by_cases h : lam2 ≤ ofNatK K 5
    · exact h
    · exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_right (lt_of_not_le h) hS2) hle)
  have h7_pos : (0 : K) < ofNatK K 7 := ofNatK_pos (by decide)
  have havg_ge : ofNatK K 20 / ofNatK K 7 ≤ avgDegK G := by
    unfold avgDegK
    have hmul := mul_le_mul_of_nonneg_left hm (ofNatK_nonneg 2)
    rw [← ofNatK_mul] at hmul
    simp only [F.div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right hmul (le_of_lt (inv_pos h7_pos))
  have hsub : lam2 - avgDegK G ≤ ofNatK K 5 - ofNatK K 20 / ofNatK K 7 := by
    simp only [F.sub_eq_add_neg]; exact add_le_add hlam2_le5 (neg_le_neg havg_ge)
  have hrhs : ofNatK K 5 - ofNatK K 20 / ofNatK K 7 = ofNatK K (7 - 6) + ofNatK K 8 / ofNatK K 7 := by
    have h7ne : ofNatK K 7 ≠ (0 : K) := ne_of_gt h7_pos
    suffices hmul : (ofNatK K 5 - ofNatK K 20 / ofNatK K 7) * ofNatK K 7 =
        (ofNatK K (7 - 6) + ofNatK K 8 / ofNatK K 7) * ofNatK K 7 by
      have h := congrArg (fun t => t / ofNatK K 7) hmul
      rw [mul_div_cancel h7ne, mul_div_cancel h7ne] at h; exact h
    rw [sub_mul, right_distrib, div_mul_cancel h7ne, div_mul_cancel h7ne,
        ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_add, ← ofNatK_sub_eq (by decide : 20 ≤ 5 * 7)]
  rw [← hrhs]; exact hsub

-- Explicit construction of K_{2, n-2} for n >= 4
def K2nMinus2Graph (n : Nat) : SimpleGraph n where
  adj u v := (u.val < 2 && !(v.val < 2)) || (v.val < 2 && !(u.val < 2))
  symm u v := by
    by_cases hu : u.val < 2 <;> by_cases hv : v.val < 2 <;> simp [hu, hv]
  loopless u := by
    by_cases hu : u.val < 2 <;> simp [hu]

theorem K2nMinus2Graph_isK2nMinus2 {n : Nat} (hn : 4 ≤ n) :
    IsK2nMinus2 (K2nMinus2Graph n) := by
  refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ?_, ?_⟩
  · intro h; have hv : (0 : Nat) = 1 := congrArg Fin.val h; omega
  · intro x y
    unfold K2nMinus2Graph; dsimp
    constructor
    · intro h
      by_cases hx : x.val < 2
      · by_cases hy : y.val < 2
        · simp [hx, hy] at h
        · left
          refine ⟨?_, fun heq => hy (by rw [heq]; dsimp; omega), fun heq => hy (by rw [heq]; dsimp; omega)⟩
          have hx01 : x.val = 0 ∨ x.val = 1 := by omega
          rcases hx01 with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
      · by_cases hy : y.val < 2
        · right
          refine ⟨?_, fun heq => hx (by rw [heq]; dsimp; omega), fun heq => hx (by rw [heq]; dsimp; omega)⟩
          have hy01 : y.val = 0 ∨ y.val = 1 := by omega
          rcases hy01 with h0 | h1
          · left; exact Fin.ext h0
          · right; exact Fin.ext h1
        · simp [hx, hy] at h
    · intro h
      rcases h with ⟨hx, hy0, hy1⟩ | ⟨hy, hx0, hx1⟩
      · have hxlt : x.val < 2 := by rcases hx with rfl | rfl <;> dsimp <;> omega
        have hynlt : ¬ (y.val < 2) := by
          intro hlt
          have hy01 : y.val = 0 ∨ y.val = 1 := by omega
          rcases hy01 with h0 | h1
          · exact hy0 (Fin.ext h0)
          · exact hy1 (Fin.ext h1)
        simp [hxlt, hynlt]
      · have hylt : y.val < 2 := by rcases hy with rfl | rfl <;> dsimp <;> omega
        have hxnlt : ¬ (x.val < 2) := by
          intro hlt
          have hx01 : x.val = 0 ∨ x.val = 1 := by omega
          rcases hx01 with h0 | h1
          · exact hx0 (Fin.ext h0)
          · exact hx1 (Fin.ext h1)
        simp [hylt, hxnlt]

-- Every graph G satisfying IsK2nMinus2 (for n >= 6) is connected and attains equality!
theorem K2nMinus2_attains {n : Nat} (hn : 6 ≤ n) (G : SimpleGraph n)
    (hK : IsK2nMinus2 G) :
    IsConnected G ∧
    ∃ (u1 u2 : Fin n → K) (lam1 lam2 : K),
      IsEigenvector G u1 lam1 ∧ IsEigenvector G u2 lam2 ∧
      dotProd u1 u2 = 0 ∧ lam2 ≤ lam1 ∧
      lam2 - avgDegK G = ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n := by
  obtain ⟨a, b, hab, hadj⟩ := hK
  -- Pick a witness w outside {a, b} (exists since n >= 6)
  have hex_w : ∃ w : Fin n, w ≠ a ∧ w ≠ b := by
    by_cases h0 : a.val ≠ 0 ∧ b.val ≠ 0
    · exact ⟨⟨0, by omega⟩, fun h => h0.1 (congrArg Fin.val h).symm, fun h => h0.2 (congrArg Fin.val h).symm⟩
    · by_cases h1 : a.val ≠ 1 ∧ b.val ≠ 1
      · exact ⟨⟨1, by omega⟩, fun h => h1.1 (congrArg Fin.val h).symm, fun h => h1.2 (congrArg Fin.val h).symm⟩
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · intro ha2; have hva : a.val = 2 := (congrArg Fin.val ha2).symm
          by_cases hb0 : b.val = 0
          · exact h1 ⟨by omega, by omega⟩
          · exact h0 ⟨by omega, hb0⟩
        · intro hb2; have hvb : b.val = 2 := (congrArg Fin.val hb2).symm
          by_cases ha0 : a.val = 0
          · exact h1 ⟨by omega, by omega⟩
          · exact h0 ⟨ha0, by omega⟩
  obtain ⟨w0, hw0a, hw0b⟩ := hex_w
  -- Part 1: Connectedness of G
  have hconn : IsConnected G := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      exact ⟨0, fun _ => x, rfl, rfl, fun i hi => by omega⟩
    · by_cases hadj_xy : G.adj x y = true
      · refine ⟨1, fun i => if i.val = 0 then x else y, rfl, rfl, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        subst hi0; exact hadj_xy
      · -- Both in {a, b} (connect via w0) or both outside {a, b} (connect via a)
        by_cases hx : x = a ∨ x = b
        · have hy : y = a ∨ y = b := by
            by_cases hya : y = a
            · exact Or.inl hya
            · by_cases hyb : y = b
              · exact Or.inr hyb
              · exact False.elim (hadj_xy ((hadj x y).mpr (Or.inl ⟨hx, hya, hyb⟩)))
          refine ⟨2, fun i => if i.val = 0 then x else if i.val = 1 then w0 else y, rfl, rfl, fun i hi => ?_⟩
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · exact (hadj x w0).mpr (Or.inl ⟨hx, hw0a, hw0b⟩)
          · exact (hadj w0 y).mpr (Or.inr ⟨hy, hw0a, hw0b⟩)
        · have hxa : x ≠ a := fun h => hx (Or.inl h)
          have hxb : x ≠ b := fun h => hx (Or.inr h)
          have hya : y ≠ a := fun h => hadj_xy ((hadj x y).mpr (Or.inr ⟨Or.inl h, hxa, hxb⟩))
          have hyb : y ≠ b := fun h => hadj_xy ((hadj x y).mpr (Or.inr ⟨Or.inr h, hxa, hxb⟩))
          refine ⟨2, fun i => if i.val = 0 then x else if i.val = 1 then a else y, rfl, rfl, fun i hi => ?_⟩
          have hi01 : i = 0 ∨ i = 1 := by omega
          rcases hi01 with rfl | rfl
          · exact (hadj x a).mpr (Or.inr ⟨Or.inl rfl, hxa, hxb⟩)
          · exact (hadj a y).mpr (Or.inl ⟨Or.inl rfl, hya, hyb⟩)
  -- Helper: sum of indicator outside {a, b} is n - 2
  have hsum_out : finSum n (fun v => if v = a ∨ v = b then (0 : K) else 1) = ofNatK K (n - 2) := by
    have hsp1 := finSum_split a (fun v => if v = a ∨ v = b then (0 : K) else (1 : K))
    have hsp2 := finSum_split b (fun v => if v = a then (0 : K) else if v = a ∨ v = b then 0 else 1)
    have h1 : finSum n (fun _ : Fin n => (1 : K)) = ofNatK K n := by rw [finSum_const, mul_one]
    have hde : finSum n (fun v => (1 : K)) =
        finSum n (fun v => if v = a ∨ v = b then (0 : K) else 1) +
        finSum n (fun v => if v = a then (1 : K) else 0) +
        finSum n (fun v => if v = b then (1 : K) else 0) := by
      rw [← finSum_add, ← finSum_add]
      apply finSum_congr; intro v
      by_cases hva : v = a
      · subst hva; simp [hab, F.zero_add, add_zero]
      · by_cases hvb : v = b
        · subst hvb; simp [hva, F.zero_add]
        · simp [hva, hvb, add_zero]
    rw [h1, finSum_single, finSum_single] at hde
    have hn2 : ofNatK K n = ofNatK K (n - 2) + (1 : K) + (1 : K) := by
      have h : n = (n - 2) + 1 + 1 := by omega
      rw [h]; rfl
    rw [hn2] at hde
    exact (add_right_cancel (add_right_cancel hde)).symm
  -- Helper: degrees in G
  have hdeg_ab : ∀ x : Fin n, (x = a ∨ x = b) → degK G x = ofNatK K (n - 2) := by
    intro x hx
    unfold degK
    rw [← hsum_out]
    apply finSum_congr; intro v
    by_cases hv : v = a ∨ v = b
    · have hna : G.adj x v = false := by
        cases h : G.adj x v
        · rfl
        · exfalso; rcases (hadj x v).mp h with ⟨_, hva, hvb⟩ | ⟨_, hxa, hxb⟩
          · rcases hv with rfl | rfl
            · exact hva rfl
            · exact hvb rfl
          · rcases hx with rfl | rfl
            · exact hxa rfl
            · exact hxb rfl
      simp [hv, hna]
    · have hva : v ≠ a := fun h => hv (Or.inl h)
      have hvb : v ≠ b := fun h => hv (Or.inr h)
      have ha_xv : G.adj x v = true := (hadj x v).mpr (Or.inl ⟨hx, hva, hvb⟩)
      simp [hv, ha_xv]
  have hdeg_out : ∀ x : Fin n, x ≠ a → x ≠ b → degK G x = ofNatK K 2 := by
    intro x hxa hxb
    unfold degK
    have hcongr : finSum n (fun v => if G.adj x v then (1 : K) else 0) =
        finSum n (fun v => if v = a then (1 : K) else 0) +
        finSum n (fun v => if v = b then (1 : K) else 0) := by
      rw [← finSum_add]
      apply finSum_congr; intro v
      by_cases hva : v = a
      · subst hva
        have had : G.adj x v = true := (hadj x v).mpr (Or.inr ⟨Or.inl rfl, hxa, hxb⟩)
        simp [had, hab, add_zero]
      · by_cases hvb : v = b
        · subst hvb
          have had : G.adj x v = true := (hadj x v).mpr (Or.inr ⟨Or.inr rfl, hxa, hxb⟩)
          simp [had, Ne.symm hab, F.zero_add]
        · have hna : G.adj x v = false := by
            cases h : G.adj x v
            · rfl
            · exfalso; rcases (hadj x v).mp h with ⟨hx, _, _⟩ | ⟨hv, _, _⟩
              · rcases hx with rfl | rfl
                · exact hxa rfl
                · exact hxb rfl
              · rcases hv with rfl | rfl
                · exact hva rfl
                · exact hvb rfl
          simp [hna, hva, hvb, add_zero]
    rw [hcongr, finSum_single, finSum_single]
    simp only [ofNatK, F.zero_add]
  -- Part 2: Edge count and average degree
  have hsum_deg : finSum n (degK G) = ofNatK K (4 * n - 8) := by
    have hcongr : finSum n (degK G) =
        finSum n (fun x => if x = a ∨ x = b then (0 : K) else ofNatK K 2) +
        finSum n (fun x => if x = a then ofNatK K (n - 2) else 0) +
        finSum n (fun x => if x = b then ofNatK K (n - 2) else 0) := by
      rw [← finSum_add, ← finSum_add]
      apply finSum_congr; intro x
      by_cases hxa : x = a
      · subst hxa; rw [hdeg_ab x (Or.inl rfl)]; simp [hab, F.zero_add, add_zero]
      · by_cases hxb : x = b
        · subst hxb; rw [hdeg_ab x (Or.inr rfl)]; simp [Ne.symm hab, F.zero_add]
        · rw [hdeg_out x hxa hxb]; simp [hxa, hxb, add_zero]
    rw [hcongr, finSum_single, finSum_single]
    have h2out : finSum n (fun x => if x = a ∨ x = b then (0 : K) else ofNatK K 2) =
        ofNatK K 2 * ofNatK K (n - 2) := by
      rw [← hsum_out, ← finSum_mul_left]
      apply finSum_congr; intro x
      by_cases hx : x = a ∨ x = b <;> simp [hx, mul_zero, mul_one]
    rw [h2out, ← ofNatK_mul, ← ofNatK_add, ← ofNatK_add]
    congr 1; omega
  have havg : avgDegK G = ofNatK K (4 * n - 8) / ofNatK K n := by
    unfold avgDegK; rw [← sum_degK_eq_two_mul_edgeCountK, hsum_deg]
  -- Part 3: Explicit orthogonal eigenvectors u1 (lam1 = n) and u2 (lam2 = n - 2)
  let u1 : Fin n → K := fun x => if x = a ∨ x = b then ofNatK K (n - 2) else ofNatK K 2
  let u2 : Fin n → K := fun x => if x = a then (1 : K) else if x = b then -(1 : K) else 0
  have hu1_norm : 0 < normSq u1 := by
    unfold normSq
    have hsp := finSum_split a (fun x => sq (u1 x))
    rw [hsp]
    have h1 : 0 < sq (u1 a) := by
      have hua : u1 a = ofNatK K (n - 2) := by simp [u1]
      rw [hua]; exact mul_pos (ofNatK_pos (by omega)) (ofNatK_pos (by omega))
    have h2 : 0 ≤ finSum n (fun i => if i = a then (0 : K) else sq (u1 i)) := by
      apply finSum_nonneg; intro i
      by_cases hi : i = a
      · simp [hi]; exact F.le_refl 0
      · simp [hi]; exact sq_nonneg _
    have h12 := add_lt_add_of_lt_of_le h1 h2; rw [add_zero] at h12; exact h12
  have hu1_eig : ∀ i : Fin n, signlessLaplacianMul G u1 i = ofNatK K n * u1 i := by
    intro i; unfold signlessLaplacianMul
    by_cases hi : i = a ∨ i = b
    · rw [hdeg_ab i hi]
      have hui : u1 i = ofNatK K (n - 2) := by simp [u1, hi]
      rw [hui]
      have hsum_adj : finSum n (fun v => if G.adj i v then u1 v else 0) =
          ofNatK K 2 * ofNatK K (n - 2) := by
        rw [← hsum_out, ← finSum_mul_left]
        apply finSum_congr; intro v
        by_cases hv : v = a ∨ v = b
        · have hna : G.adj i v = false := by
            cases h : G.adj i v
            · rfl
            · exfalso; rcases (hadj i v).mp h with ⟨_, hva, hvb⟩ | ⟨_, hia, hib⟩
              · rcases hv with rfl | rfl
                · exact hva rfl
                · exact hvb rfl
              · rcases hi with rfl | rfl
                · exact hia rfl
                · exact hib rfl
          simp [hv, hna, mul_zero]
        · have hva : v ≠ a := fun h => hv (Or.inl h)
          have hvb : v ≠ b := fun h => hv (Or.inr h)
          have had : G.adj i v = true := (hadj i v).mpr (Or.inl ⟨hi, hva, hvb⟩)
          simp [hv, had, u1, mul_one]
      rw [hsum_adj, ← right_distrib, ← ofNatK_add]
      congr 2; omega
    · have hia : i ≠ a := fun h => hi (Or.inl h)
      have hib : i ≠ b := fun h => hi (Or.inr h)
      rw [hdeg_out i hia hib]
      have hui : u1 i = ofNatK K 2 := by simp [u1, hi]
      rw [hui]
      have hsum_adj : finSum n (fun v => if G.adj i v then u1 v else 0) =
          ofNatK K (n - 2) + ofNatK K (n - 2) := by
        have hcongr : finSum n (fun v => if G.adj i v then u1 v else 0) =
            finSum n (fun v => if v = a then ofNatK K (n - 2) else 0) +
            finSum n (fun v => if v = b then ofNatK K (n - 2) else 0) := by
          rw [← finSum_add]
          apply finSum_congr; intro v
          by_cases hva : v = a
          · subst hva
            have had : G.adj i v = true := (hadj i v).mpr (Or.inr ⟨Or.inl rfl, hia, hib⟩)
            simp [had, hab, u1, add_zero]
          · by_cases hvb : v = b
            · subst hvb
              have had : G.adj i v = true := (hadj i v).mpr (Or.inr ⟨Or.inr rfl, hia, hib⟩)
              simp [had, Ne.symm hab, u1, F.zero_add]
            · have hna : G.adj i v = false := by
                cases h : G.adj i v
                · rfl
                · exfalso; rcases (hadj i v).mp h with ⟨h', _, _⟩ | ⟨hv, _, _⟩
                  · exact hi h'
                  · rcases hv with rfl | rfl
                    · exact hva rfl
                    · exact hvb rfl
              simp [hna, hva, hvb, add_zero]
        rw [hcongr, finSum_single, finSum_single]
      rw [hsum_adj, ← ofNatK_mul, ← ofNatK_add, ← ofNatK_add, ← ofNatK_mul]
      congr 1; omega
  have hu2_norm : 0 < normSq u2 := by
    unfold normSq
    have hsp := finSum_split a (fun x => sq (u2 x))
    rw [hsp]
    have h1 : 0 < sq (u2 a) := by
      have hua : u2 a = (1 : K) := by simp [u2]
      rw [hua]; unfold sq; rw [F.one_mul]; exact zero_lt_one
    have h2 : 0 ≤ finSum n (fun i => if i = a then (0 : K) else sq (u2 i)) := by
      apply finSum_nonneg; intro i
      by_cases hi : i = a
      · simp [hi]; exact F.le_refl 0
      · simp [hi]; exact sq_nonneg _
    have h12 := add_lt_add_of_lt_of_le h1 h2; rw [add_zero] at h12; exact h12
  have hu2_eig : ∀ i : Fin n, signlessLaplacianMul G u2 i = ofNatK K (n - 2) * u2 i := by
    intro i; unfold signlessLaplacianMul
    by_cases hia : i = a
    · subst hia
      rw [hdeg_ab i (Or.inl rfl)]
      have hsum0 : finSum n (fun v => if G.adj i v then u2 v else 0) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun v => by
          by_cases hv : v = i ∨ v = b
          · have hna : G.adj i v = false := by
              cases h : G.adj i v
              · rfl
              · exfalso; rcases (hadj i v).mp h with ⟨_, hva, hvb⟩ | ⟨_, h1, h2⟩
                · rcases hv with rfl | rfl
                  · exact hva rfl
                  · exact hvb rfl
                · exact h1 rfl
            simp [hna]
          · have h1 : v ≠ i := fun h => hv (Or.inl h)
            have h2 : v ≠ b := fun h => hv (Or.inr h)
            simp [u2, h1, h2])]
        exact finSum_zero n
      rw [hsum0, add_zero]
    · by_cases hib : i = b
      · subst hib
        rw [hdeg_ab i (Or.inr rfl)]
        have hsum0 : finSum n (fun v => if G.adj i v then u2 v else 0) = 0 := by
          rw [finSum_congr (g := fun _ => (0 : K)) (fun v => by
            by_cases hv : v = a ∨ v = i
            · have hna : G.adj i v = false := by
                cases h : G.adj i v
                · rfl
                · exfalso; rcases (hadj i v).mp h with ⟨_, hva, hvb⟩ | ⟨_, h1, h2⟩
                  · rcases hv with rfl | rfl
                    · exact hva rfl
                    · exact hvb rfl
                  · exact h2 rfl
              simp [hna]
            · have h1 : v ≠ a := fun h => hv (Or.inl h)
              have h2 : v ≠ i := fun h => hv (Or.inr h)
              simp [u2, h1, h2])]
          exact finSum_zero n
        rw [hsum0, add_zero]
      · have hui : u2 i = 0 := by simp [u2, hia, hib]
        rw [hui, mul_zero, mul_zero, F.zero_add]
        have hcongr : finSum n (fun v => if G.adj i v then u2 v else 0) =
            finSum n (fun v => if v = a then (1 : K) else 0) +
            finSum n (fun v => if v = b then -(1 : K) else 0) := by
          rw [← finSum_add]
          apply finSum_congr; intro v
          by_cases hva : v = a
          · subst hva
            have had : G.adj i v = true := (hadj i v).mpr (Or.inr ⟨Or.inl rfl, hia, hib⟩)
            simp [had, hab, u2, add_zero]
          · by_cases hvb : v = b
            · subst hvb
              have had : G.adj i v = true := (hadj i v).mpr (Or.inr ⟨Or.inr rfl, hia, hib⟩)
              simp [had, Ne.symm hab, u2, F.zero_add]
            · simp [u2, hva, hvb, add_zero]
        rw [hcongr, finSum_single, finSum_single, F.add_neg_cancel]
  have horth : dotProd u1 u2 = 0 := by
    unfold dotProd
    have hcongr : finSum n (fun i => u1 i * u2 i) =
        finSum n (fun i => if i = a then ofNatK K (n - 2) else 0) +
        finSum n (fun i => if i = b then -ofNatK K (n - 2) else 0) := by
      rw [← finSum_add]
      apply finSum_congr; intro i
      by_cases hia : i = a
      · subst hia; simp [u1, u2, hab, mul_one, add_zero]
      · by_cases hib : i = b
        · subst hib; simp [u1, u2, Ne.symm hab, mul_neg, mul_one, F.zero_add]
        · simp [u1, u2, hia, hib, mul_zero, add_zero]
    rw [hcongr, finSum_single, finSum_single, F.add_neg_cancel]
  have heq_val : ofNatK K (n - 2) - avgDegK G = ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n := by
    rw [havg]
    have hn_ne : ofNatK K n ≠ (0 : K) := ne_of_gt (ofNatK_pos (by omega))
    suffices hmul : (ofNatK K (n - 2) - ofNatK K (4 * n - 8) / ofNatK K n) * ofNatK K n =
        (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * ofNatK K n by
      have h := congrArg (fun t => t / ofNatK K n) hmul
      rw [mul_div_cancel hn_ne, mul_div_cancel hn_ne] at h; exact h
    have h4le : 4 * n - 8 ≤ (n - 2) * n := by
      have h4 : 4 * (n - 2) = 4 * n - 8 := by omega
      rw [← h4, Nat.mul_comm 4 (n - 2)]
      exact Nat.mul_le_mul_left (n - 2) (by omega)
    rw [sub_mul, right_distrib, div_mul_cancel hn_ne, div_mul_cancel hn_ne,
        ← ofNatK_mul, ← ofNatK_mul, ← ofNatK_add, ← ofNatK_sub_eq h4le]
    congr 1
    have h1 : (n - 2) * n + 2 * n = n * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
    have h2 : (n - 6) * n + 6 * n = n * n := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hn]
    omega
  exact ⟨hconn, u1, u2, ofNatK K n, ofNatK K (n - 2), ⟨hu1_norm, hu1_eig⟩, ⟨hu2_norm, hu2_eig⟩,
         horth, ofNatK_le_ofNatK (by omega), heq_val⟩

-- Equality characterization helpers
theorem finSum_eq_finSum_of_le {n : Nat} {f g : Fin n → K}
    (hle : ∀ i, f i ≤ g i) (heq : finSum n f = finSum n g) :
    ∀ i, f i = g i := by
  intro i
  by_cases h : f i = g i
  · exact h
  · exfalso
    have hlt : f i < g i := lt_of_le_of_ne (hle i) h
    have hsp_f := finSum_split i f
    have hsp_g := finSum_split i g
    have hrem : finSum n (fun j => if j = i then (0 : K) else f j) ≤
        finSum n (fun j => if j = i then (0 : K) else g j) := by
      apply finSum_le_finSum; intro j
      by_cases hj : j = i
      · simp [hj]; exact F.le_refl 0
      · simp [hj]; exact hle j
    have hsum_lt : finSum n f < finSum n g := by
      rw [hsp_f, hsp_g]
      exact add_lt_add_of_lt_of_le hlt hrem
    rw [heq] at hsum_lt
    exact not_le_of_lt hsum_lt (F.le_refl _)

theorem pairSum_eq_pairSum_of_le {n : Nat} {f g : Fin n → Fin n → K}
    (hle : ∀ u v : Fin n, u.val < v.val → f u v ≤ g u v)
    (heq : pairSum n f = pairSum n g) :
    ∀ u v : Fin n, u.val < v.val → f u v = g u v := by
  have houter_le : ∀ u : Fin n,
      finSum n (fun v => if u.val < v.val then f u v else 0) ≤
      finSum n (fun v => if u.val < v.val then g u v else 0) := by
    intro u; apply finSum_le_finSum; intro v
    by_cases h : u.val < v.val
    · simp only [ite_eq_left h]; exact hle u v h
    · simp only [ite_eq_right h]; exact F.le_refl 0
  have houter_eq := finSum_eq_finSum_of_le houter_le heq
  intro u v huv
  have hinner_le : ∀ w : Fin n,
      (if u.val < w.val then f u w else (0 : K)) ≤
      (if u.val < w.val then g u w else 0) := by
    intro w
    by_cases h : u.val < w.val
    · simp only [ite_eq_left h]; exact hle u w h
    · simp only [ite_eq_right h]; exact F.le_refl 0
  have hpt := finSum_eq_finSum_of_le hinner_le (houter_eq u) v
  simp only [ite_eq_left huv] at hpt
  exact hpt

theorem sq_eq_sq_iff {x y : K} (h : sq x = sq y) : x = y ∨ x = -y := by
  have hprod : (x - y) * (x + y) = 0 := by
    rw [sub_mul, F.left_distrib, F.left_distrib, F.mul_comm y x]
    change sq x + x * y - (x * y + sq y) = 0
    rw [h, F.add_comm (sq y) (x * y), sub_self]
  rcases mul_eq_zero hprod with h1 | h2
  · left
    have h' : x - y + y = 0 + y := congrArg (· + y) h1
    rw [sub_add_cancel, F.zero_add] at h'; exact h'
  · right
    have h' : x + y + (-y) = 0 + (-y) := congrArg (· + -y) h2
    rw [F.add_assoc, F.add_neg_cancel, add_zero, F.zero_add] at h'; exact h'

theorem sq_eq_zero_iff {x : K} (h : sq x = 0) : x = 0 := by
  rcases mul_eq_zero h with h0 | h0 <;> exact h0

-- Equality in universal_quartic_lb with a = S2 / 2 forces t = 0 or t^2 = S2 / 2
theorem universal_quartic_eq_iff {n : Nat} (hn : 8 ≤ n) {S2 : K} (hS2 : 0 < S2) (t : K)
    (heq : (ofNatK K 4 * S2 / (ofNatK K n * (S2 / ofNatK K 2))) * sq t -
           (ofNatK K 2 * S2 / (ofNatK K n * sq (S2 / ofNatK K 2))) * pow4 t =
           minK (sq t) (ofNatK K 2 * S2 / ofNatK K n)) :
    t = 0 ∨ sq t = S2 / ofNatK K 2 := by
  let a := S2 / ofNatK K 2
  have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have ha_pos : 0 < a := div_pos hS2 h2_pos
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have hna_pos : 0 < ofNatK K n * a := mul_pos hn_pos ha_pos
  have hna2_pos : 0 < ofNatK K n * sq a := mul_pos hn_pos (mul_pos ha_pos ha_pos)
  have hna : ofNatK K 4 * S2 ≤ ofNatK K n * a := by
    have hmul : ofNatK K 8 * S2 ≤ ofNatK K n * S2 :=
      mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK hn) (le_of_lt hS2)
    have h42 : ofNatK K 4 * ofNatK K 2 = ofNatK K 8 := by rw [← ofNatK_mul]
    unfold a; rw [← mul_div_assoc]
    apply (le_div_iff h2_pos).mpr
    rw [F.mul_assoc, F.mul_comm S2 (ofNatK K 2), ← F.mul_assoc, h42]; exact hmul
  have hcoeff_pos : 0 < ofNatK K 2 * S2 / (ofNatK K n * sq a) :=
    div_pos (mul_pos h2_pos hS2) hna2_pos
  by_cases hle : sq t ≤ ofNatK K 2 * S2 / ofNatK K n
  · left
    have hmin : minK (sq t) (ofNatK K 2 * S2 / ofNatK K n) = sq t := by
      unfold minK; exact ite_eq_left hle
    rw [hmin] at heq
    have hdiff0 : ((ofNatK K n * a - ofNatK K 4 * S2) / (ofNatK K n * a)) * sq t +
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t = 0 := by
      have hdiff : sq t - ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
          (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) =
          ((ofNatK K n * a - ofNatK K 4 * S2) / (ofNatK K n * a)) * sq t +
          (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t := by
        rw [sub_div, div_self (ne_of_gt hna_pos), sub_mul, F.one_mul]
        simp only [F.sub_eq_add_neg, neg_add, neg_neg, F.add_assoc]
      rw [← hdiff, heq, sub_self]
    have hterm1 : 0 ≤ ((ofNatK K n * a - ofNatK K 4 * S2) / (ofNatK K n * a)) * sq t :=
      F.mul_nonneg _ _ (div_nonneg (sub_nonneg.mpr hna) hna_pos) (sq_nonneg t)
    have hterm2 : 0 ≤ (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t :=
      F.mul_nonneg _ _ (le_of_lt hcoeff_pos) (sq_nonneg (sq t))
    have hterm2_zero : (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t = 0 := by
      apply F.le_antisymm _ _ _ hterm2
      have h := add_le_add_right hterm1 ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t)
      rw [F.zero_add, hdiff0] at h; exact h
    rcases mul_eq_zero hterm2_zero with h0 | hpow4
    · exact False.elim (ne_of_gt hcoeff_pos h0)
    · exact sq_eq_zero_iff (sq_eq_zero_iff hpow4)
  · right
    have hmin : minK (sq t) (ofNatK K 2 * S2 / ofNatK K n) = ofNatK K 2 * S2 / ofNatK K n := by
      unfold minK; exact ite_eq_right hle
    rw [hmin] at heq
    have hdiff : ofNatK K 2 * S2 / ofNatK K n -
        ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
         (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) =
        (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a) := by
      have hne : ofNatK K n * sq a ≠ 0 := ne_of_gt hna2_pos
      have hn_ne : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      have hna_ne : ofNatK K n * a ≠ 0 := ne_of_gt hna_pos
      suffices hmul : (ofNatK K 2 * S2 / ofNatK K n -
          ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t -
           (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t)) * (ofNatK K n * sq a) =
          ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a)) * (ofNatK K n * sq a) by
        have h := congrArg (fun x => x / (ofNatK K n * sq a)) hmul
        rw [mul_div_cancel hne, mul_div_cancel hne] at h; exact h
      have hR : ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * sq (sq t - a)) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * sq (sq t - a) := by
        rw [F.mul_assoc, F.mul_comm (sq (sq t - a)), ← F.mul_assoc, div_mul_cancel hne]
      rw [hR, sq_sub, sub_mul, sub_mul]
      have hT1 : (ofNatK K 2 * S2 / ofNatK K n) * (ofNatK K n * sq a) = (ofNatK K 2 * S2) * sq a := by
        rw [← F.mul_assoc, div_mul_cancel hn_ne]
      have hT2 : ((ofNatK K 4 * S2 / (ofNatK K n * a)) * sq t) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * (ofNatK K 2 * (sq t * a)) := by
        have hna2 : ofNatK K n * sq a = (ofNatK K n * a) * a := by unfold sq; rw [← F.mul_assoc]
        rw [hna2, F.mul_comm _ (sq t), F.mul_assoc (sq t), ← F.mul_assoc _ (ofNatK K n * a),
            div_mul_cancel hna_ne]
        have h22 : ofNatK K 2 * ofNatK K 2 = ofNatK K 4 := by rw [← ofNatK_mul]
        rw [← h22, F.mul_comm (sq t), F.mul_assoc (ofNatK K 2 * ofNatK K 2 * S2),
            F.mul_comm a (sq t), F.mul_assoc (ofNatK K 2), F.mul_comm (ofNatK K 2) S2,
            ← F.mul_assoc (ofNatK K 2), F.mul_assoc (ofNatK K 2 * S2), F.mul_comm (ofNatK K 2) S2]
      have hT3 : ((ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 t) * (ofNatK K n * sq a) =
          (ofNatK K 2 * S2) * pow4 t := by
        rw [F.mul_assoc, F.mul_comm (pow4 t), ← F.mul_assoc, div_mul_cancel hne]
      rw [hT1, hT2, hT3]; unfold pow4; rw [mul_sub, F.left_distrib]
      simp only [F.sub_eq_add_neg, neg_add, neg_neg]
      rw [F.add_comm ((ofNatK K 2 * S2) * sq (sq t)),
          F.add_assoc ((ofNatK K 2 * S2) * sq a),
          F.add_comm (-((ofNatK K 2 * S2) * (ofNatK K 2 * (sq t * a))))]
    rw [heq, sub_self] at hdiff
    rcases mul_eq_zero hdiff.symm with h0 | hsq0
    · exact False.elim (ne_of_gt hcoeff_pos h0)
    · have hsub0 := sq_eq_zero_iff hsq0
      have h' : sq t - a + a = 0 + a := congrArg (· + a) hsub0
      rw [sub_add_cancel, F.zero_add] at h'; exact h'

-- Pure structural lemma: connected graph G on n >= 8 with z in 1^perp \ {0} satisfying
-- adj u v = true -> (z u + z v)^2 = S2 / 2 and adj u v = false -> z u + z v = 0
-- MUST be K_{2, n-2}!
theorem eq_K2nMinus2_of_binary_pair_sq {n : Nat} (hn : 8 ≤ n) (G : SimpleGraph n)
    (hconn : IsConnected G) (z : Fin n → K) (hsum : finSum n z = 0) (hS2 : 0 < normSq z)
    (hedge : ∀ u v : Fin n, u ≠ v →
      (G.adj u v = true → sq (z u + z v) = normSq z / ofNatK K 2) ∧
      (G.adj u v = false → z u + z v = 0)) :
    IsK2nMinus2 G := by
  let S2 := normSq z
  have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have hS2_2_pos : 0 < S2 / ofNatK K 2 := div_pos hS2 h2_pos
  have hpair_bin : ∀ u v : Fin n, u ≠ v → z u + z v = 0 ∨ sq (z u + z v) = S2 / ofNatK K 2 := by
    intro u v huv
    cases h : G.adj u v
    · exact Or.inl ((hedge u v huv).2 h)
    · exact Or.inr ((hedge u v huv).1 h)
  -- Case split: does there exist w with z w = 0?
  by_cases hex0 : ∃ w : Fin n, z w = 0
  · obtain ⟨w, hzw⟩ := hex0
    have hsq_bin : ∀ x : Fin n, z x = 0 ∨ sq (z x) = S2 / ofNatK K 2 := by
      intro x
      by_cases hxw : x = w
      · subst hxw; exact Or.inl hzw
      · rcases hpair_bin x w hxw with h0 | h1
        · rw [hzw, add_zero] at h0; exact Or.inl h0
        · rw [hzw, add_zero] at h1; exact Or.inr h1
    -- There exists u with z u != 0
    have hex_u : ∃ u : Fin n, z u ≠ 0 := by
      by_cases h : ∃ u : Fin n, z u ≠ 0
      · exact h
      · exfalso
        have hall0 : ∀ u : Fin n, sq (z u) = 0 := by
          intro u
          have hu0 : z u = 0 := by
            by_cases hu : z u = 0
            · exact hu
            · exact False.elim (h ⟨u, hu⟩)
          rw [hu0]; unfold sq; exact zero_mul 0
        have hS0 : normSq z = 0 := by
          unfold normSq; rw [finSum_congr hall0]; exact finSum_zero n
        exact ne_of_gt hS2 hS0
    obtain ⟨u, hzu⟩ := hex_u
    have hsq_u : sq (z u) = S2 / ofNatK K 2 := by
      rcases hsq_bin u with h0 | h1
      · exact False.elim (hzu h0)
      · exact h1
    -- There exists v != u with z v != 0
    have hrem_u : finSum n (fun i => if i = u then (0 : K) else sq (z i)) = S2 / ofNatK K 2 := by
      have hsp := finSum_split u (fun i => sq (z i))
      change S2 = sq (z u) + finSum n (fun i => if i = u then (0 : K) else sq (z i)) at hsp
      rw [hsq_u] at hsp
      have h2half : S2 / ofNatK K 2 + S2 / ofNatK K 2 = S2 := by
        rw [← add_div]
        have h2S : S2 + S2 = ofNatK K 2 * S2 := by simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
        rw [h2S, F.mul_comm (ofNatK K 2), mul_div_cancel (ne_of_gt h2_pos)]
      have hsp' : S2 / ofNatK K 2 + S2 / ofNatK K 2 =
          S2 / ofNatK K 2 + finSum n (fun i => if i = u then (0 : K) else sq (z i)) := by
        rw [h2half]; exact hsp
      exact (add_left_cancel hsp').symm
    have hex_v : ∃ v : Fin n, v ≠ u ∧ z v ≠ 0 := by
      by_cases h : ∃ v : Fin n, v ≠ u ∧ z v ≠ 0
      · exact h
      · exfalso
        have hall0 : ∀ i : Fin n, (if i = u then (0 : K) else sq (z i)) = 0 := by
          intro i
          by_cases hiu : i = u
          · simp [hiu]
          · simp only [ite_eq_right hiu]
            have hi0 : z i = 0 := by
              by_cases hi : z i = 0
              · exact hi
              · exact False.elim (h ⟨i, hiu, hi⟩)
            rw [hi0]; unfold sq; exact zero_mul 0
        rw [finSum_congr hall0, finSum_zero] at hrem_u
        exact ne_of_gt hS2_2_pos hrem_u.symm
    obtain ⟨v, hvu, hzv⟩ := hex_v
    have hsq_v : sq (z v) = S2 / ofNatK K 2 := by
      rcases hsq_bin v with h0 | h1
      · exact False.elim (hzv h0)
      · exact h1
    -- All other vertices x != u, x != v have z x = 0!
    have hrest_zero : ∀ x : Fin n, x ≠ u → x ≠ v → z x = 0 := by
      have hsp := finSum_split v (fun i => if i = u then (0 : K) else sq (z i))
      rw [hrem_u, ite_eq_right hvu, hsq_v] at hsp
      have hsum0 : finSum n (fun i => if i = v then (0 : K) else if i = u then (0 : K) else sq (z i)) = 0 := by
        have h' : S2 / ofNatK K 2 + 0 = S2 / ofNatK K 2 +
            finSum n (fun i => if i = v then (0 : K) else if i = u then (0 : K) else sq (z i)) := by
          rw [add_zero]; exact hsp
        exact (add_left_cancel h').symm
      have hpt0 := finSum_eq_finSum_of_le (f := fun _ => (0 : K))
        (g := fun i => if i = v then (0 : K) else if i = u then (0 : K) else sq (z i))
        (fun i => by
          by_cases h1 : i = v
          · simp [h1]; exact F.le_refl 0
          · by_cases h2 : i = u
            · simp [h2]; exact F.le_refl 0
            · simp [h1, h2]; exact sq_nonneg (z i))
        (by rw [finSum_zero, hsum0])
      intro x hxu hxv
      have hx := hpt0 x
      simp only [ite_eq_right hxv, ite_eq_right hxu] at hx
      exact sq_eq_zero_iff hx.symm
    -- z u + z v = 0 from finSum n z = 0
    have hzuv : z u + z v = 0 := by
      have hsp1 := finSum_split u z
      have hsp2 := finSum_split v (fun i => if i = u then (0 : K) else z i)
      rw [hsum] at hsp1
      rw [ite_eq_right hvu] at hsp2
      have hrem0 : finSum n (fun i => if i = v then (0 : K) else if i = u then (0 : K) else z i) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun i => by
          by_cases h1 : i = v
          · simp [h1]
          · by_cases h2 : i = u
            · simp [h2]
            · simp [h1, h2, hrest_zero i h2 h1])]
        exact finSum_zero n
      rw [hrem0, add_zero] at hsp2
      rw [hsp2] at hsp1
      exact hsp1.symm
    -- Now G is literally K_{2, n-2} with parts {u, v} and complement!
    refine ⟨u, v, Ne.symm hvu, fun x y => ?_⟩
    constructor
    · intro hadj_xy
      have hxy : x ≠ y := by intro h; subst h; rw [G.loopless] at hadj_xy; exact Bool.noConfusion hadj_xy
      have hsq_xy := (hedge x y hxy).1 hadj_xy
      by_cases hx : x = u ∨ x = v
      · by_cases hy : y = u ∨ y = v
        · exfalso
          have hz0 : z x + z y = 0 := by
            rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
            · exact False.elim (hxy rfl)
            · exact hzuv
            · rw [F.add_comm]; exact hzuv
            · exact False.elim (hxy rfl)
          rw [hz0] at hsq_xy; unfold sq at hsq_xy; rw [zero_mul] at hsq_xy
          exact ne_of_gt hS2_2_pos hsq_xy.symm
        · exact Or.inl ⟨hx, fun h => hy (Or.inl h), fun h => hy (Or.inr h)⟩
      · by_cases hy : y = u ∨ y = v
        · exact Or.inr ⟨hy, fun h => hx (Or.inl h), fun h => hx (Or.inr h)⟩
        · exfalso
          have hzx : z x = 0 := hrest_zero x (fun h => hx (Or.inl h)) (fun h => hx (Or.inr h))
          have hzy : z y = 0 := hrest_zero y (fun h => hy (Or.inl h)) (fun h => hy (Or.inr h))
          rw [hzx, hzy, add_zero] at hsq_xy; unfold sq at hsq_xy; rw [zero_mul] at hsq_xy
          exact ne_of_gt hS2_2_pos hsq_xy.symm
    · intro hpart
      have hxy : x ≠ y := by
        intro h; subst h
        rcases hpart with ⟨hx, h1, h2⟩ | ⟨hx, h1, h2⟩
        · rcases hx with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
        · rcases hx with rfl | rfl
          · exact h1 rfl
          · exact h2 rfl
      cases had : G.adj x y
      · exfalso
        have hz0 := (hedge x y hxy).2 had
        rcases hpart with ⟨hx, hyu, hyv⟩ | ⟨hy, hxu, hxv⟩
        · rw [hrest_zero y hyu hyv, add_zero] at hz0
          rcases hx with rfl | rfl
          · exact hzu hz0
          · exact hzv hz0
        · rw [hrest_zero x hxu hxv, F.zero_add] at hz0
          rcases hy with rfl | rfl
          · exact hzu hz0
          · exact hzv hz0
      · rfl
  · -- Case B: z w != 0 for ALL w : Fin n! Derive contradiction with connectedness!
    exfalso
    have hnz : ∀ w : Fin n, z w ≠ 0 := fun w hw => hex0 ⟨w, hw⟩
    -- Step B1: Pigeonhole on 4 vertices y1, y2, y3, y4 != x0 gives p != q with z p = z q!
    have hex_eq : ∃ p q : Fin n, p ≠ q ∧ z p = z q := by
      let x0 : Fin n := ⟨0, by omega⟩
      let y1 : Fin n := ⟨1, by omega⟩
      let y2 : Fin n := ⟨2, by omega⟩
      let y3 : Fin n := ⟨3, by omega⟩
      let y4 : Fin n := ⟨4, by omega⟩
      have hne : ∀ (a b : Nat) (ha : a < n) (hb : b < n), a ≠ b → (⟨a, ha⟩ : Fin n) ≠ ⟨b, hb⟩ :=
        fun _ _ _ _ h he => h (congrArg Fin.val he)
      have hx01 : x0 ≠ y1 := hne 0 1 (by omega) (by omega) (by decide)
      have hx02 : x0 ≠ y2 := hne 0 2 (by omega) (by omega) (by decide)
      have hx03 : x0 ≠ y3 := hne 0 3 (by omega) (by omega) (by decide)
      have hx04 : x0 ≠ y4 := hne 0 4 (by omega) (by omega) (by decide)
      have h12 : y1 ≠ y2 := hne 1 2 (by omega) (by omega) (by decide)
      have h13 : y1 ≠ y3 := hne 1 3 (by omega) (by omega) (by decide)
      have h14 : y1 ≠ y4 := hne 1 4 (by omega) (by omega) (by decide)
      have h23 : y2 ≠ y3 := hne 2 3 (by omega) (by omega) (by decide)
      have h24 : y2 ≠ y4 := hne 2 4 (by omega) (by omega) (by decide)
      have h34 : y3 ≠ y4 := hne 3 4 (by omega) (by omega) (by decide)
      have h3 : ∀ a b c : Fin n, a ≠ b → a ≠ c → b ≠ c →
          sq (z x0 + z a) = S2 / ofNatK K 2 → sq (z x0 + z b) = S2 / ofNatK K 2 →
          sq (z x0 + z c) = S2 / ofNatK K 2 → ∃ p q : Fin n, p ≠ q ∧ z p = z q := by
        intro a b c hab hac hbc ha hb hc
        rcases sq_eq_sq_iff (hb.trans ha.symm) with hba | hba'
        · exact ⟨a, b, hab, (add_left_cancel hba).symm⟩
        · rcases sq_eq_sq_iff (hc.trans ha.symm) with hca | hca'
          · exact ⟨a, c, hac, (add_left_cancel hca).symm⟩
          · exact ⟨b, c, hbc, add_left_cancel (hba'.trans hca'.symm)⟩
      have hneg_eq : ∀ a b : Fin n, a ≠ b → z x0 + z a = 0 → z x0 + z b = 0 →
          ∃ p q : Fin n, p ≠ q ∧ z p = z q :=
        fun a b hab ha hb => ⟨a, b, hab, add_left_cancel (ha.trans hb.symm)⟩
      rcases hpair_bin x0 y1 hx01 with h1 | h1 <;>
      rcases hpair_bin x0 y2 hx02 with h2 | h2 <;>
      rcases hpair_bin x0 y3 hx03 with h3' | h3' <;>
      rcases hpair_bin x0 y4 hx04 with h4 | h4
      · exact hneg_eq y1 y2 h12 h1 h2
      · exact hneg_eq y1 y2 h12 h1 h2
      · exact hneg_eq y1 y2 h12 h1 h2
      · exact hneg_eq y1 y2 h12 h1 h2
      · exact hneg_eq y1 y3 h13 h1 h3'
      · exact hneg_eq y1 y3 h13 h1 h3'
      · exact hneg_eq y1 y4 h14 h1 h4
      · exact h3 y2 y3 y4 h23 h24 h34 h2 h3' h4
      · exact hneg_eq y2 y3 h23 h2 h3'
      · exact hneg_eq y2 y3 h23 h2 h3'
      · exact hneg_eq y2 y4 h24 h2 h4
      · exact h3 y1 y3 y4 h13 h14 h34 h1 h3' h4
      · exact hneg_eq y3 y4 h34 h3' h4
      · exact h3 y1 y2 y4 h12 h14 h24 h1 h2 h4
      · exact h3 y1 y2 y3 h12 h13 h23 h1 h2 h3'
      · exact h3 y1 y2 y3 h12 h13 h23 h1 h2 h3'
    obtain ⟨p, q, hpq, hzp_eq⟩ := hex_eq
    let v := z p
    have hv_nz : v ≠ 0 := hnz p
    -- Step B2: (2*v)^2 = S2 / 2, i.e., 8 * v^2 = S2
    have h2v_sq : sq (v + v) = S2 / ofNatK K 2 := by
      rcases hpair_bin p q hpq with h0 | h1
      · rw [← hzp_eq] at h0
        have h2v : v + v = ofNatK K 2 * v := by simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
        rw [h2v] at h0
        rcases mul_eq_zero h0 with h20 | hv0
        · exact False.elim (ne_of_gt h2_pos h20)
        · exact False.elim (hv_nz hv0)
      · rw [← hzp_eq] at h1; exact h1
    have h8v2 : ofNatK K 8 * sq v = S2 := by
      have h4v : sq (v + v) = ofNatK K 4 * sq v := by
        have h2v : v + v = ofNatK K 2 * v := by simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
        rw [h2v]; unfold sq; rw [mul4_comm (ofNatK K 2) v (ofNatK K 2) v, ← ofNatK_mul]
      rw [h4v] at h2v_sq
      have hm := congrArg (· * ofNatK K 2) h2v_sq
      rw [div_mul_cancel (ne_of_gt h2_pos), F.mul_comm (ofNatK K 4 * sq v),
          ← F.mul_assoc, ← ofNatK_mul] at hm
      exact hm
    -- Step B3: Every vertex y satisfies z y = v or z y = -v!
    have hbin_v : ∀ y : Fin n, z y = v ∨ z y = -v := by
      intro y
      by_cases hyp : y = p
      · subst hyp; exact Or.inl rfl
      · rcases hpair_bin y p hyp with h0 | h1
        · right
          have h' : z y + v + (-v) = 0 + (-v) := congrArg (· + -v) h0
          rw [F.add_assoc, F.add_neg_cancel, add_zero, F.zero_add] at h'; exact h'
        · rcases sq_eq_sq_iff (h1.trans h2v_sq.symm) with hpos | hneg
          · left
            exact add_right_cancel hpos
          · exfalso
            -- z y = -(3 * v), so sq (z y) = 9 * sq v > 8 * sq v = S2, contradicting sq (z y) <= S2!
            have hzy_eq : z y = -(ofNatK K 3 * v) := by
              have h' : z y + v + (-v) = -(v + v) + (-v) := congrArg (· + -v) hneg
              rw [F.add_assoc, F.add_neg_cancel, add_zero] at h'
              rw [h', ← neg_add]
              congr 1
              simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
            have hsq_9 : sq (z y) = ofNatK K 9 * sq v := by
              rw [hzy_eq]; unfold sq; rw [neg_mul, mul_neg, neg_neg,
                  mul4_comm (ofNatK K 3) v (ofNatK K 3) v, ← ofNatK_mul]
            have hsq_le : sq (z y) ≤ S2 := by
              have hsp := finSum_split y (fun i => sq (z i))
              change S2 = sq (z y) + finSum n (fun i => if i = y then (0 : K) else sq (z i)) at hsp
              rw [hsp]
              have hnn : 0 ≤ finSum n (fun i => if i = y then (0 : K) else sq (z i)) := by
                apply finSum_nonneg; intro i
                by_cases hi : i = y
                · simp [hi]; exact F.le_refl 0
                · simp [hi]; exact sq_nonneg _
              have h := add_le_add (F.le_refl (sq (z y))) hnn
              rw [add_zero] at h; exact h
            have hv2_pos : 0 < sq v := lt_of_le_of_ne (sq_nonneg v) (fun h => hv_nz (sq_eq_zero_iff h.symm))
            have hlt : S2 < sq (z y) := by
              rw [← h8v2, hsq_9]
              exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by decide : 8 < 9)) hv2_pos
            exact not_le_of_lt hlt hsq_le
    -- Step B4: There exists r with z r = -v
    have hex_r : ∃ r : Fin n, z r = -v := by
      by_cases h : ∃ r : Fin n, z r = -v
      · exact h
      · exfalso
        have hall_v : ∀ y : Fin n, z y = v := by
          intro y
          rcases hbin_v y with hv' | hnv'
          · exact hv'
          · exact False.elim (h ⟨y, hnv'⟩)
        rw [finSum_congr hall_v, finSum_const] at hsum
        rcases mul_eq_zero hsum with hn0 | hv0
        · exact ne_of_gt (ofNatK_pos (by omega : 0 < n)) hn0
        · exact hv_nz hv0
    obtain ⟨r, hzr⟩ := hex_r
    -- Step B5: Path from p to r crosses from v to -v along an edge!
    obtain ⟨k, path, hp0, hpk, hadj_path⟩ := hconn p r
    have hstep : ∀ m : Nat, (hm : m ≤ k) → z (path ⟨m, by omega⟩) = -v →
        ∃ i : Nat, ∃ hi : i < k, z (path ⟨i, by omega⟩) = v ∧ z (path ⟨i + 1, by omega⟩) = -v := by
      intro m
      induction m with
      | zero =>
        intro _ h0
        rw [hp0] at h0
        have h2v : v + v = 0 := by
          have h' : v + v = v + (-v) := by conv => rhs; rw [← h0]
          rw [F.add_neg_cancel] at h'; exact h'
        have h2v' : ofNatK K 2 * v = 0 := by
          have : v + v = ofNatK K 2 * v := by simp only [ofNatK, F.zero_add, right_distrib, F.one_mul]
          rw [← this]; exact h2v
        rcases mul_eq_zero h2v' with h20 | hv0
        · exact False.elim (ne_of_gt h2_pos h20)
        · exact False.elim (hv_nz hv0)
      | succ m ih =>
        intro hm hsm
        rcases hbin_v (path ⟨m, by omega⟩) with hv' | hnv'
        · exact ⟨m, by omega, hv', hsm⟩
        · exact ih (by omega) hnv'
    obtain ⟨i, hi, hzi, hzi1⟩ := hstep k (Nat.le_refl k) (by rw [hpk]; exact hzr)
    have hadj_e := hadj_path i hi
    have hne_e : path ⟨i, by omega⟩ ≠ path ⟨i + 1, by omega⟩ := by
      intro h; rw [h, G.loopless] at hadj_e; exact Bool.noConfusion hadj_e
    have hsq_e := (hedge _ _ hne_e).1 hadj_e
    rw [hzi, hzi1, F.add_neg_cancel] at hsq_e
    unfold sq at hsq_e; rw [zero_mul] at hsq_e
    exact ne_of_gt hS2_2_pos hsq_e.symm

-- Main Theorem 3: Equality Characterization for Connected Graphs on n >= 8 vertices!
-- If G is connected on n >= 8 vertices and orthogonal eigenvectors u1, u2 with lam2 <= lam1
-- attain lam2 - avgDeg(G) = (n - 6) + 8 / n, then G is isomorphic to K_{2, n-2}!
theorem crs_conj14_equality_implies_K2nMinus2 {n : Nat} (hn : 8 ≤ n) (G : SimpleGraph n)
    (hconn : IsConnected G)
    (u1 u2 : Fin n → K) (lam1 lam2 : K)
    (he1 : IsEigenvector G u1 lam1) (he2 : IsEigenvector G u2 lam2)
    (horth : dotProd u1 u2 = 0) (hlam : lam2 ≤ lam1)
    (heq : lam2 - avgDegK G = ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) :
    IsK2nMinus2 G := by
  obtain ⟨z, hS2, hsum, hcf⟩ := courant_fischer_one_perp G u1 u2 lam1 lam2 he1 he2 horth hlam
  let S2 := normSq z
  have h2_pos : (0 : K) < ofNatK K 2 := ofNatK_pos (by decide)
  have hn_pos : (0 : K) < ofNatK K n := ofNatK_pos (by omega)
  have h1 := qf_sub_avgDeg_le_via_Psi (Nat.le_trans (by decide) hn) G z hsum
  have h2 := Psi_ge_master hn z hsum hS2
  have hR_eq : ofNatK K (n - 2) * S2 - (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 =
      (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * S2 := by
    rw [← sub_mul]; congr 1
    have hn2 : ofNatK K (n - 2) = ofNatK K (n - 6) + ofNatK K 4 := by
      rw [← ofNatK_add]; congr 1; omega
    rw [hn2]; simp only [F.sub_eq_add_neg, neg_add, neg_neg]
    rw [F.add_assoc (ofNatK K (n - 6)) (ofNatK K 4),
        ← F.add_assoc (ofNatK K 4) (-(ofNatK K 4)), F.add_neg_cancel, F.zero_add]
  have hL : (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * S2 ≤
      signlessLaplacianQF G z - avgDegK G * S2 := by
    rw [← heq, sub_mul]; simp only [F.sub_eq_add_neg]; exact add_le_add_right hcf _
  have hR : ofNatK K (n - 2) * S2 - Psi z ≤
      (ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) * S2 := by
    rw [← hR_eq, F.sub_eq_add_neg (ofNatK K (n - 2) * S2), F.sub_eq_add_neg (ofNatK K (n - 2) * S2)]
    exact add_le_add (F.le_refl _) (neg_le_neg h2)
  -- Both intermediate inequalities are equalities!
  have hPsi_eq : Psi z = (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 := by
    have hsub_eq : ofNatK K (n - 2) * S2 - Psi z =
        ofNatK K (n - 2) * S2 - (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 := by
      rw [hR_eq]; exact F.le_antisymm _ _ hR (F.le_trans _ _ _ hL h1)
    have hneg_eq : -Psi z = -((ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2) := by
      rw [F.sub_eq_add_neg (ofNatK K (n - 2) * S2), F.sub_eq_add_neg (ofNatK K (n - 2) * S2)] at hsub_eq
      exact add_left_cancel hsub_eq
    have h := congrArg (fun t => -t) hneg_eq
    rw [neg_neg, neg_neg] at h; exact h
  have hqf_eq : signlessLaplacianQF G z - avgDegK G * S2 = ofNatK K (n - 2) * S2 - Psi z :=
    F.le_antisymm _ _ h1 (F.le_trans _ _ _ hR hL)
  -- Step 1: Must be in Case 1 (since Case 2 gives strict inequality!)
  have hcase1 : n = 8 ∨ ofNatK K 2 * sumPow4 z ≤ sq S2 := by
    by_cases h : n = 8 ∨ ofNatK K 2 * sumPow4 z ≤ sq S2
    · exact h
    · exfalso
      have hn9 : 9 ≤ n := by have : n ≠ 8 := fun h8 => h (Or.inl h8); omega
      have hS4 : sq S2 < ofNatK K 2 * sumPow4 z := lt_of_not_le (fun hle => h (Or.inr hle))
      have hlt := Psi_gt_case2 hn9 z hsum hS2 hS4
      rw [hPsi_eq] at hlt
      exact not_le_of_lt hlt (F.le_refl _)
  -- Step 2: Pointwise equality in universal_quartic_lb with a = S2 / 2
  have hpt_quartic : ∀ u v : Fin n, u.val < v.val →
      z u + z v = 0 ∨ sq (z u + z v) = S2 / ofNatK K 2 := by
    let a := S2 / ofNatK K 2
    have ha_pos : 0 < a := div_pos hS2 h2_pos
    have hna : ofNatK K 4 * S2 ≤ ofNatK K n * a := by
      have hmul : ofNatK K 8 * S2 ≤ ofNatK K n * S2 :=
        mul_le_mul_of_nonneg_right (ofNatK_le_ofNatK hn) (le_of_lt hS2)
      have h42 : ofNatK K 4 * ofNatK K 2 = ofNatK K 8 := by rw [← ofNatK_mul]
      unfold a; rw [← mul_div_assoc]
      apply (le_div_iff h2_pos).mpr
      rw [F.mul_assoc, F.mul_comm S2 (ofNatK K 2), ← F.mul_assoc, h42]; exact hmul
    let f : Fin n → Fin n → K := fun u v =>
      (ofNatK K 4 * S2 / (ofNatK K n * a)) * sq (z u + z v) -
      (ofNatK K 2 * S2 / (ofNatK K n * sq a)) * pow4 (z u + z v)
    let g : Fin n → Fin n → K := fun u v =>
      minK (sq (z u + z v)) (ofNatK K 2 * S2 / ofNatK K n)
    have hfg_le : ∀ u v : Fin n, u.val < v.val → f u v ≤ g u v := fun u v _ =>
      universal_quartic_lb (by omega) hS2 ha_pos hna (z u + z v)
    have hsum_f_ge : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 ≤ pairSum n f := by
      -- Exact same calculation as Psi_ge_case1
      have hne_n : ofNatK K n ≠ 0 := ne_of_gt hn_pos
      have hne_S2 : S2 ≠ 0 := ne_of_gt hS2
      have hne_2 : ofNatK K 2 ≠ 0 := ne_of_gt h2_pos
      have hc1 : ofNatK K 4 * S2 / (ofNatK K n * a) = ofNatK K 8 / ofNatK K n := by
        unfold a
        have hna_ne : ofNatK K n * (S2 / ofNatK K 2) ≠ 0 := ne_of_gt (mul_pos hn_pos ha_pos)
        suffices h : (ofNatK K 4 * S2 / (ofNatK K n * (S2 / ofNatK K 2))) * (ofNatK K n * (S2 / ofNatK K 2)) =
            (ofNatK K 8 / ofNatK K n) * (ofNatK K n * (S2 / ofNatK K 2)) by
          have h' := congrArg (· / (ofNatK K n * (S2 / ofNatK K 2))) h
          rw [mul_div_cancel hna_ne, mul_div_cancel hna_ne] at h'; exact h'
        rw [div_mul_cancel hna_ne, ← F.mul_assoc, div_mul_cancel hne_n, ← mul_div_assoc]
        have hmul2 : ofNatK K 4 * S2 * ofNatK K 2 = ofNatK K 8 * S2 := by
          rw [F.mul_assoc (ofNatK K 4), F.mul_comm S2 (ofNatK K 2), ← F.mul_assoc, ← ofNatK_mul]
        have h := congrArg (· / ofNatK K 2) hmul2
        rw [mul_div_cancel hne_2] at h; exact h
      have hc2 : ofNatK K 2 * S2 / (ofNatK K n * sq a) = ofNatK K 8 / (ofNatK K n * S2) := by
        unfold a
        have hna2_ne : ofNatK K n * sq (S2 / ofNatK K 2) ≠ 0 := ne_of_gt (mul_pos hn_pos (mul_pos ha_pos ha_pos))
        have hnS2_ne : ofNatK K n * S2 ≠ 0 := ne_of_gt (mul_pos hn_pos hS2)
        suffices h : (ofNatK K 2 * S2 / (ofNatK K n * sq (S2 / ofNatK K 2))) * (ofNatK K n * sq (S2 / ofNatK K 2)) =
            (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K n * sq (S2 / ofNatK K 2)) by
          have h' := congrArg (· / (ofNatK K n * sq (S2 / ofNatK K 2))) h
          rw [mul_div_cancel hna2_ne, mul_div_cancel hna2_ne] at h'; exact h'
        rw [div_mul_cancel hna2_ne]
        have hsqa : sq (S2 / ofNatK K 2) = sq S2 / ofNatK K 4 := by
          unfold sq; rw [div_mul_div hne_2 hne_2, ← ofNatK_mul]
        rw [hsqa, ← mul_div_assoc]
        have hmul : (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K n * sq S2) = ofNatK K 8 * S2 := by
          unfold sq; rw [← F.mul_assoc (ofNatK K n), ← F.mul_assoc _ (ofNatK K n * S2), div_mul_cancel hnS2_ne]
        rw [← mul_div_assoc, hmul]
        have hne_4 : ofNatK K 4 ≠ 0 := ne_of_gt (ofNatK_pos (by decide : 0 < 4))
        have hmul4 : ofNatK K 2 * S2 * ofNatK K 4 = ofNatK K 8 * S2 := by
          rw [F.mul_assoc (ofNatK K 2), F.mul_comm S2 (ofNatK K 4), ← F.mul_assoc, ← ofNatK_mul]
        have h := congrArg (· / ofNatK K 4) hmul4
        rw [mul_div_cancel hne_4] at h; exact h
      have hf_eq : pairSum n f = (ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2) -
          (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq S2) := by
        unfold f
        rw [pairSum_sub, pairSum_mul_left, pairSum_mul_left, hc1, hc2,
            pairSum_sq_add (Nat.le_trans (by decide) hn) z hsum, pairSum_pow4_add hn z hsum]
      rw [hf_eq]
      have hterm_le : (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * sumPow4 z + ofNatK K 3 * sq S2) ≤
          (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * (sq S2 / ofNatK K 2) + ofNatK K 3 * sq S2) := by
        apply mul_le_mul_of_nonneg_left _ (div_nonneg (ofNatK_nonneg 8) (mul_pos hn_pos hS2))
        apply add_le_add_right
        rcases hcase1 with rfl | hS4
        · simp [ofNatK, zero_mul]; exact F.le_refl 0
        · apply mul_le_mul_of_nonneg_left _ (ofNatK_nonneg (n - 8))
          exact (le_div_iff h2_pos).mpr (by rw [F.mul_comm]; exact hS4)
      have hbound_eq : (ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2) -
          (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * (sq S2 / ofNatK K 2) + ofNatK K 3 * sq S2) =
          (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 := by
        have hnS2_ne : ofNatK K n * S2 ≠ 0 := ne_of_gt (mul_pos hn_pos hS2)
        suffices hmul : ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2) -
            (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * (sq S2 / ofNatK K 2) + ofNatK K 3 * sq S2)) *
            (ofNatK K n * S2) = ((ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2) * (ofNatK K n * S2) by
          have h := congrArg (· / (ofNatK K n * S2)) hmul
          rw [mul_div_cancel hnS2_ne, mul_div_cancel hnS2_ne] at h; exact h
        rw [sub_mul]
        have hT1 : (ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2) * (ofNatK K n * S2) =
            ofNatK K (8 * (n - 2)) * sq S2 := by
          rw [F.mul_assoc (ofNatK K 8 / ofNatK K n), F.mul_comm (ofNatK K (n - 2) * S2) (ofNatK K n * S2),
              ← F.mul_assoc (ofNatK K 8 / ofNatK K n), ← F.mul_assoc (ofNatK K 8 / ofNatK K n), div_mul_cancel hne_n]
          unfold sq
          rw [F.mul_assoc (ofNatK K 8) S2, F.mul_comm S2 (ofNatK K (n - 2) * S2),
              F.mul_assoc (ofNatK K (n - 2)) S2 S2, ← F.mul_assoc (ofNatK K 8), ← ofNatK_mul]
        have hT2 : (ofNatK K 8 / (ofNatK K n * S2)) * (ofNatK K (n - 8) * (sq S2 / ofNatK K 2) + ofNatK K 3 * sq S2) *
            (ofNatK K n * S2) = ofNatK K (4 * (n - 8) + 24) * sq S2 := by
          rw [F.mul_assoc, F.mul_comm _ (ofNatK K n * S2), ← F.mul_assoc, div_mul_cancel hnS2_ne,
              F.left_distrib]
          have hA : ofNatK K 8 * (ofNatK K (n - 8) * (sq S2 / ofNatK K 2)) = ofNatK K (4 * (n - 8)) * sq S2 := by
            have h8 : ofNatK K 8 = ofNatK K 4 * ofNatK K 2 := by rw [← ofNatK_mul]
            rw [h8, F.mul_assoc (ofNatK K 4), F.mul_comm (ofNatK K 2),
                F.mul_assoc (ofNatK K (n - 8)), div_mul_cancel hne_2,
                ← F.mul_assoc (ofNatK K 4), ← ofNatK_mul]
          have hB : ofNatK K 8 * (ofNatK K 3 * sq S2) = ofNatK K 24 * sq S2 := by
            rw [← F.mul_assoc, ← ofNatK_mul]
          rw [hA, hB, ← right_distrib, ← ofNatK_add]
        have hTR : (ofNatK K 4 - ofNatK K 8 / ofNatK K n) * S2 * (ofNatK K n * S2) =
            ofNatK K (4 * n - 8) * sq S2 := by
          rw [F.mul_assoc (ofNatK K 4 - ofNatK K 8 / ofNatK K n), F.mul_comm S2 (ofNatK K n * S2),
              F.mul_assoc (ofNatK K n) S2 S2, ← F.mul_assoc _ (ofNatK K n),
              sub_mul, div_mul_cancel hne_n, ← ofNatK_mul, ← ofNatK_sub_eq (by omega : 8 ≤ 4 * n)]
          rfl
        rw [hT1, hT2, hTR, ← sub_mul, ← ofNatK_sub_eq (by omega : 4 * (n - 8) + 24 ≤ 8 * (n - 2))]
        congr 2; omega
      rw [← hbound_eq, F.sub_eq_add_neg ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2)),
          F.sub_eq_add_neg ((ofNatK K 8 / ofNatK K n) * (ofNatK K (n - 2) * S2))]
      exact add_le_add (F.le_refl _) (neg_le_neg hterm_le)
    have hsum_fg_eq : pairSum n f = pairSum n g := by
      have hle_sum : pairSum n f ≤ pairSum n g := pairSum_le_pairSum hfg_le
      have hge_sum : pairSum n g ≤ pairSum n f := by
        change Psi z ≤ pairSum n f; rw [hPsi_eq]; exact hsum_f_ge
      exact F.le_antisymm _ _ hle_sum hge_sum
    have hpt_eq := pairSum_eq_pairSum_of_le hfg_le hsum_fg_eq
    intro u v huv
    exact universal_quartic_eq_iff hn hS2 (z u + z v) (hpt_eq u v huv)
  -- Step 3: Pointwise equality in qf_sub_avgDeg_le_via_Psi relates G.adj to (z u + z v)^2 vs 2*S2/n!
  have hpt_adj : ∀ u v : Fin n, u.val < v.val →
      (if G.adj u v then sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n else (0 : K)) =
      maxK 0 (sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n) := by
    -- Extract equality of pairSums from hqf_eq
    have hstep1 : signlessLaplacianQF G z - avgDegK G * S2 =
        pairSum n (fun u v => if G.adj u v then sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n else 0) := by
      unfold signlessLaplacianQF avgDegK edgeCountK
      have hmul : (ofNatK K 2 * pairSum n (fun u v => if G.adj u v then (1 : K) else 0)) / ofNatK K n * S2 =
          pairSum n (fun u v => if G.adj u v then ofNatK K 2 * S2 / ofNatK K n else 0) := by
        have hre : (ofNatK K 2 * pairSum n (fun u v => if G.adj u v then (1 : K) else 0)) / ofNatK K n * S2 =
            (ofNatK K 2 * S2 / ofNatK K n) * pairSum n (fun u v => if G.adj u v then (1 : K) else 0) := by
          simp only [F.div_eq_mul_inv]
          rw [F.mul_comm _ S2, ← F.mul_assoc, ← F.mul_assoc,
              F.mul_comm S2 (ofNatK K 2), F.mul_assoc (ofNatK K 2 * S2),
              F.mul_comm _ (F.inv (ofNatK K n)), ← F.mul_assoc]
        rw [hre]; unfold pairSum; rw [← finSum_mul_left]
        apply finSum_congr; intro u; rw [← finSum_mul_left]
        apply finSum_congr; intro v
        by_cases hlt : u.val < v.val
        · simp only [ite_eq_left hlt]
          by_cases hadj : G.adj u v = true
          · simp only [ite_eq_left hadj, mul_one]
          · simp only [ite_eq_right hadj, mul_zero]
        · simp only [ite_eq_right hlt, mul_zero]
      rw [hmul]; unfold pairSum; rw [← finSum_sub]
      apply finSum_congr; intro u; rw [← finSum_sub]
      apply finSum_congr; intro v
      by_cases hlt : u.val < v.val
      · simp only [ite_eq_left hlt]
        by_cases hadj : G.adj u v = true
        · simp only [ite_eq_left hadj]
        · simp only [ite_eq_right hadj, sub_zero]
      · simp only [ite_eq_right hlt, sub_zero]
    have hstep3 : pairSum n (fun u v => maxK 0 (sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n)) =
        ofNatK K (n - 2) * S2 - Psi z := by
      apply add_right_cancel (c := Psi z); rw [sub_add_cancel]
      unfold Psi pairSum; rw [← finSum_add]
      have hcongr : finSum n (fun u => finSum n (fun v => if u.val < v.val then
            maxK 0 (sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n) else 0) +
          finSum n (fun v => if u.val < v.val then
            minK (sq (z u + z v)) (ofNatK K 2 * S2 / ofNatK K n) else 0)) =
          pairSum n (fun u v => sq (z u + z v)) := by
        unfold pairSum; apply finSum_congr; intro u; rw [← finSum_add]
        apply finSum_congr; intro v
        by_cases hlt : u.val < v.val
        · simp only [ite_eq_left hlt]; exact maxK_zero_add_minK _ _
        · simp only [ite_eq_right hlt, add_zero]
      rw [hcongr, pairSum_sq_add (Nat.le_trans (by decide) hn) z hsum]
    have hpair_eq : pairSum n (fun u v => if G.adj u v then sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n else (0 : K)) =
        pairSum n (fun u v => maxK 0 (sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n)) := by
      rw [← hstep1, hstep3]; exact hqf_eq
    exact pairSum_eq_pairSum_of_le (fun u v _ => by
      by_cases hadj : G.adj u v = true
      · simp only [ite_eq_left hadj]; exact maxK_ge_right _ _
      · simp only [ite_eq_right hadj]; exact maxK_ge_left _ _) hpair_eq
  -- Step 4: Combine Steps 2 and 3 to get the binary edge condition for ALL u != v!
  have hthr_lt : ofNatK K 2 * S2 / ofNatK K n < S2 / ofNatK K 2 := by
    apply (div_lt_iff hn_pos).mpr
    rw [F.mul_comm (S2 / ofNatK K 2), ← mul_div_assoc]
    apply (lt_div_iff h2_pos).mpr
    rw [F.mul_assoc (ofNatK K 2), F.mul_comm S2 (ofNatK K 2), ← F.mul_assoc, ← ofNatK_mul]
    exact mul_lt_mul_of_pos_right (ofNatK_lt_ofNatK (by omega : 4 < n)) hS2
  have hthr_pos : 0 < ofNatK K 2 * S2 / ofNatK K n := div_pos (mul_pos h2_pos hS2) hn_pos
  have hedge : ∀ u v : Fin n, u ≠ v →
      (G.adj u v = true → sq (z u + z v) = S2 / ofNatK K 2) ∧
      (G.adj u v = false → z u + z v = 0) := by
    have hord : ∀ u v : Fin n, u.val < v.val →
        (G.adj u v = true → sq (z u + z v) = S2 / ofNatK K 2) ∧
        (G.adj u v = false → z u + z v = 0) := by
      intro u v huv
      have hbin := hpt_quartic u v huv
      have hadj := hpt_adj u v huv
      constructor
      · intro htrue
        rw [ite_eq_left htrue] at hadj
        have hge : 0 ≤ sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n := by
          rw [hadj]; exact maxK_ge_left _ _
        rcases hbin with h0 | h1
        · exfalso
          rw [h0] at hge; unfold sq at hge; rw [zero_mul] at hge
          have hle0 := sub_nonneg.mp hge
          exact not_le_of_lt hthr_pos hle0
        · exact h1
      · intro hfalse
        have hnf : ¬ (G.adj u v = true) := by rw [hfalse]; exact Bool.noConfusion
        rw [ite_eq_right hnf] at hadj
        have hle : sq (z u + z v) - ofNatK K 2 * S2 / ofNatK K n ≤ 0 := by
          rw [hadj]; exact maxK_ge_right _ _
        rcases hbin with h0 | h1
        · exact h0
        · exfalso
          rw [h1] at hle
          exact not_le_of_lt (sub_pos.mpr hthr_lt) hle
    intro u v huv
    rcases Nat.lt_trichotomy u.val v.val with hlt | heq_v | hgt
    · exact hord u v hlt
    · exact False.elim (huv (Fin.ext heq_v))
    · have h := hord v u hgt
      rw [G.symm v u, F.add_comm (z v) (z u)] at h
      exact h
  exact eq_K2nMinus2_of_binary_pair_sq hn G hconn z hsum hS2 hedge

-- Main Theorem 4: Combined iff equality characterization for connected graphs on n >= 8 vertices!
theorem crs_conj14_equality_iff_K2nMinus2 {n : Nat} (hn : 8 ≤ n) (G : SimpleGraph n)
    (hconn : IsConnected G) :
    (∃ (u1 u2 : Fin n → K) (lam1 lam2 : K),
      IsEigenvector G u1 lam1 ∧ IsEigenvector G u2 lam2 ∧
      dotProd u1 u2 = 0 ∧ lam2 ≤ lam1 ∧
      lam2 - avgDegK G = ofNatK K (n - 6) + ofNatK K 8 / ofNatK K n) ↔
    IsK2nMinus2 G := by
  constructor
  · rintro ⟨u1, u2, lam1, lam2, he1, he2, horth, hlam, heq⟩
    exact crs_conj14_equality_implies_K2nMinus2 hn G hconn u1 u2 lam1 lam2 he1 he2 horth hlam heq
  · intro hK
    exact (K2nMinus2_attains (Nat.le_trans (by decide) hn) G hK).2

end MainTheorems

end CRSConj14

#print axioms CRSConj14.Psi_ge_master
#print axioms CRSConj14.crs_conj14_upper_n_ge_8
#print axioms CRSConj14.crs_conj14_upper_n7_m_ge_10
#print axioms CRSConj14.K2nMinus2_attains
#print axioms CRSConj14.crs_conj14_equality_implies_K2nMinus2
#print axioms CRSConj14.crs_conj14_equality_iff_K2nMinus2



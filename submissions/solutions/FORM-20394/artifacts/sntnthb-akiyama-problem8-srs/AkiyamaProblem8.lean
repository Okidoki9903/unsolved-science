/-
  Resolution of Problem 8 from Shigeki Akiyama (2009),
  "Finiteness and periodicity of beta expansions – number theoretical and dynamical open problems",
  Actes des rencontres du CIRM, Vol. 1, no. 1 (2009), pp. 3–9 (DOI: 10.5802/acirm.2).

  Problem 8: Prove (or disprove) that {(x, y) | 0 < 2x < y < x + 1} is a SRS region.

  We PROVE that {(x, y) ∈ ℝ² | 0 < 2x < y < x + 1} is indeed a shift radix system (SRS) region:
  for every (x, y) with 0 < 2x < y < x + 1 and every integer sequence {a_n}_{n ≥ 0} satisfying
    0 ≤ x * a_n + y * a_{n+1} + a_{n+2} < 1  (∀ n ∈ ℕ),
  there exists N ∈ ℕ such that a_n = 0 for all n ≥ N.

  Self-contained pure Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace AkiyamaProblem8

/-- Standard axioms of an Archimedean linearly ordered commutative ring. -/
class ArchOrderedRing (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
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
  le_refl : ∀ a : R, le a a
  le_trans : ∀ {a b c : R}, le a b → le b c → le a c
  le_antisymm : ∀ {a b : R}, le a b → le b a → a = b
  le_total : ∀ a b : R, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : R, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ {a b : R}, le a b → ∀ c : R, le (add c a) (add c b)
  mul_pos : ∀ {a b : R}, lt zero a → lt zero b → lt zero (mul a b)
  zero_lt_one : lt zero one
  archimedean : ∀ a : R, lt zero a → ∀ b : R, ∃ n : Nat,
    lt b (mul (Nat.rec zero (fun _ acc => add acc one) n) a)

section RingLemmas

variable {R : Type} [ArchOrderedRing R]

local notation "𝟎" => ArchOrderedRing.zero
local notation "𝟏" => ArchOrderedRing.one
local infixl:65 " +ᵣ " => ArchOrderedRing.add
local prefix:75 "−ᵣ" => ArchOrderedRing.neg
local infixl:70 " *ᵣ " => ArchOrderedRing.mul
local infix:50 " ≤ᵣ " => ArchOrderedRing.le
local infix:50 " <ᵣ " => ArchOrderedRing.lt

def ofNatR : Nat → R
  | 0 => 𝟎
  | n + 1 => ofNatR n +ᵣ 𝟏

def ofIntR : Int → R
  | Int.ofNat n => ofNatR n
  | Int.negSucc n => −ᵣ(ofNatR (n + 1))

theorem add_zero (a : R) : a +ᵣ 𝟎 = a := by
  rw [ArchOrderedRing.add_comm, ArchOrderedRing.zero_add]

theorem add_right_neg (a : R) : a +ᵣ (−ᵣa) = 𝟎 := by
  rw [ArchOrderedRing.add_comm, ArchOrderedRing.add_left_neg]

theorem mul_one (a : R) : a *ᵣ 𝟏 = a := by
  rw [ArchOrderedRing.mul_comm, ArchOrderedRing.one_mul]

theorem right_distrib (a b c : R) : (a +ᵣ b) *ᵣ c = (a *ᵣ c) +ᵣ (b *ᵣ c) := by
  rw [ArchOrderedRing.mul_comm, ArchOrderedRing.left_distrib,
      ArchOrderedRing.mul_comm c a, ArchOrderedRing.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : c +ᵣ a = c +ᵣ b) : a = b := by
  have h1 : (−ᵣc) +ᵣ (c +ᵣ a) = (−ᵣc) +ᵣ (c +ᵣ b) := congrArg (ArchOrderedRing.add (−ᵣc)) h
  rw [← ArchOrderedRing.add_assoc, ← ArchOrderedRing.add_assoc,
      ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add, ArchOrderedRing.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : a *ᵣ 𝟎 = 𝟎 := by
  have h : (a *ᵣ 𝟎) +ᵣ (a *ᵣ 𝟎) = (a *ᵣ 𝟎) +ᵣ 𝟎 := by
    rw [← ArchOrderedRing.left_distrib, ArchOrderedRing.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : 𝟎 *ᵣ a = 𝟎 := by
  rw [ArchOrderedRing.mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : R} (h : a +ᵣ b = 𝟎) : −ᵣa = b := by
  have h1 : a +ᵣ (−ᵣa) = a +ᵣ b := by rw [add_right_neg, h]
  exact add_left_cancel h1

theorem neg_neg (a : R) : −ᵣ(−ᵣa) = a :=
  neg_eq_of_add_eq_zero (ArchOrderedRing.add_left_neg a)

theorem neg_zero : −ᵣ(𝟎 : R) = 𝟎 :=
  neg_eq_of_add_eq_zero (ArchOrderedRing.zero_add 𝟎)

theorem neg_add (a b : R) : −ᵣ(a +ᵣ b) = (−ᵣa) +ᵣ (−ᵣb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ᵣ b) +ᵣ ((−ᵣa) +ᵣ (−ᵣb))
      = a +ᵣ (b +ᵣ ((−ᵣa) +ᵣ (−ᵣb))) := ArchOrderedRing.add_assoc a b _
    _ = a +ᵣ ((−ᵣa) +ᵣ (b +ᵣ (−ᵣb))) := by
        rw [← ArchOrderedRing.add_assoc b (−ᵣa) (−ᵣb), ArchOrderedRing.add_comm b (−ᵣa),
            ArchOrderedRing.add_assoc (−ᵣa) b (−ᵣb)]
    _ = (a +ᵣ (−ᵣa)) +ᵣ (b +ᵣ (−ᵣb)) := by rw [← ArchOrderedRing.add_assoc]
    _ = 𝟎 +ᵣ 𝟎 := by rw [add_right_neg, add_right_neg]
    _ = 𝟎 := ArchOrderedRing.zero_add 𝟎

theorem mul_neg (a b : R) : a *ᵣ (−ᵣb) = −ᵣ(a *ᵣ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← ArchOrderedRing.left_distrib, add_right_neg, mul_zero]

theorem neg_mul (a b : R) : (−ᵣa) *ᵣ b = −ᵣ(a *ᵣ b) := by
  rw [ArchOrderedRing.mul_comm, mul_neg, ArchOrderedRing.mul_comm]

theorem neg_mul_neg (a b : R) : (−ᵣa) *ᵣ (−ᵣb) = a *ᵣ b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem le_of_lt {a b : R} (h : a <ᵣ b) : a ≤ᵣ b :=
  ((ArchOrderedRing.lt_iff_le_not_le a b).mp h).1

theorem not_le_of_lt {a b : R} (h : a <ᵣ b) : ¬ (b ≤ᵣ a) :=
  ((ArchOrderedRing.lt_iff_le_not_le a b).mp h).2

theorem lt_irrefl (a : R) : ¬ (a <ᵣ a) :=
  fun h => not_le_of_lt h (ArchOrderedRing.le_refl a)

theorem lt_of_lt_of_le {a b c : R} (h1 : a <ᵣ b) (h2 : b ≤ᵣ c) : a <ᵣ c := by
  rw [ArchOrderedRing.lt_iff_le_not_le]
  exact ⟨ArchOrderedRing.le_trans (le_of_lt h1) h2,
         fun hca => not_le_of_lt h1 (ArchOrderedRing.le_trans h2 hca)⟩

theorem lt_of_le_of_lt {a b c : R} (h1 : a ≤ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c := by
  rw [ArchOrderedRing.lt_iff_le_not_le]
  exact ⟨ArchOrderedRing.le_trans h1 (le_of_lt h2),
         fun hca => not_le_of_lt h2 (ArchOrderedRing.le_trans hca h1)⟩

theorem lt_trans {a b c : R} (h1 : a <ᵣ b) (h2 : b <ᵣ c) : a <ᵣ c :=
  lt_of_lt_of_le h1 (le_of_lt h2)

theorem not_lt_of_le {a b : R} (h : a ≤ᵣ b) : ¬ (b <ᵣ a) :=
  fun hlt => not_le_of_lt hlt h

theorem le_of_not_lt {a b : R} (h : ¬ (b <ᵣ a)) : a ≤ᵣ b := by
  cases ArchOrderedRing.le_total a b with
  | inl h1 => exact h1
  | inr h2 =>
    by_cases h3 : a ≤ᵣ b
    · exact h3
    · exact False.elim (h ((ArchOrderedRing.lt_iff_le_not_le b a).mpr ⟨h2, h3⟩))

theorem lt_of_not_le {a b : R} (h : ¬ (b ≤ᵣ a)) : a <ᵣ b := by
  cases ArchOrderedRing.le_total a b with
  | inl h1 => exact (ArchOrderedRing.lt_iff_le_not_le a b).mpr ⟨h1, h⟩
  | inr h2 => exact False.elim (h h2)

theorem add_le_add_right {a b : R} (h : a ≤ᵣ b) (c : R) : a +ᵣ c ≤ᵣ b +ᵣ c := by
  rw [ArchOrderedRing.add_comm a c, ArchOrderedRing.add_comm b c]
  exact ArchOrderedRing.add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c ≤ᵣ b +ᵣ d :=
  ArchOrderedRing.le_trans (add_le_add_right h1 c) (ArchOrderedRing.add_le_add_left h2 b)

theorem add_lt_add_left {a b : R} (h : a <ᵣ b) (c : R) : c +ᵣ a <ᵣ c +ᵣ b := by
  rw [ArchOrderedRing.lt_iff_le_not_le]
  refine ⟨ArchOrderedRing.add_le_add_left (le_of_lt h) c, fun hcb => ?_⟩
  have hba : b ≤ᵣ a := by
    have h2 := ArchOrderedRing.add_le_add_left hcb (−ᵣc)
    rw [← ArchOrderedRing.add_assoc, ← ArchOrderedRing.add_assoc,
        ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add, ArchOrderedRing.zero_add] at h2
    exact h2
  exact not_le_of_lt h hba

theorem add_lt_add_right {a b : R} (h : a <ᵣ b) (c : R) : a +ᵣ c <ᵣ b +ᵣ c := by
  rw [ArchOrderedRing.add_comm a c, ArchOrderedRing.add_comm b c]
  exact add_lt_add_left h c

theorem add_lt_add {a b c d : R} (h1 : a <ᵣ b) (h2 : c <ᵣ d) : a +ᵣ c <ᵣ b +ᵣ d :=
  lt_trans (add_lt_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_le_of_lt {a b c d : R} (h1 : a ≤ᵣ b) (h2 : c <ᵣ d) : a +ᵣ c <ᵣ b +ᵣ d :=
  lt_of_le_of_lt (add_le_add_right h1 c) (add_lt_add_left h2 b)

theorem add_lt_add_of_lt_of_le {a b c d : R} (h1 : a <ᵣ b) (h2 : c ≤ᵣ d) : a +ᵣ c <ᵣ b +ᵣ d :=
  lt_of_lt_of_le (add_lt_add_right h1 c) (ArchOrderedRing.add_le_add_left h2 b)

theorem neg_le_neg {a b : R} (h : a ≤ᵣ b) : −ᵣb ≤ᵣ −ᵣa := by
  have h1 := ArchOrderedRing.add_le_add_left (add_le_add_right h (−ᵣb)) (−ᵣa)
  rw [add_right_neg, add_zero, ← ArchOrderedRing.add_assoc,
      ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add] at h1
  exact h1

theorem neg_lt_neg {a b : R} (h : a <ᵣ b) : −ᵣb <ᵣ −ᵣa := by
  have h1 := add_lt_add_left (add_lt_add_right h (−ᵣb)) (−ᵣa)
  rw [add_right_neg, add_zero, ← ArchOrderedRing.add_assoc,
      ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add] at h1
  exact h1

theorem sub_pos_of_lt {a b : R} (h : a <ᵣ b) : 𝟎 <ᵣ b +ᵣ (−ᵣa) := by
  have h1 := add_lt_add_right h (−ᵣa)
  rw [add_right_neg] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R} (h : a ≤ᵣ b) : 𝟎 ≤ᵣ b +ᵣ (−ᵣa) := by
  have h1 := add_le_add_right h (−ᵣa)
  rw [add_right_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : 𝟎 <ᵣ b +ᵣ (−ᵣa)) : a <ᵣ b := by
  have h1 := add_lt_add_right h a
  rw [ArchOrderedRing.zero_add, ArchOrderedRing.add_assoc,
      ArchOrderedRing.add_left_neg, add_zero] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : 𝟎 ≤ᵣ b +ᵣ (−ᵣa)) : a ≤ᵣ b := by
  have h1 := add_le_add_right h a
  rw [ArchOrderedRing.zero_add, ArchOrderedRing.add_assoc,
      ArchOrderedRing.add_left_neg, add_zero] at h1
  exact h1

theorem mul_nonneg {a b : R} (ha : 𝟎 ≤ᵣ a) (hb : 𝟎 ≤ᵣ b) : 𝟎 ≤ᵣ a *ᵣ b := by
  by_cases ha0 : 𝟎 <ᵣ a
  · by_cases hb0 : 𝟎 <ᵣ b
    · exact le_of_lt (ArchOrderedRing.mul_pos ha0 hb0)
    · have hb_eq : b = 𝟎 := ArchOrderedRing.le_antisymm (le_of_not_lt hb0) hb
      rw [hb_eq, mul_zero]; exact ArchOrderedRing.le_refl 𝟎
  · have ha_eq : a = 𝟎 := ArchOrderedRing.le_antisymm (le_of_not_lt ha0) ha
    rw [ha_eq, zero_mul]; exact ArchOrderedRing.le_refl 𝟎

theorem mul_lt_mul_of_pos_left {a b c : R} (h : a <ᵣ b) (hc : 𝟎 <ᵣ c) : c *ᵣ a <ᵣ c *ᵣ b := by
  apply lt_of_sub_pos
  have h1 := ArchOrderedRing.mul_pos hc (sub_pos_of_lt h)
  rw [ArchOrderedRing.left_distrib, mul_neg] at h1
  exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : a ≤ᵣ b) (hc : 𝟎 ≤ᵣ c) : c *ᵣ a ≤ᵣ c *ᵣ b := by
  apply le_of_sub_nonneg
  have h1 := mul_nonneg hc (sub_nonneg_of_le h)
  rw [ArchOrderedRing.left_distrib, mul_neg] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : a <ᵣ b) (hc : 𝟎 <ᵣ c) : a *ᵣ c <ᵣ b *ᵣ c := by
  rw [ArchOrderedRing.mul_comm a c, ArchOrderedRing.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : a ≤ᵣ b) (hc : 𝟎 ≤ᵣ c) : a *ᵣ c ≤ᵣ b *ᵣ c := by
  rw [ArchOrderedRing.mul_comm a c, ArchOrderedRing.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem lt_of_mul_lt_mul_left {a b c : R} (h : c *ᵣ a <ᵣ c *ᵣ b) (hc : 𝟎 <ᵣ c) : a <ᵣ b := by
  apply lt_of_not_le
  intro hba
  exact not_lt_of_le (mul_le_mul_of_nonneg_left hba (le_of_lt hc)) h

theorem le_of_mul_le_mul_left {a b c : R} (h : c *ᵣ a ≤ᵣ c *ᵣ b) (hc : 𝟎 <ᵣ c) : a ≤ᵣ b := by
  apply le_of_not_lt
  intro hba
  exact not_le_of_lt (mul_lt_mul_of_pos_left hba hc) h

-- Integer cast lemmas
theorem ofNatR_add (m n : Nat) : ofNatR (R := R) (m + n) = ofNatR m +ᵣ ofNatR n := by
  induction n with
  | zero => rw [Nat.add_zero]; exact (add_zero (ofNatR m)).symm
  | succ k ih =>
    change ofNatR (m + k) +ᵣ 𝟏 = ofNatR m +ᵣ (ofNatR k +ᵣ 𝟏)
    rw [ih, ArchOrderedRing.add_assoc]

theorem ofNatR_mul (m n : Nat) : ofNatR (R := R) (m * n) = ofNatR m *ᵣ ofNatR n := by
  induction n with
  | zero => rw [Nat.mul_zero]; exact (mul_zero (ofNatR m)).symm
  | succ k ih =>
    rw [Nat.mul_succ, ofNatR_add, ih]
    change ofNatR m *ᵣ ofNatR k +ᵣ ofNatR m = ofNatR m *ᵣ (ofNatR k +ᵣ 𝟏)
    rw [ArchOrderedRing.left_distrib, mul_one]

theorem ofNatR_pos {n : Nat} (hn : 0 < n) : 𝟎 <ᵣ ofNatR (R := R) n := by
  cases n with
  | zero => contradiction
  | succ k =>
    clear hn
    induction k with
    | zero =>
      change 𝟎 <ᵣ 𝟎 +ᵣ 𝟏
      rw [ArchOrderedRing.zero_add]
      exact ArchOrderedRing.zero_lt_one
    | succ j ih =>
      change 𝟎 <ᵣ ofNatR (j + 1) +ᵣ 𝟏
      have h := add_lt_add ih ArchOrderedRing.zero_lt_one
      rw [ArchOrderedRing.zero_add] at h
      exact h

theorem ofIntR_neg (a : Int) : ofIntR (R := R) (-a) = −ᵣ(ofIntR a) := by
  cases a with
  | ofNat n =>
    cases n with
    | zero => exact neg_zero.symm
    | succ k => rfl
  | negSucc n =>
    change ofNatR (n + 1) = −ᵣ(−ᵣ(ofNatR (n + 1)))
    exact (neg_neg _).symm

theorem ofIntR_add_one (a : Int) : ofIntR (R := R) (a + 1) = ofIntR a +ᵣ 𝟏 := by
  cases a with
  | ofNat n => rfl
  | negSucc n =>
    cases n with
    | zero =>
      change 𝟎 = −ᵣ(𝟎 +ᵣ 𝟏) +ᵣ 𝟏
      rw [ArchOrderedRing.zero_add, ArchOrderedRing.add_left_neg]
    | succ k =>
      change −ᵣ(ofNatR (k + 1)) = −ᵣ(ofNatR (k + 1) +ᵣ 𝟏) +ᵣ 𝟏
      rw [neg_add, ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero]

theorem ofIntR_sub_one (a : Int) : ofIntR (R := R) (a - 1) = ofIntR a +ᵣ (−ᵣ𝟏) := by
  have h := ofIntR_add_one (R := R) (a - 1)
  have h1 : a - 1 + 1 = a := by omega
  rw [h1] at h
  have h2 := congrArg (fun z => z +ᵣ (−ᵣ𝟏)) h
  rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h2
  exact h2.symm

theorem ofIntR_add (a b : Int) : ofIntR (R := R) (a + b) = ofIntR a +ᵣ ofIntR b := by
  cases b with
  | ofNat n =>
    induction n with
    | zero =>
      have : a + Int.ofNat 0 = a := Int.add_zero a
      rw [this]; exact (add_zero (ofIntR a)).symm
    | succ k ih =>
      have h1 : a + Int.ofNat (k + 1) = (a + Int.ofNat k) + 1 := by
        change a + ((k : Int) + 1) = a + (k : Int) + 1; omega
      rw [h1, ofIntR_add_one, ih]
      change ofIntR a +ᵣ ofNatR k +ᵣ 𝟏 = ofIntR a +ᵣ (ofNatR k +ᵣ 𝟏)
      rw [ArchOrderedRing.add_assoc]
  | negSucc n =>
    induction n with
    | zero =>
      have h1 : a + Int.negSucc 0 = a - 1 := rfl
      rw [h1, ofIntR_sub_one]
      change ofIntR a +ᵣ (−ᵣ𝟏) = ofIntR a +ᵣ (−ᵣ(𝟎 +ᵣ 𝟏))
      rw [ArchOrderedRing.zero_add]
    | succ k ih =>
      have h1 : a + Int.negSucc (k + 1) = (a + Int.negSucc k) - 1 := by
        rw [Int.negSucc_eq, Int.negSucc_eq]; omega
      rw [h1, ofIntR_sub_one, ih]
      change (ofIntR a +ᵣ −ᵣ(ofNatR (k + 1))) +ᵣ (−ᵣ𝟏) = ofIntR a +ᵣ −ᵣ(ofNatR (k + 1) +ᵣ 𝟏)
      rw [ArchOrderedRing.add_assoc, ← neg_add]

theorem ofIntR_sub (a b : Int) : ofIntR (R := R) (a - b) = ofIntR a +ᵣ (−ᵣ(ofIntR b)) := by
  have h : a - b = a + (-b) := by omega
  rw [h, ofIntR_add, ofIntR_neg]

theorem ofIntR_lt_of_lt {a b : Int} (h : a < b) : ofIntR (R := R) a <ᵣ ofIntR b := by
  have hpos : 0 < b - a := by omega
  match hba : b - a with
  | Int.ofNat n =>
    have hn : 0 < n := by
      cases n with
      | zero => rw [hba] at hpos; exact False.elim (Int.lt_irrefl 0 hpos)
      | succ k => exact Nat.zero_lt_succ k
    have h0 : 𝟎 <ᵣ ofNatR (R := R) n := ofNatR_pos hn
    have heq : ofIntR (R := R) b +ᵣ (−ᵣ(ofIntR a)) = ofNatR n := by
      rw [← ofIntR_sub, hba]; rfl
    apply lt_of_sub_pos
    rw [heq]; exact h0
  | Int.negSucc n =>
    have : (0 : Int) < Int.negSucc n := hba ▸ hpos
    omega

theorem ofIntR_le_of_le {a b : Int} (h : a ≤ b) : ofIntR (R := R) a ≤ᵣ ofIntR b := by
  by_cases heq : a = b
  · rw [heq]; exact ArchOrderedRing.le_refl _
  · exact le_of_lt (ofIntR_lt_of_lt (by omega))

theorem lt_of_ofIntR_lt {a b : Int} (h : ofIntR (R := R) a <ᵣ ofIntR b) : a < b := by
  by_cases hlt : a < b
  · exact hlt
  · exact False.elim (not_le_of_lt h (ofIntR_le_of_le (by omega)))

theorem le_of_ofIntR_le {a b : Int} (h : ofIntR (R := R) a ≤ᵣ ofIntR b) : a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · exact False.elim (not_lt_of_le h (ofIntR_lt_of_lt (by omega)))

theorem int_le_of_lt_add_one {a b : Int} (h : ofIntR (R := R) a <ᵣ ofIntR b +ᵣ 𝟏) : a ≤ b := by
  rw [← ofIntR_add_one] at h
  have := lt_of_ofIntR_lt h
  omega

theorem int_ge_of_gt_sub_one {a b : Int} (h : ofIntR (R := R) b +ᵣ (−ᵣ𝟏) <ᵣ ofIntR a) : b ≤ a := by
  rw [← ofIntR_sub_one] at h
  have := lt_of_ofIntR_lt h
  omega

theorem ofNatR_eq_arch_cast (n : Nat) :
    ofNatR (R := R) n = @Nat.rec (fun _ => R) 𝟎 (fun _ acc => acc +ᵣ 𝟏) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change ofNatR k +ᵣ 𝟏 = @Nat.rec (fun _ => R) 𝟎 (fun _ acc => acc +ᵣ 𝟏) k +ᵣ 𝟏
    rw [ih]

theorem archimedean_nat (a : R) (ha : 𝟎 <ᵣ a) (b : R) : ∃ n : Nat, b <ᵣ ofNatR n *ᵣ a := by
  obtain ⟨n, hn⟩ := ArchOrderedRing.archimedean a ha b
  exact ⟨n, by rw [ofNatR_eq_arch_cast]; exact hn⟩

end RingLemmas

/-! ## Core Proof of Akiyama (2009) Problem 8 -/

section Problem8Proof

variable {R : Type} [ArchOrderedRing R]

local notation "𝟎" => ArchOrderedRing.zero
local notation "𝟏" => ArchOrderedRing.one
local infixl:65 " +ᵣ " => ArchOrderedRing.add
local prefix:75 "−ᵣ" => ArchOrderedRing.neg
local infixl:70 " *ᵣ " => ArchOrderedRing.mul
local infix:50 " ≤ᵣ " => ArchOrderedRing.le
local infix:50 " <ᵣ " => ArchOrderedRing.lt

/-- Definition of a 2D SRS orbit for parameters (x, y) in R. -/
def IsSRSOrbit (x y : R) (a : Nat → Int) : Prop :=
  ∀ n : Nat, 𝟎 ≤ᵣ (x *ᵣ ofIntR (a n)) +ᵣ (y *ᵣ ofIntR (a (n + 1))) +ᵣ ofIntR (a (n + 2)) ∧
             (x *ᵣ ofIntR (a n)) +ᵣ (y *ᵣ ofIntR (a (n + 1))) +ᵣ ofIntR (a (n + 2)) <ᵣ 𝟏

/-- The Problem 8 parameter region: 0 < 2x < y < x + 1. -/
def InProblem8Region (x y : R) : Prop :=
  𝟎 <ᵣ (x +ᵣ x) ∧ (x +ᵣ x) <ᵣ y ∧ y <ᵣ (x +ᵣ 𝟏)

/-- Basic inequalities on x, alpha = x + 1 - y, beta = y - 2x in the Problem 8 region. -/
theorem region_x_pos {x y : R} (h : InProblem8Region x y) : 𝟎 <ᵣ x := by
  apply lt_of_not_le
  intro hx
  have h2 : x +ᵣ x ≤ᵣ 𝟎 := by
    have := add_le_add hx hx
    rw [ArchOrderedRing.zero_add] at this
    exact this
  exact not_lt_of_le h2 h.1

theorem region_alpha_pos {x y : R} (h : InProblem8Region x y) : 𝟎 <ᵣ (x +ᵣ 𝟏) +ᵣ (−ᵣy) :=
  sub_pos_of_lt h.2.2

theorem region_beta_pos {x y : R} (h : InProblem8Region x y) : 𝟎 <ᵣ y +ᵣ (−ᵣ(x +ᵣ x)) :=
  sub_pos_of_lt h.2.1

theorem region_x_add_alpha_lt_one {x y : R} (h : InProblem8Region x y) :
    x +ᵣ ((x +ᵣ 𝟏) +ᵣ (−ᵣy)) <ᵣ 𝟏 := by
  have hbeta := region_beta_pos h
  have heq : 𝟏 +ᵣ (−ᵣ(x +ᵣ ((x +ᵣ 𝟏) +ᵣ (−ᵣy)))) = y +ᵣ (−ᵣ(x +ᵣ x)) := by
    rw [neg_add, neg_add, neg_add, neg_neg]
    -- Rearrange: 1 + (-x + ((-x + -1) + y)) = y + (-x + -x)
    calc 𝟏 +ᵣ ((−ᵣx) +ᵣ (((−ᵣx) +ᵣ (−ᵣ𝟏)) +ᵣ y))
        = 𝟏 +ᵣ ((−ᵣx) +ᵣ ((−ᵣx) +ᵣ ((−ᵣ𝟏) +ᵣ y))) := by rw [ArchOrderedRing.add_assoc (−ᵣx) (−ᵣ𝟏) y]
      _ = 𝟏 +ᵣ (((−ᵣx) +ᵣ (−ᵣx)) +ᵣ ((−ᵣ𝟏) +ᵣ y)) := by rw [← ArchOrderedRing.add_assoc (−ᵣx) (−ᵣx) _]
      _ = (𝟏 +ᵣ ((−ᵣ𝟏) +ᵣ y)) +ᵣ ((−ᵣx) +ᵣ (−ᵣx)) := by
          rw [ArchOrderedRing.add_comm ((−ᵣx) +ᵣ (−ᵣx)) ((−ᵣ𝟏) +ᵣ y), ← ArchOrderedRing.add_assoc]
      _ = ((𝟏 +ᵣ (−ᵣ𝟏)) +ᵣ y) +ᵣ ((−ᵣx) +ᵣ (−ᵣx)) := by rw [← ArchOrderedRing.add_assoc 𝟏 (−ᵣ𝟏) y]
      _ = y +ᵣ ((−ᵣx) +ᵣ (−ᵣx)) := by rw [add_right_neg, ArchOrderedRing.zero_add]
      _ = y +ᵣ (−ᵣ(x +ᵣ x)) := by rw [neg_add]
  apply lt_of_sub_pos
  rw [heq]; exact hbeta

theorem region_x_lt_one {x y : R} (h : InProblem8Region x y) : x <ᵣ 𝟏 := by
  have h1 := region_x_add_alpha_lt_one h
  have ha := region_alpha_pos h
  have h2 : x <ᵣ x +ᵣ ((x +ᵣ 𝟏) +ᵣ (−ᵣy)) := by
    have := add_lt_add_left ha x
    rw [add_zero] at this
    exact this
  exact lt_trans h2 h1

theorem region_alpha_lt_one {x y : R} (h : InProblem8Region x y) : (x +ᵣ 𝟏) +ᵣ (−ᵣy) <ᵣ 𝟏 := by
  have h1 := region_x_add_alpha_lt_one h
  have hx := region_x_pos h
  have h2 : (x +ᵣ 𝟏) +ᵣ (−ᵣy) <ᵣ x +ᵣ ((x +ᵣ 𝟏) +ᵣ (−ᵣy)) := by
    have := add_lt_add_right hx ((x +ᵣ 𝟏) +ᵣ (−ᵣy))
    rw [ArchOrderedRing.zero_add] at this
    exact this
  exact lt_trans h2 h1

/-- Alternating sign sequence b_n = (-1)^n * a_n. -/
def altB (a : Nat → Int) (n : Nat) : Int :=
  if n % 2 = 0 then a n else -a n

/-- Velocity sequence w_n = b_n - b_{n+1}. -/
def velW (a : Nat → Int) (n : Nat) : Int :=
  altB a n - altB a (n + 1)

/-- Shifted orbit preserves IsSRSOrbit. -/
theorem shift_orbit {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a) (s : Nat) :
    IsSRSOrbit x y (fun n => a (n + s)) := by
  intro n
  have h := ha (n + s)
  have h1 : n + 1 + s = n + s + 1 := by omega
  have h2 : n + 2 + s = n + s + 2 := by omega
  dsimp only
  rw [h1, h2]
  exact h

/-- Shifting by 1 negates altB and velW. -/
theorem altB_shift1 (a : Nat → Int) (n : Nat) :
    altB (fun k => a (k + 1)) n = -altB a (n + 1) := by
  unfold altB
  by_cases h : n % 2 = 0
  · have h1 : (n + 1) % 2 ≠ 0 := by omega
    simp [h, h1]
  · have h1 : (n + 1) % 2 = 0 := by omega
    simp [h, h1]

theorem velW_shift1 (a : Nat → Int) (n : Nat) :
    velW (fun k => a (k + 1)) n = -velW a (n + 1) := by
  unfold velW
  rw [altB_shift1, altB_shift1]
  omega

/-- Key algebraic identity:
    w_{n+1} - (x * w_n + alpha * b_{n+1}) = - (-1)^n * eps_n,
    where eps_n = x * a_n + y * a_{n+1} + a_{n+2} ∈ [0, 1).
    We state it directly as bounds on w_{n+1} for even n and odd n. -/
theorem velW_step_even {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a) (n : Nat) (heven : n % 2 = 0) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))) +ᵣ (−ᵣ𝟏) <ᵣ ofIntR (velW a (n + 1)) ∧
    ofIntR (velW a (n + 1)) ≤ᵣ (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))) := by
  intro α
  have hodd : (n + 1) % 2 ≠ 0 := by omega
  have heven2 : (n + 2) % 2 = 0 := by omega
  have hb0 : altB a n = a n := by unfold altB; simp [heven]
  have hb1 : altB a (n + 1) = -a (n + 1) := by unfold altB; simp [hodd]
  have hb2 : altB a (n + 2) = a (n + 2) := by unfold altB; simp [heven2]
  have hw0 : velW a n = a n + a (n + 1) := by unfold velW; rw [hb0, hb1]; omega
  have hw1 : velW a (n + 1) = -(a (n + 1) + a (n + 2)) := by unfold velW; rw [hb1, hb2]; omega
  -- Compute: (x * w_n + alpha * b_{n+1}) - w_{n+1} = x * a_n + y * a_{n+1} + a_{n+2}
  have hid : ((x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1)))) +ᵣ (−ᵣ(ofIntR (velW a (n + 1))))
      = (x *ᵣ ofIntR (a n)) +ᵣ (y *ᵣ ofIntR (a (n + 1))) +ᵣ ofIntR (a (n + 2)) := by
    rw [hw0, hb1, hw1, ofIntR_add, ofIntR_neg, ofIntR_neg, ofIntR_add, neg_neg]
    -- LHS: (x*(a0+a1) + ((x+1)-y)*(-a1)) + (a1+a2)
    rw [ArchOrderedRing.left_distrib x, mul_neg, right_distrib (x +ᵣ 𝟏) (−ᵣy),
        right_distrib x 𝟏, ArchOrderedRing.one_mul, neg_mul, neg_add, neg_add, neg_neg]
    -- Now cancel x*a1 + (-x*a1) and (-a1) + a1
    let A0 : R := x *ᵣ ofIntR (a n)
    let A1 : R := ofIntR (a (n + 1))
    let A2 : R := ofIntR (a (n + 2))
    let XA1 : R := x *ᵣ A1
    let YA1 : R := y *ᵣ A1
    calc ((A0 +ᵣ XA1) +ᵣ (((−ᵣXA1) +ᵣ (−ᵣA1)) +ᵣ YA1)) +ᵣ (A1 +ᵣ A2)
        = (A0 +ᵣ (XA1 +ᵣ ((−ᵣXA1) +ᵣ ((−ᵣA1) +ᵣ YA1)))) +ᵣ (A1 +ᵣ A2) := by
            rw [ArchOrderedRing.add_assoc A0 XA1 _, ArchOrderedRing.add_assoc (−ᵣXA1) (−ᵣA1) YA1]
      _ = (A0 +ᵣ ((−ᵣA1) +ᵣ YA1)) +ᵣ (A1 +ᵣ A2) := by
            rw [← ArchOrderedRing.add_assoc XA1 (−ᵣXA1), add_right_neg, ArchOrderedRing.zero_add]
      _ = A0 +ᵣ (((−ᵣA1) +ᵣ YA1) +ᵣ (A1 +ᵣ A2)) := ArchOrderedRing.add_assoc A0 _ _
      _ = A0 +ᵣ (YA1 +ᵣ (((−ᵣA1) +ᵣ A1) +ᵣ A2)) := by
            rw [ArchOrderedRing.add_comm (−ᵣA1) YA1, ArchOrderedRing.add_assoc YA1 (−ᵣA1),
                ← ArchOrderedRing.add_assoc (−ᵣA1) A1 A2]
      _ = A0 +ᵣ (YA1 +ᵣ A2) := by rw [ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
      _ = (A0 +ᵣ YA1) +ᵣ A2 := (ArchOrderedRing.add_assoc A0 YA1 A2).symm
  obtain ⟨hge0, hlt1⟩ := ha n
  rw [← hid] at hge0 hlt1
  constructor
  · -- S - w1 < 1 => S + (-1) < w1
    have h1 := add_lt_add_right hlt1 (ofIntR (velW a (n + 1)) +ᵣ (−ᵣ𝟏))
    let S : R := (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1)))
    let W1 : R := ofIntR (velW a (n + 1))
    have hlhs : (S +ᵣ (−ᵣW1)) +ᵣ (W1 +ᵣ (−ᵣ𝟏)) = S +ᵣ (−ᵣ𝟏) := by
      rw [ArchOrderedRing.add_assoc S (−ᵣW1), ← ArchOrderedRing.add_assoc (−ᵣW1) W1 (−ᵣ𝟏),
          ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    have hrhs : 𝟏 +ᵣ (W1 +ᵣ (−ᵣ𝟏)) = W1 := by
      rw [ArchOrderedRing.add_comm W1 (−ᵣ𝟏), ← ArchOrderedRing.add_assoc, add_right_neg,
          ArchOrderedRing.zero_add]
    rw [hlhs, hrhs] at h1
    exact h1
  · exact le_of_sub_nonneg hge0

theorem velW_step_odd {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a) (n : Nat) (hodd : n % 2 ≠ 0) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))) ≤ᵣ ofIntR (velW a (n + 1)) ∧
    ofIntR (velW a (n + 1)) <ᵣ (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))) +ᵣ 𝟏 := by
  intro α
  have heven1 : (n + 1) % 2 = 0 := by omega
  have hb0 : altB a n = -a n := by unfold altB; simp [hodd]
  have hb1 : altB a (n + 1) = a (n + 1) := by unfold altB; simp [heven1]
  have hb2 : altB a (n + 2) = -a (n + 2) := by unfold altB; simp [hodd]
  have hw0 : velW a n = -(a n + a (n + 1)) := by unfold velW; rw [hb0, hb1]; omega
  have hw1 : velW a (n + 1) = a (n + 1) + a (n + 2) := by unfold velW; rw [hb1, hb2]; omega
  have hid : ofIntR (velW a (n + 1)) +ᵣ (−ᵣ((x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1)))))
      = (x *ᵣ ofIntR (a n)) +ᵣ (y *ᵣ ofIntR (a (n + 1))) +ᵣ ofIntR (a (n + 2)) := by
    rw [hw0, hb1, hw1, ofIntR_neg, ofIntR_add, ofIntR_add, mul_neg,
        ArchOrderedRing.left_distrib x, right_distrib (x +ᵣ 𝟏) (−ᵣy),
        right_distrib x 𝟏, ArchOrderedRing.one_mul, neg_mul,
        neg_add, neg_neg, neg_add, neg_add, neg_neg]
    let A0 : R := x *ᵣ ofIntR (a n)
    let A1 : R := ofIntR (a (n + 1))
    let A2 : R := ofIntR (a (n + 2))
    let XA1 : R := x *ᵣ A1
    let YA1 : R := y *ᵣ A1
    calc (A1 +ᵣ A2) +ᵣ ((A0 +ᵣ XA1) +ᵣ (((−ᵣXA1) +ᵣ (−ᵣA1)) +ᵣ YA1))
        = (A1 +ᵣ A2) +ᵣ (A0 +ᵣ (XA1 +ᵣ ((−ᵣXA1) +ᵣ ((−ᵣA1) +ᵣ YA1)))) := by
            rw [ArchOrderedRing.add_assoc A0 XA1 _, ArchOrderedRing.add_assoc (−ᵣXA1) (−ᵣA1) YA1]
      _ = (A1 +ᵣ A2) +ᵣ (A0 +ᵣ ((−ᵣA1) +ᵣ YA1)) := by
            rw [← ArchOrderedRing.add_assoc XA1 (−ᵣXA1), add_right_neg, ArchOrderedRing.zero_add]
      _ = A0 +ᵣ ((A1 +ᵣ A2) +ᵣ ((−ᵣA1) +ᵣ YA1)) := by
            rw [← ArchOrderedRing.add_assoc, ArchOrderedRing.add_comm (A1 +ᵣ A2) A0,
                ArchOrderedRing.add_assoc]
      _ = A0 +ᵣ (YA1 +ᵣ (((−ᵣA1) +ᵣ A1) +ᵣ A2)) := by
            rw [ArchOrderedRing.add_comm (A1 +ᵣ A2) ((−ᵣA1) +ᵣ YA1),
                ArchOrderedRing.add_comm (−ᵣA1) YA1, ArchOrderedRing.add_assoc YA1 (−ᵣA1),
                ← ArchOrderedRing.add_assoc (−ᵣA1) A1 A2]
      _ = A0 +ᵣ (YA1 +ᵣ A2) := by rw [ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
      _ = (A0 +ᵣ YA1) +ᵣ A2 := (ArchOrderedRing.add_assoc A0 YA1 A2).symm
  obtain ⟨hge0, hlt1⟩ := ha n
  rw [← hid] at hge0 hlt1
  constructor
  · exact le_of_sub_nonneg hge0
  · have h1 := add_lt_add_left hlt1 ((x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))))
    let S : R := (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1)))
    let W1 : R := ofIntR (velW a (n + 1))
    have hlhs : S +ᵣ (W1 +ᵣ (−ᵣS)) = W1 := by
      rw [ArchOrderedRing.add_comm W1 (−ᵣS), ← ArchOrderedRing.add_assoc, add_right_neg,
          ArchOrderedRing.zero_add]
    rw [hlhs] at h1
    exact h1

/-- Sign-monotonicity: while b_{n+1} ≥ 0 and w_n ≥ 0 (not both 0), w_{n+1} ≥ 0. -/
theorem velW_nonneg_of_pos {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat)
    (hb : 0 ≤ altB a (n + 1)) (hw : 0 ≤ velW a n) (hne : altB a (n + 1) > 0 ∨ velW a n > 0) :
    0 ≤ velW a (n + 1) := by
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hx := region_x_pos hR
  have hα := region_alpha_pos hR
  have hSpos : 𝟎 <ᵣ (x *ᵣ ofIntR (velW a n)) +ᵣ (α *ᵣ ofIntR (altB a (n + 1))) := by
    cases hne with
    | inl hbpos =>
      have h1 : 𝟎 ≤ᵣ x *ᵣ ofIntR (velW a n) := mul_nonneg (le_of_lt hx) (ofIntR_le_of_le hw)
      have h2 : 𝟎 <ᵣ α *ᵣ ofIntR (altB a (n + 1)) := ArchOrderedRing.mul_pos hα (ofIntR_lt_of_lt hbpos)
      have h3 := add_lt_add_of_le_of_lt h1 h2
      rw [ArchOrderedRing.zero_add] at h3; exact h3
    | inr hwpos =>
      have h1 : 𝟎 <ᵣ x *ᵣ ofIntR (velW a n) := ArchOrderedRing.mul_pos hx (ofIntR_lt_of_lt hwpos)
      have h2 : 𝟎 ≤ᵣ α *ᵣ ofIntR (altB a (n + 1)) := mul_nonneg (le_of_lt hα) (ofIntR_le_of_le hb)
      have h3 := add_lt_add_of_lt_of_le h1 h2
      rw [ArchOrderedRing.zero_add] at h3; exact h3
  by_cases heven : n % 2 = 0
  · have hlo := (velW_step_even ha n heven).1
    have hlt : ofIntR (R := R) 0 +ᵣ (−ᵣ𝟏) <ᵣ ofIntR (velW a (n + 1)) :=
      lt_trans (add_lt_add_right hSpos (−ᵣ𝟏)) hlo
    exact int_ge_of_gt_sub_one hlt
  · have hlo := (velW_step_odd ha n heven).1
    have hlt : ofIntR (R := R) 0 <ᵣ ofIntR (velW a (n + 1)) := lt_of_lt_of_le hSpos hlo
    have := lt_of_ofIntR_lt hlt
    omega

/-- Negative-side velocity monotonicity: if b_{n+1} < 0 and w_n ≥ 1, then w_{n+1} ≤ w_n,
    and if n is even then w_{n+1} ≤ w_n - 1. -/
theorem velW_decr_neg_even {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (heven : n % 2 = 0)
    (hb : altB a (n + 1) < 0) (hw : 1 ≤ velW a n) :
    velW a (n + 1) ≤ velW a n - 1 := by
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hhi := (velW_step_even ha n heven).2
  have hx1 := region_x_lt_one hR
  have hα := region_alpha_pos hR
  have hwpos : 𝟎 <ᵣ ofIntR (R := R) (velW a n) := ofIntR_lt_of_lt (by omega : (0 : Int) < velW a n)
  have h1 : x *ᵣ ofIntR (velW a n) <ᵣ ofIntR (velW a n) := by
    have := mul_lt_mul_of_pos_right hx1 hwpos
    rw [ArchOrderedRing.one_mul] at this; exact this
  have h2 : α *ᵣ ofIntR (altB a (n + 1)) <ᵣ 𝟎 := by
    have hbneg : ofIntR (R := R) (altB a (n + 1)) <ᵣ 𝟎 := ofIntR_lt_of_lt hb
    have := mul_lt_mul_of_pos_left hbneg hα
    rw [mul_zero] at this; exact this
  have h3 := add_lt_add h1 h2
  rw [add_zero] at h3
  have hlt := lt_of_le_of_lt hhi h3
  have := lt_of_ofIntR_lt hlt
  omega

theorem velW_decr_neg_odd {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (hodd : n % 2 ≠ 0)
    (hb : altB a (n + 1) < 0) (hw : 1 ≤ velW a n) :
    velW a (n + 1) ≤ velW a n := by
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hhi := (velW_step_odd ha n hodd).2
  have hx1 := region_x_lt_one hR
  have hα := region_alpha_pos hR
  have hwpos : 𝟎 <ᵣ ofIntR (R := R) (velW a n) := ofIntR_lt_of_lt (by omega : (0 : Int) < velW a n)
  have h1 : x *ᵣ ofIntR (velW a n) <ᵣ ofIntR (velW a n) := by
    have := mul_lt_mul_of_pos_right hx1 hwpos
    rw [ArchOrderedRing.one_mul] at this; exact this
  have h2 : α *ᵣ ofIntR (altB a (n + 1)) <ᵣ 𝟎 := by
    have hbneg : ofIntR (R := R) (altB a (n + 1)) <ᵣ 𝟎 := ofIntR_lt_of_lt hb
    have := mul_lt_mul_of_pos_left hbneg hα
    rw [mul_zero] at this; exact this
  have h3 := add_lt_add h1 h2
  rw [add_zero] at h3
  have hlt := lt_trans hhi (add_lt_add_right h3 𝟏)
  exact int_le_of_lt_add_one hlt

/-! ### Outward Comparison from a Zero-Crossing (Master Induction) -/

/-- Backward step inequality from x * w_n + alpha * b_{n+1} vs w_{n+1}:
    - If n is even: w_{n+1} ≤ x * w_n + alpha * b_{n+1}, i.e., w_{n+1} - alpha * b_{n+1} ≤ x * w_n.
    - If n is odd:  w_{n+1} < x * w_n + alpha * b_{n+1} + 1, i.e., w_{n+1} - alpha * b_{n+1} - 1 < x * w_n. -/
theorem bwd_step_even {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a) (n : Nat) (heven : n % 2 = 0) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    ofIntR (velW a (n + 1)) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (n + 1)))) ≤ᵣ x *ᵣ ofIntR (velW a n) := by
  intro α
  have h := (velW_step_even ha n heven).2
  have h1 := add_le_add_right h (−ᵣ(α *ᵣ ofIntR (altB a (n + 1))))
  rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h1
  exact h1

theorem bwd_step_odd {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a) (n : Nat) (hodd : n % 2 ≠ 0) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    ofIntR (velW a (n + 1)) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (n + 1)))) +ᵣ (−ᵣ𝟏) <ᵣ x *ᵣ ofIntR (velW a n) := by
  intro α
  have h := (velW_step_odd ha n hodd).2
  have h1 := add_lt_add_right h (−ᵣ(α *ᵣ ofIntR (altB a (n + 1))) +ᵣ (−ᵣ𝟏))
  let XW : R := x *ᵣ ofIntR (velW a n)
  let AB : R := α *ᵣ ofIntR (altB a (n + 1))
  have hrhs : (XW +ᵣ AB +ᵣ 𝟏) +ᵣ ((−ᵣAB) +ᵣ (−ᵣ𝟏)) = XW := by
    calc (XW +ᵣ AB +ᵣ 𝟏) +ᵣ ((−ᵣAB) +ᵣ (−ᵣ𝟏))
        = ((XW +ᵣ AB) +ᵣ (𝟏 +ᵣ (−ᵣ𝟏))) +ᵣ (−ᵣAB) := by
            rw [ArchOrderedRing.add_comm (−ᵣAB) (−ᵣ𝟏), ← ArchOrderedRing.add_assoc (XW +ᵣ AB +ᵣ 𝟏),
                ArchOrderedRing.add_assoc (XW +ᵣ AB) 𝟏 (−ᵣ𝟏)]
      _ = (XW +ᵣ AB) +ᵣ (−ᵣAB) := by rw [add_right_neg, add_zero]
      _ = XW := by rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero]
  rw [hrhs, ← ArchOrderedRing.add_assoc] at h1
  exact h1

/-- Key forward upper bound on v_k + α * u_{k+1} in terms of B_k. -/
theorem fwd_bound_even {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (heven : n % 2 = 0)
    (hb : altB a (n + 1) < 0) (hw : 1 ≤ velW a n) (_hw1 : 1 ≤ velW a (n + 1)) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 2))) <ᵣ ofIntR (velW a n) := by
  intro α
  have hhi := (velW_step_even ha n heven).2
  have hα := region_alpha_pos hR
  have hxa := region_x_add_alpha_lt_one hR
  have hdecr : velW a (n + 1) ≤ velW a n := by
    have := velW_decr_neg_even hR ha n heven hb hw; omega
  have hu2 : -altB a (n + 2) = -altB a (n + 1) + velW a (n + 1) := by
    unfold velW; have : n + 1 + 1 = n + 2 := (by omega); rw [this]; omega
  rw [hu2, ofIntR_add, ArchOrderedRing.left_distrib]
  have h1 : ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 1))) ≤ᵣ x *ᵣ ofIntR (velW a n) := by
    have h0 := add_le_add_right hhi (−ᵣ(α *ᵣ ofIntR (altB a (n + 1))))
    rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h0
    rw [ofIntR_neg, mul_neg]; exact h0
  have h2 : α *ᵣ ofIntR (velW a (n + 1)) ≤ᵣ α *ᵣ ofIntR (velW a n) :=
    mul_le_mul_of_nonneg_left (ofIntR_le_of_le hdecr) (le_of_lt hα)
  have h3 : (ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 1)))) +ᵣ (α *ᵣ ofIntR (velW a (n + 1)))
      ≤ᵣ (x +ᵣ α) *ᵣ ofIntR (velW a n) := by
    rw [right_distrib x α]
    exact add_le_add h1 h2
  have h4 : (x +ᵣ α) *ᵣ ofIntR (velW a n) <ᵣ ofIntR (velW a n) := by
    have := mul_lt_mul_of_pos_right hxa (ofIntR_lt_of_lt (by omega : (0 : Int) < velW a n))
    rw [ArchOrderedRing.one_mul] at this; exact this
  rw [← ArchOrderedRing.add_assoc]
  exact lt_of_le_of_lt h3 h4

theorem fwd_bound_odd {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (hodd : n % 2 ≠ 0)
    (hb : altB a (n + 1) < 0) (hw : 1 ≤ velW a n) (_hw1 : 1 ≤ velW a (n + 1)) :
    let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
    ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 2))) <ᵣ ofIntR (velW a n) +ᵣ 𝟏 := by
  intro α
  have hhi := (velW_step_odd ha n hodd).2
  have hα := region_alpha_pos hR
  have hxa := region_x_add_alpha_lt_one hR
  have hdecr : velW a (n + 1) ≤ velW a n := velW_decr_neg_odd hR ha n hodd hb hw
  have hu2 : -altB a (n + 2) = -altB a (n + 1) + velW a (n + 1) := by
    unfold velW; have : n + 1 + 1 = n + 2 := (by omega); rw [this]; omega
  rw [hu2, ofIntR_add, ArchOrderedRing.left_distrib]
  have h1 : ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 1))) <ᵣ (x *ᵣ ofIntR (velW a n)) +ᵣ 𝟏 := by
    have h0 := add_lt_add_right hhi (−ᵣ(α *ᵣ ofIntR (altB a (n + 1))))
    let XW : R := x *ᵣ ofIntR (velW a n)
    let AB : R := α *ᵣ ofIntR (altB a (n + 1))
    have hrhs : (XW +ᵣ AB +ᵣ 𝟏) +ᵣ (−ᵣAB) = XW +ᵣ 𝟏 := by
      rw [ArchOrderedRing.add_comm (XW +ᵣ AB) 𝟏, ArchOrderedRing.add_assoc 𝟏 (XW +ᵣ AB) (−ᵣAB),
          ArchOrderedRing.add_assoc XW AB (−ᵣAB), add_right_neg, add_zero, ArchOrderedRing.add_comm]
    rw [hrhs] at h0
    rw [ofIntR_neg, mul_neg]; exact h0
  have h2 : α *ᵣ ofIntR (velW a (n + 1)) ≤ᵣ α *ᵣ ofIntR (velW a n) :=
    mul_le_mul_of_nonneg_left (ofIntR_le_of_le hdecr) (le_of_lt hα)
  have h3 : (ofIntR (velW a (n + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (n + 1)))) +ᵣ (α *ᵣ ofIntR (velW a (n + 1)))
      <ᵣ ((x +ᵣ α) *ᵣ ofIntR (velW a n)) +ᵣ 𝟏 := by
    have h := add_lt_add_of_lt_of_le h1 h2
    have hr : ((x *ᵣ ofIntR (velW a n)) +ᵣ 𝟏) +ᵣ (α *ᵣ ofIntR (velW a n))
        = ((x +ᵣ α) *ᵣ ofIntR (velW a n)) +ᵣ 𝟏 := by
      rw [ArchOrderedRing.add_assoc (x *ᵣ _), ArchOrderedRing.add_comm 𝟏 (α *ᵣ _),
          ← ArchOrderedRing.add_assoc, right_distrib x α]
    rw [hr] at h; exact h
  have h4 : ((x +ᵣ α) *ᵣ ofIntR (velW a n)) +ᵣ 𝟏 <ᵣ ofIntR (velW a n) +ᵣ 𝟏 := by
    have := mul_lt_mul_of_pos_right hxa (ofIntR_lt_of_lt (by omega : (0 : Int) < velW a n))
    rw [ArchOrderedRing.one_mul] at this
    exact add_lt_add_right this 𝟏
  rw [← ArchOrderedRing.add_assoc]
  exact lt_trans h3 h4

/-- Unified bound B_k and parity bit δ(j, k) for a zero-crossing at m. -/
def boundB (a : Nat → Int) (m k : Nat) : Int :=
  if (m + k) % 2 = 0 then velW a (m + k) else velW a (m + k) + 1

def parityDelta (m j k : Nat) : Int :=
  if (m - 1 - j) % 2 = 1 ∧ (m + k + 1) % 2 = 1 then 1 else 0

/-- Base case at k = 0, j = 1: q_0 ≥ B_0, q_0 ≥ 1, p_1 ≥ u_0 (strictly if m odd or p_0 > 0). -/
theorem base_case_crossing {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (m : Nat) (hm : 1 ≤ m)
    (hbm : 0 ≤ altB a m) (hbm1 : altB a (m + 1) < 0) :
    velW a (m - 1) ≥ boundB a m 0 ∧
    velW a (m - 1) ≥ 1 ∧
    altB a (m - 1) ≥ -altB a (m + 1) ∧
    ((m % 2 ≠ 0 ∨ altB a m > 0) → altB a (m - 1) > -altB a (m + 1)) := by
  let W := velW a m
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hx := region_x_pos hR
  have hx1 := region_x_lt_one hR
  have hα := region_alpha_pos hR
  have hxa := region_x_add_alpha_lt_one hR
  have hW : W = altB a m + (-altB a (m + 1)) := by unfold W velW; omega
  have hWge1 : 1 ≤ W := by omega
  have hm1_succ : m - 1 + 1 = m := by omega
  have hp1_eq : altB a (m - 1) = altB a m + velW a (m - 1) := by
    unfold velW; rw [hm1_succ]; omega
  by_cases hm_even : m % 2 = 0
  · -- m is even, so m - 1 is odd!
    have hm1_odd : (m - 1) % 2 ≠ 0 := by omega
    have hbwd := bwd_step_odd ha (m - 1) hm1_odd
    rw [hm1_succ] at hbwd
    -- x * q_0 > W - α * p_0 - 1 ≥ W - α * (W - 1) - 1 = (1 - α) * (W - 1) ≥ x * (W - 1)
    have hp0_le : altB a m ≤ W - 1 := by omega
    have hq0_ge_W : W ≤ velW a (m - 1) := by
      have h1 : x *ᵣ ofIntR (W - 1) ≤ᵣ ofIntR W +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a m))) +ᵣ (−ᵣ𝟏) := by
        have hstep1 : α *ᵣ ofIntR (altB a m) ≤ᵣ α *ᵣ ofIntR (W - 1) :=
          mul_le_mul_of_nonneg_left (ofIntR_le_of_le hp0_le) (le_of_lt hα)
        have hstep2 : x *ᵣ ofIntR (W - 1) ≤ᵣ ofIntR (W - 1) +ᵣ (−ᵣ(α *ᵣ ofIntR (W - 1))) := by
          -- x * (W-1) + α * (W-1) = (x + α) * (W-1) ≤ 1 * (W-1)
          have hW1_nn : 𝟎 ≤ᵣ ofIntR (R := R) (W - 1) := ofIntR_le_of_le (by omega : (0 : Int) ≤ W - 1)
          have hmul := mul_le_mul_of_nonneg_right (le_of_lt hxa) hW1_nn
          rw [ArchOrderedRing.one_mul, right_distrib] at hmul
          have hsub := add_le_add_right hmul (−ᵣ(α *ᵣ ofIntR (W - 1)))
          rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at hsub
          exact hsub
        have hstep3 : ofIntR (W - 1) +ᵣ (−ᵣ(α *ᵣ ofIntR (W - 1)))
            ≤ᵣ ofIntR (W - 1) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a m))) :=
          ArchOrderedRing.add_le_add_left (neg_le_neg hstep1) _
        have hstep4 : ofIntR (W - 1) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a m)))
            = ofIntR W +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a m))) +ᵣ (−ᵣ𝟏) := by
          rw [ofIntR_sub_one, ArchOrderedRing.add_assoc, ArchOrderedRing.add_comm (−ᵣ𝟏),
              ← ArchOrderedRing.add_assoc]
        rw [← hstep4]
        exact ArchOrderedRing.le_trans hstep2 hstep3
      have hlt : x *ᵣ ofIntR (W - 1) <ᵣ x *ᵣ ofIntR (velW a (m - 1)) :=
        lt_of_le_of_lt h1 hbwd
      have hlt2 := lt_of_ofIntR_lt (lt_of_mul_lt_mul_left hlt hx)
      omega
    have hB0 : boundB a m 0 = W := by unfold boundB; simp [hm_even]; rfl
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro hor
    cases hor with
    | inl hodd => exact False.elim (hodd hm_even)
    | inr hp0pos => omega
  · -- m is odd, so m - 1 is even!
    have hm1_even : (m - 1) % 2 = 0 := by omega
    have hbwd := bwd_step_even ha (m - 1) hm1_even
    rw [hm1_succ] at hbwd
    -- x * q_0 ≥ W - α * p_0 > W - α * W = (1 - α) * W > x * W  => q_0 ≥ W + 1
    have hp0_lt : altB a m < W := by omega
    have hq0_ge_W1 : W + 1 ≤ velW a (m - 1) := by
      have hWpos : 𝟎 <ᵣ ofIntR (R := R) W := ofIntR_lt_of_lt (by omega : (0 : Int) < W)
      have h1 : x *ᵣ ofIntR W <ᵣ ofIntR W +ᵣ (−ᵣ(α *ᵣ ofIntR W)) := by
        have hmul := mul_lt_mul_of_pos_right hxa hWpos
        rw [ArchOrderedRing.one_mul, right_distrib] at hmul
        have hsub := add_lt_add_right hmul (−ᵣ(α *ᵣ ofIntR W))
        rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at hsub
        exact hsub
      have h2 : α *ᵣ ofIntR (altB a m) <ᵣ α *ᵣ ofIntR W :=
        mul_lt_mul_of_pos_left (ofIntR_lt_of_lt hp0_lt) hα
      have h3 : ofIntR W +ᵣ (−ᵣ(α *ᵣ ofIntR W)) <ᵣ ofIntR W +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a m))) :=
        add_lt_add_left (neg_lt_neg h2) _
      have hlt : x *ᵣ ofIntR W <ᵣ x *ᵣ ofIntR (velW a (m - 1)) :=
        lt_of_lt_of_le (lt_trans h1 h3) hbwd
      have hlt2 := lt_of_ofIntR_lt (lt_of_mul_lt_mul_left hlt hx)
      omega
    have hB0 : boundB a m 0 = W + 1 := by unfold boundB; simp [hm_even]; rfl
    refine ⟨by omega, by omega, by omega, ?_⟩
    intro _
    omega

/-- Monotonicity of boundB: B_{k+1} ≤ B_k, and if (m + k) is odd then B_{k+1} ≤ B_k - 1. -/
theorem boundB_step {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (m k : Nat)
    (hb : altB a (m + k + 1) < 0) (hw : 1 ≤ velW a (m + k)) :
    boundB a m (k + 1) ≤ boundB a m k ∧
    ((m + k) % 2 ≠ 0 → boundB a m (k + 1) ≤ boundB a m k - 1) := by
  unfold boundB
  have h1 : m + (k + 1) = m + k + 1 := by omega
  rw [h1]
  by_cases heven : (m + k) % 2 = 0
  · have hodd : (m + k + 1) % 2 ≠ 0 := by omega
    simp [heven, hodd]
    have hd := velW_decr_neg_even hR ha (m + k) heven hb hw
    omega
  · have heven1 : (m + k + 1) % 2 = 0 := by omega
    simp [heven, heven1]
    have hd := velW_decr_neg_odd hR ha (m + k) heven hb hw
    omega

/-- One step of the Master Induction (Subcase 2: p_j ≤ u_{k+1}, advance j -> j+1, k -> k+1). -/
theorem master_step_advance {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (m j k : Nat) (hjm : j + 1 ≤ m)
    (hbk : altB a (m + k + 1) < 0)
    (hwk : 1 ≤ velW a (m + k)) (hwk1 : 1 ≤ velW a (m + k + 1))
    (hpj_le : altB a (m - j) ≤ -altB a (m + k + 2))
    (hq_prev : velW a (m - j) ≥ boundB a m k + parityDelta m j k) :
    velW a (m - j - 1) ≥ velW a (m + k + 1) ∧
    ((m - 1 - j) % 2 = 0 → velW a (m - j - 1) ≥ velW a (m + k + 1) + 1) ∧
    velW a (m - j - 1) ≥ boundB a m (k + 1) + parityDelta m (j + 1) (k + 1) := by
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hx := region_x_pos hR
  have hx1 := region_x_lt_one hR
  have hα := region_alpha_pos hR
  -- First, v_k + α * u_{k+1} < B_k
  have hvk_bound : ofIntR (velW a (m + k + 1)) +ᵣ (α *ᵣ ofIntR (-altB a (m + k + 2)))
      <ᵣ ofIntR (R := R) (boundB a m k) := by
    unfold boundB
    by_cases heven : (m + k) % 2 = 0
    · simp [heven]
      exact fwd_bound_even hR ha (m + k) heven hbk hwk hwk1
    · simp [heven]
      rw [ofIntR_add_one]
      exact fwd_bound_odd hR ha (m + k) heven hbk hwk hwk1
  -- Therefore B_k - α * p_j > v_k (since p_j ≤ u_{k+1})
  have hB_sub_gt : ofIntR (velW a (m + k + 1)) <ᵣ
      ofIntR (R := R) (boundB a m k) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j)))) := by
    have h1 : α *ᵣ ofIntR (altB a (m - j)) ≤ᵣ α *ᵣ ofIntR (-altB a (m + k + 2)) :=
      mul_le_mul_of_nonneg_left (ofIntR_le_of_le hpj_le) (le_of_lt hα)
    have h2 := add_lt_add_right hvk_bound (−ᵣ(α *ᵣ ofIntR (-altB a (m + k + 2))))
    rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h2
    exact lt_of_lt_of_le h2 (ArchOrderedRing.add_le_add_left (neg_le_neg h1) _)
  -- Note m - j - 1 + 1 = m - j
  have hmj_succ : m - j - 1 + 1 = m - j := by omega
  have hmj_eq : m - 1 - j = m - j - 1 := by omega
  -- Helper: if x * q_j > v_k, then q_j ≥ v_k + 1
  have gt_vk_imp : ∀ (hgt : ofIntR (velW a (m + k + 1)) <ᵣ x *ᵣ ofIntR (velW a (m - j - 1))),
      velW a (m - j - 1) ≥ velW a (m + k + 1) + 1 := by
    intro hgt
    have hxv : x *ᵣ ofIntR (velW a (m + k + 1)) <ᵣ ofIntR (velW a (m + k + 1)) := by
      have := mul_lt_mul_of_pos_right hx1 (ofIntR_lt_of_lt (by omega : (0 : Int) < velW a (m + k + 1)))
      rw [ArchOrderedRing.one_mul] at this; exact this
    have hlt := lt_of_ofIntR_lt (lt_of_mul_lt_mul_left (lt_trans hxv hgt) hx)
    omega
  -- Helper: if x * q_j > v_k - 1, then q_j ≥ v_k
  have gt_vk1_imp : ∀ (hgt : ofIntR (velW a (m + k + 1)) +ᵣ (−ᵣ𝟏) <ᵣ x *ᵣ ofIntR (velW a (m - j - 1))),
      velW a (m - j - 1) ≥ velW a (m + k + 1) := by
    intro hgt
    have hxv : x *ᵣ ofIntR (velW a (m + k + 1) - 1) ≤ᵣ ofIntR (velW a (m + k + 1) - 1) := by
      have := mul_le_mul_of_nonneg_right (le_of_lt hx1)
        (ofIntR_le_of_le (by omega : (0 : Int) ≤ velW a (m + k + 1) - 1))
      rw [ArchOrderedRing.one_mul] at this; exact this
    rw [← ofIntR_sub_one] at hgt
    have hlt := lt_of_ofIntR_lt (lt_of_mul_lt_mul_left (lt_of_le_of_lt hxv hgt) hx)
    omega
  -- Split on parity of m - 1 - j
  by_cases hp1 : (m - 1 - j) % 2 = 0
  · -- m - j - 1 is EVEN
    have heven_mj : (m - j - 1) % 2 = 0 := by omega
    have hbwd := bwd_step_even ha (m - j - 1) heven_mj
    rw [hmj_succ] at hbwd
    have hq_ge_B : boundB a m k ≤ velW a (m - j) := by
      unfold parityDelta at hq_prev
      have : ¬ ((m - 1 - j) % 2 = 1 ∧ (m + k + 1) % 2 = 1) := by omega
      simp [this] at hq_prev; omega
    have hgt : ofIntR (velW a (m + k + 1)) <ᵣ x *ᵣ ofIntR (velW a (m - j - 1)) := by
      have h1 := add_le_add_right (ofIntR_le_of_le hq_ge_B) (−ᵣ(α *ᵣ ofIntR (altB a (m - j))))
      exact lt_of_lt_of_le (lt_of_lt_of_le hB_sub_gt h1) hbwd
    have hqj_ge : velW a (m - j - 1) ≥ velW a (m + k + 1) + 1 := gt_vk_imp hgt
    refine ⟨by omega, fun _ => hqj_ge, ?_⟩
    unfold boundB parityDelta
    have hmk1 : m + (k + 1) = m + k + 1 := by omega
    rw [hmk1]
    by_cases hmk_odd : (m + k + 1) % 2 = 1
    · have hnot0 : (m + k + 1) % 2 ≠ 0 := by omega
      simp [hnot0]; omega
    · have h0 : (m + k + 1) % 2 = 0 := by omega
      by_cases hd : (m - 1 - (j + 1)) % 2 = 1 ∧ (m + (k + 1) + 1) % 2 = 1
      · simp [h0, hd]; omega
      · simp [h0]; omega
  · -- m - j - 1 is ODD
    have hodd_mj : (m - j - 1) % 2 ≠ 0 := by omega
    have h1_mj : (m - 1 - j) % 2 = 1 := by omega
    have hbwd := bwd_step_odd ha (m - j - 1) hodd_mj
    rw [hmj_succ] at hbwd
    -- Notice: m - 1 - (j + 1) is EVEN (assuming j + 2 ≤ m; if j + 1 = m, m - 1 - (j + 1) = 0 is ALSO EVEN!)
    have hnext_even : (m - 1 - (j + 1)) % 2 = 0 := by omega
    have hnext_delta : parityDelta m (j + 1) (k + 1) = 0 := by
      unfold parityDelta
      have : ¬ ((m - 1 - (j + 1)) % 2 = 1 ∧ (m + (k + 1) + 1) % 2 = 1) := by omega
      simp [this]
    by_cases hmk1_odd : (m + k + 1) % 2 = 1
    · -- (ODD, ODD): parityDelta m j k = 1, so q_{j-1} ≥ B_k + 1!
      have hd1 : parityDelta m j k = 1 := by unfold parityDelta; simp [h1_mj, hmk1_odd]
      rw [hd1] at hq_prev
      have h1 : ofIntR (R := R) (boundB a m k) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j))))
          ≤ᵣ ofIntR (velW a (m - j)) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j)))) +ᵣ (−ᵣ𝟏) := by
        have hq' := ofIntR_le_of_le (R := R) hq_prev
        rw [ofIntR_add_one] at hq'
        have h2 := add_le_add_right hq' (−ᵣ(α *ᵣ ofIntR (altB a (m - j))) +ᵣ (−ᵣ𝟏))
        have hl : (ofIntR (R := R) (boundB a m k) +ᵣ 𝟏) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j))) +ᵣ (−ᵣ𝟏))
            = ofIntR (boundB a m k) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j)))) := by
          rw [ArchOrderedRing.add_comm (−ᵣ(α *ᵣ _)) (−ᵣ𝟏), ← ArchOrderedRing.add_assoc,
              ArchOrderedRing.add_assoc (ofIntR (boundB a m k)) 𝟏 (−ᵣ𝟏), add_right_neg, add_zero]
        rw [hl, ← ArchOrderedRing.add_assoc] at h2
        exact h2
      have hgt : ofIntR (velW a (m + k + 1)) <ᵣ x *ᵣ ofIntR (velW a (m - j - 1)) :=
        lt_trans (lt_of_lt_of_le hB_sub_gt h1) hbwd
      have hqj_ge : velW a (m - j - 1) ≥ velW a (m + k + 1) + 1 := gt_vk_imp hgt
      refine ⟨by omega, fun h => False.elim (hp1 h), ?_⟩
      rw [hnext_delta]; unfold boundB
      have hmk1 : m + (k + 1) = m + k + 1 := by omega
      have hnot0 : (m + k + 1) % 2 ≠ 0 := by omega
      rw [hmk1]; simp [hnot0]; omega
    · -- (ODD, EVEN): parityDelta m j k = 0, B_{k+1} = v_k, q_j ≥ v_k
      have hmk1_even : (m + k + 1) % 2 = 0 := by omega
      have hd0 : parityDelta m j k = 0 := by
        unfold parityDelta
        have : ¬ ((m - 1 - j) % 2 = 1 ∧ (m + k + 1) % 2 = 1) := by omega
        simp [this]
      rw [hd0] at hq_prev
      have h1 : ofIntR (R := R) (boundB a m k) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j)))) +ᵣ (−ᵣ𝟏)
          ≤ᵣ ofIntR (velW a (m - j)) +ᵣ (−ᵣ(α *ᵣ ofIntR (altB a (m - j)))) +ᵣ (−ᵣ𝟏) :=
        add_le_add_right (add_le_add_right (ofIntR_le_of_le (by omega)) _) _
      have hgt : ofIntR (velW a (m + k + 1)) +ᵣ (−ᵣ𝟏) <ᵣ x *ᵣ ofIntR (velW a (m - j - 1)) :=
        lt_trans (lt_of_lt_of_le (add_lt_add_right hB_sub_gt (−ᵣ𝟏)) h1) hbwd
      have hqj_ge : velW a (m - j - 1) ≥ velW a (m + k + 1) := gt_vk1_imp hgt
      refine ⟨hqj_ge, fun h => False.elim (hp1 h), ?_⟩
      rw [hnext_delta]; unfold boundB
      have hmk1 : m + (k + 1) = m + k + 1 := by omega
      rw [hmk1]; simp [hmk1_even]; omega

/-- Master Induction Theorem:
    Given a peak at i0 (b_{i0} = M > 0, w_{i0 - 1} ≤ 0) and a descent to a zero-crossing at m ≥ i0
    (b_m ≥ 0 > b_{m+1}, w_n ≥ 0 for i0 ≤ n ≤ m) and continuation on the negative side to trough m+1+K
    (v_0, ..., v_{K-1} ≥ 1), we prove M > -b_{m+1+K}. -/
theorem peak_strict_decay {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (i0 m K : Nat) (hi0 : 1 ≤ i0) (hi0m : i0 ≤ m)
    (hw_before : velW a (i0 - 1) ≤ 0)
    (hw_desc : ∀ n : Nat, i0 ≤ n → n ≤ m → 0 ≤ velW a n)
    (hbm : 0 ≤ altB a m) (hbm1 : altB a (m + 1) < 0)
    (hv_pos : ∀ k : Nat, k < K → 1 ≤ velW a (m + 1 + k)) :
    -altB a (m + 1 + K) < altB a i0 := by
  -- Helper: b is non-increasing on [i0, m], so for any t with i0 ≤ t ≤ m, b_t ≤ b_{i0}.
  have hb_le_peak : ∀ t : Nat, i0 ≤ t → t ≤ m → altB a t ≤ altB a i0 := by
    intro t h1 h2
    have hdiff : ∀ d : Nat, i0 + d ≤ m → altB a (i0 + d) ≤ altB a i0 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hd
        have hw := hw_desc (i0 + d) (by omega) (by omega)
        have hprev := ih (by omega)
        have hstep : altB a (i0 + d + 1) ≤ altB a (i0 + d) := by unfold velW at hw; omega
        have heq : i0 + (d + 1) = i0 + d + 1 := by omega
        rw [heq]; omega
    have := hdiff (t - i0) (by omega)
    have heq : i0 + (t - i0) = t := by omega
    rw [heq] at this; exact this
  -- Helper: on the negative side, b_{m + 1 + k} < 0 for all k ≤ K.
  have hb_neg : ∀ k : Nat, k ≤ K → altB a (m + 1 + k) < 0 := by
    intro k
    induction k with
    | zero => intro _; exact hbm1
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hvk := hv_pos k (by omega)
      unfold velW at hvk
      have : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
      rw [this]; omega
  -- Helper: if w_{m - 1 - r} ≥ 1 for all r < j, then m - j ≥ i0 (since w_{i0 - 1} ≤ 0)!
  have index_ge_i0 : ∀ j : Nat, (∀ r : Nat, r < j → 1 ≤ velW a (m - 1 - r)) → i0 + j ≤ m := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hq
      have hprev := ih (fun r hr => hq r (by omega))
      by_cases heq : i0 + j = m
      · have hqj := hq j (by omega)
        have hidx : m - 1 - j = i0 - 1 := by omega
        rw [hidx] at hqj
        omega
      · omega
  -- Base case at k = 0
  have hbase := base_case_crossing hR ha m (by omega) hbm hbm1
  obtain ⟨hq0_B, hq0_pos, hp1_ge, hp1_gt⟩ := hbase
  -- Case K = 0
  cases K with
  | zero =>
    have hm1_ge_i0 : i0 + 1 ≤ m := index_ge_i0 1 (fun r hr => by
      have : r = 0 := by omega
      rw [this]; exact hq0_pos)
    by_cases hgt : -altB a (m + 1) < altB a (m - 1)
    · have hle := hb_le_peak (m - 1) (by omega) (by omega)
      simp only [Nat.add_zero]; omega
    · -- Equality: altB a (m - 1) = -altB a (m + 1), which forces m even and altB a m = 0!
      have hm_even : m % 2 = 0 := by
        by_cases he : m % 2 = 0
        · exact he
        · have := hp1_gt (Or.inl he); omega
      have hbm0 : altB a m = 0 := by
        by_cases hpos : altB a m > 0
        · have := hp1_gt (Or.inr hpos); omega
        · omega
      -- Now m - 2 is EVEN, q_0 = W = -altB a (m + 1) ≥ 1, p_1 = q_0
      let W := -altB a (m + 1)
      have hW_pos : 1 ≤ W := by omega
      have hq0_eq : velW a (m - 1) = W := by
        have hp1_eq : altB a (m - 1) = altB a m + velW a (m - 1) := by
          unfold velW; have : m - 1 + 1 = m := (by omega); rw [this]; omega
        omega
      have hp1_eq_W : altB a (m - 1) = W := by omega
      -- Since m - 1 ≥ i0 ≥ 1, we have m ≥ 2! Wait: can m = 1? No, m is even and m ≥ i0 ≥ 1 => m ≥ 2!
      have hm_ge2 : 2 ≤ m := by omega
      have hm2_even : (m - 2) % 2 = 0 := by omega
      have hbwd2 := bwd_step_even ha (m - 2) hm2_even
      have hm2_succ : m - 2 + 1 = m - 1 := by omega
      rw [hm2_succ, hq0_eq, hp1_eq_W] at hbwd2
      -- x * q_1 ≥ W - α * W = (1 - α) * W > x * W => q_1 ≥ W + 1 ≥ 2 ≥ 1!
      let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
      have hq1_pos : 1 ≤ velW a (m - 2) := by
        have hxa := region_x_add_alpha_lt_one hR
        have hx := region_x_pos hR
        have hWposR : 𝟎 <ᵣ ofIntR (R := R) W := ofIntR_lt_of_lt (by omega : (0 : Int) < W)
        have hmul := mul_lt_mul_of_pos_right hxa hWposR
        rw [ArchOrderedRing.one_mul, right_distrib] at hmul
        have hsub := add_lt_add_right hmul (−ᵣ(α *ᵣ ofIntR W))
        rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero] at hsub
        have hlt := lt_of_lt_of_le hsub hbwd2
        have hlt2 := lt_of_ofIntR_lt (lt_of_mul_lt_mul_left hlt hx)
        omega
      have hm2_ge_i0 : i0 + 2 ≤ m := index_ge_i0 2 (fun r hr => by
        by_cases hr0 : r = 0
        · rw [hr0]; exact hq0_pos
        · have hr1 : r = 1 := by omega
          rw [hr1]; exact hq1_pos)
      have hp2_gt : W < altB a (m - 2) := by
        have : velW a (m - 2) = altB a (m - 2) - altB a (m - 1) := by
          unfold velW; rw [hm2_succ]
        omega
      have hle := hb_le_peak (m - 2) (by omega) (by omega)
      simp only [Nat.add_zero]; omega
  | succ K' =>
    -- Induction on k ≤ K' + 1:
    -- ∃ j ≥ 1, (∀ r < j, 1 ≤ w_{m-1-r}) ∧ (k ≥ 1 → p_j > u_k) ∧ (p_j ≥ u_k) ∧ (q_{j-1} ≥ B_k + δ(j, k))
    have h_ind : ∀ k : Nat, k ≤ K' + 1 →
        ∃ j : Nat, 1 ≤ j ∧
          (∀ r : Nat, r < j → 1 ≤ velW a (m - 1 - r)) ∧
          (altB a (m - j) ≥ -altB a (m + 1 + k)) ∧
          (1 ≤ k → altB a (m - j) > -altB a (m + 1 + k)) ∧
          (velW a (m - j) ≥ boundB a m k + parityDelta m j k) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨1, Nat.le_refl 1, ?_, hp1_ge, fun h => by omega, ?_⟩
        · intro r hr; have : r = 0 := (by omega); rw [this]; exact hq0_pos
        · have hd : parityDelta m 1 0 = 0 := by
            unfold parityDelta
            by_cases hm_even : m % 2 = 0
            · have : (m - 1 - 1) % 2 ≠ 1 := by omega
              simp [this]
            · have : (m + 0 + 1) % 2 ≠ 1 := by omega
              simp [this]
          rw [hd]; omega
      | succ k ih =>
        intro hk
        obtain ⟨j, hj1, hq_all, hpj_ge, hpj_gt, hq_B⟩ := ih (by omega)
        have hjm : i0 + j ≤ m := index_ge_i0 j hq_all
        have hbk : altB a (m + k + 1) < 0 := by
          have : m + k + 1 = m + 1 + k := by omega
          rw [this]; exact hb_neg k (by omega)
        have hwk : 1 ≤ velW a (m + k) := by
          cases k with
          | zero => simp only [Nat.add_zero]; unfold velW; omega
          | succ k'' =>
            have : m + (k'' + 1) = m + 1 + k'' := by omega
            rw [this]; exact hv_pos k'' (by omega)
        have hwk1 : 1 ≤ velW a (m + k + 1) := by
          have : m + k + 1 = m + 1 + k := by omega
          rw [this]; exact hv_pos k (by omega)
        by_cases hskip : altB a (m - j) > -altB a (m + 1 + (k + 1))
        · -- Subcase 1: keep j, advance k -> k + 1
          refine ⟨j, hj1, hq_all, by omega, fun _ => hskip, ?_⟩
          have ⟨hB_le, hB_odd⟩ := boundB_step hR ha m k hbk hwk
          by_cases hd_next : parityDelta m j (k + 1) = 1
          · -- If δ(j, k + 1) = 1, then (m + k + 2) is odd, so (m + k) is odd!
            have hmk_odd : (m + k) % 2 ≠ 0 := by
              unfold parityDelta at hd_next
              by_cases hcond : (m - 1 - j) % 2 = 1 ∧ (m + (k + 1) + 1) % 2 = 1
              · omega
              · simp [hcond] at hd_next
            have hB_strict := hB_odd hmk_odd
            have hd_nn : 0 ≤ parityDelta m j k := by unfold parityDelta; split <;> omega
            omega
          · have hd0 : parityDelta m j (k + 1) = 0 := by
              unfold parityDelta at hd_next ⊢; split at hd_next <;> simp_all
            have hd_nn : 0 ≤ parityDelta m j k := by unfold parityDelta; split <;> omega
            omega
        · -- Subcase 2: p_j ≤ u_{k+1}, advance j -> j + 1, k -> k + 1
          have hpj_le : altB a (m - j) ≤ -altB a (m + k + 2) := by
            have : m + k + 2 = m + 1 + (k + 1) := by omega
            rw [this]; omega
          have ⟨hqj_ge, hqj_even, hqj_B⟩ :=
            master_step_advance hR ha m j k (by omega) hbk hwk hwk1 hpj_le hq_B
          have hqj_pos : 1 ≤ velW a (m - j - 1) := by omega
          have hq_all' : ∀ r : Nat, r < j + 1 → 1 ≤ velW a (m - 1 - r) := by
            intro r hr
            by_cases hrj : r < j
            · exact hq_all r hrj
            · have hr_eq : r = j := by omega
              rw [hr_eq]; have : m - 1 - j = m - j - 1 := by omega
              rw [this]; exact hqj_pos
          have hpj1_eq : altB a (m - (j + 1)) = altB a (m - j) + velW a (m - j - 1) := by
            unfold velW
            have h1 : m - (j + 1) = m - j - 1 := by omega
            have h2 : m - j - 1 + 1 = m - j := by omega
            rw [h1, h2]; omega
          have huk1_eq : -altB a (m + 1 + (k + 1)) = -altB a (m + 1 + k) + velW a (m + k + 1) := by
            unfold velW
            have h1 : m + 1 + (k + 1) = m + k + 1 + 1 := by omega
            have h2 : m + 1 + k = m + k + 1 := by omega
            rw [h1, h2]; omega
          -- Strict inequality p_{j+1} > u_{k+1}:
          have hpj1_gt : altB a (m - (j + 1)) > -altB a (m + 1 + (k + 1)) := by
            by_cases hk0 : 1 ≤ k
            · have := hpj_gt hk0; omega
            · have hk_eq : k = 0 := by omega
              subst hk_eq
              simp only [Nat.add_zero] at huk1_eq hqj_ge ⊢
              by_cases hp_strict : altB a (m - j) > -altB a (m + 1)
              · omega
              · have hj_eq1 : j = 1 := by
                  by_cases hj2 : 2 ≤ j
                  · have h1 := hq_all 1 (by omega)
                    have hp2 : altB a (m - 2) ≥ altB a (m - 1) + 1 := by
                      unfold velW at h1
                      have he1 : m - 1 - 1 = m - 2 := by omega
                      have he2 : m - 2 + 1 = m - 1 := by omega
                      rw [he1, he2] at h1; omega
                    have hpj_ge_p2 : ∀ t : Nat, 2 ≤ t → t ≤ j → altB a (m - t) ≥ altB a (m - 2) := by
                      intro t ht1 ht2
                      induction t with
                      | zero => omega
                      | succ t iht =>
                        by_cases ht_eq : t = 1
                        · subst ht_eq; exact Int.le_refl _
                        · have hprev := iht (by omega) (by omega)
                          have hqt := hq_all t (by omega)
                          unfold velW at hqt
                          have he1 : m - 1 - t = m - (t + 1) := by omega
                          have he2 : m - (t + 1) + 1 = m - t := by omega
                          rw [he1, he2] at hqt; omega
                    have := hpj_ge_p2 j hj2 (Nat.le_refl j)
                    omega
                  · omega
                subst hj_eq1
                have hm_even : m % 2 = 0 := by
                  by_cases he : m % 2 = 0
                  · exact he
                  · have := hp1_gt (Or.inl he); omega
                have h_ev : (m - 1 - 1) % 2 = 0 := by omega
                have hq_strict := hqj_even h_ev
                simp only [Nat.add_zero] at hq_strict
                omega
          refine ⟨j + 1, by omega, hq_all', by omega, fun _ => hpj1_gt, ?_⟩
          have : m - (j + 1) = m - j - 1 := by omega
          rw [this]; exact hqj_B
    obtain ⟨j, _, hq_all, _, hpj_gt, _⟩ := h_ind (K' + 1) (Nat.le_refl _)
    have hjm : i0 + j ≤ m := index_ge_i0 j hq_all
    have hle := hb_le_peak (m - j) (by omega) (by omega)
    have hgt := hpj_gt (by omega)
    omega

/-! ### Part A & C: Reaching a Turning Point and Well-Founded Descent to (0, 0) -/

/-- If a_N = 0 and a_{N+1} = 0, then a_n = 0 for all n ≥ N. -/
theorem orbit_stays_zero {x y : R} {a : Nat → Int} (ha : IsSRSOrbit x y a)
    (N : Nat) (h0 : a N = 0) (h1 : a (N + 1) = 0) :
    ∀ k : Nat, a (N + k) = 0 := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | k' + 2 =>
      have hk0 : a (N + k') = 0 := ih k' (by omega)
      have hk1 : a (N + k' + 1) = 0 := ih (k' + 1) (by omega)
      have ⟨hge, hlt⟩ := ha (N + k')
      have heq1 : N + k' + 1 = N + (k' + 1) := by omega
      have heq2 : N + k' + 2 = N + (k' + 2) := by omega
      rw [hk0, hk1] at hge hlt
      change 𝟎 ≤ᵣ (x *ᵣ 𝟎) +ᵣ (y *ᵣ 𝟎) +ᵣ ofIntR (a (N + k' + 2)) at hge
      change (x *ᵣ 𝟎) +ᵣ (y *ᵣ 𝟎) +ᵣ ofIntR (a (N + k' + 2)) <ᵣ 𝟏 at hlt
      rw [mul_zero, mul_zero, ArchOrderedRing.zero_add, ArchOrderedRing.zero_add] at hge hlt
      have hgeZ : 0 ≤ a (N + k' + 2) := le_of_ofIntR_le (a := 0) hge
      have hltZ : a (N + k' + 2) < 1 := by
        apply lt_of_ofIntR_lt (R := R)
        change ofIntR (a (N + k' + 2)) <ᵣ 𝟎 +ᵣ 𝟏
        rw [ArchOrderedRing.zero_add]; exact hlt
      rw [← heq2]; omega

/-- From a positive state with w_n ≥ 0, either the orbit hits (0, 0) or reaches a zero-crossing
    m ≥ n with b_m ≥ 0 > b_{m+1} and w_t ≥ 0 for all t ∈ [n, m]. -/
theorem descent_hits_zero_or_crosses {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (hb : 0 ≤ altB a n) (hw : 0 ≤ velW a n) :
    (∃ N : Nat, a N = 0 ∧ a (N + 1) = 0) ∨
    (∃ m : Nat, n ≤ m ∧ (∀ t : Nat, n ≤ t → t ≤ m → 0 ≤ velW a t) ∧
      0 ≤ altB a m ∧ altB a (m + 1) < 0) := by
  -- Induction on b_n (natural number)
  have hgen : ∀ B : Nat, ∀ n : Nat,
      0 ≤ altB a n → altB a n ≤ B → 0 ≤ velW a n →
      (∃ N : Nat, a N = 0 ∧ a (N + 1) = 0) ∨
      (∃ m : Nat, n ≤ m ∧ (∀ t : Nat, n ≤ t → t ≤ m → 0 ≤ velW a t) ∧
        0 ≤ altB a m ∧ altB a (m + 1) < 0) := by
    intro B
    induction B using Nat.strongRecOn with
    | ind B ih =>
      intro n hbn hbn_le hwn
      by_cases hbm1 : altB a (n + 1) < 0
      · exact Or.inr ⟨n, Nat.le_refl n, fun t ht1 ht2 => by
          have : t = n := by omega
          rw [this]; exact hwn, hbn, hbm1⟩
      · -- b_{n+1} ≥ 0
        have hbn1 : 0 ≤ altB a (n + 1) := by omega
        by_cases hzero : altB a (n + 1) = 0 ∧ velW a n = 0
        · -- b_n = 0 and b_{n+1} = 0 => a_n = 0 and a_{n+1} = 0!
          have ha0 : a n = 0 := by unfold velW altB at *; split at hzero <;> split at hzero <;> omega
          have ha1 : a (n + 1) = 0 := by unfold altB at hzero; split at hzero <;> omega
          exact Or.inl ⟨n, ha0, ha1⟩
        · have hne : altB a (n + 1) > 0 ∨ velW a n > 0 := by omega
          have hwn1 : 0 ≤ velW a (n + 1) := velW_nonneg_of_pos hR ha n hbn1 hwn hne
          by_cases hdrop : 1 ≤ velW a n
          · -- b_{n+1} = b_n - w_n < b_n ≤ B!
            have hlt : (altB a (n + 1)).toNat < B := by unfold velW at hdrop; omega
            have hrec := ih (altB a (n + 1)).toNat hlt (n + 1) hbn1 (by omega) hwn1
            cases hrec with
            | inl hz => exact Or.inl hz
            | inr hcross =>
              obtain ⟨m, hnm, hwall, hbm, hbm1'⟩ := hcross
              exact Or.inr ⟨m, by omega, fun t ht1 ht2 => by
                by_cases htn : t = n
                · rw [htn]; exact hwn
                · exact hwall t (by omega) ht2, hbm, hbm1'⟩
          · -- w_n = 0, so b_{n+1} = b_n > 0!
            have hwn0 : velW a n = 0 := by omega
            have hbn1_pos : 0 < altB a (n + 1) := by omega
            by_cases hodd : n % 2 ≠ 0
            · -- On an odd step with w_n = 0 and b_{n+1} > 0: w_{n+1} ≥ α * b_{n+1} > 0 => w_{n+1} ≥ 1!
              have hlo := (velW_step_odd ha n hodd).1
              rw [hwn0] at hlo
              change (x *ᵣ 𝟎) +ᵣ (((x +ᵣ 𝟏) +ᵣ (−ᵣy)) *ᵣ ofIntR (altB a (n + 1))) ≤ᵣ ofIntR (velW a (n + 1)) at hlo
              rw [mul_zero, ArchOrderedRing.zero_add] at hlo
              have hpos := ArchOrderedRing.mul_pos (region_alpha_pos hR) (ofIntR_lt_of_lt hbn1_pos)
              have hwn1_pos : 1 ≤ velW a (n + 1) := by
                have hlt : ofIntR (R := R) 0 <ᵣ ofIntR (velW a (n + 1)) := lt_of_lt_of_le hpos hlo
                have := lt_of_ofIntR_lt hlt; omega
              -- Now check b_{n+2}: either < 0 (cross at n+1!) or ≥ 0 and < b_{n+1} ≤ B!
              by_cases hbn2 : altB a (n + 2) < 0
              · exact Or.inr ⟨n + 1, by omega, fun t ht1 ht2 => by
                  by_cases htn : t = n
                  · rw [htn]; exact hwn
                  · have : t = n + 1 := (by omega); rw [this]; omega, hbn1, hbn2⟩
              · have hbn2_nn : 0 ≤ altB a (n + 2) := by omega
                have hwn2 : 0 ≤ velW a (n + 2) :=
                  velW_nonneg_of_pos hR ha (n + 1) hbn2_nn hwn1 (Or.inr (by omega))
                have hlt : (altB a (n + 2)).toNat < B := by
                  unfold velW at hwn0 hwn1_pos
                  have : n + 1 + 1 = n + 2 := by omega
                  rw [this] at hwn1_pos; omega
                have hrec := ih (altB a (n + 2)).toNat hlt (n + 2) hbn2_nn (by omega) hwn2
                cases hrec with
                | inl hz => exact Or.inl hz
                | inr hcross =>
                  obtain ⟨m, hnm, hwall, hbm, hbm1'⟩ := hcross
                  exact Or.inr ⟨m, by omega, fun t ht1 ht2 => by
                    by_cases htn : t = n
                    · rw [htn]; exact hwn
                    · by_cases htn1 : t = n + 1
                      · rw [htn1]; omega
                      · exact hwall t (by omega) ht2, hbm, hbm1'⟩
            · -- n is even, so n + 1 is odd!
              -- If w_{n+1} ≥ 1, we drop at n+2; if w_{n+1} = 0, then n+1 is odd so w_{n+2} ≥ 1!
              have hodd1 : (n + 1) % 2 ≠ 0 := by omega
              by_cases hwn1_pos : 1 ≤ velW a (n + 1)
              · by_cases hbn2 : altB a (n + 2) < 0
                · exact Or.inr ⟨n + 1, by omega, fun t ht1 ht2 => by
                    by_cases htn : t = n
                    · rw [htn]; exact hwn
                    · have : t = n + 1 := (by omega); rw [this]; omega, hbn1, hbn2⟩
                · have hbn2_nn : 0 ≤ altB a (n + 2) := by omega
                  have hwn2 : 0 ≤ velW a (n + 2) :=
                    velW_nonneg_of_pos hR ha (n + 1) hbn2_nn hwn1 (Or.inr (by omega))
                  have hlt : (altB a (n + 2)).toNat < B := by
                    unfold velW at hwn0 hwn1_pos
                    have : n + 1 + 1 = n + 2 := by omega
                    rw [this] at hwn1_pos; omega
                  have hrec := ih (altB a (n + 2)).toNat hlt (n + 2) hbn2_nn (by omega) hwn2
                  cases hrec with
                  | inl hz => exact Or.inl hz
                  | inr hcross =>
                    obtain ⟨m, hnm, hwall, hbm, hbm1'⟩ := hcross
                    exact Or.inr ⟨m, by omega, fun t ht1 ht2 => by
                      by_cases htn : t = n
                      · rw [htn]; exact hwn
                      · by_cases htn1 : t = n + 1
                        · rw [htn1]; omega
                        · exact hwall t (by omega) ht2, hbm, hbm1'⟩
              · -- w_{n+1} = 0, so b_{n+2} = b_{n+1} > 0, and n + 1 is odd => w_{n+2} ≥ 1!
                have hwn1_0 : velW a (n + 1) = 0 := by omega
                have hbn2_pos : 0 < altB a (n + 2) := by
                  unfold velW at hwn1_0
                  have : n + 1 + 1 = n + 2 := by omega
                  rw [this] at hwn1_0; omega
                have hlo := (velW_step_odd ha (n + 1) hodd1).1
                rw [hwn1_0] at hlo
                change (x *ᵣ 𝟎) +ᵣ (((x +ᵣ 𝟏) +ᵣ (−ᵣy)) *ᵣ ofIntR (altB a (n + 2))) ≤ᵣ ofIntR (velW a (n + 2)) at hlo
                rw [mul_zero, ArchOrderedRing.zero_add] at hlo
                have hpos := ArchOrderedRing.mul_pos (region_alpha_pos hR) (ofIntR_lt_of_lt hbn2_pos)
                have hwn2_pos : 1 ≤ velW a (n + 2) := by
                  have hlt : ofIntR (R := R) 0 <ᵣ ofIntR (velW a (n + 2)) := lt_of_lt_of_le hpos hlo
                  have := lt_of_ofIntR_lt hlt; omega
                by_cases hbn3 : altB a (n + 3) < 0
                · exact Or.inr ⟨n + 2, by omega, fun t ht1 ht2 => by
                    by_cases htn : t = n
                    · rw [htn]; exact hwn
                    · by_cases htn1 : t = n + 1
                      · rw [htn1]; omega
                      · have : t = n + 2 := (by omega); rw [this]; omega, by omega, hbn3⟩
                · have hbn3_nn : 0 ≤ altB a (n + 3) := by omega
                  have hwn3 : 0 ≤ velW a (n + 3) :=
                    velW_nonneg_of_pos hR ha (n + 2) hbn3_nn (by omega) (Or.inr (by omega))
                  have hlt : (altB a (n + 3)).toNat < B := by
                    unfold velW at hwn0 hwn1_0 hwn2_pos
                    have he1 : n + 1 + 1 = n + 2 := by omega
                    have he2 : n + 2 + 1 = n + 3 := by omega
                    rw [he1] at hwn1_0; rw [he2] at hwn2_pos; omega
                  have hrec := ih (altB a (n + 3)).toNat hlt (n + 3) hbn3_nn (by omega) hwn3
                  cases hrec with
                  | inl hz => exact Or.inl hz
                  | inr hcross =>
                    obtain ⟨m, hnm, hwall, hbm, hbm1'⟩ := hcross
                    exact Or.inr ⟨m, by omega, fun t ht1 ht2 => by
                      by_cases htn : t = n
                      · rw [htn]; exact hwn
                      · by_cases htn1 : t = n + 1
                        · rw [htn1]; omega
                        · by_cases htn2 : t = n + 2
                          · rw [htn2]; omega
                          · exact hwall t (by omega) ht2, hbm, hbm1'⟩
  exact hgen (altB a n).toNat n hb (by omega) hw

/-- After crossing zero at m (b_m ≥ 0 > b_{m+1}), w decreases on the negative side and hits ≤ 0
    in finitely many steps at some trough m + 1 + K. -/
theorem neg_side_hits_trough {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (m : Nat) (_hbm : 0 ≤ altB a m) (hbm1 : altB a (m + 1) < 0) :
    ∃ K : Nat, (∀ k : Nat, k < K → 1 ≤ velW a (m + 1 + k)) ∧ velW a (m + 1 + K) ≤ 0 := by
  -- Induction on W = velW a (m + 1 + k)
  have hgen : ∀ W : Nat, ∀ k : Nat,
      altB a (m + 1 + k) < 0 → velW a (m + 1 + k) ≤ W →
      ∃ K : Nat, k ≤ K ∧ (∀ r : Nat, k ≤ r → r < K → 1 ≤ velW a (m + 1 + r)) ∧
        velW a (m + 1 + K) ≤ 0 := by
    intro W
    induction W using Nat.strongRecOn with
    | ind W ih =>
      intro k hbk hwk_le
      by_cases hle0 : velW a (m + 1 + k) ≤ 0
      · exact ⟨k, Nat.le_refl k, fun r hr1 hr2 => by omega, hle0⟩
      · have hwk_pos : 1 ≤ velW a (m + 1 + k) := by omega
        have hbk1 : altB a (m + 1 + (k + 1)) < 0 := by
          unfold velW at hwk_pos
          have : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
          rw [this]; omega
        by_cases heven : (m + 1 + k) % 2 = 0
        · -- Even step: w drops by at least 1!
          have hdrop := velW_decr_neg_even hR ha (m + 1 + k) heven (by
            have : m + 1 + k + 1 = m + 1 + (k + 1) := (by omega); rw [this]; exact hbk1) hwk_pos
          have hW_lt : W - 1 < W := by omega
          obtain ⟨K, hkK, hall, hK0⟩ := ih (W - 1) hW_lt (k + 1) hbk1 (by
            have : m + 1 + (k + 1) = m + 1 + k + 1 := (by omega); rw [this]; omega)
          exact ⟨K, by omega, fun r hr1 hr2 => by
            by_cases hrk : r = k
            · rw [hrk]; exact hwk_pos
            · exact hall r (by omega) hr2, hK0⟩
        · -- Odd step: w_{k+1} ≤ w_k, and if w_{k+1} ≤ 0 done, else next step is EVEN so w_{k+2} ≤ w_k - 1!
          have hdecr := velW_decr_neg_odd hR ha (m + 1 + k) heven (by
            have : m + 1 + k + 1 = m + 1 + (k + 1) := (by omega); rw [this]; exact hbk1) hwk_pos
          by_cases hle0' : velW a (m + 1 + (k + 1)) ≤ 0
          · exact ⟨k + 1, by omega, fun r hr1 hr2 => by
              have : r = k := (by omega); rw [this]; exact hwk_pos, hle0'⟩
          · have hwk1_pos : 1 ≤ velW a (m + 1 + (k + 1)) := by omega
            have hbk2 : altB a (m + 1 + (k + 2)) < 0 := by
              unfold velW at hwk1_pos
              have : m + 1 + (k + 2) = m + 1 + (k + 1) + 1 := by omega
              rw [this]; omega
            have heven1 : (m + 1 + (k + 1)) % 2 = 0 := by omega
            have hdrop := velW_decr_neg_even hR ha (m + 1 + (k + 1)) heven1 (by
              have : m + 1 + (k + 1) + 1 = m + 1 + (k + 2) := (by omega); rw [this]; exact hbk2) hwk1_pos
            have hW_lt : W - 1 < W := by omega
            have hle_next : velW a (m + 1 + (k + 2)) ≤ ((W - 1 : Nat) : Int) := by
              have h1 : m + 1 + k + 1 = m + 1 + (k + 1) := by omega
              have h2 : m + 1 + (k + 2) = m + 1 + (k + 1) + 1 := by omega
              rw [h2]; rw [h1] at hdecr; omega
            obtain ⟨K, hkK, hall, hK0⟩ := ih (W - 1) hW_lt (k + 2) hbk2 hle_next
            exact ⟨K, by omega, fun r hr1 hr2 => by
              by_cases hrk : r = k
              · rw [hrk]; exact hwk_pos
              · by_cases hrk1 : r = k + 1
                · rw [hrk1]; exact hwk1_pos
                · exact hall r (by omega) hr2, hK0⟩
  obtain ⟨K, _, hall, hK0⟩ := hgen (velW a (m + 1)).toNat 0 (by simp only [Nat.add_zero]; exact hbm1) (by simp only [Nat.add_zero]; omega)
  exact ⟨K, fun k hk => hall k (Nat.zero_le k) hk, hK0⟩

/-- Rising while positive must hit a peak (w_N ≥ 0) in finitely many steps! -/
theorem rising_hits_peak {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) (n : Nat) (hb : 0 < altB a n) (hw : velW a n < 0) :
    ∃ N : Nat, n < N ∧ 0 < altB a N ∧ velW a (N - 1) ≤ 0 ∧ 0 ≤ velW a N := by
  let α := (x +ᵣ 𝟏) +ᵣ (−ᵣy)
  have hα := region_alpha_pos hR
  have hx := region_x_pos hR
  have hx1 := region_x_lt_one hR
  -- By Archimedean property, ∃ B0 : Nat, 2 < B0 * α
  obtain ⟨B0, hB0⟩ := archimedean_nat α hα (𝟏 +ᵣ 𝟏)
  -- Suppose for contradiction w_t < 0 for all t ≥ n!
  -- First, prove by induction on d that if ∀ t < d, w_{n+t} < 0, then b_{n+d} ≥ b_n + d.
  have h_grow : ∀ d : Nat, (∀ t : Nat, t < d → velW a (n + t) < 0) →
      altB a n + d ≤ altB a (n + d) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hlt
      have hprev := ih (fun t ht => hlt t (by omega))
      have hwd := hlt d (by omega)
      unfold velW at hwd
      have : n + (d + 1) = n + d + 1 := by omega
      rw [this]; omega
  -- Second, once b_{t+1} ≥ B0 and w_t < 0, we have w_{t+1} ≥ w_t + 1!
  have h_accel : ∀ t : Nat, (B0 : Int) ≤ altB a (t + 1) → velW a t < 0 →
      velW a t + 1 ≤ velW a (t + 1) := by
    intro t hbt hwt
    -- w_{t+1} > x * w_t + α * b_{t+1} - 1 ≥ w_t + 2 - 1 = w_t + 1 (since w_t < 0 and x < 1 => x * w_t > w_t!)
    have hxw : ofIntR (velW a t) <ᵣ x *ᵣ ofIntR (velW a t) := by
      have hpos : 𝟎 <ᵣ ofIntR (R := R) (-velW a t) := ofIntR_lt_of_lt (by omega : (0 : Int) < -velW a t)
      have hmul := mul_lt_mul_of_pos_right hx1 hpos
      rw [ArchOrderedRing.one_mul, ofIntR_neg, mul_neg] at hmul
      have hneg := neg_lt_neg hmul
      rw [neg_neg, neg_neg] at hneg
      exact hneg
    have hαb : 𝟏 +ᵣ 𝟏 <ᵣ α *ᵣ ofIntR (altB a (t + 1)) := by
      have h1 : ofNatR (R := R) B0 *ᵣ α ≤ᵣ ofIntR (altB a (t + 1)) *ᵣ α :=
        mul_le_mul_of_nonneg_right (ofIntR_le_of_le hbt) (le_of_lt hα)
      rw [ArchOrderedRing.mul_comm (ofIntR (altB a (t + 1))) α] at h1
      exact lt_of_lt_of_le hB0 h1
    have hS : ofIntR (velW a t) +ᵣ 𝟏 <ᵣ
        (x *ᵣ ofIntR (velW a t)) +ᵣ (α *ᵣ ofIntR (altB a (t + 1))) +ᵣ (−ᵣ𝟏) := by
      have hsum := add_lt_add hxw hαb
      have hsub := add_lt_add_right hsum (−ᵣ𝟏)
      rw [ArchOrderedRing.add_assoc (ofIntR (velW a t)), ArchOrderedRing.add_assoc 𝟏 𝟏 (−ᵣ𝟏),
          add_right_neg, add_zero] at hsub
      exact hsub
    by_cases heven : t % 2 = 0
    · have hlo := (velW_step_even ha t heven).1
      have hlt := lt_trans hS hlo
      rw [← ofIntR_add_one] at hlt
      have := lt_of_ofIntR_lt hlt; omega
    · have hlo := (velW_step_odd ha t heven).1
      have hS' : ofIntR (velW a t) +ᵣ 𝟏 <ᵣ
          (x *ᵣ ofIntR (velW a t)) +ᵣ (α *ᵣ ofIntR (altB a (t + 1))) := by
        have h1 : ofIntR (R := R) (velW a t) +ᵣ 𝟏 <ᵣ ofIntR (R := R) (velW a t) +ᵣ (𝟏 +ᵣ 𝟏) := by
          rw [← ArchOrderedRing.add_assoc]
          have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := R)) (ofIntR (R := R) (velW a t) +ᵣ 𝟏)
          rw [add_zero] at this; exact this
        exact lt_trans h1 (add_lt_add hxw hαb)
      have hlt := lt_of_lt_of_le hS' hlo
      rw [← ofIntR_add_one] at hlt
      have := lt_of_ofIntR_lt hlt; omega
  -- Therefore, there MUST exist some d ≤ B0 + (-velW a (n + B0)).toNat + 1 with w_{n+d} ≥ 0!
  -- Let's prove directly: ∃ d, 0 ≤ velW a (n + d), then take the least such d.
  have hex : ∃ d : Nat, 0 ≤ velW a (n + d) := by
    by_cases h1 : ∃ d : Nat, d ≤ B0 ∧ 0 ≤ velW a (n + d)
    · obtain ⟨d, _, hd⟩ := h1; exact ⟨d, hd⟩
    · -- Otherwise, ∀ t ≤ B0, w_{n+t} < 0!
      have hall_neg : ∀ t : Nat, t ≤ B0 → velW a (n + t) < 0 := by
        intro t ht
        by_cases hge : 0 ≤ velW a (n + t)
        · exact False.elim (h1 ⟨t, ht, hge⟩)
        · omega
      -- Now induce on K = (-velW a (n + B0)).toNat:
      have hstep : ∀ K : Nat, ∀ s : Nat, (B0 : Int) ≤ altB a (n + s) →
          -velW a (n + s) ≤ K → ∃ d : Nat, 0 ≤ velW a (n + s + d) := by
        intro K
        induction K with
        | zero =>
          intro s _ hle
          exact ⟨0, by simp; omega⟩
        | succ K ih =>
          intro s hbs hle
          by_cases h0 : 0 ≤ velW a (n + s)
          · exact ⟨0, by simp; exact h0⟩
          · have hneg : velW a (n + s) < 0 := by omega
            have hbs1 : (B0 : Int) ≤ altB a (n + s + 1) := by unfold velW at hneg; omega
            have hacc := h_accel (n + s) hbs1 hneg
            obtain ⟨d, hd⟩ := ih (s + 1) (by
              have : n + (s + 1) = n + s + 1 := (by omega); rw [this]; exact hbs1) (by
              have : n + (s + 1) = n + s + 1 := (by omega); rw [this]; omega)
            exact ⟨d + 1, by
              have : n + s + (d + 1) = n + (s + 1) + d := by omega
              rw [this]; exact hd⟩
      have hbB0 : (B0 : Int) ≤ altB a (n + B0) := by
        have := h_grow B0 (fun t ht => hall_neg t (by omega)); omega
      obtain ⟨d, hd⟩ := hstep (-velW a (n + B0)).toNat B0 hbB0 (by omega)
      exact ⟨B0 + d, by rw [← Nat.add_assoc]; exact hd⟩
  -- Pick the LEAST d with 0 ≤ velW a (n + d) via strong induction on d!
  obtain ⟨d0, hd0⟩ := hex
  have hleast : ∀ d : Nat, 0 ≤ velW a (n + d) →
      ∃ N : Nat, n < N ∧ 0 < altB a N ∧ velW a (N - 1) ≤ 0 ∧ 0 ≤ velW a N := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro hd
      by_cases hex_smaller : ∃ d' : Nat, d' < d ∧ 0 ≤ velW a (n + d')
      · obtain ⟨d', hd'lt, hd'ge⟩ := hex_smaller
        exact ih d' hd'lt hd'ge
      · have hd_pos : 0 < d := by
          cases d with
          | zero => simp at hd; omega
          | succ _ => omega
        have hall_lt : ∀ t : Nat, t < d → velW a (n + t) < 0 := by
          intro t ht
          by_cases hge : 0 ≤ velW a (n + t)
          · exact False.elim (hex_smaller ⟨t, ht, hge⟩)
          · omega
        have hbn_grow := h_grow d hall_lt
        have hprev_neg : velW a (n + d - 1) < 0 := by
          have : n + d - 1 = n + (d - 1) := by omega
          rw [this]; exact hall_lt (d - 1) (by omega)
        exact ⟨n + d, by omega, by omega, by omega, hd⟩
  exact hleast d0 hd0

/-- Well-founded descent from any positive peak (b_N = M > 0, w_{N-1} ≤ 0, w_N ≥ 0) to (0, 0). -/
theorem peak_reaches_zero {x y : R} (hR : InProblem8Region x y) :
    ∀ M : Nat, ∀ (a : Nat → Int), IsSRSOrbit x y a →
      ∀ N : Nat, 1 ≤ N → 0 < altB a N → altB a N ≤ M →
      velW a (N - 1) ≤ 0 → 0 ≤ velW a N →
      ∃ L : Nat, a L = 0 ∧ a (L + 1) = 0 := by
  intro M
  induction M using Nat.strongRecOn with
  | ind M ih =>
    intro a ha N hN1 hbN_pos hbN_le hw_prev hw_cur
    -- From peak N, descend to (0, 0) or a zero-crossing m ≥ N
    have hdesc := descent_hits_zero_or_crosses hR ha N (by omega) hw_cur
    cases hdesc with
    | inl hz => exact hz
    | inr hcross =>
      obtain ⟨m, hNm, hwall, hbm, hbm1⟩ := hcross
      -- From zero-crossing m, reach negative trough m + 1 + K
      obtain ⟨K, hv_pos, hv_end⟩ := neg_side_hits_trough hR ha m hbm hbm1
      -- By peak_strict_decay, -b_{m + 1 + K} < b_N ≤ M!
      have hdecay : -altB a (m + 1 + K) < altB a N :=
        peak_strict_decay hR ha N m K hN1 hNm hw_prev hwall hbm hbm1 hv_pos
      -- Shift orbit by 1: a'(k) = a(k + 1)!
      -- Then altB a' (m + K) = -altB a (m + 1 + K) > 0,
      -- velW a' (m + K - 1) = -velW a (m + K) ≤ 0,
      -- velW a' (m + K) = -velW a (m + 1 + K) ≥ 0!
      let a' : Nat → Int := fun k => a (k + 1)
      have ha' : IsSRSOrbit x y a' := shift_orbit ha 1
      have hN' : 1 ≤ m + K := by omega
      have hb_neg_K : altB a (m + 1 + K) < 0 := by
        have hstep : ∀ k : Nat, k ≤ K → altB a (m + 1 + k) < 0 := by
          intro k
          induction k with
          | zero => intro _; exact hbm1
          | succ k ihk =>
            intro hk
            have hprev := ihk (by omega)
            have hvk := hv_pos k (by omega)
            unfold velW at hvk
            have : m + 1 + (k + 1) = m + 1 + k + 1 := by omega
            rw [this]; omega
        exact hstep K (Nat.le_refl K)
      have hb'_pos : 0 < altB a' (m + K) := by
        rw [altB_shift1]
        have : m + K + 1 = m + 1 + K := by omega
        rw [this]; omega
      have hb'_lt_M : (altB a' (m + K)).toNat < M := by
        rw [altB_shift1]
        have : m + K + 1 = m + 1 + K := by omega
        rw [this]; omega
      have hw'_prev : velW a' (m + K - 1) ≤ 0 := by
        rw [velW_shift1]
        have hidx : m + K - 1 + 1 = m + K := by omega
        rw [hidx]
        cases K with
        | zero => simp only [Nat.add_zero]; unfold velW; omega
        | succ K' =>
          have : m + (K' + 1) = m + 1 + K' := by omega
          rw [this]; have := hv_pos K' (by omega); omega
      have hw'_cur : 0 ≤ velW a' (m + K) := by
        rw [velW_shift1]
        have : m + K + 1 = m + 1 + K := by omega
        rw [this]; omega
      obtain ⟨L', hL0, hL1⟩ :=
        ih (altB a' (m + K)).toNat hb'_lt_M a' ha' (m + K) hN' hb'_pos (by omega) hw'_prev hw'_cur
      exact ⟨L' + 1, hL0, hL1⟩

/-- MAIN THEOREM (Akiyama 2009, Problem 8) over any Archimedean linearly ordered commutative ring R:
    For every (x, y) ∈ R² with 0 < 2x < y < x + 1, every SRS orbit {a_n} eventually reaches 0. -/
theorem akiyama_problem8_srs {x y : R} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → a n = 0 := by
  -- First show ∃ L, a L = 0 ∧ a (L + 1) = 0
  have hex_zero : ∃ L : Nat, a L = 0 ∧ a (L + 1) = 0 := by
    -- Helper: from any n with b_n > 0, reach (0, 0)
    have from_pos : ∀ (a0 : Nat → Int), IsSRSOrbit x y a0 → 0 < altB a0 0 →
        ∃ L : Nat, a0 L = 0 ∧ a0 (L + 1) = 0 := by
      intro a0 ha0 hb0
      by_cases hw0 : velW a0 0 < 0
      · -- Rising while positive -> hits a positive peak N ≥ 1 -> reaches (0, 0)!
        obtain ⟨N, hN_gt, hbN, hw_prev, hw_cur⟩ := rising_hits_peak hR ha0 0 hb0 hw0
        exact peak_reaches_zero hR (altB a0 N).toNat a0 ha0 N (by omega) hbN (by omega) hw_prev hw_cur
      · -- Descending while positive -> hits (0, 0) or crosses zero -> hits negative trough -> shift 1 -> peak!
        have hw0_nn : 0 ≤ velW a0 0 := by omega
        have hdesc := descent_hits_zero_or_crosses hR ha0 0 (by omega) hw0_nn
        cases hdesc with
        | inl hz => exact hz
        | inr hcross =>
          obtain ⟨m, _, _, hbm, hbm1⟩ := hcross
          obtain ⟨K, hv_pos, hv_end⟩ := neg_side_hits_trough hR ha0 m hbm hbm1
          -- Shift by 1: if m + K = 0, shift by 2? Note if m = 0 and K = 0, then m + K = 0,
          -- so altB a0 1 < 0 and velW a0 1 ≤ 0, meaning a1 = shift 1 a0 has altB a1 0 > 0 and velW a1 0 ≥ 0,
          -- wait: we need N ≥ 1 for peak_reaches_zero!
          -- Better: shift a0 by 1 ONLY when m + K ≥ 1; if m = 0 ∧ K = 0, we have b_0 > 0, b_1 < 0, w_1 ≤ 0!
          -- In that case, prepend or just shift by 0? No, for a1 = shift 1 a0:
          -- altB a1 0 = -b_1 > 0, velW a1 0 = -w_1 ≥ 0... wait: why did peak_reaches_zero need 1 ≤ N?
          -- ONLY to state w_{N-1} ≤ 0! Here w_0 = b_0 - b_1 > 0, so at trough 1, w_0 > 0 => -w_0 < 0!
          -- So we just need a1 at index 1! Wait: altB a0 (m + 1 + K) < 0, and if we shift by 1, index is m + K.
          -- If m + K = 0, then m = 0 and K = 0, so b_1 < 0, w_0 > 0, w_1 ≤ 0.
          -- We can just shift a0 by 1 and take a1 (k) = a0 (k + 1), which has b1_0 > 0, w1_0 ≥ 0,
          -- AND from b1_0 > 0, w1_0 ≥ 0, wait: what if we just descend ONCE MORE from (b1_0 > 0, w1_0 ≥ 0)?
          -- Even simpler! For ANY orbit, start at n = 1 (instead of n = 0) so m ≥ 1 ALWAYS!
          let a1 : Nat → Int := fun k => a0 (k + 1)
          have ha1 : IsSRSOrbit x y a1 := shift_orbit ha0 1
          by_cases hmK : 1 ≤ m + K
          · have hb_neg_K : altB a0 (m + 1 + K) < 0 := by
              have hstep : ∀ k : Nat, k ≤ K → altB a0 (m + 1 + k) < 0 := by
                intro k; induction k with
                | zero => intro _; exact hbm1
                | succ k ihk =>
                  intro hk; have hprev := ihk (by omega); have hvk := hv_pos k (by omega)
                  unfold velW at hvk; have : m + 1 + (k + 1) = m + 1 + k + 1 := (by omega); rw [this]; omega
              exact hstep K (Nat.le_refl K)
            have hb1_pos : 0 < altB a1 (m + K) := by
              rw [altB_shift1]; have : m + K + 1 = m + 1 + K := (by omega); rw [this]; omega
            have hw1_prev : velW a1 (m + K - 1) ≤ 0 := by
              rw [velW_shift1]; have : m + K - 1 + 1 = m + K := (by omega); rw [this]
              cases K with
              | zero => simp only [Nat.add_zero]; unfold velW; omega
              | succ K' =>
                have : m + (K' + 1) = m + 1 + K' := (by omega); rw [this]
                have := hv_pos K' (by omega); omega
            have hw1_cur : 0 ≤ velW a1 (m + K) := by
              rw [velW_shift1]; have : m + K + 1 = m + 1 + K := (by omega); rw [this]; omega
            obtain ⟨L, hL0, hL1⟩ :=
              peak_reaches_zero hR (altB a1 (m + K)).toNat a1 ha1 (m + K) hmK hb1_pos (by omega) hw1_prev hw1_cur
            exact ⟨L + 1, hL0, hL1⟩
          · -- m = 0 and K = 0: b_0 > 0, b_1 < 0, w_1 ≤ 0!
            -- Then a1 has b1_0 = -b_1 > 0 and w1_0 = -w_1 ≥ 0.
            -- Descend from n = 0 in a1: if it hits (0,0) done; else it crosses at m' ≥ 0 and hits trough m'+1+K'.
            -- Actually, even simpler: in a0, w_0 > 0, w_1 ≤ 0, b_1 < 0;
            -- consider a2 = shift 1 a0 = a1, wait: we ALREADY know peak_reaches_zero works for ANY peak at N ≥ 1!
            -- Just descend from n = 1 in a1? No, we don't know b1_1 > 0.
            -- What if we prove from_pos at n = 1 instead of n = 0?!
            have hm0 : m = 0 := by omega
            have hK0 : K = 0 := by omega
            subst hm0; subst hK0
            -- We have b_0 > 0, b_1 < 0, w_1 ≤ 0.
            -- In a1: b1_0 = -b_1 > 0, w1_0 = -w_1 ≥ 0.
            -- Wait: b1_1 = -b_2!
            -- If b1_1 ≤ 0: then b_2 ≥ 0!
            --   If b_2 = 0 and b_3 = 0 done; else if b_2 > 0, wait: we can just use a general lemma at n = 1!
            -- Actually, let's check: in a1, b1_0 > 0 and w1_0 ≥ 0!
            -- Let's apply descent_hits_zero_or_crosses to a1 at n = 0:
            have hdesc1 := descent_hits_zero_or_crosses hR ha1 0
              (by rw [altB_shift1]; simp only [Nat.zero_add] at *; omega)
              (by rw [velW_shift1]; simp only [Nat.zero_add, Nat.add_zero] at *; omega)
            cases hdesc1 with
            | inl hz => obtain ⟨L, h0, h1⟩ := hz; exact ⟨L + 1, h0, h1⟩
            | inr hcross1 =>
              obtain ⟨m1, _, _, hbm1', hbm1''⟩ := hcross1
              obtain ⟨K1, hv1_pos, hv1_end⟩ := neg_side_hits_trough hR ha1 m1 hbm1' hbm1''
              -- Shift a1 by 1 to a2 = shift 2 a0! Now index m1 + K1 in a2 corresponds to m1 + 1 + K1 in a1,
              -- which corresponds to m1 + 2 + K1 ≥ 2 in a0!
              -- Wait: in a0, altB a0 (m1 + 2 + K1) = altB a2 (m1 + K1)!
              -- And index in a0 is m1 + 2 + K1 ≥ 2 ≥ 1!
              have hb_neg_K1 : altB a1 (m1 + 1 + K1) < 0 := by
                have hstep : ∀ k : Nat, k ≤ K1 → altB a1 (m1 + 1 + k) < 0 := by
                  intro k; induction k with
                  | zero => intro _; exact hbm1''
                  | succ k ihk =>
                    intro hk; have hprev := ihk (by omega); have hvk := hv1_pos k (by omega)
                    unfold velW at hvk; have : m1 + 1 + (k + 1) = m1 + 1 + k + 1 := (by omega); rw [this]; omega
                exact hstep K1 (Nat.le_refl K1)
              have hN2 : 1 ≤ m1 + 2 + K1 := by omega
              have hb0_pos : 0 < altB a0 (m1 + 2 + K1) := by
                have h1 := altB_shift1 a0 (m1 + 1 + K1)
                have h2 : m1 + 1 + K1 + 1 = m1 + 2 + K1 := by omega
                rw [h2] at h1; change altB a1 (m1 + 1 + K1) = -altB a0 (m1 + 2 + K1) at h1; omega
              have hw0_prev : velW a0 (m1 + 2 + K1 - 1) ≤ 0 := by
                have h1 := velW_shift1 a0 (m1 + K1)
                have h2 : m1 + 2 + K1 - 1 = m1 + K1 + 1 := by omega
                rw [h2]; change velW a1 (m1 + K1) = -velW a0 (m1 + K1 + 1) at h1
                cases K1 with
                | zero =>
                  simp only [Nat.add_zero] at h1 ⊢
                  have hpos1 : 1 ≤ velW a1 m1 := by unfold velW; omega
                  omega
                | succ K1' =>
                  have h3 : m1 + (K1' + 1) = m1 + 1 + K1' := by omega
                  have h4 : m1 + (K1' + 1) + 1 = m1 + 1 + K1' + 1 := by omega
                  rw [h3] at h1; rw [h4]
                  have := hv1_pos K1' (by omega); omega
              have hw0_cur : 0 ≤ velW a0 (m1 + 2 + K1) := by
                have h1 := velW_shift1 a0 (m1 + 1 + K1)
                have h2 : m1 + 1 + K1 + 1 = m1 + 2 + K1 := by omega
                rw [h2] at h1; change velW a1 (m1 + 1 + K1) = -velW a0 (m1 + 2 + K1) at h1; omega
              exact peak_reaches_zero hR (altB a0 (m1 + 2 + K1)).toNat a0 ha0 (m1 + 2 + K1) hN2
                hb0_pos (by omega) hw0_prev hw0_cur
    -- Now reduce any starting state (a 0, a 1) to from_pos (possibly shifted by 1 or 2):
    by_cases h0 : altB a 0 > 0
    · exact from_pos a ha h0
    · by_cases h1 : altB a 0 < 0
      · -- Check altB a 1: if altB a 1 < 0, then shift 1 has altB (shift 1 a) 0 = -altB a 1 > 0!
        -- Wait: what if altB a 0 < 0 and altB a 1 ≥ 0?
        -- Even simpler: shift by 0 gives altB a 0 < 0. Shift by 1 gives altB (shift 1 a) 0 = -altB a 1.
        -- What if altB a 1 > 0? Then shift by 2? No: if altB a 1 > 0, then a' = shift 2 a?
        -- Wait: we only need SOME index s ∈ {0, 1} with altB (shift s a) 0 > 0?
        -- No! If b_0 < 0 and b_1 > 0, then b1_0 = -b_1 < 0, so NEITHER shift 0 nor shift 1 has > 0!
        -- Wait: if b_0 < 0 and b_1 > 0, then w_0 = b_0 - b_1 < 0!
        -- So for a' = shift 1 a, b'_0 = -b_1 < 0... wait: why not just use b_1 > 0 at index 1 in a?!
        -- If b_1 > 0: shift by 2? No, in a itself, b_1 > 0 AND w_0 = b_0 - b_1 < 0!
        -- So at index 1 in a: b_1 > 0 and w_0 < 0!
        -- If w_1 ≥ 0, then 1 IS ALREADY A POSITIVE PEAK!
        -- If w_1 < 0, then rising_hits_peak from n = 1 gives a positive peak N > 1!
        by_cases hb1 : altB a 1 > 0
        · have hw0_neg : velW a 0 < 0 := by unfold velW; simp only [Nat.zero_add]; omega
          by_cases hw1 : 0 ≤ velW a 1
          · exact peak_reaches_zero hR (altB a 1).toNat a ha 1 (Nat.le_refl 1) hb1 (by omega)
              (by show velW a 0 ≤ 0; omega) hw1
          · obtain ⟨N, hN_gt, hbN, hw_prev, hw_cur⟩ := rising_hits_peak hR ha 1 hb1 (by omega)
            exact peak_reaches_zero hR (altB a N).toNat a ha N (by omega) hbN (by omega) hw_prev hw_cur
        · by_cases hb1_neg : altB a 1 < 0
          · let a1 : Nat → Int := fun k => a (k + 1)
            obtain ⟨L, hL0, hL1⟩ := from_pos a1 (shift_orbit ha 1) (by rw [altB_shift1]; simp only [Nat.zero_add]; omega)
            exact ⟨L + 1, hL0, hL1⟩
          · have ha1_0 : a 1 = 0 := by unfold altB at hb1 hb1_neg; simp at hb1 hb1_neg; omega
            have ha0_neg : a 0 < 0 := by unfold altB at h1; simp at h1; exact h1
            have hge0 := (ha 0).1
            rw [ha1_0] at hge0
            change 𝟎 ≤ᵣ (x *ᵣ ofIntR (a 0)) +ᵣ (y *ᵣ 𝟎) +ᵣ ofIntR (a 2) at hge0
            rw [mul_zero, add_zero] at hge0
            have hxa0_neg : x *ᵣ ofIntR (a 0) <ᵣ 𝟎 := by
              have hlt0 : ofIntR (R := R) (a 0) <ᵣ 𝟎 := ofIntR_lt_of_lt ha0_neg
              have := mul_lt_mul_of_pos_left hlt0 (region_x_pos hR)
              rw [mul_zero] at this; exact this
            have ha2_pos : 0 < a 2 := by
              have hlt : 𝟎 <ᵣ ofIntR (R := R) (a 2) := by
                have h1 := add_lt_add_right hxa0_neg (ofIntR (a 2))
                rw [ArchOrderedRing.zero_add] at h1
                exact lt_of_le_of_lt hge0 h1
              exact lt_of_ofIntR_lt hlt
            have hb2_pos : 0 < altB a 2 := by unfold altB; simp; exact ha2_pos
            have hw1_neg : velW a 1 < 0 := by unfold velW; change altB a 1 - altB a 2 < 0; omega
            by_cases hw2 : 0 ≤ velW a 2
            · exact peak_reaches_zero hR (altB a 2).toNat a ha 2 (by omega) hb2_pos (by omega)
                (by show velW a 1 ≤ 0; omega) hw2
            · obtain ⟨N, hN_gt, hbN, hw_prev, hw_cur⟩ := rising_hits_peak hR ha 2 hb2_pos (by omega)
              exact peak_reaches_zero hR (altB a N).toNat a ha N (by omega) hbN (by omega) hw_prev hw_cur
      · -- b_0 = 0 (so a 0 = 0)!
        have ha0_0 : a 0 = 0 := by unfold altB at h0 h1; simp at h0 h1; omega
        by_cases ha1_0 : a 1 = 0
        · exact ⟨0, ha0_0, ha1_0⟩
        · by_cases hb1_neg : altB a 1 < 0
          · let a1 : Nat → Int := fun k => a (k + 1)
            obtain ⟨L, hL0, hL1⟩ := from_pos a1 (shift_orbit ha 1) (by rw [altB_shift1]; simp only [Nat.zero_add]; omega)
            exact ⟨L + 1, hL0, hL1⟩
          · have hb1_pos : 0 < altB a 1 := by unfold altB at hb1_neg ⊢; simp at hb1_neg ⊢; omega
            have hw0_neg : velW a 0 < 0 := by unfold velW; simp only [Nat.zero_add]; omega
            by_cases hw1 : 0 ≤ velW a 1
            · exact peak_reaches_zero hR (altB a 1).toNat a ha 1 (Nat.le_refl 1) hb1_pos (by omega)
                (by show velW a 0 ≤ 0; omega) hw1
            · obtain ⟨N, hN_gt, hbN, hw_prev, hw_cur⟩ := rising_hits_peak hR ha 1 hb1_pos (by omega)
              exact peak_reaches_zero hR (altB a N).toNat a ha N (by omega) hbN (by omega) hw_prev hw_cur
  obtain ⟨L, hL0, hL1⟩ := hex_zero
  refine ⟨L, fun n hn => ?_⟩
  have h := orbit_stays_zero ha L hL0 hL1 (n - L)
  have heq : L + (n - L) = n := by omega
  rw [heq] at h
  exact h

end Problem8Proof

/-! ## Concrete Instantiation: Rationals ℚ and Cauchy Reals ℝ -/

section ConcreteRat

/-- Raw fraction num / den with den > 0. -/
structure PreRat where
  num : Int
  den : Nat
  den_pos : 0 < den

def PreRat.equiv (a b : PreRat) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem PreRat.equiv_refl (a : PreRat) : PreRat.equiv a a := rfl

theorem PreRat.equiv_symm {a b : PreRat} (h : PreRat.equiv a b) : PreRat.equiv b a := h.symm

theorem PreRat.equiv_trans {a b c : PreRat} (h1 : PreRat.equiv a b) (h2 : PreRat.equiv b c) :
    PreRat.equiv a c := by
  unfold PreRat.equiv at *
  have hbd : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : (a.num * (c.den : Int)) * (b.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by
    calc (a.num * (c.den : Int)) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (c.den : Int), ← Int.mul_assoc]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (a.den : Int), ← Int.mul_assoc]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = (c.num * (a.den : Int)) * (b.den : Int) := by
            rw [Int.mul_assoc, Int.mul_comm (b.den : Int), ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right hbd hmul

instance PreRat.setoid : Setoid PreRat where
  r := PreRat.equiv
  iseqv := ⟨PreRat.equiv_refl, PreRat.equiv_symm, PreRat.equiv_trans⟩

/-- The field of rational numbers ℚ constructed from Int and Nat. -/
def RatQ : Type := Quotient PreRat.setoid

def RatQ.mk (p : Int) (q : Nat) (hq : 0 < q) : RatQ := Quotient.mk PreRat.setoid ⟨p, q, hq⟩

def RatQ.zero : RatQ := RatQ.mk 0 1 (Nat.zero_lt_one)
def RatQ.one : RatQ := RatQ.mk 1 1 (Nat.zero_lt_one)

def PreRat.add (a b : PreRat) : PreRat :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.neg (a : PreRat) : PreRat := ⟨-a.num, a.den, a.den_pos⟩

def PreRat.mul (a b : PreRat) : PreRat :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def PreRat.le (a b : PreRat) : Prop := a.num * (b.den : Int) ≤ b.num * (a.den : Int)
def PreRat.lt (a b : PreRat) : Prop := a.num * (b.den : Int) < b.num * (a.den : Int)

def RatQ.add : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk PreRat.setoid (PreRat.add a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.den + b₁.num * a₁.den) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.den + b₂.num * a₂.den) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have t1 : a₁.num * b₁.den * (a₂.den * b₂.den) = a₂.num * b₂.den * (a₁.den * b₁.den) := by
      calc a₁.num * b₁.den * (a₂.den * b₂.den)
          = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
        _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
        _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
    have t2 : b₁.num * a₁.den * (a₂.den * b₂.den) = b₂.num * a₂.den * (a₁.den * b₁.den) := by
      calc b₁.num * a₁.den * (a₂.den * b₂.den)
          = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
        _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
        _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
    rw [t1, t2])

def RatQ.neg : RatQ → RatQ :=
  Quotient.lift (fun a => Quotient.mk PreRat.setoid (PreRat.neg a)) (by
    intro a₁ a₂ ha
    apply Quotient.sound
    change (-a₁.num) * a₂.den = (-a₂.num) * a₁.den
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    rw [Int.neg_mul, Int.neg_mul, ha'])

def RatQ.mul : RatQ → RatQ → RatQ :=
  Quotient.lift₂ (fun a b => Quotient.mk PreRat.setoid (PreRat.mul a b)) (by
    intro a₁ b₁ a₂ b₂ ha hb
    apply Quotient.sound
    change (a₁.num * b₁.num) * ((a₂.den * b₂.den : Nat) : Int) =
           (a₂.num * b₂.num) * ((a₁.den * b₁.den : Nat) : Int)
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    simp only [Int.natCast_mul]
    calc a₁.num * b₁.num * (a₂.den * b₂.den)
        = (a₁.num * a₂.den) * (b₁.num * b₂.den) := by
            rw [Int.mul_assoc, Int.mul_comm b₁.num, Int.mul_assoc,
                Int.mul_comm (b₂.den : Int), ← Int.mul_assoc]
      _ = (a₂.num * a₁.den) * (b₂.num * b₁.den) := by rw [ha', hb']
      _ = a₂.num * b₂.num * (a₁.den * b₁.den) := by
            rw [Int.mul_assoc, Int.mul_comm (a₁.den : Int), Int.mul_assoc,
                Int.mul_comm (b₁.den : Int), ← Int.mul_assoc])

def RatQ.le : RatQ → RatQ → Prop :=
  Quotient.lift₂ PreRat.le (by
    intro a₁ b₁ a₂ b₂ ha hb
    have ha' : a₁.num * a₂.den = a₂.num * a₁.den := ha
    have hb' : b₁.num * b₂.den = b₂.num * b₁.den := hb
    have hda : (0 : Int) < a₁.den * a₂.den := Int.mul_pos (Int.natCast_pos.mpr a₁.den_pos) (Int.natCast_pos.mpr a₂.den_pos)
    have hdb : (0 : Int) < b₁.den * b₂.den := Int.mul_pos (Int.natCast_pos.mpr b₁.den_pos) (Int.natCast_pos.mpr b₂.den_pos)
    apply propext
    unfold PreRat.le
    constructor <;> intro h
    · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos (Int.natCast_pos.mpr a₂.den_pos) (Int.natCast_pos.mpr b₂.den_pos)))
      have hl : a₁.num * b₁.den * (a₂.den * b₂.den) = (a₂.num * b₂.den) * (a₁.den * b₁.den) := by
        calc a₁.num * b₁.den * (a₂.den * b₂.den)
            = (a₁.num * a₂.den) * (b₁.den * b₂.den) := by ac_rfl
          _ = (a₂.num * a₁.den) * (b₁.den * b₂.den) := by rw [ha']
          _ = a₂.num * b₂.den * (a₁.den * b₁.den) := by ac_rfl
      have hr : b₁.num * a₁.den * (a₂.den * b₂.den) = (b₂.num * a₂.den) * (a₁.den * b₁.den) := by
        calc b₁.num * a₁.den * (a₂.den * b₂.den)
            = (b₁.num * b₂.den) * (a₁.den * a₂.den) := by ac_rfl
          _ = (b₂.num * b₁.den) * (a₁.den * a₂.den) := by rw [hb']
          _ = b₂.num * a₂.den * (a₁.den * b₁.den) := by ac_rfl
      rw [hl, hr] at h1
      exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos (Int.natCast_pos.mpr a₁.den_pos) (Int.natCast_pos.mpr b₁.den_pos))
    · have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos (Int.natCast_pos.mpr a₁.den_pos) (Int.natCast_pos.mpr b₁.den_pos)))
      have hl : a₂.num * b₂.den * (a₁.den * b₁.den) = (a₁.num * b₁.den) * (a₂.den * b₂.den) := by
        calc a₂.num * b₂.den * (a₁.den * b₁.den)
            = (a₂.num * a₁.den) * (b₂.den * b₁.den) := by ac_rfl
          _ = (a₁.num * a₂.den) * (b₂.den * b₁.den) := by rw [← ha']
          _ = a₁.num * b₁.den * (a₂.den * b₂.den) := by ac_rfl
      have hr : b₂.num * a₂.den * (a₁.den * b₁.den) = (b₁.num * a₁.den) * (a₂.den * b₂.den) := by
        calc b₂.num * a₂.den * (a₁.den * b₁.den)
            = (b₂.num * b₁.den) * (a₂.den * a₁.den) := by ac_rfl
          _ = (b₁.num * b₂.den) * (a₂.den * a₁.den) := by rw [← hb']
          _ = b₁.num * a₁.den * (a₂.den * b₂.den) := by ac_rfl
      rw [hl, hr] at h1
      exact Int.le_of_mul_le_mul_right h1 (Int.mul_pos (Int.natCast_pos.mpr a₂.den_pos) (Int.natCast_pos.mpr b₂.den_pos)))

def RatQ.lt (a b : RatQ) : Prop := RatQ.le a b ∧ ¬ RatQ.le b a

theorem RatQ.natCast_eq (n : Nat) :
    @Nat.rec (fun _ => RatQ) RatQ.zero (fun _ acc => RatQ.add acc RatQ.one) n =
      RatQ.mk (n : Int) 1 Nat.zero_lt_one := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change RatQ.add (@Nat.rec (fun _ => RatQ) RatQ.zero (fun _ acc => RatQ.add acc RatQ.one) k) RatQ.one = _
    rw [ih]
    apply Quotient.sound
    change ((k : Int) * 1 + 1 * 1) * 1 = ((k + 1 : Nat) : Int) * ((1 * 1 : Nat) : Int)
    omega

instance : ArchOrderedRing RatQ where
  zero := RatQ.zero
  one := RatQ.one
  add := RatQ.add
  neg := RatQ.neg
  mul := RatQ.mul
  le := RatQ.le
  lt := RatQ.lt
  add_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change ((x.num * y.den + y.num * x.den) * z.den + z.num * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * ((y.den * z.den : Nat) : Int) + (y.num * z.den + z.num * y.den) * x.den) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
    have t1 : x.num * y.den * z.den * (x.den * (y.den * z.den)) = x.num * (y.den * z.den) * (x.den * y.den * z.den) := by ac_rfl
    have t2 : y.num * x.den * z.den * (x.den * (y.den * z.den)) = y.num * z.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    have t3 : z.num * (x.den * y.den) * (x.den * (y.den * z.den)) = z.num * y.den * x.den * (x.den * y.den * z.den) := by ac_rfl
    rw [t1, t2, t3]
  add_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.den + y.num * x.den) * ((y.den * x.den : Nat) : Int) =
           (y.num * x.den + x.num * y.den) * ((x.den * y.den : Nat) : Int)
    rw [Int.add_comm (x.num * y.den), Nat.mul_comm y.den x.den]
  zero_add := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (0 * x.den + x.num * 1) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp
  add_left_neg := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change ((-x.num) * x.den + x.num * x.den) * 1 = 0 * ((x.den * x.den : Nat) : Int)
    rw [Int.neg_mul, Int.add_left_neg]; simp
  mul_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * y.num * z.num) * ((x.den * (y.den * z.den) : Nat) : Int) =
           (x.num * (y.num * z.num)) * (((x.den * y.den) * z.den : Nat) : Int)
    simp only [Int.natCast_mul]; ac_rfl
  mul_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => ?_)
    apply Quotient.sound
    change (x.num * y.num) * ((y.den * x.den : Nat) : Int) = (y.num * x.num) * ((x.den * y.den : Nat) : Int)
    rw [Int.mul_comm x.num y.num, Nat.mul_comm y.den x.den]
  one_mul := by
    intro a; refine Quotient.inductionOn a (fun x => ?_)
    apply Quotient.sound
    change (1 * x.num) * x.den = x.num * ((1 * x.den : Nat) : Int)
    simp
  left_distrib := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z => ?_)
    apply Quotient.sound
    change (x.num * (y.num * z.den + z.num * y.den)) * (((x.den * y.den) * (x.den * z.den) : Nat) : Int) =
           ((x.num * y.num) * ((x.den * z.den : Nat) : Int) + (x.num * z.num) * ((x.den * y.den : Nat) : Int)) * ((x.den * (y.den * z.den) : Nat) : Int)
    simp only [Int.natCast_mul]
    rw [Int.mul_add, Int.add_mul, Int.add_mul]
    have t1 : x.num * (y.num * z.den) * (x.den * y.den * (x.den * z.den))
            = x.num * y.num * (x.den * z.den) * (x.den * (y.den * z.den)) := by ac_rfl
    have t2 : x.num * (z.num * y.den) * (x.den * y.den * (x.den * z.den))
            = x.num * z.num * (x.den * y.den) * (x.den * (y.den * z.den)) := by ac_rfl
    rw [t1, t2]
  le_refl := by
    intro a; refine Quotient.inductionOn a (fun x => Int.le_refl _)
  le_trans := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun x y z h1 h2 => ?_)
    change x.num * z.den ≤ z.num * x.den
    have h1' : x.num * y.den ≤ y.num * x.den := h1
    have h2' : y.num * z.den ≤ z.num * y.den := h2
    have hm1 := Int.mul_le_mul_of_nonneg_right h1' (Int.le_of_lt (Int.natCast_pos.mpr z.den_pos))
    have hm2 := Int.mul_le_mul_of_nonneg_right h2' (Int.le_of_lt (Int.natCast_pos.mpr x.den_pos))
    have hmid : y.num * x.den * z.den = y.num * z.den * x.den := by
      rw [Int.mul_assoc, Int.mul_comm (x.den : Int), ← Int.mul_assoc]
    rw [hmid] at hm1
    have htr := Int.le_trans hm1 hm2
    have hl : x.num * y.den * z.den = x.num * z.den * y.den := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    have hr : z.num * y.den * x.den = z.num * x.den * y.den := by
      rw [Int.mul_assoc, Int.mul_comm (y.den : Int), ← Int.mul_assoc]
    rw [hl, hr] at htr
    exact Int.le_of_mul_le_mul_right htr (Int.natCast_pos.mpr y.den_pos)
  le_antisymm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y h1 h2 => ?_)
    apply Quotient.sound
    exact Int.le_antisymm h1 h2
  le_total := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y => Int.le_total _ _)
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := by
    intro a b h c
    refine Quotient.inductionOn₃ a b c (fun x y z hxy => ?_) h
    change (z.num * x.den + x.num * z.den) * ((z.den * y.den : Nat) : Int) ≤
           (z.num * y.den + y.num * z.den) * ((z.den * x.den : Nat) : Int)
    have hxy' : x.num * y.den ≤ y.num * x.den := hxy
    simp only [Int.natCast_mul]
    rw [Int.add_mul, Int.add_mul]
    have heq : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by ac_rfl
    rw [heq]
    apply Int.add_le_add_left
    have hzz : (0 : Int) ≤ z.den * z.den := Int.le_of_lt (Int.mul_pos (Int.natCast_pos.mpr z.den_pos) (Int.natCast_pos.mpr z.den_pos))
    have hm := Int.mul_le_mul_of_nonneg_right hxy' hzz
    have hl : x.num * y.den * (z.den * z.den) = x.num * z.den * (z.den * y.den) := by ac_rfl
    have hr : y.num * x.den * (z.den * z.den) = y.num * z.den * (z.den * x.den) := by ac_rfl
    rw [hl, hr] at hm; exact hm
  mul_pos := by
    intro a b; refine Quotient.inductionOn₂ a b (fun x y hx hy => ?_)
    have hx' : 0 < x.num := by
      have h1 : ¬ (x.num * 1 ≤ 0 * x.den) := hx.2; omega
    have hy' : 0 < y.num := by
      have h1 : ¬ (y.num * 1 ≤ 0 * y.den) := hy.2; omega
    have hxy : 0 < x.num * y.num := Int.mul_pos hx' hy'
    constructor
    · change 0 * ((x.den * y.den : Nat) : Int) ≤ (x.num * y.num) * 1; omega
    · intro hle
      change (x.num * y.num) * 1 ≤ 0 * ((x.den * y.den : Nat) : Int) at hle; omega
  zero_lt_one := by
    constructor
    · change (0 : Int) * 1 ≤ 1 * 1; omega
    · intro h; change (1 : Int) * 1 ≤ 0 * 1 at h; omega
  archimedean := by
    intro a ha b
    refine Quotient.inductionOn₂ a b (fun x y hx => ?_) ha
    have hx' : 0 < x.num := by
      have h1 : ¬ (x.num * 1 ≤ 0 * x.den) := hx.2; omega
    -- Choose n = (y.num.toNat + 1) * x.den!
    -- Then n * x.num / x.den ≥ (y.num.toNat + 1) * x.num ≥ y.num + 1 > y.num / y.den!
    let n : Nat := (y.num.toNat + 1) * x.den
    refine ⟨n, ?_⟩
    rw [RatQ.natCast_eq]
    have hmul : y.num * ((1 * x.den : Nat) : Int) < ((n : Int) * x.num) * (y.den : Int) := by
      have h1 : (n : Int) = ((y.num.toNat : Int) + 1) * (x.den : Int) := by
        simp [n, Int.natCast_mul, Int.natCast_add]
      have hy_le : y.num ≤ (y.num.toNat : Int) := by omega
      have hxd : (0 : Int) < x.den := Int.natCast_pos.mpr x.den_pos
      have hyd : (1 : Int) ≤ y.den := by have := y.den_pos; omega
      have step1 : y.num * (x.den : Int) < ((y.num.toNat : Int) + 1) * (x.den : Int) :=
        Int.mul_lt_mul_of_pos_right (by omega) hxd
      have step2 : ((y.num.toNat : Int) + 1) * (x.den : Int) ≤
          (((y.num.toNat : Int) + 1) * (x.den : Int)) * (x.num * (y.den : Int)) := by
        have hpos : (0 : Int) ≤ ((y.num.toNat : Int) + 1) * (x.den : Int) := by omega
        have hge1 : (1 : Int) ≤ x.num * (y.den : Int) := by
          have := Int.mul_le_mul_of_nonneg_left hyd (by omega : (0 : Int) ≤ x.num); omega
        have := Int.mul_le_mul_of_nonneg_left hge1 hpos
        rw [Int.mul_one] at this; exact this
      simp only [Nat.one_mul]
      rw [h1, Int.mul_assoc]
      exact Int.lt_of_lt_of_le step1 step2
    constructor
    · exact Int.le_of_lt hmul
    · intro hle
      change ((n : Int) * x.num) * (y.den : Int) ≤ y.num * ((1 * x.den : Nat) : Int) at hle
      exact Int.not_le.mpr hmul hle

/-- Concrete instantiation of Problem 8 over the constructed rational numbers ℚ. -/
theorem akiyama_problem8_srs_rat {x y : RatQ} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → a n = 0 :=
  akiyama_problem8_srs hR ha

end ConcreteRat

section ConcreteReal

local notation "𝟎q" => ArchOrderedRing.zero (R := RatQ)
local notation "𝟏q" => ArchOrderedRing.one (R := RatQ)
local infixl:65 " +q " => ArchOrderedRing.add (R := RatQ)
local prefix:75 "−q" => ArchOrderedRing.neg (R := RatQ)
local infixl:70 " *q " => ArchOrderedRing.mul (R := RatQ)
local infix:50 " ≤q " => ArchOrderedRing.le (R := RatQ)
local infix:50 " <q " => ArchOrderedRing.lt (R := RatQ)

def RatQ.half (a : RatQ) : RatQ := a *q RatQ.mk 1 2 (by omega)

theorem RatQ.half_add_half (a : RatQ) : RatQ.half a +q RatQ.half a = a := by
  unfold RatQ.half
  rw [← ArchOrderedRing.left_distrib]
  have h1 : RatQ.mk 1 2 (by omega) +q RatQ.mk 1 2 (by omega) = 𝟏q := by
    apply Quotient.sound
    change (1 * 2 + 1 * 2) * 1 = 1 * ((2 * 2 : Nat) : Int); rfl
  rw [h1, mul_one]

theorem RatQ.half_pos {a : RatQ} (ha : 𝟎q <q a) : 𝟎q <q RatQ.half a := by
  unfold RatQ.half
  apply ArchOrderedRing.mul_pos ha
  constructor
  · change (0 : Int) * 2 ≤ 1 * 1; omega
  · intro h; change (1 : Int) * 1 ≤ 0 * 2 at h; omega

theorem RatQ.third_pos {a : RatQ} (ha : 𝟎q <q a) :
    ∃ c : RatQ, 𝟎q <q c ∧ (c +q c) +q c = a := by
  refine ⟨a *q RatQ.mk 1 3 (by omega), ?_, ?_⟩
  · apply ArchOrderedRing.mul_pos ha
    constructor
    · change (0 : Int) * 3 ≤ 1 * 1; omega
    · intro h; change (1 : Int) * 1 ≤ 0 * 3 at h; omega
  · rw [← ArchOrderedRing.left_distrib, ← ArchOrderedRing.left_distrib]
    have h1 : (RatQ.mk 1 3 (by omega) +q RatQ.mk 1 3 (by omega)) +q RatQ.mk 1 3 (by omega) = 𝟏q := by
      apply Quotient.sound
      change ((1 * 3 + 1 * 3) * 3 + 1 * ((3 * 3 : Nat) : Int)) * 1 = 1 * ((((3 * 3) * 3 : Nat) : Int))
      rfl
    rw [h1, mul_one]

theorem RatQ.exists_inv_pos {a : RatQ} (ha : 𝟎q <q a) :
    ∃ b : RatQ, 𝟎q <q b ∧ a *q b = 𝟏q := by
  refine Quotient.inductionOn a (fun x hx => ?_) ha
  have hxpos : 0 < x.num := by
    have h1 : ¬ (x.num * 1 ≤ 0 * x.den) := hx.2; omega
  refine ⟨RatQ.mk (x.den : Int) x.num.toNat (by omega), ?_, ?_⟩
  · constructor
    · change (0 : Int) * (x.num.toNat : Int) ≤ (x.den : Int) * 1
      have := x.den_pos; omega
    · intro h; change (x.den : Int) * 1 ≤ (0 : Int) * (x.num.toNat : Int) at h
      have := x.den_pos; omega
  · apply Quotient.sound
    change (x.num * (x.den : Int)) * 1 = 1 * ((x.den * x.num.toNat : Nat) : Int)
    simp only [Int.natCast_mul, Int.mul_one, Int.one_mul]
    have heq : (x.num.toNat : Int) = x.num := by omega
    rw [heq, Int.mul_comm]

def RatQ.inBand (x ε : RatQ) : Prop := (−qε) <q x ∧ x <q ε

theorem RatQ.inBand_zero {ε : RatQ} (hε : 𝟎q <q ε) : RatQ.inBand 𝟎q ε := by
  refine ⟨?_, hε⟩
  have := neg_lt_neg hε
  rw [neg_zero] at this; exact this

theorem RatQ.inBand_neg {x ε : RatQ} (h : RatQ.inBand x ε) : RatQ.inBand (−qx) ε := by
  refine ⟨?_, ?_⟩
  · exact neg_lt_neg h.2
  · have := neg_lt_neg h.1; rw [neg_neg] at this; exact this

theorem RatQ.inBand_add {x y ε₁ ε₂ : RatQ} (h1 : RatQ.inBand x ε₁) (h2 : RatQ.inBand y ε₂) :
    RatQ.inBand (x +q y) (ε₁ +q ε₂) := by
  refine ⟨?_, add_lt_add h1.2 h2.2⟩
  rw [neg_add]; exact add_lt_add h1.1 h2.1

theorem RatQ.inBand_mul_bound {x y M ε : RatQ} (hM : 𝟎q <q M)
    (hx : RatQ.inBand x M) (hy : RatQ.inBand y ε) :
    RatQ.inBand (x *q y) (M *q ε) := by
  by_cases hxp : 𝟎q ≤q x
  · by_cases hyp : 𝟎q ≤q y
    · refine ⟨?_, ?_⟩
      · have hpos : 𝟎q ≤q x *q y := mul_nonneg hxp hyp
        have hε : 𝟎q <q ε := lt_of_le_of_lt hyp hy.2
        have hMε := ArchOrderedRing.mul_pos hM hε
        have hneg := neg_lt_neg hMε; rw [neg_zero] at hneg
        exact lt_of_lt_of_le hneg hpos
      · have h1 := mul_le_mul_of_nonneg_left (le_of_lt hy.2) hxp
        have hε : 𝟎q <q ε := lt_of_le_of_lt hyp hy.2
        have h2 := mul_lt_mul_of_pos_right hx.2 hε
        exact lt_of_le_of_lt h1 h2
    · have hyneg : y <q 𝟎q := lt_of_not_le hyp
      have hny : 𝟎q <q −qy := by have := neg_lt_neg hyneg; rw [neg_zero] at this; exact this
      have hny_lt : −qy <q ε := by have := neg_lt_neg hy.1; rw [neg_neg] at this; exact this
      have hε : 𝟎q <q ε := lt_trans hny hny_lt
      have h1 : x *q (−qy) <q M *q ε := by
        have ha := mul_le_mul_of_nonneg_left (le_of_lt hny_lt) hxp
        have hb := mul_lt_mul_of_pos_right hx.2 hε
        exact lt_of_le_of_lt ha hb
      rw [mul_neg] at h1
      refine ⟨?_, ?_⟩
      · have := neg_lt_neg h1; rw [neg_neg] at this; exact this
      · have hle : x *q y ≤q 𝟎q := by
          have := mul_nonneg hxp (le_of_lt hny); rw [mul_neg] at this
          have h2 := neg_le_neg this; rw [neg_neg, neg_zero] at h2; exact h2
        exact lt_of_le_of_lt hle (ArchOrderedRing.mul_pos hM hε)
  · have hxneg : x <q 𝟎q := lt_of_not_le hxp
    have hnx : 𝟎q <q −qx := by have := neg_lt_neg hxneg; rw [neg_zero] at this; exact this
    have hnx_lt : −qx <q M := by have := neg_lt_neg hx.1; rw [neg_neg] at this; exact this
    have hneg_in : RatQ.inBand ((−qx) *q y) (M *q ε) := by
      by_cases hyp : 𝟎q ≤q y
      · have hε : 𝟎q <q ε := lt_of_le_of_lt hyp hy.2
        refine ⟨?_, ?_⟩
        · have hpos : 𝟎q ≤q (−qx) *q y := mul_nonneg (le_of_lt hnx) hyp
          have hneg := neg_lt_neg (ArchOrderedRing.mul_pos hM hε); rw [neg_zero] at hneg
          exact lt_of_lt_of_le hneg hpos
        · have h1 := mul_le_mul_of_nonneg_left (le_of_lt hy.2) (le_of_lt hnx)
          have h2 := mul_lt_mul_of_pos_right hnx_lt hε
          exact lt_of_le_of_lt h1 h2
      · have hyneg : y <q 𝟎q := lt_of_not_le hyp
        have hny : 𝟎q <q −qy := by have := neg_lt_neg hyneg; rw [neg_zero] at this; exact this
        have hny_lt : −qy <q ε := by have := neg_lt_neg hy.1; rw [neg_neg] at this; exact this
        have hε : 𝟎q <q ε := lt_trans hny hny_lt
        have h1 : (−qx) *q (−qy) <q M *q ε := by
          have ha := mul_le_mul_of_nonneg_left (le_of_lt hny_lt) (le_of_lt hnx)
          have hb := mul_lt_mul_of_pos_right hnx_lt hε
          exact lt_of_le_of_lt ha hb
        rw [mul_neg] at h1
        refine ⟨?_, ?_⟩
        · have := neg_lt_neg h1; rw [neg_neg] at this; exact this
        · have hle : (−qx) *q y ≤q 𝟎q := by
            have := mul_nonneg (le_of_lt hnx) (le_of_lt hny); rw [mul_neg] at this
            have h2 := neg_le_neg this; rw [neg_neg, neg_zero] at h2; exact h2
          exact lt_of_le_of_lt hle (ArchOrderedRing.mul_pos hM hε)
    rw [neg_mul] at hneg_in
    have h2 := RatQ.inBand_neg hneg_in
    rw [neg_neg] at h2; exact h2

def IsCauchy (f : Nat → RatQ) : Prop :=
  ∀ ε : RatQ, 𝟎q <q ε → ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → RatQ.inBand (f m +q (−q(f n))) ε

structure PreReal where
  seq : Nat → RatQ
  cauchy : IsCauchy seq

def PreReal.equiv (f g : PreReal) : Prop :=
  ∀ ε : RatQ, 𝟎q <q ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → RatQ.inBand (f.seq n +q (−q(g.seq n))) ε

theorem PreReal.bounded (f : PreReal) : ∃ M : RatQ, 𝟎q <q M ∧ ∀ n : Nat, RatQ.inBand (f.seq n) M := by
  obtain ⟨N, hN⟩ := f.cauchy 𝟏q ArchOrderedRing.zero_lt_one
  -- Find M > 0 bounding f 0, ..., f N, then M + 1 bounds all n!
  have hfin : ∀ k : Nat, ∃ B : RatQ, 𝟎q <q B ∧ ∀ i : Nat, i ≤ k → RatQ.inBand (f.seq i) B := by
    intro k
    induction k with
    | zero =>
      -- Pick B > 0 with -B < f 0 < B
      by_cases h0 : 𝟎q ≤q f.seq 0
      · refine ⟨f.seq 0 +q 𝟏q, ?_, fun i hi => ?_⟩
        · have := add_lt_add_of_le_of_lt h0 ArchOrderedRing.zero_lt_one
          rw [ArchOrderedRing.zero_add] at this; exact this
        · have : i = 0 := (by omega); rw [this]
          refine ⟨?_, ?_⟩
          · have hpos : 𝟎q <q f.seq 0 +q 𝟏q := by
              have := add_lt_add_of_le_of_lt h0 ArchOrderedRing.zero_lt_one
              rw [ArchOrderedRing.zero_add] at this; exact this
            have hneg := neg_lt_neg hpos; rw [neg_zero] at hneg
            exact lt_of_lt_of_le hneg h0
          · have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := RatQ)) (f.seq 0)
            rw [add_zero] at this; exact this
      · have hneg0 : f.seq 0 <q 𝟎q := lt_of_not_le h0
        have hpos0 : 𝟎q <q −q(f.seq 0) := by have := neg_lt_neg hneg0; rw [neg_zero] at this; exact this
        refine ⟨(−q(f.seq 0)) +q 𝟏q, ?_, fun i hi => ?_⟩
        · have := add_lt_add hpos0 ArchOrderedRing.zero_lt_one
          rw [ArchOrderedRing.zero_add] at this; exact this
        · have : i = 0 := (by omega); rw [this]
          refine ⟨?_, ?_⟩
          · have h1 : −q(f.seq 0) <q (−q(f.seq 0)) +q 𝟏q := by
              have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := RatQ)) (−q(f.seq 0))
              rw [add_zero] at this; exact this
            have h2 := neg_lt_neg h1; rw [neg_neg] at h2; exact h2
          · have hpos : 𝟎q <q (−q(f.seq 0)) +q 𝟏q := by
              have := add_lt_add hpos0 ArchOrderedRing.zero_lt_one
              rw [ArchOrderedRing.zero_add] at this; exact this
            exact lt_trans hneg0 hpos
    | succ k ih =>
      obtain ⟨B, hBpos, hB⟩ := ih
      -- Pick B' > B that also bounds f (k + 1)
      have h1 : ∃ C : RatQ, 𝟎q <q C ∧ RatQ.inBand (f.seq (k + 1)) C := by
        by_cases h0 : 𝟎q ≤q f.seq (k + 1)
        · refine ⟨f.seq (k + 1) +q 𝟏q, ?_, ?_, ?_⟩
          · have := add_lt_add_of_le_of_lt h0 ArchOrderedRing.zero_lt_one
            rw [ArchOrderedRing.zero_add] at this; exact this
          · have hpos : 𝟎q <q f.seq (k + 1) +q 𝟏q := by
              have := add_lt_add_of_le_of_lt h0 ArchOrderedRing.zero_lt_one
              rw [ArchOrderedRing.zero_add] at this; exact this
            have hneg := neg_lt_neg hpos; rw [neg_zero] at hneg
            exact lt_of_lt_of_le hneg h0
          · have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := RatQ)) (f.seq (k + 1))
            rw [add_zero] at this; exact this
        · have hneg0 : f.seq (k + 1) <q 𝟎q := lt_of_not_le h0
          have hpos0 : 𝟎q <q −q(f.seq (k + 1)) := by have := neg_lt_neg hneg0; rw [neg_zero] at this; exact this
          refine ⟨(−q(f.seq (k + 1))) +q 𝟏q, ?_, ?_, ?_⟩
          · have := add_lt_add hpos0 ArchOrderedRing.zero_lt_one
            rw [ArchOrderedRing.zero_add] at this; exact this
          · have h1 : −q(f.seq (k + 1)) <q (−q(f.seq (k + 1))) +q 𝟏q := by
              have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := RatQ)) (−q(f.seq (k + 1)))
              rw [add_zero] at this; exact this
            have h2 := neg_lt_neg h1; rw [neg_neg] at h2; exact h2
          · have hpos : 𝟎q <q (−q(f.seq (k + 1))) +q 𝟏q := by
              have := add_lt_add hpos0 ArchOrderedRing.zero_lt_one
              rw [ArchOrderedRing.zero_add] at this; exact this
            exact lt_trans hneg0 hpos
      obtain ⟨C, hCpos, hC⟩ := h1
      refine ⟨B +q C, by have := add_lt_add hBpos hCpos; rw [ArchOrderedRing.zero_add] at this; exact this, fun i hi => ?_⟩
      by_cases hik : i ≤ k
      · have hBi := hB i hik
        have hBlt : B <q B +q C := by have := add_lt_add_left hCpos B; rw [add_zero] at this; exact this
        exact ⟨lt_trans (neg_lt_neg hBlt) hBi.1, lt_trans hBi.2 hBlt⟩
      · have : i = k + 1 := (by omega); rw [this]
        have hClt : C <q B +q C := by have := add_lt_add_right hBpos C; rw [ArchOrderedRing.zero_add] at this; exact this
        exact ⟨lt_trans (neg_lt_neg hClt) hC.1, lt_trans hC.2 hClt⟩
  obtain ⟨B, hBpos, hB⟩ := hfin N
  refine ⟨B +q 𝟏q, by have := add_lt_add hBpos ArchOrderedRing.zero_lt_one; rw [ArchOrderedRing.zero_add] at this; exact this, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hBn := hB n hn
    have hBlt : B <q B +q 𝟏q := by have := add_lt_add_left (ArchOrderedRing.zero_lt_one (R := RatQ)) B; rw [add_zero] at this; exact this
    exact ⟨lt_trans (neg_lt_neg hBlt) hBn.1, lt_trans hBn.2 hBlt⟩
  · have h1 := hN n N (by omega) (Nat.le_refl N)
    have h2 := hB N (Nat.le_refl N)
    have hsum := RatQ.inBand_add h2 h1
    have heq : f.seq N +q (f.seq n +q (−q(f.seq N))) = f.seq n := by
      rw [ArchOrderedRing.add_comm (f.seq n), ← ArchOrderedRing.add_assoc, add_right_neg, ArchOrderedRing.zero_add]
    rw [heq] at hsum; exact hsum

theorem PreReal.equiv_refl (f : PreReal) : PreReal.equiv f f := by
  intro ε hε; refine ⟨0, fun n _ => ?_⟩
  rw [add_right_neg]; exact RatQ.inBand_zero hε

theorem PreReal.equiv_symm {f g : PreReal} (h : PreReal.equiv f g) : PreReal.equiv g f := by
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h1 := RatQ.inBand_neg (hN n hn)
  rw [neg_add, neg_neg, ArchOrderedRing.add_comm] at h1
  exact h1

theorem PreReal.equiv_trans {f g h : PreReal} (h1 : PreReal.equiv f g) (h2 : PreReal.equiv g h) :
    PreReal.equiv f h := by
  intro ε hε
  obtain ⟨N1, hN1⟩ := h1 (RatQ.half ε) (RatQ.half_pos hε)
  obtain ⟨N2, hN2⟩ := h2 (RatQ.half ε) (RatQ.half_pos hε)
  refine ⟨max N1 N2, fun n hn => ?_⟩
  have hs := RatQ.inBand_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
  rw [RatQ.half_add_half] at hs
  have heq : (f.seq n +q (−q(g.seq n))) +q (g.seq n +q (−q(h.seq n))) = f.seq n +q (−q(h.seq n)) := by
    rw [ArchOrderedRing.add_assoc (f.seq n), ← ArchOrderedRing.add_assoc (−q(g.seq n)),
        ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
  rw [heq] at hs; exact hs

instance PreReal.setoid : Setoid PreReal where
  r := PreReal.equiv
  iseqv := ⟨PreReal.equiv_refl, PreReal.equiv_symm, PreReal.equiv_trans⟩

/-- The real numbers ℝ constructed as Cauchy sequences of ℚ modulo null sequences. -/
def Real : Type := Quotient PreReal.setoid

def PreReal.const (q : RatQ) : PreReal where
  seq := fun _ => q
  cauchy := fun ε hε => ⟨0, fun _ _ _ _ => by rw [add_right_neg]; exact RatQ.inBand_zero hε⟩

def PreReal.add (f g : PreReal) : PreReal where
  seq := fun n => f.seq n +q g.seq n
  cauchy := fun ε hε => by
    obtain ⟨N1, hN1⟩ := f.cauchy (RatQ.half ε) (RatQ.half_pos hε)
    obtain ⟨N2, hN2⟩ := g.cauchy (RatQ.half ε) (RatQ.half_pos hε)
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have hs := RatQ.inBand_add
      (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
      (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [RatQ.half_add_half] at hs
    have heq : (f.seq m +q (−q(f.seq n))) +q (g.seq m +q (−q(g.seq n)))
        = (f.seq m +q g.seq m) +q (−q(f.seq n +q g.seq n)) := by
      rw [neg_add, ArchOrderedRing.add_assoc (f.seq m), ArchOrderedRing.add_assoc (f.seq m)]
      congr 1
      rw [← ArchOrderedRing.add_assoc (−q(f.seq n)), ArchOrderedRing.add_comm (−q(f.seq n)) (g.seq m),
          ArchOrderedRing.add_assoc]
    rw [heq] at hs; exact hs

def PreReal.neg (f : PreReal) : PreReal where
  seq := fun n => −q(f.seq n)
  cauchy := fun ε hε => by
    obtain ⟨N, hN⟩ := f.cauchy ε hε
    refine ⟨N, fun m n hm hn => ?_⟩
    have h1 := RatQ.inBand_neg (hN m n hm hn)
    rw [neg_add] at h1; exact h1

def PreReal.mul (f g : PreReal) : PreReal where
  seq := fun n => f.seq n *q g.seq n
  cauchy := fun ε hε => by
    obtain ⟨Mf, hMf, hfb⟩ := f.bounded
    obtain ⟨Mg, hMg, hgb⟩ := g.bounded
    obtain ⟨iMf, hiMf, hMf_inv⟩ := RatQ.exists_inv_pos hMf
    obtain ⟨iMg, hiMg, hMg_inv⟩ := RatQ.exists_inv_pos hMg
    have hε1 : 𝟎q <q RatQ.half ε *q iMf := ArchOrderedRing.mul_pos (RatQ.half_pos hε) hiMf
    have hε2 : 𝟎q <q RatQ.half ε *q iMg := ArchOrderedRing.mul_pos (RatQ.half_pos hε) hiMg
    obtain ⟨N1, hN1⟩ := g.cauchy _ hε1
    obtain ⟨N2, hN2⟩ := f.cauchy _ hε2
    refine ⟨max N1 N2, fun m n hm hn => ?_⟩
    have t1 := RatQ.inBand_mul_bound hMf (hfb m) (hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn))
    have t2 := RatQ.inBand_mul_bound hMg (hgb n) (hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn))
    have hm1 : Mf *q (RatQ.half ε *q iMf) = RatQ.half ε := by
      rw [ArchOrderedRing.mul_comm (RatQ.half ε), ← ArchOrderedRing.mul_assoc, hMf_inv, ArchOrderedRing.one_mul]
    have hm2 : Mg *q (RatQ.half ε *q iMg) = RatQ.half ε := by
      rw [ArchOrderedRing.mul_comm (RatQ.half ε), ← ArchOrderedRing.mul_assoc, hMg_inv, ArchOrderedRing.one_mul]
    rw [hm1] at t1; rw [hm2] at t2
    have hsum := RatQ.inBand_add t1 t2
    rw [RatQ.half_add_half] at hsum
    have heq : f.seq m *q (g.seq m +q (−q(g.seq n))) +q g.seq n *q (f.seq m +q (−q(f.seq n)))
        = f.seq m *q g.seq m +q (−q(f.seq n *q g.seq n)) := by
      rw [ArchOrderedRing.left_distrib, ArchOrderedRing.left_distrib, mul_neg, mul_neg,
          ArchOrderedRing.mul_comm (g.seq n) (f.seq m), ArchOrderedRing.mul_comm (g.seq n) (f.seq n),
          ArchOrderedRing.add_assoc (f.seq m *q g.seq m), ← ArchOrderedRing.add_assoc (−q(f.seq m *q g.seq n)),
          ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    rw [heq] at hsum; exact hsum

def PreReal.lt (f g : PreReal) : Prop :=
  ∃ ε : RatQ, 𝟎q <q ε ∧ ∃ N : Nat, ∀ n : Nat, N ≤ n → f.seq n +q ε <q g.seq n

def PreReal.le (f g : PreReal) : Prop := ¬ PreReal.lt g f

theorem PreReal.lt_well_def {f₁ g₁ f₂ g₂ : PreReal} (hf : PreReal.equiv f₁ f₂) (hg : PreReal.equiv g₁ g₂)
    (hlt : PreReal.lt f₁ g₁) : PreReal.lt f₂ g₂ := by
  obtain ⟨ε, hε, N0, hN0⟩ := hlt
  obtain ⟨c, hc, h3c⟩ := RatQ.third_pos hε
  obtain ⟨N1, hN1⟩ := hf c hc
  obtain ⟨N2, hN2⟩ := hg c hc
  refine ⟨c, hc, max N0 (max N1 N2), fun n hn => ?_⟩
  have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1 := (hN1 n (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).1
  have h2 := (hN2 n (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hn))).2
  -- From h1: -c < f1 - f2 => f2 < f1 + c
  have hf2 : f₂.seq n <q f₁.seq n +q c := by
    have := add_lt_add_right h1 (f₂.seq n +q c)
    have hl : (−qc) +q (f₂.seq n +q c) = f₂.seq n := by
      rw [ArchOrderedRing.add_comm (f₂.seq n), ← ArchOrderedRing.add_assoc,
          ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    have hr : (f₁.seq n +q (−q(f₂.seq n))) +q (f₂.seq n +q c) = f₁.seq n +q c := by
      rw [ArchOrderedRing.add_assoc (f₁.seq n), ← ArchOrderedRing.add_assoc (−q(f₂.seq n)),
          ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    rw [hl, hr] at this; exact this
  -- From h2: g1 - g2 < c => g1 < g2 + c
  have hg1 : g₁.seq n <q g₂.seq n +q c := by
    have := add_lt_add_right h2 (g₂.seq n)
    rw [ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero, ArchOrderedRing.add_comm c] at this
    exact this
  -- Combine: f2 + c < f1 + c + c; add c: f2 + c + c < f1 + 3c = f1 + ε < g1 < g2 + c => f2 + c < g2!
  have hcomb : (f₂.seq n +q c) +q c <q g₂.seq n +q c := by
    have ha : (f₂.seq n +q c) +q c <q (f₁.seq n +q c) +q c +q c :=
      add_lt_add_right (add_lt_add_right hf2 c) c
    have heq : (f₁.seq n +q c) +q c +q c = f₁.seq n +q ε := by
      rw [ArchOrderedRing.add_assoc (f₁.seq n), ArchOrderedRing.add_assoc (f₁.seq n), h3c]
    rw [heq] at ha
    exact lt_trans (lt_trans ha h0) hg1
  have hsub := add_lt_add_right hcomb (−qc)
  rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero,
      ArchOrderedRing.add_assoc, add_right_neg, add_zero] at hsub
  exact hsub

def Real.zero : Real := Quotient.mk PreReal.setoid (PreReal.const 𝟎q)
def Real.one : Real := Quotient.mk PreReal.setoid (PreReal.const 𝟏q)

def Real.add : Real → Real → Real :=
  Quotient.lift₂ (fun f g => Quotient.mk PreReal.setoid (PreReal.add f g)) (by
    intro f₁ g₁ f₂ g₂ hf hg
    apply Quotient.sound
    intro ε hε
    obtain ⟨N1, hN1⟩ := hf (RatQ.half ε) (RatQ.half_pos hε)
    obtain ⟨N2, hN2⟩ := hg (RatQ.half ε) (RatQ.half_pos hε)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have hs := RatQ.inBand_add (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)) (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    rw [RatQ.half_add_half] at hs
    have heq : (f₁.seq n +q (−q(f₂.seq n))) +q (g₁.seq n +q (−q(g₂.seq n)))
        = (f₁.seq n +q g₁.seq n) +q (−q(f₂.seq n +q g₂.seq n)) := by
      rw [neg_add, ArchOrderedRing.add_assoc (f₁.seq n), ArchOrderedRing.add_assoc (f₁.seq n)]
      congr 1
      rw [← ArchOrderedRing.add_assoc (−q(f₂.seq n)), ArchOrderedRing.add_comm (−q(f₂.seq n)) (g₁.seq n),
          ArchOrderedRing.add_assoc]
    rw [heq] at hs; exact hs)

def Real.neg : Real → Real :=
  Quotient.lift (fun f => Quotient.mk PreReal.setoid (PreReal.neg f)) (by
    intro f₁ f₂ hf
    apply Quotient.sound
    intro ε hε
    obtain ⟨N, hN⟩ := hf ε hε
    refine ⟨N, fun n hn => ?_⟩
    have h1 := RatQ.inBand_neg (hN n hn)
    rw [neg_add] at h1; exact h1)

def Real.mul : Real → Real → Real :=
  Quotient.lift₂ (fun f g => Quotient.mk PreReal.setoid (PreReal.mul f g)) (by
    intro f₁ g₁ f₂ g₂ hf hg
    apply Quotient.sound
    intro ε hε
    obtain ⟨Mf, hMf, hfb⟩ := f₁.bounded
    obtain ⟨Mg, hMg, hgb⟩ := g₂.bounded
    obtain ⟨iMf, hiMf, hMf_inv⟩ := RatQ.exists_inv_pos hMf
    obtain ⟨iMg, hiMg, hMg_inv⟩ := RatQ.exists_inv_pos hMg
    obtain ⟨N1, hN1⟩ := hg (RatQ.half ε *q iMf) (ArchOrderedRing.mul_pos (RatQ.half_pos hε) hiMf)
    obtain ⟨N2, hN2⟩ := hf (RatQ.half ε *q iMg) (ArchOrderedRing.mul_pos (RatQ.half_pos hε) hiMg)
    refine ⟨max N1 N2, fun n hn => ?_⟩
    have t1 := RatQ.inBand_mul_bound hMf (hfb n) (hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn))
    have t2 := RatQ.inBand_mul_bound hMg (hgb n) (hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn))
    have hm1 : Mf *q (RatQ.half ε *q iMf) = RatQ.half ε := by
      rw [ArchOrderedRing.mul_comm (RatQ.half ε), ← ArchOrderedRing.mul_assoc, hMf_inv, ArchOrderedRing.one_mul]
    have hm2 : Mg *q (RatQ.half ε *q iMg) = RatQ.half ε := by
      rw [ArchOrderedRing.mul_comm (RatQ.half ε), ← ArchOrderedRing.mul_assoc, hMg_inv, ArchOrderedRing.one_mul]
    rw [hm1] at t1; rw [hm2] at t2
    have hsum := RatQ.inBand_add t1 t2
    rw [RatQ.half_add_half] at hsum
    have heq : f₁.seq n *q (g₁.seq n +q (−q(g₂.seq n))) +q g₂.seq n *q (f₁.seq n +q (−q(f₂.seq n)))
        = f₁.seq n *q g₁.seq n +q (−q(f₂.seq n *q g₂.seq n)) := by
      rw [ArchOrderedRing.left_distrib, ArchOrderedRing.left_distrib, mul_neg, mul_neg,
          ArchOrderedRing.mul_comm (g₂.seq n) (f₁.seq n), ArchOrderedRing.mul_comm (g₂.seq n) (f₂.seq n),
          ArchOrderedRing.add_assoc (f₁.seq n *q g₁.seq n), ← ArchOrderedRing.add_assoc (−q(f₁.seq n *q g₂.seq n)),
          ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    rw [heq] at hsum; exact hsum)

def Real.lt : Real → Real → Prop :=
  Quotient.lift₂ PreReal.lt (fun _ _ _ _ hf hg =>
    propext ⟨PreReal.lt_well_def hf hg, PreReal.lt_well_def (PreReal.equiv_symm hf) (PreReal.equiv_symm hg)⟩)

def Real.le (a b : Real) : Prop := ¬ Real.lt b a

theorem PreReal.lt_asymm {f g : PreReal} (h1 : PreReal.lt f g) (h2 : PreReal.lt g f) : False := by
  obtain ⟨ε₁, hε₁, N1, hN1⟩ := h1
  obtain ⟨ε₂, hε₂, N2, hN2⟩ := h2
  let n := max N1 N2
  have ha := hN1 n (Nat.le_max_left _ _)
  have hb := hN2 n (Nat.le_max_right _ _)
  have hsum := add_lt_add ha hb
  have heq : (f.seq n +q ε₁) +q (g.seq n +q ε₂) = (f.seq n +q g.seq n) +q (ε₁ +q ε₂) := by
    rw [ArchOrderedRing.add_assoc (f.seq n), ArchOrderedRing.add_assoc (f.seq n)]
    congr 1
    rw [← ArchOrderedRing.add_assoc ε₁, ArchOrderedRing.add_comm ε₁ (g.seq n), ArchOrderedRing.add_assoc]
  rw [heq, ArchOrderedRing.add_comm (g.seq n) (f.seq n)] at hsum
  have hpos := add_lt_add hε₁ hε₂
  rw [ArchOrderedRing.zero_add] at hpos
  have hlt := add_lt_add_left hpos (f.seq n +q g.seq n)
  rw [add_zero] at hlt
  exact lt_irrefl _ (lt_trans hlt hsum)

theorem PreReal.equiv_of_not_lt {f g : PreReal} (h1 : ¬ PreReal.lt f g) (h2 : ¬ PreReal.lt g f) :
    PreReal.equiv f g := by
  intro ε hε
  obtain ⟨c, hc, h3c⟩ := RatQ.third_pos hε
  obtain ⟨Nf, hNf⟩ := f.cauchy c hc
  obtain ⟨Ng, hNg⟩ := g.cauchy c hc
  refine ⟨max Nf Ng, fun n hn => ?_⟩
  constructor
  · apply lt_of_not_le
    intro hbad
    -- f n - g n ≤ -ε => g n - f n ≥ ε => ∀ m ≥ max Nf Ng, g m - f m > c => PreReal.lt f g!
    apply h1
    refine ⟨c, hc, max Nf Ng, fun m hm => ?_⟩
    have hfm := (hNf n m (Nat.le_trans (Nat.le_max_left _ _) hn) (Nat.le_trans (Nat.le_max_left _ _) hm)).1
    have hgm := (hNg m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)).1
    -- f n - g n ≤ -(c+c+c), f n - f m > -c, g m - g n > -c => f m + c < g m!
    have hsum1 := add_lt_add hfm hgm
    have hle1 : (f.seq n +q (−q(g.seq n))) ≤q −q((c +q c) +q c) := by rw [h3c]; exact hbad
    -- We want f m + c < g m, i.e., 0 < g m - f m - c
    -- Note: (g m - f m) = (g m - g n) + (f n - f m) - (f n - g n) > -c + -c + 3c = c!
    have hid : (g.seq m +q (−q(g.seq n))) +q (f.seq n +q (−q(f.seq m))) +q (−q(f.seq n +q (−q(g.seq n))))
        = g.seq m +q (−q(f.seq m)) := by
      rw [neg_add, neg_neg]
      calc (g.seq m +q (−q(g.seq n))) +q (f.seq n +q (−q(f.seq m))) +q ((−q(f.seq n)) +q g.seq n)
          = (g.seq m +q (−q(g.seq n))) +q (((f.seq n +q (−q(f.seq m))) +q (−q(f.seq n))) +q g.seq n) := by
              rw [ArchOrderedRing.add_assoc (g.seq m +q _), ← ArchOrderedRing.add_assoc (f.seq n +q _)]
        _ = (g.seq m +q (−q(g.seq n))) +q ((−q(f.seq m)) +q g.seq n) := by
              rw [ArchOrderedRing.add_comm (f.seq n) (−q(f.seq m)), ArchOrderedRing.add_assoc (−q(f.seq m)),
                  add_right_neg, add_zero]
        _ = g.seq m +q (((−q(g.seq n)) +q g.seq n) +q (−q(f.seq m))) := by
              rw [ArchOrderedRing.add_assoc (g.seq m), ArchOrderedRing.add_comm (−q(f.seq m)) (g.seq n),
                  ← ArchOrderedRing.add_assoc (−q(g.seq n))]
        _ = g.seq m +q (−q(f.seq m)) := by rw [ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    have hge3 : (c +q c) +q c ≤q −q(f.seq n +q (−q(g.seq n))) := by
      have := neg_le_neg hle1; rw [neg_neg] at this; exact this
    have hgt : ((−qc) +q (−qc)) +q ((c +q c) +q c) <q g.seq m +q (−q(f.seq m)) := by
      rw [← hid]
      exact add_lt_add_of_lt_of_le (by rw [ArchOrderedRing.add_comm (g.seq m +q _)]; exact hsum1) hge3
    have hsimp : ((−qc) +q (−qc)) +q ((c +q c) +q c) = c := by
      rw [← neg_add, ← ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    rw [hsimp] at hgt
    have hadd := add_lt_add_left hgt (f.seq m)
    rw [ArchOrderedRing.add_comm (g.seq m), ← ArchOrderedRing.add_assoc, add_right_neg, ArchOrderedRing.zero_add] at hadd
    exact hadd
  · apply lt_of_not_le
    intro hbad
    apply h2
    refine ⟨c, hc, max Nf Ng, fun m hm => ?_⟩
    have hfm := (hNf m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)).1
    have hgm := (hNg n m (Nat.le_trans (Nat.le_max_right _ _) hn) (Nat.le_trans (Nat.le_max_right _ _) hm)).1
    have hsum1 := add_lt_add hfm hgm
    have hge3 : (c +q c) +q c ≤q f.seq n +q (−q(g.seq n)) := by rw [h3c]; exact hbad
    have hid : (f.seq m +q (−q(f.seq n))) +q (g.seq n +q (−q(g.seq m))) +q (f.seq n +q (−q(g.seq n)))
        = f.seq m +q (−q(g.seq m)) := by
      calc (f.seq m +q (−q(f.seq n))) +q (g.seq n +q (−q(g.seq m))) +q (f.seq n +q (−q(g.seq n)))
          = (f.seq m +q (−q(f.seq n))) +q (((g.seq n +q (−q(g.seq m))) +q (−q(g.seq n))) +q f.seq n) := by
              rw [ArchOrderedRing.add_comm (f.seq n) (−q(g.seq n)), ArchOrderedRing.add_assoc (f.seq m +q _),
                  ← ArchOrderedRing.add_assoc (g.seq n +q _)]
        _ = (f.seq m +q (−q(f.seq n))) +q ((−q(g.seq m)) +q f.seq n) := by
              rw [ArchOrderedRing.add_comm (g.seq n) (−q(g.seq m)), ArchOrderedRing.add_assoc (−q(g.seq m)),
                  add_right_neg, add_zero]
        _ = f.seq m +q (((−q(f.seq n)) +q f.seq n) +q (−q(g.seq m))) := by
              rw [ArchOrderedRing.add_assoc (f.seq m), ArchOrderedRing.add_comm (−q(g.seq m)) (f.seq n),
                  ← ArchOrderedRing.add_assoc (−q(f.seq n))]
        _ = f.seq m +q (−q(g.seq m)) := by rw [ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    have hgt : ((−qc) +q (−qc)) +q ((c +q c) +q c) <q f.seq m +q (−q(g.seq m)) := by
      rw [← hid]
      exact add_lt_add_of_lt_of_le hsum1 hge3
    have hsimp : ((−qc) +q (−qc)) +q ((c +q c) +q c) = c := by
      rw [← neg_add, ← ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add]
    rw [hsimp] at hgt
    have hadd := add_lt_add_left hgt (g.seq m)
    rw [ArchOrderedRing.add_comm (f.seq m), ← ArchOrderedRing.add_assoc, add_right_neg, ArchOrderedRing.zero_add] at hadd
    exact hadd

theorem Real.natCast_eq (n : Nat) :
    @Nat.rec (fun _ => Real) Real.zero (fun _ acc => Real.add acc Real.one) n =
      Quotient.mk PreReal.setoid (PreReal.const (ofNatR (R := RatQ) n)) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Real.add (@Nat.rec (fun _ => Real) Real.zero (fun _ acc => Real.add acc Real.one) k) Real.one = _
    rw [ih]
    apply Quotient.sound
    exact PreReal.equiv_refl _

instance : ArchOrderedRing Real where
  zero := Real.zero
  one := Real.one
  add := Real.add
  neg := Real.neg
  mul := Real.mul
  le := Real.le
  lt := Real.lt
  add_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand (((f.seq n +q g.seq n) +q h.seq n) +q (−q(f.seq n +q (g.seq n +q h.seq n)))) ε
    rw [ArchOrderedRing.add_assoc (f.seq n) (g.seq n) (h.seq n), add_right_neg]; exact RatQ.inBand_zero hε
  add_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand ((f.seq n +q g.seq n) +q (−q(g.seq n +q f.seq n))) ε
    rw [ArchOrderedRing.add_comm (f.seq n), add_right_neg]; exact RatQ.inBand_zero hε
  zero_add := by
    intro a; refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand ((𝟎q +q f.seq n) +q (−q(f.seq n))) ε
    rw [ArchOrderedRing.zero_add, add_right_neg]; exact RatQ.inBand_zero hε
  add_left_neg := by
    intro a; refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand (((−q(f.seq n)) +q f.seq n) +q (−q𝟎q)) ε
    rw [ArchOrderedRing.add_left_neg (f.seq n), neg_zero, ArchOrderedRing.zero_add]; exact RatQ.inBand_zero hε
  mul_assoc := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand (((f.seq n *q g.seq n) *q h.seq n) +q (−q(f.seq n *q (g.seq n *q h.seq n)))) ε
    rw [ArchOrderedRing.mul_assoc, add_right_neg]; exact RatQ.inBand_zero hε
  mul_comm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand ((f.seq n *q g.seq n) +q (−q(g.seq n *q f.seq n))) ε
    rw [ArchOrderedRing.mul_comm (f.seq n), add_right_neg]; exact RatQ.inBand_zero hε
  one_mul := by
    intro a; refine Quotient.inductionOn a (fun f => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand ((𝟏q *q f.seq n) +q (−q(f.seq n))) ε
    rw [ArchOrderedRing.one_mul, add_right_neg]; exact RatQ.inBand_zero hε
  left_distrib := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun f g h => ?_)
    apply Quotient.sound; intro ε hε; refine ⟨0, fun n _ => ?_⟩
    change RatQ.inBand ((f.seq n *q (g.seq n +q h.seq n)) +q (−q(f.seq n *q g.seq n +q f.seq n *q h.seq n))) ε
    rw [ArchOrderedRing.left_distrib, add_right_neg]; exact RatQ.inBand_zero hε
  le_refl := by
    intro a; refine Quotient.inductionOn a (fun f h => PreReal.lt_asymm h h)
  le_trans := by
    intro a b c; refine Quotient.inductionOn₃ a b c (fun f g h hfg hgh hhf => ?_)
    obtain ⟨ε, hε, N0, hN0⟩ := hhf
    have hε8 : 𝟎q <q RatQ.half (RatQ.half (RatQ.half ε)) := RatQ.half_pos (RatQ.half_pos (RatQ.half_pos hε))
    let d := RatQ.half (RatQ.half (RatQ.half ε))
    obtain ⟨Nf', hNf'⟩ := f.cauchy d hε8
    obtain ⟨Ng', hNg'⟩ := g.cauchy d hε8
    obtain ⟨Nh', hNh'⟩ := h.cauchy d hε8
    let M' := max N0 (max Nf' (max Ng' Nh'))
    have hN0_le : N0 ≤ M' := by omega
    have hNf_le : Nf' ≤ M' := by omega
    have hNg_le : Ng' ≤ M' := by omega
    have hNh_le : Nh' ≤ M' := by omega
    have h8d : ((d +q d) +q (d +q d)) +q ((d +q d) +q (d +q d)) = ε := by
      simp only [d, RatQ.half_add_half]
    cases ArchOrderedRing.le_total (g.seq M') (h.seq M' +q ((d +q d) +q (d +q d))) with
    | inl hle' =>
      apply hfg
      refine ⟨d, hε8, M', fun n hn => ?_⟩
      have h0 := hN0 M' hN0_le
      have hgn := (hNg' n M' (by omega) hNg_le).2
      have hfn := (hNf' M' n hNf_le (by omega)).2
      have hg_lt : g.seq n <q g.seq M' +q d := by
        have := add_lt_add_right hgn (g.seq M')
        rw [ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero, ArchOrderedRing.add_comm d] at this; exact this
      have hf_lt : f.seq M' <q f.seq n +q d := by
        have := add_lt_add_right hfn (f.seq n)
        rw [ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero, ArchOrderedRing.add_comm d] at this; exact this
      have h1 : g.seq n +q d <q h.seq M' +q ((d +q d) +q (d +q d)) +q (d +q d) := by
        have := add_lt_add_right (lt_of_lt_of_le hg_lt (add_le_add_right hle' d)) d
        rw [ArchOrderedRing.add_assoc (h.seq M' +q _)] at this; exact this
      have h2 : (h.seq M' +q ((d +q d) +q (d +q d)) +q (d +q d)) +q d <q f.seq M' := by
        have h3 : (d +q d) +q (d +q d) +q (d +q d) +q d <q ε := by
          rw [← h8d]
          have hlt : d <q d +q d := by have := add_lt_add_left hε8 d; rw [add_zero] at this; exact this
          have := add_lt_add_left (add_lt_add_left hlt (d +q d)) ((d +q d) +q (d +q d))
          rw [← ArchOrderedRing.add_assoc ((d +q d) +q (d +q d))] at this; exact this
        have := add_lt_add_left h3 (h.seq M')
        rw [← ArchOrderedRing.add_assoc, ← ArchOrderedRing.add_assoc] at this
        exact lt_trans this h0
      have h3 := lt_trans (lt_trans (add_lt_add_right h1 d) h2) hf_lt
      have h4 := add_lt_add_right h3 (−qd)
      rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero,
          ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h4
      exact h4
    | inr hge' =>
      apply hgh
      refine ⟨d, hε8, M', fun n hn => ?_⟩
      have hgn := (hNg' M' n hNg_le (by omega)).2
      have hhn := (hNh' n M' (by omega) hNh_le).2
      have hh_lt : h.seq n <q h.seq M' +q d := by
        have := add_lt_add_right hhn (h.seq M')
        rw [ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero, ArchOrderedRing.add_comm d] at this; exact this
      have hg_lt : g.seq M' <q g.seq n +q d := by
        have := add_lt_add_right hgn (g.seq n)
        rw [ArchOrderedRing.add_assoc, ArchOrderedRing.add_left_neg, add_zero, ArchOrderedRing.add_comm d] at this; exact this
      have h1 : (h.seq n +q d) +q d <q h.seq M' +q ((d +q d) +q (d +q d)) := by
        have ha := add_lt_add_right (add_lt_add_right hh_lt d) d
        have hb : (d +q d) +q d <q (d +q d) +q (d +q d) := by
          apply add_lt_add_left; have := add_lt_add_left hε8 d; rw [add_zero] at this; exact this
        have hc := add_lt_add_left hb (h.seq M')
        rw [ArchOrderedRing.add_assoc (h.seq M'), ArchOrderedRing.add_assoc (h.seq M')] at ha
        exact lt_trans ha hc
      have h2 := lt_trans (lt_of_lt_of_le h1 hge') hg_lt
      have h3 := add_lt_add_right h2 (−qd)
      rw [ArchOrderedRing.add_assoc, add_right_neg, add_zero,
          ArchOrderedRing.add_assoc, add_right_neg, add_zero] at h3
      exact h3
  le_antisymm := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g h1 h2 => ?_)
    apply Quotient.sound
    exact PreReal.equiv_of_not_lt h2 h1
  le_total := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g => ?_)
    by_cases h : PreReal.lt g f
    · exact Or.inr (fun h' => PreReal.lt_asymm h h')
    · exact Or.inl h
  lt_iff_le_not_le := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g => ?_)
    constructor
    · intro h; exact ⟨fun h' => PreReal.lt_asymm h h', fun hnn => hnn h⟩
    · intro ⟨_, hnn⟩
      exact Classical.byContradiction hnn
  add_le_add_left := by
    intro a b h c
    refine Quotient.inductionOn₃ a b c (fun f g k hfg hbad => ?_) h
    apply hfg
    obtain ⟨ε, hε, N, hN⟩ := hbad
    refine ⟨ε, hε, N, fun n hn => ?_⟩
    have h1 := add_lt_add_left (hN n hn) (−q(k.seq n))
    change (−q(k.seq n)) +q ((k.seq n +q g.seq n) +q ε) <q (−q(k.seq n)) +q (k.seq n +q f.seq n) at h1
    rw [← ArchOrderedRing.add_assoc (−q(k.seq n)) (k.seq n +q g.seq n),
        ← ArchOrderedRing.add_assoc (−q(k.seq n)) (k.seq n), ArchOrderedRing.add_left_neg,
        ArchOrderedRing.zero_add, ← ArchOrderedRing.add_assoc (−q(k.seq n)) (k.seq n),
        ArchOrderedRing.add_left_neg, ArchOrderedRing.zero_add] at h1
    exact h1
  mul_pos := by
    intro a b; refine Quotient.inductionOn₂ a b (fun f g hf hg => ?_)
    obtain ⟨ε₁, hε₁, N1, hN1⟩ := hf
    obtain ⟨ε₂, hε₂, N2, hN2⟩ := hg
    refine ⟨ε₁ *q ε₂, ArchOrderedRing.mul_pos hε₁ hε₂, max N1 N2, fun n hn => ?_⟩
    have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
    change 𝟎q +q ε₁ <q f.seq n at h1
    change 𝟎q +q ε₂ <q g.seq n at h2
    rw [ArchOrderedRing.zero_add] at h1 h2
    change 𝟎q +q (ε₁ *q ε₂) <q f.seq n *q g.seq n
    rw [ArchOrderedRing.zero_add]
    exact lt_trans (mul_lt_mul_of_pos_right h1 hε₂) (mul_lt_mul_of_pos_left h2 (lt_trans hε₁ h1))
  zero_lt_one := by
    refine ⟨RatQ.half 𝟏q, RatQ.half_pos ArchOrderedRing.zero_lt_one, 0, fun _ _ => ?_⟩
    change 𝟎q +q RatQ.half 𝟏q <q 𝟏q
    rw [ArchOrderedRing.zero_add]
    have h1 := add_lt_add_left (RatQ.half_pos (ArchOrderedRing.zero_lt_one (R := RatQ))) (RatQ.half 𝟏q)
    rw [add_zero, RatQ.half_add_half] at h1; exact h1
  archimedean := by
    intro a ha b
    refine Quotient.inductionOn₂ a b (fun f g hf => ?_) ha
    obtain ⟨ε, hε, N, hN⟩ := hf
    obtain ⟨M, hMpos, hMb⟩ := g.bounded
    obtain ⟨k, hk⟩ := archimedean_nat ε hε (M +q 𝟏q)
    refine ⟨k, ?_⟩
    rw [Real.natCast_eq]
    refine ⟨𝟏q, ArchOrderedRing.zero_lt_one, N, fun n hn => ?_⟩
    have hfn := hN n hn
    change 𝟎q +q ε <q f.seq n at hfn
    rw [ArchOrderedRing.zero_add] at hfn
    have hgn : g.seq n <q M := (hMb n).2
    have h1 : g.seq n +q 𝟏q <q M +q 𝟏q := add_lt_add_right hgn 𝟏q
    have h2 : M +q 𝟏q <q ofNatR (R := RatQ) k *q ε := hk
    have h3 : ofNatR (R := RatQ) k *q ε ≤q ofNatR (R := RatQ) k *q f.seq n := by
      have hk_nn : 𝟎q ≤q ofNatR (R := RatQ) k := ofIntR_le_of_le (a := 0) (b := (k : Int)) (by omega)
      exact mul_le_mul_of_nonneg_left (le_of_lt hfn) hk_nn
    exact lt_of_lt_of_le (lt_trans h1 h2) h3

/-- Concrete instantiation of Akiyama (2009) Problem 8 directly over the constructed real numbers ℝ! -/
theorem akiyama_problem8_srs_real {x y : Real} (hR : InProblem8Region x y) {a : Nat → Int}
    (ha : IsSRSOrbit x y a) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → a n = 0 :=
  akiyama_problem8_srs hR ha

end ConcreteReal

end AkiyamaProblem8

#print axioms AkiyamaProblem8.akiyama_problem8_srs
#print axioms AkiyamaProblem8.akiyama_problem8_srs_rat
#print axioms AkiyamaProblem8.akiyama_problem8_srs_real

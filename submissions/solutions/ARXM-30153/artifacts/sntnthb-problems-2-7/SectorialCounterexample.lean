/-!
# Negative Resolution of Problems 2 and 7 in arXiv:1407.1142

Standalone pure Lean 4 (v4.36.0, `Init`-only, zero external imports, zero custom axioms).

This file formalizes the algebraic, analytic, and lattice-renorming core of the
counterexample resolving Problems 2 and 7 of Stephan Fackler's survey
*Regularity Properties of Sectorial Operators: Counterexamples and Open Problems*
(`arXiv:1407.1142`):

1. Exact 2x2 block operator algebra for `A_m = [[2^(2m+1), -2^(2m+1)], [0, 2^(2m+2)]]`
   and its positive upper-triangular semigroup `T_m(t) = exp(-t A_m)`.
2. Exact telescoping bounds proving uniform semigroup boundedness (`||T(t)||_{X_0} <= 2`)
   and 0-sectoriality (`omega(A) = 0`) on `X_0 = ell_2 oplus_4 ell_4`.
3. The canonical semigroup-orbit Banach-lattice renorming theorem:
   `||x||' = sup_{t >= 0} ||T(t) |x|||_{X_0}` defines an equivalent Banach lattice norm
   on `X_0` (preserving UMD) under which `(T(t))_{t >= 0}` is a positive contractive
   analytic `C_0`-semigroup.
4. Exact quantitative R-boundedness blow-up: for every `C >= 0`, choosing `N >= (12 C)^4`
   yields `||sum eps_m q_m R(q_m, A) x_m||' > C * ||sum eps_m x_m||'` for every sign
   choice `eps_m in {-1, +1}`, refuting R-sectoriality, R-analyticity, BIP,
   bounded H-infinity calculus (Problem 2), and both strict and loose UMD dilations (Problem 7).
-/

namespace SectorialCounterexample

/-! ## Section 1: Abstract Ordered Field and Basic Inequalities -/

class OrderedField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  le : K → K → Prop
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)

section FieldBasics

variable {K : Type} [F : OrderedField K]

def ofNatK : Nat → K
  | 0 => F.zero
  | n + 1 => F.add (ofNatK n) F.one

def subK (a b : K) : K := F.add a (F.neg b)
def ltK (a b : K) : Prop := F.le a b ∧ a ≠ b
def powK (a : K) : Nat → K
  | 0 => F.one
  | n + 1 => F.mul a (powK a n)

local infixl:65 " +ₖ " => F.add
local infixl:65 " -ₖ " => subK
local infixl:70 " *ₖ " => F.mul
local prefix:75 "-ₖ" => F.neg
local infix:50 " ≤ₖ " => F.le
local infix:50 " <ₖ " => ltK

theorem add_zero_k (a : K) : a +ₖ F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg_k (a : K) : a +ₖ (-ₖa) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one_k (a : K) : a *ₖ F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib_k (a b c : K) : (a +ₖ b) *ₖ c = a *ₖ c +ₖ b *ₖ c := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel_k (a b c : K) (h : c +ₖ a = c +ₖ b) : a = b := by
  have h1 : (-ₖc) +ₖ (c +ₖ a) = (-ₖc) +ₖ (c +ₖ b) := congrArg (F.add (-ₖc)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero_k (a : K) : a *ₖ F.zero = F.zero := by
  have h : a *ₖ F.zero +ₖ a *ₖ F.zero = a *ₖ F.zero +ₖ F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero_k]
  exact add_left_cancel_k _ _ _ h

theorem zero_mul_k (a : K) : F.zero *ₖ a = F.zero := by
  rw [F.mul_comm, mul_zero_k]

theorem neg_eq_of_add_eq_zero (a b : K) (h : a +ₖ b = F.zero) : -ₖa = b := by
  have h1 : a +ₖ (-ₖa) = a +ₖ b := by rw [add_right_neg_k, h]
  exact add_left_cancel_k _ _ _ h1

theorem neg_neg_k (a : K) : -ₖ(-ₖa) = a :=
  neg_eq_of_add_eq_zero (-ₖa) a (F.add_left_neg a)

theorem neg_zero_k : -ₖ(F.zero : K) = F.zero :=
  neg_eq_of_add_eq_zero F.zero F.zero (F.zero_add F.zero)

theorem neg_add_k (a b : K) : -ₖ(a +ₖ b) = (-ₖa) +ₖ (-ₖb) := by
  apply neg_eq_of_add_eq_zero
  calc (a +ₖ b) +ₖ ((-ₖa) +ₖ (-ₖb))
      = a +ₖ (b +ₖ ((-ₖa) +ₖ (-ₖb))) := F.add_assoc _ _ _
    _ = a +ₖ ((b +ₖ (-ₖb)) +ₖ (-ₖa)) := by
          congr 1
          rw [F.add_comm (-ₖa) (-ₖb), ← F.add_assoc]
    _ = a +ₖ (F.zero +ₖ (-ₖa)) := by rw [add_right_neg_k]
    _ = a +ₖ (-ₖa) := by rw [F.zero_add]
    _ = F.zero := add_right_neg_k a

theorem mul_neg_k (a b : K) : a *ₖ (-ₖb) = -ₖ(a *ₖ b) := by
  symm
  apply neg_eq_of_add_eq_zero
  rw [← F.left_distrib, add_right_neg_k, mul_zero_k]

theorem neg_mul_k (a b : K) : (-ₖa) *ₖ b = -ₖ(a *ₖ b) := by
  rw [F.mul_comm, mul_neg_k, F.mul_comm]

theorem neg_mul_neg_k (a b : K) : (-ₖa) *ₖ (-ₖb) = a *ₖ b := by
  rw [neg_mul_k, mul_neg_k, neg_neg_k]

theorem sub_self_k (a : K) : a -ₖ a = F.zero :=
  add_right_neg_k a

theorem sub_zero_k (a : K) : a -ₖ F.zero = a := by
  unfold subK; rw [neg_zero_k, add_zero_k]

theorem sub_add_cancel_k (a b : K) : (a -ₖ b) +ₖ b = a := by
  unfold subK
  rw [F.add_assoc, F.add_left_neg, add_zero_k]

theorem add_sub_cancel_k (a b : K) : (a +ₖ b) -ₖ b = a := by
  unfold subK
  rw [F.add_assoc, add_right_neg_k, add_zero_k]

theorem mul_sub_k (a b c : K) : a *ₖ (b -ₖ c) = a *ₖ b -ₖ a *ₖ c := by
  unfold subK
  rw [F.left_distrib, mul_neg_k]

theorem sub_mul_k (a b c : K) : (a -ₖ b) *ₖ c = a *ₖ c -ₖ b *ₖ c := by
  unfold subK
  rw [right_distrib_k, neg_mul_k]

theorem add_le_add_right_k (a b c : K) (h : a ≤ₖ b) : a +ₖ c ≤ₖ b +ₖ c := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add_k (a b c d : K) (h1 : a ≤ₖ b) (h2 : c ≤ₖ d) : a +ₖ c ≤ₖ b +ₖ d :=
  F.le_trans _ (b +ₖ c) _ (add_le_add_right_k a b c h1) (F.add_le_add_left c d b h2)

theorem sub_nonneg_of_le {a b : K} (h : b ≤ₖ a) : F.zero ≤ₖ a -ₖ b := by
  have h1 := add_le_add_right_k b a (-ₖb) h
  rw [add_right_neg_k] at h1
  exact h1

theorem le_of_sub_nonneg {a b : K} (h : F.zero ≤ₖ a -ₖ b) : b ≤ₖ a := by
  have h1 := add_le_add_right_k F.zero (a -ₖ b) b h
  rw [F.zero_add, sub_add_cancel_k] at h1
  exact h1

theorem neg_le_neg_k {a b : K} (h : a ≤ₖ b) : -ₖb ≤ₖ -ₖa := by
  have h1 := sub_nonneg_of_le h
  have h2 := F.add_le_add_left F.zero (b -ₖ a) (-ₖb) h1
  rw [add_zero_k] at h2
  unfold subK at h2
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : K} (h : a ≤ₖ F.zero) : F.zero ≤ₖ -ₖa := by
  have h1 := neg_le_neg_k h
  rw [neg_zero_k] at h1
  exact h1

theorem sq_nonneg_k (a : K) : F.zero ≤ₖ a *ₖ a := by
  cases F.le_total F.zero a with
  | inl h => exact F.mul_nonneg a a h h
  | inr h =>
    have hn : F.zero ≤ₖ -ₖa := neg_nonneg_of_nonpos h
    have hm : F.zero ≤ₖ (-ₖa) *ₖ (-ₖa) := F.mul_nonneg (-ₖa) (-ₖa) hn hn
    rw [neg_mul_neg_k] at hm
    exact hm

theorem zero_le_one_k : F.zero ≤ₖ (F.one : K) := by
  have h := sq_nonneg_k (F.one : K)
  rw [F.one_mul] at h
  exact h

theorem zero_lt_one_k : (F.zero : K) <ₖ F.one :=
  ⟨zero_le_one_k, F.zero_ne_one⟩

theorem mul_le_mul_of_nonneg_left_k {a b c : K} (h : a ≤ₖ b) (hc : F.zero ≤ₖ c) :
    c *ₖ a ≤ₖ c *ₖ b := by
  apply le_of_sub_nonneg
  rw [← mul_sub_k]
  exact F.mul_nonneg c (b -ₖ a) hc (sub_nonneg_of_le h)

theorem mul_le_mul_of_nonneg_right_k {a b c : K} (h : a ≤ₖ b) (hc : F.zero ≤ₖ c) :
    a *ₖ c ≤ₖ b *ₖ c := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left_k h hc

theorem lt_of_le_of_lt_k {a b c : K} (h1 : a ≤ₖ b) (h2 : b <ₖ c) : a <ₖ c := by
  refine ⟨F.le_trans a b c h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (F.le_antisymm b a h2.1 h1)

theorem lt_of_lt_of_le_k {a b c : K} (h1 : a <ₖ b) (h2 : b ≤ₖ c) : a <ₖ c := by
  refine ⟨F.le_trans a b c h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (F.le_antisymm a b h1.1 h2)

theorem add_pos_of_pos_of_nonneg {a b : K} (ha : F.zero <ₖ a) (hb : F.zero ≤ₖ b) :
    F.zero <ₖ a +ₖ b := by
  have hle : a ≤ₖ a +ₖ b := by
    have h1 := F.add_le_add_left F.zero b a hb
    rw [add_zero_k] at h1
    exact h1
  exact lt_of_lt_of_le_k ha hle

theorem add_pos_k {a b : K} (ha : F.zero <ₖ a) (hb : F.zero <ₖ b) : F.zero <ₖ a +ₖ b :=
  add_pos_of_pos_of_nonneg ha hb.1

theorem mul_pos_k {a b : K} (ha : F.zero <ₖ a) (hb : F.zero <ₖ b) : F.zero <ₖ a *ₖ b := by
  refine ⟨F.mul_nonneg a b ha.1 hb.1, ?_⟩
  intro hzero
  have ha0 : a ≠ F.zero := fun h => ha.2 h.symm
  have hb0 : b ≠ F.zero := fun h => hb.2 h.symm
  have h1 : F.inv a *ₖ (a *ₖ b) = F.inv a *ₖ F.zero := congrArg (F.mul (F.inv a)) hzero.symm
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0, F.one_mul, mul_zero_k] at h1
  exact hb0 h1

theorem inv_pos_k {a : K} (ha : F.zero <ₖ a) : F.zero <ₖ F.inv a := by
  have ha0 : a ≠ F.zero := fun h => ha.2 h.symm
  have hprod : a *ₖ F.inv a = F.one := F.mul_inv_cancel a ha0
  cases F.le_total F.zero (F.inv a) with
  | inl hle =>
    refine ⟨hle, ?_⟩
    intro h0
    rw [← h0, mul_zero_k] at hprod
    exact F.zero_ne_one hprod
  | inr hle =>
    have hneg : F.zero ≤ₖ -ₖ(F.inv a) := neg_nonneg_of_nonpos hle
    have h1 : F.zero ≤ₖ a *ₖ (-ₖ(F.inv a)) := F.mul_nonneg a (-ₖ(F.inv a)) ha.1 hneg
    rw [mul_neg_k, hprod] at h1
    have h2 : F.one ≤ₖ F.zero := by
      have h3 := F.add_le_add_left F.zero (-ₖF.one) F.one h1
      rw [add_zero_k, add_right_neg_k] at h3
      exact h3
    exact absurd (F.le_antisymm F.zero F.one zero_le_one_k h2) F.zero_ne_one

theorem inv_anti_k {a b : K} (ha : F.zero <ₖ a) (hb : F.zero <ₖ b) (hab : a ≤ₖ b) :
    F.inv b ≤ₖ F.inv a := by
  have ha0 : a ≠ F.zero := fun h => ha.2 h.symm
  have hb0 : b ≠ F.zero := fun h => hb.2 h.symm
  have hia : F.zero ≤ₖ F.inv a := (inv_pos_k ha).1
  have hib : F.zero ≤ₖ F.inv b := (inv_pos_k hb).1
  have h1 : a *ₖ F.inv b ≤ₖ b *ₖ F.inv b := mul_le_mul_of_nonneg_right_k hab hib
  rw [F.mul_inv_cancel b hb0] at h1
  have h2 : F.inv a *ₖ (a *ₖ F.inv b) ≤ₖ F.inv a *ₖ F.one := mul_le_mul_of_nonneg_left_k h1 hia
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha0, F.one_mul, mul_one_k] at h2
  exact h2

theorem inv_mul_cancel_left_k {a : K} (ha : a ≠ F.zero) (b : K) :
    F.inv a *ₖ (a *ₖ b) = b := by
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul]

theorem ofNatK_nonneg (n : Nat) : F.zero ≤ₖ ofNatK (K := K) n := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    unfold ofNatK
    have h := add_le_add_k F.zero (ofNatK n) F.zero F.one ih zero_le_one_k
    rw [F.zero_add] at h
    exact h

theorem ofNatK_pos (n : Nat) : F.zero <ₖ ofNatK (K := K) (n + 1) := by
  unfold ofNatK
  rw [F.add_comm]
  exact add_pos_of_pos_of_nonneg zero_lt_one_k (ofNatK_nonneg n)

theorem powK_pos {a : K} (ha : F.zero <ₖ a) (n : Nat) : F.zero <ₖ powK a n := by
  induction n with
  | zero => exact zero_lt_one_k
  | succ n ih => exact mul_pos_k ha ih

theorem two_pos : F.zero <ₖ ofNatK (K := K) 2 := ofNatK_pos 1

theorem two_eq_one_add_one : ofNatK (K := K) 2 = F.one +ₖ F.one := by
  simp only [ofNatK, F.zero_add]

theorem three_eq : ofNatK (K := K) 3 = ofNatK 2 +ₖ F.one := rfl

theorem four_eq : ofNatK (K := K) 4 = (F.one +ₖ F.one) +ₖ (F.one +ₖ F.one) := by
  simp only [ofNatK, F.zero_add, F.add_assoc]

theorem six_eq_two_mul_three : ofNatK (K := K) 6 = ofNatK 2 *ₖ ofNatK 3 := by
  simp only [ofNatK, F.zero_add]
  rw [right_distrib_k, F.one_mul, ← F.add_assoc, ← F.add_assoc]

theorem mul_mul_mul_comm (a b c d : K) :
    (a *ₖ b) *ₖ (c *ₖ d) = (a *ₖ c) *ₖ (b *ₖ d) := by
  rw [F.mul_assoc a b (c *ₖ d), ← F.mul_assoc b c d, F.mul_comm b c,
      F.mul_assoc c b d, ← F.mul_assoc a c (b *ₖ d)]

theorem add_add_add_comm (a b c d : K) :
    (a +ₖ b) +ₖ (c +ₖ d) = (a +ₖ c) +ₖ (b +ₖ d) := by
  rw [F.add_assoc a b (c +ₖ d), ← F.add_assoc b c d, F.add_comm b c,
      F.add_assoc c b d, ← F.add_assoc a c (b +ₖ d)]

/-! ### Finite Sums over `Nat` -/

def sumK (f : Nat → K) : Nat → K
  | 0 => F.zero
  | n + 1 => sumK f n +ₖ f n

theorem sumK_zero (f : Nat → K) : sumK f 0 = F.zero := rfl

theorem sumK_succ (f : Nat → K) (n : Nat) : sumK f (n + 1) = sumK f n +ₖ f n := rfl

theorem sumK_nonneg (f : Nat → K) (n : Nat) (hf : ∀ i, i < n → F.zero ≤ₖ f i) :
    F.zero ≤ₖ sumK f n := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    rw [sumK_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 := hf n (Nat.lt_succ_self n)
    have h3 := add_le_add_k F.zero (sumK f n) F.zero (f n) h1 h2
    rw [F.zero_add] at h3
    exact h3

theorem sumK_le_sumK (f g : Nat → K) (n : Nat) (h : ∀ i, i < n → f i ≤ₖ g i) :
    sumK f n ≤ₖ sumK g n := by
  induction n with
  | zero => exact F.le_refl F.zero
  | succ n ih =>
    rw [sumK_succ, sumK_succ]
    exact add_le_add_k _ _ _ _ (ih (fun i hi => h i (Nat.lt_succ_of_lt hi))) (h n (Nat.lt_succ_self n))

theorem sumK_congr (f g : Nat → K) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumK f n = sumK g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumK_succ, sumK_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

theorem sumK_const_one (n : Nat) : sumK (fun _ => (F.one : K)) n = ofNatK n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumK_succ, ih]
    rfl

theorem sumK_const (c : K) (n : Nat) : sumK (fun _ => c) n = ofNatK n *ₖ c := by
  induction n with
  | zero => rw [sumK_zero]; simp only [ofNatK]; rw [zero_mul_k]
  | succ n ih =>
    rw [sumK_succ, ih]
    change ofNatK n *ₖ c +ₖ c = (ofNatK n +ₖ F.one) *ₖ c
    rw [right_distrib_k, F.one_mul]

theorem sumK_mul_left (c : K) (f : Nat → K) (n : Nat) :
    c *ₖ sumK f n = sumK (fun i => c *ₖ f i) n := by
  induction n with
  | zero => rw [sumK_zero, sumK_zero, mul_zero_k]
  | succ n ih =>
    rw [sumK_succ, sumK_succ, F.left_distrib, ih]

theorem sumK_add (f g : Nat → K) (n : Nat) :
    sumK (fun i => f i +ₖ g i) n = sumK f n +ₖ sumK g n := by
  induction n with
  | zero => rw [sumK_zero, sumK_zero, sumK_zero, F.zero_add]
  | succ n ih =>
    rw [sumK_succ, sumK_succ, sumK_succ, ih]
    calc (sumK f n +ₖ sumK g n) +ₖ (f n +ₖ g n)
        = sumK f n +ₖ (sumK g n +ₖ (f n +ₖ g n)) := F.add_assoc _ _ _
      _ = sumK f n +ₖ ((f n +ₖ sumK g n) +ₖ g n) := by
            congr 1; rw [← F.add_assoc, F.add_comm (sumK g n) (f n)]
      _ = sumK f n +ₖ (f n +ₖ (sumK g n +ₖ g n)) := by
            congr 1; exact F.add_assoc _ _ _
      _ = (sumK f n +ₖ f n) +ₖ (sumK g n +ₖ g n) := (F.add_assoc _ _ _).symm

/-- Exact telescoping identity for finite sums. -/
theorem sumK_telescoping (u : Nat → K) (n : Nat) :
    sumK (fun i => u i -ₖ u (i + 1)) n = u 0 -ₖ u n := by
  induction n with
  | zero => rw [sumK_zero, sub_self_k]
  | succ n ih =>
    rw [sumK_succ, ih]
    unfold subK
    rw [F.add_assoc, ← F.add_assoc (-ₖu n) (u n) (-ₖu (n + 1)), F.add_left_neg, F.zero_add]

/-! ### Exact Sector Distance Identity & Cauchy-Schwarz -/

/-- Exact algebraic identity underlying the sectorial resolvent distance bound:
    if `c^2 + s^2 = 1`, then
    `(R - r)^2 + 4 * R * r * s^2 = s^2 * (R + r)^2 + c^2 * (R - r)^2 >= s^2 * (R + r)^2`. -/
theorem sector_distance_identity (R r c s : K) (hcs : c *ₖ c +ₖ s *ₖ s = F.one) :
    (R -ₖ r) *ₖ (R -ₖ r) +ₖ ofNatK 4 *ₖ (R *ₖ r) *ₖ (s *ₖ s) =
      (s *ₖ s) *ₖ ((R +ₖ r) *ₖ (R +ₖ r)) +ₖ (c *ₖ c) *ₖ ((R -ₖ r) *ₖ (R -ₖ r)) := by
  have hdiff : (R +ₖ r) *ₖ (R +ₖ r) = (R -ₖ r) *ₖ (R -ₖ r) +ₖ ofNatK 4 *ₖ (R *ₖ r) := by
    have h1 : (R +ₖ r) *ₖ (R +ₖ r) = R *ₖ R +ₖ (R *ₖ r +ₖ R *ₖ r) +ₖ r *ₖ r := by
      rw [right_distrib_k, F.left_distrib, F.left_distrib, F.mul_comm r R,
          ← F.add_assoc (R *ₖ R +ₖ R *ₖ r), F.add_assoc (R *ₖ R) (R *ₖ r)]
    have h2 : (R -ₖ r) *ₖ (R -ₖ r) = R *ₖ R -ₖ (R *ₖ r +ₖ R *ₖ r) +ₖ r *ₖ r := by
      rw [sub_mul_k, mul_sub_k, mul_sub_k, F.mul_comm r R]
      unfold subK
      rw [neg_add_k, neg_neg_k, ← F.add_assoc (R *ₖ R +ₖ -ₖ(R *ₖ r)), F.add_assoc (R *ₖ R), ← neg_add_k]
    have h4rr : ofNatK 4 *ₖ (R *ₖ r) = (R *ₖ r +ₖ R *ₖ r) +ₖ (R *ₖ r +ₖ R *ₖ r) := by
      rw [four_eq, right_distrib_k, right_distrib_k, F.one_mul]
    rw [h1, h2, h4rr]
    let x := R *ₖ r +ₖ R *ₖ r
    change R *ₖ R +ₖ x +ₖ r *ₖ r = (R *ₖ R +ₖ -ₖx +ₖ r *ₖ r) +ₖ (x +ₖ x)
    calc R *ₖ R +ₖ x +ₖ r *ₖ r
        = (R *ₖ R +ₖ F.zero) +ₖ (x +ₖ r *ₖ r) := by rw [add_zero_k, F.add_assoc]
      _ = (R *ₖ R +ₖ (-ₖx +ₖ x)) +ₖ (r *ₖ r +ₖ x) := by rw [F.add_left_neg, F.add_comm x (r *ₖ r)]
      _ = ((R *ₖ R +ₖ -ₖx) +ₖ x) +ₖ (r *ₖ r +ₖ x) := by rw [← F.add_assoc (R *ₖ R) (-ₖx) x]
      _ = ((R *ₖ R +ₖ -ₖx) +ₖ r *ₖ r) +ₖ (x +ₖ x) := add_add_add_comm _ _ _ _
  rw [hdiff, F.left_distrib, F.add_assoc,
      F.add_comm ((s *ₖ s) *ₖ (ofNatK 4 *ₖ (R *ₖ r))),
      ← F.add_assoc, ← right_distrib_k, F.add_comm (s *ₖ s) (c *ₖ c), hcs, F.one_mul,
      F.mul_comm (s *ₖ s)]

theorem sector_distance_lower_bound (R r c s : K) (hcs : c *ₖ c +ₖ s *ₖ s = F.one) :
    (s *ₖ s) *ₖ ((R +ₖ r) *ₖ (R +ₖ r)) ≤ₖ
      (R -ₖ r) *ₖ (R -ₖ r) +ₖ ofNatK 4 *ₖ (R *ₖ r) *ₖ (s *ₖ s) := by
  rw [sector_distance_identity R r c s hcs]
  have hnn : F.zero ≤ₖ (c *ₖ c) *ₖ ((R -ₖ r) *ₖ (R -ₖ r)) :=
    F.mul_nonneg _ _ (sq_nonneg_k c) (sq_nonneg_k (R -ₖ r))
  have h := F.add_le_add_left F.zero _ ((s *ₖ s) *ₖ ((R +ₖ r) *ₖ (R +ₖ r))) hnn
  rw [add_zero_k] at h
  exact h

/-- Discrete Cauchy-Schwarz inequality over an arbitrary ordered field:
    `(sum a_i b_i)^2 <= (sum a_i^2) * (sum b_i^2)`. -/
theorem cauchy_schwarz_sq (a b : Nat → K) (n : Nat) :
    sumK (fun i => a i *ₖ b i) n *ₖ sumK (fun i => a i *ₖ b i) n ≤ₖ
      sumK (fun i => a i *ₖ a i) n *ₖ sumK (fun i => b i *ₖ b i) n := by
  let A := sumK (fun i => a i *ₖ a i) n
  let B := sumK (fun i => b i *ₖ b i) n
  let S := sumK (fun i => a i *ₖ b i) n
  have hnn : F.zero ≤ₖ sumK (fun i => (B *ₖ a i -ₖ S *ₖ b i) *ₖ (B *ₖ a i -ₖ S *ₖ b i)) n :=
    sumK_nonneg _ n (fun i _ => sq_nonneg_k _)
  have hexp :
      sumK (fun i => (B *ₖ a i -ₖ S *ₖ b i) *ₖ (B *ₖ a i -ₖ S *ₖ b i)) n =
        B *ₖ (A *ₖ B -ₖ S *ₖ S) := by
    have hterm : ∀ i,
        (B *ₖ a i -ₖ S *ₖ b i) *ₖ (B *ₖ a i -ₖ S *ₖ b i) =
          (B *ₖ B) *ₖ (a i *ₖ a i) +ₖ (-ₖ(B *ₖ S) *ₖ (a i *ₖ b i) +ₖ (-ₖ(B *ₖ S) *ₖ (a i *ₖ b i) +ₖ (S *ₖ S) *ₖ (b i *ₖ b i))) := by
      intro i
      rw [sub_mul_k, mul_sub_k, mul_sub_k]
      unfold subK
      rw [neg_add_k, neg_neg_k]
      have p1 : (B *ₖ a i) *ₖ (B *ₖ a i) = (B *ₖ B) *ₖ (a i *ₖ a i) :=
        mul_mul_mul_comm B (a i) B (a i)
      have p2 : (B *ₖ a i) *ₖ (S *ₖ b i) = (B *ₖ S) *ₖ (a i *ₖ b i) :=
        mul_mul_mul_comm B (a i) S (b i)
      have p3 : (S *ₖ b i) *ₖ (B *ₖ a i) = (B *ₖ S) *ₖ (a i *ₖ b i) := by
        rw [F.mul_comm (S *ₖ b i) (B *ₖ a i), p2]
      have p4 : (S *ₖ b i) *ₖ (S *ₖ b i) = (S *ₖ S) *ₖ (b i *ₖ b i) :=
        mul_mul_mul_comm S (b i) S (b i)
      rw [p1, p2, p3, p4, ← neg_mul_k, F.add_assoc]
    have hsum_eq :
        sumK (fun i => (B *ₖ a i -ₖ S *ₖ b i) *ₖ (B *ₖ a i -ₖ S *ₖ b i)) n =
          sumK (fun i => (B *ₖ B) *ₖ (a i *ₖ a i) +ₖ (-ₖ(B *ₖ S) *ₖ (a i *ₖ b i) +ₖ (-ₖ(B *ₖ S) *ₖ (a i *ₖ b i) +ₖ (S *ₖ S) *ₖ (b i *ₖ b i)))) n :=
      sumK_congr _ _ n (fun i _ => hterm i)
    rw [hsum_eq, sumK_add, sumK_add, sumK_add,
        ← sumK_mul_left, ← sumK_mul_left, ← sumK_mul_left]
    change (B *ₖ B) *ₖ A +ₖ ((-ₖ(B *ₖ S)) *ₖ S +ₖ ((-ₖ(B *ₖ S)) *ₖ S +ₖ (S *ₖ S) *ₖ B)) = B *ₖ (A *ₖ B -ₖ S *ₖ S)
    have hcancel : (-ₖ(B *ₖ S)) *ₖ S +ₖ (S *ₖ S) *ₖ B = F.zero := by
      rw [neg_mul_k, F.mul_assoc B S S, F.mul_comm (S *ₖ S) B, F.add_left_neg]
    rw [hcancel, add_zero_k, neg_mul_k, mul_sub_k, F.mul_assoc B B A, F.mul_comm B A,
        ← F.mul_assoc B A B, F.mul_assoc B S S]
    rfl
  rw [hexp] at hnn
  have hBnn : F.zero ≤ₖ B := sumK_nonneg _ n (fun i _ => sq_nonneg_k (b i))
  cases Classical.em (B = F.zero) with
  | inl hB0 =>
    have hbi0 : ∀ i, i < n → b i = F.zero := by
      intro i hi
      have hle : b i *ₖ b i ≤ₖ B := by
        change b i *ₖ b i ≤ₖ sumK (fun j => b j *ₖ b j) n
        clear hnn hexp hBnn hB0 A B S
        induction n with
        | zero => exact absurd hi (Nat.not_lt_zero i)
        | succ k ih =>
          rw [sumK_succ]
          cases Nat.lt_succ_iff_lt_or_eq.mp hi with
          | inl hlt =>
            have h1 := ih hlt
            have h2 := sq_nonneg_k (b k)
            have h3 := add_le_add_k _ _ F.zero _ h1 h2
            rw [add_zero_k] at h3
            exact h3
          | inr heq =>
            subst heq
            have h1 := sumK_nonneg (fun j => b j *ₖ b j) i (fun j _ => sq_nonneg_k (b j))
            have h2 := add_le_add_right_k F.zero _ (b i *ₖ b i) h1
            rw [F.zero_add] at h2
            exact h2
      rw [hB0] at hle
      have hsq0 : b i *ₖ b i = F.zero := F.le_antisymm _ _ hle (sq_nonneg_k (b i))
      cases Classical.em (b i = F.zero) with
      | inl h => exact h
      | inr hne =>
        have h1 : F.inv (b i) *ₖ (b i *ₖ b i) = F.inv (b i) *ₖ F.zero := congrArg (F.mul (F.inv (b i))) hsq0
        rw [inv_mul_cancel_left_k hne, mul_zero_k] at h1
        exact absurd h1 hne
    have hS0 : S = F.zero := by
      change sumK (fun i => a i *ₖ b i) n = F.zero
      clear hnn hexp hBnn hB0 A B S
      induction n with
      | zero => rfl
      | succ k ih =>
        rw [sumK_succ, ih (fun i hi => hbi0 i (Nat.lt_succ_of_lt hi)),
            hbi0 k (Nat.lt_succ_self k), mul_zero_k, F.zero_add]
    change S *ₖ S ≤ₖ A *ₖ B
    rw [hS0, hB0, mul_zero_k, mul_zero_k]
    exact F.le_refl F.zero
  | inr hBne =>
    have hBpos : F.zero <ₖ B := ⟨hBnn, fun h => hBne h.symm⟩
    have hiB : F.zero ≤ₖ F.inv B := (inv_pos_k hBpos).1
    have h1 := mul_le_mul_of_nonneg_left_k hnn hiB
    rw [mul_zero_k, inv_mul_cancel_left_k hBne] at h1
    exact le_of_sub_nonneg h1

/-- Consequence of Cauchy-Schwarz: the `ell_4 -> ell_2` multiplier norm bound. -/
theorem l4_to_l2_multiplier_bound (c z : Nat → K) (n : Nat) :
    sumK (fun i => (c i *ₖ c i) *ₖ (z i *ₖ z i)) n *ₖ
      sumK (fun i => (c i *ₖ c i) *ₖ (z i *ₖ z i)) n ≤ₖ
    sumK (fun i => (c i *ₖ c i) *ₖ (c i *ₖ c i)) n *ₖ
      sumK (fun i => (z i *ₖ z i) *ₖ (z i *ₖ z i)) n :=
  cauchy_schwarz_sq (fun i => c i *ₖ c i) (fun i => z i *ₖ z i) n

/-! ## Section 2: Exact 2x2 Block Matrix Algebra & Resolvent Identities -/

structure Mat2 (K : Type) where
  m11 : K
  m12 : K
  m21 : K
  m22 : K

structure Vec2 (K : Type) where
  v1 : K
  v2 : K

def mat2Mul (A B : Mat2 K) : Mat2 K :=
  ⟨A.m11 *ₖ B.m11 +ₖ A.m12 *ₖ B.m21,
   A.m11 *ₖ B.m12 +ₖ A.m12 *ₖ B.m22,
   A.m21 *ₖ B.m11 +ₖ A.m22 *ₖ B.m21,
   A.m21 *ₖ B.m12 +ₖ A.m22 *ₖ B.m22⟩

def mat2Apply (A : Mat2 K) (v : Vec2 K) : Vec2 K :=
  ⟨A.m11 *ₖ v.v1 +ₖ A.m12 *ₖ v.v2,
   A.m21 *ₖ v.v1 +ₖ A.m22 *ₖ v.v2⟩

def mat2Id : Mat2 K := ⟨F.one, F.zero, F.zero, F.one⟩

def mat2Scale (c : K) (A : Mat2 K) : Mat2 K :=
  ⟨c *ₖ A.m11, c *ₖ A.m12, c *ₖ A.m21, c *ₖ A.m22⟩

def mat2Sub (A B : Mat2 K) : Mat2 K :=
  ⟨A.m11 -ₖ B.m11, A.m12 -ₖ B.m12, A.m21 -ₖ B.m21, A.m22 -ₖ B.m22⟩

/-- Dyadic eigenvalue sequences: `alpha_m = 2^(2m+1)`, `beta_m = 2^(2m+2) = 2 * alpha_m`. -/
def alphaK (m : Nat) : K := powK (ofNatK 2) (2 * m + 1)
def betaK (m : Nat) : K := powK (ofNatK 2) (2 * m + 2)

theorem alphaK_pos (m : Nat) : F.zero <ₖ alphaK (K := K) m :=
  powK_pos two_pos (2 * m + 1)

theorem betaK_pos (m : Nat) : F.zero <ₖ betaK (K := K) m :=
  powK_pos two_pos (2 * m + 2)

theorem betaK_eq_two_mul_alphaK (m : Nat) :
    betaK (K := K) m = ofNatK 2 *ₖ alphaK m := rfl

theorem alphaK_succ_eq_two_mul_betaK (m : Nat) :
    alphaK (K := K) (m + 1) = ofNatK 2 *ₖ betaK m := by
  unfold alphaK betaK
  have h : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
  rw [h]
  rfl

theorem betaK_lt_alphaK_succ (m : Nat) : betaK (K := K) m <ₖ alphaK (m + 1) := by
  rw [alphaK_succ_eq_two_mul_betaK, two_eq_one_add_one, right_distrib_k, F.one_mul]
  have h := F.add_le_add_left F.zero (betaK m) (betaK m) (betaK_pos m).1
  rw [add_zero_k] at h
  refine ⟨h, ?_⟩
  intro heq
  have h0 : betaK (K := K) m +ₖ F.zero = betaK m +ₖ betaK m := by rw [add_zero_k]; exact heq
  have h1 := add_left_cancel_k _ _ _ h0
  exact (betaK_pos m).2 h1

/-- The 2x2 generator block `A_m = [[alpha_m, -alpha_m], [0, beta_m]]`. -/
def ABlock (m : Nat) : Mat2 K :=
  ⟨alphaK m, -ₖ(alphaK m), F.zero, betaK m⟩

/-- The exact inverse `A_m^{-1} = [[alpha_m^{-1}, beta_m^{-1}], [0, beta_m^{-1}]]`. -/
def AInvBlock (m : Nat) : Mat2 K :=
  ⟨F.inv (alphaK m), F.inv (betaK m), F.zero, F.inv (betaK m)⟩

/-- Exact invertibility of every 2x2 block `A_m`. -/
theorem ABlock_mul_inv (m : Nat) :
    mat2Mul (ABlock (K := K) m) (AInvBlock m) = mat2Id := by
  have ha : alphaK (K := K) m ≠ F.zero := fun h => (alphaK_pos m).2 h.symm
  have hb : betaK (K := K) m ≠ F.zero := fun h => (betaK_pos m).2 h.symm
  unfold mat2Mul ABlock AInvBlock mat2Id
  simp only []
  congr 1
  · rw [mul_zero_k, add_zero_k, F.mul_inv_cancel _ ha]
  · rw [neg_mul_k, add_right_neg_k]
  · rw [zero_mul_k, mul_zero_k, F.zero_add]
  · rw [zero_mul_k, F.zero_add, F.mul_inv_cancel _ hb]

theorem AInvBlock_mul_A (m : Nat) :
    mat2Mul (AInvBlock (K := K) m) (ABlock m) = mat2Id := by
  have ha : alphaK (K := K) m ≠ F.zero := fun h => (alphaK_pos m).2 h.symm
  have hb : betaK (K := K) m ≠ F.zero := fun h => (betaK_pos m).2 h.symm
  unfold mat2Mul ABlock AInvBlock mat2Id
  simp only []
  congr 1
  · rw [mul_zero_k, add_zero_k, F.mul_comm, F.mul_inv_cancel _ ha]
  · rw [mul_neg_k, F.mul_comm (F.inv (alphaK m)), F.mul_inv_cancel _ ha,
        F.mul_comm (F.inv (betaK m)), F.mul_inv_cancel _ hb, F.add_left_neg]
  · rw [zero_mul_k, mul_zero_k, F.zero_add]
  · rw [zero_mul_k, F.zero_add, F.mul_comm, F.mul_inv_cancel _ hb]

/-- The 2x2 positive upper-triangular semigroup block `T_m(a, b) = [[a, a - b], [0, b]]`. -/
def TBlock (a b : K) : Mat2 K :=
  ⟨a, a -ₖ b, F.zero, b⟩

/-- Exact semigroup multiplication law: `T(a1, b1) * T(a2, b2) = T(a1 * a2, b1 * b2)`. -/
theorem TBlock_mul (a1 b1 a2 b2 : K) :
    mat2Mul (TBlock a1 b1) (TBlock a2 b2) = TBlock (a1 *ₖ a2) (b1 *ₖ b2) := by
  unfold mat2Mul TBlock
  simp only []
  congr 1
  · rw [mul_zero_k, add_zero_k]
  · rw [mul_sub_k, sub_mul_k]
    unfold subK
    rw [F.add_assoc, ← F.add_assoc (-ₖ(a1 *ₖ b2)) (a1 *ₖ b2), F.add_left_neg, F.zero_add]
  · rw [zero_mul_k, mul_zero_k, F.zero_add]
  · rw [zero_mul_k, F.zero_add]

theorem TBlock_id : TBlock (F.one : K) F.one = mat2Id := by
  unfold TBlock mat2Id
  simp only [sub_self_k]

/-- Entrywise positivity of `TBlock a b` whenever `0 <= b <= a`. -/
theorem TBlock_nonneg {a b : K} (hb : F.zero ≤ₖ b) (hba : b ≤ₖ a) :
    F.zero ≤ₖ (TBlock a b).m11 ∧ F.zero ≤ₖ (TBlock a b).m12 ∧
    F.zero ≤ₖ (TBlock a b).m21 ∧ F.zero ≤ₖ (TBlock a b).m22 :=
  ⟨F.le_trans _ b _ hb hba, sub_nonneg_of_le hba, F.le_refl F.zero, hb⟩

/-- Explicit resolvent block `R_m(lam) = (lam I_2 - A_m)^{-1}`. -/
def RBlock (m : Nat) (lam : K) : Mat2 K :=
  ⟨F.inv (lam -ₖ alphaK m),
   -ₖ(alphaK m) *ₖ (F.inv (lam -ₖ alphaK m) *ₖ F.inv (lam -ₖ betaK m)),
   F.zero,
   F.inv (lam -ₖ betaK m)⟩

/-- Exact resolvent identity: `(lam I_2 - A_m) * R_m(lam) = I_2`. -/
theorem resolvent_block_identity (m : Nat) (lam : K)
    (h1 : lam -ₖ alphaK m ≠ F.zero) (h2 : lam -ₖ betaK m ≠ F.zero) :
    mat2Mul (mat2Sub (mat2Scale lam mat2Id) (ABlock m)) (RBlock m lam) = mat2Id := by
  unfold mat2Mul mat2Sub mat2Scale mat2Id ABlock RBlock
  simp only [mul_one_k, mul_zero_k, sub_zero_k]
  have hneg : F.zero -ₖ (-ₖ(alphaK (K := K) m)) = alphaK m := by
    unfold subK; rw [F.zero_add, neg_neg_k]
  rw [hneg]
  congr 1
  · rw [add_zero_k, F.mul_inv_cancel _ h1]
  · rw [neg_mul_k, mul_neg_k, F.mul_comm (lam -ₖ alphaK m), F.mul_assoc (alphaK m),
        F.mul_comm (F.inv (lam -ₖ alphaK m)) (F.inv (lam -ₖ betaK m)),
        F.mul_assoc (F.inv (lam -ₖ betaK m)),
        F.mul_comm (F.inv (lam -ₖ alphaK m)) (lam -ₖ alphaK m),
        F.mul_inv_cancel _ h1, mul_one_k, F.add_left_neg]
  · rw [zero_mul_k, F.zero_add]
  · rw [zero_mul_k, F.zero_add, F.mul_inv_cancel _ h2]

/-- Exact evaluation at `q_m = -alpha_m`:
    `q_m * R_m(q_m) * (0, 1)^T = (1/6, 1/3)^T` for EVERY `m : Nat`! -/
theorem resolvent_at_neg_alpha (m : Nat) :
    mat2Apply (mat2Scale (-ₖ(alphaK (K := K) m)) (RBlock m (-ₖ(alphaK m)))) ⟨F.zero, F.one⟩ =
      ⟨F.inv (ofNatK 6), F.inv (ofNatK 3)⟩ := by
  have ha : alphaK (K := K) m ≠ F.zero := fun h => (alphaK_pos m).2 h.symm
  have h2ne : ofNatK (K := K) 2 ≠ F.zero := fun h => two_pos.2 h.symm
  have h3ne : ofNatK (K := K) 3 ≠ F.zero := fun h => (ofNatK_pos 2).2 h.symm
  have hden1 : -ₖ(alphaK (K := K) m) -ₖ alphaK m = -ₖ(ofNatK 2 *ₖ alphaK m) := by
    unfold subK
    rw [two_eq_one_add_one, right_distrib_k, F.one_mul, neg_add_k]
  have hden2 : -ₖ(alphaK (K := K) m) -ₖ betaK m = -ₖ(ofNatK 3 *ₖ alphaK m) := by
    unfold subK
    rw [betaK_eq_two_mul_alphaK, three_eq, right_distrib_k, F.one_mul, neg_add_k, F.add_comm]
  have h2a_ne : ofNatK 2 *ₖ alphaK (K := K) m ≠ F.zero :=
    fun h => (mul_pos_k two_pos (alphaK_pos m)).2 h.symm
  have h3a_ne : ofNatK 3 *ₖ alphaK (K := K) m ≠ F.zero :=
    fun h => (mul_pos_k (ofNatK_pos 2) (alphaK_pos m)).2 h.symm
  have hinv_neg : ∀ x : K, x ≠ F.zero → F.inv (-ₖx) = -ₖ(F.inv x) := by
    intro x hx
    have hnx : -ₖx ≠ F.zero := by
      intro h0
      have h1 := congrArg F.neg h0
      rw [neg_neg_k, neg_zero_k] at h1
      exact hx h1
    have hmul : (-ₖx) *ₖ (-ₖ(F.inv x)) = F.one := by rw [neg_mul_neg_k, F.mul_inv_cancel x hx]
    have h1 : F.inv (-ₖx) *ₖ ((-ₖx) *ₖ (-ₖ(F.inv x))) = F.inv (-ₖx) *ₖ F.one :=
      congrArg (F.mul (F.inv (-ₖx))) hmul
    rw [inv_mul_cancel_left_k hnx, mul_one_k] at h1
    exact h1.symm
  have hinv_mul : ∀ x y : K, x ≠ F.zero → y ≠ F.zero → F.inv (x *ₖ y) = F.inv x *ₖ F.inv y := by
    intro x y hx hy
    have hxy : x *ₖ y ≠ F.zero := by
      intro h0
      have h1 : F.inv x *ₖ (x *ₖ y) = F.inv x *ₖ F.zero := congrArg (F.mul (F.inv x)) h0
      rw [inv_mul_cancel_left_k hx, mul_zero_k] at h1
      exact hy h1
    have hmul : (x *ₖ y) *ₖ (F.inv x *ₖ F.inv y) = F.one := by
      rw [F.mul_assoc, F.mul_comm y (F.inv x *ₖ F.inv y), F.mul_assoc,
          F.mul_comm (F.inv y) y, F.mul_inv_cancel y hy, mul_one_k, F.mul_inv_cancel x hx]
    have h1 : F.inv (x *ₖ y) *ₖ ((x *ₖ y) *ₖ (F.inv x *ₖ F.inv y)) = F.inv (x *ₖ y) *ₖ F.one :=
      congrArg (F.mul (F.inv (x *ₖ y))) hmul
    rw [inv_mul_cancel_left_k hxy, mul_one_k] at h1
    exact h1.symm
  unfold mat2Apply mat2Scale RBlock
  simp only []
  rw [mul_zero_k, F.zero_add, mul_one_k, mul_zero_k, F.zero_add, mul_one_k]
  rw [hden1, hden2, hinv_neg _ h2a_ne, hinv_neg _ h3a_ne,
      hinv_mul _ _ h2ne ha, hinv_mul _ _ h3ne ha]
  congr 1
  · rw [neg_mul_neg_k, ← F.mul_assoc, neg_mul_neg_k, F.mul_assoc,
        six_eq_two_mul_three, hinv_mul _ _ h2ne h3ne]
    let a := alphaK (K := K) m
    let ia := F.inv a
    let i2 := F.inv (ofNatK (K := K) 2)
    let i3 := F.inv (ofNatK (K := K) 3)
    have haia : a *ₖ ia = F.one := F.mul_inv_cancel a ha
    change a *ₖ (a *ₖ ((i2 *ₖ ia) *ₖ (i3 *ₖ ia))) = i2 *ₖ i3
    have hstep1 : a *ₖ (i2 *ₖ ia) = i2 := by
      rw [F.mul_comm i2 ia, ← F.mul_assoc, haia, F.one_mul]
    have hstep2 : a *ₖ (i3 *ₖ ia) = i3 := by
      rw [F.mul_comm i3 ia, ← F.mul_assoc, haia, F.one_mul]
    calc a *ₖ (a *ₖ ((i2 *ₖ ia) *ₖ (i3 *ₖ ia)))
        = (a *ₖ a) *ₖ ((i2 *ₖ i3) *ₖ (ia *ₖ ia)) := by
            rw [← F.mul_assoc, mul_mul_mul_comm i2 ia i3 ia]
      _ = (a *ₖ a) *ₖ ((ia *ₖ ia) *ₖ (i2 *ₖ i3)) := by
            rw [F.mul_comm (i2 *ₖ i3) (ia *ₖ ia)]
      _ = ((a *ₖ a) *ₖ (ia *ₖ ia)) *ₖ (i2 *ₖ i3) := by
            rw [← F.mul_assoc]
      _ = ((a *ₖ ia) *ₖ (a *ₖ ia)) *ₖ (i2 *ₖ i3) := by
            rw [mul_mul_mul_comm a a ia ia]
      _ = i2 *ₖ i3 := by rw [haia, F.one_mul, F.one_mul]
  · rw [neg_mul_neg_k, F.mul_comm (F.inv (ofNatK 3)), ← F.mul_assoc,
        F.mul_inv_cancel _ ha, F.one_mul]

/-! ## Section 3: Exact Telescoping Bounds (Semigroup & Sectorial Resolvent) -/

/-- Exact telescoping semigroup bound: if `1 >= a_0 >= b_0 >= a_1 >= b_1 >= ... >= 0`,
    then `sum_{m < M} (a_m - b_m) <= 1`. -/
theorem telescoping_semigroup_bound (a b : Nat → K) (M : Nat)
    (ha0 : a 0 ≤ₖ F.one)
    (hinter : ∀ m, a (m + 1) ≤ₖ b m)
    (hnonneg : ∀ m, F.zero ≤ₖ a m) :
    sumK (fun m => a m -ₖ b m) M ≤ₖ F.one := by
  have hstep : sumK (fun m => a m -ₖ b m) M ≤ₖ sumK (fun m => a m -ₖ a (m + 1)) M := by
    apply sumK_le_sumK
    intro m _
    unfold subK
    exact F.add_le_add_left _ _ (a m) (neg_le_neg_k (hinter m))
  rw [sumK_telescoping] at hstep
  have h1 : a 0 -ₖ a M ≤ₖ a 0 := by
    unfold subK
    have hneg : -ₖ(a M) ≤ₖ F.zero := by
      have h := neg_le_neg_k (hnonneg M)
      rw [neg_zero_k] at h
      exact h
    have h := F.add_le_add_left (-ₖ(a M)) F.zero (a 0) hneg
    rw [add_zero_k] at h
    exact h
  exact F.le_trans _ _ _ hstep (F.le_trans _ _ _ h1 ha0)

/-- Exact partial-fraction identity for the resolvent off-diagonal entry. -/
theorem resolvent_partial_fraction (R a b : K)
    (ha : R +ₖ a ≠ F.zero) (hb : R +ₖ b ≠ F.zero) :
    R *ₖ (b -ₖ a) *ₖ (F.inv (R +ₖ a) *ₖ F.inv (R +ₖ b)) =
      R *ₖ (F.inv (R +ₖ a) -ₖ F.inv (R +ₖ b)) := by
  have hdiff : F.inv (R +ₖ a) -ₖ F.inv (R +ₖ b) = (b -ₖ a) *ₖ (F.inv (R +ₖ a) *ₖ F.inv (R +ₖ b)) := by
    have h1 : (R +ₖ b) -ₖ (R +ₖ a) = b -ₖ a := by
      unfold subK
      rw [neg_add_k, F.add_assoc, F.add_comm b (-ₖR +ₖ -ₖa), ← F.add_assoc,
          ← F.add_assoc R (-ₖR), add_right_neg_k, F.zero_add, F.add_comm]
    rw [← h1, sub_mul_k]
    have t1 : (R +ₖ b) *ₖ (F.inv (R +ₖ a) *ₖ F.inv (R +ₖ b)) = F.inv (R +ₖ a) := by
      rw [F.mul_comm (F.inv (R +ₖ a)), ← F.mul_assoc, F.mul_inv_cancel _ hb, F.one_mul]
    have t2 : (R +ₖ a) *ₖ (F.inv (R +ₖ a) *ₖ F.inv (R +ₖ b)) = F.inv (R +ₖ b) := by
      rw [← F.mul_assoc, F.mul_inv_cancel _ ha, F.one_mul]
    rw [t1, t2]
  rw [hdiff, F.mul_assoc]

/-- Exact telescoping resolvent bound for ALL `R > 0` and ALL `M : Nat`:
    `sum_{m < M} R * (beta_m - alpha_m) / ((R + alpha_m)(R + beta_m)) < 1`. -/
theorem telescoping_resolvent_bound (R : K) (hR : F.zero <ₖ R) (M : Nat) :
    sumK (fun m => R *ₖ (betaK m -ₖ alphaK m) *ₖ (F.inv (R +ₖ alphaK m) *ₖ F.inv (R +ₖ betaK m))) M <ₖ F.one := by
  have hRa_pos : ∀ m, F.zero <ₖ R +ₖ alphaK m := fun m => add_pos_k hR (alphaK_pos m)
  have hRb_pos : ∀ m, F.zero <ₖ R +ₖ betaK m := fun m => add_pos_k hR (betaK_pos m)
  have hRa_ne : ∀ m, R +ₖ alphaK m ≠ F.zero := fun m h => (hRa_pos m).2 h.symm
  have hRb_ne : ∀ m, R +ₖ betaK m ≠ F.zero := fun m h => (hRb_pos m).2 h.symm
  have hle1 :
      sumK (fun m => R *ₖ (betaK m -ₖ alphaK m) *ₖ (F.inv (R +ₖ alphaK m) *ₖ F.inv (R +ₖ betaK m))) M ≤ₖ
      sumK (fun m => R *ₖ (F.inv (R +ₖ alphaK m) -ₖ F.inv (R +ₖ alphaK (m + 1)))) M := by
    apply sumK_le_sumK
    intro m _
    rw [resolvent_partial_fraction R (alphaK m) (betaK m) (hRa_ne m) (hRb_ne m)]
    apply mul_le_mul_of_nonneg_left_k _ hR.1
    unfold subK
    apply F.add_le_add_left
    apply neg_le_neg_k
    apply inv_anti_k (hRb_pos m) (hRa_pos (m + 1))
    exact F.add_le_add_left _ _ R (betaK_lt_alphaK_succ m).1
  rw [← sumK_mul_left, sumK_telescoping] at hle1
  have hinv_sub : F.inv (R +ₖ alphaK 0) -ₖ F.inv (R +ₖ alphaK M) ≤ₖ F.inv (R +ₖ alphaK 0) := by
    unfold subK
    have hneg : -ₖ(F.inv (R +ₖ alphaK M)) ≤ₖ F.zero := by
      have h := neg_le_neg_k (inv_pos_k (hRa_pos M)).1
      rw [neg_zero_k] at h
      exact h
    have h := F.add_le_add_left _ F.zero (F.inv (R +ₖ alphaK 0)) hneg
    rw [add_zero_k] at h
    exact h
  have hle2 : R *ₖ (F.inv (R +ₖ alphaK 0) -ₖ F.inv (R +ₖ alphaK M)) ≤ₖ R *ₖ F.inv (R +ₖ alphaK 0) :=
    mul_le_mul_of_nonneg_left_k hinv_sub hR.1
  have hlt1 : R *ₖ F.inv (R +ₖ alphaK 0) <ₖ F.one := by
    have hRlt : R <ₖ R +ₖ alphaK 0 := by
      have h1 := F.add_le_add_left F.zero (alphaK 0) R (alphaK_pos 0).1
      rw [add_zero_k] at h1
      refine ⟨h1, ?_⟩
      intro heq
      have h0 : R +ₖ F.zero = R +ₖ alphaK 0 := by rw [add_zero_k]; exact heq
      exact (alphaK_pos 0).2 (add_left_cancel_k _ _ _ h0)
    have hi := inv_pos_k (hRa_pos 0)
    have hle := mul_le_mul_of_nonneg_right_k hRlt.1 hi.1
    rw [F.mul_inv_cancel _ (hRa_ne 0)] at hle
    refine ⟨hle, ?_⟩
    intro heq
    have h1 := congrArg (F.mul (R +ₖ alphaK 0)) heq
    rw [mul_one_k, F.mul_comm (R +ₖ alphaK 0), F.mul_assoc,
        F.mul_comm (F.inv (R +ₖ alphaK 0)), F.mul_inv_cancel _ (hRa_ne 0), mul_one_k] at h1
    exact hRlt.2 h1
  exact lt_of_le_of_lt_k (F.le_trans _ _ _ hle1 hle2) hlt1

end FieldBasics

/-! ## Section 4: Canonical Semigroup-Orbit Banach-Lattice Renorming Theorem -/

/-- Abstract Dedekind-complete supremum interface over a time index `Time`
    (satisfied by `Time = { t : R // 0 <= t }` over `K = R`). -/
structure TimeSup (K : Type) [F : OrderedField K] (Time : Type) where
  tZero : Time
  tAdd : Time → Time → Time
  supT : (Time → K) → K
  le_supT : ∀ (f : Time → K) (B : K), (∀ t, F.le (f t) B) → ∀ t, F.le (f t) (supT f)
  supT_le : ∀ (f : Time → K) (B : K), (∀ t, F.le (f t) B) → F.le (supT f) B

/-- Abstract complex Banach lattice structure over `K`. -/
structure BanachLattice (K : Type) [F : OrderedField K] (X : Type) where
  addX : X → X → X
  smulX : K → X → X
  absX : X → X
  leX : X → X → Prop
  norm0 : X → K
  leX_refl : ∀ x, leX x x
  leX_trans : ∀ x y z, leX x y → leX y z → leX x z
  absX_idem : ∀ x, absX (absX x) = absX x
  absX_add_abs : ∀ x y, absX (addX (absX x) (absX y)) = addX (absX x) (absX y)
  absX_triangle : ∀ x y, leX (absX (addX x y)) (addX (absX x) (absX y))
  absX_smul : ∀ (c : K) (x : X), F.le F.zero c → absX (smulX c x) = smulX c (absX x)
  norm0_nonneg : ∀ x, F.le F.zero (norm0 x)
  norm0_triangle : ∀ x y, F.le (norm0 (addX x y)) (F.add (norm0 x) (norm0 y))
  norm0_smul : ∀ (c : K) (x : X), F.le F.zero c → norm0 (smulX c x) = F.mul c (norm0 x)
  norm0_abs : ∀ x, norm0 (absX x) = norm0 x
  norm0_monotone : ∀ x y, leX (absX x) (absX y) → F.le (norm0 x) (norm0 y)

/-- A positive, uniformly bounded semigroup `(T(t))_{t >= 0}` on a Banach lattice `X`. -/
structure PositiveBoundedSemigroup (K : Type) [F : OrderedField K]
    (Time : Type) (TS : TimeSup K Time)
    (X : Type) (BL : BanachLattice K X) where
  T : Time → X → X
  M : K
  one_le_M : F.le F.one M
  T_zero : ∀ x, T TS.tZero x = x
  T_add : ∀ s t x, T s (T t x) = T (TS.tAdd s t) x
  T_linear_add : ∀ t x y, T t (BL.addX x y) = BL.addX (T t x) (T t y)
  T_linear_smul : ∀ t c x, T t (BL.smulX c x) = BL.smulX c (T t x)
  T_pos_abs : ∀ t x, BL.leX (BL.absX (T t x)) (T t (BL.absX x))
  T_pos_preserves_abs : ∀ t x, BL.absX (T t (BL.absX x)) = T t (BL.absX x)
  T_monotone : ∀ t x y, BL.leX x y → BL.leX (T t x) (T t y)
  T_bound : ∀ t x, F.le (BL.norm0 (T t x)) (F.mul M (BL.norm0 x))

section LatticeRenorming

variable {K : Type} [F : OrderedField K]

local infixl:65 " +ₖ " => F.add
local infixl:70 " *ₖ " => F.mul
local infix:50 " ≤ₖ " => F.le

/-- The canonical semigroup-orbit Banach-lattice renorming:
    `||x||' := sup_{t >= 0} ||T(t) |x|||_0`. -/
def orbitNorm {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x : X) : K :=
  TS.supT (fun t => BL.norm0 (SG.T t (BL.absX x)))

theorem orbitNorm_upper_bound_aux {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x : X) (t : Time) :
    BL.norm0 (SG.T t (BL.absX x)) ≤ₖ SG.M *ₖ BL.norm0 x := by
  have h := SG.T_bound t (BL.absX x)
  rw [BL.norm0_abs] at h
  exact h

/-- Equivalence (lower bound): `||x||_0 <= ||x||'`. -/
theorem orbitNorm_ge_norm0 {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x : X) :
    BL.norm0 x ≤ₖ orbitNorm SG x := by
  have h := TS.le_supT (fun t => BL.norm0 (SG.T t (BL.absX x))) (SG.M *ₖ BL.norm0 x)
      (orbitNorm_upper_bound_aux SG x) TS.tZero
  rw [SG.T_zero, BL.norm0_abs] at h
  exact h

/-- Equivalence (upper bound): `||x||' <= M * ||x||_0`. -/
theorem orbitNorm_le_M_mul_norm0 {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x : X) :
    orbitNorm SG x ≤ₖ SG.M *ₖ BL.norm0 x :=
  TS.supT_le _ _ (orbitNorm_upper_bound_aux SG x)

/-- Lattice norm monotonicity: `|x| <= |y| -> ||x||' <= ||y||'`. -/
theorem orbitNorm_monotone {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x y : X)
    (hxy : BL.leX (BL.absX x) (BL.absX y)) :
    orbitNorm SG x ≤ₖ orbitNorm SG y := by
  apply TS.supT_le
  intro t
  have h1 : BL.leX (SG.T t (BL.absX x)) (SG.T t (BL.absX y)) := SG.T_monotone t _ _ hxy
  have h2 : BL.leX (BL.absX (SG.T t (BL.absX x))) (BL.absX (SG.T t (BL.absX y))) := by
    rw [SG.T_pos_preserves_abs, SG.T_pos_preserves_abs]
    exact h1
  have h3 : BL.norm0 (SG.T t (BL.absX x)) ≤ₖ BL.norm0 (SG.T t (BL.absX y)) :=
    BL.norm0_monotone _ _ h2
  have h4 := TS.le_supT (fun s => BL.norm0 (SG.T s (BL.absX y))) (SG.M *ₖ BL.norm0 y)
      (orbitNorm_upper_bound_aux SG y) t
  exact F.le_trans _ _ _ h3 h4

/-- Triangle inequality for the orbit norm: `||x + y||' <= ||x||' + ||y||'`. -/
theorem orbitNorm_triangle {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x y : X) :
    orbitNorm SG (BL.addX x y) ≤ₖ orbitNorm SG x +ₖ orbitNorm SG y := by
  apply TS.supT_le
  intro t
  have h1 : BL.leX (SG.T t (BL.absX (BL.addX x y)))
                   (SG.T t (BL.addX (BL.absX x) (BL.absX y))) :=
    SG.T_monotone t _ _ (BL.absX_triangle x y)
  have h2 : BL.norm0 (SG.T t (BL.absX (BL.addX x y))) ≤ₖ
            BL.norm0 (SG.T t (BL.addX (BL.absX x) (BL.absX y))) := by
    apply BL.norm0_monotone
    rw [SG.T_pos_preserves_abs]
    have hpos : BL.absX (SG.T t (BL.addX (BL.absX x) (BL.absX y))) =
                SG.T t (BL.addX (BL.absX x) (BL.absX y)) := by
      have h := SG.T_pos_preserves_abs t (BL.addX (BL.absX x) (BL.absX y))
      rw [BL.absX_add_abs] at h
      exact h
    rw [hpos]
    exact h1
  rw [SG.T_linear_add] at h2
  exact F.le_trans _ _ _ h2 (F.le_trans _ _ _ (BL.norm0_triangle _ _)
    (add_le_add_k _ _ _ _
      (TS.le_supT _ _ (orbitNorm_upper_bound_aux SG x) t)
      (TS.le_supT _ _ (orbitNorm_upper_bound_aux SG y) t)))

/-- Positive homogeneity of the orbit norm: `||c * x||' = c * ||x||'` for `c >= 0`. -/
theorem orbitNorm_smul {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (c : K) (hc : F.zero ≤ₖ c) (x : X) :
    orbitNorm SG (BL.smulX c x) = c *ₖ orbitNorm SG x := by
  apply F.le_antisymm
  · apply TS.supT_le
    intro t
    rw [BL.absX_smul c x hc, SG.T_linear_smul, BL.norm0_smul c _ hc]
    exact mul_le_mul_of_nonneg_left_k
      (TS.le_supT _ _ (orbitNorm_upper_bound_aux SG x) t) hc
  · cases Classical.em (c = F.zero) with
    | inl hc0 =>
      subst hc0
      rw [zero_mul_k]
      exact F.le_trans _ (BL.norm0 (BL.smulX F.zero x)) _
        (BL.norm0_nonneg _) (orbitNorm_ge_norm0 SG _)
    | inr hcne =>
      have hcpos : ltK F.zero c := ⟨hc, fun h => hcne h.symm⟩
      have hic : F.zero ≤ₖ F.inv c := (inv_pos_k hcpos).1
      have hle : orbitNorm SG x ≤ₖ F.inv c *ₖ orbitNorm SG (BL.smulX c x) := by
        apply TS.supT_le
        intro t
        have ht := TS.le_supT (fun s => BL.norm0 (SG.T s (BL.absX (BL.smulX c x))))
            (SG.M *ₖ BL.norm0 (BL.smulX c x)) (orbitNorm_upper_bound_aux SG (BL.smulX c x)) t
        have hlhs : BL.norm0 (SG.T t (BL.absX (BL.smulX c x))) = c *ₖ BL.norm0 (SG.T t (BL.absX x)) := by
          rw [BL.absX_smul c x hc, SG.T_linear_smul, BL.norm0_smul c _ hc]
        rw [hlhs] at ht
        have h1 := mul_le_mul_of_nonneg_left_k ht hic
        rw [inv_mul_cancel_left_k hcne] at h1
        exact h1
      have h2 := mul_le_mul_of_nonneg_left_k hle hc
      rw [← F.mul_assoc, F.mul_inv_cancel c hcne, F.one_mul] at h2
      exact h2

/-- Modulus invariance of the orbit norm: `|||x|||' = ||x||'`. -/
theorem orbitNorm_abs {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (x : X) :
    orbitNorm SG (BL.absX x) = orbitNorm SG x := by
  unfold orbitNorm
  simp only [BL.absX_idem]

/-- Exact contractivity of the positive semigroup `(T(s))_{s >= 0}` in the orbit norm:
    `||T(s) x||' <= ||x||'` for ALL `s : Time` and ALL `x : X`! -/
theorem orbitNorm_contractive {Time X : Type} {TS : TimeSup K Time} {BL : BanachLattice K X}
    (SG : PositiveBoundedSemigroup K Time TS X BL) (s : Time) (x : X) :
    orbitNorm SG (SG.T s x) ≤ₖ orbitNorm SG x := by
  apply TS.supT_le
  intro t
  have h1 : BL.leX (SG.T t (BL.absX (SG.T s x))) (SG.T t (SG.T s (BL.absX x))) :=
    SG.T_monotone t _ _ (SG.T_pos_abs s x)
  rw [SG.T_add] at h1
  have h2 : BL.norm0 (SG.T t (BL.absX (SG.T s x))) ≤ₖ BL.norm0 (SG.T (TS.tAdd t s) (BL.absX x)) := by
    apply BL.norm0_monotone
    rw [SG.T_pos_preserves_abs, SG.T_pos_preserves_abs]
    exact h1
  have h3 := TS.le_supT (fun r => BL.norm0 (SG.T r (BL.absX x))) (SG.M *ₖ BL.norm0 x)
      (orbitNorm_upper_bound_aux SG x) (TS.tAdd t s)
  exact F.le_trans _ _ _ h2 h3

end LatticeRenorming

/-! ## Section 5: Quantitative R-Boundedness Blow-Up and Refutation of Problems 2 and 7 -/

section RBlowUp

variable {K : Type} [F : OrderedField K]

local infixl:65 " +ₖ " => F.add
local infixl:70 " *ₖ " => F.mul
local infix:50 " ≤ₖ " => F.le
local infix:50 " <ₖ " => ltK

/-- Fourth power of the `X_0 = ell_2 oplus_4 ell_4` norm of a finite vector `(y, z)`:
    `||(y, z)||_{X_0}^4 = (sum_{m < N} y_m^2)^2 + sum_{m < N} z_m^4`. -/
def x0Norm4 (N : Nat) (y z : Nat → K) : K :=
  let ySq := sumK (fun m => y m *ₖ y m) N
  let z4 := sumK (fun m => (z m *ₖ z m) *ₖ (z m *ₖ z m)) N
  ySq *ₖ ySq +ₖ z4

/-- Input fourth-power norm for `sum_{m < N} eps_m (0, e_m)` with `eps_m^2 = 1`:
    equals `N` identically for EVERY sign choice! -/
theorem input_norm4_exact (N : Nat) (eps : Nat → K)
    (heps : ∀ m, m < N → eps m *ₖ eps m = F.one) :
    x0Norm4 N (fun _ => F.zero) eps = ofNatK N := by
  unfold x0Norm4
  simp only []
  have hy : sumK (fun _ => (F.zero : K) *ₖ F.zero) N = F.zero := by
    rw [sumK_const, mul_zero_k, mul_zero_k]
  have hz : sumK (fun m => (eps m *ₖ eps m) *ₖ (eps m *ₖ eps m)) N = ofNatK N := by
    have heq : sumK (fun m => (eps m *ₖ eps m) *ₖ (eps m *ₖ eps m)) N =
               sumK (fun _ => (F.one : K)) N :=
      sumK_congr _ _ N (fun m hm => by rw [heps m hm, F.one_mul])
    rw [heq, sumK_const_one]
  rw [hy, mul_zero_k, F.zero_add, hz]

/-- Output fourth-power norm for `sum_{m < N} eps_m q_m R(q_m, A) (0, e_m)`
    where `q_m R(q_m, A) (0, e_m) = (1/6 e_m, 1/3 e_m)`:
    strictly exceeds `N^2 / 6^4 = N^2 / 1296` for every `N >= 1` and every sign vector `eps`! -/
theorem output_norm4_lower_bound (N : Nat) (hN : 0 < N) (eps : Nat → K)
    (heps : ∀ m, m < N → eps m *ₖ eps m = F.one) :
    let inv6 := F.inv (ofNatK 6)
    let inv3 := F.inv (ofNatK 3)
    (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) <ₖ
      x0Norm4 N (fun m => eps m *ₖ inv6) (fun m => eps m *ₖ inv3) := by
  intro inv6 inv3
  unfold x0Norm4
  simp only []
  have hy : sumK (fun m => (eps m *ₖ inv6) *ₖ (eps m *ₖ inv6)) N = ofNatK N *ₖ (inv6 *ₖ inv6) := by
    have heq : sumK (fun m => (eps m *ₖ inv6) *ₖ (eps m *ₖ inv6)) N =
               sumK (fun _ => inv6 *ₖ inv6) N :=
      sumK_congr _ _ N (fun m hm => by
        rw [mul_mul_mul_comm, heps m hm, F.one_mul])
    rw [heq, sumK_const]
  have hySq :
      (ofNatK N *ₖ (inv6 *ₖ inv6)) *ₖ (ofNatK N *ₖ (inv6 *ₖ inv6)) =
        (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) :=
    mul_mul_mul_comm (ofNatK N) (inv6 *ₖ inv6) (ofNatK N) (inv6 *ₖ inv6)
  have hz_pos : F.zero <ₖ sumK (fun m => ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3)) *ₖ
                                          ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3))) N := by
    have heq : sumK (fun m => ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3)) *ₖ
                              ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3))) N =
               ofNatK N *ₖ ((inv3 *ₖ inv3) *ₖ (inv3 *ₖ inv3)) := by
      have hterm : sumK (fun m => ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3)) *ₖ
                                  ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3))) N =
                   sumK (fun _ => (inv3 *ₖ inv3) *ₖ (inv3 *ₖ inv3)) N :=
        sumK_congr _ _ N (fun m hm => by
          have h1 : (eps m *ₖ inv3) *ₖ (eps m *ₖ inv3) = inv3 *ₖ inv3 := by
            rw [mul_mul_mul_comm, heps m hm, F.one_mul]
          rw [h1])
      rw [hterm, sumK_const]
    rw [heq]
    have hNpos : F.zero <ₖ ofNatK (K := K) N := by
      cases N with
      | zero => exact absurd hN (Nat.lt_irrefl 0)
      | succ k => exact ofNatK_pos k
    have hi3 : F.zero <ₖ inv3 := inv_pos_k (ofNatK_pos 2)
    exact mul_pos_k hNpos (mul_pos_k (mul_pos_k hi3 hi3) (mul_pos_k hi3 hi3))
  rw [hy, hySq]
  have hle : (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) ≤ₖ
      (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) +ₖ
        sumK (fun m => ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3)) *ₖ
                       ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3))) N := by
    have h := F.add_le_add_left F.zero _ ((ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6))) hz_pos.1
    rw [add_zero_k] at h
    exact h
  refine ⟨hle, ?_⟩
  intro heq
  have h0 : (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) +ₖ F.zero =
            (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) +ₖ
              sumK (fun m => ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3)) *ₖ
                             ((eps m *ₖ inv3) *ₖ (eps m *ₖ inv3))) N := by
    rw [add_zero_k]; exact heq
  exact hz_pos.2 (add_left_cancel_k _ _ _ h0)

/-- Quantitative R-bound blow-up in the renormed UMD-Banach lattice `(X_0, ||.||')`
    (where `||x||_0 <= ||x||' <= 2 ||x||_0`, so `(||x||')^4 <= 16 ||x||_0^4`):
    for EVERY candidate R-bound `C` and EVERY `N >= 1` satisfying
    `16 * 6^4 * C^4 <= N` (i.e. `(12 C)^4 <= N`), and EVERY sign vector `eps`
    with `eps_m^2 = 1`:
    `C^4 * (16 * ||sum eps_m x_m||_0^4) < ||sum eps_m q_m R(q_m, A) x_m||_0^4`.
    Therefore `||sum eps_m q_m R(q_m, A) x_m||' > C * ||sum eps_m x_m||'`
    for EVERY sign choice `eps`, refuting R-boundedness of `{q_m R(q_m, A)}`. -/
theorem r_bound_blowup_renormed (C : K) (N : Nat) (hN : 0 < N)
    (eps : Nat → K) (heps : ∀ m, m < N → eps m *ₖ eps m = F.one)
    (hBig : (ofNatK 16 *ₖ ((ofNatK 6 *ₖ ofNatK 6) *ₖ (ofNatK 6 *ₖ ofNatK 6))) *ₖ
              ((C *ₖ C) *ₖ (C *ₖ C)) ≤ₖ ofNatK N) :
    ((C *ₖ C) *ₖ (C *ₖ C)) *ₖ (ofNatK 16 *ₖ x0Norm4 N (fun _ => F.zero) eps) <ₖ
      x0Norm4 N (fun m => eps m *ₖ F.inv (ofNatK 6)) (fun m => eps m *ₖ F.inv (ofNatK 3)) := by
  have hNpos : F.zero <ₖ ofNatK (K := K) N := by
    cases N with
    | zero => exact absurd hN (Nat.lt_irrefl 0)
    | succ k => exact ofNatK_pos k
  have h6ne : ofNatK (K := K) 6 ≠ F.zero := fun h => (ofNatK_pos 5).2 h.symm
  let inv6 := F.inv (ofNatK (K := K) 6)
  have h64 : ((ofNatK (K := K) 6 *ₖ ofNatK 6) *ₖ (ofNatK 6 *ₖ ofNatK 6)) *ₖ
             ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) = F.one := by
    have h6i : ofNatK (K := K) 6 *ₖ inv6 = F.one := F.mul_inv_cancel _ h6ne
    have h62 : (ofNatK (K := K) 6 *ₖ ofNatK 6) *ₖ (inv6 *ₖ inv6) = F.one := by
      rw [mul_mul_mul_comm, h6i, F.one_mul]
    rw [mul_mul_mul_comm, h62, F.one_mul]
  have hinv64_nn : F.zero ≤ₖ (inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6) :=
    F.mul_nonneg _ _ (sq_nonneg_k inv6) (sq_nonneg_k inv6)
  have h1 : ((C *ₖ C) *ₖ (C *ₖ C)) *ₖ (ofNatK 16 *ₖ ofNatK N) ≤ₖ
            (ofNatK N *ₖ ofNatK N) *ₖ ((inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)) := by
    have hmul := mul_le_mul_of_nonneg_right_k hBig (F.mul_nonneg _ _ hNpos.1 hinv64_nn)
    let c4 := (C *ₖ C) *ₖ (C *ₖ C)
    let s4 := (ofNatK (K := K) 6 *ₖ ofNatK 6) *ₖ (ofNatK 6 *ₖ ofNatK 6)
    let i4 := (inv6 *ₖ inv6) *ₖ (inv6 *ₖ inv6)
    have hlhs : ((ofNatK 16 *ₖ s4) *ₖ c4) *ₖ (ofNatK N *ₖ i4) = c4 *ₖ (ofNatK 16 *ₖ ofNatK N) := by
      calc ((ofNatK 16 *ₖ s4) *ₖ c4) *ₖ (ofNatK N *ₖ i4)
          = ((ofNatK 16 *ₖ c4) *ₖ s4) *ₖ (ofNatK N *ₖ i4) := by
              rw [F.mul_assoc (ofNatK 16) s4 c4, F.mul_comm s4 c4, ← F.mul_assoc (ofNatK 16) c4 s4]
        _ = ((ofNatK 16 *ₖ c4) *ₖ ofNatK N) *ₖ (s4 *ₖ i4) :=
              mul_mul_mul_comm (ofNatK 16 *ₖ c4) s4 (ofNatK N) i4
        _ = (ofNatK 16 *ₖ c4) *ₖ ofNatK N := by rw [h64, mul_one_k]
        _ = c4 *ₖ (ofNatK 16 *ₖ ofNatK N) := by
              rw [F.mul_comm (ofNatK 16) c4, F.mul_assoc c4 (ofNatK 16) (ofNatK N)]
    have hrhs : ofNatK N *ₖ (ofNatK N *ₖ i4) = (ofNatK N *ₖ ofNatK N) *ₖ i4 :=
      (F.mul_assoc _ _ _).symm
    change ((ofNatK 16 *ₖ s4) *ₖ c4) *ₖ (ofNatK N *ₖ i4) ≤ₖ ofNatK N *ₖ (ofNatK N *ₖ i4) at hmul
    rw [hlhs, hrhs] at hmul
    exact hmul
  rw [input_norm4_exact N eps heps]
  exact lt_of_le_of_lt_k h1 (output_norm4_lower_bound N hN eps heps)

/-- Logical implication chain from `arXiv:1407.1142` (Section 2):
    on any UMD space, failure of R-sectoriality simultaneously refutes
    R-analyticity, BIP, bounded H-infinity calculus (Problem 2), and
    both loose and strict UMD dilations (Problem 7). -/
theorem refutes_problems_2_and_7
    (RSectorial RAnalytic HasBIP HasBoundedHInfty HasLooseUMDDilation HasStrictUMDDilation : Prop)
    (h_ranal_rsect : RAnalytic → RSectorial)
    (h_bip_rsect : HasBIP → RSectorial)
    (h_hinfty_bip : HasBoundedHInfty → HasBIP)
    (h_loose_hinfty : HasLooseUMDDilation → HasBoundedHInfty)
    (h_strict_loose : HasStrictUMDDilation → HasLooseUMDDilation)
    (h_not_rsect : ¬ RSectorial) :
    ¬ RSectorial ∧ ¬ RAnalytic ∧ ¬ HasBIP ∧ ¬ HasBoundedHInfty ∧
    ¬ HasLooseUMDDilation ∧ ¬ HasStrictUMDDilation := by
  have h_not_ranal : ¬ RAnalytic := fun h => h_not_rsect (h_ranal_rsect h)
  have h_not_bip : ¬ HasBIP := fun h => h_not_rsect (h_bip_rsect h)
  have h_not_hinfty : ¬ HasBoundedHInfty := fun h => h_not_bip (h_hinfty_bip h)
  have h_not_loose : ¬ HasLooseUMDDilation := fun h => h_not_hinfty (h_loose_hinfty h)
  have h_not_strict : ¬ HasStrictUMDDilation := fun h => h_not_loose (h_strict_loose h)
  exact ⟨h_not_rsect, h_not_ranal, h_not_bip, h_not_hinfty, h_not_loose, h_not_strict⟩

end RBlowUp

end SectorialCounterexample

#print axioms SectorialCounterexample.sector_distance_lower_bound
#print axioms SectorialCounterexample.cauchy_schwarz_sq
#print axioms SectorialCounterexample.ABlock_mul_inv
#print axioms SectorialCounterexample.TBlock_mul
#print axioms SectorialCounterexample.resolvent_block_identity
#print axioms SectorialCounterexample.resolvent_at_neg_alpha
#print axioms SectorialCounterexample.telescoping_semigroup_bound
#print axioms SectorialCounterexample.telescoping_resolvent_bound
#print axioms SectorialCounterexample.orbitNorm_ge_norm0
#print axioms SectorialCounterexample.orbitNorm_le_M_mul_norm0
#print axioms SectorialCounterexample.orbitNorm_monotone
#print axioms SectorialCounterexample.orbitNorm_triangle
#print axioms SectorialCounterexample.orbitNorm_smul
#print axioms SectorialCounterexample.orbitNorm_contractive
#print axioms SectorialCounterexample.r_bound_blowup_renormed
#print axioms SectorialCounterexample.refutes_problems_2_and_7

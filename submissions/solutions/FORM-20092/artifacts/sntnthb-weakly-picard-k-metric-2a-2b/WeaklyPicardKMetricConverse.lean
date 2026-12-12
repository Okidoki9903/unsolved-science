/-!
# Complete Resolution of Open Questions 2A and 2B from Rus–Petrușel–Șerban (2006)

Source:
  I. A. Rus, A. Petrușel, M. A. Șerban,
  "Weakly Picard operators: equivalent definitions, applications and open problems",
  Fixed Point Theory, Vol. 7, No. 1 (2006), pp. 3–22, Section 11 (pp. 18–19).

This standalone Lean 4 (v4.36.0, Init-only, zero external imports) formalization
proves both:
  1. Open question 2A (Bessaga converse in K-metric spaces):
     For any nonempty set X, any operator A : X → X with F_A = F_{A^n} = {x*} for
     all n ≥ 1, any ordered normed space Y with a normal cone K and e ∈ K \ {0},
     and any α ∈ (0, 1) (as well as any prescribed linear positive operator Q with
     Q^n → 0 and α • e ≤ Q e), there exists a complete K-metric d on X and a
     Schröder pair (A, ψ) such that A : (X, d) → (X, d) is a Q-contraction and a
     Picard operator.
  2. Open question 2B (Weakly Picard converse in K-metric spaces):
     For any nonempty set X, any operator A : X → X with F_A = F_{A^n} ≠ ∅ for
     all n ≥ 1, any ordered normed space Y with a normal cone K and e ∈ K \ {0},
     and any α ∈ (0, 1) (as well as any prescribed linear positive operator S with
     S^n → 0 and α • e ≤ S e), there exists a complete K-metric d on X such that:
       (i)   A : (X, d) → (X, d) is cone-nonexpansive, continuous, and orbitally
             continuous;
       (ii)  d(A²(x), A(x)) ≤ S(d(A(x), x)) for every x ∈ X, with S^n → 0;
       (iii) A is a Weakly Picard operator on (X, d).
-/

namespace WeaklyPicardKMetric

attribute [local instance] Classical.propDecidable

/-! ## Section 1: Basic Iteration and Well-Ordering Helpers -/

def iter {α : Type u} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_zero {α : Type u} (f : α → α) (x : α) : iter f 0 x = x := rfl

theorem iter_succ {α : Type u} (f : α → α) (n : Nat) (x : α) :
    iter f (n + 1) x = f (iter f n x) := rfl

theorem iter_succ_apply {α : Type u} (f : α → α) :
    ∀ (n : Nat) (x : α), iter f (n + 1) x = iter f n (f x)
  | 0, _ => rfl
  | n + 1, x => congrArg f (iter_succ_apply f n x)

theorem iter_add {α : Type u} (f : α → α) :
    ∀ (m n : Nat) (x : α), iter f (m + n) x = iter f m (iter f n x)
  | 0, n, x => by simp [iter]
  | m + 1, n, x => by
    show iter f (m + 1 + n) x = f (iter f m (iter f n x))
    rw [Nat.succ_add, iter_succ, iter_add f m n x]

theorem iter_comm {α : Type u} (f : α → α) (m n : Nat) (x : α) :
    iter f m (iter f n x) = iter f n (iter f m x) := by
  rw [← iter_add, Nat.add_comm, iter_add]

theorem iter_fixed {α : Type u} {f : α → α} {x : α} (hx : f x = x) :
    ∀ n : Nat, iter f n x = x
  | 0 => rfl
  | n + 1 => by rw [iter_succ, iter_fixed hx n, hx]

theorem nat_exists_min_le (P : Nat → Prop) :
    ∀ n : Nat, (∃ k, k ≤ n ∧ P k) → ∃ m, P m ∧ ∀ j, j < m → ¬ P j
  | 0, ⟨k, hk, hPk⟩ => by
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    exact ⟨0, hPk, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | n + 1, ⟨k, hk, hPk⟩ =>
    if hprev : ∃ j, j ≤ n ∧ P j then
      nat_exists_min_le P n hprev
    else by
      have hk_eq : k = n + 1 := by
        cases Nat.lt_or_eq_of_le hk with
        | inl hlt =>
          exact absurd ⟨k, Nat.le_of_lt_succ hlt, hPk⟩ hprev
        | inr heq => exact heq
      subst hk_eq
      refine ⟨n + 1, hPk, fun j hj hPj => hprev ⟨j, Nat.le_of_lt_succ hj, hPj⟩⟩

theorem nat_exists_min (P : Nat → Prop) (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ j, j < m → ¬ P j :=
  let ⟨n, hn⟩ := h
  nat_exists_min_le P n ⟨n, Nat.le_refl n, hn⟩

/-! ## Section 2: Archimedean Ordered Field (Scalars, e.g. ℝ) -/

structure ArchimedeanOrderedField (R : Type u) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  zero_ne_one : zero ≠ one
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg_cancel : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  ofNat_arch : ∀ a, ∃ n : Nat, le a (Nat.rec zero (fun _ acc => add acc one) n)

namespace ArchimedeanOrderedField

def sub {R : Type u} (F : ArchimedeanOrderedField R) (a b : R) : R :=
  F.add a (F.neg b)

def lt {R : Type u} (F : ArchimedeanOrderedField R) (a b : R) : Prop :=
  F.le a b ∧ a ≠ b

def ofNat {R : Type u} (F : ArchimedeanOrderedField R) : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (F.ofNat n) F.one

noncomputable def abs {R : Type u} (F : ArchimedeanOrderedField R) (a : R) : R :=
  if F.le F.zero a then a else F.neg a

def npow {R : Type u} (F : ArchimedeanOrderedField R) (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul a (F.npow a n)

def zpow {R : Type u} (F : ArchimedeanOrderedField R) (a : R) : Int → R
  | Int.ofNat n => F.npow a n
  | Int.negSucc n => F.npow (F.inv a) (n + 1)

section Lemmas

variable {R : Type u} (F : ArchimedeanOrderedField R)

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem neg_add_cancel (a : R) : F.add (F.neg a) a = F.zero := by
  rw [F.add_comm, F.add_neg_cancel]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) :
    F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.neg_add_cancel, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, F.add_zero]
  exact F.add_left_cancel h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, F.mul_zero]

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  apply F.add_left_cancel (a := F.neg a)
  rw [F.add_neg_cancel, F.neg_add_cancel]

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  apply F.add_left_cancel (a := F.mul a b)
  rw [← F.left_distrib, F.add_neg_cancel, F.mul_zero, F.add_neg_cancel]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, F.mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : R) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [F.neg_mul, F.mul_neg, F.neg_neg]

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) :
    F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left a b c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  F.le_trans _ _ _ (F.add_le_add_right c h1) (F.add_le_add_left c d b h2)

theorem neg_le_neg {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left a b (F.neg a) h
  rw [F.neg_add_cancel] at h1
  have h2 := F.add_le_add_right (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg_cancel, F.add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := F.neg_le_neg h
  have hz : F.neg F.zero = F.zero := by
    apply F.add_left_cancel (a := F.zero)
    rw [F.add_neg_cancel, F.zero_add]
  rw [hz] at h1
  exact h1

theorem sub_nonneg {a b : R} (h : F.le b a) : F.le F.zero (F.sub a b) := by
  have h1 := F.add_le_add_right (F.neg b) h
  rw [F.add_neg_cancel] at h1
  exact h1

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (F.sub a b)) : F.le b a := by
  have h1 := F.add_le_add_right b h
  rw [F.zero_add] at h1
  unfold sub at h1
  rw [F.add_assoc, F.neg_add_cancel, F.add_zero] at h1
  exact h1

theorem zero_le_one : F.le F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hneg : F.le F.zero (F.neg F.one) := F.neg_nonneg_of_nonpos h
    have hsq := F.mul_nonneg _ _ hneg hneg
    rw [F.neg_mul_neg, F.one_mul] at hsq
    exact hsq

theorem zero_lt_one : F.lt F.zero F.one :=
  ⟨F.zero_le_one, F.zero_ne_one⟩

theorem lt_irrefl (a : R) : ¬ F.lt a a := fun ⟨_, hne⟩ => hne rfl

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b := h.1

theorem ne_of_lt {a b : R} (h : F.lt a b) : a ≠ b := h.2

theorem lt_of_le_of_lt {a b c : R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c :=
  ⟨F.le_trans a b c h1 h2.1, fun heq => by
    subst heq
    exact h2.2 (F.le_antisymm b a h2.1 h1)⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c :=
  ⟨F.le_trans a b c h1.1 h2, fun heq => by
    subst heq
    exact h1.2 (F.le_antisymm a b h1.1 h2)⟩

theorem lt_trans {a b c : R} (h1 : F.lt a b) (h2 : F.lt b c) : F.lt a c :=
  F.lt_of_lt_of_le h1 h2.1

theorem add_lt_add_left {a b : R} (c : R) (h : F.lt a b) :
    F.lt (F.add c a) (F.add c b) :=
  ⟨F.add_le_add_left a b c h.1, fun heq => h.2 (F.add_left_cancel heq)⟩

theorem add_lt_add_right {a b : R} (c : R) (h : F.lt a b) :
    F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left c h

theorem add_pos {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.add a b) := by
  have h1 := F.add_lt_add_left a hb
  rw [F.add_zero] at h1
  exact F.lt_trans ha h1

theorem add_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.add a b) := by
  have h := F.add_le_add ha hb
  rw [F.zero_add] at h
  exact h

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  have hsub := F.sub_nonneg h
  have hm := F.mul_nonneg c (F.sub b a) hc hsub
  unfold sub at hm
  rw [F.left_distrib, F.mul_neg] at hm
  exact F.le_of_sub_nonneg hm

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_le_mul_of_nonneg_left h hc

theorem mul_ne_zero {a b : R} (ha : a ≠ F.zero) (hb : b ≠ F.zero) :
    F.mul a b ≠ F.zero := fun h => by
  have h1 := congrArg (F.mul (F.inv a)) h
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv_cancel a ha, F.one_mul, F.mul_zero] at h1
  exact hb h1

theorem mul_pos {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) :
    F.lt F.zero (F.mul a b) :=
  ⟨F.mul_nonneg a b ha.1 hb.1,
   Ne.symm (F.mul_ne_zero (Ne.symm ha.2) (Ne.symm hb.2))⟩

theorem mul_lt_mul_of_pos_left {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  refine ⟨F.mul_le_mul_of_nonneg_left h.1 hc.1, fun heq => h.2 ?_⟩
  have h1 := congrArg (F.mul (F.inv c)) heq
  rw [← F.mul_assoc, ← F.mul_assoc, F.mul_comm (F.inv c) c,
      F.mul_inv_cancel c (Ne.symm hc.2), F.one_mul, F.one_mul] at h1
  exact h1

theorem mul_lt_mul_of_pos_right {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact F.mul_lt_mul_of_pos_left h hc

theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have hne : F.inv a ≠ F.zero := fun h0 => by
    have h1 := F.mul_inv_cancel a (Ne.symm ha.2)
    rw [h0, F.mul_zero] at h1
    exact F.zero_ne_one h1
  cases F.le_total F.zero (F.inv a) with
  | inl hle => exact ⟨hle, Ne.symm hne⟩
  | inr hge =>
    have hneg : F.le F.zero (F.neg (F.inv a)) := F.neg_nonneg_of_nonpos hge
    have hm := F.mul_nonneg a (F.neg (F.inv a)) ha.1 hneg
    rw [F.mul_neg, F.mul_inv_cancel a (Ne.symm ha.2)] at hm
    have h1 := F.add_le_add_left _ _ F.one hm
    rw [F.add_zero, F.add_neg_cancel] at h1
    exact absurd (F.le_antisymm F.zero F.one F.zero_le_one h1) F.zero_ne_one

theorem sub_pos {a b : R} (h : F.lt b a) : F.lt F.zero (F.sub a b) :=
  ⟨F.sub_nonneg h.1, fun heq => by
    have h1 := congrArg (F.add · b) heq
    dsimp [sub] at h1
    rw [F.zero_add, F.add_assoc, F.neg_add_cancel, F.add_zero] at h1
    exact h.2 h1⟩

theorem abs_of_nonneg {a : R} (h : F.le F.zero a) : F.abs a = a := by
  unfold abs
  simp [h]

theorem abs_nonneg (a : R) : F.le F.zero (F.abs a) := by
  unfold abs
  split
  · assumption
  · rename_i h
    cases F.le_total F.zero a with
    | inl hle => exact absurd hle h
    | inr hge => exact F.neg_nonneg_of_nonpos hge

theorem abs_of_nonpos {a : R} (h : F.le a F.zero) : F.abs a = F.neg a := by
  unfold abs
  by_cases h0 : F.le F.zero a
  · have ha0 : a = F.zero := F.le_antisymm a F.zero h h0
    subst ha0
    have hz : F.neg F.zero = F.zero := by
      apply F.add_left_cancel (a := F.zero)
      rw [F.add_neg_cancel, F.zero_add]
    simp only [h0, ↓reduceIte, hz]
  · simp only [h0, ↓reduceIte]

theorem le_abs (a : R) : F.le a (F.abs a) := by
  cases F.le_total F.zero a with
  | inl h => rw [F.abs_of_nonneg h]; exact F.le_refl a
  | inr h =>
    rw [F.abs_of_nonpos h]
    exact F.le_trans a F.zero (F.neg a) h (F.neg_nonneg_of_nonpos h)

theorem neg_le_abs (a : R) : F.le (F.neg a) (F.abs a) := by
  cases F.le_total F.zero a with
  | inl h =>
    rw [F.abs_of_nonneg h]
    have hn : F.le (F.neg a) F.zero := by
      have h1 := F.neg_le_neg h
      have hz : F.neg F.zero = F.zero := by
        apply F.add_left_cancel (a := F.zero)
        rw [F.add_neg_cancel, F.zero_add]
      rw [hz] at h1
      exact h1
    exact F.le_trans _ F.zero _ hn h
  | inr h =>
    rw [F.abs_of_nonpos h]
    exact F.le_refl _

theorem abs_eq_zero (a : R) : F.abs a = F.zero ↔ a = F.zero := by
  constructor
  · intro h
    have h1 := F.le_abs a
    have h2 := F.neg_le_abs a
    rw [h] at h1 h2
    have h3 : F.le F.zero a := by
      have h4 := F.neg_le_neg h2
      rw [F.neg_neg] at h4
      have hz : F.neg F.zero = F.zero := by
        apply F.add_left_cancel (a := F.zero)
        rw [F.add_neg_cancel, F.zero_add]
      rw [hz] at h4
      exact h4
    exact F.le_antisymm a F.zero h1 h3
  · intro h
    subst h
    exact F.abs_of_nonneg (F.le_refl F.zero)

theorem abs_add_le (a b : R) : F.le (F.abs (F.add a b)) (F.add (F.abs a) (F.abs b)) := by
  cases F.le_total F.zero (F.add a b) with
  | inl h =>
    rw [F.abs_of_nonneg h]
    exact F.add_le_add (F.le_abs a) (F.le_abs b)
  | inr h =>
    rw [F.abs_of_nonpos h]
    have hneg : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
      apply F.add_left_cancel (a := F.add a b)
      rw [F.add_neg_cancel, F.add_assoc, ← F.add_assoc b (F.neg a),
          F.add_comm b (F.neg a), F.add_assoc (F.neg a), F.add_neg_cancel,
          F.add_zero, F.add_neg_cancel]
    rw [hneg]
    exact F.add_le_add (F.neg_le_abs a) (F.neg_le_abs b)

theorem abs_mul (a b : R) : F.abs (F.mul a b) = F.mul (F.abs a) (F.abs b) := by
  cases F.le_total F.zero a with
  | inl ha =>
    cases F.le_total F.zero b with
    | inl hb =>
      rw [F.abs_of_nonneg ha, F.abs_of_nonneg hb, F.abs_of_nonneg (F.mul_nonneg a b ha hb)]
    | inr hb =>
      have hnb : F.le F.zero (F.neg b) := F.neg_nonneg_of_nonpos hb
      have hprod : F.le (F.mul a b) F.zero := by
        have h1 := F.mul_nonneg a (F.neg b) ha hnb
        rw [F.mul_neg] at h1
        have h2 := F.neg_le_neg h1
        rw [F.neg_neg] at h2
        have hz : F.neg F.zero = F.zero := by
          apply F.add_left_cancel (a := F.zero)
          rw [F.add_neg_cancel, F.zero_add]
        rw [hz] at h2
        exact h2
      rw [F.abs_of_nonneg ha, F.abs_of_nonpos hb, F.abs_of_nonpos hprod, F.mul_neg]
  | inr ha =>
    have hna : F.le F.zero (F.neg a) := F.neg_nonneg_of_nonpos ha
    cases F.le_total F.zero b with
    | inl hb =>
      have hprod : F.le (F.mul a b) F.zero := by
        have h1 := F.mul_nonneg (F.neg a) b hna hb
        rw [F.neg_mul] at h1
        have h2 := F.neg_le_neg h1
        rw [F.neg_neg] at h2
        have hz : F.neg F.zero = F.zero := by
          apply F.add_left_cancel (a := F.zero)
          rw [F.add_neg_cancel, F.zero_add]
        rw [hz] at h2
        exact h2
      rw [F.abs_of_nonpos ha, F.abs_of_nonneg hb, F.abs_of_nonpos hprod, F.neg_mul]
    | inr hb =>
      have hnb : F.le F.zero (F.neg b) := F.neg_nonneg_of_nonpos hb
      have hprod : F.le F.zero (F.mul a b) := by
        have h1 := F.mul_nonneg (F.neg a) (F.neg b) hna hnb
        rw [F.neg_mul_neg] at h1
        exact h1
      rw [F.abs_of_nonpos ha, F.abs_of_nonpos hb, F.abs_of_nonneg hprod, F.neg_mul_neg]

theorem npow_zero (a : R) : F.npow a 0 = F.one := rfl

theorem npow_succ (a : R) (n : Nat) : F.npow a (n + 1) = F.mul a (F.npow a n) := rfl

theorem npow_pos {a : R} (ha : F.lt F.zero a) : ∀ n : Nat, F.lt F.zero (F.npow a n)
  | 0 => F.zero_lt_one
  | n + 1 => F.mul_pos ha (npow_pos ha n)

theorem npow_nonneg {a : R} (ha : F.le F.zero a) : ∀ n : Nat, F.le F.zero (F.npow a n)
  | 0 => F.zero_le_one
  | n + 1 => F.mul_nonneg a (F.npow a n) ha (npow_nonneg ha n)

theorem npow_mul_inv {a : R} (ha : a ≠ F.zero) :
    ∀ n : Nat, F.mul (F.npow a n) (F.npow (F.inv a) n) = F.one
  | 0 => F.one_mul F.one
  | n + 1 => by
    rw [npow_succ, npow_succ]
    calc
      F.mul (F.mul a (F.npow a n)) (F.mul (F.inv a) (F.npow (F.inv a) n))
          = F.mul (F.mul a (F.inv a)) (F.mul (F.npow a n) (F.npow (F.inv a) n)) := by
            rw [F.mul_assoc, ← F.mul_assoc (F.npow a n), F.mul_comm (F.npow a n) (F.inv a),
                F.mul_assoc (F.inv a), ← F.mul_assoc]
      _ = F.mul F.one F.one := by rw [F.mul_inv_cancel a ha, npow_mul_inv ha n]
      _ = F.one := F.one_mul F.one

theorem ofNat_eq_rec : ∀ n : Nat, F.ofNat n = Nat.rec F.zero (fun _ acc => F.add acc F.one) n
  | 0 => rfl
  | n + 1 => by
    show F.add (F.ofNat n) F.one = F.add (Nat.rec F.zero (fun _ acc => F.add acc F.one) n) F.one
    rw [ofNat_eq_rec n]

theorem ofNat_nonneg : ∀ n : Nat, F.le F.zero (F.ofNat n)
  | 0 => F.le_refl F.zero
  | n + 1 => F.add_nonneg (ofNat_nonneg n) F.zero_le_one

theorem ofNat_mono {m n : Nat} (h : m ≤ n) : F.le (F.ofNat m) (F.ofNat n) := by
  induction h with
  | refl => exact F.le_refl _
  | @step k _ ih =>
    have hstep : F.le (F.ofNat k) (F.add (F.ofNat k) F.one) := by
      have h1 := F.add_le_add_left F.zero F.one (F.ofNat k) F.zero_le_one
      rw [F.add_zero] at h1
      exact h1
    exact F.le_trans _ _ _ ih hstep

theorem ofNat_lt_succ (n : Nat) : F.lt (F.ofNat n) (F.ofNat (n + 1)) := by
  show F.lt (F.ofNat n) (F.add (F.ofNat n) F.one)
  have h := F.add_lt_add_left (F.ofNat n) F.zero_lt_one
  rw [F.add_zero] at h
  exact h

theorem bernoulli {δ : R} (hδ : F.le F.zero δ) :
    ∀ n : Nat, F.le (F.add F.one (F.mul (F.ofNat n) δ)) (F.npow (F.add F.one δ) n)
  | 0 => by
    rw [ofNat, F.zero_mul, F.add_zero, npow_zero]
    exact F.le_refl F.one
  | n + 1 => by
    have ih := bernoulli hδ n
    have h1δ : F.le F.zero (F.add F.one δ) := F.add_nonneg F.zero_le_one hδ
    have hmul := F.mul_le_mul_of_nonneg_left ih h1δ
    rw [npow_succ]
    refine F.le_trans _ _ _ ?_ hmul
    have hexp : F.mul (F.add F.one δ) (F.add F.one (F.mul (F.ofNat n) δ)) =
        F.add (F.add F.one (F.mul (F.ofNat (n + 1)) δ)) (F.mul δ (F.mul (F.ofNat n) δ)) := by
      rw [F.right_distrib, F.one_mul, F.left_distrib, F.mul_one]
      show F.add (F.add F.one (F.mul (F.ofNat n) δ)) (F.add δ (F.mul δ (F.mul (F.ofNat n) δ))) =
        F.add (F.add F.one (F.mul (F.add (F.ofNat n) F.one) δ)) (F.mul δ (F.mul (F.ofNat n) δ))
      rw [F.right_distrib, F.one_mul]
      rw [← F.add_assoc, F.add_assoc F.one (F.mul (F.ofNat n) δ) δ]
    rw [hexp]
    have hrem : F.le F.zero (F.mul δ (F.mul (F.ofNat n) δ)) :=
      F.mul_nonneg _ _ hδ (F.mul_nonneg _ _ (F.ofNat_nonneg n) hδ)
    have hle := F.add_le_add_left F.zero _ (F.add F.one (F.mul (F.ofNat (n + 1)) δ)) hrem
    rw [F.add_zero] at hle
    exact hle

theorem exists_npow_mul_lt {α c ε : R}
    (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one)
    (_hc : F.le F.zero c) (hε : F.lt F.zero ε) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → F.lt (F.mul (F.npow α n) c) ε := by
  let δ := F.mul (F.sub F.one α) (F.inv α)
  have hδ : F.lt F.zero δ := F.mul_pos (F.sub_pos hα1) (F.inv_pos hα0)
  have h1δ : F.add F.one δ = F.inv α := by
    show F.add F.one (F.mul (F.add F.one (F.neg α)) (F.inv α)) = F.inv α
    rw [F.right_distrib, F.one_mul, F.neg_mul, F.mul_inv_cancel α (Ne.symm hα0.2)]
    rw [F.add_comm (F.inv α) (F.neg F.one), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  let target := F.mul c (F.inv (F.mul ε δ))
  have ⟨M, hM⟩ := F.ofNat_arch target
  have hM' : F.le target (F.ofNat M) := by
    rw [F.ofNat_eq_rec M]
    exact hM
  refine ⟨M + 1, fun n hn => ?_⟩
  have hMlt : F.lt (F.ofNat M) (F.ofNat n) :=
    F.lt_of_lt_of_le (F.ofNat_lt_succ M) (F.ofNat_mono hn)
  have htn : F.lt target (F.ofNat n) := F.lt_of_le_of_lt hM' hMlt
  have hεδ : F.lt F.zero (F.mul ε δ) := F.mul_pos hε hδ
  have hmul1 := F.mul_lt_mul_of_pos_right htn hεδ
  have htarget_cancel : F.mul target (F.mul ε δ) = c := by
    dsimp [target]
    rw [F.mul_assoc, F.mul_comm (F.inv (F.mul ε δ)), F.mul_inv_cancel _ (Ne.symm hεδ.2), F.mul_one]
  rw [htarget_cancel] at hmul1
  have hbern := F.bernoulli hδ.1 n
  rw [h1δ] at hbern
  have h1_lt : F.lt (F.mul (F.ofNat n) δ) (F.add F.one (F.mul (F.ofNat n) δ)) := by
    have h := F.add_lt_add_right (F.mul (F.ofNat n) δ) F.zero_lt_one
    rw [F.zero_add] at h
    exact h
  have hchain : F.lt c (F.mul ε (F.npow (F.inv α) n)) := by
    have h2 : F.lt (F.mul (F.ofNat n) (F.mul ε δ)) (F.mul ε (F.npow (F.inv α) n)) := by
      have hre : F.mul (F.ofNat n) (F.mul ε δ) = F.mul ε (F.mul (F.ofNat n) δ) := by
        rw [← F.mul_assoc, F.mul_comm (F.ofNat n) ε, F.mul_assoc]
      rw [hre]
      exact F.mul_lt_mul_of_pos_left (F.lt_of_lt_of_le h1_lt hbern) hε
    exact F.lt_trans hmul1 h2
  have hαn_pos := F.npow_pos hα0 n
  have hfinal := F.mul_lt_mul_of_pos_left hchain hαn_pos
  have hrhs : F.mul (F.npow α n) (F.mul ε (F.npow (F.inv α) n)) = ε := by
    rw [F.mul_comm ε, ← F.mul_assoc, F.npow_mul_inv (Ne.symm hα0.2) n, F.one_mul]
  rw [hrhs] at hfinal
  exact hfinal

theorem zpow_pos {a : R} (ha : F.lt F.zero a) : ∀ z : Int, F.lt F.zero (F.zpow a z)
  | Int.ofNat n => F.npow_pos ha n
  | Int.negSucc n => F.npow_pos (F.inv_pos ha) (n + 1)

theorem zpow_add_one {a : R} (ha : a ≠ F.zero) :
    ∀ z : Int, F.zpow a (z + 1) = F.mul a (F.zpow a z)
  | Int.ofNat n => by
    show F.zpow a (Int.ofNat (n + 1)) = F.mul a (F.npow a n)
    rfl
  | Int.negSucc 0 => by
    show F.zpow a (Int.ofNat 0) = F.mul a (F.npow (F.inv a) 1)
    simp only [zpow, npow, F.mul_one, F.mul_inv_cancel a ha]
  | Int.negSucc (n + 1) => by
    show F.zpow a (Int.negSucc n) = F.mul a (F.npow (F.inv a) (n + 2))
    simp only [zpow, npow]
    rw [← F.mul_assoc, F.mul_inv_cancel a ha, F.one_mul]

end Lemmas

end ArchimedeanOrderedField

/-! ## Section 3: Ordered Normed Space with Normal Cone K -/

structure OrderedNormedSpace (R : Type u) (F : ArchimedeanOrderedField R) (Y : Type v) where
  zero : Y
  add : Y → Y → Y
  neg : Y → Y
  smul : R → Y → Y
  le : Y → Y → Prop
  norm : Y → R
  normalConst : R
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul F.one x = x
  mul_smul : ∀ r s x, smul (F.mul r s) x = smul r (smul s x)
  smul_add : ∀ r x y, smul r (add x y) = add (smul r x) (smul r y)
  add_smul : ∀ r s x, smul (F.add r s) x = add (smul r x) (smul s x)
  le_refl : ∀ x, le x x
  le_trans : ∀ x y z, le x y → le y z → le x z
  le_antisymm : ∀ x y, le x y → le y x → x = y
  add_le_add_left : ∀ x y z, le x y → le (add z x) (add z y)
  smul_nonneg : ∀ r x, F.le F.zero r → le zero x → le zero (smul r x)
  norm_nonneg : ∀ x, F.le F.zero (norm x)
  norm_eq_zero : ∀ x, norm x = F.zero ↔ x = zero
  norm_smul : ∀ r x, norm (smul r x) = F.mul (F.abs r) (norm x)
  norm_add_le : ∀ x y, F.le (norm (add x y)) (F.add (norm x) (norm y))
  normalConst_pos : F.lt F.zero normalConst
  normal_cone : ∀ x y, le zero x → le x y → F.le (norm x) (F.mul normalConst (norm y))

namespace OrderedNormedSpace

def InCone {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
    (S : OrderedNormedSpace R F Y) (y : Y) : Prop :=
  S.le S.zero y

section Lemmas

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable (S : OrderedNormedSpace R F Y)

theorem add_zero (x : Y) : S.add x S.zero = x := by
  rw [S.add_comm, S.zero_add]

theorem neg_add_cancel (x : Y) : S.add (S.neg x) x = S.zero := by
  rw [S.add_comm, S.add_neg_cancel]

theorem add_left_cancel {x y z : Y} (h : S.add x y = S.add x z) : y = z := by
  have h1 := congrArg (S.add (S.neg x)) h
  rw [← S.add_assoc, ← S.add_assoc, S.neg_add_cancel, S.zero_add, S.zero_add] at h1
  exact h1

theorem zero_smul (x : Y) : S.smul F.zero x = S.zero := by
  have h : S.add (S.smul F.zero x) (S.smul F.zero x) = S.add (S.smul F.zero x) S.zero := by
    rw [← S.add_smul, F.zero_add, S.add_zero]
  exact S.add_left_cancel h

theorem smul_zero (r : R) : S.smul r S.zero = S.zero := by
  have h : S.add (S.smul r S.zero) (S.smul r S.zero) = S.add (S.smul r S.zero) S.zero := by
    rw [← S.smul_add, S.zero_add, S.add_zero]
  exact S.add_left_cancel h

theorem add_le_add_right {x y : Y} (z : Y) (h : S.le x y) :
    S.le (S.add x z) (S.add y z) := by
  rw [S.add_comm x z, S.add_comm y z]
  exact S.add_le_add_left x y z h

theorem add_le_add {x1 y1 x2 y2 : Y} (h1 : S.le x1 y1) (h2 : S.le x2 y2) :
    S.le (S.add x1 x2) (S.add y1 y2) :=
  S.le_trans _ _ _ (S.add_le_add_right x2 h1) (S.add_le_add_left x2 y2 y1 h2)

theorem cone_add {x y : Y} (hx : S.InCone x) (hy : S.InCone y) : S.InCone (S.add x y) := by
  have h := S.add_le_add hx hy
  rw [S.zero_add] at h
  exact h

theorem cone_pointed {x : Y} (hx : S.InCone x) (hnx : S.InCone (S.neg x)) : x = S.zero := by
  have h1 := S.add_le_add_left S.zero (S.neg x) x hnx
  rw [S.add_zero, S.add_neg_cancel] at h1
  exact S.le_antisymm x S.zero h1 hx

theorem le_add_of_nonneg_right {x y : Y} (hy : S.InCone y) : S.le x (S.add x y) := by
  have h := S.add_le_add_left S.zero y x hy
  rw [S.add_zero] at h
  exact h

theorem le_add_of_nonneg_left {x y : Y} (hx : S.InCone x) : S.le y (S.add x y) := by
  rw [S.add_comm]
  exact S.le_add_of_nonneg_right hx

theorem smul_le_smul_of_nonneg_right {r s : R} {x : Y}
    (hrs : F.le r s) (hx : S.InCone x) : S.le (S.smul r x) (S.smul s x) := by
  have hsub : F.le F.zero (F.sub s r) := F.sub_nonneg hrs
  have hsm := S.smul_nonneg (F.sub s r) x hsub hx
  have hadd := S.add_le_add_left S.zero (S.smul (F.sub s r) x) (S.smul r x) hsm
  rw [S.add_zero, ← S.add_smul] at hadd
  have hr : F.add r (F.sub s r) = s := by
    dsimp [ArchimedeanOrderedField.sub]
    rw [F.add_comm s (F.neg r), ← F.add_assoc, F.add_neg_cancel, F.zero_add]
  rw [hr] at hadd
  exact hadd

theorem smul_le_smul_of_nonneg_left {r : R} {x y : Y}
    (hr : F.le F.zero r) (hxy : S.le x y) : S.le (S.smul r x) (S.smul r y) := by
  have hdiff : S.le S.zero (S.add y (S.neg x)) := by
    have h1 := S.add_le_add_right (S.neg x) hxy
    rw [S.add_neg_cancel] at h1
    exact h1
  have hsm := S.smul_nonneg r (S.add y (S.neg x)) hr hdiff
  have hadd := S.add_le_add_left S.zero (S.smul r (S.add y (S.neg x))) (S.smul r x) hsm
  rw [S.add_zero, ← S.smul_add, S.add_comm y (S.neg x), ← S.add_assoc,
      S.add_neg_cancel, S.zero_add] at hadd
  exact hadd

theorem smul_eq_zero_iff {r : R} {x : Y} :
    S.smul r x = S.zero ↔ r = F.zero ∨ x = S.zero := by
  constructor
  · intro h
    cases Classical.em (r = F.zero) with
    | inl hr => exact Or.inl hr
    | inr hr =>
      right
      have h1 := congrArg (S.smul (F.inv r)) h
      rw [← S.mul_smul, F.mul_comm (F.inv r) r, F.mul_inv_cancel r hr,
          S.one_smul, S.smul_zero] at h1
      exact h1
  · intro h
    cases h with
    | inl hr => rw [hr, S.zero_smul]
    | inr hx => rw [hx, S.smul_zero]

theorem norm_zero : S.norm S.zero = F.zero :=
  (S.norm_eq_zero S.zero).mpr rfl

theorem norm_pos_of_ne_zero {x : Y} (hx : x ≠ S.zero) : F.lt F.zero (S.norm x) :=
  ⟨S.norm_nonneg x, fun h => hx ((S.norm_eq_zero x).mp h.symm)⟩

end Lemmas

end OrderedNormedSpace

/-! ## Section 4: K-Metrics, Linear Positive Operators, and Dynamical Definitions -/

structure KMetric {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
    (S : OrderedNormedSpace R F Y) (X : Type w) where
  dist : X → X → Y
  nonneg : ∀ x y, S.InCone (dist x y)
  eq_zero_iff : ∀ x y, dist x y = S.zero ↔ x = y
  symm : ∀ x y, dist x y = dist y x
  triangle : ∀ x y z, S.le (dist x z) (S.add (dist x y) (dist y z))

structure LinearPositiveOp {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
    (S : OrderedNormedSpace R F Y) where
  fn : Y → Y
  map_add : ∀ x y, fn (S.add x y) = S.add (fn x) (fn y)
  map_smul : ∀ r x, fn (S.smul r x) = S.smul r (fn x)
  map_nonneg : ∀ x, S.InCone x → S.InCone (fn x)

namespace LinearPositiveOp

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable {S : OrderedNormedSpace R F Y}

theorem map_zero (Q : LinearPositiveOp S) : Q.fn S.zero = S.zero := by
  have h := Q.map_smul F.zero S.zero
  rw [S.zero_smul, S.zero_smul] at h
  exact h

theorem map_mono (Q : LinearPositiveOp S) {x y : Y} (hxy : S.le x y) :
    S.le (Q.fn x) (Q.fn y) := by
  have hdiff : S.InCone (S.add y (S.neg x)) := by
    have h1 := S.add_le_add_right (S.neg x) hxy
    rw [S.add_neg_cancel] at h1
    exact h1
  have hq := Q.map_nonneg _ hdiff
  have hadd := S.add_le_add_left S.zero _ (Q.fn x) hq
  rw [S.add_zero, ← Q.map_add, S.add_comm y (S.neg x), ← S.add_assoc,
      S.add_neg_cancel, S.zero_add] at hadd
  exact hadd

def smulOp (α : R) (hα : F.le F.zero α) : LinearPositiveOp S where
  fn := fun y => S.smul α y
  map_add := fun x y => S.smul_add α x y
  map_smul := fun r x => by rw [← S.mul_smul, F.mul_comm α r, S.mul_smul]
  map_nonneg := fun x hx => S.smul_nonneg α x hα hx

theorem iter_smulOp (α : R) (hα : F.le F.zero α) :
    ∀ (n : Nat) (y : Y), iter (smulOp (S := S) α hα).fn n y = S.smul (F.npow α n) y
  | 0, y => by simp [iter, ArchimedeanOrderedField.npow, S.one_smul]
  | n + 1, y => by
    rw [iter_succ, iter_smulOp α hα n y]
    rw [ArchimedeanOrderedField.npow_succ, S.mul_smul]
    rfl

end LinearPositiveOp

section Definitions

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable {S : OrderedNormedSpace R F Y} {X : Type w}

def Converges (d : KMetric S X) (seq : Nat → X) (lim : X) : Prop :=
  ∀ ε : R, F.lt F.zero ε → ∃ N : Nat, ∀ n : Nat, N ≤ n → F.lt (S.norm (d.dist (seq n) lim)) ε

def IsCauchy (d : KMetric S X) (seq : Nat → X) : Prop :=
  ∀ ε : R, F.lt F.zero ε →
    ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n → F.lt (S.norm (d.dist (seq m) (seq n))) ε

def IsComplete (d : KMetric S X) : Prop :=
  ∀ seq : Nat → X, IsCauchy d seq → ∃ lim : X, Converges d seq lim

def OpConvergesToZero (Q : LinearPositiveOp S) : Prop :=
  ∀ y : Y, ∀ ε : R, F.lt F.zero ε →
    ∃ N : Nat, ∀ n : Nat, N ≤ n → F.lt (S.norm (iter Q.fn n y)) ε

def IsSchroderPair (A : X → X) (ψ : X → Y) (Q : LinearPositiveOp S) : Prop :=
  (∀ x, S.InCone (ψ x)) ∧
  (∀ x, S.le (ψ (A x)) (Q.fn (ψ x))) ∧
  OpConvergesToZero Q

def IsQContraction (d : KMetric S X) (Q : LinearPositiveOp S) (A : X → X) : Prop :=
  ∀ x y, S.le (d.dist (A x) (A y)) (Q.fn (d.dist x y))

def IsConeNonexpansive (d : KMetric S X) (A : X → X) : Prop :=
  ∀ x y, S.le (d.dist (A x) (A y)) (d.dist x y)

def IsContinuous (d : KMetric S X) (A : X → X) : Prop :=
  ∀ (seq : Nat → X) (x : X), Converges d seq x → Converges d (fun n => A (seq n)) (A x)

def IsOrbitallyContinuous (d : KMetric S X) (A : X → X) : Prop :=
  ∀ (x0 : X) (sub : Nat → Nat),
    (∀ k, sub k < sub (k + 1)) →
    ∀ z : X, Converges d (fun k => iter A (sub k) x0) z →
      Converges d (fun k => A (iter A (sub k) x0)) (A z)

def IsPicardOperator (d : KMetric S X) (A : X → X) : Prop :=
  ∃ xStar : X,
    A xStar = xStar ∧
    (∀ y, A y = y → y = xStar) ∧
    (∀ x, Converges d (fun n => iter A n x) xStar)

def IsWeaklyPicardOperator (d : KMetric S X) (A : X → X) : Prop :=
  ∀ x : X, ∃ xStar : X, A xStar = xStar ∧ Converges d (fun n => iter A n x) xStar

/-- Hypothesis of Open question 2A: F_A = F_{A^n} = {x*} for every n ∈ ℕ*. -/
def IsBessaga (A : X → X) (xStar : X) : Prop :=
  A xStar = xStar ∧ ∀ n : Nat, 0 < n → ∀ x : X, iter A n x = x → x = xStar

/-- Hypothesis of Open question 2B: F_A = F_{A^n} ≠ ∅ for every n ∈ ℕ*. -/
def IsWeaklyBessaga (A : X → X) : Prop :=
  (∃ xStar : X, A xStar = xStar) ∧
  ∀ n : Nat, 0 < n → ∀ x : X, iter A n x = x → A x = x

theorem smulOp_converges_to_zero {α : R} (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one) :
    OpConvergesToZero (LinearPositiveOp.smulOp (S := S) α hα0.1) := by
  intro y ε hε
  have ⟨N, hN⟩ := F.exists_npow_mul_lt hα0 hα1 (S.norm_nonneg y) hε
  refine ⟨N, fun n hn => ?_⟩
  rw [LinearPositiveOp.iter_smulOp α hα0.1 n y, S.norm_smul,
      F.abs_of_nonneg (F.npow_nonneg hα0.1 n)]
  exact hN n hn

theorem continuous_of_coneNonexpansive {d : KMetric S X} {A : X → X}
    (hnonexp : IsConeNonexpansive d A) : IsContinuous d A := by
  intro seq x hconv ε hε
  let δ := F.mul ε (F.inv S.normalConst)
  have hδ : F.lt F.zero δ := F.mul_pos hε (F.inv_pos S.normalConst_pos)
  have ⟨N, hN⟩ := hconv δ hδ
  refine ⟨N, fun n hn => ?_⟩
  have hnorm : F.le (S.norm (d.dist (A (seq n)) (A x)))
      (F.mul S.normalConst (S.norm (d.dist (seq n) x))) :=
    S.normal_cone _ _ (d.nonneg _ _) (hnonexp (seq n) x)
  have hlt : F.lt (F.mul S.normalConst (S.norm (d.dist (seq n) x))) ε := by
    have h1 := F.mul_lt_mul_of_pos_left (hN n hn) S.normalConst_pos
    have h2 : F.mul S.normalConst δ = ε := by
      dsimp [δ]
      rw [F.mul_comm ε, ← F.mul_assoc, F.mul_inv_cancel _ (Ne.symm S.normalConst_pos.2), F.one_mul]
    rw [h2] at h1
    exact h1
  exact F.lt_of_le_of_lt hnorm hlt

theorem orbitallyContinuous_of_continuous {d : KMetric S X} {A : X → X}
    (hcont : IsContinuous d A) : IsOrbitallyContinuous d A :=
  fun x0 sub _ z hconv => hcont (fun k => iter A (sub k) x0) z hconv

end Definitions

/-! ## Section 5: Lemmas 2.1 and 2.2 (Complete K-Metrics Generated by K-Functionals) -/

section FunctionalKMetrics

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable {S : OrderedNormedSpace R F Y} {X : Type w}

/-- Lemma 2.1 of Rus–Petrușel–Șerban (2006): K-metric generated by ψ : X → K with Z_ψ = {x*}. -/
noncomputable def kmetricOfFunctional (ψ : X → Y) (xStar : X)
    (hnonneg : ∀ x, S.InCone (ψ x))
    (hzero : ∀ x, ψ x = S.zero ↔ x = xStar) : KMetric S X where
  dist := fun x y => if x = y then S.zero else S.add (ψ x) (ψ y)
  nonneg := fun x y => by
    by_cases h : x = y
    · simp only [h, ↓reduceIte]; exact S.le_refl S.zero
    · simp only [h, ↓reduceIte]; exact S.cone_add (hnonneg x) (hnonneg y)
  eq_zero_iff := fun x y => by
    constructor
    · intro h
      by_cases hxy : x = y
      · exact hxy
      · simp only [hxy, ↓reduceIte] at h
        have hle : S.le (ψ x) S.zero := by
          have h1 := S.le_add_of_nonneg_right (x := ψ x) (hnonneg y)
          rw [h] at h1
          exact h1
        have hx0 : ψ x = S.zero := S.le_antisymm _ _ hle (hnonneg x)
        rw [hx0, S.zero_add] at h
        have hx : x = xStar := (hzero x).mp hx0
        have hy : y = xStar := (hzero y).mp h
        exact absurd (hx.trans hy.symm) hxy
    · intro h
      simp only [h, ↓reduceIte]
  symm := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
    · have hyx : y ≠ x := fun h => hxy h.symm
      simp only [hxy, hyx, ↓reduceIte, S.add_comm]
  triangle := fun x y z => by
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      have h1 : S.InCone (if x = y then S.zero else S.add (ψ x) (ψ y)) := by
        by_cases h : x = y
        · simp only [h, ↓reduceIte]; exact S.le_refl S.zero
        · simp only [h, ↓reduceIte]; exact S.cone_add (hnonneg x) (hnonneg y)
      have h2 : S.InCone (if y = x then S.zero else S.add (ψ y) (ψ x)) := by
        by_cases h : y = x
        · simp only [h, ↓reduceIte]; exact S.le_refl S.zero
        · simp only [h, ↓reduceIte]; exact S.cone_add (hnonneg y) (hnonneg x)
      exact S.cone_add h1 h2
    · by_cases hxy : x = y
      · subst hxy
        simp only [hxz, ↓reduceIte, S.zero_add]
        exact S.le_refl _
      · by_cases hyz : y = z
        · subst hyz
          simp only [hxy, ↓reduceIte, S.add_zero]
          exact S.le_refl _
        · simp only [hxz, hxy, hyz, ↓reduceIte]
          have hre : S.add (S.add (ψ x) (ψ y)) (S.add (ψ y) (ψ z)) =
              S.add (S.add (ψ x) (ψ z)) (S.add (ψ y) (ψ y)) := by
            rw [S.add_assoc, ← S.add_assoc (ψ y) (ψ y) (ψ z),
                S.add_comm (S.add (ψ y) (ψ y)) (ψ z), ← S.add_assoc]
          rw [hre]
          exact S.le_add_of_nonneg_right (S.cone_add (hnonneg y) (hnonneg y))

theorem kmetricOfFunctional_complete (ψ : X → Y) (xStar : X)
    (hnonneg : ∀ x, S.InCone (ψ x))
    (hzero : ∀ x, ψ x = S.zero ↔ x = xStar) :
    IsComplete (kmetricOfFunctional (S := S) ψ xStar hnonneg hzero) := by
  let d := kmetricOfFunctional (S := S) ψ xStar hnonneg hzero
  intro seq hcauchy
  cases Classical.em (∃ a : X, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ seq n = a) with
  | inl hconst =>
    rcases hconst with ⟨a, ha⟩
    refine ⟨a, fun ε hε => ?_⟩
    rcases hcauchy ε hε with ⟨N, hN⟩
    rcases ha N with ⟨m, hm, hma⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [← hma]
    exact hN n m hn hm
  | inr hnotconst =>
    refine ⟨xStar, fun ε hε => ?_⟩
    let δ := F.mul ε (F.inv S.normalConst)
    have hδ : F.lt F.zero δ := F.mul_pos hε (F.inv_pos S.normalConst_pos)
    rcases hcauchy δ hδ with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    by_cases hnx : seq n = xStar
    · have hd0 : d.dist (seq n) xStar = S.zero := (d.eq_zero_iff _ _).mpr hnx
      rw [hd0, S.norm_zero]
      exact hε
    · have hfin : ∃ M : Nat, ∀ m : Nat, M ≤ m → seq m ≠ seq n := by
        cases Classical.em (∃ M : Nat, ∀ m : Nat, M ≤ m → seq m ≠ seq n) with
        | inl h => exact h
        | inr h =>
          exfalso
          apply hnotconst
          refine ⟨seq n, fun M => ?_⟩
          cases Classical.em (∃ m : Nat, M ≤ m ∧ seq m = seq n) with
          | inl hm => exact hm
          | inr hnm =>
            exfalso
            apply h
            exact ⟨M, fun m hm heq => hnm ⟨m, hm, heq⟩⟩
      rcases hfin with ⟨M, hM⟩
      let m := if N ≤ M then M else N
      have hmN : N ≤ m := by
        dsimp [m]
        split
        · assumption
        · exact Nat.le_refl N
      have hmM : M ≤ m := by
        dsimp [m]
        split
        · exact Nat.le_refl M
        · rename_i hlt
          exact Nat.le_of_lt (Nat.lt_of_not_ge hlt)
      have hne : seq n ≠ seq m := Ne.symm (hM m hmM)
      have hdnx : d.dist (seq n) xStar = ψ (seq n) := by
        show (if seq n = xStar then S.zero else S.add (ψ (seq n)) (ψ xStar)) = ψ (seq n)
        simp [hnx, (hzero xStar).mpr rfl, S.add_zero]
      have hdnm : d.dist (seq n) (seq m) = S.add (ψ (seq n)) (ψ (seq m)) := by
        show (if seq n = seq m then S.zero else S.add (ψ (seq n)) (ψ (seq m))) = _
        simp [hne]
      have hle : S.le (d.dist (seq n) xStar) (d.dist (seq n) (seq m)) := by
        rw [hdnx, hdnm]
        exact S.le_add_of_nonneg_right (hnonneg (seq m))
      have hnorm := S.normal_cone _ _ (d.nonneg _ _) hle
      have hlt : F.lt (F.mul S.normalConst (S.norm (d.dist (seq n) (seq m)))) ε := by
        have h1 := F.mul_lt_mul_of_pos_left (hN n m hn hmN) S.normalConst_pos
        have h2 : F.mul S.normalConst δ = ε := by
          dsimp [δ]
          rw [F.mul_comm ε, ← F.mul_assoc, F.mul_inv_cancel _ (Ne.symm S.normalConst_pos.2), F.one_mul]
        rw [h2] at h1
        exact h1
      exact F.lt_of_le_of_lt hnorm hlt

/-- Lemma 2.2 of Rus–Petrușel–Șerban (2006): Partitioned complete K-metric d_ψ. -/
noncomputable def kmetricOfPartition {I : Type w} (part : X → I) (rep : I → X)
    (ψ : X → Y) (e : Y)
    (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (hnonneg : ∀ x, S.InCone (ψ x))
    (hzero : ∀ x, ψ x = S.zero ↔ x = rep (part x)) : KMetric S X where
  dist := fun x y =>
    if x = y then S.zero
    else if part x = part y then S.add (ψ x) (ψ y)
    else S.add (S.add (ψ x) (ψ y)) e
  nonneg := fun x y => by
    by_cases hxy : x = y
    · simp only [hxy, ↓reduceIte]; exact S.le_refl S.zero
    · by_cases hp : part x = part y
      · simp only [hxy, hp, ↓reduceIte]; exact S.cone_add (hnonneg x) (hnonneg y)
      · simp only [hxy, hp, ↓reduceIte]; exact S.cone_add (S.cone_add (hnonneg x) (hnonneg y)) he_cone
  eq_zero_iff := fun x y => by
    constructor
    · intro h
      by_cases hxy : x = y
      · exact hxy
      · by_cases hp : part x = part y
        · simp only [hxy, hp, ↓reduceIte] at h
          have hle : S.le (ψ x) S.zero := by
            have h1 := S.le_add_of_nonneg_right (x := ψ x) (hnonneg y)
            rw [h] at h1
            exact h1
          have hx0 : ψ x = S.zero := S.le_antisymm _ _ hle (hnonneg x)
          rw [hx0, S.zero_add] at h
          have hx : x = rep (part x) := (hzero x).mp hx0
          have hy : y = rep (part y) := (hzero y).mp h
          rw [hp] at hx
          exact absurd (hx.trans hy.symm) hxy
        · simp only [hxy, hp, ↓reduceIte] at h
          have hle : S.le e S.zero := by
            have h1 := S.le_add_of_nonneg_left (y := e) (S.cone_add (hnonneg x) (hnonneg y))
            rw [h] at h1
            exact h1
          exact absurd (S.le_antisymm e S.zero hle he_cone) he_ne
    · intro h
      simp only [h, ↓reduceIte]
  symm := fun x y => by
    by_cases hxy : x = y
    · subst hxy; simp only [↓reduceIte]
    · have hyx : y ≠ x := fun h => hxy h.symm
      by_cases hp : part x = part y
      · simp only [hxy, hyx, hp, ↓reduceIte]
        exact S.add_comm (ψ x) (ψ y)
      · have hpy : part y ≠ part x := fun h => hp h.symm
        simp only [hxy, hyx, hp, hpy, ↓reduceIte]
        rw [S.add_comm (ψ x) (ψ y)]
  triangle := fun x y z => by
    have hnonneg_d : ∀ a b, S.InCone (if a = b then S.zero
        else if part a = part b then S.add (ψ a) (ψ b)
        else S.add (S.add (ψ a) (ψ b)) e) := fun a b => by
      by_cases hab : a = b
      · simp only [hab, ↓reduceIte]; exact S.le_refl S.zero
      · by_cases hp : part a = part b
        · simp only [hab, hp, ↓reduceIte]; exact S.cone_add (hnonneg a) (hnonneg b)
        · simp only [hab, hp, ↓reduceIte]; exact S.cone_add (S.cone_add (hnonneg a) (hnonneg b)) he_cone
    have hge_sum : ∀ a b, a ≠ b →
        S.le (S.add (ψ a) (ψ b)) (if a = b then S.zero
          else if part a = part b then S.add (ψ a) (ψ b)
          else S.add (S.add (ψ a) (ψ b)) e) := fun a b hab => by
      by_cases hp : part a = part b
      · simp only [hab, hp, ↓reduceIte]; exact S.le_refl _
      · simp only [hab, hp, ↓reduceIte]; exact S.le_add_of_nonneg_right he_cone
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      exact S.cone_add (hnonneg_d x y) (hnonneg_d y x)
    · by_cases hxy : x = y
      · subst hxy; simp only [hxz, ↓reduceIte, S.zero_add]; exact S.le_refl _
      · by_cases hyz : y = z
        · subst hyz; simp only [hxy, ↓reduceIte, S.add_zero]; exact S.le_refl _
        · have hre : S.add (S.add (ψ x) (ψ y)) (S.add (ψ y) (ψ z)) =
              S.add (S.add (ψ x) (ψ z)) (S.add (ψ y) (ψ y)) := by
            rw [S.add_assoc, ← S.add_assoc (ψ y) (ψ y) (ψ z),
                S.add_comm (S.add (ψ y) (ψ y)) (ψ z), ← S.add_assoc]
          have hcore : S.le (S.add (ψ x) (ψ z))
              (S.add (S.add (ψ x) (ψ y)) (S.add (ψ y) (ψ z))) := by
            rw [hre]
            exact S.le_add_of_nonneg_right (S.cone_add (hnonneg y) (hnonneg y))
          by_cases hpxz : part x = part z
          · have h1 := S.add_le_add (hge_sum x y hxy) (hge_sum y z hyz)
            have h2 := S.le_trans _ _ _ hcore h1
            have hdxz : (if x = z then S.zero else if part x = part z then S.add (ψ x) (ψ z)
                else S.add (S.add (ψ x) (ψ z)) e) = S.add (ψ x) (ψ z) := by
              simp only [hxz, hpxz, ↓reduceIte]
            rw [hdxz]
            exact h2
          · simp only [hxz, hpxz, ↓reduceIte]
            by_cases hpxy : part x = part y
            · have hpyz : part y ≠ part z := fun h => hpxz (hpxy.trans h)
              have hdyz : (if y = z then S.zero else if part y = part z then S.add (ψ y) (ψ z)
                  else S.add (S.add (ψ y) (ψ z)) e) = S.add (S.add (ψ y) (ψ z)) e := by
                simp only [hyz, hpyz, ↓reduceIte]
              rw [hdyz]
              have h1 := S.add_le_add (hge_sum x y hxy) (S.le_refl (S.add (S.add (ψ y) (ψ z)) e))
              refine S.le_trans _ _ _ ?_ h1
              rw [← S.add_assoc]
              exact S.add_le_add_right e hcore
            · have hdxy : (if x = y then S.zero else if part x = part y then S.add (ψ x) (ψ y)
                  else S.add (S.add (ψ x) (ψ y)) e) = S.add (S.add (ψ x) (ψ y)) e := by
                simp only [hxy, hpxy, ↓reduceIte]
              rw [hdxy]
              have h1 := S.add_le_add (S.le_refl (S.add (S.add (ψ x) (ψ y)) e)) (hge_sum y z hyz)
              refine S.le_trans _ _ _ ?_ h1
              have hassoc : S.add (S.add (S.add (ψ x) (ψ y)) e) (S.add (ψ y) (ψ z)) =
                  S.add (S.add (S.add (ψ x) (ψ y)) (S.add (ψ y) (ψ z))) e := by
                rw [S.add_assoc, S.add_comm e (S.add (ψ y) (ψ z)), ← S.add_assoc]
              rw [hassoc]
              exact S.add_le_add_right e hcore

theorem kmetricOfPartition_complete {I : Type w} (part : X → I) (rep : I → X)
    (ψ : X → Y) (e : Y)
    (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (hnonneg : ∀ x, S.InCone (ψ x))
    (hrep_part : ∀ i, part (rep i) = i)
    (hzero : ∀ x, ψ x = S.zero ↔ x = rep (part x)) :
    IsComplete (kmetricOfPartition (S := S) part rep ψ e he_cone he_ne hnonneg hzero) := by
  let d := kmetricOfPartition (S := S) part rep ψ e he_cone he_ne hnonneg hzero
  intro seq hcauchy
  -- Step 1: Eventually seq stays in a single partition block i0.
  let ε0 := F.mul (S.norm e) (F.inv S.normalConst)
  have hε0 : F.lt F.zero ε0 :=
    F.mul_pos (S.norm_pos_of_ne_zero he_ne) (F.inv_pos S.normalConst_pos)
  rcases hcauchy ε0 hε0 with ⟨N0, hN0⟩
  let i0 := part (seq N0)
  have hsame_block : ∀ n : Nat, N0 ≤ n → part (seq n) = i0 := by
    intro n hn
    cases Classical.em (part (seq n) = i0) with
    | inl h => exact h
    | inr hne =>
      exfalso
      have hne_pt : seq n ≠ seq N0 := fun heq => hne (congrArg part heq)
      have hd_eq : d.dist (seq n) (seq N0) = S.add (S.add (ψ (seq n)) (ψ (seq N0))) e := by
        have hne' : part (seq n) ≠ part (seq N0) := hne
        dsimp only [d, kmetricOfPartition]
        simp only [hne_pt, hne', ↓reduceIte]
      have hle_e : S.le e (d.dist (seq n) (seq N0)) := by
        rw [hd_eq]
        exact S.le_add_of_nonneg_left (S.cone_add (hnonneg _) (hnonneg _))
      have hnorm_e := S.normal_cone e _ he_cone hle_e
      have hlt_e : F.lt (F.mul S.normalConst (S.norm (d.dist (seq n) (seq N0)))) (S.norm e) := by
        have h1 := F.mul_lt_mul_of_pos_left (hN0 n N0 hn (Nat.le_refl N0)) S.normalConst_pos
        have h2 : F.mul S.normalConst ε0 = S.norm e := by
          dsimp [ε0]
          rw [F.mul_comm (S.norm e), ← F.mul_assoc,
              F.mul_inv_cancel _ (Ne.symm S.normalConst_pos.2), F.one_mul]
        rw [h2] at h1
        exact h1
      exact F.lt_irrefl (S.norm e) (F.lt_of_le_of_lt hnorm_e hlt_e)
  -- Step 2: Same two-case argument as Lemma 2.1, converging inside block i0.
  cases Classical.em (∃ a : X, ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ seq n = a) with
  | inl hconst =>
    rcases hconst with ⟨a, ha⟩
    refine ⟨a, fun ε hε => ?_⟩
    rcases hcauchy ε hε with ⟨N, hN⟩
    rcases ha N with ⟨m, hm, hma⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [← hma]
    exact hN n m hn hm
  | inr hnotconst =>
    refine ⟨rep i0, fun ε hε => ?_⟩
    let δ := F.mul ε (F.inv S.normalConst)
    have hδ : F.lt F.zero δ := F.mul_pos hε (F.inv_pos S.normalConst_pos)
    rcases hcauchy δ hδ with ⟨N1, hN1⟩
    let N := if N0 ≤ N1 then N1 else N0
    have hN0N : N0 ≤ N := by
      dsimp [N]
      split
      · assumption
      · exact Nat.le_refl N0
    have hN1N : N1 ≤ N := by
      dsimp [N]
      split
      · exact Nat.le_refl N1
      · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_ge h)
    refine ⟨N, fun n hn => ?_⟩
    by_cases hnx : seq n = rep i0
    · have hd0 : d.dist (seq n) (rep i0) = S.zero := (d.eq_zero_iff _ _).mpr hnx
      rw [hd0, S.norm_zero]
      exact hε
    · have hfin : ∃ M : Nat, ∀ m : Nat, M ≤ m → seq m ≠ seq n := by
        cases Classical.em (∃ M : Nat, ∀ m : Nat, M ≤ m → seq m ≠ seq n) with
        | inl h => exact h
        | inr h =>
          exfalso
          apply hnotconst
          refine ⟨seq n, fun M => ?_⟩
          cases Classical.em (∃ m : Nat, M ≤ m ∧ seq m = seq n) with
          | inl hm => exact hm
          | inr hnm =>
            exfalso
            apply h
            exact ⟨M, fun m hm heq => hnm ⟨m, hm, heq⟩⟩
      rcases hfin with ⟨M, hM⟩
      let m := if N ≤ M then M else N
      have hmN : N ≤ m := by
        dsimp [m]
        split
        · assumption
        · exact Nat.le_refl N
      have hmM : M ≤ m := by
        dsimp [m]
        split
        · exact Nat.le_refl M
        · rename_i h; exact Nat.le_of_lt (Nat.lt_of_not_ge h)
      have hne : seq n ≠ seq m := Ne.symm (hM m hmM)
      have hpn : part (seq n) = i0 := hsame_block n (Nat.le_trans hN0N hn)
      have hpm : part (seq m) = i0 := hsame_block m (Nat.le_trans hN0N hmN)
      have hprep : part (rep i0) = i0 := hrep_part i0
      have hψrep : ψ (rep i0) = S.zero := (hzero (rep i0)).mpr (by rw [hprep])
      have hdnx : d.dist (seq n) (rep i0) = ψ (seq n) := by
        show (if seq n = rep i0 then S.zero
              else if part (seq n) = part (rep i0) then S.add (ψ (seq n)) (ψ (rep i0))
              else S.add (S.add (ψ (seq n)) (ψ (rep i0))) e) = ψ (seq n)
        simp [hnx, hpn, hprep, hψrep, S.add_zero]
      have hdnm : d.dist (seq n) (seq m) = S.add (ψ (seq n)) (ψ (seq m)) := by
        show (if seq n = seq m then S.zero
              else if part (seq n) = part (seq m) then S.add (ψ (seq n)) (ψ (seq m))
              else S.add (S.add (ψ (seq n)) (ψ (seq m))) e) = _
        simp [hne, hpn, hpm]
      have hle : S.le (d.dist (seq n) (rep i0)) (d.dist (seq n) (seq m)) := by
        rw [hdnx, hdnm]
        exact S.le_add_of_nonneg_right (hnonneg (seq m))
      have hnorm := S.normal_cone _ _ (d.nonneg _ _) hle
      have hlt : F.lt (F.mul S.normalConst (S.norm (d.dist (seq n) (seq m)))) ε := by
        have h1 := F.mul_lt_mul_of_pos_left
          (hN1 n m (Nat.le_trans hN1N hn) (Nat.le_trans hN1N hmN)) S.normalConst_pos
        have h2 : F.mul S.normalConst δ = ε := by
          dsimp [δ]
          rw [F.mul_comm ε, ← F.mul_assoc, F.mul_inv_cancel _ (Ne.symm S.normalConst_pos.2), F.one_mul]
        rw [h2] at h1
        exact h1
      exact F.lt_of_le_of_lt hnorm hlt

end FunctionalKMetrics

/-! ## Section 6: Bessaga–Jachymski Orbit-Component Construction of χ : X → R -/

section BessagaScalar

variable {R : Type u} (F : ArchimedeanOrderedField R)
variable {X : Type w} (A : X → X)

def SameOrbit (x y : X) : Prop :=
  ∃ m n : Nat, iter A m x = iter A n y

theorem sameOrbit_refl (x : X) : SameOrbit A x x := ⟨0, 0, rfl⟩

theorem sameOrbit_symm {x y : X} (h : SameOrbit A x y) : SameOrbit A y x :=
  let ⟨m, n, hmn⟩ := h
  ⟨n, m, hmn.symm⟩

theorem sameOrbit_trans {x y z : X} (h1 : SameOrbit A x y) (h2 : SameOrbit A y z) :
    SameOrbit A x z := by
  rcases h1 with ⟨m, n, hmn⟩
  rcases h2 with ⟨p, q, hpq⟩
  refine ⟨p + m, n + q, ?_⟩
  rw [iter_add, hmn, ← iter_add, Nat.add_comm p n, iter_add, hpq, ← iter_add]

theorem sameOrbit_step (x : X) : SameOrbit A x (A x) :=
  ⟨1, 0, rfl⟩

theorem sameOrbit_fixed_iff {xStar : X} (hfix : A xStar = xStar) (x : X) :
    SameOrbit A x xStar ↔ ∃ m : Nat, iter A m x = xStar := by
  constructor
  · rintro ⟨m, n, hmn⟩
    rw [iter_fixed hfix n] at hmn
    exact ⟨m, hmn⟩
  · rintro ⟨m, hm⟩
    exact ⟨m, 0, hm⟩

def orbitSetoid : Setoid X where
  r := SameOrbit A
  iseqv := ⟨sameOrbit_refl A, sameOrbit_symm A, sameOrbit_trans A⟩

noncomputable def quotOut {α : Type w} {s : Setoid α} (q : Quotient s) : α :=
  Classical.choose (Quotient.exists_rep q)

theorem quotOut_eq {α : Type w} {s : Setoid α} (q : Quotient s) :
    Quotient.mk s (quotOut q) = q :=
  Classical.choose_spec (Quotient.exists_rep q)

/-- Given a Bessaga operator A (F_A = F_{A^n} = {x*} for all n ≥ 1) and α ∈ (0, 1),
    construct a scalar functional χ : X → R with χ ≥ 0, Z_χ = {x*}, and χ(A x) ≤ α · χ(x). -/
theorem bessaga_scalar_functional {xStar : X} (hB : IsBessaga A xStar)
    {α : R} (hα0 : F.lt F.zero α) :
    ∃ χ : X → R,
      (∀ x, F.le F.zero (χ x)) ∧
      (∀ x, χ x = F.zero ↔ x = xStar) ∧
      (∀ x, F.le (χ (A x)) (F.mul α (χ x))) := by
  -- Choose one representative per orbit equivalence class via quotOut
  let repClass : Quotient (orbitSetoid A) → X := fun q => quotOut q
  have hrep_equiv : ∀ x : X, SameOrbit A x (repClass (Quotient.mk (orbitSetoid A) x)) := by
    intro x
    exact Quotient.exact (quotOut_eq (Quotient.mk (orbitSetoid A) x)).symm
  have hrep_eq : ∀ {x y : X}, SameOrbit A x y →
      repClass (Quotient.mk (orbitSetoid A) x) = repClass (Quotient.mk (orbitSetoid A) y) := by
    intro x y hxy
    exact congrArg repClass (Quotient.sound hxy)
  -- Helper: if x is not in [x*], then iter A m x = iter A n x → m = n.
  have hno_cycle : ∀ x : X, ¬ SameOrbit A x xStar →
      ∀ m n : Nat, iter A m x = iter A n x → m = n := by
    intro x hnot m n hmn
    cases Nat.lt_trichotomy m n with
    | inl hlt =>
      exfalso
      have hpos : 0 < n - m := Nat.sub_pos_of_lt hlt
      have hper : iter A (n - m) (iter A m x) = iter A m x := by
        rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hlt), hmn]
      have hfx : iter A m x = xStar := hB.2 (n - m) hpos (iter A m x) hper
      exact hnot ((sameOrbit_fixed_iff A hB.1 x).mpr ⟨m, hfx⟩)
    | inr hrest =>
      cases hrest with
      | inl heq => exact heq
      | inr hgt =>
        exfalso
        have hpos : 0 < m - n := Nat.sub_pos_of_lt hgt
        have hper : iter A (m - n) (iter A n x) = iter A n x := by
          rw [← iter_add, Nat.sub_add_cancel (Nat.le_of_lt hgt), hmn.symm]
        have hfx : iter A n x = xStar := hB.2 (m - n) hpos (iter A n x) hper
        exact hnot ((sameOrbit_fixed_iff A hB.1 x).mpr ⟨n, hfx⟩)
  -- Define χ(x):
  --   - if x = xStar: 0
  --   - if x ∈ [xStar] \ {xStar}: (α⁻¹)^(min {m | A^m x = xStar})
  --   - if x ∉ [xStar]: α^(n - m) where A^m x = A^n (rep [x])
  let χ : X → R := fun x =>
    if _hx : x = xStar then F.zero
    else if hfix : SameOrbit A x xStar then
      let hex := (sameOrbit_fixed_iff A hB.1 x).mp hfix
      let m := Classical.choose (nat_exists_min (fun k => iter A k x = xStar) hex)
      F.npow (F.inv α) m
    else
      let hxr := hrep_equiv x
      let m := Classical.choose hxr
      let n := Classical.choose (Classical.choose_spec hxr)
      F.zpow α ((Int.ofNat n) - (Int.ofNat m))
  have hχ_pos : ∀ x : X, x ≠ xStar → F.lt F.zero (χ x) := by
    intro x hne
    dsimp only [χ]
    simp only [hne, ↓reduceDIte]
    split
    · exact F.npow_pos (F.inv_pos hα0) _
    · exact F.zpow_pos hα0 _
  refine ⟨χ, ?_, ?_, ?_⟩
  · -- Nonnegativity
    intro x
    by_cases hx : x = xStar
    · dsimp only [χ]; simp only [hx, ↓reduceDIte]; exact F.le_refl F.zero
    · exact (hχ_pos x hx).1
  · -- Zero set Z_χ = {x*}
    intro x
    constructor
    · intro h0
      by_cases hx : x = xStar
      · exact hx
      · exact absurd h0.symm (hχ_pos x hx).2
    · intro hx
      dsimp only [χ]; simp only [hx, ↓reduceDIte]
  · -- Contraction inequality χ(A x) ≤ α · χ(x)
    intro x
    by_cases hAx : A x = xStar
    · -- A x = x*, so χ(A x) = 0 ≤ α · χ(x)
      have h0 : χ (A x) = F.zero := by dsimp only [χ]; simp only [hAx, ↓reduceDIte]
      rw [h0]
      by_cases hx : x = xStar
      · have h0x : χ x = F.zero := by dsimp only [χ]; simp only [hx, ↓reduceDIte]
        rw [h0x, F.mul_zero]
        exact F.le_refl F.zero
      · exact F.mul_nonneg α (χ x) hα0.1 (hχ_pos x hx).1
    · -- A x ≠ x*, hence also x ≠ x*
      have hx : x ≠ xStar := fun heq => hAx (by rw [heq, hB.1])
      by_cases horb : SameOrbit A x xStar
      · -- Case 1: x and A x are in [x*] \ {x*}
        have horbA : SameOrbit A (A x) xStar :=
          sameOrbit_trans A (sameOrbit_symm A (sameOrbit_step A x)) horb
        let hex := (sameOrbit_fixed_iff A hB.1 x).mp horb
        let hexA := (sameOrbit_fixed_iff A hB.1 (A x)).mp horbA
        let m := Classical.choose (nat_exists_min (fun k => iter A k x = xStar) hex)
        let mA := Classical.choose (nat_exists_min (fun k => iter A k (A x) = xStar) hexA)
        have hm_spec := Classical.choose_spec (nat_exists_min (fun k => iter A k x = xStar) hex)
        have hmA_spec := Classical.choose_spec (nat_exists_min (fun k => iter A k (A x) = xStar) hexA)
        have hm_eq : m = mA + 1 := by
          have hle1 : m ≤ mA + 1 := by
            by_cases h : m ≤ mA + 1
            · exact h
            · exfalso
              have hgt : mA + 1 < m := Nat.lt_of_not_ge h
              have hhit : iter A (mA + 1) x = xStar := by
                rw [iter_succ_apply]; exact hmA_spec.1
              exact hm_spec.2 (mA + 1) hgt hhit
          have hm_pos : 0 < m := by
            cases hmc : m with
            | zero =>
              have h0 : iter A 0 x = xStar := by rw [← hmc]; exact hm_spec.1
              exact absurd h0 hx
            | succ k => exact Nat.succ_pos k
          have hle2 : mA + 1 ≤ m := by
            by_cases h : mA + 1 ≤ m
            · exact h
            · exfalso
              have hgt : m < mA + 1 := Nat.lt_of_not_ge h
              have hpred : m - 1 < mA := by omega
              have hhitA : iter A (m - 1) (A x) = xStar := by
                rw [← iter_succ_apply, Nat.sub_add_cancel hm_pos]
                exact hm_spec.1
              exact hmA_spec.2 (m - 1) hpred hhitA
          exact Nat.le_antisymm hle1 hle2
        have hχx : χ x = F.npow (F.inv α) m := by
          dsimp only [χ]; simp only [hx, horb, ↓reduceDIte]; rfl
        have hχAx : χ (A x) = F.npow (F.inv α) mA := by
          dsimp only [χ]; simp only [hAx, horbA, ↓reduceDIte]; rfl
        rw [hχAx, hχx, hm_eq, F.npow_succ, ← F.mul_assoc,
            F.mul_inv_cancel α (Ne.symm hα0.2), F.one_mul]
        exact F.le_refl _
      · -- Case 2: x and A x are in a fixed-point-free orbit component
        have horbA : ¬ SameOrbit A (A x) xStar := fun h =>
          horb (sameOrbit_trans A (sameOrbit_step A x) h)
        let r := repClass (Quotient.mk (orbitSetoid A) x)
        let rA := repClass (Quotient.mk (orbitSetoid A) (A x))
        have hr_eq : rA = r := hrep_eq (sameOrbit_symm A (sameOrbit_step A x))
        have hr_not : ¬ SameOrbit A r xStar := fun h =>
          horb (sameOrbit_trans A (hrep_equiv x) h)
        let hxr := hrep_equiv x
        let m := Classical.choose hxr
        let n := Classical.choose (Classical.choose_spec hxr)
        have hmn : iter A m x = iter A n r := Classical.choose_spec (Classical.choose_spec hxr)
        let hAxr := hrep_equiv (A x)
        let mA := Classical.choose hAxr
        let nA := Classical.choose (Classical.choose_spec hAxr)
        have hmAnA : iter A mA (A x) = iter A nA rA :=
          Classical.choose_spec (Classical.choose_spec hAxr)
        rw [hr_eq] at hmAnA
        have hiter_eq : iter A (mA + 1 + n) r = iter A (m + nA) r := by
          calc
            iter A (mA + 1 + n) r
                = iter A (mA + 1) (iter A n r) := iter_add A (mA + 1) n r
            _ = iter A (mA + 1) (iter A m x) := by rw [← hmn]
            _ = iter A m (iter A (mA + 1) x) := iter_comm A (mA + 1) m x
            _ = iter A m (iter A mA (A x)) := by rw [iter_succ_apply]
            _ = iter A m (iter A nA r) := by rw [hmAnA]
            _ = iter A (m + nA) r := (iter_add A m nA r).symm
        have hnat_eq : mA + 1 + n = m + nA := hno_cycle r hr_not _ _ hiter_eq
        have hint_lemma : ∀ a b c d : Nat, c + 1 + b = a + d →
            (Int.ofNat d) - (Int.ofNat c) = ((Int.ofNat b) - (Int.ofNat a)) + 1 := by
          intro a b c d h
          change (d : Int) - (c : Int) = (b : Int) - (a : Int) + 1
          omega
        have hint_eq : (Int.ofNat nA) - (Int.ofNat mA) = ((Int.ofNat n) - (Int.ofNat m)) + 1 :=
          hint_lemma m n mA nA hnat_eq
        have hχx : χ x = F.zpow α ((Int.ofNat n) - (Int.ofNat m)) := by
          dsimp only [χ]; simp only [hx, horb, ↓reduceDIte]; rfl
        have hχAx : χ (A x) = F.zpow α ((Int.ofNat nA) - (Int.ofNat mA)) := by
          dsimp only [χ]; simp only [hAx, horbA, ↓reduceDIte]; rfl
        rw [hχAx, hχx, hint_eq, F.zpow_add_one (Ne.symm hα0.2)]
        exact F.le_refl _

end BessagaScalar

/-! ## Section 7: Complete Resolution of Open Question 2A (Rus–Petrușel–Șerban 2006) -/

section OpenQuestion2A

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable {S : OrderedNormedSpace R F Y} {X : Type w}

/-- Generalized Open Question 2A:
    Given any Bessaga operator A : X → X (F_A = F_{A^n} = {x*} for all n ≥ 1),
    any ordered normed space Y with normal cone K, any prescribed linear positive
    operator Q : Y → Y with Q^n → 0, and any e ∈ K \ {0} and α ∈ (0, 1) satisfying
    α • e ≤ Q(e), there exists a complete K-metric d on X and a functional ψ : X → K
    such that (A, ψ) is a Schröder pair for Q, A : (X, d) → (X, d) is a Q-contraction,
    and A is a Picard operator on (X, d). -/
theorem open_question_2A_general_Q
    (A : X → X) (xStar : X) (hB : IsBessaga A xStar)
    (Q : LinearPositiveOp S) (hQ0 : OpConvergesToZero Q)
    (e : Y) (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one)
    (hsub : S.le (S.smul α e) (Q.fn e)) :
    ∃ (d : KMetric S X) (ψ : X → Y),
      IsComplete d ∧
      IsSchroderPair A ψ Q ∧
      IsQContraction d Q A ∧
      IsPicardOperator d A := by
  rcases bessaga_scalar_functional F A hB hα0 with ⟨χ, hχ_nonneg, hχ_zero, hχ_step⟩
  let ψ : X → Y := fun x => S.smul (χ x) e
  have hψ_nonneg : ∀ x, S.InCone (ψ x) := fun x => S.smul_nonneg (χ x) e (hχ_nonneg x) he_cone
  have hψ_zero : ∀ x, ψ x = S.zero ↔ x = xStar := fun x => by
    dsimp [ψ]
    rw [S.smul_eq_zero_iff]
    constructor
    · intro h
      cases h with
      | inl h0 => exact (hχ_zero x).mp h0
      | inr he0 => exact absurd he0 he_ne
    · intro hx
      exact Or.inl ((hχ_zero x).mpr hx)
  have hψ_schroder : ∀ x, S.le (ψ (A x)) (Q.fn (ψ x)) := fun x => by
    dsimp only [ψ]
    have h1 : S.le (S.smul (χ (A x)) e) (S.smul (F.mul α (χ x)) e) :=
      S.smul_le_smul_of_nonneg_right (hχ_step x) he_cone
    have h2 : S.smul (F.mul α (χ x)) e = S.smul (χ x) (S.smul α e) := by
      rw [F.mul_comm, S.mul_smul]
    have h3 : S.le (S.smul (χ x) (S.smul α e)) (S.smul (χ x) (Q.fn e)) :=
      S.smul_le_smul_of_nonneg_left (hχ_nonneg x) hsub
    have h4 : S.smul (χ x) (Q.fn e) = Q.fn (S.smul (χ x) e) := (Q.map_smul (χ x) e).symm
    rw [h2] at h1
    rw [h4] at h3
    exact S.le_trans _ _ _ h1 h3
  let d := kmetricOfFunctional (S := S) ψ xStar hψ_nonneg hψ_zero
  refine ⟨d, ψ, kmetricOfFunctional_complete ψ xStar hψ_nonneg hψ_zero,
          ⟨hψ_nonneg, hψ_schroder, hQ0⟩, ?_, ?_⟩
  · -- Q-contraction: d(A x, A y) ≤ Q(d(x, y))
    intro x y
    by_cases hAxy : A x = A y
    · have h0 : d.dist (A x) (A y) = S.zero := (d.eq_zero_iff _ _).mpr hAxy
      rw [h0]
      exact Q.map_nonneg _ (d.nonneg x y)
    · have hxy : x ≠ y := fun h => hAxy (congrArg A h)
      have hdA : d.dist (A x) (A y) = S.add (ψ (A x)) (ψ (A y)) := by
        show (if A x = A y then S.zero else S.add (ψ (A x)) (ψ (A y))) = _
        simp [hAxy]
      have hd : d.dist x y = S.add (ψ x) (ψ y) := by
        show (if x = y then S.zero else S.add (ψ x) (ψ y)) = _
        simp [hxy]
      rw [hdA, hd, Q.map_add]
      exact S.add_le_add (hψ_schroder x) (hψ_schroder y)
  · -- Picard operator: unique fixed point x* and A^n(x) → x* for all x
    refine ⟨xStar, hB.1, fun y hy => hB.2 1 (Nat.zero_lt_one) y hy, fun x ε hε => ?_⟩
    have hχ_iter : ∀ n : Nat, F.le (χ (iter A n x)) (F.mul (F.npow α n) (χ x)) := by
      intro n
      induction n with
      | zero =>
        rw [iter_zero, F.npow_zero, F.one_mul]
        exact F.le_refl _
      | succ k ih =>
        rw [iter_succ, F.npow_succ]
        have h1 := hχ_step (iter A k x)
        have h2 := F.mul_le_mul_of_nonneg_left ih hα0.1
        rw [← F.mul_assoc] at h2
        exact F.le_trans _ _ _ h1 h2
    have hnorm_bound : ∀ n : Nat,
        F.le (S.norm (d.dist (iter A n x) xStar))
             (F.mul (F.npow α n) (F.mul (χ x) (S.norm e))) := by
      intro n
      by_cases hnx : iter A n x = xStar
      · rw [(d.eq_zero_iff _ _).mpr hnx, S.norm_zero]
        exact F.mul_nonneg _ _ (F.npow_nonneg hα0.1 n)
          (F.mul_nonneg _ _ (hχ_nonneg x) (S.norm_nonneg e))
      · have hd : d.dist (iter A n x) xStar = ψ (iter A n x) := by
          show (if iter A n x = xStar then S.zero else S.add (ψ (iter A n x)) (ψ xStar)) = _
          simp [hnx, (hψ_zero xStar).mpr rfl, S.add_zero]
        rw [hd]
        dsimp [ψ]
        rw [S.norm_smul, F.abs_of_nonneg (hχ_nonneg _)]
        have h1 := F.mul_le_mul_of_nonneg_right (hχ_iter n) (S.norm_nonneg e)
        rw [F.mul_assoc] at h1
        exact h1
    have hc : F.le F.zero (F.mul (χ x) (S.norm e)) :=
      F.mul_nonneg _ _ (hχ_nonneg x) (S.norm_nonneg e)
    rcases F.exists_npow_mul_lt hα0 hα1 hc hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => F.lt_of_le_of_lt (hnorm_bound n) (hN n hn)⟩

/-- Direct Resolution of Open Question 2A (Rus–Petrușel–Șerban 2006, Section 11, p. 18):
    For any Bessaga operator A : X → X on a nonempty set X, any ordered normed space Y
    with normal cone K and nonzero element e ∈ K \ {0}, and any α ∈ (0, 1),
    there exists a complete K-metric d on X, a Schröder functional ψ : X → K, and a
    linear positive operator Q : K → K with Q^n → 0 such that A : (X, d) → (X, d) is
    a Q-contraction and a Picard operator. -/
theorem open_question_2A_resolution
    (A : X → X) (xStar : X) (hB : IsBessaga A xStar)
    (e : Y) (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one) :
    ∃ (d : KMetric S X) (ψ : X → Y) (Q : LinearPositiveOp S),
      IsComplete d ∧
      IsSchroderPair A ψ Q ∧
      IsQContraction d Q A ∧
      OpConvergesToZero Q ∧
      IsPicardOperator d A := by
  let Q := LinearPositiveOp.smulOp (S := S) α hα0.1
  have hQ0 : OpConvergesToZero Q := smulOp_converges_to_zero hα0 hα1
  rcases open_question_2A_general_Q A xStar hB Q hQ0 e he_cone he_ne α hα0 hα1 (S.le_refl _)
    with ⟨d, ψ, hcomp, hsch, hcontr, hpic⟩
  exact ⟨d, ψ, Q, hcomp, hsch, hcontr, hQ0, hpic⟩

end OpenQuestion2A

/-! ## Section 8: Complete Resolution of Open Question 2B (Rus–Petrușel–Șerban 2006) -/

section OpenQuestion2B

variable {R : Type u} {F : ArchimedeanOrderedField R} {Y : Type v}
variable {S : OrderedNormedSpace R F Y} {X : Type w}

/-- Generalized Open Question 2B:
    Given any operator A : X → X with F_A = F_{A^n} ≠ ∅ for all n ≥ 1,
    any ordered normed space Y with normal cone K, any prescribed linear positive
    operator T : Y → Y with T^n → 0, and any e ∈ K \ {0} and α ∈ (0, 1) satisfying
    α • e ≤ T(e), there exists a complete K-metric d on X such that:
      (i)   A : (X, d) → (X, d) is cone-nonexpansive, continuous, and orbitally continuous;
      (ii)  d(A²(x), A(x)) ≤ T(d(A(x), x)) for every x ∈ X;
      (iii) A is a Weakly Picard operator on (X, d). -/
theorem open_question_2B_general_S
    (A : X → X) (hWB : IsWeaklyBessaga A)
    (T : LinearPositiveOp S) (hT0 : OpConvergesToZero T)
    (e : Y) (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one)
    (hsub : S.le (S.smul α e) (T.fn e)) :
    ∃ (d : KMetric S X),
      IsComplete d ∧
      IsConeNonexpansive d A ∧
      IsContinuous d A ∧
      IsOrbitallyContinuous d A ∧
      OpConvergesToZero T ∧
      (∀ x : X, S.le (d.dist (A (A x)) (A x)) (T.fn (d.dist (A x) x))) ∧
      IsWeaklyPicardOperator d A := by
  rcases hWB with ⟨⟨x0, hx0⟩, hper⟩
  let Fix := { p : X // A p = p }
  let i0 : Fix := ⟨x0, hx0⟩
  -- Uniqueness of fixed points within any orbit component
  have hfix_unique : ∀ (p q : Fix), SameOrbit A p.1 q.1 → p = q := by
    intro p q ⟨m, n, hmn⟩
    rw [iter_fixed p.2 m, iter_fixed q.2 n] at hmn
    exact Subtype.ext hmn
  -- Partition map part : X → Fix (fixed-point-free components are absorbed into i0)
  let part : X → Fix := fun x =>
    if h : ∃ p : Fix, SameOrbit A x p.1 then Classical.choose h else i0
  let rep : Fix → X := fun p => p.1
  have hrep_part : ∀ p : Fix, part (rep p) = p := by
    intro p
    have hex : ∃ q : Fix, SameOrbit A p.1 q.1 := ⟨p, sameOrbit_refl A p.1⟩
    dsimp only [part, rep]
    simp only [hex, ↓reduceDIte]
    exact (hfix_unique p (Classical.choose hex) (Classical.choose_spec hex)).symm
  have hpart_A : ∀ x : X, part (A x) = part x := by
    intro x
    have hiff : (∃ p : Fix, SameOrbit A (A x) p.1) ↔ (∃ p : Fix, SameOrbit A x p.1) := by
      constructor
      · rintro ⟨p, hp⟩
        exact ⟨p, sameOrbit_trans A (sameOrbit_step A x) hp⟩
      · rintro ⟨p, hp⟩
        exact ⟨p, sameOrbit_trans A (sameOrbit_symm A (sameOrbit_step A x)) hp⟩
    by_cases hx : ∃ p : Fix, SameOrbit A x p.1
    · have hAx : ∃ p : Fix, SameOrbit A (A x) p.1 := hiff.mpr hx
      dsimp only [part]
      simp only [hAx, hx, ↓reduceDIte]
      have h1 : SameOrbit A x (Classical.choose hAx).1 :=
        sameOrbit_trans A (sameOrbit_step A x) (Classical.choose_spec hAx)
      have h2 : SameOrbit A (Classical.choose hAx).1 (Classical.choose hx).1 :=
        sameOrbit_trans A (sameOrbit_symm A h1) (Classical.choose_spec hx)
      exact hfix_unique _ _ h2
    · have hAx : ¬ ∃ p : Fix, SameOrbit A (A x) p.1 := fun h => hx (hiff.mp h)
      dsimp only [part]
      simp only [hAx, hx, ↓reduceDIte]
  -- On each fiber Fiber i := { x : X // part x = i }, A restricts to a Bessaga operator
  let Fiber (i : Fix) := { x : X // part x = i }
  let Af (i : Fix) : Fiber i → Fiber i := fun x => ⟨A x.1, by rw [hpart_A, x.2]⟩
  have hiter_Af : ∀ (i : Fix) (n : Nat) (x : Fiber i), (iter (Af i) n x).1 = iter A n x.1 := by
    intro i n x
    induction n with
    | zero => rfl
    | succ k ih =>
      show A (iter (Af i) k x).1 = A (iter A k x.1)
      rw [ih]
  have hB_fiber : ∀ i : Fix, IsBessaga (Af i) ⟨i.1, hrep_part i⟩ := by
    intro i
    refine ⟨Subtype.ext i.2, fun n hn x hnx => ?_⟩
    have hAnx : iter A n x.1 = x.1 := by
      have h := congrArg (fun z : Fiber i => z.1) hnx
      rw [hiter_Af] at h
      exact h
    have hfix_x : A x.1 = x.1 := hper n hn x.1 hAnx
    have hpx : part x.1 = ⟨x.1, hfix_x⟩ := hrep_part ⟨x.1, hfix_x⟩
    have heq : (⟨x.1, hfix_x⟩ : Fix) = i := hpx.symm.trans x.2
    exact Subtype.ext (congrArg (fun p : Fix => p.1) heq)
  -- Apply bessaga_scalar_functional to each fiber i
  let χ_fiber : ∀ i : Fix, Fiber i → R := fun i =>
    Classical.choose (bessaga_scalar_functional F (Af i) (hB_fiber i) hα0)
  have hχ_fiber_spec : ∀ i : Fix,
      (∀ x : Fiber i, F.le F.zero (χ_fiber i x)) ∧
      (∀ x : Fiber i, χ_fiber i x = F.zero ↔ x = ⟨i.1, hrep_part i⟩) ∧
      (∀ x : Fiber i, F.le (χ_fiber i (Af i x)) (F.mul α (χ_fiber i x))) :=
    fun i => Classical.choose_spec (bessaga_scalar_functional F (Af i) (hB_fiber i) hα0)
  -- Glue into a global scalar functional χ : X → R and K-functional ψ : X → Y
  let χ : X → R := fun x => χ_fiber (part x) ⟨x, rfl⟩
  have hχ_nonneg : ∀ x : X, F.le F.zero (χ x) := fun x => (hχ_fiber_spec (part x)).1 ⟨x, rfl⟩
  have hχ_zero : ∀ x : X, χ x = F.zero ↔ x = rep (part x) := fun x => by
    dsimp [χ, rep]
    rw [(hχ_fiber_spec (part x)).2.1 ⟨x, rfl⟩]
    constructor
    · intro h; exact congrArg Subtype.val h
    · intro h; exact Subtype.ext h
  have hχ_step : ∀ x : X, F.le (χ (A x)) (F.mul α (χ x)) := by
    intro x
    have hstep := (hχ_fiber_spec (part x)).2.2 ⟨x, rfl⟩
    have hcast_eq : ∀ {i j : Fix} (_hij : i = j) (y : X) (hi : part y = i) (hj : part y = j),
        χ_fiber i ⟨y, hi⟩ = χ_fiber j ⟨y, hj⟩ := by
      intro i j hij; subst hij; intro y hi hj; rfl
    have hcast : χ (A x) = χ_fiber (part x) (Af (part x) ⟨x, rfl⟩) :=
      hcast_eq (hpart_A x) (A x) rfl (hpart_A x)
    rw [hcast]
    exact hstep
  let ψ : X → Y := fun x => S.smul (χ x) e
  have hψ_nonneg : ∀ x, S.InCone (ψ x) := fun x => S.smul_nonneg (χ x) e (hχ_nonneg x) he_cone
  have hψ_zero : ∀ x, ψ x = S.zero ↔ x = rep (part x) := fun x => by
    dsimp only [ψ]
    rw [S.smul_eq_zero_iff]
    constructor
    · intro h
      cases h with
      | inl h0 => exact (hχ_zero x).mp h0
      | inr he0 => exact absurd he0 he_ne
    · intro hx
      exact Or.inl ((hχ_zero x).mpr hx)
  have hψ_T : ∀ x, S.le (ψ (A x)) (T.fn (ψ x)) := fun x => by
    dsimp only [ψ]
    have h1 : S.le (S.smul (χ (A x)) e) (S.smul (F.mul α (χ x)) e) :=
      S.smul_le_smul_of_nonneg_right (hχ_step x) he_cone
    have h2 : S.smul (F.mul α (χ x)) e = S.smul (χ x) (S.smul α e) := by
      rw [F.mul_comm, S.mul_smul]
    have h3 : S.le (S.smul (χ x) (S.smul α e)) (S.smul (χ x) (T.fn e)) :=
      S.smul_le_smul_of_nonneg_left (hχ_nonneg x) hsub
    have h4 : S.smul (χ x) (T.fn e) = T.fn (S.smul (χ x) e) := (T.map_smul (χ x) e).symm
    rw [h2] at h1
    rw [h4] at h3
    exact S.le_trans _ _ _ h1 h3
  have hψ_dec : ∀ x, S.le (ψ (A x)) (ψ x) := fun x => by
    dsimp only [ψ]
    have h1 : F.le (F.mul α (χ x)) (χ x) := by
      have h := F.mul_le_mul_of_nonneg_right hα1.1 (hχ_nonneg x)
      rw [F.one_mul] at h
      exact h
    exact S.smul_le_smul_of_nonneg_right (F.le_trans _ _ _ (hχ_step x) h1) he_cone
  let d := kmetricOfPartition (S := S) part rep ψ e he_cone he_ne hψ_nonneg hψ_zero
  have hcomp : IsComplete d :=
    kmetricOfPartition_complete part rep ψ e he_cone he_ne hψ_nonneg hrep_part hψ_zero
  have hnonexp : IsConeNonexpansive d A := by
    intro x y
    by_cases hAxy : A x = A y
    · rw [(d.eq_zero_iff _ _).mpr hAxy]
      exact d.nonneg x y
    · have hxy : x ≠ y := fun h => hAxy (congrArg A h)
      by_cases hp : part x = part y
      · have hpA : part (A x) = part (A y) := by rw [hpart_A, hpart_A, hp]
        dsimp only [d, kmetricOfPartition]
        simp only [hAxy, hxy, hp, hpA, ↓reduceIte]
        exact S.add_le_add (hψ_dec x) (hψ_dec y)
      · have hpA : part (A x) ≠ part (A y) := by rw [hpart_A, hpart_A]; exact hp
        dsimp only [d, kmetricOfPartition]
        simp only [hAxy, hxy, hp, hpA, ↓reduceIte]
        exact S.add_le_add_right e (S.add_le_add (hψ_dec x) (hψ_dec y))
  have hcont : IsContinuous d A := continuous_of_coneNonexpansive hnonexp
  have horbcont : IsOrbitallyContinuous d A := orbitallyContinuous_of_continuous hcont
  refine ⟨d, hcomp, hnonexp, hcont, horbcont, hT0, ?_, ?_⟩
  · -- Condition (ii): d(A²(x), A(x)) ≤ T(d(A(x), x))
    intro x
    by_cases hAAx : A (A x) = A x
    · rw [(d.eq_zero_iff _ _).mpr hAAx]
      exact T.map_nonneg _ (d.nonneg (A x) x)
    · have hAx : A x ≠ x := fun h => hAAx (congrArg A h)
      have hp1 : part (A (A x)) = part (A x) := hpart_A (A x)
      have hp2 : part (A x) = part x := hpart_A x
      have hd1 : d.dist (A (A x)) (A x) = S.add (ψ (A (A x))) (ψ (A x)) := by
        dsimp only [d, kmetricOfPartition]
        simp only [hAAx, hp1, ↓reduceIte]
      have hd2 : d.dist (A x) x = S.add (ψ (A x)) (ψ x) := by
        dsimp only [d, kmetricOfPartition]
        simp only [hAx, hp2, ↓reduceIte]
      rw [hd1, hd2, T.map_add]
      exact S.add_le_add (hψ_T (A x)) (hψ_T x)
  · -- Weakly Picard operator: for every x, A^n(x) → rep (part x) ∈ F_A
    intro x
    refine ⟨rep (part x), (part x).2, fun ε hε => ?_⟩
    have hpart_iter : ∀ n : Nat, part (iter A n x) = part x := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih => rw [iter_succ, hpart_A, ih]
    have hχ_iter : ∀ n : Nat, F.le (χ (iter A n x)) (F.mul (F.npow α n) (χ x)) := by
      intro n
      induction n with
      | zero =>
        rw [iter_zero, F.npow_zero, F.one_mul]
        exact F.le_refl _
      | succ k ih =>
        rw [iter_succ, F.npow_succ]
        have h1 := hχ_step (iter A k x)
        have h2 := F.mul_le_mul_of_nonneg_left ih hα0.1
        rw [← F.mul_assoc] at h2
        exact F.le_trans _ _ _ h1 h2
    have hnorm_bound : ∀ n : Nat,
        F.le (S.norm (d.dist (iter A n x) (rep (part x))))
             (F.mul (F.npow α n) (F.mul (χ x) (S.norm e))) := by
      intro n
      by_cases hnx : iter A n x = rep (part x)
      · rw [(d.eq_zero_iff _ _).mpr hnx, S.norm_zero]
        exact F.mul_nonneg _ _ (F.npow_nonneg hα0.1 n)
          (F.mul_nonneg _ _ (hχ_nonneg x) (S.norm_nonneg e))
      · have hpn : part (iter A n x) = part (rep (part x)) := by
          rw [hpart_iter n, hrep_part]
        have hψrep : ψ (rep (part x)) = S.zero :=
          (hψ_zero (rep (part x))).mpr (by rw [hrep_part])
        have hd : d.dist (iter A n x) (rep (part x)) = ψ (iter A n x) := by
          dsimp only [d, kmetricOfPartition]
          simp only [hnx, hpn, hψrep, ↓reduceIte, S.add_zero]
        rw [hd]
        dsimp only [ψ]
        rw [S.norm_smul, F.abs_of_nonneg (hχ_nonneg _)]
        have h1 := F.mul_le_mul_of_nonneg_right (hχ_iter n) (S.norm_nonneg e)
        rw [F.mul_assoc] at h1
        exact h1
    have hc : F.le F.zero (F.mul (χ x) (S.norm e)) :=
      F.mul_nonneg _ _ (hχ_nonneg x) (S.norm_nonneg e)
    rcases F.exists_npow_mul_lt hα0 hα1 hc hε with ⟨N, hN⟩
    exact ⟨N, fun n hn => F.lt_of_le_of_lt (hnorm_bound n) (hN n hn)⟩

/-- Direct Resolution of Open Question 2B (Rus–Petrușel–Șerban 2006, Section 11, p. 19):
    For any operator A : X → X with F_A = F_{A^n} ≠ ∅ for all n ≥ 1,
    any ordered normed space Y with normal cone K and nonzero element e ∈ K \ {0},
    and any α ∈ (0, 1), there exists a complete K-metric d on X and a linear positive
    operator T : K → K with T^n → 0 such that:
      (i)   A : (X, d) → (X, d) is cone-nonexpansive, continuous, and orbitally continuous;
      (ii)  d(A²(x), A(x)) ≤ T(d(A(x), x)) for every x ∈ X;
      (iii) A is a Weakly Picard operator on (X, d). -/
theorem open_question_2B_resolution
    (A : X → X) (hWB : IsWeaklyBessaga A)
    (e : Y) (he_cone : S.InCone e) (he_ne : e ≠ S.zero)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one) :
    ∃ (d : KMetric S X) (T : LinearPositiveOp S),
      IsComplete d ∧
      IsConeNonexpansive d A ∧
      IsContinuous d A ∧
      IsOrbitallyContinuous d A ∧
      OpConvergesToZero T ∧
      (∀ x : X, S.le (d.dist (A (A x)) (A x)) (T.fn (d.dist (A x) x))) ∧
      IsWeaklyPicardOperator d A := by
  let T := LinearPositiveOp.smulOp (S := S) α hα0.1
  have hT0 : OpConvergesToZero T := smulOp_converges_to_zero hα0 hα1
  rcases open_question_2B_general_S A hWB T hT0 e he_cone he_ne α hα0 hα1 (S.le_refl _)
    with ⟨d, hcomp, hnonexp, hcont, horb, hT0', hcontr, hwpo⟩
  exact ⟨d, T, hcomp, hnonexp, hcont, horb, hT0', hcontr, hwpo⟩

end OpenQuestion2B

/-! ## Section 9: Concrete Instantiation on R² with Cone R₊² (Non-Vacuity Verification) -/

section ConcreteR2

/-- Concrete ordered normed space (R², +, ·, ≤_coord, ‖·‖₁) with normal cone R₊² (M = 1). -/
noncomputable def prodOrderedNormedSpace {R : Type u} (F : ArchimedeanOrderedField R) :
    OrderedNormedSpace R F (R × R) where
  zero := (F.zero, F.zero)
  add := fun p q => (F.add p.1 q.1, F.add p.2 q.2)
  neg := fun p => (F.neg p.1, F.neg p.2)
  smul := fun r p => (F.mul r p.1, F.mul r p.2)
  le := fun p q => F.le p.1 q.1 ∧ F.le p.2 q.2
  norm := fun p => F.add (F.abs p.1) (F.abs p.2)
  normalConst := F.one
  add_comm := fun p q => by exact Prod.ext (F.add_comm p.1 q.1) (F.add_comm p.2 q.2)
  add_assoc := fun p q r => by exact Prod.ext (F.add_assoc p.1 q.1 r.1) (F.add_assoc p.2 q.2 r.2)
  zero_add := fun p => by exact Prod.ext (F.zero_add p.1) (F.zero_add p.2)
  add_neg_cancel := fun p => by exact Prod.ext (F.add_neg_cancel p.1) (F.add_neg_cancel p.2)
  one_smul := fun p => by exact Prod.ext (F.one_mul p.1) (F.one_mul p.2)
  mul_smul := fun r s p => by exact Prod.ext (F.mul_assoc r s p.1) (F.mul_assoc r s p.2)
  smul_add := fun r p q => by exact Prod.ext (F.left_distrib r p.1 q.1) (F.left_distrib r p.2 q.2)
  add_smul := fun r s p => by exact Prod.ext (F.right_distrib r s p.1) (F.right_distrib r s p.2)
  le_refl := fun p => ⟨F.le_refl p.1, F.le_refl p.2⟩
  le_trans := fun _ _ _ h1 h2 => ⟨F.le_trans _ _ _ h1.1 h2.1, F.le_trans _ _ _ h1.2 h2.2⟩
  le_antisymm := fun _ _ h1 h2 => Prod.ext (F.le_antisymm _ _ h1.1 h2.1) (F.le_antisymm _ _ h1.2 h2.2)
  add_le_add_left := fun _ _ z h => ⟨F.add_le_add_left _ _ z.1 h.1, F.add_le_add_left _ _ z.2 h.2⟩
  smul_nonneg := fun r p hr hp => ⟨F.mul_nonneg r p.1 hr hp.1, F.mul_nonneg r p.2 hr hp.2⟩
  norm_nonneg := fun p => F.add_nonneg (F.abs_nonneg p.1) (F.abs_nonneg p.2)
  norm_eq_zero := fun p => by
    constructor
    · intro h
      have h1 : F.le (F.abs p.1) F.zero := by
        have ha := F.add_le_add_left F.zero (F.abs p.2) (F.abs p.1) (F.abs_nonneg p.2)
        rw [F.add_zero, h] at ha
        exact ha
      have ha1 : F.abs p.1 = F.zero := F.le_antisymm _ _ h1 (F.abs_nonneg p.1)
      rw [ha1, F.zero_add] at h
      exact Prod.ext ((F.abs_eq_zero p.1).mp ha1) ((F.abs_eq_zero p.2).mp h)
    · intro h
      rw [h, (F.abs_eq_zero F.zero).mpr rfl, F.zero_add]
  norm_smul := fun r p => by
    rw [F.abs_mul, F.abs_mul, ← F.left_distrib]
  norm_add_le := fun p q => by
    have h1 := F.add_le_add (F.abs_add_le p.1 q.1) (F.abs_add_le p.2 q.2)
    have hre : F.add (F.add (F.abs p.1) (F.abs q.1)) (F.add (F.abs p.2) (F.abs q.2)) =
        F.add (F.add (F.abs p.1) (F.abs p.2)) (F.add (F.abs q.1) (F.abs q.2)) := by
      rw [F.add_assoc, ← F.add_assoc (F.abs q.1) (F.abs p.2),
          F.add_comm (F.abs q.1) (F.abs p.2), F.add_assoc (F.abs p.2), ← F.add_assoc]
    rw [hre] at h1
    exact h1
  normalConst_pos := F.zero_lt_one
  normal_cone := fun p q hp hpq => by
    rw [F.one_mul, F.abs_of_nonneg hp.1, F.abs_of_nonneg hp.2,
        F.abs_of_nonneg (F.le_trans _ _ _ hp.1 hpq.1),
        F.abs_of_nonneg (F.le_trans _ _ _ hp.2 hpq.2)]
    exact F.add_le_add hpq.1 hpq.2

/-- Corollary: Open Question 2A holds in the 2D vector-valued cone space (R², R₊²). -/
theorem open_question_2A_on_R2 {R : Type u} (F : ArchimedeanOrderedField R)
    {X : Type w} (A : X → X) (xStar : X) (hB : IsBessaga A xStar)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one) :
    ∃ (d : KMetric (prodOrderedNormedSpace F) X) (ψ : X → R × R)
      (Q : LinearPositiveOp (prodOrderedNormedSpace F)),
      IsComplete d ∧
      IsSchroderPair A ψ Q ∧
      IsQContraction d Q A ∧
      OpConvergesToZero Q ∧
      IsPicardOperator d A :=
  open_question_2A_resolution A xStar hB (F.one, F.zero)
    ⟨F.zero_le_one, F.le_refl F.zero⟩
    (fun h => F.zero_ne_one (congrArg Prod.fst h).symm)
    α hα0 hα1

/-- Corollary: Open Question 2B holds in the 2D vector-valued cone space (R², R₊²). -/
theorem open_question_2B_on_R2 {R : Type u} (F : ArchimedeanOrderedField R)
    {X : Type w} (A : X → X) (hWB : IsWeaklyBessaga A)
    (α : R) (hα0 : F.lt F.zero α) (hα1 : F.lt α F.one) :
    ∃ (d : KMetric (prodOrderedNormedSpace F) X)
      (T : LinearPositiveOp (prodOrderedNormedSpace F)),
      IsComplete d ∧
      IsConeNonexpansive d A ∧
      IsContinuous d A ∧
      IsOrbitallyContinuous d A ∧
      OpConvergesToZero T ∧
      (∀ x : X, (prodOrderedNormedSpace F).le (d.dist (A (A x)) (A x)) (T.fn (d.dist (A x) x))) ∧
      IsWeaklyPicardOperator d A :=
  open_question_2B_resolution A hWB (F.one, F.zero)
    ⟨F.zero_le_one, F.le_refl F.zero⟩
    (fun h => F.zero_ne_one (congrArg Prod.fst h).symm)
    α hα0 hα1

end ConcreteR2

end WeaklyPicardKMetric

#print axioms WeaklyPicardKMetric.open_question_2A_general_Q
#print axioms WeaklyPicardKMetric.open_question_2A_resolution
#print axioms WeaklyPicardKMetric.open_question_2B_general_S
#print axioms WeaklyPicardKMetric.open_question_2B_resolution
#print axioms WeaklyPicardKMetric.open_question_2A_on_R2
#print axioms WeaklyPicardKMetric.open_question_2B_on_R2

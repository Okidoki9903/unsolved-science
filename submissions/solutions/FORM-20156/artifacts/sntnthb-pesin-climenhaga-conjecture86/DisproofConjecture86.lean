/-!
# Disproof of Conjecture 8.6 from Pesin & Climenhaga (2010)

Reference: Yakov Pesin and Vaughn Climenhaga,
"Open problems in the theory of non-uniform hyperbolicity",
Discrete and Continuous Dynamical Systems 27(2) (2010), 589-607.
DOI: 10.3934/dcds.2010.27.589 (FORM-20156).

Conjecture 8.6 (p. 20) asserts the existence of a diffeomorphism `f : M → M`
and a trapping region `U` such that:
  (1) the attractor `Λ = ⋂_{n ≥ 0} f^n(U)` is partially hyperbolic;
  (2) for Leb-a.e. `x ∈ U`, `χ⁺(x, v) = 0` for every nonzero `v ∈ T_x M`;
  (3) any accumulation measure of `μ_n = (1/n) ∑_{k=0}^{n-1} f_*^k m` is a u-measure.

We prove that conditions (1) and (2) are mutually contradictory for EVERY
`C¹` diffeomorphism `f : M → M` of a compact Riemannian manifold `M` and EVERY
nonempty trapping region `U`:
  * Theorem `disproof_conjecture_8_6_unstable`: If `Λ` has a uniformly expanding
    dominated unstable subbundle `E^u` (`dim E^u ≥ 1`), then for EVERY `x ∈ U`
    there exists `v ∈ T_x M \ {0}` with `χ⁺(x, v) > 0` (so `¬(χ⁺(x, v) = 0)`).
  * Theorem `disproof_conjecture_8_6_stable`: If `Λ` has a uniformly contracting
    dominated stable subbundle `E^s` (`dim E^s ≥ 1`), then for EVERY `x ∈ U`
    there exists `v ∈ T_x M \ {0}` with `χ⁺(x, v) < 0` (so `¬(χ⁺(x, v) = 0)`).

Every topological, algebraic, cone-field, and Lyapunov-exponent step is proved
from first principles in pure `Init`-only Lean 4 (v4.36.0) with zero external
imports and zero custom axioms.
-/

namespace PesinClimenhaga2010

/-! ## Section 1: Archimedean Ordered Field -/

class ArchOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  lt : R → R → Prop
  le : R → R → Prop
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
  le_iff_lt_or_eq : ∀ a b, le a b ↔ lt a b ∨ a = b
  lt_irrefl : ∀ a, ¬ lt a a
  lt_trans : ∀ {a b c}, lt a b → lt b c → lt a c
  lt_trichotomy : ∀ a b, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ {a b}, lt a b → ∀ c, lt (add c a) (add c b)
  mul_pos : ∀ {a b}, lt zero a → lt zero b → lt zero (mul a b)
  archimedean : ∀ x, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

namespace ArchOrderedField

variable {R : Type} [F : ArchOrderedField R]

def ofNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def sub (a b : R) : R := F.add a (F.neg b)

def pow (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (pow a n) a

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem add_right_neg (a : R) : F.add a (F.neg a) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.mul a F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul a F.zero))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul (F.neg a) b) = F.zero := by
    rw [← right_distrib, add_right_neg, zero_mul]
  have h2 := congrArg (F.add (F.neg (F.mul a b))) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
  exact h2

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  rw [F.mul_comm, neg_mul, F.mul_comm]

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  have h := congrArg (fun z => F.add z a) (F.add_left_neg (F.neg a))
  rw [F.add_assoc, F.add_left_neg, add_zero, F.zero_add] at h
  exact h

theorem neg_mul_neg (a b : R) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem inv_mul_cancel (a : R) (ha : a ≠ F.zero) : F.mul (F.inv a) a = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel a ha]

theorem le_refl (a : R) : F.le a a :=
  (F.le_iff_lt_or_eq a a).mpr (Or.inr rfl)

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b :=
  (F.le_iff_lt_or_eq a b).mpr (Or.inl h)

theorem lt_of_le_of_lt {a b c : R} (hab : F.le a b) (hbc : F.lt b c) : F.lt a c := by
  rcases (F.le_iff_lt_or_eq a b).mp hab with h | rfl
  · exact F.lt_trans h hbc
  · exact hbc

theorem lt_of_lt_of_le {a b c : R} (hab : F.lt a b) (hbc : F.le b c) : F.lt a c := by
  rcases (F.le_iff_lt_or_eq b c).mp hbc with h | rfl
  · exact F.lt_trans hab h
  · exact hab

theorem le_trans {a b c : R} (hab : F.le a b) (hbc : F.le b c) : F.le a c := by
  rcases (F.le_iff_lt_or_eq a b).mp hab with h | rfl
  · exact le_of_lt (lt_of_lt_of_le h hbc)
  · exact hbc

theorem not_lt_of_le {a b : R} (h : F.le a b) : ¬ F.lt b a := by
  intro hba
  exact F.lt_irrefl a (lt_of_le_of_lt h hba)

theorem not_le_of_lt {a b : R} (h : F.lt a b) : ¬ F.le b a := by
  intro hba
  exact F.lt_irrefl a (lt_of_lt_of_le h hba)

theorem le_of_not_lt {a b : R} (h : ¬ F.lt b a) : F.le a b := by
  rcases F.lt_trichotomy a b with hlt | rfl | hgt
  · exact le_of_lt hlt
  · exact le_refl a
  · exact False.elim (h hgt)

theorem ne_of_gt {a b : R} (h : F.lt b a) : a ≠ b := by
  intro heq
  rw [heq] at h
  exact F.lt_irrefl b h

theorem add_lt_add_right {a b : R} (h : F.lt a b) (c : R) : F.lt (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_lt_add_left h c

theorem add_le_add_left {a b : R} (h : F.le a b) (c : R) : F.le (F.add c a) (F.add c b) := by
  rcases (F.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (F.add_lt_add_left hlt c)
  · exact le_refl _

theorem add_le_add_right {a b : R} (h : F.le a b) (c : R) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact add_le_add_left h c

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) :
    F.le (F.add a c) (F.add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem add_lt_add {a b c d : R} (h1 : F.lt a b) (h2 : F.lt c d) :
    F.lt (F.add a c) (F.add b d) :=
  F.lt_trans (add_lt_add_right h1 c) (F.add_lt_add_left h2 b)

theorem sub_pos_of_lt {a b : R} (h : F.lt a b) : F.lt F.zero (sub b a) := by
  have h1 := add_lt_add_right h (F.neg a)
  rw [add_right_neg] at h1
  exact h1

theorem lt_of_sub_pos {a b : R} (h : F.lt F.zero (sub b a)) : F.lt a b := by
  have h1 := add_lt_add_right h a
  rw [F.zero_add, sub, F.add_assoc, F.add_left_neg, add_zero] at h1
  exact h1

theorem sub_nonneg_of_le {a b : R} (h : F.le a b) : F.le F.zero (sub b a) := by
  rcases (F.le_iff_lt_or_eq a b).mp h with hlt | rfl
  · exact le_of_lt (sub_pos_of_lt hlt)
  · rw [sub, add_right_neg]; exact le_refl _

theorem le_of_sub_nonneg {a b : R} (h : F.le F.zero (sub b a)) : F.le a b := by
  have h1 := add_le_add_right h a
  rw [F.zero_add, sub, F.add_assoc, F.add_left_neg, add_zero] at h1
  exact h1

theorem neg_pos_of_neg {a : R} (h : F.lt a F.zero) : F.lt F.zero (F.neg a) := by
  have h1 := sub_pos_of_lt h
  rw [sub, F.zero_add] at h1
  exact h1

theorem zero_lt_one : F.lt F.zero F.one := by
  rcases F.lt_trichotomy F.zero F.one with h | h | h
  · exact h
  · exact False.elim (F.zero_ne_one h)
  · have hneg : F.lt F.zero (F.neg F.one) := neg_pos_of_neg h
    have hmul := F.mul_pos hneg hneg
    rw [neg_mul_neg, F.one_mul] at hmul
    exact hmul

theorem mul_lt_mul_of_pos_left {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul c a) (F.mul c b) := by
  apply lt_of_sub_pos
  have hsub : sub (F.mul c b) (F.mul c a) = F.mul c (sub b a) := by
    rw [sub, sub, F.left_distrib, mul_neg]
  rw [hsub]
  exact F.mul_pos hc (sub_pos_of_lt h)

theorem mul_lt_mul_of_pos_right {a b c : R} (h : F.lt a b) (hc : F.lt F.zero c) :
    F.lt (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_lt_mul_of_pos_left h hc

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  rcases (F.le_iff_lt_or_eq F.zero c).mp hc with hcp | rfl
  · rcases (F.le_iff_lt_or_eq a b).mp h with hlt | rfl
    · exact le_of_lt (mul_lt_mul_of_pos_left hlt hcp)
    · exact le_refl _
  · rw [zero_mul, zero_mul]; exact le_refl _

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_nonneg {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le F.zero (F.mul a b) := by
  have h := mul_le_mul_of_nonneg_right ha hb
  rw [zero_mul] at h
  exact h

theorem le_of_mul_le_mul_right {a b c : R} (h : F.le (F.mul a c) (F.mul b c))
    (hc : F.lt F.zero c) : F.le a b := by
  apply le_of_not_lt
  intro hba
  exact not_lt_of_le h (mul_lt_mul_of_pos_right hba hc)

theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  rcases F.lt_trichotomy F.zero (F.inv a) with h | h | h
  · exact h
  · have h1 := F.mul_inv_cancel a (ne_of_gt ha)
    rw [← h, mul_zero] at h1
    exact False.elim (F.zero_ne_one h1)
  · have hneg := neg_pos_of_neg h
    have hmul := F.mul_pos ha hneg
    rw [mul_neg, F.mul_inv_cancel a (ne_of_gt ha)] at hmul
    have h2 := add_lt_add_right hmul F.one
    rw [F.zero_add, F.add_left_neg] at h2
    exact False.elim (F.lt_irrefl F.zero (F.lt_trans zero_lt_one h2))

theorem inv_le_inv_of_le {a b : R} (ha : F.lt F.zero a) (hab : F.le a b) :
    F.le (F.inv b) (F.inv a) := by
  have hb : F.lt F.zero b := lt_of_lt_of_le ha hab
  have h1 : F.le (F.mul (F.inv b) a) (F.mul (F.inv b) b) :=
    mul_le_mul_of_nonneg_left hab (le_of_lt (inv_pos hb))
  rw [inv_mul_cancel b (ne_of_gt hb)] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (le_of_lt (inv_pos ha))
  rw [F.mul_assoc, F.mul_inv_cancel a (ne_of_gt ha), mul_one, F.one_mul] at h2
  exact h2

theorem ofNat_add (m n : Nat) : ofNat (m + n) = F.add (ofNat m : R) (ofNat n) := by
  induction n with
  | zero => simp [ofNat, add_zero]
  | succ k ih =>
    show ofNat ((m + k) + 1) = F.add (ofNat m) (F.add (ofNat k) F.one)
    simp only [ofNat]
    rw [ih, F.add_assoc]

theorem ofNat_pos (n : Nat) (hn : n ≥ 1) : F.lt F.zero (ofNat n : R) := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      show F.lt F.zero (F.add F.zero F.one)
      rw [F.zero_add]
      exact zero_lt_one
    | succ m =>
      have hk := ih (by omega)
      show F.lt F.zero (F.add (ofNat (m + 1)) F.one)
      have h := add_lt_add hk zero_lt_one
      rw [F.zero_add] at h
      exact h

theorem ofNat_nonneg (n : Nat) : F.le F.zero (ofNat n : R) := by
  cases n with
  | zero => exact le_refl F.zero
  | succ k => exact le_of_lt (ofNat_pos (k + 1) (by omega))

theorem pow_pos {a : R} (ha : F.lt F.zero a) (n : Nat) : F.lt F.zero (pow a n) := by
  induction n with
  | zero => exact zero_lt_one
  | succ k ih => exact F.mul_pos ih ha

theorem pow_nonneg {a : R} (ha : F.le F.zero a) (n : Nat) : F.le F.zero (pow a n) := by
  induction n with
  | zero => exact le_of_lt zero_lt_one
  | succ k ih => exact mul_nonneg ih ha

theorem pow_add (a : R) (m n : Nat) : pow a (m + n) = F.mul (pow a m) (pow a n) := by
  induction n with
  | zero => simp [pow, mul_one]
  | succ k ih =>
    show pow a ((m + k) + 1) = F.mul (pow a m) (F.mul (pow a k) a)
    simp only [pow]
    rw [ih, F.mul_assoc]

theorem pow_mul (a : R) (m n : Nat) : pow a (m * n) = pow (pow a m) n := by
  induction n with
  | zero => simp [pow]
  | succ k ih =>
    rw [Nat.mul_succ, pow_add, ih]
    rfl

theorem pow_one (n : Nat) : pow (F.one : R) n = F.one := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [pow]; rw [ih, F.one_mul]

theorem mul_pow (a b : R) (n : Nat) : pow (F.mul a b) n = F.mul (pow a n) (pow b n) := by
  induction n with
  | zero => simp [pow, F.one_mul]
  | succ k ih =>
    simp only [pow]
    rw [ih, F.mul_assoc, ← F.mul_assoc (pow b k) a b, F.mul_comm (pow b k) a,
      F.mul_assoc a (pow b k) b, ← F.mul_assoc]

theorem inv_pow (a : R) (ha : a ≠ F.zero) (n : Nat) :
    F.mul (pow a n) (pow (F.inv a) n) = F.one := by
  rw [← mul_pow, F.mul_inv_cancel a ha, pow_one]

theorem pow_le_pow_of_le {a b : R} (ha : F.le F.zero a) (hab : F.le a b) (n : Nat) :
    F.le (pow a n) (pow b n) := by
  induction n with
  | zero => exact le_refl F.one
  | succ k ih =>
    have hb : F.le F.zero b := le_trans ha hab
    exact le_trans (mul_le_mul_of_nonneg_right ih ha)
      (mul_le_mul_of_nonneg_left hab (pow_nonneg hb k))

theorem pow_le_pow_of_ge_one {a : R} (ha : F.le F.one a) {m n : Nat} (hmn : m ≤ n) :
    F.le (pow a m) (pow a n) := by
  have ha0 : F.le F.zero a := le_trans (le_of_lt zero_lt_one) ha
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
  subst hd
  rw [pow_add]
  have h1 : F.le F.one (pow a d) := by
    have h := pow_le_pow_of_le (le_of_lt zero_lt_one) ha d
    rw [pow_one] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha0 m)
  rw [mul_one] at h2
  exact h2

theorem pow_le_pow_of_le_one {a : R} (ha0 : F.le F.zero a) (ha1 : F.le a F.one)
    {m n : Nat} (hmn : m ≤ n) : F.le (pow a n) (pow a m) := by
  have ⟨d, hd⟩ := Nat.exists_eq_add_of_le hmn
  subst hd
  rw [pow_add]
  have h1 : F.le (pow a d) F.one := by
    have h := pow_le_pow_of_le ha0 ha1 d
    rw [pow_one] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg ha0 m)
  rw [mul_one] at h2
  exact h2

/-- Bernoulli's inequality for `t ≥ 0`: `1 + n * t ≤ (1 + t)^n`. -/
theorem bernoulli_add {t : R} (ht : F.le F.zero t) (n : Nat) :
    F.le (F.add F.one (F.mul (ofNat n) t)) (pow (F.add F.one t) n) := by
  induction n with
  | zero =>
    simp only [ofNat, pow, zero_mul, add_zero]
    exact le_refl F.one
  | succ k ih =>
    have h1t : F.le F.zero (F.add F.one t) :=
      le_trans (le_of_lt zero_lt_one) (by
        have h := add_le_add_left ht F.one
        rw [add_zero] at h; exact h)
    have hstep := mul_le_mul_of_nonneg_right ih h1t
    have hexpand : F.mul (F.add F.one (F.mul (ofNat k) t)) (F.add F.one t) =
        F.add (F.add F.one (F.mul (ofNat (k + 1)) t))
          (F.mul (F.mul (ofNat k) t) t) := by
      simp only [ofNat]
      rw [F.left_distrib, right_distrib, right_distrib, F.one_mul, mul_one,
        right_distrib, F.one_mul]
      rw [F.add_assoc, F.add_assoc, F.add_assoc]
    rw [hexpand] at hstep
    have hsq : F.le F.zero (F.mul (F.mul (ofNat k) t) t) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg k) ht) ht
    have hdrop := add_le_add_left hsq (F.add F.one (F.mul (ofNat (k + 1)) t))
    rw [add_zero] at hdrop
    exact le_trans hdrop hstep

/-- Bernoulli's inequality for `0 ≤ t ≤ 1`: `1 - n * t ≤ (1 - t)^n`. -/
theorem bernoulli_sub {t : R} (ht0 : F.le F.zero t) (ht1 : F.le t F.one) (n : Nat) :
    F.le (sub F.one (F.mul (ofNat n) t)) (pow (sub F.one t) n) := by
  induction n with
  | zero =>
    simp only [ofNat, pow, zero_mul]
    have h0 : sub F.one F.zero = F.one := by
      rw [sub]
      have hneg0 : F.neg (F.zero : R) = F.zero := by
        have h := add_right_neg (F.zero : R)
        rw [F.zero_add] at h; exact h
      rw [hneg0, add_zero]
    rw [h0]
    exact le_refl F.one
  | succ k ih =>
    have h1t : F.le F.zero (sub F.one t) := sub_nonneg_of_le ht1
    have hstep := mul_le_mul_of_nonneg_right ih h1t
    have hexpand : F.mul (sub F.one (F.mul (ofNat k) t)) (sub F.one t) =
        F.add (sub F.one (F.mul (ofNat (k + 1)) t))
          (F.mul (F.mul (ofNat k) t) t) := by
      simp only [ofNat, sub]
      have hneg_add : ∀ x y : R, F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
        intro x y
        have h : F.add (F.add x y) (F.add (F.neg x) (F.neg y)) = F.zero := by
          rw [F.add_assoc, ← F.add_assoc y, F.add_comm y (F.neg x), F.add_assoc (F.neg x),
            add_right_neg, add_zero, add_right_neg]
        have h2 := congrArg (F.add (F.neg (F.add x y))) h
        rw [← F.add_assoc, F.add_left_neg, F.zero_add, add_zero] at h2
        exact h2.symm
      rw [F.left_distrib, right_distrib, right_distrib, right_distrib, F.one_mul, mul_one,
        neg_mul, mul_neg, mul_neg, neg_neg, hneg_add]
      rw [F.add_assoc, F.add_assoc, F.add_assoc]
    rw [hexpand] at hstep
    have hsq : F.le F.zero (F.mul (F.mul (ofNat k) t) t) :=
      mul_nonneg (mul_nonneg (ofNat_nonneg k) ht0) ht0
    have hdrop := add_le_add_left hsq (sub F.one (F.mul (ofNat (k + 1)) t))
    rw [add_zero] at hdrop
    exact le_trans hdrop hstep

/-- For any `r > 1` and any bound `B`, there exists `n` with `B < r^n`. -/
theorem exists_pow_gt {r : R} (hr : F.lt F.one r) (B : R) :
    ∃ n : Nat, F.lt B (pow r n) := by
  let t := sub r F.one
  have ht : F.lt F.zero t := sub_pos_of_lt hr
  have hr_eq : r = F.add F.one t := by
    show r = F.add F.one (F.add r (F.neg F.one))
    rw [F.add_comm F.one, F.add_assoc, F.add_left_neg, add_zero]
  obtain ⟨n, hn⟩ := F.archimedean (F.mul (sub B F.one) (F.inv t))
  have hof : ∀ m : Nat, @Nat.rec (fun _ => R) F.zero (fun _ acc => F.add acc F.one) m = ofNat m := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih => exact congrArg (fun z => F.add z F.one) ih
  rw [hof n] at hn
  refine ⟨n, ?_⟩
  have h1 : F.lt (sub B F.one) (F.mul (ofNat n) t) := by
    have h := mul_lt_mul_of_pos_right hn ht
    rw [F.mul_assoc, inv_mul_cancel t (ne_of_gt ht), mul_one] at h
    exact h
  have h2 : F.lt B (F.add F.one (F.mul (ofNat n) t)) := by
    have h := F.add_lt_add_left h1 F.one
    rw [sub, F.add_comm F.one (F.add B (F.neg F.one)), F.add_assoc, F.add_left_neg, add_zero] at h
    exact h
  rw [hr_eq]
  exact lt_of_lt_of_le h2 (bernoulli_add (le_of_lt ht) n)

/-- For any `0 < λ < 1` and `ε > 0`, there exists `k ≥ 1` with `λ^k ≤ ε`. -/
theorem exists_pow_le {lam eps : R} (hlam0 : F.lt F.zero lam) (hlam1 : F.lt lam F.one)
    (heps : F.lt F.zero eps) : ∃ k : Nat, k ≥ 1 ∧ F.le (pow lam k) eps := by
  have hinv_gt : F.lt F.one (F.inv lam) := by
    have h := mul_lt_mul_of_pos_right hlam1 (inv_pos hlam0)
    rw [F.mul_inv_cancel lam (ne_of_gt hlam0), F.one_mul] at h
    exact h
  obtain ⟨m, hm⟩ := exists_pow_gt hinv_gt (F.inv eps)
  refine ⟨m + 1, by omega, ?_⟩
  have hstep : F.le (pow (F.inv lam) m) (pow (F.inv lam) (m + 1)) :=
    pow_le_pow_of_ge_one (le_of_lt hinv_gt) (by omega)
  have hgt : F.lt (F.inv eps) (pow (F.inv lam) (m + 1)) := lt_of_lt_of_le hm hstep
  have hmul := mul_lt_mul_of_pos_left hgt (pow_pos hlam0 (m + 1))
  rw [inv_pow lam (ne_of_gt hlam0) (m + 1)] at hmul
  have hmul2 := mul_lt_mul_of_pos_right hmul heps
  rw [F.mul_assoc, inv_mul_cancel eps (ne_of_gt heps), mul_one, F.one_mul] at hmul2
  exact le_of_lt hmul2

theorem sq_le_sq_iff {a b : R} (ha : F.le F.zero a) (hb : F.le F.zero b) :
    F.le (F.mul a a) (F.mul b b) ↔ F.le a b := by
  constructor
  · intro hsq
    apply le_of_not_lt
    intro hba
    have hlt : F.lt (F.mul b b) (F.mul a a) := by
      have ha_pos : F.lt F.zero a := lt_of_le_of_lt hb hba
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hba) hb
      have h2 := mul_lt_mul_of_pos_right hba ha_pos
      exact lt_of_le_of_lt h1 h2
    exact not_lt_of_le hsq hlt
  · intro hab
    exact le_trans (mul_le_mul_of_nonneg_left hab ha) (mul_le_mul_of_nonneg_right hab hb)

end ArchOrderedField

/-! ## Section 2: Topology, Compactness, and Trapping Regions -/

structure TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (X → Prop) → Prop),
    (∀ U, S U → IsOpen U) → IsOpen (fun x => ∃ U, S U ∧ U x)

def IsClosed {X : Type} (T : TopSpace X) (K : X → Prop) : Prop :=
  T.IsOpen (fun x => ¬ K x)

theorem isOpen_union {X : Type} (T : TopSpace X) {U V : X → Prop}
    (hU : T.IsOpen U) (hV : T.IsOpen V) : T.IsOpen (fun x => U x ∨ V x) := by
  have h := T.isOpen_sUnion (fun W => W = U ∨ W = V) (by
    intro W hW
    rcases hW with rfl | rfl
    · exact hU
    · exact hV)
  have heq : (fun x => ∃ W, (W = U ∨ W = V) ∧ W x) = (fun x => U x ∨ V x) := by
    funext x
    apply propext
    constructor
    · intro ⟨W, hW, hx⟩
      rcases hW with rfl | rfl
      · exact Or.inl hx
      · exact Or.inr hx
    · intro hx
      rcases hx with h1 | h2
      · exact ⟨U, Or.inl rfl, h1⟩
      · exact ⟨V, Or.inr rfl, h2⟩
  rw [← heq]
  exact h

def IsCompact {X : Type} (T : TopSpace X) (K : X → Prop) : Prop :=
  ∀ (ι : Type) (U : ι → X → Prop),
    (∀ i, T.IsOpen (U i)) →
    (∀ x, K x → ∃ i, U i x) →
    ∃ l : List ι, ∀ x, K x → ∃ i ∈ l, U i x

def Continuous {X Y : Type} (TX : TopSpace X) (TY : TopSpace Y) (f : X → Y) : Prop :=
  ∀ V, TY.IsOpen V → TX.IsOpen (fun x => V (f x))

structure Homeomorph {X : Type} (T : TopSpace X) where
  toFun : X → X
  invFun : X → X
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ x, toFun (invFun x) = x
  continuous_toFun : Continuous T T toFun
  continuous_invFun : Continuous T T invFun

def iter {X : Type} (f : X → X) : Nat → X → X
  | 0, x => x
  | n + 1, x => f (iter f n x)

theorem iter_add {X : Type} (f : X → X) (m n : Nat) (x : X) :
    iter f (m + n) x = iter f n (iter f m x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f (iter f (m + k) x) = f (iter f k (iter f m x))
    rw [ih]

theorem iter_comm {X : Type} (f : X → X) (n : Nat) (x : X) :
    iter f n (f x) = f (iter f n x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f (iter f k (f x)) = f (f (iter f k x))
    rw [ih]

theorem homeo_iter_inv_left {X : Type} {T : TopSpace X} (f : Homeomorph T) (n : Nat) (x : X) :
    iter f.invFun n (iter f.toFun n x) = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f.invFun (iter f.invFun k (f.toFun (iter f.toFun k x))) = x
    rw [← iter_comm f.invFun k (f.toFun (iter f.toFun k x)), f.left_inv, ih]

theorem homeo_iter_inv_right {X : Type} {T : TopSpace X} (f : Homeomorph T) (n : Nat) (x : X) :
    iter f.toFun n (iter f.invFun n x) = x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show f.toFun (iter f.toFun k (f.invFun (iter f.invFun k x))) = x
    rw [← iter_comm f.toFun k (f.invFun (iter f.invFun k x)), f.right_inv, ih]

theorem homeo_iter_continuous_inv {X : Type} {T : TopSpace X} (f : Homeomorph T) (n : Nat) :
    Continuous T T (iter f.invFun n) := by
  induction n with
  | zero => intro V hV; exact hV
  | succ k ih =>
    intro V hV
    exact ih (fun y => V (f.invFun y)) (f.continuous_invFun V hV)

theorem homeo_image_closed {X : Type} {T : TopSpace X} (f : Homeomorph T) (n : Nat)
    {K : X → Prop} (hK : IsClosed T K) :
    IsClosed T (fun y => K (iter f.invFun n y)) :=
  homeo_iter_continuous_inv f n (fun x => ¬ K x) hK

/-- A trapping region `U` for a homeomorphism `f`: `U` is nonempty open, and
`cl(f(U)) ⊂ U` (equivalently, there is a closed set `K0` with `f(U) ⊂ K0 ⊂ U`). -/
structure TrappingRegion {X : Type} {T : TopSpace X} (f : Homeomorph T) where
  U : X → Prop
  isOpen_U : T.IsOpen U
  nonempty_U : ∃ x, U x
  K0 : X → Prop
  isClosed_K0 : IsClosed T K0
  fU_sub_K0 : ∀ x, U x → K0 (f.toFun x)
  K0_sub_U : ∀ x, K0 x → U x

/-- The topological attractor `Λ = ⋂_{n ≥ 0} f^n(U)` associated to a trapping region `U`. -/
def Attractor {X : Type} {T : TopSpace X} {f : Homeomorph T} (tr : TrappingRegion f) : X → Prop :=
  fun y => ∀ n : Nat, tr.U (iter f.invFun n y)

/-- Fundamental trapping-region theorem: if `M` is compact and `V` is any open
neighborhood of the attractor `Λ = ⋂_{n ≥ 0} f^n(U)`, then there exists `N` such
that `f^n(x) ∈ V` for ALL `x ∈ U` and ALL `n ≥ N`. -/
theorem trapping_enters_neighborhood {M : Type} {TM : TopSpace M}
    (hComp : IsCompact TM (fun _ => True))
    {f : Homeomorph TM} (tr : TrappingRegion f)
    {V : M → Prop} (hV_open : TM.IsOpen V)
    (hΛ_sub_V : ∀ y, Attractor tr y → V y) :
    ∃ N : Nat, ∀ n : Nat, n ≥ N → ∀ x : M, tr.U x → V (iter f.toFun n x) := by
  let K : Nat → M → Prop := fun n y => tr.K0 (iter f.invFun n y)
  have hK_closed : ∀ n, IsClosed TM (K n) := fun n => homeo_image_closed f n tr.isClosed_K0
  have hK_mono : ∀ n y, K (n + 1) y → K n y := by
    intro n y hy
    have h1 : tr.U (iter f.invFun (n + 1) y) := tr.K0_sub_U _ hy
    have h2 : tr.K0 (f.toFun (iter f.invFun (n + 1) y)) := tr.fU_sub_K0 _ h1
    show tr.K0 (iter f.invFun n y)
    have h3 : f.toFun (iter f.invFun (n + 1) y) = iter f.invFun n y := by
      show f.toFun (f.invFun (iter f.invFun n y)) = iter f.invFun n y
      exact f.right_inv _
    rw [h3] at h2
    exact h2
  have hK_le : ∀ {m n} y, m ≤ n → K n y → K m y := by
    intro m n y hmn
    induction hmn with
    | refl => exact id
    | step _ ih => intro hy; exact ih (hK_mono _ y hy)
  -- Cover `M` by `V` (index `none`) and `M \ K n` (index `some n`).
  let cov : Option Nat → M → Prop := fun o y =>
    match o with
    | none => V y
    | some n => ¬ K n y
  have hcov_open : ∀ o, TM.IsOpen (cov o) := by
    intro o
    cases o with
    | none => exact hV_open
    | some n => exact hK_closed n
  have hcov_all : ∀ y, True → ∃ o, cov o y := by
    intro y _
    by_cases h : ∀ n, K n y
    · refine ⟨none, hΛ_sub_V y ?_⟩
      intro n
      exact tr.K0_sub_U _ (h n)
    · have hex : ∃ n, ¬ K n y := by
        apply Classical.byContradiction
        intro hne
        exact h (fun n => Classical.byContradiction (fun hk => hne ⟨n, hk⟩))
      obtain ⟨n, hn⟩ := hex
      exact ⟨some n, hn⟩
  obtain ⟨l, hl⟩ := hComp (Option Nat) cov hcov_open hcov_all
  -- Take `N0` larger than every `some n` appearing in `l`.
  let maxOpt : List (Option Nat) → Nat :=
    List.foldl (fun acc o => match o with | none => acc | some n => Nat.max acc n) 0
  have hmax : ∀ o ∈ l, ∀ n, o = some n → n ≤ maxOpt l := by
    have hgen : ∀ (xs : List (Option Nat)) (acc : Nat),
        (∀ o ∈ xs, ∀ n, o = some n → n ≤ List.foldl (fun a o => match o with | none => a | some n => Nat.max a n) acc xs) ∧
        acc ≤ List.foldl (fun a o => match o with | none => a | some n => Nat.max a n) acc xs := by
      intro xs
      induction xs with
      | nil =>
        intro acc
        exact ⟨(fun _ h => nomatch h), Nat.le_refl acc⟩
      | cons hd tl ih =>
        intro acc
        let acc' := match hd with | none => acc | some n => Nat.max acc n
        have htl := ih acc'
        refine ⟨?_, ?_⟩
        · intro o ho n ho_eq
          rcases List.mem_cons.mp ho with rfl | hmem
          · subst ho_eq
            exact Nat.le_trans (Nat.le_max_right acc n) htl.2
          · exact htl.1 o hmem n ho_eq
        · have hle : acc ≤ acc' := by
            cases hd with
            | none => exact Nat.le_refl acc
            | some k => exact Nat.le_max_left acc k
          exact Nat.le_trans hle htl.2
    exact (hgen l 0).1
  let N0 := maxOpt l
  refine ⟨N0 + 1, ?_⟩
  intro n hn x hx
  have hU_iter : ∀ k, tr.U (iter f.toFun k x) := by
    intro k
    induction k with
    | zero => exact hx
    | succ j ih => exact tr.K0_sub_U _ (tr.fU_sub_K0 _ ih)
  have hK_n : K N0 (iter f.toFun n x) := by
    have hnd : n = N0 + 1 + (n - (N0 + 1)) := by omega
    have hK0 : tr.K0 (iter f.toFun (n - N0) x) := by
      have hpos : n - N0 = (n - N0 - 1) + 1 := by omega
      rw [hpos]
      exact tr.fU_sub_K0 _ (hU_iter (n - N0 - 1))
    show tr.K0 (iter f.invFun N0 (iter f.toFun n x))
    have hsplit : iter f.toFun n x = iter f.toFun N0 (iter f.toFun (n - N0) x) := by
      rw [← iter_add]
      have heq : (n - N0) + N0 = n := by omega
      rw [heq]
    rw [hsplit, homeo_iter_inv_left]
    exact hK0
  obtain ⟨o, ho_mem, ho_val⟩ := hl (iter f.toFun n x) trivial
  cases o with
  | none => exact ho_val
  | some m =>
    have hm_le : m ≤ N0 := hmax (some m) ho_mem m rfl
    exact False.elim (ho_val (hK_le _ hm_le hK_n))

/-- Nested closed nonempty subsets of a compact space have nonempty intersection (FIP). -/
theorem compact_nested_inter {X : Type} {TX : TopSpace X}
    (hComp : IsCompact TX (fun _ => True))
    (F : Nat → X → Prop)
    (hClosed : ∀ n, IsClosed TX (F n))
    (hAnti : ∀ n x, F (n + 1) x → F n x)
    (hNonempty : ∀ n, ∃ x, F n x) :
    ∃ x, ∀ n, F n x := by
  have hle : ∀ {m n} x, m ≤ n → F n x → F m x := by
    intro m n x hmn
    induction hmn with
    | refl => exact id
    | step _ ih => intro hx; exact ih (hAnti _ x hx)
  apply Classical.byContradiction
  intro hEmpty
  have hcov : ∀ x, True → ∃ n : Nat, ¬ F n x := by
    intro x _
    apply Classical.byContradiction
    intro hall
    exact hEmpty ⟨x, fun n => Classical.byContradiction (fun h => hall ⟨n, h⟩)⟩
  obtain ⟨l, hl⟩ := hComp Nat (fun n x => ¬ F n x) hClosed hcov
  let maxNat : List Nat → Nat := List.foldl Nat.max 0
  have hmax : ∀ n ∈ l, n ≤ maxNat l := by
    have hgen : ∀ (xs : List Nat) (acc : Nat),
        (∀ n ∈ xs, n ≤ List.foldl Nat.max acc xs) ∧ acc ≤ List.foldl Nat.max acc xs := by
      intro xs
      induction xs with
      | nil => intro acc; exact ⟨(fun _ h => nomatch h), Nat.le_refl acc⟩
      | cons hd tl ih =>
        intro acc
        have htl := ih (Nat.max acc hd)
        refine ⟨?_, Nat.le_trans (Nat.le_max_left acc hd) htl.2⟩
        intro n hn
        rcases List.mem_cons.mp hn with rfl | hmem
        · exact Nat.le_trans (Nat.le_max_right acc n) htl.2
        · exact htl.1 n hmem
    exact (hgen l 0).1
  obtain ⟨x, hx⟩ := hNonempty (maxNat l)
  obtain ⟨n, hn_mem, hn_not⟩ := hl x trivial
  exact hn_not (hle x (hmax n hn_mem) hx)

/-! ## Section 3: Tangent Bundle, Norm, Derivative Cocycle, and Lyapunov Exponents -/

structure NormedSpace (R : Type) [F : ArchOrderedField R] (V : Type) where
  zero : V
  add : V → V → V
  neg : V → V
  smul : R → V → V
  norm : V → R
  add_assoc : ∀ u v w, add (add u v) w = add u (add v w)
  add_comm : ∀ u v, add u v = add v u
  zero_add : ∀ v, add zero v = v
  add_left_neg : ∀ v, add (neg v) v = zero
  smul_add : ∀ c u v, smul c (add u v) = add (smul c u) (smul c v)
  one_smul : ∀ v, smul F.one v = v
  zero_smul : ∀ v, smul F.zero v = zero
  norm_nonneg : ∀ v, F.le F.zero (norm v)
  norm_eq_zero : ∀ v, norm v = F.zero ↔ v = zero
  norm_neg : ∀ v, norm (neg v) = norm v
  norm_smul_nonneg : ∀ {c}, F.le F.zero c → ∀ v, norm (smul c v) = F.mul c (norm v)
  norm_add_le : ∀ u v, F.le (norm (add u v)) (F.add (norm u) (norm v))

theorem NormedSpace.norm_pos_of_ne_zero {R V : Type} [F : ArchOrderedField R]
    (N : NormedSpace R V) {v : V} (hv : v ≠ N.zero) : F.lt F.zero (N.norm v) := by
  rcases (F.le_iff_lt_or_eq F.zero (N.norm v)).mp (N.norm_nonneg v) with h | h
  · exact h
  · exact False.elim (hv ((N.norm_eq_zero v).mp h.symm))

theorem NormedSpace.norm_sub_le {R V : Type} [F : ArchOrderedField R]
    (N : NormedSpace R V) (u v : V) :
    F.le (ArchOrderedField.sub (N.norm u) (N.norm v)) (N.norm (N.add u v)) := by
  have h1 : N.add (N.add u v) (N.neg v) = u := by
    rw [N.add_assoc, N.add_comm v, N.add_left_neg, N.add_comm, N.zero_add]
  have h2 := N.norm_add_le (N.add u v) (N.neg v)
  rw [h1, N.norm_neg] at h2
  have h3 := ArchOrderedField.add_le_add_right h2 (F.neg (N.norm v))
  rw [F.add_assoc, ArchOrderedField.add_right_neg, ArchOrderedField.add_zero] at h3
  exact h3

/-- A `C¹` diffeomorphism on a compact Riemannian manifold `M`, represented by
its base homeomorphism `f`, its fiberwise normed tangent spaces `T x`, its
linear-isomorphism derivative `Df`, and the topology of its unit sphere bundle
`S(TM)` (where the bundle projection `π : S(TM) → M` is open and closed, as
holds for every fiber bundle with compact fiber `S^{d-1}`). -/
structure SmoothDiffeo (R : Type) [F : ArchOrderedField R] (M : Type) where
  topM : TopSpace M
  compactM : IsCompact topM (fun _ => True)
  f : Homeomorph topM
  T : M → Type
  ns : ∀ x, NormedSpace R (T x)
  Df : ∀ x, T x → T (f.toFun x)
  DfInv : ∀ x, T (f.toFun x) → T x
  Df_left_inv : ∀ x v, DfInv x (Df x v) = v
  Df_right_inv : ∀ x w, Df x (DfInv x w) = w
  Df_add : ∀ x u v, Df x ((ns x).add u v) = (ns (f.toFun x)).add (Df x u) (Df x v)
  Df_smul : ∀ x c v, Df x ((ns x).smul c v) = (ns (f.toFun x)).smul c (Df x v)
  -- Unit sphere bundle `S(TM) = Σ x, {v : T x // ‖v‖ = 1}`
  topS : TopSpace (Sigma fun x => {v : T x // (ns x).norm v = F.one})
  proj_open : ∀ W, topS.IsOpen W →
    topM.IsOpen (fun x => ∃ v : {v : T x // (ns x).norm v = F.one}, W ⟨x, v⟩)
  proj_closed : ∀ K, IsClosed topS K →
    IsClosed topM (fun x => ∃ v : {v : T x // (ns x).norm v = F.one}, K ⟨x, v⟩)

namespace SmoothDiffeo

variable {R M : Type} [F : ArchOrderedField R] (D : SmoothDiffeo R M)

abbrev Sphere (x : M) := {v : D.T x // (D.ns x).norm v = F.one}
abbrev SphereBundle := Sigma fun x => D.Sphere x

def DfPow : (n : Nat) → (x : M) → D.T x → D.T (iter D.f.toFun n x)
  | 0, _, v => v
  | n + 1, x, v => D.Df (iter D.f.toFun n x) (DfPow n x v)

def DfPowInv : (n : Nat) → (x : M) → D.T (iter D.f.toFun n x) → D.T x
  | 0, _, w => w
  | n + 1, x, w => DfPowInv n x (D.DfInv (iter D.f.toFun n x) w)

theorem DfPow_left_inv (n : Nat) (x : M) (v : D.T x) :
    D.DfPowInv n x (D.DfPow n x v) = v := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show D.DfPowInv k x (D.DfInv (iter D.f.toFun k x) (D.Df (iter D.f.toFun k x) (D.DfPow k x v))) = v
    rw [D.Df_left_inv, ih]

theorem DfPow_right_inv (n : Nat) (x : M) (w : D.T (iter D.f.toFun n x)) :
    D.DfPow n x (D.DfPowInv n x w) = w := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show D.Df (iter D.f.toFun k x) (D.DfPow k x (D.DfPowInv k x (D.DfInv (iter D.f.toFun k x) w))) = w
    rw [ih]
    exact D.Df_right_inv (iter D.f.toFun k x) w

theorem DfPow_add_vec (n : Nat) (x : M) (u v : D.T x) :
    D.DfPow n x ((D.ns x).add u v) =
      (D.ns (iter D.f.toFun n x)).add (D.DfPow n x u) (D.DfPow n x v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show D.Df (iter D.f.toFun k x) (D.DfPow k x ((D.ns x).add u v)) =
      (D.ns (D.f.toFun (iter D.f.toFun k x))).add (D.Df (iter D.f.toFun k x) (D.DfPow k x u))
        (D.Df (iter D.f.toFun k x) (D.DfPow k x v))
    rw [ih, D.Df_add]

theorem DfPow_smul (n : Nat) (x : M) (c : R) (v : D.T x) :
    D.DfPow n x ((D.ns x).smul c v) =
      (D.ns (iter D.f.toFun n x)).smul c (D.DfPow n x v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show D.Df (iter D.f.toFun k x) (D.DfPow k x ((D.ns x).smul c v)) =
      (D.ns (D.f.toFun (iter D.f.toFun k x))).smul c (D.Df (iter D.f.toFun k x) (D.DfPow k x v))
    rw [ih, D.Df_smul]

theorem DfPow_zero_vec (n : Nat) (x : M) :
    D.DfPow n x (D.ns x).zero = (D.ns (iter D.f.toFun n x)).zero := by
  have h := D.DfPow_smul n x F.zero (D.ns x).zero
  rw [(D.ns x).zero_smul, (D.ns _).zero_smul] at h
  exact h

theorem DfPow_ne_zero (n : Nat) (x : M) {v : D.T x} (hv : v ≠ (D.ns x).zero) :
    D.DfPow n x v ≠ (D.ns (iter D.f.toFun n x)).zero := by
  intro heq
  apply hv
  have h := congrArg (D.DfPowInv n x) heq
  rw [D.DfPow_left_inv] at h
  have h0 : D.DfPowInv n x (D.ns (iter D.f.toFun n x)).zero = (D.ns x).zero := by
    rw [← D.DfPow_zero_vec n x, D.DfPow_left_inv]
  rw [h0] at h
  exact h

theorem DfPow_add_transport (a b : Nat) (x : M) (v : D.T x) :
    (iter_add D.f.toFun a b x ▸ D.DfPow (a + b) x v :
      D.T (iter D.f.toFun b (iter D.f.toFun a x))) =
      D.DfPow b (iter D.f.toFun a x) (D.DfPow a x v) := by
  induction b with
  | zero => rfl
  | succ j ihj =>
    have hstep : ∀ (p q : M) (hpq : p = q) (u : D.T p),
        (congrArg D.f.toFun hpq ▸ D.Df p u : D.T (D.f.toFun q)) =
          D.Df q (hpq ▸ u) := by
      intro _ _ rfl _; rfl
    show (congrArg D.f.toFun (iter_add D.f.toFun a j x) ▸
        D.Df (iter D.f.toFun (a + j) x) (D.DfPow (a + j) x v)) =
      D.Df (iter D.f.toFun j (iter D.f.toFun a x))
        (D.DfPow j (iter D.f.toFun a x) (D.DfPow a x v))
    rw [hstep _ _ (iter_add D.f.toFun a j x), ihj]

/-- Chain rule: `Df^{a+b}_x(v) = Df^b_{f^a(x)}(Df^a_x(v))` (cast along `iter_add`). -/
theorem DfPow_add (a b : Nat) (x : M) (v : D.T x) :
    (D.ns (iter D.f.toFun (a + b) x)).norm (D.DfPow (a + b) x v) =
      (D.ns (iter D.f.toFun b (iter D.f.toFun a x))).norm
        (D.DfPow b (iter D.f.toFun a x) (D.DfPow a x v)) := by
  have hcast : ∀ (y z : M) (hyz : y = z) (u : D.T y) (w : D.T z),
      (hyz ▸ u) = w → (D.ns y).norm u = (D.ns z).norm w := by
    intro _ _ rfl _ _ rfl; rfl
  exact hcast _ _ (iter_add D.f.toFun a b x) _ _ (D.DfPow_add_transport a b x v)

/-- Exact order-theoretic characterization of `χ⁺(x, v) ≤ 0`:
`limsup_{n→∞} (1/n) log ‖Df^n_x(v)‖ ≤ 0` iff for every `ρ > 1`, eventually `‖Df^n_x(v)‖ ≤ ρ^n`. -/
def LyapunovLeZero (x : M) (v : D.T x) : Prop :=
  ∀ rho : R, F.lt F.one rho →
    ∃ N : Nat, ∀ n : Nat, n ≥ N →
      F.le ((D.ns (iter D.f.toFun n x)).norm (D.DfPow n x v)) (ArchOrderedField.pow rho n)

/-- Exact order-theoretic characterization of `χ⁺(x, v) ≥ 0`:
`limsup_{n→∞} (1/n) log ‖Df^n_x(v)‖ ≥ 0` iff for every `0 < ρ < 1`, infinitely often `‖Df^n_x(v)‖ ≥ ρ^n`. -/
def LyapunovGeZero (x : M) (v : D.T x) : Prop :=
  ∀ rho : R, F.lt F.zero rho → F.lt rho F.one →
    ∀ N : Nat, ∃ n : Nat, n ≥ N ∧
      F.le (ArchOrderedField.pow rho n) ((D.ns (iter D.f.toFun n x)).norm (D.DfPow n x v))

/-- Exact characterization of `χ⁺(x, v) = 0`: both `χ⁺(x, v) ≤ 0` and `χ⁺(x, v) ≥ 0`. -/
def LyapunovEqZero (x : M) (v : D.T x) : Prop :=
  D.LyapunovLeZero x v ∧ D.LyapunovGeZero x v

/-! ## Section 4: Exponential Growth / Decay Contradicts Zero Lyapunov Exponent -/

/-- If `‖Df^{N + m*k}_x(v)‖ ≥ c * 2^m` for all `m` (with `c > 0`, `k ≥ 1`),
then `¬(χ⁺(x, v) ≤ 0)` (in fact `χ⁺(x, v) ≥ (log 2)/k > 0`). -/
theorem not_lyapunov_le_zero_of_exp_growth (x : M) (v : D.T x)
    (N k : Nat) (hk : k ≥ 1) (c : R) (hc : F.lt F.zero c)
    (hgrowth : ∀ m : Nat,
      F.le (F.mul c (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m))
        ((D.ns (iter D.f.toFun (N + m * k) x)).norm (D.DfPow (N + m * k) x v))) :
    ¬ D.LyapunovLeZero x v := by
  intro hle
  -- Choose `t = 1 / (3k)` and `ρ = (1 - t)⁻¹ > 1`.
  let threeK : R := ArchOrderedField.ofNat (3 * k)
  have h3k_pos : F.lt F.zero threeK := ArchOrderedField.ofNat_pos (3 * k) (by omega)
  let t : R := F.inv threeK
  have ht_pos : F.lt F.zero t := ArchOrderedField.inv_pos h3k_pos
  have h3k_ge_3 : F.le (ArchOrderedField.ofNat 3) threeK := by
    have hdiff : 3 * k = 3 + (3 * k - 3) := by omega
    show F.le (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat (3 * k))
    rw [hdiff, ArchOrderedField.ofNat_add]
    have h := ArchOrderedField.add_le_add_left (ArchOrderedField.ofNat_nonneg (3 * k - 3) : F.le F.zero _)
      (ArchOrderedField.ofNat 3)
    rw [ArchOrderedField.add_zero] at h
    exact h
  have h3_gt_1 : F.lt F.one (ArchOrderedField.ofNat 3 : R) := by
    show F.lt F.one (F.add (F.add (F.add F.zero F.one) F.one) F.one)
    rw [F.zero_add]
    have h2 : F.lt F.one (F.add F.one F.one) := by
      have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) F.one
      rw [ArchOrderedField.add_zero] at h; exact h
    have h3 : F.lt (F.add F.one F.one) (F.add (F.add F.one F.one) F.one) := by
      have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) (F.add F.one F.one)
      rw [ArchOrderedField.add_zero] at h; exact h
    exact F.lt_trans h2 h3
  have ht_lt_one : F.lt t F.one := by
    have h1 := ArchOrderedField.mul_lt_mul_of_pos_right (F.lt_of_lt_of_le h3_gt_1 h3k_ge_3) ht_pos
    rw [F.one_mul, F.mul_inv_cancel threeK (ArchOrderedField.ne_of_gt h3k_pos)] at h1
    exact h1
  let s : R := ArchOrderedField.sub F.one t
  have hs_pos : F.lt F.zero s := ArchOrderedField.sub_pos_of_lt ht_lt_one
  have hs_lt_one : F.lt s F.one := by
    have h := F.add_lt_add_left (ArchOrderedField.sub_pos_of_lt (by
      have h0 := F.add_lt_add_left ht_pos F.zero
      rw [F.zero_add, F.zero_add] at h0; exact h0)) s
    -- simpler: `1 - t < 1` since `0 < t`:
    apply ArchOrderedField.lt_of_sub_pos
    have hsub : ArchOrderedField.sub F.one s = t := by
      show F.add F.one (F.neg (F.add F.one (F.neg t))) = t
      have hneg_add : F.neg (F.add F.one (F.neg t)) = F.add (F.neg F.one) t := by
        have h : F.add (F.add F.one (F.neg t)) (F.add (F.neg F.one) t) = F.zero := by
          rw [F.add_assoc, ← F.add_assoc (F.neg t), F.add_comm (F.neg t) (F.neg F.one),
            F.add_assoc (F.neg F.one), F.add_left_neg, ArchOrderedField.add_zero,
            ArchOrderedField.add_right_neg]
        have h2 := congrArg (F.add (F.neg (F.add F.one (F.neg t)))) h
        rw [← F.add_assoc, F.add_left_neg, F.zero_add, ArchOrderedField.add_zero] at h2
        exact h2.symm
      rw [hneg_add, ← F.add_assoc, ArchOrderedField.add_right_neg, F.zero_add]
    rw [hsub]; exact ht_pos
  -- By Bernoulli: `s^k ≥ 1 - k * t = 2/3`.
  have hkt : F.mul (ArchOrderedField.ofNat k) t = F.inv (ArchOrderedField.ofNat 3) := by
    have h3 : threeK = F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat k) := by
      show ArchOrderedField.ofNat (3 * k) = _
      have h3k : 3 * k = k + (k + k) := by omega
      rw [h3k, ArchOrderedField.ofNat_add, ArchOrderedField.ofNat_add]
      show F.add (ArchOrderedField.ofNat k) (F.add (ArchOrderedField.ofNat k) (ArchOrderedField.ofNat k)) =
        F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) (ArchOrderedField.ofNat k)
      rw [F.zero_add, ArchOrderedField.right_distrib, ArchOrderedField.right_distrib,
        F.one_mul, F.add_assoc]
    have h3pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) :=
      ArchOrderedField.ofNat_pos 3 (by omega)
    have hmul : F.mul (ArchOrderedField.ofNat 3) (F.mul (ArchOrderedField.ofNat k) t) = F.one := by
      rw [← F.mul_assoc, ← h3, F.mul_inv_cancel threeK (ArchOrderedField.ne_of_gt h3k_pos)]
    have h2 := congrArg (F.mul (F.inv (ArchOrderedField.ofNat 3))) hmul
    rw [← F.mul_assoc, ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h3pos),
      F.one_mul, ArchOrderedField.mul_one] at h2
    exact h2
  have htwo_thirds : ArchOrderedField.sub F.one (F.inv (ArchOrderedField.ofNat 3)) =
      F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)) := by
    have h3pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) :=
      ArchOrderedField.ofNat_pos 3 (by omega)
    have h3 : (ArchOrderedField.ofNat 3 : R) = F.add (ArchOrderedField.ofNat 2) F.one := rfl
    have h1 : F.add (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)))
        (F.inv (ArchOrderedField.ofNat 3)) = F.one := by
      have h := ArchOrderedField.right_distrib (ArchOrderedField.ofNat 2) F.one
        (F.inv (ArchOrderedField.ofNat 3))
      rw [F.one_mul] at h
      rw [← h, ← h3, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3pos)]
    have h2 := congrArg (fun z => F.add z (F.neg (F.inv (ArchOrderedField.ofNat 3)))) h1
    rw [F.add_assoc, ArchOrderedField.add_right_neg, ArchOrderedField.add_zero] at h2
    exact h2.symm
  have hsk_ge : F.le (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)))
      (ArchOrderedField.pow s k) := by
    have hb := ArchOrderedField.bernoulli_sub (ArchOrderedField.le_of_lt ht_pos)
      (ArchOrderedField.le_of_lt ht_lt_one) k
    rw [hkt, htwo_thirds] at hb
    exact hb
  -- Set `ρ = s⁻¹ > 1`. Then `ρ^k ≤ 3/2`, so `(2 / ρ^k) ≥ 4/3 > 1`.
  let rho : R := F.inv s
  have hrho_gt_one : F.lt F.one rho := by
    have h := ArchOrderedField.mul_lt_mul_of_pos_right hs_lt_one (ArchOrderedField.inv_pos hs_pos)
    rw [F.mul_inv_cancel s (ArchOrderedField.ne_of_gt hs_pos), F.one_mul] at h
    exact h
  have hrho_pos : F.lt F.zero rho := F.lt_trans ArchOrderedField.zero_lt_one hrho_gt_one
  have hrho_k_le : F.le (ArchOrderedField.pow rho k)
      (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2))) := by
    have h2pos : F.lt F.zero (ArchOrderedField.ofNat 2 : R) := ArchOrderedField.ofNat_pos 2 (by omega)
    have h3pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) := ArchOrderedField.ofNat_pos 3 (by omega)
    have hsk_pos : F.lt F.zero (ArchOrderedField.pow s k) := ArchOrderedField.pow_pos hs_pos k
    have h1 := ArchOrderedField.mul_le_mul_of_nonneg_right hsk_ge
      (ArchOrderedField.le_of_lt (ArchOrderedField.pow_pos hrho_pos k))
    rw [ArchOrderedField.inv_pow s (ArchOrderedField.ne_of_gt hs_pos) k] at h1
    have h2 := ArchOrderedField.mul_le_mul_of_nonneg_left h1
      (ArchOrderedField.le_of_lt (F.mul_pos h3pos (ArchOrderedField.inv_pos h2pos)))
    rw [ArchOrderedField.mul_one] at h2
    have hsimp : F.mul (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2)))
        (F.mul (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)))
          (ArchOrderedField.pow rho k)) = ArchOrderedField.pow rho k := by
      rw [← F.mul_assoc, ← F.mul_assoc]
      have hcancel : F.mul (F.mul (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2)))
          (ArchOrderedField.ofNat 2)) (F.inv (ArchOrderedField.ofNat 3)) = F.one := by
        rw [F.mul_assoc (ArchOrderedField.ofNat 3),
          ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h2pos),
          ArchOrderedField.mul_one,
          F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3pos)]
      rw [hcancel, F.one_mul]
    rw [hsimp] at h2
    exact h2
  -- Now apply `hle` to `ρ > 1`.
  obtain ⟨N1, hN1⟩ := hle rho hrho_gt_one
  -- We derive `(4/3)^m ≤ ρ^N / c` for all `m ≥ N1`, contradicting `exists_pow_gt`.
  let fourThirds : R := F.mul (ArchOrderedField.ofNat 4) (F.inv (ArchOrderedField.ofNat 3))
  have h3pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) := ArchOrderedField.ofNat_pos 3 (by omega)
  have h4gt3 : F.lt (ArchOrderedField.ofNat 3 : R) (ArchOrderedField.ofNat 4) := by
    show F.lt (ArchOrderedField.ofNat 3) (F.add (ArchOrderedField.ofNat 3) F.one)
    have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) (ArchOrderedField.ofNat 3)
    rw [ArchOrderedField.add_zero] at h; exact h
  have h43_gt_one : F.lt F.one fourThirds := by
    have h := ArchOrderedField.mul_lt_mul_of_pos_right h4gt3 (ArchOrderedField.inv_pos h3pos)
    rw [F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3pos)] at h
    exact h
  obtain ⟨m0, hm0⟩ := ArchOrderedField.exists_pow_gt h43_gt_one
    (F.mul (ArchOrderedField.pow rho N) (F.inv c))
  let m := Nat.max m0 N1
  have hm_ge_m0 : m0 ≤ m := Nat.le_max_left m0 N1
  have hm_ge_N1 : N + m * k ≥ N1 := by
    have h1 : m ≥ N1 := Nat.le_max_right m0 N1
    have h2 : m * k ≥ m * 1 := Nat.mul_le_mul_left m hk
    omega
  have hupper := hN1 (N + m * k) hm_ge_N1
  have hlower := hgrowth m
  have hcomb : F.le (F.mul c (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m))
      (ArchOrderedField.pow rho (N + m * k)) :=
    ArchOrderedField.le_trans hlower hupper
  rw [ArchOrderedField.pow_add, Nat.mul_comm m k, ArchOrderedField.pow_mul] at hcomb
  have h32_pos : F.lt F.zero (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2))) :=
    F.mul_pos h3pos (ArchOrderedField.inv_pos (ArchOrderedField.ofNat_pos 2 (by omega)))
  have hpow_le : F.le (ArchOrderedField.pow (ArchOrderedField.pow rho k) m)
      (ArchOrderedField.pow (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2))) m) :=
    ArchOrderedField.pow_le_pow_of_le
      (ArchOrderedField.le_of_lt (ArchOrderedField.pow_pos hrho_pos k)) hrho_k_le m
  have hcomb2 := ArchOrderedField.le_trans hcomb
    (ArchOrderedField.mul_le_mul_of_nonneg_left hpow_le
      (ArchOrderedField.le_of_lt (ArchOrderedField.pow_pos hrho_pos N)))
  -- Multiply both sides by `c⁻¹ * (2/3)^m`:
  let twoThirds : R := F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3))
  have h23_pos : F.lt F.zero twoThirds :=
    F.mul_pos (ArchOrderedField.ofNat_pos 2 (by omega)) (ArchOrderedField.inv_pos h3pos)
  have h32_23 : F.mul (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2)))
      twoThirds = F.one := by
    have h2pos : F.lt F.zero (ArchOrderedField.ofNat 2 : R) := ArchOrderedField.ofNat_pos 2 (by omega)
    show F.mul (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2)))
      (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3))) = F.one
    rw [← F.mul_assoc, F.mul_assoc (ArchOrderedField.ofNat 3),
      ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h2pos),
      ArchOrderedField.mul_one, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3pos)]
  have h2_23 : F.mul (ArchOrderedField.ofNat 2) twoThirds = fourThirds := by
    show F.mul (ArchOrderedField.ofNat 2) (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3))) =
      F.mul (ArchOrderedField.ofNat 4) (F.inv (ArchOrderedField.ofNat 3))
    rw [← F.mul_assoc]
    congr 1
    show F.mul (F.add (F.add F.zero F.one) F.one) (F.add (F.add F.zero F.one) F.one) =
      F.add (F.add (F.add (F.add F.zero F.one) F.one) F.one) F.one
    rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ← F.add_assoc]
  have hmul_c := ArchOrderedField.mul_le_mul_of_nonneg_right hcomb2
    (ArchOrderedField.le_of_lt (F.mul_pos (ArchOrderedField.inv_pos hc)
      (ArchOrderedField.pow_pos h23_pos m)))
  have hlhs : F.mul (F.mul c (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m))
      (F.mul (F.inv c) (ArchOrderedField.pow twoThirds m)) =
      ArchOrderedField.pow fourThirds m := by
    rw [← F.mul_assoc, F.mul_assoc c, F.mul_comm (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m) (F.inv c),
      ← F.mul_assoc c, F.mul_inv_cancel c (ArchOrderedField.ne_of_gt hc), F.one_mul,
      ← ArchOrderedField.mul_pow, h2_23]
  have hrhs : F.mul (F.mul (ArchOrderedField.pow rho N)
        (ArchOrderedField.pow (F.mul (ArchOrderedField.ofNat 3) (F.inv (ArchOrderedField.ofNat 2))) m))
      (F.mul (F.inv c) (ArchOrderedField.pow twoThirds m)) =
      F.mul (ArchOrderedField.pow rho N) (F.inv c) := by
    rw [← F.mul_assoc, F.mul_assoc (ArchOrderedField.pow rho N),
      F.mul_comm (ArchOrderedField.pow _ m) (F.inv c), ← F.mul_assoc (ArchOrderedField.pow rho N),
      F.mul_assoc (F.mul (ArchOrderedField.pow rho N) (F.inv c)),
      ← ArchOrderedField.mul_pow, h32_23]
    have hone : ArchOrderedField.pow (F.one : R) m = F.one := by
      induction m with
      | zero => rfl
      | succ j ih => simp only [ArchOrderedField.pow]; rw [ih, F.one_mul]
    rw [hone, ArchOrderedField.mul_one]
  rw [hlhs, hrhs] at hmul_c
  have hm_gt : F.lt (F.mul (ArchOrderedField.pow rho N) (F.inv c))
      (ArchOrderedField.pow fourThirds m) :=
    ArchOrderedField.lt_of_lt_of_le hm0
      (ArchOrderedField.pow_le_pow_of_ge_one (ArchOrderedField.le_of_lt h43_gt_one) hm_ge_m0)
  exact ArchOrderedField.not_lt_of_le hmul_c hm_gt

/-- If `‖Df^n_x(v)‖ ≤ L * (1/2)^((n - N) / k)` for all `n ≥ N` (with `L > 0`, `k ≥ 1`),
then `¬(χ⁺(x, v) ≥ 0)` (in fact `χ⁺(x, v) ≤ -(log 2)/k < 0`). -/
theorem not_lyapunov_ge_zero_of_exp_decay (x : M) (v : D.T x)
    (N k : Nat) (hk : k ≥ 1) (L : R) (_hL : F.lt F.zero L)
    (hdecay : ∀ n : Nat, n ≥ N →
      F.le ((D.ns (iter D.f.toFun n x)).norm (D.DfPow n x v))
        (F.mul L (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) ((n - N) / k)))) :
    ¬ D.LyapunovGeZero x v := by
  intro hge
  -- Choose `ρ = 1 - 1/(3k) ∈ (0, 1)`. By Bernoulli, `ρ^k ≥ 2/3`, so `2 * ρ^k ≥ 4/3 > 1`.
  let threeK : R := ArchOrderedField.ofNat (3 * k)
  have h3k_pos : F.lt F.zero threeK := ArchOrderedField.ofNat_pos (3 * k) (by omega)
  let t : R := F.inv threeK
  have ht_pos : F.lt F.zero t := ArchOrderedField.inv_pos h3k_pos
  have h3_pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) := ArchOrderedField.ofNat_pos 3 (by omega)
  have h2_pos : F.lt F.zero (ArchOrderedField.ofNat 2 : R) := ArchOrderedField.ofNat_pos 2 (by omega)
  have h3k_ge_3 : F.le (ArchOrderedField.ofNat 3) threeK := by
    have hdiff : 3 * k = 3 + (3 * k - 3) := by omega
    show F.le (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat (3 * k))
    rw [hdiff, ArchOrderedField.ofNat_add]
    have h := ArchOrderedField.add_le_add_left (ArchOrderedField.ofNat_nonneg (3 * k - 3) : F.le F.zero _)
      (ArchOrderedField.ofNat 3)
    rw [ArchOrderedField.add_zero] at h; exact h
  have h3_gt_1 : F.lt F.one (ArchOrderedField.ofNat 3 : R) := by
    show F.lt F.one (F.add (F.add (F.add F.zero F.one) F.one) F.one)
    rw [F.zero_add]
    have h2 : F.lt F.one (F.add F.one F.one) := by
      have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) F.one
      rw [ArchOrderedField.add_zero] at h; exact h
    have h3 : F.lt (F.add F.one F.one) (F.add (F.add F.one F.one) F.one) := by
      have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) (F.add F.one F.one)
      rw [ArchOrderedField.add_zero] at h; exact h
    exact F.lt_trans h2 h3
  have ht_lt_one : F.lt t F.one := by
    have h1 := ArchOrderedField.mul_lt_mul_of_pos_right (F.lt_of_lt_of_le h3_gt_1 h3k_ge_3) ht_pos
    rw [F.one_mul, F.mul_inv_cancel threeK (ArchOrderedField.ne_of_gt h3k_pos)] at h1
    exact h1
  let rho : R := ArchOrderedField.sub F.one t
  have hrho_pos : F.lt F.zero rho := ArchOrderedField.sub_pos_of_lt ht_lt_one
  have hrho_lt_one : F.lt rho F.one := by
    apply ArchOrderedField.lt_of_sub_pos
    have hsub : ArchOrderedField.sub F.one rho = t := by
      show F.add F.one (F.neg (F.add F.one (F.neg t))) = t
      have hneg_add : F.neg (F.add F.one (F.neg t)) = F.add (F.neg F.one) t := by
        have h : F.add (F.add F.one (F.neg t)) (F.add (F.neg F.one) t) = F.zero := by
          rw [F.add_assoc, ← F.add_assoc (F.neg t), F.add_comm (F.neg t) (F.neg F.one),
            F.add_assoc (F.neg F.one), F.add_left_neg, ArchOrderedField.add_zero,
            ArchOrderedField.add_right_neg]
        have h2 := congrArg (F.add (F.neg (F.add F.one (F.neg t)))) h
        rw [← F.add_assoc, F.add_left_neg, F.zero_add, ArchOrderedField.add_zero] at h2
        exact h2.symm
      rw [hneg_add, ← F.add_assoc, ArchOrderedField.add_right_neg, F.zero_add]
    rw [hsub]; exact ht_pos
  have hkt : F.mul (ArchOrderedField.ofNat k) t = F.inv (ArchOrderedField.ofNat 3) := by
    have h3 : threeK = F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat k) := by
      show ArchOrderedField.ofNat (3 * k) = _
      have h3k : 3 * k = k + (k + k) := by omega
      rw [h3k, ArchOrderedField.ofNat_add, ArchOrderedField.ofNat_add]
      show F.add (ArchOrderedField.ofNat k) (F.add (ArchOrderedField.ofNat k) (ArchOrderedField.ofNat k)) =
        F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) (ArchOrderedField.ofNat k)
      rw [F.zero_add, ArchOrderedField.right_distrib, ArchOrderedField.right_distrib,
        F.one_mul, F.add_assoc]
    have hmul : F.mul (ArchOrderedField.ofNat 3) (F.mul (ArchOrderedField.ofNat k) t) = F.one := by
      rw [← F.mul_assoc, ← h3, F.mul_inv_cancel threeK (ArchOrderedField.ne_of_gt h3k_pos)]
    have h2 := congrArg (F.mul (F.inv (ArchOrderedField.ofNat 3))) hmul
    rw [← F.mul_assoc, ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h3_pos),
      F.one_mul, ArchOrderedField.mul_one] at h2
    exact h2
  have htwo_thirds : ArchOrderedField.sub F.one (F.inv (ArchOrderedField.ofNat 3)) =
      F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)) := by
    have h3 : (ArchOrderedField.ofNat 3 : R) = F.add (ArchOrderedField.ofNat 2) F.one := rfl
    have h1 : F.add (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)))
        (F.inv (ArchOrderedField.ofNat 3)) = F.one := by
      have h := ArchOrderedField.right_distrib (ArchOrderedField.ofNat 2) F.one
        (F.inv (ArchOrderedField.ofNat 3))
      rw [F.one_mul] at h
      rw [← h, ← h3, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3_pos)]
    have h2 := congrArg (fun z => F.add z (F.neg (F.inv (ArchOrderedField.ofNat 3)))) h1
    rw [F.add_assoc, ArchOrderedField.add_right_neg, ArchOrderedField.add_zero] at h2
    exact h2.symm
  have hrhok_ge : F.le (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3)))
      (ArchOrderedField.pow rho k) := by
    have hb := ArchOrderedField.bernoulli_sub (ArchOrderedField.le_of_lt ht_pos)
      (ArchOrderedField.le_of_lt ht_lt_one) k
    rw [hkt, htwo_thirds] at hb; exact hb
  let fourThirds : R := F.mul (ArchOrderedField.ofNat 4) (F.inv (ArchOrderedField.ofNat 3))
  have h4gt3 : F.lt (ArchOrderedField.ofNat 3 : R) (ArchOrderedField.ofNat 4) := by
    show F.lt (ArchOrderedField.ofNat 3) (F.add (ArchOrderedField.ofNat 3) F.one)
    have h := F.add_lt_add_left (ArchOrderedField.zero_lt_one (R := R)) (ArchOrderedField.ofNat 3)
    rw [ArchOrderedField.add_zero] at h; exact h
  have h43_gt_one : F.lt F.one fourThirds := by
    have h := ArchOrderedField.mul_lt_mul_of_pos_right h4gt3 (ArchOrderedField.inv_pos h3_pos)
    rw [F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h3_pos)] at h; exact h
  have hrhoNk_pos : F.lt F.zero (ArchOrderedField.pow rho (N + k)) :=
    ArchOrderedField.pow_pos hrho_pos (N + k)
  obtain ⟨m0, hm0⟩ := ArchOrderedField.exists_pow_gt h43_gt_one
    (F.mul L (F.inv (ArchOrderedField.pow rho (N + k))))
  obtain ⟨n, hn_ge, hn_bound⟩ := hge rho hrho_pos hrho_lt_one (N + m0 * k)
  have hn_ge_N : n ≥ N := by omega
  let m := (n - N) / k
  have hm_ge_m0 : m0 ≤ m := by
    have h1 : m0 * k ≤ n - N := by omega
    exact (Nat.le_div_iff_mul_le hk).mpr h1
  have hn_le : n ≤ N + k + m * k := by
    have hmod : n - N = k * m + (n - N) % k := (Nat.div_add_mod (n - N) k).symm
    have hrem : (n - N) % k < k := Nat.mod_lt (n - N) hk
    have hcomm : k * m = m * k := Nat.mul_comm k m
    omega
  have hrho_n_ge : F.le (ArchOrderedField.pow rho (N + k + m * k)) (ArchOrderedField.pow rho n) :=
    ArchOrderedField.pow_le_pow_of_le_one (ArchOrderedField.le_of_lt hrho_pos)
      (ArchOrderedField.le_of_lt hrho_lt_one) hn_le
  have hcomb : F.le (ArchOrderedField.pow rho (N + k + m * k))
      (F.mul L (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) m)) :=
    ArchOrderedField.le_trans hrho_n_ge (ArchOrderedField.le_trans hn_bound (hdecay n hn_ge_N))
  rw [ArchOrderedField.pow_add, Nat.mul_comm m k, ArchOrderedField.pow_mul] at hcomb
  -- Multiply by `2^m * (ρ^{N+k})⁻¹`:
  have hmul := ArchOrderedField.mul_le_mul_of_nonneg_right hcomb
    (ArchOrderedField.le_of_lt (F.mul_pos
      (ArchOrderedField.pow_pos h2_pos m) (ArchOrderedField.inv_pos hrhoNk_pos)))
  have hrhs : F.mul (F.mul L (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) m))
      (F.mul (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m)
        (F.inv (ArchOrderedField.pow rho (N + k)))) =
      F.mul L (F.inv (ArchOrderedField.pow rho (N + k))) := by
    rw [← F.mul_assoc, F.mul_assoc L,
      F.mul_comm (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) m),
      ArchOrderedField.inv_pow _ (ArchOrderedField.ne_of_gt h2_pos) m,
      ArchOrderedField.mul_one]
  have hlhs : F.mul (F.mul (ArchOrderedField.pow rho (N + k))
        (ArchOrderedField.pow (ArchOrderedField.pow rho k) m))
      (F.mul (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m)
        (F.inv (ArchOrderedField.pow rho (N + k)))) =
      ArchOrderedField.pow (F.mul (ArchOrderedField.ofNat 2) (ArchOrderedField.pow rho k)) m := by
    rw [F.mul_comm (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m),
      ← F.mul_assoc, F.mul_assoc (ArchOrderedField.pow rho (N + k)),
      F.mul_comm (ArchOrderedField.pow (ArchOrderedField.pow rho k) m),
      ← F.mul_assoc (ArchOrderedField.pow rho (N + k)),
      F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt hrhoNk_pos), F.one_mul,
      F.mul_comm, ← ArchOrderedField.mul_pow]
  rw [hlhs, hrhs] at hmul
  have h43_le_2rhok : F.le fourThirds (F.mul (ArchOrderedField.ofNat 2) (ArchOrderedField.pow rho k)) := by
    have h := ArchOrderedField.mul_le_mul_of_nonneg_left hrhok_ge (ArchOrderedField.le_of_lt h2_pos)
    have h22 : F.mul (ArchOrderedField.ofNat 2)
        (F.mul (ArchOrderedField.ofNat 2) (F.inv (ArchOrderedField.ofNat 3))) = fourThirds := by
      rw [← F.mul_assoc]
      congr 1
      show F.mul (F.add (F.add F.zero F.one) F.one) (F.add (F.add F.zero F.one) F.one) =
        F.add (F.add (F.add (F.add F.zero F.one) F.one) F.one) F.one
      rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ← F.add_assoc]
    rw [h22] at h; exact h
  have hpow43 : F.le (ArchOrderedField.pow fourThirds m)
      (ArchOrderedField.pow (F.mul (ArchOrderedField.ofNat 2) (ArchOrderedField.pow rho k)) m) :=
    ArchOrderedField.pow_le_pow_of_le
      (ArchOrderedField.le_of_lt (F.lt_trans ArchOrderedField.zero_lt_one h43_gt_one))
      h43_le_2rhok m
  have hfinal := ArchOrderedField.le_trans hpow43 hmul
  have hm_gt : F.lt (F.mul L (F.inv (ArchOrderedField.pow rho (N + k))))
      (ArchOrderedField.pow fourThirds m) :=
    ArchOrderedField.lt_of_lt_of_le hm0
      (ArchOrderedField.pow_le_pow_of_ge_one (ArchOrderedField.le_of_lt h43_gt_one) hm_ge_m0)
  exact ArchOrderedField.not_lt_of_le hfinal hm_gt

/-! ## Section 5: Disproof of Conjecture 8.6 — Unstable Subbundle Case (`dim E^u ≥ 1`) -/

/-- A uniformly partially hyperbolic attractor `Λ` with nontrivial unstable subbundle `E^u`:
over `Λ`, `T_y M = E^{cs}(y) ⊕ E^u(y)` is a `Df`-invariant dominated splitting with
uniform expansion on `E^u` and `dim E^u ≥ 1`, and the associated quadratic form
`Q_y(v) = ‖v^u‖² - ‖v^{cs}‖²` extends continuously to `TM` (as guaranteed by Tietze
extension on a compact manifold). -/
structure UnstablePartiallyHyperbolic {R M : Type} [F : ArchOrderedField R]
    (D : SmoothDiffeo R M) (Λ : M → Prop) where
  Ecs : ∀ x, D.T x → Prop
  Eu : ∀ x, D.T x → Prop
  piCs : ∀ x, D.T x → D.T x
  piU : ∀ x, D.T x → D.T x
  -- Splitting on `Λ`
  split_eq : ∀ y, Λ y → ∀ v, v = (D.ns y).add (piCs y v) (piU y v)
  piCs_mem : ∀ y, Λ y → ∀ v, Ecs y (piCs y v)
  piU_mem : ∀ y, Λ y → ∀ v, Eu y (piU y v)
  piU_on_Eu : ∀ y, Λ y → ∀ u, Eu y u → piU y u = u
  piCs_on_Eu : ∀ y, Λ y → ∀ u, Eu y u → piCs y u = (D.ns y).zero
  -- `Df`-invariance on `Λ`
  Λ_inv : ∀ y, Λ y → Λ (D.f.toFun y)
  Ecs_inv : ∀ y, Λ y → ∀ w, Ecs y w → Ecs (D.f.toFun y) (D.Df y w)
  Eu_inv : ∀ y, Λ y → ∀ u, Eu y u → Eu (D.f.toFun y) (D.Df y u)
  piCs_comm : ∀ y, Λ y → ∀ v, piCs (D.f.toFun y) (D.Df y v) = D.Df y (piCs y v)
  piU_comm : ∀ y, Λ y → ∀ v, piU (D.f.toFun y) (D.Df y v) = D.Df y (piU y v)
  -- `dim E^u ≥ 1` on `Λ`
  Eu_nontrivial : ∀ y, Λ y → ∃ u : D.Sphere y, Eu y u.val
  -- Uniform expansion on `E^u`: `‖Df^n_y(u)‖ ≥ C⁻¹ λ⁻ⁿ ‖u‖`, i.e., `C λⁿ ‖Df^n_y(u)‖ ≥ ‖u‖`
  C : R
  lam : R
  hC : F.lt F.zero C
  hlam0 : F.lt F.zero lam
  hlam1 : F.lt lam F.one
  unif_expand : ∀ y, Λ y → ∀ n : Nat, n ≥ 1 → ∀ u, Eu y u →
    F.le ((D.ns y).norm u)
      (F.mul (F.mul C (ArchOrderedField.pow lam n))
        ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y u)))
  -- Domination of `E^u` over `E^{cs}`: `‖Df^n w‖ · ‖u‖ ≤ C' θⁿ ‖Df^n u‖ · ‖w‖`
  C' : R
  theta : R
  hC' : F.lt F.zero C'
  htheta0 : F.lt F.zero theta
  htheta1 : F.lt theta F.one
  domination : ∀ y, Λ y → ∀ n : Nat, n ≥ 1 → ∀ w u, Ecs y w → Eu y u →
    F.le (F.mul ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y w)) ((D.ns y).norm u))
      (F.mul (F.mul (F.mul C' (ArchOrderedField.pow theta n))
        ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y u))) ((D.ns y).norm w))
  -- Continuous quadratic form `Q : TM → R` extending `‖v^u‖² - ‖v^{cs}‖²` on `Λ`
  Q : ∀ x, D.T x → R
  Q_smul : ∀ x {c : R}, F.le F.zero c → ∀ v,
    Q x ((D.ns x).smul c v) = F.mul (F.mul c c) (Q x v)
  Q_on_Λ : ∀ y, Λ y → ∀ v,
    Q y v = ArchOrderedField.sub
      (F.mul ((D.ns y).norm (piU y v)) ((D.ns y).norm (piU y v)))
      (F.mul ((D.ns y).norm (piCs y v)) ((D.ns y).norm (piCs y v)))
  -- Continuity of `Q`, `Q ∘ Df^k`, and `‖·‖ ∘ Df^k` on the unit sphere bundle `S(TM)`
  isOpen_Q_pos : D.topS.IsOpen (fun p => F.lt F.zero (Q p.1 p.2.val))
  isOpen_Q_neg : D.topS.IsOpen (fun p => F.lt (Q p.1 p.2.val) F.zero)
  isOpen_Q_DfPow_pos : ∀ k : Nat,
    D.topS.IsOpen (fun p => F.lt F.zero (Q (iter D.f.toFun k p.1) (D.DfPow k p.1 p.2.val)))
  isOpen_norm_DfPow_gt : ∀ (k : Nat) (b : R),
    D.topS.IsOpen (fun p => F.lt b ((D.ns (iter D.f.toFun k p.1)).norm (D.DfPow k p.1 p.2.val)))

theorem UnstablePartiallyHyperbolic.Λ_iter {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : UnstablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) : Λ (iter D.f.toFun n y) := by
  induction n with
  | zero => exact hy
  | succ k ih => exact H.Λ_inv _ ih

theorem UnstablePartiallyHyperbolic.piCs_comm_pow {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : UnstablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) (v : D.T y) :
    H.piCs (iter D.f.toFun n y) (D.DfPow n y v) = D.DfPow n y (H.piCs y v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show H.piCs (D.f.toFun (iter D.f.toFun k y)) (D.Df (iter D.f.toFun k y) (D.DfPow k y v)) =
      D.Df (iter D.f.toFun k y) (D.DfPow k y (H.piCs y v))
    rw [H.piCs_comm _ (H.Λ_iter k hy), ih]

theorem UnstablePartiallyHyperbolic.piU_comm_pow {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : UnstablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) (v : D.T y) :
    H.piU (iter D.f.toFun n y) (D.DfPow n y v) = D.DfPow n y (H.piU y v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show H.piU (D.f.toFun (iter D.f.toFun k y)) (D.Df (iter D.f.toFun k y) (D.DfPow k y v)) =
      D.Df (iter D.f.toFun k y) (D.DfPow k y (H.piU y v))
    rw [H.piU_comm _ (H.Λ_iter k hy), ih]

/-- **Main Theorem 1 (Disproof of Conjecture 8.6, Unstable Bundle Case):**
For EVERY `C¹` diffeomorphism `f : M → M` of a compact Riemannian manifold `M`,
EVERY nonempty trapping region `U`, and EVERY uniformly partially hyperbolic
attractor `Λ = ⋂_{n ≥ 0} f^n(U)` with `dim E^u ≥ 1`, **every** point `x ∈ U`
possesses a nonzero tangent vector `v ∈ T_x M` whose upper Lyapunov exponent
is strictly positive (`¬(χ⁺(x, v) = 0)`).

In particular, condition (2) of Conjecture 8.6 (`χ⁺(x, v) = 0` for all `v ∈ T_x M`
at Leb-a.e. `x ∈ U`) is impossible: it fails at EVERY point `x ∈ U`. -/
theorem disproof_conjecture_8_6_unstable {R M : Type} [F : ArchOrderedField R]
    (D : SmoothDiffeo R M) (tr : TrappingRegion D.f)
    (H : UnstablePartiallyHyperbolic D (Attractor tr)) :
    ∀ x : M, tr.U x → ∃ v : D.T x, v ≠ (D.ns x).zero ∧ ¬ D.LyapunovEqZero x v := by
  -- Step 1: Choose `k ≥ 1` such that `C * λ^k ≤ 1/8` and `C' * θ^k ≤ 1/4`.
  have h8pos : F.lt F.zero (ArchOrderedField.ofNat 8 : R) := ArchOrderedField.ofNat_pos 8 (by omega)
  have h4pos : F.lt F.zero (ArchOrderedField.ofNat 4 : R) := ArchOrderedField.ofNat_pos 4 (by omega)
  have h2pos : F.lt F.zero (ArchOrderedField.ofNat 2 : R) := ArchOrderedField.ofNat_pos 2 (by omega)
  obtain ⟨k1, hk1_ge, hk1⟩ := ArchOrderedField.exists_pow_le H.hlam0 H.hlam1
    (F.mul_pos (ArchOrderedField.inv_pos h8pos) (ArchOrderedField.inv_pos H.hC))
  obtain ⟨k2, hk2_ge, hk2⟩ := ArchOrderedField.exists_pow_le H.htheta0 H.htheta1
    (F.mul_pos (ArchOrderedField.inv_pos h4pos) (ArchOrderedField.inv_pos H.hC'))
  let k := Nat.max k1 k2
  have hk_ge_1 : k ≥ 1 := Nat.le_trans hk1_ge (Nat.le_max_left k1 k2)
  have hClam : F.le (F.mul H.C (ArchOrderedField.pow H.lam k)) (F.inv (ArchOrderedField.ofNat 8)) := by
    have hp := ArchOrderedField.pow_le_pow_of_le_one (ArchOrderedField.le_of_lt H.hlam0)
      (ArchOrderedField.le_of_lt H.hlam1) (Nat.le_max_left k1 k2)
    have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_trans hp hk1)
      (ArchOrderedField.le_of_lt H.hC)
    rw [F.mul_comm (F.inv (ArchOrderedField.ofNat 8)), ← F.mul_assoc,
      F.mul_inv_cancel H.C (ArchOrderedField.ne_of_gt H.hC), F.one_mul] at h1
    exact h1
  have hC'theta : F.le (F.mul H.C' (ArchOrderedField.pow H.theta k)) (F.inv (ArchOrderedField.ofNat 4)) := by
    have hp := ArchOrderedField.pow_le_pow_of_le_one (ArchOrderedField.le_of_lt H.htheta0)
      (ArchOrderedField.le_of_lt H.htheta1) (Nat.le_max_right k1 k2)
    have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_trans hp hk2)
      (ArchOrderedField.le_of_lt H.hC')
    rw [F.mul_comm (F.inv (ArchOrderedField.ofNat 4)), ← F.mul_assoc,
      F.mul_inv_cancel H.C' (ArchOrderedField.ne_of_gt H.hC'), F.one_mul] at h1
    exact h1
  -- Step 2: Algebraic cone-field expansion on `Λ` for `Df^k`.
  have hcone_on_Λ : ∀ y, Attractor tr y → ∀ v : D.Sphere y,
      F.le F.zero (H.Q y v.val) →
      F.lt F.zero (H.Q (iter D.f.toFun k y) (D.DfPow k y v.val)) ∧
      F.lt (ArchOrderedField.ofNat 2)
        ((D.ns (iter D.f.toFun k y)).norm (D.DfPow k y v.val)) := by
    intro y hy v hQv
    let vu := H.piU y v.val
    let vcs := H.piCs y v.val
    let nu := (D.ns y).norm vu
    let ncs := (D.ns y).norm vcs
    have hnu0 : F.le F.zero nu := (D.ns y).norm_nonneg vu
    have hncs0 : F.le F.zero ncs := (D.ns y).norm_nonneg vcs
    rw [H.Q_on_Λ y hy v.val] at hQv
    have hsq : F.le (F.mul ncs ncs) (F.mul nu nu) := ArchOrderedField.le_of_sub_nonneg hQv
    have hncs_le_nu : F.le ncs nu := (ArchOrderedField.sq_le_sq_iff hncs0 hnu0).mp hsq
    -- `1 = ‖v‖ ≤ ‖v^{cs}‖ + ‖v^u‖ ≤ 2 ‖v^u‖`
    have h1_le_2nu : F.le F.one (F.mul (ArchOrderedField.ofNat 2) nu) := by
      have htri := (D.ns y).norm_add_le vcs vu
      rw [← H.split_eq y hy v.val, v.property] at htri
      have hadd := ArchOrderedField.add_le_add_right hncs_le_nu nu
      have h2eq : F.add nu nu = F.mul (ArchOrderedField.ofNat 2) nu := by
        show F.add nu nu = F.mul (F.add (F.add F.zero F.one) F.one) nu
        rw [F.zero_add, ArchOrderedField.right_distrib, F.one_mul]
      rw [h2eq] at hadd
      exact ArchOrderedField.le_trans htri hadd
    have hnu_pos : F.lt F.zero nu := by
      have h := ArchOrderedField.lt_of_lt_of_le ArchOrderedField.zero_lt_one h1_le_2nu
      rcases (F.le_iff_lt_or_eq F.zero nu).mp hnu0 with hp | heq
      · exact hp
      · rw [← heq, ArchOrderedField.mul_zero] at h
        exact False.elim (F.lt_irrefl F.zero h)
    -- `‖Df^k(v^u)‖ ≥ 8 ‖v^u‖ ≥ 4`
    let dfu := (D.ns (iter D.f.toFun k y)).norm (D.DfPow k y vu)
    let dfcs := (D.ns (iter D.f.toFun k y)).norm (D.DfPow k y vcs)
    have hdfu0 : F.le F.zero dfu := (D.ns _).norm_nonneg _
    have hdfcs0 : F.le F.zero dfcs := (D.ns _).norm_nonneg _
    have h8nu_le_dfu : F.le (F.mul (ArchOrderedField.ofNat 8) nu) dfu := by
      have hexp := H.unif_expand y hy k hk_ge_1 vu (H.piU_mem y hy v.val)
      have h1 := ArchOrderedField.le_trans hexp (ArchOrderedField.mul_le_mul_of_nonneg_right hClam hdfu0)
      have h2 := ArchOrderedField.mul_le_mul_of_nonneg_left h1 (ArchOrderedField.le_of_lt h8pos)
      rw [← F.mul_assoc, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h8pos), F.one_mul] at h2
      exact h2
    have h4_le_dfu : F.le (ArchOrderedField.ofNat 4) dfu := by
      have h4_le_8nu : F.le (ArchOrderedField.ofNat 4) (F.mul (ArchOrderedField.ofNat 8) nu) := by
        have h := ArchOrderedField.mul_le_mul_of_nonneg_left h1_le_2nu (ArchOrderedField.le_of_lt h4pos)
        rw [ArchOrderedField.mul_one, ← F.mul_assoc] at h
        have h42 : F.mul (ArchOrderedField.ofNat 4) (ArchOrderedField.ofNat 2 : R) =
            ArchOrderedField.ofNat 8 := by
          show F.mul (ArchOrderedField.ofNat 4) (F.add (F.add F.zero F.one) F.one) =
            ArchOrderedField.ofNat (4 + 4)
          rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ArchOrderedField.ofNat_add]
        rw [h42] at h; exact h
      exact ArchOrderedField.le_trans h4_le_8nu h8nu_le_dfu
    have hdfu_pos : F.lt F.zero dfu := ArchOrderedField.lt_of_lt_of_le h4pos h4_le_dfu
    -- Domination: `4 * ‖Df^k(v^{cs})‖ ≤ ‖Df^k(v^u)‖`
    have h4dfcs_le_dfu : F.le (F.mul (ArchOrderedField.ofNat 4) dfcs) dfu := by
      have hdom := H.domination y hy k hk_ge_1 vcs vu (H.piCs_mem y hy v.val) (H.piU_mem y hy v.val)
      have h1 := ArchOrderedField.le_trans hdom
        (ArchOrderedField.mul_le_mul_of_nonneg_right
          (ArchOrderedField.mul_le_mul_of_nonneg_right hC'theta hdfu0) hncs0)
      have h2 := ArchOrderedField.le_trans h1
        (ArchOrderedField.mul_le_mul_of_nonneg_left hncs_le_nu
          (ArchOrderedField.mul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos h4pos)) hdfu0))
      have h3 := ArchOrderedField.le_of_mul_le_mul_right h2 hnu_pos
      have h4 := ArchOrderedField.mul_le_mul_of_nonneg_left h3 (ArchOrderedField.le_of_lt h4pos)
      rw [← F.mul_assoc, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h4pos), F.one_mul] at h4
      exact h4
    -- `dfcs < dfu` (in fact `dfcs ≤ dfu / 4`)
    have hdfcs_lt_dfu : F.lt dfcs dfu := by
      have hlt : F.lt dfu (F.mul (ArchOrderedField.ofNat 4) dfu) := by
        have h4gt1 : F.lt F.one (ArchOrderedField.ofNat 4 : R) := by
          show F.lt F.one (F.add (ArchOrderedField.ofNat 3) F.one)
          have h3pos : F.lt F.zero (ArchOrderedField.ofNat 3 : R) := ArchOrderedField.ofNat_pos 3 (by omega)
          have h := ArchOrderedField.add_lt_add_right h3pos F.one
          rw [F.zero_add] at h; exact h
        have h := ArchOrderedField.mul_lt_mul_of_pos_right h4gt1 hdfu_pos
        rw [F.one_mul] at h; exact h
      have h1 : F.le (F.mul (ArchOrderedField.ofNat 4) dfcs) (F.mul (ArchOrderedField.ofNat 4) dfu) := by
        exact ArchOrderedField.le_trans h4dfcs_le_dfu (ArchOrderedField.le_of_lt hlt)
      -- Directly: `dfcs ≤ (1/4) dfu < dfu`:
      have hstep : F.lt (F.mul (ArchOrderedField.ofNat 4) dfcs)
          (F.mul (ArchOrderedField.ofNat 4) dfu) :=
        ArchOrderedField.lt_of_le_of_lt h4dfcs_le_dfu hlt
      have h2 := ArchOrderedField.mul_lt_mul_of_pos_left hstep (ArchOrderedField.inv_pos h4pos)
      rw [← F.mul_assoc, ← F.mul_assoc,
        ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h4pos),
        F.one_mul, F.one_mul] at h2
      exact h2
    -- Conclude (a) `Q(Df^k v) > 0`:
    have hQ_pos : F.lt F.zero (H.Q (iter D.f.toFun k y) (D.DfPow k y v.val)) := by
      rw [H.Q_on_Λ _ (H.Λ_iter k hy) _, H.piU_comm_pow k hy, H.piCs_comm_pow k hy]
      apply ArchOrderedField.sub_pos_of_lt
      have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_of_lt hdfcs_lt_dfu) hdfcs0
      have h2 := ArchOrderedField.mul_lt_mul_of_pos_right hdfcs_lt_dfu hdfu_pos
      exact ArchOrderedField.lt_of_le_of_lt h1 h2
    -- Conclude (b) `‖Df^k v‖ > 2`:
    have hnorm_gt_2 : F.lt (ArchOrderedField.ofNat 2)
        ((D.ns (iter D.f.toFun k y)).norm (D.DfPow k y v.val)) := by
      have hsplit : D.DfPow k y v.val =
          (D.ns (iter D.f.toFun k y)).add (D.DfPow k y vu) (D.DfPow k y vcs) := by
        have h := congrArg (D.DfPow k y) (H.split_eq y hy v.val)
        rw [D.DfPow_add_vec, (D.ns _).add_comm] at h
        exact h
      rw [hsplit]
      have hrev := (D.ns (iter D.f.toFun k y)).norm_sub_le (D.DfPow k y vu) (D.DfPow k y vcs)
      -- Show `2 < dfu - dfcs`, i.e., `2 + dfcs < dfu`:
      have h2_lt_sub : F.lt (ArchOrderedField.ofNat 2) (ArchOrderedField.sub dfu dfcs) := by
        apply ArchOrderedField.lt_of_sub_pos
        -- `dfu - dfcs - 2 > 0` follows from `4 * (dfu - dfcs - 2) = 3 * dfu + (dfu - 4 * dfcs) - 8 ≥ 3 * 4 + 0 - 8 = 4 > 0`!
        have h4dfu : F.le (F.mul (ArchOrderedField.ofNat 4) (ArchOrderedField.ofNat 2))
            (F.mul (ArchOrderedField.ofNat 3) dfu) := by
          have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left h4_le_dfu
            (ArchOrderedField.le_of_lt (ArchOrderedField.ofNat_pos 3 (by omega)))
          have h8lt12 : F.le (F.mul (ArchOrderedField.ofNat 4) (ArchOrderedField.ofNat 2 : R))
              (F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat 4)) := by
            have h42 : F.mul (ArchOrderedField.ofNat 4) (ArchOrderedField.ofNat 2 : R) =
                ArchOrderedField.ofNat 8 := by
              show F.mul (ArchOrderedField.ofNat 4) (F.add (F.add F.zero F.one) F.one) =
                ArchOrderedField.ofNat (4 + 4)
              rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ArchOrderedField.ofNat_add]
            have h34 : F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat 4 : R) =
                ArchOrderedField.ofNat 12 := by
              show F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) (ArchOrderedField.ofNat 4) =
                ArchOrderedField.ofNat (4 + 4 + 4)
              rw [F.zero_add, ArchOrderedField.right_distrib, ArchOrderedField.right_distrib,
                F.one_mul, ArchOrderedField.ofNat_add, ArchOrderedField.ofNat_add]
            rw [h42, h34]
            have h12 : 12 = 8 + 4 := rfl
            rw [h12, ArchOrderedField.ofNat_add]
            have h := ArchOrderedField.add_le_add_left (ArchOrderedField.le_of_lt h4pos)
              (ArchOrderedField.ofNat 8)
            rw [ArchOrderedField.add_zero] at h; exact h
          exact ArchOrderedField.le_trans h8lt12 h1
        -- Even simpler: `4 * (2 + dfcs) = 8 + 4 * dfcs ≤ 8 + dfu < 3 * dfu + dfu = 4 * dfu`!
        have h8_lt_3dfu : F.lt (ArchOrderedField.ofNat 8) (F.mul (ArchOrderedField.ofNat 3) dfu) := by
          have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left h4_le_dfu
            (ArchOrderedField.le_of_lt (ArchOrderedField.ofNat_pos 3 (by omega)))
          have h34 : F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat 4 : R) =
              ArchOrderedField.ofNat 12 := by
            show F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) (ArchOrderedField.ofNat 4) =
              ArchOrderedField.ofNat (4 + 4 + 4)
            rw [F.zero_add, ArchOrderedField.right_distrib, ArchOrderedField.right_distrib,
              F.one_mul, ArchOrderedField.ofNat_add, ArchOrderedField.ofNat_add]
          rw [h34] at h1
          have h8lt12 : F.lt (ArchOrderedField.ofNat 8 : R) (ArchOrderedField.ofNat 12) := by
            have h12 : 12 = 8 + 4 := rfl
            rw [h12, ArchOrderedField.ofNat_add]
            have h := F.add_lt_add_left h4pos (ArchOrderedField.ofNat 8)
            rw [ArchOrderedField.add_zero] at h; exact h
          exact ArchOrderedField.lt_of_lt_of_le h8lt12 h1
        have hsum : F.lt (F.add (ArchOrderedField.ofNat 8) (F.mul (ArchOrderedField.ofNat 4) dfcs))
            (F.add (F.mul (ArchOrderedField.ofNat 3) dfu) dfu) :=
          ArchOrderedField.lt_of_le_of_lt
            (ArchOrderedField.add_le_add_left h4dfcs_le_dfu (ArchOrderedField.ofNat 8))
            (ArchOrderedField.add_lt_add_right h8_lt_3dfu dfu)
        have hl : F.add (ArchOrderedField.ofNat 8) (F.mul (ArchOrderedField.ofNat 4) dfcs) =
            F.mul (ArchOrderedField.ofNat 4) (F.add (ArchOrderedField.ofNat 2) dfcs) := by
          rw [F.left_distrib]
          congr 1
          show ArchOrderedField.ofNat (4 + 4) =
            F.mul (ArchOrderedField.ofNat 4) (F.add (F.add F.zero F.one) F.one)
          rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ArchOrderedField.ofNat_add]
        have hr : F.add (F.mul (ArchOrderedField.ofNat 3) dfu) dfu =
            F.mul (ArchOrderedField.ofNat 4) dfu := by
          show F.add (F.mul (ArchOrderedField.ofNat 3) dfu) dfu =
            F.mul (F.add (ArchOrderedField.ofNat 3) F.one) dfu
          rw [ArchOrderedField.right_distrib, F.one_mul]
        rw [hl, hr] at hsum
        have hcancel := ArchOrderedField.mul_lt_mul_of_pos_left hsum (ArchOrderedField.inv_pos h4pos)
        rw [← F.mul_assoc, ← F.mul_assoc,
          ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h4pos),
          F.one_mul, F.one_mul] at hcancel
        have hfin := ArchOrderedField.add_lt_add_right hcancel (F.neg dfcs)
        rw [F.add_assoc, ArchOrderedField.add_right_neg, ArchOrderedField.add_zero] at hfin
        exact ArchOrderedField.sub_pos_of_lt hfin
      exact ArchOrderedField.lt_of_lt_of_le h2_lt_sub hrev
    exact ⟨hQ_pos, hnorm_gt_2⟩
  -- Step 3: Build open neighborhood `V = V1 ∩ V2` of `Λ` via `proj_open` and `proj_closed`.
  let V1 : M → Prop := fun x => ∃ v : D.Sphere x, F.lt F.zero (H.Q x v.val)
  have hV1_open : D.topM.IsOpen V1 := D.proj_open _ H.isOpen_Q_pos
  have hΛ_V1 : ∀ y, Attractor tr y → V1 y := by
    intro y hy
    obtain ⟨u, hu⟩ := H.Eu_nontrivial y hy
    refine ⟨u, ?_⟩
    rw [H.Q_on_Λ y hy u.val, H.piU_on_Eu y hy u.val hu, H.piCs_on_Eu y hy u.val hu,
      u.property, ((D.ns y).norm_eq_zero (D.ns y).zero).mpr rfl, F.one_mul, ArchOrderedField.mul_zero]
    have hsub : ArchOrderedField.sub (F.one : R) F.zero = F.one := by
      rw [ArchOrderedField.sub]
      have hneg0 : F.neg (F.zero : R) = F.zero := by
        have h := ArchOrderedField.add_right_neg (F.zero : R)
        rw [F.zero_add] at h; exact h
      rw [hneg0, ArchOrderedField.add_zero]
    rw [hsub]
    exact ArchOrderedField.zero_lt_one
  let W2 : D.SphereBundle → Prop := fun p =>
    F.lt (H.Q p.1 p.2.val) F.zero ∨
    (F.lt F.zero (H.Q (iter D.f.toFun k p.1) (D.DfPow k p.1 p.2.val)) ∧
     F.lt (ArchOrderedField.ofNat 2)
       ((D.ns (iter D.f.toFun k p.1)).norm (D.DfPow k p.1 p.2.val)))
  have hW2_open : D.topS.IsOpen W2 :=
    isOpen_union D.topS H.isOpen_Q_neg
      (D.topS.isOpen_inter (H.isOpen_Q_DfPow_pos k) (H.isOpen_norm_DfPow_gt k (ArchOrderedField.ofNat 2)))
  let V2 : M → Prop := fun x => ¬ ∃ v : D.Sphere x, ¬ W2 ⟨x, v⟩
  have hV2_open : D.topM.IsOpen V2 := by
    have hK_closed : IsClosed D.topS (fun p => ¬ W2 p) := by
      show D.topS.IsOpen (fun p => ¬ ¬ W2 p)
      have heq : (fun p => ¬ ¬ W2 p) = W2 := by
        funext p; exact propext Classical.not_not
      rw [heq]; exact hW2_open
    exact D.proj_closed (fun p => ¬ W2 p) hK_closed
  have hΛ_V2 : ∀ y, Attractor tr y → V2 y := by
    intro y hy ⟨v, hv⟩
    apply hv
    rcases F.lt_trichotomy (H.Q y v.val) F.zero with hneg | hzero | hpos
    · exact Or.inl hneg
    · exact Or.inr (hcone_on_Λ y hy v (by rw [hzero]; exact ArchOrderedField.le_refl F.zero))
    · exact Or.inr (hcone_on_Λ y hy v (ArchOrderedField.le_of_lt hpos))
  let V : M → Prop := fun x => V1 x ∧ V2 x
  have hV_open : D.topM.IsOpen V := D.topM.isOpen_inter hV1_open hV2_open
  have hΛ_V : ∀ y, Attractor tr y → V y := fun y hy => ⟨hΛ_V1 y hy, hΛ_V2 y hy⟩
  -- Cone invariance + norm doubling for ALL nonzero vectors on `V` (by homogeneity).
  have hV_step : ∀ x, V x → ∀ w : D.T x, w ≠ (D.ns x).zero → F.le F.zero (H.Q x w) →
      F.le F.zero (H.Q (iter D.f.toFun k x) (D.DfPow k x w)) ∧
      F.le (F.mul (ArchOrderedField.ofNat 2) ((D.ns x).norm w))
        ((D.ns (iter D.f.toFun k x)).norm (D.DfPow k x w)) := by
    intro x hx w hw hQw
    let nw := (D.ns x).norm w
    have hnw_pos : F.lt F.zero nw := (D.ns x).norm_pos_of_ne_zero hw
    let u_val : D.T x := (D.ns x).smul (F.inv nw) w
    have hu_norm : (D.ns x).norm u_val = F.one := by
      rw [(D.ns x).norm_smul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos)),
        ArchOrderedField.inv_mul_cancel nw (ArchOrderedField.ne_of_gt hnw_pos)]
    let u : D.Sphere x := ⟨u_val, hu_norm⟩
    have hQu : F.le F.zero (H.Q x u.val) := by
      rw [H.Q_smul x (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))]
      exact ArchOrderedField.mul_nonneg
        (ArchOrderedField.mul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))
          (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))) hQw
    have huW2 : W2 ⟨x, u⟩ := by
      apply Classical.byContradiction
      intro hnot
      exact hx.2 ⟨u, hnot⟩
    have hu_res : F.lt F.zero (H.Q (iter D.f.toFun k x) (D.DfPow k x u.val)) ∧
        F.lt (ArchOrderedField.ofNat 2)
          ((D.ns (iter D.f.toFun k x)).norm (D.DfPow k x u.val)) := by
      rcases huW2 with hneg | hgood
      · exact False.elim (ArchOrderedField.not_lt_of_le hQu hneg)
      · exact hgood
    -- Rescale back by `nw > 0`:
    have hw_eq : D.DfPow k x u.val =
        (D.ns (iter D.f.toFun k x)).smul (F.inv nw) (D.DfPow k x w) :=
      D.DfPow_smul k x (F.inv nw) w
    rw [hw_eq] at hu_res
    constructor
    · rw [H.Q_smul _ (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))] at hu_res
      have hmul := ArchOrderedField.mul_lt_mul_of_pos_left hu_res.1 (F.mul_pos hnw_pos hnw_pos)
      rw [ArchOrderedField.mul_zero, ← F.mul_assoc] at hmul
      have hcancel : F.mul (F.mul nw nw) (F.mul (F.inv nw) (F.inv nw)) = F.one := by
        rw [← F.mul_assoc, F.mul_assoc nw nw, F.mul_inv_cancel nw (ArchOrderedField.ne_of_gt hnw_pos),
          ArchOrderedField.mul_one, F.mul_inv_cancel nw (ArchOrderedField.ne_of_gt hnw_pos)]
      rw [hcancel, F.one_mul] at hmul
      exact ArchOrderedField.le_of_lt hmul
    · rw [(D.ns _).norm_smul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))] at hu_res
      have hmul := ArchOrderedField.mul_lt_mul_of_pos_right hu_res.2 hnw_pos
      rw [F.mul_comm (F.inv nw), F.mul_assoc,
        ArchOrderedField.inv_mul_cancel nw (ArchOrderedField.ne_of_gt hnw_pos),
        ArchOrderedField.mul_one] at hmul
      exact ArchOrderedField.le_of_lt hmul
  -- Step 4: Trapping region enters `V` uniformly at some time `N`.
  obtain ⟨N, hN⟩ := trapping_enters_neighborhood D.compactM tr hV_open hΛ_V
  -- Step 5: For ANY `x ∈ U`, pull back a cone vector at `f^N(x)` and iterate `Df^k`.
  intro x hx
  have hVN : V (iter D.f.toFun N x) := hN N (Nat.le_refl N) x hx
  obtain ⟨w0, hw0_pos⟩ := hVN.1
  let v : D.T x := D.DfPowInv N x w0.val
  have hv_ne : v ≠ (D.ns x).zero := by
    intro hv0
    have h1 : D.DfPow N x v = (D.ns (iter D.f.toFun N x)).zero := by
      rw [hv0, D.DfPow_zero_vec]
    rw [D.DfPow_right_inv] at h1
    have h2 : (D.ns (iter D.f.toFun N x)).norm w0.val = F.zero :=
      ((D.ns _).norm_eq_zero w0.val).mpr h1
    rw [w0.property] at h2
    exact F.zero_ne_one h2.symm
  refine ⟨v, hv_ne, ?_⟩
  intro hEq
  have hgrowth : ∀ m : Nat,
      F.le F.zero (H.Q (iter D.f.toFun (N + m * k) x) (D.DfPow (N + m * k) x v)) ∧
      F.le (ArchOrderedField.pow (ArchOrderedField.ofNat 2) m)
        ((D.ns (iter D.f.toFun (N + m * k) x)).norm (D.DfPow (N + m * k) x v)) := by
    intro m
    induction m with
    | zero =>
      have h0 : N + 0 * k = N := by omega
      simp only [ArchOrderedField.pow]
      rw [h0, D.DfPow_right_inv, w0.property]
      exact ⟨ArchOrderedField.le_of_lt hw0_pos, ArchOrderedField.le_refl F.one⟩
    | succ j ih =>
      have hVm : V (iter D.f.toFun (N + j * k) x) := hN (N + j * k) (by omega) x hx
      have hne : D.DfPow (N + j * k) x v ≠ (D.ns (iter D.f.toFun (N + j * k) x)).zero :=
        D.DfPow_ne_zero (N + j * k) x hv_ne
      have hstep := hV_step (iter D.f.toFun (N + j * k) x) hVm _ hne ih.1
      have hidx : N + (j + 1) * k = (N + j * k) + k := by
        rw [Nat.succ_mul, Nat.add_assoc]
      have htrans : ∀ (a b : Nat),
          F.le F.zero (H.Q (iter D.f.toFun b (iter D.f.toFun a x))
            (D.DfPow b (iter D.f.toFun a x) (D.DfPow a x v))) →
          F.le F.zero (H.Q (iter D.f.toFun (a + b) x) (D.DfPow (a + b) x v)) := by
        intro a b
        have hQtr : ∀ (p q : M) (hpq : p = q) (u : D.T p) (w : D.T q),
            (hpq ▸ u) = w → H.Q p u = H.Q q w := by
          intro _ _ rfl _ _ rfl; rfl
        rw [hQtr _ _ (iter_add D.f.toFun a b x) _ _ (D.DfPow_add_transport a b x v)]
        exact id
      constructor
      · rw [hidx]; exact htrans (N + j * k) k hstep.1
      · rw [hidx, D.DfPow_add]
        have hmul := ArchOrderedField.mul_le_mul_of_nonneg_left ih.2 (ArchOrderedField.le_of_lt h2pos)
        rw [F.mul_comm (ArchOrderedField.ofNat 2)] at hmul
        exact ArchOrderedField.le_trans hmul hstep.2
  exact D.not_lyapunov_le_zero_of_exp_growth x v N k hk_ge_1 F.one ArchOrderedField.zero_lt_one
    (fun m => by rw [F.one_mul]; exact (hgrowth m).2) hEq.1

/-! ## Section 6: Dual Disproof — Stable Subbundle Case (`dim E^s ≥ 1`) -/

/-- A uniformly partially hyperbolic attractor `Λ` with nontrivial stable subbundle `E^s`:
over `Λ`, `T_y M = E^s(y) ⊕ E^{cu}(y)` is a `Df`-invariant dominated splitting with
uniform contraction on `E^s` and `dim E^s ≥ 1`, and the quadratic form
`Q^s_y(v) = ‖v^s‖² - ‖v^{cu}‖²` extends continuously to `TM`. -/
structure StablePartiallyHyperbolic {R M : Type} [F : ArchOrderedField R]
    (D : SmoothDiffeo R M) (Λ : M → Prop) where
  Es : ∀ x, D.T x → Prop
  Ecu : ∀ x, D.T x → Prop
  piS : ∀ x, D.T x → D.T x
  piCu : ∀ x, D.T x → D.T x
  split_eq : ∀ y, Λ y → ∀ v, v = (D.ns y).add (piS y v) (piCu y v)
  piS_mem : ∀ y, Λ y → ∀ v, Es y (piS y v)
  piCu_mem : ∀ y, Λ y → ∀ v, Ecu y (piCu y v)
  piS_on_Es : ∀ y, Λ y → ∀ u, Es y u → piS y u = u
  piCu_on_Es : ∀ y, Λ y → ∀ u, Es y u → piCu y u = (D.ns y).zero
  Λ_inv : ∀ y, Λ y → Λ (D.f.toFun y)
  piS_comm : ∀ y, Λ y → ∀ v, piS (D.f.toFun y) (D.Df y v) = D.Df y (piS y v)
  piCu_comm : ∀ y, Λ y → ∀ v, piCu (D.f.toFun y) (D.Df y v) = D.Df y (piCu y v)
  Es_nontrivial : ∀ y, Λ y → ∃ u : D.Sphere y, Es y u.val
  -- Uniform contraction on `E^s`: `‖Df^n_y(u)‖ ≤ C λⁿ ‖u‖`
  C : R
  lam : R
  hC : F.lt F.zero C
  hlam0 : F.lt F.zero lam
  hlam1 : F.lt lam F.one
  unif_contract : ∀ y, Λ y → ∀ n : Nat, n ≥ 1 → ∀ u, Es y u →
    F.le ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y u))
      (F.mul (F.mul C (ArchOrderedField.pow lam n)) ((D.ns y).norm u))
  -- Domination of `E^{cu}` over `E^s`: `‖Df^n u‖ · ‖w‖ ≤ C' θⁿ ‖Df^n w‖ · ‖u‖`
  C' : R
  theta : R
  hC' : F.lt F.zero C'
  htheta0 : F.lt F.zero theta
  htheta1 : F.lt theta F.one
  domination : ∀ y, Λ y → ∀ n : Nat, n ≥ 1 → ∀ u w, Es y u → Ecu y w →
    F.le (F.mul ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y u)) ((D.ns y).norm w))
      (F.mul (F.mul (F.mul C' (ArchOrderedField.pow theta n))
        ((D.ns (iter D.f.toFun n y)).norm (D.DfPow n y w))) ((D.ns y).norm u))
  -- Continuous quadratic form `Qs : TM → R` extending `‖v^s‖² - ‖v^{cu}‖²` on `Λ`
  Qs : ∀ x, D.T x → R
  Qs_smul : ∀ x {c : R}, F.le F.zero c → ∀ v,
    Qs x ((D.ns x).smul c v) = F.mul (F.mul c c) (Qs x v)
  Qs_on_Λ : ∀ y, Λ y → ∀ v,
    Qs y v = ArchOrderedField.sub
      (F.mul ((D.ns y).norm (piS y v)) ((D.ns y).norm (piS y v)))
      (F.mul ((D.ns y).norm (piCu y v)) ((D.ns y).norm (piCu y v)))
  isOpen_Qs_pos : D.topS.IsOpen (fun p => F.lt F.zero (Qs p.1 p.2.val))
  isOpen_Qs_DfPow_neg : ∀ k : Nat,
    D.topS.IsOpen (fun p => F.lt (Qs (iter D.f.toFun k p.1) (D.DfPow k p.1 p.2.val)) F.zero)
  isOpen_norm_DfPow_lt : ∀ (k : Nat) (b : R),
    D.topS.IsOpen (fun p => F.lt ((D.ns (iter D.f.toFun k p.1)).norm (D.DfPow k p.1 p.2.val)) b)
  -- Compactness of each unit-sphere fiber `S_x = {v ∈ T_x M : ‖v‖ = 1}` with subspace topology
  topFiber : ∀ x, TopSpace (D.Sphere x)
  compactFiber : ∀ x, IsCompact (topFiber x) (fun _ => True)
  closed_cone_pullback : ∀ (x : M) (m : Nat),
    IsClosed (topFiber x) (fun w => F.le F.zero (Qs (iter D.f.toFun m x) (D.DfPow m x w.val)))
  -- Uniform `C¹` bound on `M`: `∃ L > 0, ∀ z v, ‖Df_z(v)‖ ≤ L ‖v‖`
  L_step : R
  hL_step : F.lt F.one L_step
  Df_bound : ∀ z v, F.le ((D.ns (D.f.toFun z)).norm (D.Df z v)) (F.mul L_step ((D.ns z).norm v))

theorem StablePartiallyHyperbolic.Λ_iter {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : StablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) : Λ (iter D.f.toFun n y) := by
  induction n with
  | zero => exact hy
  | succ k ih => exact H.Λ_inv _ ih

theorem StablePartiallyHyperbolic.piS_comm_pow {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : StablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) (v : D.T y) :
    H.piS (iter D.f.toFun n y) (D.DfPow n y v) = D.DfPow n y (H.piS y v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show H.piS (D.f.toFun (iter D.f.toFun k y)) (D.Df (iter D.f.toFun k y) (D.DfPow k y v)) =
      D.Df (iter D.f.toFun k y) (D.DfPow k y (H.piS y v))
    rw [H.piS_comm _ (H.Λ_iter k hy), ih]

theorem StablePartiallyHyperbolic.piCu_comm_pow {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : StablePartiallyHyperbolic D Λ)
    (n : Nat) {y : M} (hy : Λ y) (v : D.T y) :
    H.piCu (iter D.f.toFun n y) (D.DfPow n y v) = D.DfPow n y (H.piCu y v) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show H.piCu (D.f.toFun (iter D.f.toFun k y)) (D.Df (iter D.f.toFun k y) (D.DfPow k y v)) =
      D.Df (iter D.f.toFun k y) (D.DfPow k y (H.piCu y v))
    rw [H.piCu_comm _ (H.Λ_iter k hy), ih]

theorem StablePartiallyHyperbolic.DfPow_bound {R M : Type} [F : ArchOrderedField R]
    {D : SmoothDiffeo R M} {Λ : M → Prop} (H : StablePartiallyHyperbolic D Λ)
    (r : Nat) (z : M) (v : D.T z) :
    F.le ((D.ns (iter D.f.toFun r z)).norm (D.DfPow r z v))
      (F.mul (ArchOrderedField.pow H.L_step r) ((D.ns z).norm v)) := by
  induction r with
  | zero =>
    simp only [ArchOrderedField.pow, F.one_mul]
    exact ArchOrderedField.le_refl _
  | succ j ih =>
    have hstep := H.Df_bound (iter D.f.toFun j z) (D.DfPow j z v)
    have hL0 : F.le F.zero H.L_step :=
      ArchOrderedField.le_of_lt (F.lt_trans ArchOrderedField.zero_lt_one H.hL_step)
    have h1 := ArchOrderedField.le_trans hstep (ArchOrderedField.mul_le_mul_of_nonneg_left ih hL0)
    rw [← F.mul_assoc, F.mul_comm H.L_step (ArchOrderedField.pow H.L_step j)] at h1
    exact h1

/-- **Main Theorem 2 (Disproof of Conjecture 8.6, Stable Bundle Case):**
Even if `dim E^u = 0` and only `dim E^s ≥ 1`, **every** point `x ∈ U` possesses
a nonzero tangent vector `v ∈ T_x M` whose upper Lyapunov exponent is strictly
negative (`¬(χ⁺(x, v) = 0)`). -/
theorem disproof_conjecture_8_6_stable {R M : Type} [F : ArchOrderedField R]
    (D : SmoothDiffeo R M) (tr : TrappingRegion D.f)
    (H : StablePartiallyHyperbolic D (Attractor tr)) :
    ∀ x : M, tr.U x → ∃ v : D.T x, v ≠ (D.ns x).zero ∧ ¬ D.LyapunovEqZero x v := by
  have h8pos : F.lt F.zero (ArchOrderedField.ofNat 8 : R) := ArchOrderedField.ofNat_pos 8 (by omega)
  have h4pos : F.lt F.zero (ArchOrderedField.ofNat 4 : R) := ArchOrderedField.ofNat_pos 4 (by omega)
  have h2pos : F.lt F.zero (ArchOrderedField.ofNat 2 : R) := ArchOrderedField.ofNat_pos 2 (by omega)
  obtain ⟨k1, hk1_ge, hk1⟩ := ArchOrderedField.exists_pow_le H.hlam0 H.hlam1
    (F.mul_pos (ArchOrderedField.inv_pos h8pos) (ArchOrderedField.inv_pos H.hC))
  obtain ⟨k2, hk2_ge, hk2⟩ := ArchOrderedField.exists_pow_le H.htheta0 H.htheta1
    (F.mul_pos (ArchOrderedField.inv_pos h4pos) (ArchOrderedField.inv_pos H.hC'))
  let k := Nat.max k1 k2
  have hk_ge_1 : k ≥ 1 := Nat.le_trans hk1_ge (Nat.le_max_left k1 k2)
  have hClam : F.le (F.mul H.C (ArchOrderedField.pow H.lam k)) (F.inv (ArchOrderedField.ofNat 8)) := by
    have hp := ArchOrderedField.pow_le_pow_of_le_one (ArchOrderedField.le_of_lt H.hlam0)
      (ArchOrderedField.le_of_lt H.hlam1) (Nat.le_max_left k1 k2)
    have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_trans hp hk1)
      (ArchOrderedField.le_of_lt H.hC)
    rw [F.mul_comm (F.inv (ArchOrderedField.ofNat 8)), ← F.mul_assoc,
      F.mul_inv_cancel H.C (ArchOrderedField.ne_of_gt H.hC), F.one_mul] at h1
    exact h1
  have hC'theta : F.le (F.mul H.C' (ArchOrderedField.pow H.theta k)) (F.inv (ArchOrderedField.ofNat 4)) := by
    have hp := ArchOrderedField.pow_le_pow_of_le_one (ArchOrderedField.le_of_lt H.htheta0)
      (ArchOrderedField.le_of_lt H.htheta1) (Nat.le_max_right k1 k2)
    have h1 := ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_trans hp hk2)
      (ArchOrderedField.le_of_lt H.hC')
    rw [F.mul_comm (F.inv (ArchOrderedField.ofNat 4)), ← F.mul_assoc,
      F.mul_inv_cancel H.C' (ArchOrderedField.ne_of_gt H.hC'), F.one_mul] at h1
    exact h1
  -- Algebraic backward cone invariance and contraction on `Λ`:
  have hcone_on_Λ : ∀ y, Attractor tr y → ∀ v : D.Sphere y,
      F.le F.zero (H.Qs (iter D.f.toFun k y) (D.DfPow k y v.val)) →
      F.lt F.zero (H.Qs y v.val) ∧
      F.lt ((D.ns (iter D.f.toFun k y)).norm (D.DfPow k y v.val))
        (F.inv (ArchOrderedField.ofNat 2)) := by
    intro y hy v hQfk
    let vs := H.piS y v.val
    let vcu := H.piCu y v.val
    let ns_v := (D.ns y).norm vs
    let ncu_v := (D.ns y).norm vcu
    have hns0 : F.le F.zero ns_v := (D.ns y).norm_nonneg vs
    have hncu0 : F.le F.zero ncu_v := (D.ns y).norm_nonneg vcu
    let dfs := (D.ns (iter D.f.toFun k y)).norm (D.DfPow k y vs)
    let dfcu := (D.ns (iter D.f.toFun k y)).norm (D.DfPow k y vcu)
    have hdfs0 : F.le F.zero dfs := (D.ns _).norm_nonneg _
    have hdfcu0 : F.le F.zero dfcu := (D.ns _).norm_nonneg _
    rw [H.Qs_on_Λ _ (H.Λ_iter k hy) _, H.piS_comm_pow k hy, H.piCu_comm_pow k hy] at hQfk
    have hdfcu_le_dfs : F.le dfcu dfs :=
      (ArchOrderedField.sq_le_sq_iff hdfcu0 hdfs0).mp (ArchOrderedField.le_of_sub_nonneg hQfk)
    have hdfs_pos : F.lt F.zero dfs := by
      rcases (F.le_iff_lt_or_eq F.zero dfs).mp hdfs0 with hp | heq
      · exact hp
      · have hdfcu_eq : dfcu = F.zero := by
          have h1 : F.le dfcu F.zero := by rw [heq]; exact hdfcu_le_dfs
          rcases (F.le_iff_lt_or_eq dfcu F.zero).mp h1 with hlt | heq2
          · exact False.elim (ArchOrderedField.not_lt_of_le hdfcu0 hlt)
          · exact heq2
        have hv_ne : v.val ≠ (D.ns y).zero := by
          intro h0
          have hn := ((D.ns y).norm_eq_zero v.val).mpr h0
          rw [v.property] at hn; exact F.zero_ne_one hn.symm
        have hdf_ne := D.DfPow_ne_zero k y hv_ne
        have hsum_zero : D.DfPow k y v.val = (D.ns (iter D.f.toFun k y)).zero := by
          have h1 := congrArg (D.DfPow k y) (H.split_eq y hy v.val)
          rw [D.DfPow_add_vec] at h1
          have hs0 : D.DfPow k y vs = (D.ns _).zero := ((D.ns _).norm_eq_zero _).mp heq.symm
          have hcu0 : D.DfPow k y vcu = (D.ns _).zero := ((D.ns _).norm_eq_zero _).mp hdfcu_eq
          rw [hs0, hcu0, (D.ns _).zero_add] at h1
          exact h1
        exact False.elim (hdf_ne hsum_zero)
    -- Domination gives `4 * ncu_v ≤ ns_v`:
    have h4ncu_le_ns : F.le (F.mul (ArchOrderedField.ofNat 4) ncu_v) ns_v := by
      have hdom := H.domination y hy k hk_ge_1 vs vcu (H.piS_mem y hy v.val) (H.piCu_mem y hy v.val)
      have h1 := ArchOrderedField.le_trans hdom
        (ArchOrderedField.mul_le_mul_of_nonneg_right
          (ArchOrderedField.mul_le_mul_of_nonneg_right hC'theta hdfcu0) hns0)
      have h2 := ArchOrderedField.le_trans h1
        (ArchOrderedField.mul_le_mul_of_nonneg_right
          (ArchOrderedField.mul_le_mul_of_nonneg_left hdfcu_le_dfs
            (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos h4pos))) hns0)
      have h3 : F.le (F.mul ncu_v dfs)
          (F.mul (F.mul (F.inv (ArchOrderedField.ofNat 4)) ns_v) dfs) := by
        rw [F.mul_comm ncu_v dfs, F.mul_comm (F.mul _ ns_v) dfs, ← F.mul_assoc,
          F.mul_comm dfs (F.inv _), F.mul_assoc (F.inv _)]
        rw [F.mul_assoc (F.inv _)] at h2
        exact h2
      have h4 := ArchOrderedField.le_of_mul_le_mul_right h3 hdfs_pos
      have h5 := ArchOrderedField.mul_le_mul_of_nonneg_left h4 (ArchOrderedField.le_of_lt h4pos)
      rw [← F.mul_assoc, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h4pos), F.one_mul] at h5
      exact h5
    have hns_pos : F.lt F.zero ns_v := by
      have htri := (D.ns y).norm_add_le vs vcu
      rw [← H.split_eq y hy v.val, v.property] at htri
      have h4tri := ArchOrderedField.mul_le_mul_of_nonneg_left htri (ArchOrderedField.le_of_lt h4pos)
      rw [ArchOrderedField.mul_one, F.left_distrib] at h4tri
      have h5ns := ArchOrderedField.le_trans h4tri
        (ArchOrderedField.add_le_add_left h4ncu_le_ns (F.mul (ArchOrderedField.ofNat 4) ns_v))
      have h4pos_lt := ArchOrderedField.lt_of_lt_of_le h4pos h5ns
      rcases (F.le_iff_lt_or_eq F.zero ns_v).mp hns0 with hp | heq
      · exact hp
      · rw [← heq, ArchOrderedField.mul_zero, F.zero_add] at h4pos_lt
        exact False.elim (F.lt_irrefl F.zero h4pos_lt)
    -- `ncu_v < ns_v` hence `Qs y v > 0`:
    have hncu_lt_ns : F.lt ncu_v ns_v := by
      have h4gt1 : F.lt F.one (ArchOrderedField.ofNat 4 : R) := by
        show F.lt F.one (F.add (ArchOrderedField.ofNat 3) F.one)
        have h := ArchOrderedField.add_lt_add_right (ArchOrderedField.ofNat_pos 3 (by omega) : F.lt F.zero _) F.one
        rw [F.zero_add] at h; exact h
      have hlt := ArchOrderedField.mul_lt_mul_of_pos_right h4gt1 hns_pos
      rw [F.one_mul] at hlt
      have hstep := ArchOrderedField.lt_of_le_of_lt h4ncu_le_ns hlt
      have h2 := ArchOrderedField.mul_lt_mul_of_pos_left hstep (ArchOrderedField.inv_pos h4pos)
      rw [← F.mul_assoc, ← F.mul_assoc,
        ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h4pos),
        F.one_mul, F.one_mul] at h2
      exact h2
    have hQs_pos : F.lt F.zero (H.Qs y v.val) := by
      rw [H.Qs_on_Λ y hy v.val]
      apply ArchOrderedField.sub_pos_of_lt
      exact ArchOrderedField.lt_of_le_of_lt
        (ArchOrderedField.mul_le_mul_of_nonneg_left (ArchOrderedField.le_of_lt hncu_lt_ns) hncu0)
        (ArchOrderedField.mul_lt_mul_of_pos_right hncu_lt_ns hns_pos)
    -- `3 * ns_v ≤ 4` (since `ns_v - ncu_v ≤ ‖v‖ = 1` and `4 * ncu_v ≤ ns_v`):
    have h3ns_le_4 : F.le (F.mul (ArchOrderedField.ofNat 3) ns_v) (ArchOrderedField.ofNat 4) := by
      have hrev := (D.ns y).norm_sub_le vs vcu
      rw [← H.split_eq y hy v.val, v.property] at hrev
      have h4rev := ArchOrderedField.mul_le_mul_of_nonneg_left hrev (ArchOrderedField.le_of_lt h4pos)
      rw [ArchOrderedField.mul_one, ArchOrderedField.sub, F.left_distrib, ArchOrderedField.mul_neg] at h4rev
      have hadd := ArchOrderedField.add_le_add_right h4rev (F.mul (ArchOrderedField.ofNat 4) ncu_v)
      rw [F.add_assoc, F.add_left_neg, ArchOrderedField.add_zero] at hadd
      have hstep := ArchOrderedField.le_trans hadd
        (ArchOrderedField.add_le_add_left h4ncu_le_ns (ArchOrderedField.ofNat 4))
      -- `4 * ns_v ≤ 4 + ns_v`, subtract `ns_v`:
      have hsub := ArchOrderedField.add_le_add_right hstep (F.neg ns_v)
      rw [F.add_assoc (ArchOrderedField.ofNat 4), ArchOrderedField.add_right_neg,
        ArchOrderedField.add_zero] at hsub
      have h3eq : F.add (F.mul (ArchOrderedField.ofNat 4) ns_v) (F.neg ns_v) =
          F.mul (ArchOrderedField.ofNat 3) ns_v := by
        show F.add (F.mul (F.add (ArchOrderedField.ofNat 3) F.one) ns_v) (F.neg ns_v) = _
        rw [ArchOrderedField.right_distrib, F.one_mul, F.add_assoc,
          ArchOrderedField.add_right_neg, ArchOrderedField.add_zero]
      rw [h3eq] at hsub
      exact hsub
    -- `‖Df^k v‖ ≤ 2 * dfs ≤ (1/4) * ns_v ≤ 1/3 < 1/2`:
    have hnorm_lt : F.lt ((D.ns (iter D.f.toFun k y)).norm (D.DfPow k y v.val))
        (F.inv (ArchOrderedField.ofNat 2)) := by
      have hsplit : D.DfPow k y v.val =
          (D.ns (iter D.f.toFun k y)).add (D.DfPow k y vs) (D.DfPow k y vcu) := by
        have h := congrArg (D.DfPow k y) (H.split_eq y hy v.val)
        rw [D.DfPow_add_vec] at h; exact h
      rw [hsplit]
      have htri := (D.ns _).norm_add_le (D.DfPow k y vs) (D.DfPow k y vcu)
      have h2dfs : F.le (F.add dfs dfcu) (F.mul (ArchOrderedField.ofNat 2) dfs) := by
        have h := ArchOrderedField.add_le_add_left hdfcu_le_dfs dfs
        have h2eq : F.add dfs dfs = F.mul (ArchOrderedField.ofNat 2) dfs := by
          show F.add dfs dfs = F.mul (F.add (F.add F.zero F.one) F.one) dfs
          rw [F.zero_add, ArchOrderedField.right_distrib, F.one_mul]
        rw [h2eq] at h; exact h
      have hcon := H.unif_contract y hy k hk_ge_1 vs (H.piS_mem y hy v.val)
      have h8dfs : F.le (F.mul (ArchOrderedField.ofNat 8) dfs) ns_v := by
        have h1 := ArchOrderedField.le_trans hcon (ArchOrderedField.mul_le_mul_of_nonneg_right hClam hns0)
        have h2 := ArchOrderedField.mul_le_mul_of_nonneg_left h1 (ArchOrderedField.le_of_lt h8pos)
        rw [← F.mul_assoc, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h8pos), F.one_mul] at h2
        exact h2
      -- `12 * (2 * dfs) = 3 * (8 * dfs) ≤ 3 * ns_v ≤ 4 < 6 = 12 * (1/2)`:
      have h12 : F.le (F.mul (ArchOrderedField.ofNat 3) (F.mul (ArchOrderedField.ofNat 8) dfs))
          (ArchOrderedField.ofNat 4) :=
        ArchOrderedField.le_trans
          (ArchOrderedField.mul_le_mul_of_nonneg_left h8dfs
            (ArchOrderedField.le_of_lt (ArchOrderedField.ofNat_pos 3 (by omega))))
          h3ns_le_4
      have h4lt6 : F.lt (ArchOrderedField.ofNat 4 : R) (ArchOrderedField.ofNat 6) := by
        have h6 : 6 = 4 + 2 := rfl
        rw [h6, ArchOrderedField.ofNat_add]
        have h := F.add_lt_add_left h2pos (ArchOrderedField.ofNat 4)
        rw [ArchOrderedField.add_zero] at h; exact h
      have hstrict := ArchOrderedField.lt_of_le_of_lt h12 h4lt6
      -- Rewrite `3 * (8 * dfs) = 12 * (2 * dfs)` and `6 = 12 * (1/2)`:
      have h12pos : F.lt F.zero (ArchOrderedField.ofNat 12 : R) := ArchOrderedField.ofNat_pos 12 (by omega)
      have hl : F.mul (ArchOrderedField.ofNat 3) (F.mul (ArchOrderedField.ofNat 8) dfs) =
          F.mul (ArchOrderedField.ofNat 12) (F.mul (ArchOrderedField.ofNat 2) dfs) := by
        rw [← F.mul_assoc, ← F.mul_assoc]
        congr 1
        have h38 : F.mul (ArchOrderedField.ofNat 3) (ArchOrderedField.ofNat 8 : R) =
            ArchOrderedField.ofNat 24 := by
          show F.mul (F.add (F.add (F.add F.zero F.one) F.one) F.one) (ArchOrderedField.ofNat 8) =
            ArchOrderedField.ofNat (8 + 8 + 8)
          rw [F.zero_add, ArchOrderedField.right_distrib, ArchOrderedField.right_distrib,
            F.one_mul, ArchOrderedField.ofNat_add, ArchOrderedField.ofNat_add]
        have h122 : F.mul (ArchOrderedField.ofNat 12) (ArchOrderedField.ofNat 2 : R) =
            ArchOrderedField.ofNat 24 := by
          show F.mul (ArchOrderedField.ofNat 12) (F.add (F.add F.zero F.one) F.one) =
            ArchOrderedField.ofNat (12 + 12)
          rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ArchOrderedField.ofNat_add]
        rw [h38, h122]
      have hr : (ArchOrderedField.ofNat 6 : R) =
          F.mul (ArchOrderedField.ofNat 12) (F.inv (ArchOrderedField.ofNat 2)) := by
        have h12_62 : (ArchOrderedField.ofNat 12 : R) =
            F.mul (ArchOrderedField.ofNat 6) (ArchOrderedField.ofNat 2) := by
          show ArchOrderedField.ofNat (6 + 6) =
            F.mul (ArchOrderedField.ofNat 6) (F.add (F.add F.zero F.one) F.one)
          rw [F.zero_add, F.left_distrib, ArchOrderedField.mul_one, ArchOrderedField.ofNat_add]
        rw [h12_62, F.mul_assoc, F.mul_inv_cancel _ (ArchOrderedField.ne_of_gt h2pos),
          ArchOrderedField.mul_one]
      rw [hl, hr] at hstrict
      have hcancel := ArchOrderedField.mul_lt_mul_of_pos_left hstrict (ArchOrderedField.inv_pos h12pos)
      rw [← F.mul_assoc, ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h12pos),
        F.one_mul, ← F.mul_assoc, ArchOrderedField.inv_mul_cancel _ (ArchOrderedField.ne_of_gt h12pos),
        F.one_mul] at hcancel
      exact ArchOrderedField.lt_of_le_of_lt (ArchOrderedField.le_trans htri h2dfs) hcancel
    exact ⟨hQs_pos, hnorm_lt⟩
  -- Build open neighborhood `V = V1 ∩ V2` of `Λ`:
  let V1 : M → Prop := fun x => ∃ v : D.Sphere x, F.lt F.zero (H.Qs x v.val)
  have hV1_open : D.topM.IsOpen V1 := D.proj_open _ H.isOpen_Qs_pos
  have hΛ_V1 : ∀ y, Attractor tr y → V1 y := by
    intro y hy
    obtain ⟨u, hu⟩ := H.Es_nontrivial y hy
    refine ⟨u, ?_⟩
    rw [H.Qs_on_Λ y hy u.val, H.piS_on_Es y hy u.val hu, H.piCu_on_Es y hy u.val hu,
      u.property, ((D.ns y).norm_eq_zero (D.ns y).zero).mpr rfl, F.one_mul, ArchOrderedField.mul_zero]
    have hsub : ArchOrderedField.sub (F.one : R) F.zero = F.one := by
      rw [ArchOrderedField.sub]
      have hneg0 : F.neg (F.zero : R) = F.zero := by
        have h := ArchOrderedField.add_right_neg (F.zero : R)
        rw [F.zero_add] at h; exact h
      rw [hneg0, ArchOrderedField.add_zero]
    rw [hsub]; exact ArchOrderedField.zero_lt_one
  let W2 : D.SphereBundle → Prop := fun p =>
    F.lt (H.Qs (iter D.f.toFun k p.1) (D.DfPow k p.1 p.2.val)) F.zero ∨
    (F.lt F.zero (H.Qs p.1 p.2.val) ∧
     F.lt ((D.ns (iter D.f.toFun k p.1)).norm (D.DfPow k p.1 p.2.val))
       (F.inv (ArchOrderedField.ofNat 2)))
  have hW2_open : D.topS.IsOpen W2 :=
    isOpen_union D.topS (H.isOpen_Qs_DfPow_neg k)
      (D.topS.isOpen_inter H.isOpen_Qs_pos
        (H.isOpen_norm_DfPow_lt k (F.inv (ArchOrderedField.ofNat 2))))
  let V2 : M → Prop := fun x => ¬ ∃ v : D.Sphere x, ¬ W2 ⟨x, v⟩
  have hV2_open : D.topM.IsOpen V2 := by
    have hK_closed : IsClosed D.topS (fun p => ¬ W2 p) := by
      show D.topS.IsOpen (fun p => ¬ ¬ W2 p)
      have heq : (fun p => ¬ ¬ W2 p) = W2 := by funext p; exact propext Classical.not_not
      rw [heq]; exact hW2_open
    exact D.proj_closed (fun p => ¬ W2 p) hK_closed
  have hΛ_V2 : ∀ y, Attractor tr y → V2 y := by
    intro y hy ⟨v, hv⟩
    apply hv
    rcases F.lt_trichotomy (H.Qs (iter D.f.toFun k y) (D.DfPow k y v.val)) F.zero with hneg | hz | hpos
    · exact Or.inl hneg
    · exact Or.inr (hcone_on_Λ y hy v (by rw [hz]; exact ArchOrderedField.le_refl F.zero))
    · exact Or.inr (hcone_on_Λ y hy v (ArchOrderedField.le_of_lt hpos))
  let V : M → Prop := fun x => V1 x ∧ V2 x
  have hV_open : D.topM.IsOpen V := D.topM.isOpen_inter hV1_open hV2_open
  have hΛ_V : ∀ y, Attractor tr y → V y := fun y hy => ⟨hΛ_V1 y hy, hΛ_V2 y hy⟩
  have hV_step : ∀ x, V x → ∀ w : D.T x, w ≠ (D.ns x).zero →
      F.le F.zero (H.Qs (iter D.f.toFun k x) (D.DfPow k x w)) →
      F.le F.zero (H.Qs x w) ∧
      F.le ((D.ns (iter D.f.toFun k x)).norm (D.DfPow k x w))
        (F.mul (F.inv (ArchOrderedField.ofNat 2)) ((D.ns x).norm w)) := by
    intro x hx w hw hQfk
    let nw := (D.ns x).norm w
    have hnw_pos : F.lt F.zero nw := (D.ns x).norm_pos_of_ne_zero hw
    let u_val : D.T x := (D.ns x).smul (F.inv nw) w
    have hu_norm : (D.ns x).norm u_val = F.one := by
      rw [(D.ns x).norm_smul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos)),
        ArchOrderedField.inv_mul_cancel nw (ArchOrderedField.ne_of_gt hnw_pos)]
    let u : D.Sphere x := ⟨u_val, hu_norm⟩
    have hQfk_u : F.le F.zero (H.Qs (iter D.f.toFun k x) (D.DfPow k x u.val)) := by
      rw [D.DfPow_smul, H.Qs_smul _ (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))]
      exact ArchOrderedField.mul_nonneg
        (ArchOrderedField.mul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))
          (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))) hQfk
    have huW2 : W2 ⟨x, u⟩ := Classical.byContradiction (fun h => hx.2 ⟨u, h⟩)
    have hu_res : F.lt F.zero (H.Qs x u.val) ∧
        F.lt ((D.ns (iter D.f.toFun k x)).norm (D.DfPow k x u.val))
          (F.inv (ArchOrderedField.ofNat 2)) := by
      rcases huW2 with hneg | hgood
      · exact False.elim (ArchOrderedField.not_lt_of_le hQfk_u hneg)
      · exact hgood
    constructor
    · rw [H.Qs_smul x (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))] at hu_res
      have hmul := ArchOrderedField.mul_lt_mul_of_pos_left hu_res.1 (F.mul_pos hnw_pos hnw_pos)
      rw [ArchOrderedField.mul_zero, ← F.mul_assoc] at hmul
      have hcancel : F.mul (F.mul nw nw) (F.mul (F.inv nw) (F.inv nw)) = F.one := by
        rw [← F.mul_assoc, F.mul_assoc nw nw, F.mul_inv_cancel nw (ArchOrderedField.ne_of_gt hnw_pos),
          ArchOrderedField.mul_one, F.mul_inv_cancel nw (ArchOrderedField.ne_of_gt hnw_pos)]
      rw [hcancel, F.one_mul] at hmul
      exact ArchOrderedField.le_of_lt hmul
    · rw [D.DfPow_smul, (D.ns _).norm_smul_nonneg
        (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnw_pos))] at hu_res
      have hmul := ArchOrderedField.mul_lt_mul_of_pos_right hu_res.2 hnw_pos
      rw [F.mul_comm (F.inv nw), F.mul_assoc,
        ArchOrderedField.inv_mul_cancel nw (ArchOrderedField.ne_of_gt hnw_pos),
        ArchOrderedField.mul_one] at hmul
      exact ArchOrderedField.le_of_lt hmul
  -- Trapping region enters `V` uniformly at time `N`:
  obtain ⟨N, hN⟩ := trapping_enters_neighborhood D.compactM tr hV_open hΛ_V
  -- For ANY `x ∈ U`, use compactness of `S_{f^N(x)}` to extract a vector staying in the stable cone.
  intro x hx
  let y0 := iter D.f.toFun N x
  let Fset : Nat → D.Sphere y0 → Prop := fun m w =>
    F.le F.zero (H.Qs (iter D.f.toFun (m * k) y0) (D.DfPow (m * k) y0 w.val))
  have hF_closed : ∀ m, IsClosed (H.topFiber y0) (Fset m) := fun m => H.closed_cone_pullback y0 (m * k)
  have hF_anti : ∀ m w, Fset (m + 1) w → Fset m w := by
    intro m w hw
    have hVmk : V (iter D.f.toFun (m * k) y0) := by
      have h := hN (N + m * k) (by omega) x hx
      rw [iter_add] at h; exact h
    have hw_ne : w.val ≠ (D.ns y0).zero := by
      intro h0
      have hn := ((D.ns y0).norm_eq_zero w.val).mpr h0
      rw [w.property] at hn; exact F.zero_ne_one hn.symm
    have hdf_ne := D.DfPow_ne_zero (m * k) y0 hw_ne
    have hidx : (m + 1) * k = m * k + k := Nat.succ_mul m k
    have hQ_trans : F.le F.zero (H.Qs (iter D.f.toFun k (iter D.f.toFun (m * k) y0))
        (D.DfPow k (iter D.f.toFun (m * k) y0) (D.DfPow (m * k) y0 w.val))) := by
      have hQeq : ∀ (p q : M) (hpq : p = q) (u : D.T p) (u' : D.T q),
          (hpq ▸ u) = u' → H.Qs p u = H.Qs q u' := by
        intro _ _ rfl _ _ rfl; rfl
      dsimp only [Fset] at hw
      rw [hidx] at hw
      rw [← hQeq _ _ (iter_add D.f.toFun (m * k) k y0) _ _ (D.DfPow_add_transport (m * k) k y0 w.val)]
      exact hw
    exact (hV_step _ hVmk _ hdf_ne hQ_trans).1
  have hF_nonempty : ∀ m, ∃ w : D.Sphere y0, Fset m w := by
    intro m
    have hVm : V (iter D.f.toFun (m * k) y0) := by
      have h := hN (N + m * k) (by omega) x hx
      rw [iter_add] at h; exact h
    obtain ⟨um, hum⟩ := hVm.1
    let pre := D.DfPowInv (m * k) y0 um.val
    have hpre_ne : pre ≠ (D.ns y0).zero := by
      intro h0
      have h1 : D.DfPow (m * k) y0 pre = (D.ns _).zero := by rw [h0, D.DfPow_zero_vec]
      rw [D.DfPow_right_inv] at h1
      have h2 := ((D.ns _).norm_eq_zero um.val).mpr h1
      rw [um.property] at h2; exact F.zero_ne_one h2.symm
    let npre := (D.ns y0).norm pre
    have hnpre_pos : F.lt F.zero npre := (D.ns y0).norm_pos_of_ne_zero hpre_ne
    let w_val := (D.ns y0).smul (F.inv npre) pre
    have hw_norm : (D.ns y0).norm w_val = F.one := by
      rw [(D.ns y0).norm_smul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnpre_pos)),
        ArchOrderedField.inv_mul_cancel npre (ArchOrderedField.ne_of_gt hnpre_pos)]
    refine ⟨⟨w_val, hw_norm⟩, ?_⟩
    show F.le F.zero (H.Qs _ (D.DfPow (m * k) y0 ((D.ns y0).smul (F.inv npre) pre)))
    rw [D.DfPow_smul, D.DfPow_right_inv,
      H.Qs_smul _ (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnpre_pos))]
    exact ArchOrderedField.mul_nonneg
      (ArchOrderedField.mul_nonneg (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnpre_pos))
        (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos hnpre_pos)))
      (ArchOrderedField.le_of_lt hum)
  obtain ⟨w0, hw0_all⟩ := compact_nested_inter (H.compactFiber y0) Fset hF_closed hF_anti hF_nonempty
  -- Pull back `w0` to `T_x M`:
  let v : D.T x := D.DfPowInv N x w0.val
  have hv_ne : v ≠ (D.ns x).zero := by
    intro hv0
    have h1 : D.DfPow N x v = (D.ns y0).zero := by rw [hv0, D.DfPow_zero_vec]
    rw [D.DfPow_right_inv] at h1
    have h2 := ((D.ns y0).norm_eq_zero w0.val).mpr h1
    rw [w0.property] at h2; exact F.zero_ne_one h2.symm
  refine ⟨v, hv_ne, ?_⟩
  intro hEq
  -- By induction on `m`, `‖Df^{m*k}_{y0}(w0)‖ ≤ (1/2)^m`.
  have hdecay_mk : ∀ m : Nat,
      F.le ((D.ns (iter D.f.toFun (m * k) y0)).norm (D.DfPow (m * k) y0 w0.val))
        (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) m) := by
    intro m
    induction m with
    | zero =>
      have h0 : 0 * k = 0 := Nat.zero_mul k
      simp only [ArchOrderedField.pow]
      rw [h0]
      show F.le ((D.ns y0).norm w0.val) F.one
      rw [w0.property]; exact ArchOrderedField.le_refl F.one
    | succ j ih =>
      have hVj : V (iter D.f.toFun (j * k) y0) := by
        have h := hN (N + j * k) (by omega) x hx
        rw [iter_add] at h; exact h
      have hw0_ne : w0.val ≠ (D.ns y0).zero := by
        intro h0
        have hn := ((D.ns y0).norm_eq_zero w0.val).mpr h0
        rw [w0.property] at hn; exact F.zero_ne_one hn.symm
      have hidx : (j + 1) * k = j * k + k := Nat.succ_mul j k
      have hQ_next : F.le F.zero (H.Qs (iter D.f.toFun k (iter D.f.toFun (j * k) y0))
          (D.DfPow k (iter D.f.toFun (j * k) y0) (D.DfPow (j * k) y0 w0.val))) := by
        have hQeq : ∀ (p q : M) (hpq : p = q) (u : D.T p) (u' : D.T q),
            (hpq ▸ u) = u' → H.Qs p u = H.Qs q u' := by
          intro _ _ rfl _ _ rfl; rfl
        have h := hw0_all (j + 1)
        show F.le F.zero _
        rw [← hQeq _ _ (iter_add D.f.toFun (j * k) k y0) _ _ (D.DfPow_add_transport (j * k) k y0 w0.val)]
        rw [← hidx]; exact h
      have hstep := (hV_step _ hVj _ (D.DfPow_ne_zero (j * k) y0 hw0_ne) hQ_next).2
      rw [hidx, D.DfPow_add]
      have hmul := ArchOrderedField.mul_le_mul_of_nonneg_left ih
        (ArchOrderedField.le_of_lt (ArchOrderedField.inv_pos h2pos))
      rw [F.mul_comm (F.inv (ArchOrderedField.ofNat 2))
        (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) j)] at hmul
      exact ArchOrderedField.le_trans hstep hmul
  -- Combine with `H.DfPow_bound` for intermediate remainders `r < k`:
  let L : R := ArchOrderedField.pow H.L_step k
  have hL_pos : F.lt F.zero L :=
    ArchOrderedField.pow_pos (F.lt_trans ArchOrderedField.zero_lt_one H.hL_step) k
  have hdecay_all : ∀ n : Nat, n ≥ N →
      F.le ((D.ns (iter D.f.toFun n x)).norm (D.DfPow n x v))
        (F.mul L (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) ((n - N) / k))) := by
    intro n hn
    let m := (n - N) / k
    let r := (n - N) % k
    have hr_le : r ≤ k := Nat.le_of_lt (Nat.mod_lt (n - N) hk_ge_1)
    have hn_eq : n = N + (m * k + r) := by
      have hmod : k * m + r = n - N := Nat.div_add_mod (n - N) k
      have hcomm : k * m = m * k := Nat.mul_comm k m
      omega
    show F.le ((D.ns (iter D.f.toFun n x)).norm (D.DfPow n x v))
      (F.mul L (ArchOrderedField.pow (F.inv (ArchOrderedField.ofNat 2)) m))
    rw [hn_eq, D.DfPow_add, D.DfPow_right_inv, D.DfPow_add]
    have hrem := H.DfPow_bound r (iter D.f.toFun (m * k) y0) (D.DfPow (m * k) y0 w0.val)
    have hLr_le : F.le (ArchOrderedField.pow H.L_step r) L :=
      ArchOrderedField.pow_le_pow_of_ge_one (ArchOrderedField.le_of_lt H.hL_step) hr_le
    have h1 := ArchOrderedField.le_trans hrem
      (ArchOrderedField.mul_le_mul_of_nonneg_right hLr_le ((D.ns _).norm_nonneg _))
    exact ArchOrderedField.le_trans h1
      (ArchOrderedField.mul_le_mul_of_nonneg_left (hdecay_mk m) (ArchOrderedField.le_of_lt hL_pos))
  exact D.not_lyapunov_ge_zero_of_exp_decay x v N k hk_ge_1 L hL_pos hdecay_all hEq.2

end SmoothDiffeo

end PesinClimenhaga2010

#print axioms PesinClimenhaga2010.trapping_enters_neighborhood
#print axioms PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_unstable
#print axioms PesinClimenhaga2010.SmoothDiffeo.disproof_conjecture_8_6_stable

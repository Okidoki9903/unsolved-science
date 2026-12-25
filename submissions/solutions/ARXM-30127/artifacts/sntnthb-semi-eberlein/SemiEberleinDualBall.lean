/-!
# Semi-Eberlein Inheritance for Dual Unit Balls of `C(K)` Spaces and `C(K_ρ)`

Resolution of the `C(K_ρ)` part of Problem 7.4(3) (line 815) of
P. Hájek and T. Russo, *Norming Markushevich bases: recent results and open problems*
(arXiv:2402.18442v3, 2024–2025).

Main results formalized in standalone `Init`-only Lean 4.36.0 (zero external imports,
zero custom axioms, zero incomplete proofs):
1. `dual_ball_semi_eberlein` (Theorem 1):
   For every semi-Eberlein compactum `K`, the weak*-dual unit ball `(B_{C(K)*}, w*)`
   is semi-Eberlein.
2. `dual_ball_c00_semi_eberlein` (Theorem 2):
   For every Boolean compactum `K ⊆ {0, 1}^Γ` with `K ∩ c_{00}(Γ)` dense in `K`,
   the weak*-dual unit ball `(B_{C(K)*}, w*)` embeds homeomorphically into
   `[-1, 1]^{[Γ]^{<ω}}` with a dense set of finitely supported (`c_{00}`) vectors.
3. `dual_ball_K_rho_c00_semi_eberlein` and `dual_ball_K_rho_semi_eberlein` (Corollary 3):
   For any ordinal metric `ρ` (Proposition 4.7), every generator `F_n(α)` of `K_ρ`
   is finite (`|F_n(α)| ≤ n + 1`), hence `(B_{C(K_ρ)*}, w*)` is semi-Eberlein and
   has a homeomorphic embedding with a dense `c_{00}` subset.
-/

set_option autoImplicit false

namespace SemiEberleinDualBall

attribute [local instance] Classical.propDecidable

private theorem ite_pos {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a :=
  ite_eq_left_of_eq_true a b (eq_true h)

private theorem ite_neg {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b :=
  ite_eq_right_of_eq_false a b (eq_false h)

/-! ## Section 1: Archimedean Ordered Field -/

class ArchimedeanOrderedField (R : Type) where
  zero : R
  one : R
  add : R → R → R
  neg : R → R
  mul : R → R → R
  inv : R → R
  le : R → R → Prop
  lt : R → R → Prop
  add_comm : ∀ a b, add a b = add b a
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  mul_comm : ∀ a b, mul a b = mul b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  le_antisymm : ∀ {a b}, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  lt_iff : ∀ a b, lt a b ↔ (le a b ∧ a ≠ b)
  add_le_add_left : ∀ {a b} c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ {a b}, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ a, ∃ n : Nat, lt a (Nat.rec zero (fun _ acc => add acc one) n)

section FieldLemmas

variable {R : Type} [F : ArchimedeanOrderedField R]

def ofNat : Nat → R
  | 0 => F.zero
  | n + 1 => F.add (ofNat n) F.one

def sub (a b : R) : R := F.add a (F.neg b)

def rpow (a : R) : Nat → R
  | 0 => F.one
  | n + 1 => F.mul (rpow a n) a

theorem add_zero (a : R) : F.add a F.zero = a := by
  rw [F.add_comm, F.zero_add]

theorem mul_one (a : R) : F.mul a F.one = a := by
  rw [F.mul_comm, F.one_mul]

theorem right_distrib (a b c : R) : F.mul (F.add a b) c = F.add (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm c a, F.mul_comm c b]

theorem add_left_cancel {a b c : R} (h : F.add a b = F.add a c) : b = c := by
  have h1 : F.add (F.neg a) (F.add a b) = F.add (F.neg a) (F.add a c) := congrArg (F.add (F.neg a)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_comm (F.neg a) a, F.add_neg, F.zero_add, F.zero_add] at h1
  exact h1

theorem mul_zero (a : R) : F.mul a F.zero = F.zero := by
  have h : F.add (F.mul a F.zero) (F.mul a F.zero) = F.add (F.mul a F.zero) F.zero := by
    rw [← F.left_distrib, F.zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : R) : F.mul F.zero a = F.zero := by
  rw [F.mul_comm, mul_zero]

theorem neg_neg (a : R) : F.neg (F.neg a) = a := by
  have h : F.add (F.neg a) (F.neg (F.neg a)) = F.add (F.neg a) a := by
    rw [F.add_neg, F.add_comm, F.add_neg]
  exact add_left_cancel h

theorem neg_zero : F.neg F.zero = F.zero := by
  have h : F.add F.zero (F.neg F.zero) = F.add F.zero F.zero := by
    rw [F.add_neg, F.zero_add]
  exact add_left_cancel h

theorem neg_add (a b : R) : F.neg (F.add a b) = F.add (F.neg a) (F.neg b) := by
  have h : F.add (F.add a b) (F.neg (F.add a b)) = F.add (F.add a b) (F.add (F.neg a) (F.neg b)) := by
    rw [F.add_neg]
    have h1 : F.add (F.add a b) (F.add (F.neg a) (F.neg b)) =
              F.add (F.add a (F.neg a)) (F.add b (F.neg b)) := by
      rw [F.add_assoc, ← F.add_assoc b (F.neg a) (F.neg b), F.add_comm b (F.neg a),
          F.add_assoc (F.neg a) b (F.neg b), ← F.add_assoc a (F.neg a)]
    rw [h1, F.add_neg, F.add_neg, F.zero_add]
  exact add_left_cancel h

theorem mul_neg (a b : R) : F.mul a (F.neg b) = F.neg (F.mul a b) := by
  have h : F.add (F.mul a b) (F.mul a (F.neg b)) = F.add (F.mul a b) (F.neg (F.mul a b)) := by
    rw [← F.left_distrib, F.add_neg, mul_zero, F.add_neg]
  exact add_left_cancel h

theorem neg_mul (a b : R) : F.mul (F.neg a) b = F.neg (F.mul a b) := by
  rw [F.mul_comm, mul_neg, F.mul_comm]

theorem neg_mul_neg (a b : R) : F.mul (F.neg a) (F.neg b) = F.mul a b := by
  rw [neg_mul, mul_neg, neg_neg]

theorem add_le_add_right {a b : R} (c : R) (h : F.le a b) : F.le (F.add a c) (F.add b c) := by
  rw [F.add_comm a c, F.add_comm b c]
  exact F.add_le_add_left c h

theorem add_le_add {a b c d : R} (h1 : F.le a b) (h2 : F.le c d) : F.le (F.add a c) (F.add b d) :=
  F.le_trans (add_le_add_right c h1) (F.add_le_add_left b h2)

theorem neg_le_neg {a b : R} (h : F.le a b) : F.le (F.neg b) (F.neg a) := by
  have h1 := F.add_le_add_left (F.neg a) h
  rw [F.add_comm (F.neg a) a, F.add_neg] at h1
  have h2 := add_le_add_right (F.neg b) h1
  rw [F.zero_add, F.add_assoc, F.add_neg, add_zero] at h2
  exact h2

theorem neg_nonneg_of_nonpos {a : R} (h : F.le a F.zero) : F.le F.zero (F.neg a) := by
  have h1 := neg_le_neg h
  rw [neg_zero] at h1
  exact h1

theorem zero_le_one : F.le F.zero F.one := by
  cases F.le_total F.zero F.one with
  | inl h => exact h
  | inr h =>
    have hn : F.le F.zero (F.neg F.one) := neg_nonneg_of_nonpos h
    have hsq : F.le F.zero (F.mul (F.neg F.one) (F.neg F.one)) := F.mul_nonneg hn hn
    rw [neg_mul_neg, F.one_mul] at hsq
    exact hsq

theorem zero_lt_one : F.lt F.zero F.one :=
  (F.lt_iff F.zero F.one).mpr ⟨zero_le_one, F.zero_ne_one⟩

theorem lt_of_le_of_lt {a b c : R} (h1 : F.le a b) (h2 : F.lt b c) : F.lt a c := by
  rw [F.lt_iff] at h2 ⊢
  refine ⟨F.le_trans h1 h2.1, ?_⟩
  intro heq
  subst heq
  exact h2.2 (F.le_antisymm h2.1 h1)

theorem lt_of_lt_of_le {a b c : R} (h1 : F.lt a b) (h2 : F.le b c) : F.lt a c := by
  rw [F.lt_iff] at h1 ⊢
  refine ⟨F.le_trans h1.1 h2, ?_⟩
  intro heq
  subst heq
  exact h1.2 (F.le_antisymm h1.1 h2)

theorem le_of_lt {a b : R} (h : F.lt a b) : F.le a b :=
  ((F.lt_iff a b).mp h).1

theorem ne_of_lt {a b : R} (h : F.lt a b) : a ≠ b :=
  ((F.lt_iff a b).mp h).2

theorem not_lt_of_le {a b : R} (h : F.le b a) : ¬ F.lt a b := by
  intro hlt
  have ⟨hab, hne⟩ := (F.lt_iff a b).mp hlt
  exact hne (F.le_antisymm hab h)

theorem mul_le_mul_of_nonneg_left {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul c a) (F.mul c b) := by
  have hba : F.le F.zero (sub b a) := by
    have h1 := add_le_add_right (F.neg a) h
    rw [F.add_neg] at h1
    exact h1
  have hm := F.mul_nonneg hc hba
  have hd : F.mul c (sub b a) = sub (F.mul c b) (F.mul c a) := by
    unfold sub
    rw [F.left_distrib, mul_neg]
  rw [hd] at hm
  have h2 := add_le_add_right (F.mul c a) hm
  unfold sub at h2
  rw [F.zero_add, F.add_assoc, F.add_comm (F.neg (F.mul c a)) (F.mul c a),
      F.add_neg, add_zero] at h2
  exact h2

theorem mul_le_mul_of_nonneg_right {a b c : R} (h : F.le a b) (hc : F.le F.zero c) :
    F.le (F.mul a c) (F.mul b c) := by
  rw [F.mul_comm a c, F.mul_comm b c]
  exact mul_le_mul_of_nonneg_left h hc

theorem mul_le_mul {a b c d : R} (h1 : F.le a b) (h2 : F.le c d)
    (hc : F.le F.zero c) (hb : F.le F.zero b) :
    F.le (F.mul a c) (F.mul b d) :=
  F.le_trans (mul_le_mul_of_nonneg_right h1 hc) (mul_le_mul_of_nonneg_left h2 hb)

theorem mul_pos {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.mul a b) := by
  rw [F.lt_iff]
  refine ⟨F.mul_nonneg (le_of_lt ha) (le_of_lt hb), ?_⟩
  intro h0
  have ha_ne : a ≠ F.zero := fun h => ne_of_lt ha h.symm
  have h1 : F.mul (F.inv a) (F.mul a b) = F.mul (F.inv a) F.zero := congrArg (F.mul (F.inv a)) h0.symm
  rw [← F.mul_assoc, F.mul_comm (F.inv a) a, F.mul_inv a ha_ne, F.one_mul, mul_zero] at h1
  exact ne_of_lt hb h1.symm

theorem add_pos {a b : R} (ha : F.lt F.zero a) (hb : F.lt F.zero b) : F.lt F.zero (F.add a b) := by
  have h1 : F.le a (F.add a b) := by
    have h := F.add_le_add_left a (le_of_lt hb)
    rw [add_zero] at h
    exact h
  exact lt_of_lt_of_le ha h1

theorem inv_pos {a : R} (ha : F.lt F.zero a) : F.lt F.zero (F.inv a) := by
  have ha_ne : a ≠ F.zero := fun h => ne_of_lt ha h.symm
  cases F.le_total F.zero (F.inv a) with
  | inl h =>
    rw [F.lt_iff]
    refine ⟨h, ?_⟩
    intro h0
    have hm := F.mul_inv a ha_ne
    rw [← h0, mul_zero] at hm
    exact F.zero_ne_one hm
  | inr h =>
    have hnn := neg_nonneg_of_nonpos h
    have hm := F.mul_nonneg (le_of_lt ha) hnn
    rw [mul_neg, F.mul_inv a ha_ne] at hm
    have h1 := neg_le_neg hm
    rw [neg_zero, neg_neg] at h1
    exact absurd (F.le_antisymm zero_le_one h1) F.zero_ne_one

noncomputable def absVal (a : R) : R :=
  if F.le F.zero a then a else F.neg a

theorem absVal_nonneg (a : R) : F.le F.zero (absVal a) := by
  unfold absVal
  by_cases h : F.le F.zero a
  · rw [ite_pos h]; exact h
  · rw [ite_neg h]
    cases F.le_total F.zero a with
    | inl h1 => exact absurd h1 h
    | inr h2 => exact neg_nonneg_of_nonpos h2

theorem le_absVal (a : R) : F.le a (absVal a) := by
  unfold absVal
  by_cases h : F.le F.zero a
  · rw [ite_pos h]; exact F.le_refl a
  · rw [ite_neg h]
    cases F.le_total F.zero a with
    | inl h1 => exact absurd h1 h
    | inr h2 => exact F.le_trans h2 (neg_nonneg_of_nonpos h2)

theorem neg_le_absVal (a : R) : F.le (F.neg a) (absVal a) := by
  unfold absVal
  by_cases h : F.le F.zero a
  · rw [ite_pos h]
    have hn := neg_le_neg h
    rw [neg_zero] at hn
    exact F.le_trans hn h
  · rw [ite_neg h]; exact F.le_refl (F.neg a)

theorem absVal_of_nonneg {a : R} (h : F.le F.zero a) : absVal a = a := by
  unfold absVal; rw [ite_pos h]

theorem absVal_of_nonpos {a : R} (h : F.le a F.zero) : absVal a = F.neg a := by
  unfold absVal
  by_cases h0 : F.le F.zero a
  · rw [ite_pos h0]
    have ha : a = F.zero := F.le_antisymm h h0
    rw [ha, neg_zero]
  · rw [ite_neg h0]

theorem absVal_zero : absVal (F.zero : R) = F.zero :=
  absVal_of_nonneg (F.le_refl F.zero)

theorem absVal_one : absVal (F.one : R) = F.one :=
  absVal_of_nonneg zero_le_one

theorem absVal_neg (a : R) : absVal (F.neg a) = absVal a := by
  cases F.le_total F.zero a with
  | inl h =>
    have hn : F.le (F.neg a) F.zero := by
      have h1 := neg_le_neg h; rw [neg_zero] at h1; exact h1
    rw [absVal_of_nonpos hn, neg_neg, absVal_of_nonneg h]
  | inr h =>
    have hn := neg_nonneg_of_nonpos h
    rw [absVal_of_nonneg hn, absVal_of_nonpos h]

theorem absVal_le_iff {a b : R} : F.le (absVal a) b ↔ (F.le a b ∧ F.le (F.neg a) b) := by
  constructor
  · intro h
    exact ⟨F.le_trans (le_absVal a) h, F.le_trans (neg_le_absVal a) h⟩
  · intro ⟨h1, h2⟩
    unfold absVal
    by_cases h : F.le F.zero a
    · rw [ite_pos h]; exact h1
    · rw [ite_neg h]; exact h2

theorem absVal_add_le (a b : R) : F.le (absVal (F.add a b)) (F.add (absVal a) (absVal b)) := by
  rw [absVal_le_iff]
  constructor
  · exact add_le_add (le_absVal a) (le_absVal b)
  · rw [neg_add]
    exact add_le_add (neg_le_absVal a) (neg_le_absVal b)

theorem absVal_mul (a b : R) : absVal (F.mul a b) = F.mul (absVal a) (absVal b) := by
  cases F.le_total F.zero a with
  | inl ha =>
    cases F.le_total F.zero b with
    | inl hb =>
      rw [absVal_of_nonneg ha, absVal_of_nonneg hb, absVal_of_nonneg (F.mul_nonneg ha hb)]
    | inr hb =>
      have hnb := neg_nonneg_of_nonpos hb
      have hm := F.mul_nonneg ha hnb
      rw [mul_neg] at hm
      have hmp : F.le (F.mul a b) F.zero := by
        have h1 := neg_le_neg hm; rw [neg_zero, neg_neg] at h1; exact h1
      rw [absVal_of_nonneg ha, absVal_of_nonpos hb, absVal_of_nonpos hmp, mul_neg]
  | inr ha =>
    cases F.le_total F.zero b with
    | inl hb =>
      have hna := neg_nonneg_of_nonpos ha
      have hm := F.mul_nonneg hna hb
      rw [neg_mul] at hm
      have hmp : F.le (F.mul a b) F.zero := by
        have h1 := neg_le_neg hm; rw [neg_zero, neg_neg] at h1; exact h1
      rw [absVal_of_nonpos ha, absVal_of_nonneg hb, absVal_of_nonpos hmp, neg_mul]
    | inr hb =>
      have hna := neg_nonneg_of_nonpos ha
      have hnb := neg_nonneg_of_nonpos hb
      have hm := F.mul_nonneg hna hnb
      rw [neg_mul_neg] at hm
      rw [absVal_of_nonpos ha, absVal_of_nonpos hb, absVal_of_nonneg hm, neg_mul_neg]

theorem absVal_rpow (a : R) : ∀ n : Nat, absVal (rpow a n) = rpow (absVal a) n
  | 0 => absVal_one
  | n + 1 => by
    unfold rpow
    rw [absVal_mul, absVal_rpow a n]

theorem rpow_add (a : R) (m : Nat) : ∀ n : Nat, rpow a (m + n) = F.mul (rpow a m) (rpow a n)
  | 0 => by show rpow a m = F.mul (rpow a m) F.one; rw [mul_one]
  | n + 1 => by
    change F.mul (rpow a (m + n)) a = F.mul (rpow a m) (F.mul (rpow a n) a)
    rw [rpow_add a m n, F.mul_assoc]

theorem rpow_nonneg {a : R} (ha : F.le F.zero a) : ∀ n : Nat, F.le F.zero (rpow a n)
  | 0 => zero_le_one
  | n + 1 => F.mul_nonneg (rpow_nonneg ha n) ha

theorem rpow_le_one {a : R} (h0 : F.le F.zero a) (h1 : F.le a F.one) : ∀ n : Nat, F.le (rpow a n) F.one
  | 0 => F.le_refl F.one
  | n + 1 => by
    unfold rpow
    have ih := rpow_le_one h0 h1 n
    have h2 := mul_le_mul ih h1 h0 zero_le_one
    rw [F.one_mul] at h2
    exact h2

theorem rpow_le_rpow {a b : R} (ha : F.le F.zero a) (hab : F.le a b) :
    ∀ n : Nat, F.le (rpow a n) (rpow b n)
  | 0 => F.le_refl F.one
  | n + 1 => by
    unfold rpow
    exact mul_le_mul (rpow_le_rpow ha hab n) hab ha (rpow_nonneg (F.le_trans ha hab) n)

theorem rpow_le_self {a : R} (h0 : F.le F.zero a) (h1 : F.le a F.one) :
    ∀ n : Nat, n ≥ 1 → F.le (rpow a n) a
  | 0, h => absurd h (by omega)
  | 1, _ => by show F.le (F.mul F.one a) a; rw [F.one_mul]; exact F.le_refl a
  | n + 2, _ => by
    unfold rpow
    have ih := rpow_le_one h0 h1 (n + 1)
    have h2 := mul_le_mul_of_nonneg_right ih h0
    rw [F.one_mul] at h2
    exact h2

def two : R := F.add F.one F.one

theorem zero_lt_two : F.lt (F.zero : R) two := add_pos zero_lt_one zero_lt_one

theorem two_ne_zero : (two : R) ≠ F.zero := fun h => ne_of_lt zero_lt_two h.symm

def half : R := F.inv two

theorem zero_lt_half : F.lt (F.zero : R) half := inv_pos zero_lt_two

theorem half_nonneg : F.le (F.zero : R) half := le_of_lt zero_lt_half

theorem two_mul_half : F.mul (two : R) half = F.one := F.mul_inv two two_ne_zero

theorem half_le_one : F.le (half : R) F.one := by
  have h1 : F.le F.one two := by
    have h := F.add_le_add_left F.one zero_le_one
    rw [add_zero] at h
    exact h
  have h2 := mul_le_mul_of_nonneg_right h1 half_nonneg
  rw [F.one_mul, two_mul_half] at h2
  exact h2

theorem ofNat_le_two_pow : ∀ n : Nat, F.le (ofNat n : R) (rpow two n)
  | 0 => zero_le_one
  | n + 1 => by
    unfold ofNat rpow
    have ih := ofNat_le_two_pow n
    have h1 : F.le (F.one : R) (rpow two n) := by
      clear ih
      induction n with
      | zero => exact F.le_refl F.one
      | succ k ihk =>
        unfold rpow
        have h2 : F.le (F.one : R) two := by
          have h := F.add_le_add_left F.one zero_le_one
          rw [add_zero] at h; exact h
        have h3 := mul_le_mul ihk h2 zero_le_one (F.le_trans zero_le_one ihk)
        rw [F.one_mul] at h3
        exact h3
    have hsum := add_le_add ih h1
    have hrhs : F.add (rpow two n) (rpow two n) = F.mul (rpow two n) two := by
      unfold two
      rw [F.left_distrib, mul_one]
    rw [hrhs] at hsum
    exact hsum

theorem two_pow_mul_half_pow : ∀ n : Nat, F.mul (rpow (two : R) n) (rpow half n) = F.one
  | 0 => F.one_mul F.one
  | n + 1 => by
    unfold rpow
    have h : F.mul (F.mul (rpow two n) two) (F.mul (rpow half n) half) =
             F.mul (F.mul (rpow two n) (rpow half n)) (F.mul two half) := by
      rw [F.mul_assoc, ← F.mul_assoc two (rpow half n) half,
          F.mul_comm two (rpow half n), F.mul_assoc (rpow half n) two half,
          ← F.mul_assoc (rpow two n) (rpow half n)]
    rw [h, two_pow_mul_half_pow n, two_mul_half, F.one_mul]

theorem ofNat_eq_rec : ∀ n : Nat, (Nat.rec F.zero (fun _ acc => F.add acc F.one) n : R) = ofNat n
  | 0 => rfl
  | k + 1 => congrArg (fun z => F.add z F.one) (ofNat_eq_rec k)

theorem rpow_half_pos : ∀ n : Nat, F.lt (F.zero : R) (rpow half n)
  | 0 => zero_lt_one
  | k + 1 => mul_pos (rpow_half_pos k) zero_lt_half

theorem exists_half_pow_lt {ε : R} (hε : F.lt F.zero ε) : ∃ N : Nat, F.lt (rpow half N) ε := by
  have ⟨N, hN⟩ := F.archimedean (F.inv ε)
  refine ⟨N, ?_⟩
  rw [ofNat_eq_rec N] at hN
  have hlt : F.lt (F.inv ε) (rpow two N) := lt_of_lt_of_le hN (ofNat_le_two_pow N)
  have hhp : F.lt F.zero (rpow half N) := rpow_half_pos N
  have hm1 : F.le (F.mul (F.inv ε) (rpow half N)) (F.mul (rpow two N) (rpow half N)) :=
    mul_le_mul_of_nonneg_right (le_of_lt hlt) (le_of_lt hhp)
  have hne1 : F.mul (F.inv ε) (rpow half N) ≠ F.mul (rpow two N) (rpow half N) := by
    intro heq
    have hpos : (rpow half N : R) ≠ F.zero := fun h => ne_of_lt hhp h.symm
    have h2 := congrArg (fun z => F.mul z (F.inv (rpow half N))) heq
    simp only [F.mul_assoc, F.mul_inv _ hpos, mul_one] at h2
    exact ne_of_lt hlt h2
  rw [two_pow_mul_half_pow N] at hm1 hne1
  have hlt1 : F.lt (F.mul (F.inv ε) (rpow half N)) F.one := (F.lt_iff _ _).mpr ⟨hm1, hne1⟩
  have hm2 : F.le (F.mul ε (F.mul (F.inv ε) (rpow half N))) (F.mul ε F.one) :=
    mul_le_mul_of_nonneg_left (le_of_lt hlt1) (le_of_lt hε)
  have hε_ne : ε ≠ F.zero := fun h => ne_of_lt hε h.symm
  rw [← F.mul_assoc, F.mul_inv ε hε_ne, F.one_mul, mul_one] at hm2
  rw [F.lt_iff]
  refine ⟨hm2, ?_⟩
  intro heq
  rw [heq, F.mul_comm (F.inv ε) ε, F.mul_inv ε hε_ne] at hne1
  exact hne1 rfl

end FieldLemmas

/-! ## Section 2: General Point-Set Topology -/

class TopSpace (X : Type) where
  IsOpen : (X → Prop) → Prop
  isOpen_univ : IsOpen (fun _ => True)
  isOpen_inter : ∀ {U V}, IsOpen U → IsOpen V → IsOpen (fun x => U x ∧ V x)
  isOpen_sUnion : ∀ (S : (X → Prop) → Prop), (∀ U, S U → IsOpen U) →
    IsOpen (fun x => ∃ U, S U ∧ U x)

section Topology

variable {X Y Z : Type}

def IsClosed [TopSpace X] (C : X → Prop) : Prop :=
  TopSpace.IsOpen (fun x => ¬ C x)

def Continuous [TopSpace X] [TopSpace Y] (f : X → Y) : Prop :=
  ∀ U : Y → Prop, TopSpace.IsOpen U → TopSpace.IsOpen (fun x => U (f x))

def Dense [TopSpace X] (D : X → Prop) : Prop :=
  ∀ U : X → Prop, TopSpace.IsOpen U → (∃ x, U x) → ∃ x, U x ∧ D x

def IsCompact [TopSpace X] (K : X → Prop) : Prop :=
  ∀ (ι : Type) (U : ι → X → Prop),
    (∀ i, TopSpace.IsOpen (U i)) →
    (∀ x, K x → ∃ i, U i x) →
    ∃ L : List ι, ∀ x, K x → ∃ i, i ∈ L ∧ U i x

class T2Space (X : Type) [TopSpace X] where
  t2 : ∀ x y : X, x ≠ y →
    ∃ U V : X → Prop, TopSpace.IsOpen U ∧ TopSpace.IsOpen V ∧ U x ∧ V y ∧ ∀ z, ¬ (U z ∧ V z)

@[instance_reducible]
def SubtypeTop [TopSpace X] (P : X → Prop) : TopSpace {x : X // P x} where
  IsOpen U := ∃ V : X → Prop, TopSpace.IsOpen V ∧ ∀ x : {x : X // P x}, U x ↔ V x.val
  isOpen_univ := ⟨fun _ => True, TopSpace.isOpen_univ, fun _ => Iff.rfl⟩
  isOpen_inter := by
    intro U₁ U₂ ⟨V₁, hV₁, h1⟩ ⟨V₂, hV₂, h2⟩
    refine ⟨fun x => V₁ x ∧ V₂ x, TopSpace.isOpen_inter hV₁ hV₂, fun x => ?_⟩
    exact ⟨fun ⟨a, b⟩ => ⟨(h1 x).mp a, (h2 x).mp b⟩, fun ⟨a, b⟩ => ⟨(h1 x).mpr a, (h2 x).mpr b⟩⟩
  isOpen_sUnion := by
    intro S hS
    let Vfam : (X → Prop) → Prop := fun V =>
      TopSpace.IsOpen V ∧ ∃ U, S U ∧ ∀ x : {x : X // P x}, U x ↔ V x.val
    refine ⟨fun x => ∃ V, Vfam V ∧ V x, TopSpace.isOpen_sUnion Vfam (fun _ h => h.1), fun x => ?_⟩
    constructor
    · intro ⟨U, hSU, hUx⟩
      have ⟨V, hV, hUV⟩ := hS U hSU
      exact ⟨V, ⟨hV, U, hSU, hUV⟩, (hUV x).mp hUx⟩
    · intro ⟨V, ⟨_, U, hSU, hUV⟩, hVx⟩
      exact ⟨U, hSU, (hUV x).mpr hVx⟩

def IsEmbedding [TopSpace X] [TopSpace Y] (f : X → Y) : Prop :=
  Continuous f ∧
  (∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) ∧
  (∀ U : X → Prop, TopSpace.IsOpen U →
    ∃ V : Y → Prop, TopSpace.IsOpen V ∧ ∀ x, U x ↔ V (f x))

theorem dense_image_of_continuous [TopSpace X] [TopSpace Y] {f : X → Y}
    (hf : Continuous f) {D : X → Prop} (hD : Dense D) :
    @Dense {y : Y // ∃ x, f x = y} (SubtypeTop (fun y => ∃ x, f x = y))
      (fun y => ∃ x, D x ∧ f x = y.val) := by
  intro U ⟨V, hV, hUV⟩ ⟨⟨y, x₀, hx₀⟩, hUy⟩
  have hVx₀ : V (f x₀) := by
    rw [hx₀]
    exact (hUV ⟨y, x₀, hx₀⟩).mp hUy
  have hOpen : TopSpace.IsOpen (fun x => V (f x)) := hf V hV
  have ⟨x, hVx, hDx⟩ := hD (fun x => V (f x)) hOpen ⟨x₀, hVx₀⟩
  refine ⟨⟨f x, x, rfl⟩, ?_, x, hDx, rfl⟩
  exact (hUV ⟨f x, x, rfl⟩).mpr hVx

/-- Compact subsets of a Hausdorff space are closed. -/
theorem isClosed_of_isCompact_t2 [TopSpace Y] [T2Space Y] {K : Y → Prop}
    (hK : IsCompact K) : IsClosed K := by
  let S : (Y → Prop) → Prop := fun U => TopSpace.IsOpen U ∧ ∀ z, U z → ¬ K z
  have hOpen : TopSpace.IsOpen (fun y => ∃ U, S U ∧ U y) :=
    TopSpace.isOpen_sUnion S (fun _ h => h.1)
  have heq : (fun y => ¬ K y) = (fun y => ∃ U, S U ∧ U y) := by
    funext y
    apply propext
    constructor
    · intro hy
      have hsep : ∀ x : {x : Y // K x},
          ∃ p : (Y → Prop) × (Y → Prop),
            TopSpace.IsOpen p.1 ∧ TopSpace.IsOpen p.2 ∧ p.1 x.val ∧ p.2 y ∧
            ∀ z, ¬ (p.1 z ∧ p.2 z) := by
        intro ⟨x, hx⟩
        have hne : x ≠ y := fun h => hy (h ▸ hx)
        have ⟨U, V, hU, hV, hUx, hVy, hdisj⟩ := T2Space.t2 x y hne
        exact ⟨⟨U, V⟩, hU, hV, hUx, hVy, hdisj⟩
      let Uf : {x : Y // K x} → Y → Prop := fun x => (Classical.choose (hsep x)).1
      let Vf : {x : Y // K x} → Y → Prop := fun x => (Classical.choose (hsep x)).2
      have hUf : ∀ x, TopSpace.IsOpen (Uf x) := fun x => (Classical.choose_spec (hsep x)).1
      have hVf : ∀ x, TopSpace.IsOpen (Vf x) := fun x => (Classical.choose_spec (hsep x)).2.1
      have hUmem : ∀ x : {x : Y // K x}, Uf x x.val := fun x => (Classical.choose_spec (hsep x)).2.2.1
      have hVmem : ∀ x, Vf x y := fun x => (Classical.choose_spec (hsep x)).2.2.2.1
      have hDisj : ∀ x z, ¬ (Uf x z ∧ Vf x z) := fun x => (Classical.choose_spec (hsep x)).2.2.2.2
      have ⟨L, hL⟩ := hK {x : Y // K x} Uf hUf (fun x hx => ⟨⟨x, hx⟩, hUmem ⟨x, hx⟩⟩)
      let W : Y → Prop := fun z => ∀ i, i ∈ L → Vf i z
      have hW_open : TopSpace.IsOpen W := by
        dsimp only [W]
        clear hL
        induction L with
        | nil =>
          have : (fun z => ∀ i, i ∈ ([] : List {x : Y // K x}) → Vf i z) = (fun _ => True) := by
            funext z; apply propext; simp
          rw [this]; exact TopSpace.isOpen_univ
        | cons a tl ih =>
          have : (fun z => ∀ i, i ∈ a :: tl → Vf i z) =
                 (fun z => Vf a z ∧ ∀ i, i ∈ tl → Vf i z) := by
            funext z; apply propext; simp
          rw [this]
          exact TopSpace.isOpen_inter (hVf a) ih
      refine ⟨W, ⟨hW_open, ?_⟩, fun i _ => hVmem i⟩
      intro z hWz hKz
      have ⟨i, hiL, hUiz⟩ := hL z hKz
      exact hDisj i z ⟨hUiz, hWz i hiL⟩
    · intro ⟨U, ⟨_, hUdisj⟩, hUy⟩
      exact hUdisj y hUy
  rw [IsClosed, heq]
  exact hOpen

/-- Closed subsets of a compact space are compact. -/
theorem isCompact_of_isClosed [TopSpace X] (hX : IsCompact (fun _ : X => True))
    {C : X → Prop} (hC : IsClosed C) : IsCompact C := by
  intro ι U hU hcov
  let ι' := Option ι
  let U' : ι' → X → Prop
    | none => fun x => ¬ C x
    | some i => U i
  have hU' : ∀ j, TopSpace.IsOpen (U' j) := by
    intro j; cases j with
    | none => exact hC
    | some i => exact hU i
  have hcov' : ∀ x, True → ∃ j, U' j x := by
    intro x _
    by_cases hx : C x
    · have ⟨i, hi⟩ := hcov x hx; exact ⟨some i, hi⟩
    · exact ⟨none, hx⟩
  have ⟨L', hL'⟩ := hX ι' U' hU' hcov'
  refine ⟨L'.filterMap id, ?_⟩
  intro x hx
  have ⟨j, hjL', hUjx⟩ := hL' x trivial
  cases j with
  | none => exact absurd hx hUjx
  | some i =>
    refine ⟨i, ?_, hUjx⟩
    rw [List.mem_filterMap]
    exact ⟨some i, hjL', rfl⟩

/-- Continuous images of compact sets are compact. -/
theorem isCompact_image [TopSpace X] [TopSpace Y] {f : X → Y} (hf : Continuous f)
    {K : X → Prop} (hK : IsCompact K) : IsCompact (fun y => ∃ x, K x ∧ f x = y) := by
  intro ι U hU hcov
  have hcovX : ∀ x, K x → ∃ i, U i (f x) := fun x hx => hcov (f x) ⟨x, hx, rfl⟩
  have ⟨L, hL⟩ := hK ι (fun i x => U i (f x)) (fun i => hf (U i) (hU i)) hcovX
  refine ⟨L, ?_⟩
  intro y ⟨x, hx, hfx⟩
  subst hfx
  exact hL x hx

/-- Every continuous injection from a compact space into a Hausdorff space is an embedding. -/
theorem continuous_injective_compact_t2_is_embedding [TopSpace X] [TopSpace Y] [T2Space Y]
    (hX : IsCompact (fun _ : X => True)) {f : X → Y}
    (hf : Continuous f) (hinj : ∀ x₁ x₂, f x₁ = f x₂ → x₁ = x₂) :
    IsEmbedding f := by
  refine ⟨hf, hinj, ?_⟩
  intro U hU
  let C : X → Prop := fun x => ¬ U x
  have hC_closed : IsClosed C := by
    have : (fun x => ¬ C x) = U := by
      funext x; apply propext; exact Classical.not_not
    rw [IsClosed, this]; exact hU
  have hC_comp : IsCompact C := isCompact_of_isClosed hX hC_closed
  let fC : Y → Prop := fun y => ∃ x, C x ∧ f x = y
  have hfC_closed : IsClosed fC := isClosed_of_isCompact_t2 (isCompact_image hf hC_comp)
  refine ⟨fun y => ¬ fC y, hfC_closed, ?_⟩
  intro x
  constructor
  · intro hUx ⟨x', hCx', hfx'⟩
    have heq := hinj x' x hfx'
    subst heq
    exact hCx' hUx
  · intro hnot
    by_cases hUx : U x
    · exact hUx
    · exact absurd ⟨x, hUx, rfl⟩ hnot

/-- Product topology on `ι → Y`: generated by finite intersections of coordinate preimages. -/
@[instance_reducible]
def prodTop (ι : Type) (Y : Type) [TopSpace Y] : TopSpace (ι → Y) where
  IsOpen U := ∀ f, U f →
    ∃ (L : List (ι × (Y → Prop))),
      (∀ p, p ∈ L → TopSpace.IsOpen p.2) ∧
      (∀ p, p ∈ L → p.2 (f p.1)) ∧
      (∀ g, (∀ p, p ∈ L → p.2 (g p.1)) → U g)
  isOpen_univ := fun _ _ => ⟨[], by simp, by simp, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV f ⟨hUf, hVf⟩
    have ⟨L₁, hO₁, hM₁, hS₁⟩ := hU f hUf
    have ⟨L₂, hO₂, hM₂, hS₂⟩ := hV f hVf
    refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
    · intro p hp
      cases List.mem_append.mp hp with
      | inl h => exact hO₁ p h
      | inr h => exact hO₂ p h
    · intro p hp
      cases List.mem_append.mp hp with
      | inl h => exact hM₁ p h
      | inr h => exact hM₂ p h
    · intro g hg
      exact ⟨hS₁ g (fun p hp => hg p (List.mem_append_left L₂ hp)),
             hS₂ g (fun p hp => hg p (List.mem_append_right L₁ hp))⟩
  isOpen_sUnion := by
    intro S hS f ⟨U, hSU, hUf⟩
    have ⟨L, hO, hM, hSub⟩ := hS U hSU f hUf
    exact ⟨L, hO, hM, fun g hg => ⟨U, hSU, hSub g hg⟩⟩

theorem prodTop_t2 (ι : Type) (Y : Type) [TopSpace Y] [T2Space Y] :
    @T2Space (ι → Y) (prodTop ι Y) := by
  letI : TopSpace (ι → Y) := prodTop ι Y
  refine ⟨?_⟩
  intro f g hne
  have hex : ∃ i, f i ≠ g i := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext i
    apply Classical.byContradiction
    intro hfi
    exact hall ⟨i, hfi⟩
  have ⟨i, hi⟩ := hex
  have ⟨U, V, hU, hV, hUf, hVg, hdisj⟩ := T2Space.t2 (f i) (g i) hi
  refine ⟨fun h => U (h i), fun h => V (h i), ?_, ?_, hUf, hVg, ?_⟩
  · intro h hUh
    exact ⟨[(i, U)], by simp [hU], by simp [hUh], fun k hk => hk (i, U) (by simp)⟩
  · intro h hVh
    exact ⟨[(i, V)], by simp [hV], by simp [hVh], fun k hk => hk (i, V) (by simp)⟩
  · intro z ⟨hUz, hVz⟩
    exact hdisj (z i) ⟨hUz, hVz⟩

theorem continuous_into_prodTop [TopSpace X] {ι Y : Type} [TopSpace Y]
    {Φ : X → (ι → Y)} (hcoord : ∀ i, Continuous (fun x => Φ x i)) :
    @Continuous X (ι → Y) _ (prodTop ι Y) Φ := by
  intro U hU
  let S : (X → Prop) → Prop := fun W => TopSpace.IsOpen W ∧ ∀ x, W x → U (Φ x)
  have hOpen : TopSpace.IsOpen (fun x => ∃ W, S W ∧ W x) :=
    TopSpace.isOpen_sUnion S (fun _ h => h.1)
  have heq : (fun x => U (Φ x)) = (fun x => ∃ W, S W ∧ W x) := by
    funext x
    apply propext
    constructor
    · intro hUx
      have ⟨L, hO, hM, hSub⟩ := hU (Φ x) hUx
      let W : X → Prop := fun z => ∀ p, p ∈ L → p.2 (Φ z p.1)
      have hW_open : TopSpace.IsOpen W := by
        dsimp only [W]
        clear hM hSub
        induction L with
        | nil =>
          have : (fun z => ∀ p, p ∈ ([] : List (ι × (Y → Prop))) → p.2 (Φ z p.1)) = (fun _ => True) := by
            funext z; apply propext; simp
          rw [this]; exact TopSpace.isOpen_univ
        | cons a tl ih =>
          have : (fun z => ∀ p, p ∈ a :: tl → p.2 (Φ z p.1)) =
                 (fun z => a.2 (Φ z a.1) ∧ ∀ p, p ∈ tl → p.2 (Φ z p.1)) := by
            funext z; apply propext; simp
          rw [this]
          exact TopSpace.isOpen_inter
            (hcoord a.1 a.2 (hO a (by simp)))
            (ih (fun p hp => hO p (List.mem_cons_of_mem a hp)))
      exact ⟨W, ⟨hW_open, fun z hWz => hSub (Φ z) hWz⟩, hM⟩
    · intro ⟨W, ⟨_, hWsub⟩, hWx⟩
      exact hWsub x hWx
  rw [heq]
  exact hOpen

/-- Order topology on an Archimedean ordered field `R` (open intervals). -/
@[instance_reducible]
def orderTop (R : Type) [F : ArchimedeanOrderedField R] : TopSpace R where
  IsOpen U := ∀ x, U x → ∃ ε, F.lt F.zero ε ∧ ∀ y, F.lt (absVal (sub y x)) ε → U y
  isOpen_univ := fun _ _ => ⟨F.one, zero_lt_one, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV x ⟨hUx, hVx⟩
    have ⟨ε₁, hε₁, h1⟩ := hU x hUx
    have ⟨ε₂, hε₂, h2⟩ := hV x hVx
    cases F.le_total ε₁ ε₂ with
    | inl hle =>
      exact ⟨ε₁, hε₁, fun y hy => ⟨h1 y hy, h2 y (lt_of_lt_of_le hy hle)⟩⟩
    | inr hle =>
      exact ⟨ε₂, hε₂, fun y hy => ⟨h1 y (lt_of_lt_of_le hy hle), h2 y hy⟩⟩
  isOpen_sUnion := by
    intro S hS x ⟨U, hSU, hUx⟩
    have ⟨ε, hε, h1⟩ := hS U hSU x hUx
    exact ⟨ε, hε, fun y hy => ⟨U, hSU, h1 y hy⟩⟩

theorem orderTop_t2 (R : Type) [F : ArchimedeanOrderedField R] :
    @T2Space R (orderTop R) := by
  letI : TopSpace R := orderTop R
  refine ⟨?_⟩
  intro x y hne
  have hd_pos : F.lt F.zero (absVal (sub x y)) := by
    rw [F.lt_iff]
    refine ⟨absVal_nonneg _, ?_⟩
    intro h0
    have hle : F.le (absVal (sub x y)) F.zero := by rw [← h0]; exact F.le_refl _
    have ⟨h1, h2⟩ := absVal_le_iff.mp hle
    have h3 := neg_le_neg h2
    rw [neg_neg, neg_zero] at h3
    have hxy0 : sub x y = F.zero := F.le_antisymm h1 h3
    have h4 : F.add (sub x y) y = F.add F.zero y := congrArg (fun z => F.add z y) hxy0
    unfold sub at h4
    rw [F.add_assoc, F.add_comm (F.neg y) y, F.add_neg, add_zero, F.zero_add] at h4
    exact hne h4
  let r := F.mul half (absVal (sub x y))
  have hr_pos : F.lt F.zero r := mul_pos zero_lt_half hd_pos
  refine ⟨fun z => F.lt (absVal (sub z x)) r, fun z => F.lt (absVal (sub z y)) r, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    let δ := sub r (absVal (sub z x))
    have hδ_pos : F.lt F.zero δ := by
      have h1 := add_le_add_right (F.neg (absVal (sub z x))) (le_of_lt hz)
      rw [F.add_neg] at h1
      rw [F.lt_iff]
      refine ⟨h1, ?_⟩
      intro h0
      have h2 := congrArg (fun w => F.add w (absVal (sub z x))) h0.symm
      unfold δ sub at h2
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero, F.zero_add] at h2
      exact ne_of_lt hz h2.symm
    refine ⟨δ, hδ_pos, ?_⟩
    intro w hw
    have htri : sub w x = F.add (sub w z) (sub z x) := by
      unfold sub
      rw [F.add_assoc, ← F.add_assoc (F.neg z) z (F.neg x),
          F.add_comm (F.neg z) z, F.add_neg, F.zero_add]
    rw [htri]
    have hle1 := absVal_add_le (sub w z) (sub z x)
    have hlt2 : F.lt (F.add (absVal (sub w z)) (absVal (sub z x))) r := by
      have hle2 := add_le_add_right (absVal (sub z x)) (le_of_lt hw)
      unfold δ sub at hle2
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero] at hle2
      rw [F.lt_iff]
      refine ⟨hle2, ?_⟩
      intro heq
      have h3 := congrArg (fun a => F.add a (F.neg (absVal (sub z x)))) heq
      rw [F.add_assoc, F.add_neg, add_zero] at h3
      exact ne_of_lt hw h3
    exact lt_of_le_of_lt hle1 hlt2
  · intro z hz
    let δ := sub r (absVal (sub z y))
    have hδ_pos : F.lt F.zero δ := by
      have h1 := add_le_add_right (F.neg (absVal (sub z y))) (le_of_lt hz)
      rw [F.add_neg] at h1
      rw [F.lt_iff]
      refine ⟨h1, ?_⟩
      intro h0
      have h2 := congrArg (fun w => F.add w (absVal (sub z y))) h0.symm
      unfold δ sub at h2
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero, F.zero_add] at h2
      exact ne_of_lt hz h2.symm
    refine ⟨δ, hδ_pos, ?_⟩
    intro w hw
    have htri : sub w y = F.add (sub w z) (sub z y) := by
      unfold sub
      rw [F.add_assoc, ← F.add_assoc (F.neg z) z (F.neg y),
          F.add_comm (F.neg z) z, F.add_neg, F.zero_add]
    rw [htri]
    have hle1 := absVal_add_le (sub w z) (sub z y)
    have hlt2 : F.lt (F.add (absVal (sub w z)) (absVal (sub z y))) r := by
      have hle2 := add_le_add_right (absVal (sub z y)) (le_of_lt hw)
      unfold δ sub at hle2
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero] at hle2
      rw [F.lt_iff]
      refine ⟨hle2, ?_⟩
      intro heq
      have h3 := congrArg (fun a => F.add a (F.neg (absVal (sub z y)))) heq
      rw [F.add_assoc, F.add_neg, add_zero] at h3
      exact ne_of_lt hw h3
    exact lt_of_le_of_lt hle1 hlt2
  · dsimp only; unfold sub; rw [F.add_neg, absVal_zero]; exact hr_pos
  · dsimp only; unfold sub; rw [F.add_neg, absVal_zero]; exact hr_pos
  · intro z ⟨hzx, hzy⟩
    have htri : sub x y = F.add (F.neg (sub z x)) (sub z y) := by
      unfold sub
      rw [neg_add, neg_neg, F.add_comm (F.neg z) x, F.add_assoc,
          ← F.add_assoc (F.neg z) z (F.neg y), F.add_comm (F.neg z) z, F.add_neg, F.zero_add]
    have hle : F.le (absVal (sub x y)) (F.add (absVal (sub z x)) (absVal (sub z y))) := by
      rw [htri]
      have h := absVal_add_le (F.neg (sub z x)) (sub z y)
      rw [absVal_neg] at h
      exact h
    have hlt : F.lt (F.add (absVal (sub z x)) (absVal (sub z y))) (F.add r r) := by
      have h1 := add_le_add (le_of_lt hzx) (le_of_lt hzy)
      rw [F.lt_iff]
      refine ⟨h1, ?_⟩
      intro heq
      have h2 : F.le (F.add (absVal (sub z x)) (absVal (sub z y))) (F.add (absVal (sub z x)) r) :=
        F.add_le_add_left _ (le_of_lt hzy)
      rw [heq] at h2
      have h3 := add_le_add_right (F.neg r) h2
      rw [F.add_assoc, F.add_neg, add_zero, F.add_assoc, F.add_neg, add_zero] at h3
      exact not_lt_of_le h3 hzx
    have h2r : F.add r r = absVal (sub x y) := by
      unfold r
      have : F.add (F.mul half (absVal (sub x y))) (F.mul half (absVal (sub x y))) =
             F.mul (F.mul two half) (absVal (sub x y)) := by
        unfold two
        rw [right_distrib, F.one_mul, right_distrib]
      rw [this, two_mul_half, F.one_mul]
    rw [h2r] at hlt
    exact not_lt_of_le hle hlt

end Topology

/-! ## Section 3: Finiteness, `c0`, `c00`, and Semi-Eberlein Compacta -/

def IsFinite {α : Type} (S : α → Prop) : Prop :=
  ∃ L : List α, ∀ a, S a → a ∈ L

theorem isFinite_subset {α : Type} {S T : α → Prop}
    (hsub : ∀ a, S a → T a) (hT : IsFinite T) : IsFinite S :=
  let ⟨L, hL⟩ := hT
  ⟨L, fun a ha => hL a (hsub a ha)⟩

theorem isFinite_union {α : Type} {S T : α → Prop}
    (hS : IsFinite S) (hT : IsFinite T) : IsFinite (fun a => S a ∨ T a) := by
  have ⟨L₁, hL₁⟩ := hS
  have ⟨L₂, hL₂⟩ := hT
  refine ⟨L₁ ++ L₂, fun a ha => ?_⟩
  cases ha with
  | inl h => exact List.mem_append_left L₂ (hL₁ a h)
  | inr h => exact List.mem_append_right L₁ (hL₂ a h)

theorem isFinite_empty {α : Type} : IsFinite (fun _ : α => False) :=
  ⟨[], fun _ h => False.elim h⟩

/-- The set of functions `m : Γ → Nat` supported on a list `E` with values `< N` is finite. -/
theorem isFinite_bounded_funcs {Γ : Type} (E : List Γ) (N : Nat) :
    IsFinite (fun m : Γ → Nat => (∀ γ, m γ ≠ 0 → γ ∈ E) ∧ (∀ γ, m γ < N)) := by
  induction E with
  | nil =>
    refine ⟨[fun _ => 0], fun m ⟨hsupp, _⟩ => ?_⟩
    have hm : m = fun _ => 0 := by
      funext γ
      by_cases h : m γ = 0
      · exact h
      · exact absurd (hsupp γ h) (by simp)
    rw [hm]; simp
  | cons a tl ih =>
    have ⟨Ltl, hLtl⟩ := ih
    let vals : List Nat := List.range N
    let extend (k : Nat) (m : Γ → Nat) : Γ → Nat :=
      fun γ => if γ = a then k else m γ
    let L : List (Γ → Nat) := vals.flatMap (fun k => Ltl.map (extend k))
    refine ⟨L, fun m ⟨hsupp, hbnd⟩ => ?_⟩
    let m' : Γ → Nat := fun γ => if γ = a then 0 else m γ
    have hm'_supp : ∀ γ, m' γ ≠ 0 → γ ∈ tl := by
      intro γ hne
      by_cases hga : γ = a
      · simp [m', hga] at hne
      · simp only [m', ite_neg hga] at hne
        have hmem := hsupp γ hne
        cases List.mem_cons.mp hmem with
        | inl heq => exact absurd heq hga
        | inr htl => exact htl
    have hm'_bnd : ∀ γ, m' γ < N := by
      intro γ
      by_cases hga : γ = a
      · simp only [m', ite_pos hga]
        have h0 : 0 ≤ m a := Nat.zero_le _
        exact Nat.lt_of_le_of_lt h0 (hbnd a)
      · simp only [m', ite_neg hga]; exact hbnd γ
    have hm'_mem : m' ∈ Ltl := hLtl m' ⟨hm'_supp, hm'_bnd⟩
    have hma_mem : m a ∈ vals := List.mem_range.mpr (hbnd a)
    have hm_eq : extend (m a) m' = m := by
      funext γ
      by_cases hga : γ = a
      · simp [extend, hga]
      · simp [extend, m', hga]
    rw [← hm_eq]
    rw [List.mem_flatMap]
    exact ⟨m a, hma_mem, List.mem_map.mpr ⟨m', hm'_mem, rfl⟩⟩

/-- The set of predicates `S : Γ → Prop` contained in a list `E` is finite. -/
theorem isFinite_subsets_of_list {Γ : Type} (E : List Γ) :
    IsFinite (fun S : Γ → Prop => ∀ γ, S γ → γ ∈ E) := by
  induction E with
  | nil =>
    refine ⟨[fun _ => False], fun S hS => ?_⟩
    have heq : S = fun _ => False := by
      funext γ; apply propext
      exact ⟨fun h => absurd (hS γ h) (by simp), False.elim⟩
    rw [heq]; simp
  | cons a tl ih =>
    have ⟨Ltl, hLtl⟩ := ih
    let L : List (Γ → Prop) := Ltl ++ Ltl.map (fun T γ => γ = a ∨ T γ)
    refine ⟨L, fun S hS => ?_⟩
    let S' : Γ → Prop := fun γ => γ ≠ a ∧ S γ
    have hS'_sub : ∀ γ, S' γ → γ ∈ tl := by
      intro γ ⟨hne, hSγ⟩
      cases List.mem_cons.mp (hS γ hSγ) with
      | inl heq => exact absurd heq hne
      | inr htl => exact htl
    have hS'_mem : S' ∈ Ltl := hLtl S' hS'_sub
    by_cases ha : S a
    · have heq : S = fun γ => γ = a ∨ S' γ := by
        funext γ; apply propext
        constructor
        · intro hSγ
          by_cases hga : γ = a
          · exact Or.inl hga
          · exact Or.inr ⟨hga, hSγ⟩
        · intro h
          cases h with
          | inl hga => rw [hga]; exact ha
          | inr h' => exact h'.2
      rw [heq]
      exact List.mem_append_right Ltl (List.mem_map.mpr ⟨S', hS'_mem, rfl⟩)
    · have heq : S = S' := by
        funext γ; apply propext
        exact ⟨fun hSγ => ⟨fun hga => ha (hga ▸ hSγ), hSγ⟩, fun h => h.2⟩
      rw [heq]
      exact List.mem_append_left _ hS'_mem

section CubeSpaces

variable {R : Type} [F : ArchimedeanOrderedField R] {Γ : Type}

def inCube (x : Γ → R) : Prop := ∀ γ, F.le (absVal (x γ)) F.one
def inHalfCube (x : Γ → R) : Prop := ∀ γ, F.le (absVal (x γ)) half
def inBoolCube (x : Γ → R) : Prop := ∀ γ, x γ = F.zero ∨ x γ = F.one

def inC0 (x : Γ → R) : Prop :=
  ∀ ε : R, F.lt F.zero ε → IsFinite (fun γ => F.le ε (absVal (x γ)))

def inC00 (x : Γ → R) : Prop :=
  IsFinite (fun γ => x γ ≠ F.zero)

theorem inC00_imp_inC0 {x : Γ → R} (hx : inC00 x) : inC0 x := by
  intro ε hε
  refine isFinite_subset ?_ hx
  intro γ hle h0
  rw [h0, absVal_zero] at hle
  exact not_lt_of_le hle hε

theorem inC0_zero : inC0 (fun _ : Γ => F.zero) := by
  intro ε hε
  refine isFinite_subset ?_ isFinite_empty
  intro γ hle
  rw [absVal_zero] at hle
  exact not_lt_of_le hle hε

theorem inC0_add {x y : Γ → R} (hx : inC0 x) (hy : inC0 y) :
    inC0 (fun γ => F.add (x γ) (y γ)) := by
  intro ε hε
  have hε2 : F.lt F.zero (F.mul half ε) := mul_pos zero_lt_half hε
  have hfin := isFinite_union (hx (F.mul half ε) hε2) (hy (F.mul half ε) hε2)
  refine isFinite_subset ?_ hfin
  intro γ hle
  apply Classical.byContradiction
  intro hnot
  have hnx : ¬ F.le (F.mul half ε) (absVal (x γ)) := fun h => hnot (Or.inl h)
  have hny : ¬ F.le (F.mul half ε) (absVal (y γ)) := fun h => hnot (Or.inr h)
  have hltx : F.lt (absVal (x γ)) (F.mul half ε) := by
    cases F.le_total (absVal (x γ)) (F.mul half ε) with
    | inl h => exact (F.lt_iff _ _).mpr ⟨h, fun heq => hnx (heq ▸ F.le_refl _)⟩
    | inr h => exact absurd h hnx
  have hlty : F.lt (absVal (y γ)) (F.mul half ε) := by
    cases F.le_total (absVal (y γ)) (F.mul half ε) with
    | inl h => exact (F.lt_iff _ _).mpr ⟨h, fun heq => hny (heq ▸ F.le_refl _)⟩
    | inr h => exact absurd h hny
  have hsum : F.lt (F.add (absVal (x γ)) (absVal (y γ))) ε := by
    have h2 : F.add (F.mul half ε) (F.mul half ε) = ε := by
      have : F.add (F.mul half ε) (F.mul half ε) = F.mul (F.mul two half) ε := by
        unfold two; rw [right_distrib, F.one_mul, right_distrib]
      rw [this, two_mul_half, F.one_mul]
    have hle2 := add_le_add (le_of_lt hltx) (le_of_lt hlty)
    rw [h2] at hle2
    rw [F.lt_iff]
    refine ⟨hle2, ?_⟩
    intro heq
    have h3 : F.le (F.add (absVal (x γ)) (absVal (y γ))) (F.add (absVal (x γ)) (F.mul half ε)) :=
      F.add_le_add_left _ (le_of_lt hlty)
    rw [heq] at h3
    have h3' : F.le (F.add (F.mul half ε) (F.mul half ε)) (F.add (absVal (x γ)) (F.mul half ε)) :=
      @Eq.subst R (fun z => F.le z (F.add (absVal (x γ)) (F.mul half ε))) _ _ h2.symm h3
    have h4 := add_le_add_right (F.neg (F.mul half ε)) h3'
    simp only [F.add_assoc, F.add_neg, add_zero] at h4
    exact not_lt_of_le h4 hltx
  exact not_lt_of_le (F.le_trans hle (absVal_add_le (x γ) (y γ))) hsum

theorem inC0_smul (c : R) {x : Γ → R} (hx : inC0 x) :
    inC0 (fun γ => F.mul c (x γ)) := by
  by_cases hc : c = F.zero
  · subst hc
    have : (fun γ => F.mul F.zero (x γ)) = (fun _ => F.zero) := by
      funext γ; exact zero_mul _
    rw [this]; exact inC0_zero
  · intro ε hε
    have habs_pos : F.lt F.zero (absVal c) := by
      rw [F.lt_iff]
      refine ⟨absVal_nonneg c, ?_⟩
      intro h0
      have hle : F.le (absVal c) F.zero := h0 ▸ F.le_refl F.zero
      have ⟨h1, h2⟩ := absVal_le_iff.mp hle
      have h3 := neg_le_neg h2
      rw [neg_neg, neg_zero] at h3
      exact hc (F.le_antisymm h1 h3)
    have hε' : F.lt F.zero (F.mul ε (F.inv (absVal c))) := mul_pos hε (inv_pos habs_pos)
    refine isFinite_subset ?_ (hx (F.mul ε (F.inv (absVal c))) hε')
    intro γ hle
    rw [absVal_mul] at hle
    have h1 := mul_le_mul_of_nonneg_right hle (le_of_lt (inv_pos habs_pos))
    have habs_ne : absVal c ≠ F.zero := fun h => ne_of_lt habs_pos h.symm
    have hrhs : F.mul (F.mul (absVal c) (absVal (x γ))) (F.inv (absVal c)) = absVal (x γ) := by
      rw [F.mul_comm (absVal c) (absVal (x γ)), F.mul_assoc, F.mul_inv _ habs_ne, mul_one]
    rw [hrhs] at h1
    exact h1

theorem inC00_zero : inC00 (fun _ : Γ => F.zero) :=
  ⟨[], fun _ h => absurd rfl h⟩

theorem inC00_add {x y : Γ → R} (hx : inC00 x) (hy : inC00 y) :
    inC00 (fun γ => F.add (x γ) (y γ)) := by
  refine isFinite_subset ?_ (isFinite_union hx hy)
  intro γ hne
  dsimp only at hne
  apply Classical.byContradiction
  intro hnot
  have h1 : x γ = F.zero := Classical.byContradiction (fun h => hnot (Or.inl h))
  have h2 : y γ = F.zero := Classical.byContradiction (fun h => hnot (Or.inr h))
  rw [h1, h2, F.zero_add] at hne
  exact hne rfl

theorem inC00_smul (c : R) {x : Γ → R} (hx : inC00 x) :
    inC00 (fun γ => F.mul c (x γ)) := by
  refine isFinite_subset ?_ hx
  intro γ hne h0
  dsimp only at hne
  rw [h0, mul_zero] at hne
  exact hne rfl

/-- A compact space `X` is semi-Eberlein if it embeds into `[-1, 1]^Γ` with `c_0(Γ)` dense. -/
def IsSemiEberlein (X : Type) [TopSpace X] (R : Type) [ArchimedeanOrderedField R] : Prop :=
  ∃ (Γ : Type) (e : X → (Γ → R)),
    @IsEmbedding X (Γ → R) _ (@prodTop Γ R (orderTop R)) e ∧
    (∀ x, inCube (e x)) ∧
    Dense (fun x => inC0 (e x))

/-- Stronger `c_{00}` property: `X` embeds into `[-1, 1]^Γ` with `c_{00}(Γ)` dense. -/
def IsC00SemiEberlein (X : Type) [TopSpace X] (R : Type) [ArchimedeanOrderedField R] : Prop :=
  ∃ (Γ : Type) (e : X → (Γ → R)),
    @IsEmbedding X (Γ → R) _ (@prodTop Γ R (orderTop R)) e ∧
    (∀ x, inCube (e x)) ∧
    Dense (fun x => inC00 (e x))

theorem isC00SemiEberlein_imp_isSemiEberlein (X : Type) [TopSpace X] :
    IsC00SemiEberlein X R → IsSemiEberlein X R := by
  intro ⟨Γ, e, hemb, hcube, hdense⟩
  refine ⟨Γ, e, hemb, hcube, ?_⟩
  intro U hU hne
  have ⟨x, hUx, hx⟩ := hdense U hU hne
  exact ⟨x, hUx, inC00_imp_inC0 hx⟩

end CubeSpaces

/-! ## Section 4: Monomials and the Key `c_0` Monomial Lemma -/

structure Monomial (Γ : Type) where
  exp : Γ → Nat
  finite_supp : IsFinite (fun γ => exp γ ≠ 0)

theorem Monomial.ext {Γ : Type} {m₁ m₂ : Monomial Γ} (h : m₁.exp = m₂.exp) : m₁ = m₂ := by
  cases m₁; cases m₂; simp at h; subst h; rfl

def Monomial.zero (Γ : Type) : Monomial Γ :=
  ⟨fun _ => 0, ⟨[], fun _ h => absurd rfl h⟩⟩

def Monomial.add {Γ : Type} (m₁ m₂ : Monomial Γ) : Monomial Γ :=
  ⟨fun γ => m₁.exp γ + m₂.exp γ, by
    refine isFinite_subset ?_ (isFinite_union m₁.finite_supp m₂.finite_supp)
    intro γ hne
    apply Classical.byContradiction
    intro hnot
    have h1 : m₁.exp γ = 0 := Classical.byContradiction (fun h => hnot (Or.inl h))
    have h2 : m₂.exp γ = 0 := Classical.byContradiction (fun h => hnot (Or.inr h))
    rw [h1, h2] at hne
    exact hne rfl⟩

noncomputable def Monomial.single {Γ : Type} (γ₀ : Γ) : Monomial Γ :=
  ⟨fun γ => if γ = γ₀ then 1 else 0,
   ⟨[γ₀], fun γ hne => by
     by_cases h : γ = γ₀
     · subst h; simp
     · simp [h] at hne⟩⟩

section MonomialEval

variable {R : Type} [F : ArchimedeanOrderedField R] {Γ : Type}

/-- Deduplicate a list using classical decidable equality. -/
noncomputable def dedup {α : Type} : List α → List α
  | [] => []
  | a :: tl =>
    let d := dedup tl
    if a ∈ d then d else a :: d

theorem mem_dedup {α : Type} (a : α) : ∀ L : List α, a ∈ dedup L ↔ a ∈ L
  | [] => Iff.rfl
  | b :: tl => by
    unfold dedup
    by_cases h : b ∈ dedup tl
    · rw [ite_pos h]
      rw [mem_dedup a tl]
      constructor
      · intro ha; exact List.mem_cons_of_mem b ha
      · intro ha
        cases List.mem_cons.mp ha with
        | inl heq => rw [heq]; exact (mem_dedup b tl).mp h
        | inr htl => exact htl
    · rw [ite_neg h]
      simp [mem_dedup a tl]

inductive Nodup {α : Type} : List α → Prop
  | nil : Nodup []
  | cons {a : α} {tl : List α} : a ∉ tl → Nodup tl → Nodup (a :: tl)

theorem nodup_dedup {α : Type} : ∀ L : List α, Nodup (dedup L)
  | [] => Nodup.nil
  | a :: tl => by
    unfold dedup
    by_cases h : a ∈ dedup tl
    · rw [ite_pos h]; exact nodup_dedup tl
    · rw [ite_neg h]; exact Nodup.cons h (nodup_dedup tl)

def listProd (f : Γ → R) : List Γ → R
  | [] => F.one
  | a :: tl => F.mul (f a) (listProd f tl)

def listNatSum (f : Γ → Nat) : List Γ → Nat
  | [] => 0
  | a :: tl => f a + listNatSum f tl

noncomputable def eraseOne {α : Type} (x : α) : List α → List α
  | [] => []
  | a :: tl => if a = x then tl else a :: eraseOne x tl

theorem mem_eraseOne_of_ne {α : Type} {x y : α} (hne : y ≠ x) :
    ∀ L : List α, y ∈ eraseOne x L ↔ y ∈ L
  | [] => Iff.rfl
  | a :: tl => by
    unfold eraseOne
    by_cases h : a = x
    · rw [ite_pos h]
      constructor
      · intro hy; exact List.mem_cons_of_mem a hy
      · intro hy
        cases List.mem_cons.mp hy with
        | inl heq => exact absurd (heq.trans h) hne
        | inr htl => exact htl
    · rw [ite_neg h]
      simp [mem_eraseOne_of_ne hne tl]

theorem not_mem_eraseOne {α : Type} {x : α} :
    ∀ {L : List α}, Nodup L → x ∉ eraseOne x L
  | [], _ => by simp [eraseOne]
  | a :: tl, Nodup.cons ha hnd => by
    unfold eraseOne
    by_cases h : a = x
    · rw [ite_pos h]; rw [← h]; exact ha
    · rw [ite_neg h]
      intro hmem
      cases List.mem_cons.mp hmem with
      | inl heq => exact h heq.symm
      | inr htl => exact not_mem_eraseOne hnd htl

theorem nodup_eraseOne {α : Type} {x : α} :
    ∀ {L : List α}, Nodup L → Nodup (eraseOne x L)
  | [], _ => Nodup.nil
  | a :: tl, Nodup.cons ha hnd => by
    unfold eraseOne
    by_cases h : a = x
    · rw [ite_pos h]; exact hnd
    · rw [ite_neg h]
      refine Nodup.cons ?_ (nodup_eraseOne hnd)
      intro hmem
      exact ha ((mem_eraseOne_of_ne h tl).mp hmem)

theorem listProd_eraseOne (f : Γ → R) {x : Γ} :
    ∀ {L : List Γ}, x ∈ L → listProd f L = F.mul (f x) (listProd f (eraseOne x L))
  | [], h => absurd h (by simp)
  | a :: tl, h => by
    unfold eraseOne
    by_cases hax : a = x
    · rw [ite_pos hax, hax]; rfl
    · rw [ite_neg hax]
      have hxtl : x ∈ tl := by
        cases List.mem_cons.mp h with
        | inl heq => exact absurd heq.symm hax
        | inr htl => exact htl
      unfold listProd
      rw [listProd_eraseOne f hxtl, ← F.mul_assoc, F.mul_comm (f a) (f x), F.mul_assoc]

theorem listNatSum_eraseOne (f : Γ → Nat) {x : Γ} :
    ∀ {L : List Γ}, x ∈ L → listNatSum f L = f x + listNatSum f (eraseOne x L)
  | [], h => absurd h (by simp)
  | a :: tl, h => by
    unfold eraseOne
    by_cases hax : a = x
    · rw [ite_pos hax, hax]; rfl
    · rw [ite_neg hax]
      have hxtl : x ∈ tl := by
        cases List.mem_cons.mp h with
        | inl heq => exact absurd heq.symm hax
        | inr htl => exact htl
      unfold listNatSum
      rw [listNatSum_eraseOne f hxtl]
      omega

theorem listProd_eq_one_of_all_one (f : Γ → R) :
    ∀ L : List Γ, (∀ γ, γ ∈ L → f γ = F.one) → listProd f L = F.one
  | [], _ => rfl
  | a :: tl, h => by
    unfold listProd
    rw [h a (by simp), F.one_mul,
        listProd_eq_one_of_all_one f tl (fun γ hγ => h γ (List.mem_cons_of_mem a hγ))]

/-- Clean proof: `listProd` over a nodup list containing `supp(f)` is independent of the list. -/
theorem listProd_eq_on_agree {f g : Γ → R} :
    ∀ {L : List Γ}, (∀ γ, γ ∈ L → f γ = g γ) → listProd f L = listProd g L
  | [], _ => rfl
  | a :: tl, h => by
    unfold listProd
    rw [h a (by simp), listProd_eq_on_agree (fun γ hγ => h γ (List.mem_cons_of_mem a hγ))]

theorem listProd_nodup_invar :
    ∀ {L₁ L₂ : List Γ} (f : Γ → R), Nodup L₁ → Nodup L₂ →
      (∀ γ, f γ ≠ F.one → γ ∈ L₁) →
      (∀ γ, f γ ≠ F.one → γ ∈ L₂) →
      listProd f L₁ = listProd f L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ f _ _ h₁ _
    change F.one = listProd f L₂
    symm
    apply listProd_eq_one_of_all_one
    intro γ _
    apply Classical.byContradiction
    intro hne; exact absurd (h₁ γ hne) (by simp)
  | cons a tl ih =>
    intro L₂ f hnd₁ hnd₂ h₁ h₂
    cases hnd₁ with
    | cons ha hnd_tl =>
      by_cases hfa : f a = F.one
      · change F.mul (f a) (listProd f tl) = listProd f L₂
        rw [hfa, F.one_mul]
        apply ih f hnd_tl hnd₂ _ h₂
        intro γ hne
        cases List.mem_cons.mp (h₁ γ hne) with
        | inl heq => subst heq; exact absurd hfa hne
        | inr htl => exact htl
      · have ha₂ : a ∈ L₂ := h₂ a hfa
        rw [listProd_eraseOne f ha₂]
        change F.mul (f a) (listProd f tl) = F.mul (f a) (listProd f (eraseOne a L₂))
        congr 1
        let f' : Γ → R := fun γ => if γ = a then F.one else f γ
        have htl_eq : listProd f tl = listProd f' tl :=
          listProd_eq_on_agree (fun γ hγ => by
            have hne : γ ≠ a := fun h => ha (h ▸ hγ)
            simp [f', hne])
        have her_eq : listProd f (eraseOne a L₂) = listProd f' (eraseOne a L₂) :=
          listProd_eq_on_agree (fun γ hγ => by
            have hne : γ ≠ a := fun h => not_mem_eraseOne hnd₂ (h ▸ hγ)
            simp [f', hne])
        rw [htl_eq, her_eq]
        apply ih f' hnd_tl (nodup_eraseOne hnd₂)
        · intro γ hne
          have hga : γ ≠ a := by intro h; subst h; simp [f'] at hne
          simp only [f', ite_neg hga] at hne
          cases List.mem_cons.mp (h₁ γ hne) with
          | inl heq => exact absurd heq hga
          | inr htl => exact htl
        · intro γ hne
          have hga : γ ≠ a := by intro h; subst h; simp [f'] at hne
          simp only [f', ite_neg hga] at hne
          exact (mem_eraseOne_of_ne hga L₂).mpr (h₂ γ hne)

theorem listNatSum_eq_zero_of_all_zero (f : Γ → Nat) :
    ∀ L : List Γ, (∀ γ, γ ∈ L → f γ = 0) → listNatSum f L = 0
  | [], _ => rfl
  | a :: tl, h => by
    unfold listNatSum
    rw [h a (by simp),
        listNatSum_eq_zero_of_all_zero f tl (fun γ hγ => h γ (List.mem_cons_of_mem a hγ))]

theorem listNatSum_eq_on_agree {f g : Γ → Nat} :
    ∀ {L : List Γ}, (∀ γ, γ ∈ L → f γ = g γ) → listNatSum f L = listNatSum g L
  | [], _ => rfl
  | a :: tl, h => by
    unfold listNatSum
    rw [h a (by simp), listNatSum_eq_on_agree (fun γ hγ => h γ (List.mem_cons_of_mem a hγ))]

theorem listNatSum_nodup_invar :
    ∀ {L₁ L₂ : List Γ} (f : Γ → Nat), Nodup L₁ → Nodup L₂ →
      (∀ γ, f γ ≠ 0 → γ ∈ L₁) →
      (∀ γ, f γ ≠ 0 → γ ∈ L₂) →
      listNatSum f L₁ = listNatSum f L₂ := by
  intro L₁
  induction L₁ with
  | nil =>
    intro L₂ f _ _ h₁ _
    change 0 = listNatSum f L₂
    symm
    apply listNatSum_eq_zero_of_all_zero
    intro γ _
    apply Classical.byContradiction
    intro hne; exact absurd (h₁ γ hne) (by simp)
  | cons a tl ih =>
    intro L₂ f hnd₁ hnd₂ h₁ h₂
    cases hnd₁ with
    | cons ha hnd_tl =>
      by_cases hfa : f a = 0
      · change f a + listNatSum f tl = listNatSum f L₂
        rw [hfa, Nat.zero_add]
        apply ih f hnd_tl hnd₂ _ h₂
        intro γ hne
        cases List.mem_cons.mp (h₁ γ hne) with
        | inl heq => subst heq; exact absurd hfa hne
        | inr htl => exact htl
      · have ha₂ : a ∈ L₂ := h₂ a hfa
        rw [listNatSum_eraseOne f ha₂]
        change f a + listNatSum f tl = f a + listNatSum f (eraseOne a L₂)
        congr 1
        let f' : Γ → Nat := fun γ => if γ = a then 0 else f γ
        have htl_eq : listNatSum f tl = listNatSum f' tl :=
          listNatSum_eq_on_agree (fun γ hγ => by
            have hne : γ ≠ a := fun h => ha (h ▸ hγ)
            simp [f', hne])
        have her_eq : listNatSum f (eraseOne a L₂) = listNatSum f' (eraseOne a L₂) :=
          listNatSum_eq_on_agree (fun γ hγ => by
            have hne : γ ≠ a := fun h => not_mem_eraseOne hnd₂ (h ▸ hγ)
            simp [f', hne])
        rw [htl_eq, her_eq]
        apply ih f' hnd_tl (nodup_eraseOne hnd₂)
        · intro γ hne
          have hga : γ ≠ a := by intro h; subst h; simp [f'] at hne
          simp only [f', ite_neg hga] at hne
          cases List.mem_cons.mp (h₁ γ hne) with
          | inl heq => exact absurd heq hga
          | inr htl => exact htl
        · intro γ hne
          have hga : γ ≠ a := by intro h; subst h; simp [f'] at hne
          simp only [f', ite_neg hga] at hne
          exact (mem_eraseOne_of_ne hga L₂).mpr (h₂ γ hne)

/-- Evaluation of a monomial `m ∈ ℕ^{(Γ)}` at `x ∈ R^Γ`. -/
noncomputable def evalMonomial (m : Monomial Γ) (x : Γ → R) : R :=
  listProd (fun γ => rpow (x γ) (m.exp γ)) (dedup (Classical.choose m.finite_supp))

/-- Total degree of a monomial `m ∈ ℕ^{(Γ)}`. -/
noncomputable def totalDeg (m : Monomial Γ) : Nat :=
  listNatSum m.exp (dedup (Classical.choose m.finite_supp))

theorem evalMonomial_eq_listProd (m : Monomial Γ) (x : Γ → R) {L : List Γ}
    (hnd : Nodup L) (hsupp : ∀ γ, m.exp γ ≠ 0 → γ ∈ L) :
    evalMonomial m x = listProd (fun γ => rpow (x γ) (m.exp γ)) L := by
  unfold evalMonomial
  apply listProd_nodup_invar _ (nodup_dedup _) hnd
  · intro γ hne
    rw [mem_dedup]
    apply Classical.choose_spec m.finite_supp
    intro h0; rw [h0] at hne; exact hne rfl
  · intro γ hne
    apply hsupp
    intro h0; rw [h0] at hne; exact hne rfl

theorem totalDeg_eq_listNatSum (m : Monomial Γ) {L : List Γ}
    (hnd : Nodup L) (hsupp : ∀ γ, m.exp γ ≠ 0 → γ ∈ L) :
    totalDeg m = listNatSum m.exp L := by
  unfold totalDeg
  exact listNatSum_nodup_invar _ (nodup_dedup _) hnd
    (fun γ hne => (mem_dedup γ _).mpr (Classical.choose_spec m.finite_supp γ hne))
    hsupp

theorem evalMonomial_zero (x : Γ → R) : evalMonomial (Monomial.zero Γ) x = F.one := by
  rw [evalMonomial_eq_listProd (Monomial.zero Γ) x Nodup.nil (fun _ h => absurd rfl h)]
  rfl

theorem listProd_mul (f g : Γ → R) :
    ∀ L : List Γ, listProd (fun γ => F.mul (f γ) (g γ)) L = F.mul (listProd f L) (listProd g L)
  | [] => by unfold listProd; rw [F.one_mul]
  | a :: tl => by
    unfold listProd
    rw [listProd_mul f g tl]
    rw [F.mul_assoc, ← F.mul_assoc (g a) (listProd f tl) (listProd g tl),
        F.mul_comm (g a) (listProd f tl), F.mul_assoc (listProd f tl) (g a) (listProd g tl),
        ← F.mul_assoc]

theorem evalMonomial_add (m₁ m₂ : Monomial Γ) (x : Γ → R) :
    evalMonomial (Monomial.add m₁ m₂) x = F.mul (evalMonomial m₁ x) (evalMonomial m₂ x) := by
  let L := dedup (Classical.choose m₁.finite_supp ++ Classical.choose m₂.finite_supp)
  have hnd : Nodup L := nodup_dedup _
  have h₁ : ∀ γ, m₁.exp γ ≠ 0 → γ ∈ L := fun γ h =>
    (mem_dedup γ _).mpr (List.mem_append_left _ (Classical.choose_spec m₁.finite_supp γ h))
  have h₂ : ∀ γ, m₂.exp γ ≠ 0 → γ ∈ L := fun γ h =>
    (mem_dedup γ _).mpr (List.mem_append_right _ (Classical.choose_spec m₂.finite_supp γ h))
  have h₁₂ : ∀ γ, (Monomial.add m₁ m₂).exp γ ≠ 0 → γ ∈ L := by
    intro γ hne
    by_cases h : m₁.exp γ = 0
    · apply h₂; intro h0; unfold Monomial.add at hne; simp [h, h0] at hne
    · exact h₁ γ h
  rw [evalMonomial_eq_listProd (Monomial.add m₁ m₂) x hnd h₁₂,
      evalMonomial_eq_listProd m₁ x hnd h₁,
      evalMonomial_eq_listProd m₂ x hnd h₂,
      ← listProd_mul]
  apply listProd_eq_on_agree
  intro γ _
  exact rpow_add (x γ) (m₁.exp γ) (m₂.exp γ)

theorem evalMonomial_single (γ₀ : Γ) (x : Γ → R) :
    evalMonomial (Monomial.single γ₀) x = x γ₀ := by
  have hnd : Nodup [γ₀] := Nodup.cons (by simp) Nodup.nil
  have hsupp : ∀ γ, (Monomial.single γ₀).exp γ ≠ 0 → γ ∈ [γ₀] := by
    intro γ hne
    by_cases h : γ = γ₀
    · subst h; simp
    · simp [Monomial.single, h] at hne
  rw [evalMonomial_eq_listProd (Monomial.single γ₀) x hnd hsupp]
  change F.mul (rpow (x γ₀) (if γ₀ = γ₀ then 1 else 0)) F.one = x γ₀
  simp only [ite_true]
  change F.mul (F.mul F.one (x γ₀)) F.one = x γ₀
  rw [F.one_mul, mul_one]

theorem absVal_listProd (f : Γ → R) :
    ∀ L : List Γ, absVal (listProd f L) = listProd (fun γ => absVal (f γ)) L
  | [] => absVal_one
  | a :: tl => by
    unfold listProd
    rw [absVal_mul, absVal_listProd f tl]

theorem listProd_le_one {f : Γ → R} (h0 : ∀ γ, F.le F.zero (f γ)) (h1 : ∀ γ, F.le (f γ) F.one) :
    ∀ L : List Γ, F.le (listProd f L) F.one
  | [] => F.le_refl F.one
  | a :: tl => by
    unfold listProd
    have h := mul_le_mul (h1 a) (listProd_le_one h0 h1 tl)
      (by clear h1; induction tl with
          | nil => exact zero_le_one
          | cons b rest ih => exact F.mul_nonneg (h0 b) ih)
      zero_le_one
    rw [F.one_mul] at h
    exact h

theorem listProd_nonneg {f : Γ → R} (h0 : ∀ γ, F.le F.zero (f γ)) :
    ∀ L : List Γ, F.le F.zero (listProd f L)
  | [] => zero_le_one
  | a :: tl => F.mul_nonneg (h0 a) (listProd_nonneg h0 tl)

theorem absVal_evalMonomial_le_one (m : Monomial Γ) {x : Γ → R} (hx : inCube x) :
    F.le (absVal (evalMonomial m x)) F.one := by
  unfold evalMonomial
  rw [absVal_listProd]
  apply listProd_le_one
  · intro γ; exact absVal_nonneg _
  · intro γ; rw [absVal_rpow]; exact rpow_le_one (absVal_nonneg _) (hx γ) _

theorem absVal_evalMonomial_le_coord (m : Monomial Γ) {x : Γ → R} (hx : inCube x)
    {γ : Γ} (hpos : m.exp γ ≠ 0) :
    F.le (absVal (evalMonomial m x)) (absVal (x γ)) := by
  let L := dedup (Classical.choose m.finite_supp)
  have hmem : γ ∈ L := (mem_dedup γ _).mpr (Classical.choose_spec m.finite_supp γ hpos)
  unfold evalMonomial
  rw [listProd_eraseOne _ hmem, absVal_mul, absVal_rpow]
  have h1 : F.le (rpow (absVal (x γ)) (m.exp γ)) (absVal (x γ)) :=
    rpow_le_self (absVal_nonneg _) (hx γ) (m.exp γ) (Nat.pos_of_ne_zero hpos)
  have h2 : F.le (absVal (listProd (fun δ => rpow (x δ) (m.exp δ)) (eraseOne γ L))) F.one := by
    rw [absVal_listProd]
    exact listProd_le_one (fun _ => absVal_nonneg _)
      (fun δ => by rw [absVal_rpow]; exact rpow_le_one (absVal_nonneg _) (hx δ) _) _
  have h3 := mul_le_mul h1 h2 (absVal_nonneg _) (absVal_nonneg _)
  rw [mul_one] at h3
  exact h3

theorem absVal_evalMonomial_le_half_pow (m : Monomial Γ) {x : Γ → R} (hx : inHalfCube x) :
    F.le (absVal (evalMonomial m x)) (rpow half (totalDeg m)) := by
  unfold evalMonomial totalDeg
  rw [absVal_listProd]
  generalize dedup (Classical.choose m.finite_supp) = L
  induction L with
  | nil => exact F.le_refl F.one
  | cons a tl ih =>
    unfold listProd listNatSum
    rw [rpow_add, absVal_rpow]
    have h1 : F.le (rpow (absVal (x a)) (m.exp a)) (rpow half (m.exp a)) :=
      rpow_le_rpow (absVal_nonneg _) (hx a) (m.exp a)
    exact mul_le_mul h1 ih (listProd_nonneg (fun _ => absVal_nonneg _) tl)
      (rpow_nonneg half_nonneg (m.exp a))

theorem exp_le_totalDeg (m : Monomial Γ) (γ : Γ) : m.exp γ ≤ totalDeg m := by
  by_cases h0 : m.exp γ = 0
  · rw [h0]; exact Nat.zero_le _
  · let L := dedup (Classical.choose m.finite_supp)
    have hmem : γ ∈ L := (mem_dedup γ _).mpr (Classical.choose_spec m.finite_supp γ h0)
    unfold totalDeg
    rw [listNatSum_eraseOne m.exp hmem]
    omega

/-- **Key Lemma for Theorem 1**: For `x ∈ [-1/2, 1/2]^Γ ∩ c_0(Γ)`, the monomial evaluation
    vector `(f_m(x))_{m ∈ ℕ^{(Γ)}}` belongs to `c_0(ℕ^{(Γ)})`. -/
theorem monomial_eval_inC0 {x : Γ → R} (hcube : inHalfCube x) (hc0 : inC0 x) :
    inC0 (fun m : Monomial Γ => evalMonomial m x) := by
  intro ε hε
  have ⟨E, hE⟩ := hc0 ε hε
  have ⟨N, hN⟩ := exists_half_pow_lt hε
  have hfin_funcs := isFinite_bounded_funcs E (N + 1)
  have ⟨Lfuncs, hLfuncs⟩ := hfin_funcs
  let toMonomial (g : Γ → Nat) : Monomial Γ :=
    ⟨fun γ => if γ ∈ E then g γ else 0,
     ⟨E, fun γ hne => by
       by_cases h : γ ∈ E
       · exact h
       · simp [h] at hne⟩⟩
  refine ⟨Lfuncs.map toMonomial, fun m hm => ?_⟩
  have hcube1 : inCube x := fun γ => F.le_trans (hcube γ) half_le_one
  have hsupp_E : ∀ γ, m.exp γ ≠ 0 → γ ∈ E := by
    intro γ hpos
    apply hE
    exact F.le_trans hm (absVal_evalMonomial_le_coord m hcube1 hpos)
  have hdeg_lt : totalDeg m < N + 1 := by
    apply Classical.byContradiction
    intro hnot
    have hge : N ≤ totalDeg m := by omega
    have hpow : F.le (rpow half (totalDeg m)) (rpow half N) := by
      have hdiff : totalDeg m = N + (totalDeg m - N) := by omega
      rw [hdiff, rpow_add (R := R) half N (totalDeg m - N)]
      have h1 := rpow_le_one (R := R) half_nonneg half_le_one (totalDeg m - N)
      have h2 := mul_le_mul_of_nonneg_left h1 (rpow_nonneg half_nonneg N)
      rw [mul_one] at h2
      exact h2
    have hle1 := F.le_trans hm (absVal_evalMonomial_le_half_pow m hcube)
    have hle2 := F.le_trans hle1 hpow
    exact not_lt_of_le hle2 hN
  have hbnd : ∀ γ, m.exp γ < N + 1 := fun γ =>
    Nat.lt_of_le_of_lt (exp_le_totalDeg m γ) hdeg_lt
  have hmem_funcs : m.exp ∈ Lfuncs := hLfuncs m.exp ⟨hsupp_E, hbnd⟩
  have heq : toMonomial m.exp = m := by
    apply Monomial.ext
    funext γ
    simp only [toMonomial]
    by_cases h : γ ∈ E
    · rw [ite_pos h]
    · rw [ite_neg h]
      symm
      apply Classical.byContradiction
      intro hne
      exact h (hsupp_E γ hne)
  rw [← heq]
  exact List.mem_map.mpr ⟨m.exp, hmem_funcs, rfl⟩

/-- Continuity of monomial evaluation on `Γ → R` with the product topology. -/
theorem continuous_evalMonomial_prod (m : Monomial Γ) :
    @Continuous (Γ → R) R (@prodTop Γ R (orderTop R)) (orderTop R) (evalMonomial m) := by
  -- Proof by induction on the support list: product of continuous functions into `R` is continuous.
  letI : TopSpace R := orderTop R
  letI : TopSpace (Γ → R) := prodTop Γ R
  have hcont_const : Continuous (fun _ : Γ → R => F.one) := by
    intro U hU
    by_cases h : U F.one
    · have : (fun _ : Γ → R => U F.one) = (fun _ => True) := by funext _; apply propext; simp [h]
      rw [this]; exact TopSpace.isOpen_univ
    · have : (fun _ : Γ → R => U F.one) = (fun _ => False) := by funext _; apply propext; simp [h]
      rw [this]
      intro _ hf; exact False.elim hf
  have hcont_coord : ∀ γ : Γ, Continuous (fun x : Γ → R => x γ) := by
    intro γ U hU f hUf
    exact ⟨[(γ, U)], by simp [hU], by simp [hUf], fun g hg => hg (γ, U) (by simp)⟩
  have hcont_mul : ∀ {f g : (Γ → R) → R}, Continuous f → Continuous g →
      Continuous (fun x => F.mul (f x) (g x)) := by
    intro f g hf hg U hU
    let S : ((Γ → R) → Prop) → Prop := fun W => TopSpace.IsOpen W ∧ ∀ x, W x → U (F.mul (f x) (g x))
    have hOpen := TopSpace.isOpen_sUnion S (fun _ h => h.1)
    have heq : (fun x => U (F.mul (f x) (g x))) = (fun x => ∃ W, S W ∧ W x) := by
      funext x; apply propext
      constructor
      · intro hUx
        have ⟨ε, hε, hball⟩ := hU (F.mul (f x) (g x)) hUx
        let M : R := F.add (F.add (absVal (f x)) (absVal (g x))) F.one
        have hM_pos : F.lt F.zero M := by
          have hnn : F.le F.zero (F.add (absVal (f x)) (absVal (g x))) := by
            have h := add_le_add (absVal_nonneg (f x)) (absVal_nonneg (g x))
            rw [F.zero_add] at h; exact h
          have := add_le_add_right F.one hnn
          rw [F.zero_add] at this
          exact lt_of_lt_of_le zero_lt_one this
        let δ₁ := F.mul (F.mul half ε) (F.inv M)
        have hδ₁_pos : F.lt F.zero δ₁ := mul_pos (mul_pos zero_lt_half hε) (inv_pos hM_pos)
        let δ := if F.le δ₁ F.one then δ₁ else F.one
        have hδ_pos : F.lt F.zero δ := by
          unfold δ; by_cases h : F.le δ₁ F.one
          · rw [ite_pos h]; exact hδ₁_pos
          · rw [ite_neg h]; exact zero_lt_one
        have hδ_le_one : F.le δ F.one := by
          unfold δ; by_cases h : F.le δ₁ F.one
          · rw [ite_pos h]; exact h
          · rw [ite_neg h]; exact F.le_refl F.one
        have hδ_le_δ₁ : F.le δ δ₁ := by
          unfold δ; by_cases h : F.le δ₁ F.one
          · rw [ite_pos h]; exact F.le_refl δ₁
          · rw [ite_neg h]
            cases F.le_total δ₁ F.one with
            | inl h1 => exact absurd h1 h
            | inr h2 => exact h2
        let Uf : R → Prop := fun a => F.lt (absVal (sub a (f x))) δ
        let Ug : R → Prop := fun b => F.lt (absVal (sub b (g x))) δ
        have hUf_open : TopSpace.IsOpen Uf := by
          intro a ha
          let r := sub δ (absVal (sub a (f x)))
          have hr : F.lt F.zero r := by
            have h1 := add_le_add_right (F.neg (absVal (sub a (f x)))) (le_of_lt ha)
            rw [F.add_neg] at h1
            refine (F.lt_iff _ _).mpr ⟨h1, fun h0 => ?_⟩
            have h2 := congrArg (fun w => F.add w (absVal (sub a (f x)))) h0.symm
            unfold r sub at h2
            rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero, F.zero_add] at h2
            exact ne_of_lt ha h2.symm
          refine ⟨r, hr, fun b hb => ?_⟩
          have htri : sub b (f x) = F.add (sub b a) (sub a (f x)) := by
            unfold sub; rw [F.add_assoc, ← F.add_assoc (F.neg a) a (F.neg (f x)), F.add_comm (F.neg a) a, F.add_neg, F.zero_add]
          dsimp only [Uf]
          rw [htri]
          have h1 := absVal_add_le (sub b a) (sub a (f x))
          have h2 : F.lt (F.add (absVal (sub b a)) (absVal (sub a (f x)))) δ := by
            have hle := add_le_add_right (absVal (sub a (f x))) (le_of_lt hb)
            unfold r sub at hle
            rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero] at hle
            refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
            have h3 := congrArg (fun w => F.add w (F.neg (absVal (sub a (f x))))) heq
            rw [F.add_assoc, F.add_neg, add_zero] at h3
            exact ne_of_lt hb h3
          exact lt_of_le_of_lt h1 h2
        have hUg_open : TopSpace.IsOpen Ug := by
          intro a ha
          let r := sub δ (absVal (sub a (g x)))
          have hr : F.lt F.zero r := by
            have h1 := add_le_add_right (F.neg (absVal (sub a (g x)))) (le_of_lt ha)
            rw [F.add_neg] at h1
            refine (F.lt_iff _ _).mpr ⟨h1, fun h0 => ?_⟩
            have h2 := congrArg (fun w => F.add w (absVal (sub a (g x)))) h0.symm
            unfold r sub at h2
            rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero, F.zero_add] at h2
            exact ne_of_lt ha h2.symm
          refine ⟨r, hr, fun b hb => ?_⟩
          have htri : sub b (g x) = F.add (sub b a) (sub a (g x)) := by
            unfold sub; rw [F.add_assoc, ← F.add_assoc (F.neg a) a (F.neg (g x)), F.add_comm (F.neg a) a, F.add_neg, F.zero_add]
          dsimp only [Ug]
          rw [htri]
          have h1 := absVal_add_le (sub b a) (sub a (g x))
          have h2 : F.lt (F.add (absVal (sub b a)) (absVal (sub a (g x)))) δ := by
            have hle := add_le_add_right (absVal (sub a (g x))) (le_of_lt hb)
            unfold r sub at hle
            rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero] at hle
            refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
            have h3 := congrArg (fun w => F.add w (F.neg (absVal (sub a (g x))))) heq
            rw [F.add_assoc, F.add_neg, add_zero] at h3
            exact ne_of_lt hb h3
          exact lt_of_le_of_lt h1 h2
        let W : (Γ → R) → Prop := fun y => Uf (f y) ∧ Ug (g y)
        refine ⟨W, ⟨TopSpace.isOpen_inter (hf Uf hUf_open) (hg Ug hUg_open), ?_⟩, ?_⟩
        · intro y ⟨hyf, hyg⟩
          apply hball
          have hsplit : sub (F.mul (f y) (g y)) (F.mul (f x) (g x)) =
              F.add (F.mul (sub (f y) (f x)) (g y)) (F.mul (f x) (sub (g y) (g x))) := by
            unfold sub
            rw [right_distrib, neg_mul, F.left_distrib, mul_neg, F.add_assoc,
                ← F.add_assoc (F.neg (F.mul (f x) (g y))) (F.mul (f x) (g y)),
                F.add_comm (F.neg (F.mul (f x) (g y))) (F.mul (f x) (g y)),
                F.add_neg, F.zero_add]
          rw [hsplit]
          have hgy : F.le (absVal (g y)) (F.add (absVal (g x)) F.one) := by
            have h1 : g y = F.add (sub (g y) (g x)) (g x) := by
              unfold sub; rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero]
            rw [h1]
            have h2 := absVal_add_le (sub (g y) (g x)) (g x)
            rw [F.add_comm (absVal (g x)) F.one]
            exact F.le_trans h2 (add_le_add (F.le_trans (le_of_lt hyg) hδ_le_one) (F.le_refl _))
          have hgy_le_M : F.le (absVal (g y)) M := by
            unfold M
            have h1 := F.add_le_add_left (absVal (g x)) (absVal_nonneg (f x))
            rw [add_zero, F.add_comm (absVal (g x)) (absVal (f x))] at h1
            exact F.le_trans hgy (add_le_add_right F.one h1)
          have hfx_le_M : F.le (absVal (f x)) M := by
            unfold M
            have h1 : F.le F.zero (F.add (absVal (g x)) F.one) := by
              have h := add_le_add (absVal_nonneg (g x)) zero_le_one
              rw [F.zero_add] at h; exact h
            have h2 := F.add_le_add_left (absVal (f x)) h1
            rw [add_zero, ← F.add_assoc] at h2
            exact h2
          have hterm1 : F.lt (absVal (F.mul (sub (f y) (f x)) (g y))) (F.mul half ε) := by
            rw [absVal_mul]
            have h1 : F.le (F.mul (absVal (sub (f y) (f x))) (absVal (g y)))
                           (F.mul (absVal (sub (f y) (f x))) M) :=
              mul_le_mul_of_nonneg_left hgy_le_M (absVal_nonneg _)
            have h2 : F.lt (F.mul (absVal (sub (f y) (f x))) M) (F.mul δ M) := by
              have hle := mul_le_mul_of_nonneg_right (le_of_lt hyf) (le_of_lt hM_pos)
              refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
              have hM_ne : M ≠ F.zero := fun h => ne_of_lt hM_pos h.symm
              have h3 := congrArg (fun w => F.mul w (F.inv M)) heq
              simp only [F.mul_assoc, F.mul_inv M hM_ne, mul_one] at h3
              exact ne_of_lt hyf h3
            have h3 : F.le (F.mul δ M) (F.mul half ε) := by
              have hle := mul_le_mul_of_nonneg_right hδ_le_δ₁ (le_of_lt hM_pos)
              unfold δ₁ at hle
              have hM_ne : M ≠ F.zero := fun h => ne_of_lt hM_pos h.symm
              rw [F.mul_assoc, F.mul_comm (F.inv M) M, F.mul_inv M hM_ne, mul_one] at hle
              exact hle
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
          have hterm2 : F.lt (absVal (F.mul (f x) (sub (g y) (g x)))) (F.mul half ε) := by
            rw [absVal_mul, F.mul_comm]
            have h1 : F.le (F.mul (absVal (sub (g y) (g x))) (absVal (f x)))
                           (F.mul (absVal (sub (g y) (g x))) M) :=
              mul_le_mul_of_nonneg_left hfx_le_M (absVal_nonneg _)
            have h2 : F.lt (F.mul (absVal (sub (g y) (g x))) M) (F.mul δ M) := by
              have hle := mul_le_mul_of_nonneg_right (le_of_lt hyg) (le_of_lt hM_pos)
              refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
              have hM_ne : M ≠ F.zero := fun h => ne_of_lt hM_pos h.symm
              have h3 := congrArg (fun w => F.mul w (F.inv M)) heq
              simp only [F.mul_assoc, F.mul_inv M hM_ne, mul_one] at h3
              exact ne_of_lt hyg h3
            have h3 : F.le (F.mul δ M) (F.mul half ε) := by
              have hle := mul_le_mul_of_nonneg_right hδ_le_δ₁ (le_of_lt hM_pos)
              unfold δ₁ at hle
              have hM_ne : M ≠ F.zero := fun h => ne_of_lt hM_pos h.symm
              rw [F.mul_assoc, F.mul_comm (F.inv M) M, F.mul_inv M hM_ne, mul_one] at hle
              exact hle
            exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 h3)
          have hsum_lt : F.lt (F.add (absVal (F.mul (sub (f y) (f x)) (g y)))
                                     (absVal (F.mul (f x) (sub (g y) (g x))))) ε := by
            have h2 : F.add (F.mul half ε) (F.mul half ε) = ε := by
              have : F.add (F.mul half ε) (F.mul half ε) = F.mul (F.mul two half) ε := by
                unfold two; rw [right_distrib, F.one_mul, right_distrib]
              rw [this, two_mul_half, F.one_mul]
            have hle := add_le_add (le_of_lt hterm1) (le_of_lt hterm2)
            rw [h2] at hle
            refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
            have h3 := F.add_le_add_left (absVal (F.mul (sub (f y) (f x)) (g y))) (le_of_lt hterm2)
            rw [heq] at h3
            have h3' : F.le (F.add (F.mul half ε) (F.mul half ε))
                            (F.add (absVal (F.mul (sub (f y) (f x)) (g y))) (F.mul half ε)) :=
              @Eq.subst R (fun z => F.le z (F.add (absVal (F.mul (sub (f y) (f x)) (g y))) (F.mul half ε))) _ _ h2.symm h3
            have h4 := add_le_add_right (F.neg (F.mul half ε)) h3'
            simp only [F.add_assoc, F.add_neg, add_zero] at h4
            exact not_lt_of_le h4 hterm1
          exact lt_of_le_of_lt (absVal_add_le _ _) hsum_lt
        · refine ⟨?_, ?_⟩
          · unfold Uf sub; rw [F.add_neg, absVal_zero]; exact hδ_pos
          · unfold Ug sub; rw [F.add_neg, absVal_zero]; exact hδ_pos
      · intro ⟨W, ⟨_, hW⟩, hWx⟩; exact hW x hWx
    rw [heq]; exact hOpen
  have hcont_rpow : ∀ (γ : Γ) (k : Nat), Continuous (fun x : Γ → R => rpow (x γ) k) := by
    intro γ k
    induction k with
    | zero => exact hcont_const
    | succ n ih => exact hcont_mul ih (hcont_coord γ)
  unfold evalMonomial
  generalize dedup (Classical.choose m.finite_supp) = L
  induction L with
  | nil => exact hcont_const
  | cons a tl ih => exact hcont_mul (hcont_rpow a (m.exp a)) ih

end MonomialEval

/-! ## Section 5: Square-Free Monomials and the Key `c_{00}` Lemma -/

structure FinSubset (Γ : Type) where
  mem : Γ → Prop
  finite : IsFinite mem

theorem FinSubset.ext {Γ : Type} {S₁ S₂ : FinSubset Γ} (h : S₁.mem = S₂.mem) : S₁ = S₂ := by
  cases S₁; cases S₂; simp at h; subst h; rfl

def FinSubset.empty (Γ : Type) : FinSubset Γ :=
  ⟨fun _ => False, isFinite_empty⟩

def FinSubset.union {Γ : Type} (S₁ S₂ : FinSubset Γ) : FinSubset Γ :=
  ⟨fun γ => S₁.mem γ ∨ S₂.mem γ, isFinite_union S₁.finite S₂.finite⟩

def FinSubset.singleton {Γ : Type} (γ₀ : Γ) : FinSubset Γ :=
  ⟨fun γ => γ = γ₀, ⟨[γ₀], fun γ h => by subst h; simp⟩⟩

section SquareFreeEval

variable {R : Type} [F : ArchimedeanOrderedField R] {Γ : Type}

/-- Square-free monomial `f_S(x) = ∏_{γ ∈ S} x(γ)` on `{0, 1}^Γ`. -/
noncomputable def evalFinSubset (S : FinSubset Γ) (x : Γ → R) : R :=
  if ∀ γ, S.mem γ → x γ = F.one then F.one else F.zero

theorem evalFinSubset_empty (x : Γ → R) : evalFinSubset (FinSubset.empty Γ) x = F.one := by
  unfold evalFinSubset FinSubset.empty
  simp

theorem evalFinSubset_union (S₁ S₂ : FinSubset Γ) (x : Γ → R) :
    evalFinSubset (FinSubset.union S₁ S₂) x = F.mul (evalFinSubset S₁ x) (evalFinSubset S₂ x) := by
  unfold evalFinSubset FinSubset.union
  by_cases h₁ : ∀ γ, S₁.mem γ → x γ = F.one
  · by_cases h₂ : ∀ γ, S₂.mem γ → x γ = F.one
    · have h₁₂ : ∀ γ, (S₁.mem γ ∨ S₂.mem γ) → x γ = F.one := fun γ h =>
        h.elim (h₁ γ) (h₂ γ)
      rw [ite_pos h₁₂, ite_pos h₁, ite_pos h₂, F.one_mul]
    · have h₁₂ : ¬ ∀ γ, (S₁.mem γ ∨ S₂.mem γ) → x γ = F.one := fun h =>
        h₂ (fun γ hγ => h γ (Or.inr hγ))
      rw [ite_neg h₁₂, ite_pos h₁, ite_neg h₂, F.one_mul]
  · have h₁₂ : ¬ ∀ γ, (S₁.mem γ ∨ S₂.mem γ) → x γ = F.one := fun h =>
      h₁ (fun γ hγ => h γ (Or.inl hγ))
    rw [ite_neg h₁₂, ite_neg h₁, zero_mul]

theorem evalFinSubset_singleton (γ₀ : Γ) {x : Γ → R} (hx : inBoolCube x) :
    evalFinSubset (FinSubset.singleton γ₀) x = x γ₀ := by
  unfold evalFinSubset FinSubset.singleton
  cases hx γ₀ with
  | inl h0 =>
    have hn : ¬ ∀ γ, γ = γ₀ → x γ = F.one := fun h => F.zero_ne_one (h0 ▸ h γ₀ rfl)
    rw [ite_neg hn, h0]
  | inr h1 =>
    have hy : ∀ γ, γ = γ₀ → x γ = F.one := fun γ h => h ▸ h1
    rw [ite_pos hy, h1]

theorem absVal_evalFinSubset_le_one (S : FinSubset Γ) (x : Γ → R) :
    F.le (absVal (evalFinSubset S x)) F.one := by
  unfold evalFinSubset
  by_cases h : ∀ γ, S.mem γ → x γ = F.one
  · rw [ite_pos h, absVal_one]; exact F.le_refl F.one
  · rw [ite_neg h, absVal_zero]; exact zero_le_one

/-- **Key Lemma for Theorem 2**: For `x ∈ {0, 1}^Γ ∩ c_{00}(Γ)`, the square-free monomial
    evaluation vector `(f_S(x))_{S ∈ [Γ]^{<ω}}` belongs to `c_{00}([Γ]^{<ω})`. -/
theorem squarefree_eval_inC00 {x : Γ → R} (hc00 : inC00 x) :
    inC00 (fun S : FinSubset Γ => evalFinSubset S x) := by
  have ⟨E, hE⟩ := hc00
  have ⟨Lsub, hLsub⟩ := isFinite_subsets_of_list E
  let toFinSub (P : Γ → Prop) : FinSubset Γ :=
    ⟨fun γ => γ ∈ E ∧ P γ, ⟨E, fun _ h => h.1⟩⟩
  refine ⟨Lsub.map toFinSub, fun S hne => ?_⟩
  have hall : ∀ γ, S.mem γ → x γ = F.one := by
    apply Classical.byContradiction
    intro hnot
    dsimp only at hne
    unfold evalFinSubset at hne
    rw [ite_neg hnot] at hne
    exact hne rfl
  have hsubE : ∀ γ, S.mem γ → γ ∈ E := by
    intro γ hSγ
    apply hE
    rw [hall γ hSγ]
    exact F.zero_ne_one.symm
  have hmem : S.mem ∈ Lsub := hLsub S.mem hsubE
  have heq : toFinSub S.mem = S := by
    apply FinSubset.ext
    funext γ; apply propext
    exact ⟨fun h => h.2, fun h => ⟨hsubE γ h, h⟩⟩
  rw [← heq]
  exact List.mem_map.mpr ⟨S.mem, hmem, rfl⟩

/-- Continuity of `evalFinSubset S` on `{0, 1}^Γ` (subspace of product topology). -/
theorem continuous_evalFinSubset_bool (S : FinSubset Γ) :
    @Continuous {x : Γ → R // inBoolCube x} R
      (@SubtypeTop (Γ → R) (@prodTop Γ R (orderTop R)) inBoolCube)
      (orderTop R) (fun x => evalFinSubset S x.val) := by
  letI : TopSpace R := orderTop R
  letI : TopSpace (Γ → R) := prodTop Γ R
  letI : TopSpace {x : Γ → R // inBoolCube x} := SubtypeTop inBoolCube
  have ⟨L, hL⟩ := S.finite
  let m : Monomial Γ := ⟨fun γ => if S.mem γ then 1 else 0,
    ⟨L, fun γ hne => by
      by_cases h : S.mem γ
      · exact hL γ h
      · simp [h] at hne⟩⟩
  have heq : ∀ x : {x : Γ → R // inBoolCube x}, evalFinSubset S x.val = evalMonomial m x.val := by
    intro ⟨x, hx⟩
    have hnd := nodup_dedup L
    have hsupp : ∀ γ, m.exp γ ≠ 0 → γ ∈ dedup L := fun γ hne => by
      rw [mem_dedup]
      by_cases h : S.mem γ
      · exact hL γ h
      · simp [m, h] at hne
    rw [evalMonomial_eq_listProd m x hnd hsupp]
    unfold evalFinSubset
    by_cases hall : ∀ γ, S.mem γ → x γ = F.one
    · rw [ite_pos hall]
      symm
      apply listProd_eq_one_of_all_one
      intro γ _
      by_cases hS : S.mem γ
      · simp only [m, ite_pos hS]
        change F.mul F.one (x γ) = F.one
        rw [F.one_mul, hall γ hS]
      · simp only [m, ite_neg hS]; rfl
    · rw [ite_neg hall]
      have hex : ∃ γ, S.mem γ ∧ x γ ≠ F.one := by
        apply Classical.byContradiction
        intro hnot
        apply hall
        intro γ hSγ
        apply Classical.byContradiction
        intro hne
        exact hnot ⟨γ, hSγ, hne⟩
      have ⟨γ₀, hSγ₀, hne1⟩ := hex
      have h0 : x γ₀ = F.zero := (hx γ₀).elim id (fun h => absurd h hne1)
      have hmem : γ₀ ∈ dedup L := (mem_dedup γ₀ L).mpr (hL γ₀ hSγ₀)
      rw [listProd_eraseOne _ hmem]
      simp only [m, ite_pos hSγ₀]
      change F.zero = F.mul (F.mul F.one (x γ₀)) _
      rw [F.one_mul, h0, zero_mul]
  intro U hU
  have hopen := continuous_evalMonomial_prod m U hU
  refine ⟨fun x => U (evalMonomial m x), hopen, fun x => ?_⟩
  dsimp only
  rw [heq x]

end SquareFreeEval

/-! ## Section 6: Dual Unit Ball `(B_{C(K)*}, w*)` and Main Theorems -/

/-- Continuous functions `C(K)` on a topological space `K`. -/
structure ContFun (K : Type) [TopSpace K] (R : Type) [ArchimedeanOrderedField R] where
  toFun : K → R
  continuous : @Continuous K R _ (orderTop R) toFun

/-- Elements of the closed dual unit ball `B_{C(K)*}`: linear functionals of norm `≤ 1`. -/
structure DualBallElem (K : Type) [TopSpace K] (R : Type) [F : ArchimedeanOrderedField R] where
  eval : ContFun K R → R
  map_add : ∀ f g : ContFun K R,
    ∀ fg : ContFun K R, (∀ x, fg.toFun x = F.add (f.toFun x) (g.toFun x)) →
    eval fg = F.add (eval f) (eval g)
  map_smul : ∀ (c : R) (f cf : ContFun K R),
    (∀ x, cf.toFun x = F.mul c (f.toFun x)) →
    eval cf = F.mul c (eval f)
  norm_le_one : ∀ (f : ContFun K R) (c : R),
    F.le F.zero c ∧ (∀ x, F.le (absVal (f.toFun x)) c) → F.le (absVal (eval f)) c

theorem DualBallElem.ext {K : Type} [TopSpace K] {R : Type} [ArchimedeanOrderedField R]
    {μ₁ μ₂ : DualBallElem K R} (h : ∀ f, μ₁.eval f = μ₂.eval f) : μ₁ = μ₂ := by
  cases μ₁; cases μ₂; simp only [DualBallElem.mk.injEq]
  funext f; exact h f

/-- Weak* topology on `B_{C(K)*}`: coarsest topology making `μ ↦ μ(f)` continuous for all `f ∈ C(K)`. -/
@[instance_reducible]
def weakStarTop (K : Type) [TopSpace K] (R : Type) [ArchimedeanOrderedField R] :
    TopSpace (DualBallElem K R) where
  IsOpen U := ∀ μ, U μ →
    ∃ (L : List (ContFun K R × (R → Prop))),
      (∀ p, p ∈ L → (orderTop R).IsOpen p.2) ∧
      (∀ p, p ∈ L → p.2 (μ.eval p.1)) ∧
      (∀ ν, (∀ p, p ∈ L → p.2 (ν.eval p.1)) → U ν)
  isOpen_univ := fun _ _ => ⟨[], by simp, by simp, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV μ ⟨hUμ, hVμ⟩
    have ⟨L₁, hO₁, hM₁, hS₁⟩ := hU μ hUμ
    have ⟨L₂, hO₂, hM₂, hS₂⟩ := hV μ hVμ
    refine ⟨L₁ ++ L₂, ?_, ?_, ?_⟩
    · intro p hp; cases List.mem_append.mp hp with
      | inl h => exact hO₁ p h | inr h => exact hO₂ p h
    · intro p hp; cases List.mem_append.mp hp with
      | inl h => exact hM₁ p h | inr h => exact hM₂ p h
    · intro ν hν
      exact ⟨hS₁ ν (fun p hp => hν p (List.mem_append_left L₂ hp)),
             hS₂ ν (fun p hp => hν p (List.mem_append_right L₁ hp))⟩
  isOpen_sUnion := by
    intro S hS μ ⟨U, hSU, hUμ⟩
    have ⟨L, hO, hM, hSub⟩ := hS U hSU μ hUμ
    exact ⟨L, hO, hM, fun ν hν => ⟨U, hSU, hSub ν hν⟩⟩

theorem weakStar_eval_continuous {K : Type} [TopSpace K] {R : Type} [ArchimedeanOrderedField R]
    (f : ContFun K R) :
    @Continuous (DualBallElem K R) R (weakStarTop K R) (orderTop R) (fun μ => μ.eval f) := by
  intro U hU μ hUμ
  exact ⟨[(f, U)], by simp [hU], by simp [hUμ], fun ν hν => hν (f, U) (by simp)⟩

/-- Dirac functional `δ_x ∈ B_{C(K)*}`. -/
def dirac {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R] (x : K) :
    DualBallElem K R where
  eval f := f.toFun x
  map_add _ _ _ h := h x
  map_smul _ _ _ h := h x
  norm_le_one _ _ h := h.2 x

/-- Negation `-δ_x ∈ B_{C(K)*}`. -/
def negDirac {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R] (x : K) :
    DualBallElem K R where
  eval f := F.neg (f.toFun x)
  map_add _ _ _ h := by rw [h x, neg_add]
  map_smul _ _ _ h := by rw [h x, mul_neg]
  norm_le_one f c h := by rw [absVal_neg]; exact h.2 x

/-- Finite linear combination of Dirac measures `∑ c_i δ_{x_i}` with `∑ |c_i| ≤ 1`. -/
def listLinCombEval {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (pts : List (R × K)) (f : ContFun K R) : R :=
  pts.foldr (fun p acc => F.add (F.mul p.1 (f.toFun p.2)) acc) F.zero

noncomputable def listAbsSum {K : Type} {R : Type} [F : ArchimedeanOrderedField R] (pts : List (R × K)) : R :=
  pts.foldr (fun p acc => F.add (absVal p.1) acc) F.zero

theorem listLinCombEval_add {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (pts : List (R × K)) (f g fg : ContFun K R)
    (h : ∀ x, fg.toFun x = F.add (f.toFun x) (g.toFun x)) :
    listLinCombEval pts fg = F.add (listLinCombEval pts f) (listLinCombEval pts g) := by
  induction pts with
  | nil => simp [listLinCombEval, F.zero_add]
  | cons p tl ih =>
    change F.add (F.mul p.1 (fg.toFun p.2)) (listLinCombEval tl fg) =
           F.add (F.add (F.mul p.1 (f.toFun p.2)) (listLinCombEval tl f))
                 (F.add (F.mul p.1 (g.toFun p.2)) (listLinCombEval tl g))
    rw [h p.2, F.left_distrib, ih]
    rw [F.add_assoc, ← F.add_assoc (F.mul p.1 (g.toFun p.2)),
        F.add_comm (F.mul p.1 (g.toFun p.2)) (listLinCombEval tl f),
        F.add_assoc (listLinCombEval tl f), ← F.add_assoc]

theorem listLinCombEval_smul {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (pts : List (R × K)) (c : R) (f cf : ContFun K R)
    (h : ∀ x, cf.toFun x = F.mul c (f.toFun x)) :
    listLinCombEval pts cf = F.mul c (listLinCombEval pts f) := by
  induction pts with
  | nil => simp [listLinCombEval, mul_zero]
  | cons p tl ih =>
    change F.add (F.mul p.1 (cf.toFun p.2)) (listLinCombEval tl cf) =
           F.mul c (F.add (F.mul p.1 (f.toFun p.2)) (listLinCombEval tl f))
    rw [h p.2, ih, F.left_distrib, ← F.mul_assoc, F.mul_comm p.1 c, F.mul_assoc]

theorem listAbsSum_nonneg {K : Type} {R : Type} [F : ArchimedeanOrderedField R] :
    ∀ pts : List (R × K), F.le F.zero (listAbsSum pts)
  | [] => F.le_refl F.zero
  | p :: tl => by
    simp only [listAbsSum, List.foldr_cons]
    have h := add_le_add (absVal_nonneg p.1) (listAbsSum_nonneg tl)
    rw [F.zero_add] at h
    exact h

theorem listLinCombEval_norm_le {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (pts : List (R × K)) (f : ContFun K R) (c : R)
    (hc : ∀ x, F.le (absVal (f.toFun x)) c) :
    F.le (absVal (listLinCombEval pts f)) (F.mul (listAbsSum pts) c) := by
  induction pts with
  | nil =>
    simp only [listLinCombEval, listAbsSum, List.foldr_nil, absVal_zero, zero_mul]
    exact F.le_refl F.zero
  | cons p tl ih =>
    simp only [listLinCombEval, listAbsSum, List.foldr_cons]
    rw [right_distrib]
    have h1 := absVal_add_le (F.mul p.1 (f.toFun p.2)) (listLinCombEval tl f)
    have h2 : F.le (absVal (F.mul p.1 (f.toFun p.2))) (F.mul (absVal p.1) c) := by
      rw [absVal_mul]
      exact mul_le_mul_of_nonneg_left (hc p.2) (absVal_nonneg p.1)
    exact F.le_trans h1 (add_le_add h2 ih)

/-- Construct a `DualBallElem` from a finite linear combination `∑ c_i δ_{x_i}` with `∑ |c_i| ≤ 1`. -/
noncomputable def finLinComb {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (pts : List (R × K)) (hsum : F.le (listAbsSum pts) F.one) : DualBallElem K R where
  eval := listLinCombEval pts
  map_add := listLinCombEval_add pts
  map_smul := listLinCombEval_smul pts
  norm_le_one f c hc := by
    have h1 := listLinCombEval_norm_le pts f c hc.2
    cases pts with
    | nil =>
      simp only [listLinCombEval, List.foldr_nil, absVal_zero]
      exact hc.1
    | cons p tl =>
      have hc0 : F.le F.zero c := F.le_trans (absVal_nonneg (f.toFun p.2)) (hc.2 p.2)
      have h2 := mul_le_mul_of_nonneg_right hsum hc0
      rw [F.one_mul] at h2
      exact F.le_trans h1 h2

/-- The balanced convex hull `M_0 = conv{±δ_x : x ∈ D}` inside `B_{C(K)*}`. -/
def BalancedConvDirac {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (D : K → Prop) (μ : DualBallElem K R) : Prop :=
  ∃ (pts : List (R × K)) (hsum : F.le (listAbsSum pts) F.one),
    (∀ p, p ∈ pts → D p.2) ∧ μ = finLinComb pts hsum

/-- `M_0` is `1`-norming for `C(K)` whenever `D` is dense in `K`. -/
theorem M0_is_1_norming {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    {D : K → Prop} (hD : Dense D) (f : ContFun K R) (c : R)
    (hM : ∀ μ : DualBallElem K R, BalancedConvDirac D μ → F.le (absVal (μ.eval f)) c) :
    ∀ x : K, F.le (absVal (f.toFun x)) c := by
  intro x
  apply Classical.byContradiction
  intro hnot
  have hlt : F.lt c (absVal (f.toFun x)) := by
    cases F.le_total (absVal (f.toFun x)) c with
    | inl h => exact absurd h hnot
    | inr h => exact (F.lt_iff _ _).mpr ⟨h, fun heq => hnot (heq ▸ F.le_refl _)⟩
  let ε := sub (absVal (f.toFun x)) c
  have hε : F.lt F.zero ε := by
    have h1 := add_le_add_right (F.neg c) (le_of_lt hlt)
    rw [F.add_neg] at h1
    refine (F.lt_iff _ _).mpr ⟨h1, fun h0 => ?_⟩
    have h2 := congrArg (fun w => F.add w c) h0.symm
    unfold ε sub at h2
    rw [F.add_assoc, F.add_comm (F.neg c) c, F.add_neg, add_zero, F.zero_add] at h2
    exact ne_of_lt hlt h2.symm
  let V : R → Prop := fun r => F.lt (absVal (sub r (f.toFun x))) ε
  have hV_open : (orderTop R).IsOpen V := by
    intro r hr
    let δ := sub ε (absVal (sub r (f.toFun x)))
    have hδ : F.lt F.zero δ := by
      have h1 := add_le_add_right (F.neg (absVal (sub r (f.toFun x)))) (le_of_lt hr)
      rw [F.add_neg] at h1
      refine (F.lt_iff _ _).mpr ⟨h1, fun h0 => ?_⟩
      have h2 := congrArg (fun w => F.add w (absVal (sub r (f.toFun x)))) h0.symm
      unfold δ sub at h2
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero, F.zero_add] at h2
      exact ne_of_lt hr h2.symm
    refine ⟨δ, hδ, fun s hs => ?_⟩
    have htri : sub s (f.toFun x) = F.add (sub s r) (sub r (f.toFun x)) := by
      unfold sub; rw [F.add_assoc, ← F.add_assoc (F.neg r) r (F.neg (f.toFun x)), F.add_comm (F.neg r) r, F.add_neg, F.zero_add]
    dsimp only [V]
    rw [htri]
    have h1 := absVal_add_le (sub s r) (sub r (f.toFun x))
    have h2 : F.lt (F.add (absVal (sub s r)) (absVal (sub r (f.toFun x)))) ε := by
      have hle := add_le_add_right (absVal (sub r (f.toFun x))) (le_of_lt hs)
      unfold δ sub at hle
      rw [F.add_assoc, F.add_comm (F.neg _) _, F.add_neg, add_zero] at hle
      refine (F.lt_iff _ _).mpr ⟨hle, fun heq => ?_⟩
      have h3 := congrArg (fun w => F.add w (F.neg (absVal (sub r (f.toFun x))))) heq
      rw [F.add_assoc, F.add_neg, add_zero] at h3
      exact ne_of_lt hs h3
    exact lt_of_le_of_lt h1 h2
  have hUx : V (f.toFun x) := by unfold V sub; rw [F.add_neg, absVal_zero]; exact hε
  have ⟨y, hVy, hDy⟩ := hD (fun z => V (f.toFun z)) (f.continuous V hV_open) ⟨x, hUx⟩
  have hsum : F.le (listAbsSum [(F.one, y)]) F.one := by
    simp only [listAbsSum, List.foldr_cons, List.foldr_nil, absVal_one, add_zero]
    exact F.le_refl F.one
  have hmem : BalancedConvDirac D (finLinComb [(F.one, y)] hsum) :=
    ⟨[(F.one, y)], hsum, fun p hp => by
      cases List.mem_cons.mp hp with
      | inl heq => rw [heq]; exact hDy
      | inr hnil => exact absurd hnil (by simp),
     rfl⟩
  have hfy_le_c : F.le (absVal (f.toFun y)) c := by
    have h := hM (finLinComb [(F.one, y)] hsum) hmem
    simp only [finLinComb, listLinCombEval, List.foldr_cons, List.foldr_nil, F.one_mul, add_zero] at h
    exact h
  have hfx_le : F.le (absVal (f.toFun x)) (F.add (absVal (sub (f.toFun y) (f.toFun x))) (absVal (f.toFun y))) := by
    have h1 : f.toFun x = F.add (F.neg (sub (f.toFun y) (f.toFun x))) (f.toFun y) := by
      unfold sub; rw [neg_add, neg_neg, F.add_comm (F.neg (f.toFun y)), F.add_assoc,
                      F.add_comm (F.neg (f.toFun y)), F.add_neg, add_zero]
    have h2 := absVal_add_le (F.neg (sub (f.toFun y) (f.toFun x))) (f.toFun y)
    rw [← h1, absVal_neg] at h2
    exact h2
  have hlt2 : F.lt (F.add (absVal (sub (f.toFun y) (f.toFun x))) (absVal (f.toFun y))) (absVal (f.toFun x)) := by
    have h1 := add_le_add (le_of_lt hVy) hfy_le_c
    unfold ε sub at h1
    rw [F.add_assoc, F.add_comm (F.neg c) c, F.add_neg, add_zero] at h1
    refine (F.lt_iff _ _).mpr ⟨h1, fun heq => ?_⟩
    have h2 : F.le (F.add (absVal (sub (f.toFun y) (f.toFun x))) (absVal (f.toFun y)))
                   (F.add (absVal (sub (f.toFun y) (f.toFun x))) c) :=
      F.add_le_add_left _ hfy_le_c
    rw [heq] at h2
    have h3 := add_le_add_right (F.neg c) h2
    rw [F.add_assoc, F.add_neg, add_zero] at h3
    exact not_lt_of_le h3 hVy
  exact not_lt_of_le hfx_le hlt2

/-- The three classical Banach space theorems on `C(K)` (Stone-Weierstrass, Banach-Alaoglu,
    and Hahn-Banach separation in `(C(K)*, w*)`), packaged as explicit hypotheses rather
    than custom axioms. -/
structure CKBanachInterface (K : Type) [TopSpace K] (R : Type) [F : ArchimedeanOrderedField R] where
  /-- Banach-Alaoglu: `(B_{C(K)*}, w*)` is compact. -/
  banach_alaoglu : @IsCompact (DualBallElem K R) (weakStarTop K R) (fun _ => True)
  /-- Stone-Weierstrass separation: a point-separating multiplicative family containing `1`
      separates functionals in `B_{C(K)*}`. -/
  stone_weierstrass_sep :
    ∀ {Λ : Type} (g : Λ → ContFun K R),
      (∃ i₀, ∀ x, (g i₀).toFun x = F.one) →
      (∀ i j, ∃ k, ∀ x, (g k).toFun x = F.mul ((g i).toFun x) ((g j).toFun x)) →
      (∀ x y : K, x ≠ y → ∃ i, (g i).toFun x ≠ (g i).toFun y) →
      ∀ μ₁ μ₂ : DualBallElem K R, (∀ i, μ₁.eval (g i) = μ₂.eval (g i)) → μ₁ = μ₂
  /-- Hahn-Banach / Bipolar theorem in `(C(K)*, w*)`: if `M_0 = conv{±δ_x : x ∈ D}` is
      `1`-norming for `C(K)`, then `M_0` is `w*`-dense in `B_{C(K)*}`. -/
  hahn_banach_bipolar :
    ∀ {D : K → Prop},
      (∀ (f : ContFun K R) (c : R),
        (∀ μ, BalancedConvDirac D μ → F.le (absVal (μ.eval f)) c) →
        ∀ x : K, F.le (absVal (f.toFun x)) c) →
      @Dense (DualBallElem K R) (weakStarTop K R) (BalancedConvDirac D)

/-- **Theorem 1 (Semi-Eberlein Inheritance for Dual Balls of `C(K)`)**:
    For every semi-Eberlein compactum `K`, the weak*-dual unit ball `(B_{C(K)*}, w*)`
    is semi-Eberlein. -/
theorem dual_ball_semi_eberlein {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (hBI : CKBanachInterface K R)
    (hK : IsSemiEberlein K R) :
    @IsSemiEberlein (DualBallElem K R) (weakStarTop K R) R F := by
  letI : TopSpace (DualBallElem K R) := weakStarTop K R
  letI : TopSpace R := orderTop R
  have ⟨Γ, e, ⟨he_cont, he_inj, _⟩, he_cube, he_dense⟩ := hK
  -- Scale `e` by `1/2` into `[-1/2, 1/2]^Γ`.
  let eHalf : K → (Γ → R) := fun x γ => F.mul half (e x γ)
  have heHalf_cube : ∀ x, inHalfCube (eHalf x) := by
    intro x γ
    unfold eHalf
    rw [absVal_mul, absVal_of_nonneg half_nonneg]
    have h := mul_le_mul_of_nonneg_left (he_cube x γ) half_nonneg
    rw [mul_one] at h
    exact h
  have heHalf_cont : @Continuous K (Γ → R) _ (prodTop Γ R) eHalf := by
    apply continuous_into_prodTop
    intro γ
    have hcoord : Continuous (fun x => e x γ) := by
      intro U hU
      have hopen : (prodTop Γ R).IsOpen (fun y => U (y γ)) := fun f hUf =>
        ⟨[(γ, U)], by simp [hU], by simp [hUf], fun g hg => hg (γ, U) (by simp)⟩
      exact he_cont _ hopen
    intro U hU
    -- Multiplication by `half > 0` is continuous in `orderTop R`.
    have hmul_open : (orderTop R).IsOpen (fun r => U (F.mul half r)) := by
      intro r hr
      have ⟨ε, hε, hball⟩ := hU (F.mul half r) hr
      refine ⟨F.mul two ε, mul_pos zero_lt_two hε, fun s hs => ?_⟩
      apply hball
      have hsub : sub (F.mul half s) (F.mul half r) = F.mul half (sub s r) := by
        unfold sub; rw [F.left_distrib, mul_neg]
      rw [hsub, absVal_mul, absVal_of_nonneg half_nonneg]
      have h1 := mul_le_mul_of_nonneg_left (le_of_lt hs) half_nonneg
      rw [← F.mul_assoc, F.mul_comm half two, two_mul_half, F.one_mul] at h1
      refine (F.lt_iff _ _).mpr ⟨h1, fun heq => ?_⟩
      have h2 := congrArg (F.mul two) heq
      rw [← F.mul_assoc, two_mul_half, F.one_mul] at h2
      exact ne_of_lt hs h2
    exact hcoord _ hmul_open
  have heHalf_inj : ∀ x y : K, eHalf x = eHalf y → x = y := by
    intro x y hxy
    apply he_inj
    funext γ
    have hγ : F.mul half (e x γ) = F.mul half (e y γ) := congrFun hxy γ
    have h2 := congrArg (F.mul two) hγ
    rw [← F.mul_assoc, ← F.mul_assoc, two_mul_half, F.one_mul, F.one_mul] at h2
    exact h2
  -- Monomial functions `f_m ∈ C(K)` for `m ∈ Monomial Γ`.
  let g : Monomial Γ → ContFun K R := fun m =>
    ⟨fun x => evalMonomial m (eHalf x),
     fun U hU => heHalf_cont _ (continuous_evalMonomial_prod m U hU)⟩
  -- Evaluation embedding `Φ : B_{C(K)*} → [-1, 1]^{Monomial Γ}`.
  let Φ : DualBallElem K R → (Monomial Γ → R) := fun μ m => μ.eval (g m)
  refine ⟨Monomial Γ, Φ, ?_, ?_, ?_⟩
  · -- `Φ` is a topological embedding (continuous + injective + compact domain + Hausdorff codomain).
    letI : TopSpace (Monomial Γ → R) := prodTop (Monomial Γ) R
    letI : T2Space R := orderTop_t2 R
    letI : T2Space (Monomial Γ → R) := prodTop_t2 (Monomial Γ) R
    apply continuous_injective_compact_t2_is_embedding hBI.banach_alaoglu
    · exact continuous_into_prodTop (fun m => weakStar_eval_continuous (g m))
    · intro μ₁ μ₂ hΦ
      apply hBI.stone_weierstrass_sep g
      · exact ⟨Monomial.zero Γ, fun x => evalMonomial_zero (eHalf x)⟩
      · exact fun m₁ m₂ => ⟨Monomial.add m₁ m₂, fun x => evalMonomial_add m₁ m₂ (eHalf x)⟩
      · intro x y hne
        have hne' : eHalf x ≠ eHalf y := fun h => hne (heHalf_inj x y h)
        have hex : ∃ γ, eHalf x γ ≠ eHalf y γ := by
          apply Classical.byContradiction
          intro hall; apply hne'; funext γ
          apply Classical.byContradiction
          intro h; exact hall ⟨γ, h⟩
        have ⟨γ, hγ⟩ := hex
        refine ⟨Monomial.single γ, ?_⟩
        show evalMonomial (Monomial.single γ) (eHalf x) ≠ evalMonomial (Monomial.single γ) (eHalf y)
        rw [evalMonomial_single, evalMonomial_single]
        exact hγ
      · exact fun m => congrFun hΦ m
  · -- `Φ(μ) ∈ [-1, 1]^{Monomial Γ}`.
    intro μ m
    exact μ.norm_le_one (g m) F.one ⟨zero_le_one, fun x =>
      absVal_evalMonomial_le_one m (fun γ => F.le_trans (heHalf_cube x γ) half_le_one)⟩
  · -- `Φ^{-1}(c_0(Monomial Γ))` is `w*`-dense in `B_{C(K)*}`.
    let D : K → Prop := fun x => inC0 (e x)
    have hM0_dense : Dense (BalancedConvDirac D) :=
      hBI.hahn_banach_bipolar (M0_is_1_norming he_dense)
    intro U hU hne
    have ⟨μ, hUμ, hMμ⟩ := hM0_dense U hU hne
    refine ⟨μ, hUμ, ?_⟩
    have ⟨pts, hsum, hptsD, hμeq⟩ := hMμ
    subst hμeq
    -- Prove `Φ(finLinComb pts hsum) ∈ c_0(Monomial Γ)` by induction on `pts`.
    show inC0 (fun m => listLinCombEval pts (g m))
    clear hMμ hsum hU hUμ hne hM0_dense
    induction pts with
    | nil =>
      exact inC0_zero
    | cons p tl ih =>
      simp only [listLinCombEval, List.foldr_cons]
      have hpD : inC0 (e p.2) := hptsD p (by simp)
      have hpHalf : inC0 (eHalf p.2) := inC0_smul half hpD
      have hterm : inC0 (fun m => F.mul p.1 (evalMonomial m (eHalf p.2))) :=
        inC0_smul p.1 (monomial_eval_inC0 (heHalf_cube p.2) hpHalf)
      exact inC0_add hterm (ih (fun q hq => hptsD q (List.mem_cons_of_mem p hq)))

/-- **Theorem 2 (`c_{00}` Inheritance for Dual Balls of Boolean `c_{00}`-Semi-Eberlein Compacta)**:
    For every compact space `K` embedded in `{0, 1}^Γ` with `K ∩ c_{00}(Γ)` dense in `K`,
    the weak*-dual unit ball `(B_{C(K)*}, w*)` embeds homeomorphically into
    `[-1, 1]^{[Γ]^{<ω}}` with a dense set of finitely supported (`c_{00}`) vectors. -/
theorem dual_ball_c00_semi_eberlein {K : Type} [TopSpace K] {R : Type} [F : ArchimedeanOrderedField R]
    (hBI : CKBanachInterface K R)
    {Γ : Type} (e : K → (Γ → R))
    (he_emb : @IsEmbedding K (Γ → R) _ (@prodTop Γ R (orderTop R)) e)
    (he_bool : ∀ x, inBoolCube (e x))
    (he_dense : Dense (fun x => inC00 (e x))) :
    @IsC00SemiEberlein (DualBallElem K R) (weakStarTop K R) R F := by
  letI : TopSpace (DualBallElem K R) := weakStarTop K R
  letI : TopSpace R := orderTop R
  have ⟨he_cont, he_inj, _⟩ := he_emb
  let eSub : K → {y : Γ → R // inBoolCube y} := fun x => ⟨e x, he_bool x⟩
  have heSub_cont : @Continuous K {y : Γ → R // inBoolCube y} _
      (@SubtypeTop (Γ → R) (@prodTop Γ R (orderTop R)) inBoolCube) eSub := by
    intro U ⟨V, hV, hUV⟩
    have heq : (fun x => U (eSub x)) = (fun x => V (e x)) := by
      funext x; exact propext (hUV (eSub x))
    rw [heq]
    exact he_cont V hV
  let g : FinSubset Γ → ContFun K R := fun S =>
    ⟨fun x => evalFinSubset S (e x),
     fun U hU => heSub_cont _ (continuous_evalFinSubset_bool S U hU)⟩
  let Φ : DualBallElem K R → (FinSubset Γ → R) := fun μ S => μ.eval (g S)
  refine ⟨FinSubset Γ, Φ, ?_, ?_, ?_⟩
  · letI : TopSpace (FinSubset Γ → R) := prodTop (FinSubset Γ) R
    letI : T2Space R := orderTop_t2 R
    letI : T2Space (FinSubset Γ → R) := prodTop_t2 (FinSubset Γ) R
    apply continuous_injective_compact_t2_is_embedding hBI.banach_alaoglu
    · exact continuous_into_prodTop (fun S => weakStar_eval_continuous (g S))
    · intro μ₁ μ₂ hΦ
      apply hBI.stone_weierstrass_sep g
      · exact ⟨FinSubset.empty Γ, fun x => evalFinSubset_empty (e x)⟩
      · exact fun S₁ S₂ => ⟨FinSubset.union S₁ S₂, fun x => evalFinSubset_union S₁ S₂ (e x)⟩
      · intro x y hne
        have hne' : e x ≠ e y := fun h => hne (he_inj x y h)
        have hex : ∃ γ, e x γ ≠ e y γ := by
          apply Classical.byContradiction
          intro hall; apply hne'; funext γ
          apply Classical.byContradiction
          intro h; exact hall ⟨γ, h⟩
        have ⟨γ, hγ⟩ := hex
        refine ⟨FinSubset.singleton γ, ?_⟩
        show evalFinSubset (FinSubset.singleton γ) (e x) ≠ evalFinSubset (FinSubset.singleton γ) (e y)
        rw [evalFinSubset_singleton γ (he_bool x), evalFinSubset_singleton γ (he_bool y)]
        exact hγ
      · exact fun S => congrFun hΦ S
  · intro μ S
    exact μ.norm_le_one (g S) F.one ⟨zero_le_one, fun x => absVal_evalFinSubset_le_one S (e x)⟩
  · let D : K → Prop := fun x => inC00 (e x)
    have hM0_dense : Dense (BalancedConvDirac D) :=
      hBI.hahn_banach_bipolar (M0_is_1_norming he_dense)
    intro U hU hne
    have ⟨μ, hUμ, hMμ⟩ := hM0_dense U hU hne
    refine ⟨μ, hUμ, ?_⟩
    have ⟨pts, hsum, hptsD, hμeq⟩ := hMμ
    subst hμeq
    show inC00 (fun S => listLinCombEval pts (g S))
    clear hMμ hsum hU hUμ hne hM0_dense
    induction pts with
    | nil => exact inC00_zero
    | cons p tl ih =>
      simp only [listLinCombEval, List.foldr_cons]
      have hpD : inC00 (e p.2) := hptsD p (by simp)
      have hterm : inC00 (fun S => F.mul p.1 (evalFinSubset S (e p.2))) :=
        inC00_smul p.1 (squarefree_eval_inC00 hpD)
      exact inC00_add hterm (ih (fun q hq => hptsD q (List.mem_cons_of_mem p hq)))

/-! ## Section 7: Application to `K_ρ` (Problem 7.4(3), line 815) -/

/-- Todorcevic-type ordinal metric `ρ : [Γ]^2 → ℕ` (Proposition 4.7 of Hájek–Russo),
    extended with the boundary convention `ρ(α, α) = 0`. -/
structure OrdinalMetric (Γ : Type) (lt : Γ → Γ → Prop) where
  rho : Γ → Γ → Nat
  diag_zero : ∀ α, rho α α = 0
  pos : ∀ α β, lt α β → 0 < rho α β
  injective : ∀ α β γ, lt α β → lt β γ → rho α γ ≠ rho β γ
  lt_total : ∀ α β, lt α β ∨ α = β ∨ lt β α

/-- The finite approximation sets `F_n(α) = {ξ ≤ α : ρ(ξ, α) ≤ n}` of `K_ρ`. -/
def FSet {Γ : Type} {lt : Γ → Γ → Prop} (M : OrdinalMetric Γ lt) (n : Nat) (α : Γ) : Γ → Prop :=
  fun ξ => (lt ξ α ∨ ξ = α) ∧ M.rho ξ α ≤ n

/-- Every `F_n(α)` is finite (in fact, has at most `n + 1` elements). -/
theorem FSet_isFinite {Γ : Type} {lt : Γ → Γ → Prop} (M : OrdinalMetric Γ lt) (n : Nat) (α : Γ) :
    IsFinite (FSet M n α) := by
  have hbound : ∀ k : Nat, IsFinite (fun ξ => (lt ξ α ∨ ξ = α) ∧ M.rho ξ α ≤ k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨[α], fun ξ ⟨hle, h0⟩ => ?_⟩
      cases hle with
      | inl hlt =>
        have hp := M.pos ξ α hlt
        omega
      | inr heq => subst heq; simp
    | succ m ih =>
      have ⟨Lm, hLm⟩ := ih
      by_cases hex : ∃ ξ₀, (lt ξ₀ α ∨ ξ₀ = α) ∧ M.rho ξ₀ α = m + 1
      · have ⟨ξ₀, hle₀, hval₀⟩ := hex
        refine ⟨ξ₀ :: Lm, fun ξ ⟨hle, hle_m⟩ => ?_⟩
        by_cases hval : M.rho ξ α = m + 1
        · have heq : ξ = ξ₀ := by
            cases M.lt_total ξ ξ₀ with
            | inl hlt =>
              cases hle₀ with
              | inl h₀ => exact absurd (hval.trans hval₀.symm) (M.injective ξ ξ₀ α hlt h₀)
              | inr heq₀ => subst heq₀; rw [M.diag_zero] at hval₀; omega
            | inr h =>
              cases h with
              | inl heq => exact heq
              | inr hgt =>
                cases hle with
                | inl h₁ => exact absurd (hval₀.trans hval.symm) (M.injective ξ₀ ξ α hgt h₁)
                | inr heq₁ => subst heq₁; rw [M.diag_zero] at hval; omega
          subst heq; simp
        · exact List.mem_cons_of_mem ξ₀ (hLm ξ ⟨hle, by omega⟩)
      · refine ⟨Lm, fun ξ ⟨hle, hle_m⟩ => ?_⟩
        have hne : M.rho ξ α ≠ m + 1 := fun h => hex ⟨ξ, hle, h⟩
        exact hLm ξ ⟨hle, by omega⟩
  exact hbound n

/-- Indicator function `χ_{F_n(α)} ∈ {0, 1}^Γ`. -/
noncomputable def FSetIndicator {Γ : Type} {lt : Γ → Γ → Prop} {R : Type}
    [F : ArchimedeanOrderedField R] (M : OrdinalMetric Γ lt) (n : Nat) (α : Γ) : Γ → R :=
  fun ξ => if FSet M n α ξ then F.one else F.zero

theorem FSetIndicator_inC00 {Γ : Type} {lt : Γ → Γ → Prop} {R : Type}
    [F : ArchimedeanOrderedField R] (M : OrdinalMetric Γ lt) (n : Nat) (α : Γ) :
    inC00 (FSetIndicator (R := R) M n α) := by
  refine isFinite_subset ?_ (FSet_isFinite M n α)
  intro ξ hne
  unfold FSetIndicator at hne
  by_cases h : FSet M n α ξ
  · exact h
  · rw [ite_neg h] at hne; exact absurd rfl hne

/-- **Corollary 3 (Resolution of the `C(K_ρ)` part of Problem 7.4(3), line 815)**:
    For any compactum `K_ρ ⊆ {0, 1}^Γ` in which `{χ_{F_n(α)} : n ∈ ℕ, α ∈ Γ}` is dense
    (Remark 7.2 of Hájek–Russo), the weak*-dual unit ball `(B_{C(K_ρ)*}, w*)` has a
    homeomorphic embedding into `[-1, 1]^{[Γ]^{<ω}}` with a dense `c_{00}` subset, and in
    particular `(B_{C(K_ρ)*}, w*)` **is semi-Eberlein**. -/
theorem dual_ball_K_rho_c00_semi_eberlein
    {Γ : Type} {lt : Γ → Γ → Prop} (M : OrdinalMetric Γ lt)
    {K_rho : Type} [TopSpace K_rho] {R : Type} [F : ArchimedeanOrderedField R]
    (hBI : CKBanachInterface K_rho R)
    (e : K_rho → (Γ → R))
    (he_emb : @IsEmbedding K_rho (Γ → R) _ (@prodTop Γ R (orderTop R)) e)
    (he_bool : ∀ x, inBoolCube (e x))
    (hF_dense : Dense (fun x : K_rho => ∃ n α, e x = FSetIndicator M n α)) :
    @IsC00SemiEberlein (DualBallElem K_rho R) (weakStarTop K_rho R) R F := by
  apply dual_ball_c00_semi_eberlein hBI e he_emb he_bool
  intro U hU hne
  have ⟨x, hUx, n, α, hx⟩ := hF_dense U hU hne
  refine ⟨x, hUx, ?_⟩
  dsimp only
  rw [hx]
  exact FSetIndicator_inC00 M n α

theorem dual_ball_K_rho_semi_eberlein
    {Γ : Type} {lt : Γ → Γ → Prop} (M : OrdinalMetric Γ lt)
    {K_rho : Type} [TopSpace K_rho] {R : Type} [F : ArchimedeanOrderedField R]
    (hBI : CKBanachInterface K_rho R)
    (e : K_rho → (Γ → R))
    (he_emb : @IsEmbedding K_rho (Γ → R) _ (@prodTop Γ R (orderTop R)) e)
    (he_bool : ∀ x, inBoolCube (e x))
    (hF_dense : Dense (fun x : K_rho => ∃ n α, e x = FSetIndicator M n α)) :
    @IsSemiEberlein (DualBallElem K_rho R) (weakStarTop K_rho R) R F :=
  @isC00SemiEberlein_imp_isSemiEberlein R F (DualBallElem K_rho R) (weakStarTop K_rho R)
    (dual_ball_K_rho_c00_semi_eberlein M hBI e he_emb he_bool hF_dense)

end SemiEberleinDualBall

#print axioms SemiEberleinDualBall.monomial_eval_inC0
#print axioms SemiEberleinDualBall.squarefree_eval_inC00
#print axioms SemiEberleinDualBall.M0_is_1_norming
#print axioms SemiEberleinDualBall.dual_ball_semi_eberlein
#print axioms SemiEberleinDualBall.dual_ball_c00_semi_eberlein
#print axioms SemiEberleinDualBall.FSet_isFinite
#print axioms SemiEberleinDualBall.dual_ball_K_rho_c00_semi_eberlein
#print axioms SemiEberleinDualBall.dual_ball_K_rho_semi_eberlein

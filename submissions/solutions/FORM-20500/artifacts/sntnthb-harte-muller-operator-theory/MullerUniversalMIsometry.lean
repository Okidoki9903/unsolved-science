/-
  FORM-20500: "Several Open Problems in Operator Theory"
  T. Bermúdez, M. González, J. Pello, Extracta Mathematicae 28(2), 149-156 (2013)

  Section 5 (Vladimír Müller): Complete formal resolution of Question 11.

  Question 11: Is there a universal operator for all m-isometries? Equivalently,
  is there an m-isometry A ∈ L(K) such that for any m-isometry T on a separable
  Hilbert space H there exist a subspace M ⊂ K invariant for A such that T is
  unitarily equivalent to A|_M?

  Complete Resolution:
    (1) For every m ≥ 2: NO, on ANY Hilbert space K (separable or non-separable).
        - Theorem `muller_q11_no_universal_ge_3`: for every m ≥ 3, explicit
          2-dimensional m-isometries T_c = [[1, c], [0, 1]] on ℂ² have
          ‖T_c‖² ≥ 1 + c² → ∞, refuting any bounded universal A ∈ L(K).
        - Theorem `muller_q11_no_universal_ge_2`: for every m ≥ 2, the unweighted
          forward shift S on the separable weighted Hilbert space
          H_c = ℓ²_{1+cn}(ℕ, ℂ) is a 2-isometry (hence an m-isometry for all m ≥ 2)
          with ‖S e₀‖² = 1 + c → ∞, refuting any bounded universal A ∈ L(K).
    (2) For m = 1: NO on any separable Hilbert space K
        (`muller_q11_no_separable_universal_1`), via uncountably many unit-modulus
        1D unitaries T_{λ(b)} forcing an uncountable orthonormal system in K,
        contradicting separability via Cantor's diagonal argument.

  Pure standalone Lean 4 (v4.36.0, Init-only, zero external imports, zero custom axioms).
-/

namespace MullerUniversalMIsometry

/-! ## 1. Dedekind-Complete Ordered Field R (ℝ) and Complex Numbers ℂ -/

class Field (K : Type u) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_neg : ∀ a, add a (neg a) = zero
  add_comm : ∀ a b, add a b = add b a
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one

namespace Field

variable {K : Type u} [Field K]

def sub (a b : K) : K := add a (neg b)

theorem add_zero (a : K) : add a zero = a := by rw [add_comm, zero_add]
theorem neg_add (a : K) : add (neg a) a = zero := by rw [add_comm, add_neg]
theorem mul_one (a : K) : mul a one = a := by rw [mul_comm, one_mul]
theorem right_distrib (a b c : K) : mul (add a b) c = add (mul a c) (mul b c) := by
  rw [mul_comm, left_distrib, mul_comm c a, mul_comm c b]

theorem add_left_cancel {a b c : K} (h : add a b = add a c) : b = c := by
  have h1 := congrArg (add (neg a)) h
  rw [← add_assoc, neg_add, zero_add, ← add_assoc, neg_add, zero_add] at h1
  exact h1

theorem mul_zero (a : K) : mul a zero = zero := by
  have h : add (mul a zero) (mul a zero) = add (mul a zero) zero := by
    rw [← left_distrib, zero_add, add_zero]
  exact add_left_cancel h

theorem zero_mul (a : K) : mul zero a = zero := by rw [mul_comm, mul_zero]

theorem neg_eq_of_add_eq_zero {a b : K} (h : add a b = zero) : b = neg a := by
  have h1 : add a b = add a (neg a) := by rw [h, add_neg]
  exact add_left_cancel h1

theorem neg_zero : neg (zero : K) = zero := (neg_eq_of_add_eq_zero (zero_add zero)).symm
theorem neg_neg (a : K) : neg (neg a) = a := (neg_eq_of_add_eq_zero (neg_add a)).symm

theorem neg_add_distrib (a b : K) : neg (add a b) = add (neg a) (neg b) := by
  symm; apply neg_eq_of_add_eq_zero
  rw [add_assoc, ← add_assoc b (neg a) (neg b), add_comm b (neg a),
      add_assoc (neg a) b (neg b), add_neg, add_zero, add_neg]

theorem mul_neg (a b : K) : mul a (neg b) = neg (mul a b) := by
  apply neg_eq_of_add_eq_zero; rw [← left_distrib, add_neg, mul_zero]

theorem neg_mul (a b : K) : mul (neg a) b = neg (mul a b) := by
  rw [mul_comm, mul_neg, mul_comm]

theorem inv_mul (a : K) (ha : a ≠ zero) : mul (inv a) a = one := by
  rw [mul_comm, mul_inv a ha]

theorem mul_ne_zero {a b : K} (ha : a ≠ zero) (hb : b ≠ zero) : mul a b ≠ zero := by
  intro h
  have h1 := congrArg (mul (inv a)) h
  rw [← mul_assoc, inv_mul a ha, one_mul, mul_zero] at h1
  exact hb h1

theorem one_ne_zero : (one : K) ≠ zero := fun h => zero_ne_one h.symm

def natCast : Nat → K
  | 0 => zero
  | n + 1 => add (natCast n) one

theorem natCast_zero : natCast (K := K) 0 = zero := rfl
theorem natCast_succ (n : Nat) : natCast (K := K) (n + 1) = add (natCast n) one := rfl
theorem natCast_one : natCast (K := K) 1 = one := zero_add one

theorem natCast_add (m n : Nat) : natCast (K := K) (m + n) = add (natCast m) (natCast n) := by
  induction n with
  | zero => rw [Nat.add_zero, natCast_zero, add_zero]
  | succ n ih => rw [Nat.add_succ, natCast_succ, ih, natCast_succ, add_assoc]

theorem natCast_mul (m n : Nat) : natCast (K := K) (m * n) = mul (natCast m) (natCast n) := by
  induction n with
  | zero => rw [Nat.mul_zero, natCast_zero, mul_zero]
  | succ n ih => rw [Nat.mul_succ, natCast_add, ih, natCast_succ, left_distrib, mul_one]

theorem add_swap (p q r s : K) :
    add (add p q) (add r s) = add (add p r) (add q s) := by
  rw [add_assoc, ← add_assoc q r s, add_comm q r, add_assoc r q s, ← add_assoc]

end Field

class CompleteOrderedField (R : Type u) extends Field R where
  le : R → R → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ a b c, le a b → le b c → le a c
  le_antisymm : ∀ a b, le a b → le b a → a = b
  le_total : ∀ a b, le a b ∨ le b a
  add_le_add_left : ∀ a b c, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b, le zero a → le zero b → le zero (mul a b)
  sSup : (R → Prop) → R
  le_sSup : ∀ (S : R → Prop) (M x : R), (∀ y, S y → le y M) → S x → le x (sSup S)
  sSup_le : ∀ (S : R → Prop) (x₀ M : R), S x₀ → (∀ y, S y → le y M) → le (sSup S) M

namespace CompleteOrderedField

variable {R : Type u} [CompleteOrderedField R]

def lt (a b : R) : Prop := le a b ∧ a ≠ b

theorem lt_irrefl (a : R) : ¬ lt a a := fun ⟨_, h⟩ => h rfl

theorem le_of_lt {a b : R} (h : lt a b) : le a b := h.1

theorem lt_of_le_of_lt {a b c : R} (h1 : le a b) (h2 : lt b c) : lt a c :=
  ⟨le_trans a b c h1 h2.1, fun h => h2.2 (le_antisymm b c h2.1 (h ▸ h1))⟩

theorem lt_of_lt_of_le {a b c : R} (h1 : lt a b) (h2 : le b c) : lt a c :=
  ⟨le_trans a b c h1.1 h2, fun h => h1.2 (le_antisymm a b h1.1 (h ▸ h2))⟩

theorem lt_trans {a b c : R} (h1 : lt a b) (h2 : lt b c) : lt a c :=
  lt_of_le_of_lt h1.1 h2

theorem not_le_of_lt {a b : R} (h : lt a b) : ¬ le b a :=
  fun hba => h.2 (le_antisymm a b h.1 hba)

theorem lt_of_not_le {a b : R} (h : ¬ le b a) : lt a b := by
  rcases le_total a b with hab | hba
  · exact ⟨hab, fun heq => h (heq ▸ le_refl a)⟩
  · exact absurd hba h

theorem add_le_add {a b c d : R} (h1 : le a b) (h2 : le c d) :
    le (Field.add a c) (Field.add b d) := by
  have h3 := add_le_add_left c d a h2
  have h4 := add_le_add_left a b d h1
  rw [Field.add_comm d a, Field.add_comm d b] at h4
  exact le_trans _ _ _ h3 h4

theorem add_lt_add_left {a b : R} (c : R) (h : lt a b) : lt (Field.add c a) (Field.add c b) :=
  ⟨add_le_add_left a b c h.1, fun heq => h.2 (Field.add_left_cancel heq)⟩

theorem add_lt_add {a b c d : R} (h1 : lt a b) (h2 : lt c d) :
    lt (Field.add a c) (Field.add b d) := by
  have h3 := add_lt_add_left a h2
  have h4 := add_lt_add_left d h1
  rw [Field.add_comm d a, Field.add_comm d b] at h4
  exact lt_trans h3 h4

theorem add_nonneg {a b : R} (ha : le Field.zero a) (hb : le Field.zero b) :
    le Field.zero (Field.add a b) := by
  have h1 := add_le_add_left Field.zero b a hb
  rw [Field.add_zero] at h1
  exact le_trans Field.zero a _ ha h1

theorem sq_nonneg (a : R) : le Field.zero (Field.mul a a) := by
  rcases le_total Field.zero a with h | h
  · exact mul_nonneg a a h h
  · have hneg : le Field.zero (Field.neg a) := by
      have := add_le_add_left a Field.zero (Field.neg a) h
      rw [Field.neg_add, Field.add_zero] at this; exact this
    have := mul_nonneg (Field.neg a) (Field.neg a) hneg hneg
    rw [Field.neg_mul, Field.mul_neg, Field.neg_neg] at this; exact this

theorem zero_lt_one : lt (Field.zero : R) Field.one := by
  have h1 := sq_nonneg (Field.one : R)
  rw [Field.one_mul] at h1
  exact ⟨h1, Field.zero_ne_one⟩

theorem zero_le_one : le (Field.zero : R) Field.one := zero_lt_one.1

theorem natCast_nonneg (n : Nat) : le (Field.zero : R) (Field.natCast n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_nonneg ih zero_le_one

theorem natCast_pos {n : Nat} (hn : 0 < n) : lt (Field.zero : R) (Field.natCast n) := by
  cases n with
  | zero => omega
  | succ k =>
    have h1 := add_lt_add_left (Field.natCast k : R) zero_lt_one
    rw [Field.add_zero] at h1
    exact lt_of_le_of_lt (natCast_nonneg k) h1

theorem natCast_le_natCast {m n : Nat} (h : m ≤ n) :
    le (Field.natCast m : R) (Field.natCast n) := by
  have hdiff : n = m + (n - m) := by omega
  rw [hdiff, Field.natCast_add]
  have h1 := add_le_add_left Field.zero (Field.natCast (n - m) : R) (Field.natCast m) (natCast_nonneg _)
  rw [Field.add_zero] at h1; exact h1

theorem mul_le_mul_of_nonneg_left {a b c : R} (hc : le Field.zero c) (hab : le a b) :
    le (Field.mul c a) (Field.mul c b) := by
  have hdiff : le Field.zero (Field.add b (Field.neg a)) := by
    have := add_le_add_left a b (Field.neg a) hab
    rw [Field.neg_add, Field.add_comm] at this; exact this
  have hprod := mul_nonneg c _ hc hdiff
  rw [Field.left_distrib, Field.mul_neg] at hprod
  have hle := add_le_add_left _ _ (Field.mul c a) hprod
  rw [Field.add_zero, Field.add_comm (Field.mul c b), ← Field.add_assoc, Field.add_neg, Field.zero_add] at hle
  exact hle

theorem mul_pos {a b : R} (ha : lt Field.zero a) (hb : lt Field.zero b) :
    lt Field.zero (Field.mul a b) :=
  ⟨mul_nonneg a b ha.1 hb.1, fun h => Field.mul_ne_zero ha.2.symm hb.2.symm h.symm⟩

theorem inv_pos {a : R} (ha : lt Field.zero a) : lt Field.zero (Field.inv a) := by
  apply lt_of_not_le
  intro hle
  have hneg : le Field.zero (Field.neg (Field.inv a)) := by
    have := add_le_add_left (Field.inv a) Field.zero (Field.neg (Field.inv a)) hle
    rw [Field.neg_add, Field.add_zero] at this; exact this
  have hprod := mul_nonneg a (Field.neg (Field.inv a)) ha.1 hneg
  rw [Field.mul_neg, Field.mul_inv a ha.2.symm] at hprod
  have h1 := add_le_add_left Field.zero (Field.neg Field.one) Field.one hprod
  rw [Field.add_zero, Field.add_neg] at h1
  exact not_le_of_lt zero_lt_one h1

theorem sq_add_sq_eq_zero {a b : R} (h : Field.add (Field.mul a a) (Field.mul b b) = Field.zero) :
    a = Field.zero ∧ b = Field.zero := by
  have ha2 := sq_nonneg a
  have hb2 := sq_nonneg b
  have ha_le : le (Field.mul a a) Field.zero := by
    have := add_le_add_left Field.zero (Field.mul b b) (Field.mul a a) hb2
    rw [Field.add_zero, h] at this; exact this
  have ha2z : Field.mul a a = Field.zero := le_antisymm _ _ ha_le ha2
  have hb2z : Field.mul b b = Field.zero := by rw [ha2z, Field.zero_add] at h; exact h
  constructor
  · apply Classical.byContradiction; intro ha; exact Field.mul_ne_zero ha ha ha2z
  · apply Classical.byContradiction; intro hb; exact Field.mul_ne_zero hb hb hb2z

/-- Every Dedekind-complete ordered field is Archimedean! -/
theorem archimedean (x : R) : ∃ n : Nat, lt x (Field.natCast n) := by
  apply Classical.byContradiction
  intro hnot
  have hbd : ∀ y : R, (∃ n : Nat, Field.natCast n = y) → le y x := by
    rintro y ⟨n, rfl⟩
    apply Classical.byContradiction
    intro h
    exact hnot ⟨n, lt_of_not_le h⟩
  let S : R → Prop := fun y => ∃ n : Nat, Field.natCast n = y
  let s : R := sSup S
  -- s - 1 is strictly less than s, so s - 1 cannot be an upper bound of S
  have hlt_s : lt (Field.sub s Field.one) s := by
    have h1 := add_lt_add_left (Field.sub s Field.one) zero_lt_one
    rw [Field.add_zero] at h1
    have h2 : Field.add (Field.sub s Field.one) Field.one = s := by
      simp only [Field.sub]; rw [Field.add_assoc, Field.neg_add, Field.add_zero]
    rw [h2] at h1; exact h1
  have hex : ∃ n : Nat, lt (Field.sub s Field.one) (Field.natCast n) := by
    apply Classical.byContradiction
    intro hno
    have hle : le s (Field.sub s Field.one) :=
      sSup_le S Field.zero (Field.sub s Field.one) ⟨0, rfl⟩ (by
        rintro y ⟨n, rfl⟩
        apply Classical.byContradiction
        intro h; exact hno ⟨n, lt_of_not_le h⟩)
    exact not_le_of_lt hlt_s hle
  obtain ⟨n, hn⟩ := hex
  have hlt_succ : lt s (Field.natCast (n + 1)) := by
    have h1 := add_lt_add_left Field.one hn
    rw [Field.add_comm Field.one (Field.natCast n)] at h1
    have h2 : Field.add Field.one (Field.sub s Field.one) = s := by
      simp only [Field.sub]; rw [Field.add_comm, Field.add_assoc, Field.neg_add, Field.add_zero]
    rw [h2] at h1; exact h1
  have hle_succ : le (Field.natCast (n + 1)) s := le_sSup S x _ hbd ⟨n + 1, rfl⟩
  exact not_le_of_lt hlt_succ hle_succ

/-- Partial sum ∑_{k=0}^{n-1} f(k) in R. -/
def finSum (f : Nat → R) : Nat → R
  | 0 => Field.zero
  | n + 1 => Field.add (finSum f n) (f n)

theorem finSum_nonneg {f : Nat → R} (hf : ∀ k, le Field.zero (f k)) (n : Nat) :
    le Field.zero (finSum f n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_nonneg ih (hf n)

theorem finSum_mono {f : Nat → R} (hf : ∀ k, le Field.zero (f k)) {m n : Nat} (h : m ≤ n) :
    le (finSum f m) (finSum f n) := by
  induction n with
  | zero =>
    have hm : m = 0 := by omega
    rw [hm]; exact le_refl _
  | succ n ih =>
    by_cases hmn : m ≤ n
    · have h1 := add_le_add_left Field.zero (f n) (finSum f n) (hf n)
      rw [Field.add_zero] at h1
      exact le_trans _ _ _ (ih hmn) h1
    · have hm : m = n + 1 := by omega
      rw [hm]; exact le_refl _

theorem finSum_le_finSum {f g : Nat → R} (h : ∀ k, le (f k) (g k)) (n : Nat) :
    le (finSum f n) (finSum g n) := by
  induction n with
  | zero => exact le_refl _
  | succ n ih => exact add_le_add ih (h n)

theorem finSum_add (f g : Nat → R) (n : Nat) :
    finSum (fun k => Field.add (f k) (g k)) n = Field.add (finSum f n) (finSum g n) := by
  induction n with
  | zero => simp only [finSum, Field.zero_add]
  | succ n ih =>
    simp only [finSum]
    rw [ih, Field.add_swap]

theorem finSum_mul_left (c : R) (f : Nat → R) (n : Nat) :
    finSum (fun k => Field.mul c (f k)) n = Field.mul c (finSum f n) := by
  induction n with
  | zero => simp only [finSum, Field.mul_zero]
  | succ n ih => simp only [finSum]; rw [ih, Field.left_distrib]

theorem finSum_shift (f : Nat → R) (n : Nat) :
    finSum f (n + 1) = Field.add (f 0) (finSum (fun k => f (k + 1)) n) := by
  induction n with
  | zero => simp only [finSum, Field.zero_add, Field.add_zero]
  | succ n ih =>
    simp only [finSum] at ih ⊢
    rw [ih, Field.add_assoc]

/-- Infinite series sum ∑_{k=0}^∞ f(k) for non-negative summable f : ℕ → R. -/
noncomputable def seriesSum (f : Nat → R) : R :=
  sSup (fun r => ∃ n : Nat, finSum f n = r)

theorem finSum_le_seriesSum {f : Nat → R} {M : R}
    (hM : ∀ n, le (finSum f n) M) (n : Nat) :
    le (finSum f n) (seriesSum f) :=
  le_sSup _ M (finSum f n) (fun _ ⟨k, hk⟩ => hk ▸ hM k) ⟨n, rfl⟩

theorem seriesSum_le {f : Nat → R} {M : R} (hM : ∀ n, le (finSum f n) M) :
    le (seriesSum f) M :=
  sSup_le _ (finSum f 0) M ⟨0, rfl⟩ (fun _ ⟨k, hk⟩ => hk ▸ hM k)

theorem seriesSum_nonneg {f : Nat → R} {M : R} (hM : ∀ n, le (finSum f n) M) :
    le Field.zero (seriesSum f) :=
  finSum_le_seriesSum hM 0

theorem seriesSum_le_seriesSum {f g : Nat → R} {Mg : R}
    (hfg : ∀ k, le (f k) (g k)) (hMg : ∀ n, le (finSum g n) Mg) :
    le (seriesSum f) (seriesSum g) :=
  seriesSum_le (fun n => le_trans _ _ _ (finSum_le_finSum hfg n) (finSum_le_seriesSum hMg n))

theorem seriesSum_add {f g : Nat → R} {Mf Mg : R}
    (hf : ∀ k, le Field.zero (f k)) (hg : ∀ k, le Field.zero (g k))
    (hMf : ∀ n, le (finSum f n) Mf) (hMg : ∀ n, le (finSum g n) Mg) :
    seriesSum (fun k => Field.add (f k) (g k)) = Field.add (seriesSum f) (seriesSum g) := by
  have hMfg : ∀ n, le (finSum (fun k => Field.add (f k) (g k)) n) (Field.add Mf Mg) := fun n => by
    rw [finSum_add]; exact add_le_add (hMf n) (hMg n)
  apply le_antisymm
  · apply seriesSum_le
    intro n
    rw [finSum_add]
    exact add_le_add (finSum_le_seriesSum hMf n) (finSum_le_seriesSum hMg n)
  · -- Show seriesSum f + seriesSum g ≤ seriesSum (f + g)
    have h1 : ∀ n, le (Field.add (finSum f n) (seriesSum g)) (seriesSum (fun k => Field.add (f k) (g k))) := by
      intro n
      have h2 : le (seriesSum g) (Field.sub (seriesSum (fun k => Field.add (f k) (g k))) (finSum f n)) := by
        apply seriesSum_le
        intro m
        let k := max n m
        have hfk : le (finSum f n) (finSum f k) := finSum_mono hf (Nat.le_max_left n m)
        have hgk : le (finSum g m) (finSum g k) := finSum_mono hg (Nat.le_max_right n m)
        have hsum : le (Field.add (finSum f n) (finSum g m)) (seriesSum (fun j => Field.add (f j) (g j))) := by
          have := add_le_add hfk hgk
          rw [← finSum_add] at this
          exact le_trans _ _ _ this (finSum_le_seriesSum hMfg k)
        have := add_le_add_left _ _ (Field.neg (finSum f n)) hsum
        rw [← Field.add_assoc, Field.neg_add, Field.zero_add, Field.add_comm] at this
        exact this
      have := add_le_add_left _ _ (finSum f n) h2
      simp only [Field.sub] at this
      rw [Field.add_comm (seriesSum (fun k => Field.add (f k) (g k))),
          ← Field.add_assoc, Field.add_neg, Field.zero_add] at this
      exact this
    have h3 : le (seriesSum f) (Field.sub (seriesSum (fun k => Field.add (f k) (g k))) (seriesSum g)) := by
      apply seriesSum_le
      intro n
      have := add_le_add_left _ _ (Field.neg (seriesSum g)) (h1 n)
      rw [Field.add_comm (Field.neg (seriesSum g)), Field.add_assoc, Field.add_neg,
          Field.add_zero, Field.add_comm (Field.neg (seriesSum g))] at this
      exact this
    have := add_le_add_left _ _ (seriesSum g) h3
    simp only [Field.sub] at this
    rw [Field.add_comm (seriesSum (fun k => Field.add (f k) (g k))),
        ← Field.add_assoc, Field.add_neg, Field.zero_add, Field.add_comm] at this
    exact this

theorem seriesSum_mul_left {c : R} {f : Nat → R} {Mf : R}
    (hc : lt Field.zero c) (hMf : ∀ n, le (finSum f n) Mf) :
    seriesSum (fun k => Field.mul c (f k)) = Field.mul c (seriesSum f) := by
  have hMcf : ∀ n, le (finSum (fun k => Field.mul c (f k)) n) (Field.mul c Mf) := fun n => by
    rw [finSum_mul_left]; exact mul_le_mul_of_nonneg_left hc.1 (hMf n)
  apply le_antisymm
  · apply seriesSum_le; intro n
    rw [finSum_mul_left]; exact mul_le_mul_of_nonneg_left hc.1 (finSum_le_seriesSum hMf n)
  · have hinv := inv_pos hc
    have hle : le (seriesSum f) (Field.mul (Field.inv c) (seriesSum (fun k => Field.mul c (f k)))) := by
      apply seriesSum_le; intro n
      have h1 := finSum_le_seriesSum hMcf n
      rw [finSum_mul_left] at h1
      have h2 := mul_le_mul_of_nonneg_left hinv.1 h1
      rw [← Field.mul_assoc, Field.inv_mul c hc.2.symm, Field.one_mul] at h2
      exact h2
    have h3 := mul_le_mul_of_nonneg_left hc.1 hle
    rw [← Field.mul_assoc, Field.mul_inv c hc.2.symm, Field.one_mul] at h3
    exact h3

theorem seriesSum_shift {f : Nat → R} {Mf : R}
    (hf : ∀ k, le Field.zero (f k)) (hMf : ∀ n, le (finSum f n) Mf) :
    seriesSum f = Field.add (f 0) (seriesSum (fun k => f (k + 1))) := by
  have hM1 : ∀ n, le (finSum (fun k => f (k + 1)) n) Mf := fun n => by
    have h1 := hMf (n + 1)
    rw [finSum_shift] at h1
    have h2 := add_le_add_left Field.zero (f 0) (finSum (fun k => f (k + 1)) n) (hf 0)
    rw [Field.add_zero, Field.add_comm] at h2
    exact le_trans _ _ _ h2 h1
  apply le_antisymm
  · apply seriesSum_le; intro n
    cases n with
    | zero =>
      simp only [finSum]
      exact add_nonneg (hf 0) (seriesSum_nonneg hM1)
    | succ n =>
      rw [finSum_shift]
      exact add_le_add_left _ _ (f 0) (finSum_le_seriesSum hM1 n)
  · have hle : le (seriesSum (fun k => f (k + 1))) (Field.sub (seriesSum f) (f 0)) := by
      apply seriesSum_le; intro n
      have h1 := finSum_le_seriesSum hMf (n + 1)
      rw [finSum_shift] at h1
      have h2 := add_le_add_left _ _ (Field.neg (f 0)) h1
      rw [← Field.add_assoc, Field.neg_add, Field.zero_add, Field.add_comm] at h2
      exact h2
    have h3 := add_le_add_left _ _ (f 0) hle
    simp only [Field.sub] at h3
    rw [Field.add_comm (seriesSum f), ← Field.add_assoc, Field.add_neg, Field.zero_add] at h3
    exact h3

end CompleteOrderedField

structure Complex (R : Type u) where
  re : R
  im : R

namespace Complex

variable {R : Type u} [CompleteOrderedField R]

omit [CompleteOrderedField R] in
theorem ext {z w : Complex R} (h1 : z.re = w.re) (h2 : z.im = w.im) : z = w := by
  cases z; cases w; simp only at h1 h2; rw [h1, h2]

def conj (z : Complex R) : Complex R := ⟨z.re, Field.neg z.im⟩

def normSq (z : Complex R) : R :=
  Field.add (Field.mul z.re z.re) (Field.mul z.im z.im)

theorem normSq_nonneg (z : Complex R) : CompleteOrderedField.le Field.zero (normSq z) :=
  CompleteOrderedField.add_nonneg (CompleteOrderedField.sq_nonneg z.re)
                                  (CompleteOrderedField.sq_nonneg z.im)

theorem normSq_eq_zero_iff (z : Complex R) :
    normSq z = Field.zero ↔ z = ⟨Field.zero, Field.zero⟩ := by
  constructor
  · intro h
    obtain ⟨hre, him⟩ := CompleteOrderedField.sq_add_sq_eq_zero h
    exact ext hre him
  · intro h; rw [h]; unfold normSq; rw [Field.mul_zero, Field.zero_add]

def czero : Complex R := ⟨Field.zero, Field.zero⟩
def cone : Complex R := ⟨Field.one, Field.zero⟩
def cI : Complex R := ⟨Field.zero, Field.one⟩
def ofReal (r : R) : Complex R := ⟨r, Field.zero⟩
def cadd (z w : Complex R) : Complex R := ⟨Field.add z.re w.re, Field.add z.im w.im⟩
def cneg (z : Complex R) : Complex R := ⟨Field.neg z.re, Field.neg z.im⟩
def cmul (z w : Complex R) : Complex R :=
  ⟨Field.sub (Field.mul z.re w.re) (Field.mul z.im w.im),
   Field.add (Field.mul z.re w.im) (Field.mul z.im w.re)⟩
def cinv (z : Complex R) : Complex R :=
  let d := Field.inv (normSq z)
  ⟨Field.mul z.re d, Field.mul (Field.neg z.im) d⟩

instance : Field (Complex R) where
  zero := czero
  one := cone
  add := cadd
  neg := cneg
  mul := cmul
  inv := cinv
  add_assoc a b c := ext (Field.add_assoc _ _ _) (Field.add_assoc _ _ _)
  zero_add a := ext (Field.zero_add _) (Field.zero_add _)
  add_neg a := ext (Field.add_neg _) (Field.add_neg _)
  add_comm a b := ext (Field.add_comm _ _) (Field.add_comm _ _)
  mul_assoc a b c := by
    apply ext
    · simp only [cmul, Field.sub]
      rw [Field.right_distrib, Field.right_distrib, Field.left_distrib, Field.left_distrib,
          Field.neg_mul, Field.mul_neg, Field.neg_add_distrib, Field.neg_add_distrib,
          Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
      rw [Field.add_swap, Field.add_comm (Field.neg (Field.mul a.im (Field.mul b.im c.re)))]
    · simp only [cmul, Field.sub]
      rw [Field.right_distrib, Field.right_distrib, Field.left_distrib, Field.left_distrib,
          Field.neg_mul, Field.mul_neg,
          Field.mul_assoc, Field.mul_assoc, Field.mul_assoc, Field.mul_assoc]
      rw [Field.add_swap, Field.add_comm (Field.neg (Field.mul a.im (Field.mul b.im c.im)))]
  one_mul a := by
    apply ext
    · simp only [cmul, cone, Field.sub, Field.one_mul, Field.zero_mul, Field.neg_zero, Field.add_zero]
    · simp only [cmul, cone, Field.one_mul, Field.zero_mul, Field.add_zero]
  mul_comm a b := by
    apply ext
    · simp only [cmul, Field.sub]; rw [Field.mul_comm a.re b.re, Field.mul_comm a.im b.im]
    · simp only [cmul]; rw [Field.mul_comm a.re b.im, Field.mul_comm a.im b.re, Field.add_comm]
  left_distrib a b c := by
    apply ext
    · simp only [cmul, cadd, Field.sub]
      rw [Field.left_distrib, Field.left_distrib, Field.neg_add_distrib, Field.add_swap]
    · simp only [cmul, cadd]
      rw [Field.left_distrib, Field.left_distrib, Field.add_swap]
  mul_inv a ha := by
    have hns : normSq a ≠ Field.zero := fun h => ha ((normSq_eq_zero_iff a).mp h)
    apply ext
    · simp only [cmul, cinv, cone, Field.sub]
      rw [← Field.mul_assoc, ← Field.mul_assoc, Field.mul_neg, Field.neg_mul, Field.neg_neg,
          ← Field.right_distrib]
      exact Field.mul_inv (normSq a) hns
    · simp only [cmul, cinv, cone]
      rw [← Field.mul_assoc, Field.mul_neg, Field.neg_mul,
          ← Field.mul_assoc, Field.mul_comm a.re a.im, Field.neg_add]
  zero_ne_one := fun h => Field.zero_ne_one (congrArg Complex.re h)

theorem conj_conj (z : Complex R) : conj (conj z) = z := ext rfl (Field.neg_neg z.im)

theorem conj_add (z w : Complex R) : conj (Field.add z w) = Field.add (conj z) (conj w) :=
  ext rfl (Field.neg_add_distrib z.im w.im)

theorem conj_mul (z w : Complex R) : conj (Field.mul z w) = Field.mul (conj z) (conj w) := by
  apply ext
  · show Field.sub (Field.mul z.re w.re) (Field.mul z.im w.im) =
         Field.sub (Field.mul z.re w.re) (Field.mul (Field.neg z.im) (Field.neg w.im))
    rw [Field.neg_mul, Field.mul_neg, Field.neg_neg]
  · show Field.neg (Field.add (Field.mul z.re w.im) (Field.mul z.im w.re)) =
         Field.add (Field.mul z.re (Field.neg w.im)) (Field.mul (Field.neg z.im) w.re)
    rw [Field.neg_add_distrib, Field.mul_neg, Field.neg_mul]

theorem mul_conj_self (z : Complex R) : Field.mul z (conj z) = ofReal (normSq z) := by
  apply ext
  · show Field.sub (Field.mul z.re z.re) (Field.mul z.im (Field.neg z.im)) =
         Field.add (Field.mul z.re z.re) (Field.mul z.im z.im)
    simp only [Field.sub]; rw [Field.mul_neg, Field.neg_neg]
  · show Field.add (Field.mul z.re (Field.neg z.im)) (Field.mul z.im z.re) = Field.zero
    rw [Field.mul_neg, Field.mul_comm z.im z.re, Field.neg_add]

theorem normSq_zero : normSq (Field.zero : Complex R) = Field.zero :=
  (normSq_eq_zero_iff (Field.zero : Complex R)).mpr rfl

theorem normSq_mul (z w : Complex R) :
    normSq (Field.mul z w) = Field.mul (normSq z) (normSq w) := by
  have h := congrArg Complex.re (show Field.mul (Field.mul z w) (conj (Field.mul z w)) =
                                      Field.mul (Field.mul z (conj z)) (Field.mul w (conj w)) by
    rw [conj_mul, Field.mul_assoc, ← Field.mul_assoc w (conj z) (conj w),
        Field.mul_comm w (conj z), Field.mul_assoc (conj z) w (conj w), ← Field.mul_assoc])
  rw [mul_conj_self, mul_conj_self, mul_conj_self] at h
  simp only [ofReal, Field.mul, cmul, Field.sub, Field.mul_zero, Field.neg_zero, Field.add_zero] at h
  exact h

theorem normSq_neg (z : Complex R) : normSq (Field.neg z) = normSq z := by
  show normSq (cneg z) = normSq z
  simp only [normSq, cneg, Field.neg_mul, Field.mul_neg, Field.neg_neg]

theorem normSq_ofReal (r : R) : normSq (ofReal r) = Field.mul r r := by
  simp only [normSq, ofReal, Field.mul_zero, Field.add_zero]

theorem sq_add_sub_sq (a b : R) :
    Field.add (Field.mul (Field.add a b) (Field.add a b))
              (Field.mul (Field.add a (Field.neg b)) (Field.add a (Field.neg b))) =
    Field.add (Field.add (Field.mul a a) (Field.mul a a))
              (Field.add (Field.mul b b) (Field.mul b b)) := by
  rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.left_distrib, Field.right_distrib, Field.right_distrib,
      Field.mul_neg, Field.neg_mul, Field.mul_neg, Field.neg_mul, Field.neg_neg,
      Field.mul_comm b a]
  let a2 := Field.mul a a
  let b2 := Field.mul b b
  let ab := Field.mul a b
  change Field.add (Field.add (Field.add a2 ab) (Field.add ab b2))
                   (Field.add (Field.add a2 (Field.neg ab)) (Field.add (Field.neg ab) b2)) =
         Field.add (Field.add a2 a2) (Field.add b2 b2)
  have hcancel : ∀ x y c : R, Field.add (Field.add x c) (Field.add y (Field.neg c)) = Field.add x y := fun x y c => by
    rw [Field.add_swap, Field.add_neg, Field.add_zero]
  have hcancel2 : ∀ x y c : R, Field.add (Field.add c x) (Field.add (Field.neg c) y) = Field.add x y := fun x y c => by
    rw [Field.add_swap, Field.add_neg, Field.zero_add]
  rw [Field.add_swap, hcancel a2 a2 ab, hcancel2 b2 b2 ab]

theorem parallelogram_complex (z w : Complex R) :
    Field.add (normSq (Field.add z w)) (normSq (Field.sub z w)) =
    Field.add (Field.add (normSq z) (normSq z)) (Field.add (normSq w) (normSq w)) := by
  have hre := sq_add_sub_sq z.re w.re
  have him := sq_add_sub_sq z.im w.im
  show Field.add (normSq (cadd z w)) (normSq (cadd z (cneg w))) =
       Field.add (Field.add (normSq z) (normSq z)) (Field.add (normSq w) (normSq w))
  simp only [normSq, cadd, cneg]
  have hcomb : Field.add (Field.add (Field.mul (Field.add z.re w.re) (Field.add z.re w.re))
                                    (Field.mul (Field.add z.re (Field.neg w.re)) (Field.add z.re (Field.neg w.re))))
                         (Field.add (Field.mul (Field.add z.im w.im) (Field.add z.im w.im))
                                    (Field.mul (Field.add z.im (Field.neg w.im)) (Field.add z.im (Field.neg w.im)))) =
               Field.add (Field.add (Field.add (Field.mul z.re z.re) (Field.mul z.re z.re))
                                    (Field.add (Field.mul w.re w.re) (Field.mul w.re w.re)))
                         (Field.add (Field.add (Field.mul z.im z.im) (Field.mul z.im z.im))
                                    (Field.add (Field.mul w.im w.im) (Field.mul w.im w.im))) := by
    rw [hre, him]
  rw [Field.add_swap] at hcomb
  rw [Field.add_swap (Field.add (Field.mul z.re z.re) (Field.mul z.re z.re)),
      Field.add_swap (Field.mul z.re z.re), Field.add_swap (Field.mul w.re w.re)] at hcomb
  exact hcomb

theorem normSq_add_le (z w : Complex R) :
    CompleteOrderedField.le (normSq (Field.add z w))
      (Field.add (Field.add (normSq z) (normSq z)) (Field.add (normSq w) (normSq w))) := by
  have hnn := normSq_nonneg (Field.sub z w)
  have hle := CompleteOrderedField.add_le_add_left Field.zero (normSq (Field.sub z w)) (normSq (Field.add z w)) hnn
  rw [Field.add_zero, parallelogram_complex] at hle
  exact hle

end Complex

/-! ## 2. Hilbert Spaces, Bounded Operators with Adjoints, and m-Isometries -/

class AddCommGroup (H : Type v) where
  vzero : H
  vadd : H → H → H
  vneg : H → H
  vadd_assoc : ∀ x y z, vadd (vadd x y) z = vadd x (vadd y z)
  vzero_add : ∀ x, vadd vzero x = x
  vadd_neg : ∀ x, vadd x (vneg x) = vzero
  vadd_comm : ∀ x y, vadd x y = vadd y x

namespace AddCommGroup

variable {H : Type v} [AddCommGroup H]

def vsub (x y : H) : H := vadd x (vneg y)

theorem vadd_zero (x : H) : vadd x vzero = x := by rw [vadd_comm, vzero_add]
theorem vneg_add (x : H) : vadd (vneg x) x = vzero := by rw [vadd_comm, vadd_neg]

theorem vadd_left_cancel {x y z : H} (h : vadd x y = vadd x z) : y = z := by
  have h1 := congrArg (vadd (vneg x)) h
  rw [← vadd_assoc, vneg_add, vzero_add, ← vadd_assoc, vneg_add, vzero_add] at h1
  exact h1

theorem vneg_eq_of_vadd_eq_zero {x y : H} (h : vadd x y = vzero) : y = vneg x := by
  have h1 : vadd x y = vadd x (vneg x) := by rw [h, vadd_neg]
  exact vadd_left_cancel h1

theorem vneg_vadd (x y : H) : vneg (vadd x y) = vadd (vneg x) (vneg y) := by
  symm; apply vneg_eq_of_vadd_eq_zero
  rw [vadd_assoc, ← vadd_assoc y (vneg x) (vneg y), vadd_comm y (vneg x),
      vadd_assoc (vneg x) y (vneg y), vadd_neg, vadd_zero, vadd_neg]

theorem vneg_vneg (x : H) : vneg (vneg x) = x :=
  (vneg_eq_of_vadd_eq_zero (vneg_add x)).symm

theorem vneg_zero : vneg (vzero : H) = vzero :=
  (vneg_eq_of_vadd_eq_zero (vzero_add vzero)).symm

end AddCommGroup

class InnerProductSpace (R : Type u) (H : Type v) [CompleteOrderedField R]
    extends AddCommGroup H where
  smul : Complex R → H → H
  inner : H → H → Complex R
  smul_add : ∀ a x y, smul a (vadd x y) = vadd (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (Field.add a b) x = vadd (smul a x) (smul b x)
  mul_smul : ∀ a b x, smul (Field.mul a b) x = smul a (smul b x)
  one_smul : ∀ x, smul Field.one x = x
  inner_add_left : ∀ x y z, inner (vadd x y) z = Field.add (inner x z) (inner y z)
  inner_smul_left : ∀ a x y, inner (smul a x) y = Field.mul a (inner x y)
  inner_conj_symm : ∀ x y, inner y x = Complex.conj (inner x y)
  inner_self_im : ∀ x, (inner x x).im = Field.zero
  inner_self_nonneg : ∀ x, CompleteOrderedField.le Field.zero (inner x x).re
  inner_self_eq_zero : ∀ x, (inner x x).re = Field.zero → x = vzero

namespace InnerProductSpace

open AddCommGroup

variable {R : Type u} {H : Type v} [CompleteOrderedField R] [InnerProductSpace R H]

def normSqVec (x : H) : R := (inner (R := R) x x).re

theorem zero_smul (x : H) : smul (Field.zero : Complex R) x = vzero := by
  have h : vadd (smul (Field.zero : Complex R) x) (smul (Field.zero : Complex R) x) =
           vadd (smul (Field.zero : Complex R) x) vzero := by
    rw [← add_smul, Field.zero_add, vadd_zero]
  exact vadd_left_cancel h

theorem smul_zero (a : Complex R) : smul a (vzero : H) = vzero := by
  have h : vadd (smul a (vzero : H)) (smul a (vzero : H)) = vadd (smul a (vzero : H)) vzero := by
    rw [← smul_add, vzero_add, vadd_zero]
  exact vadd_left_cancel h

theorem neg_smul (a : Complex R) (x : H) : smul (Field.neg a) x = vneg (smul a x) := by
  apply vneg_eq_of_vadd_eq_zero; rw [← add_smul, Field.add_neg, zero_smul]

theorem smul_vneg (a : Complex R) (x : H) : smul a (vneg x) = vneg (smul a x) := by
  apply vneg_eq_of_vadd_eq_zero; rw [← smul_add, vadd_neg, smul_zero]

theorem inner_add_right (x y z : H) :
    inner (R := R) x (vadd y z) = Field.add (inner x y) (inner x z) := by
  rw [inner_conj_symm (vadd y z) x, inner_add_left, Complex.conj_add,
      ← inner_conj_symm, ← inner_conj_symm]

theorem inner_smul_right (a : Complex R) (x y : H) :
    inner (R := R) x (smul a y) = Field.mul (Complex.conj a) (inner x y) := by
  rw [inner_conj_symm (smul a y) x, inner_smul_left, Complex.conj_mul, ← inner_conj_symm]

theorem inner_neg_left (x y : H) : inner (R := R) (vneg x) y = Field.neg (inner x y) := by
  have h : smul (Field.neg (Field.one : Complex R)) x = vneg x := by rw [neg_smul, one_smul]
  rw [← h, inner_smul_left, Field.neg_mul, Field.one_mul]

theorem inner_neg_right (x y : H) : inner (R := R) x (vneg y) = Field.neg (inner x y) := by
  have h : smul (Field.neg (Field.one : Complex R)) y = vneg y := by rw [neg_smul, one_smul]
  rw [← h, inner_smul_right]
  have hc : Complex.conj (Field.neg (Field.one : Complex R)) = Field.neg Field.one := by
    apply Complex.ext
    · rfl
    · show Field.neg (Field.neg Field.zero) = Field.neg Field.zero
      rw [Field.neg_zero, Field.neg_zero]
  rw [hc, Field.neg_mul, Field.one_mul]

/-- Parallelogram law in any inner product space: ‖x+y‖² + ‖x-y‖² = 2‖x‖² + 2‖y‖². -/
theorem parallelogram (x y : H) :
    Field.add (normSqVec (R := R) (vadd x y)) (normSqVec (R := R) (vsub x y)) =
    Field.add (Field.add (normSqVec (R := R) x) (normSqVec (R := R) x))
              (Field.add (normSqVec (R := R) y) (normSqVec (R := R) y)) := by
  unfold normSqVec vsub
  have h1 : inner (R := R) (vadd x y) (vadd x y) =
      Field.add (Field.add (inner x x) (inner x y)) (Field.add (inner y x) (inner y y)) := by
    rw [inner_add_left, inner_add_right, inner_add_right]
  have h2 : inner (R := R) (vadd x (vneg y)) (vadd x (vneg y)) =
      Field.add (Field.add (inner x x) (Field.neg (inner x y)))
                (Field.add (Field.neg (inner y x)) (inner y y)) := by
    rw [inner_add_left, inner_add_right, inner_add_right,
        inner_neg_right, inner_neg_left, inner_neg_right, inner_neg_left, Field.neg_neg]
  have hsum : Field.add (inner (R := R) (vadd x y) (vadd x y))
                        (inner (R := R) (vadd x (vneg y)) (vadd x (vneg y))) =
      Field.add (Field.add (inner x x) (inner x x)) (Field.add (inner y y) (inner y y)) := by
    rw [h1, h2]
    have hcancel : ∀ a b c : Complex R, Field.add (Field.add a c) (Field.add b (Field.neg c)) = Field.add a b := fun a b c => by
      rw [Field.add_swap, Field.add_neg, Field.add_zero]
    have hcancel2 : ∀ a b c : Complex R, Field.add (Field.add c a) (Field.add (Field.neg c) b) = Field.add a b := fun a b c => by
      rw [Field.add_swap, Field.add_neg, Field.zero_add]
    rw [Field.add_swap, hcancel (inner x x) (inner x x) (inner x y),
        hcancel2 (inner y y) (inner y y) (inner y x)]
  exact congrArg Complex.re hsum

theorem normSqVec_add_le (x y : H) :
    CompleteOrderedField.le (normSqVec (R := R) (vadd x y))
      (Field.add (Field.add (normSqVec (R := R) x) (normSqVec (R := R) x))
                 (Field.add (normSqVec (R := R) y) (normSqVec (R := R) y))) := by
  have hnn : CompleteOrderedField.le Field.zero (normSqVec (R := R) (vsub x y)) := inner_self_nonneg _
  have hle := CompleteOrderedField.add_le_add_left Field.zero _ (normSqVec (R := R) (vadd x y)) hnn
  rw [Field.add_zero, parallelogram] at hle
  exact hle

theorem normSqVec_sub_of_orthog {x y : H} (h : inner (R := R) x y = Field.zero) :
    normSqVec (R := R) (vsub x y) = Field.add (normSqVec (R := R) x) (normSqVec (R := R) y) := by
  unfold normSqVec vsub
  have hyx : inner (R := R) y x = Field.zero := by
    rw [inner_conj_symm, h]
    exact Complex.ext rfl Field.neg_zero
  have hexp : inner (R := R) (vadd x (vneg y)) (vadd x (vneg y)) =
      Field.add (inner x x) (inner y y) := by
    rw [inner_add_left, inner_add_right, inner_add_right,
        inner_neg_right, inner_neg_left, inner_neg_right, inner_neg_left, Field.neg_neg,
        h, hyx, Field.neg_zero, Field.add_zero, Field.zero_add]
  exact congrArg Complex.re hexp

end InnerProductSpace

/-- Completeness of an inner product space (Hilbert space). -/
def IsComplete (R : Type u) (H : Type v) [CompleteOrderedField R] [InnerProductSpace R H] : Prop :=
  ∀ (seq : Nat → H),
    (∀ eps : R, CompleteOrderedField.lt Field.zero eps →
      ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
        CompleteOrderedField.lt (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (seq m) (seq n))) eps) →
    ∃ x : H, ∀ eps : R, CompleteOrderedField.lt Field.zero eps →
      ∃ N : Nat, ∀ n : Nat, N ≤ n →
        CompleteOrderedField.lt (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (seq n) x)) eps

/-- Separability of an inner product space (existence of a countable dense sequence). -/
def IsSeparable (R : Type u) (H : Type v) [CompleteOrderedField R] [InnerProductSpace R H] : Prop :=
  ∃ d : Nat → H, ∀ (x : H) (eps : R), CompleteOrderedField.lt Field.zero eps →
    ∃ n : Nat, CompleteOrderedField.lt (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub x (d n))) eps

class HilbertSpace (R : Type u) (H : Type v) [CompleteOrderedField R]
    extends InnerProductSpace R H where
  complete : IsComplete R H

/-- A bounded linear operator T ∈ L(H) with its Hilbert-space adjoint T*. -/
structure BoundedOp (R : Type u) (H : Type v) [CompleteOrderedField R] [InnerProductSpace R H] where
  toFun : H → H
  map_add : ∀ x y : H, toFun (AddCommGroup.vadd x y) = AddCommGroup.vadd (toFun x) (toFun y)
  map_smul : ∀ (a : Complex R) (x : H), toFun (InnerProductSpace.smul a x) = InnerProductSpace.smul a (toFun x)
  adjoint : H → H
  adj_add : ∀ x y : H, adjoint (AddCommGroup.vadd x y) = AddCommGroup.vadd (adjoint x) (adjoint y)
  adj_smul : ∀ (a : Complex R) (x : H), adjoint (InnerProductSpace.smul a x) = InnerProductSpace.smul a (adjoint x)
  adjoint_spec : ∀ x y : H, InnerProductSpace.inner (R := R) (toFun x) y = InnerProductSpace.inner (R := R) x (adjoint y)
  bounded : ∃ M : R, CompleteOrderedField.le Field.zero M ∧
    ∀ x : H, CompleteOrderedField.le (InnerProductSpace.normSqVec (R := R) (toFun x))
                                     (Field.mul M (InnerProductSpace.normSqVec (R := R) x))

namespace BoundedOp

variable {R : Type u} {H : Type v} [CompleteOrderedField R] [InnerProductSpace R H]

def pow (T : BoundedOp R H) : Nat → H → H
  | 0, x => x
  | k + 1, x => T.toFun (pow T k x)

def adjPow (T : BoundedOp R H) : Nat → H → H
  | 0, x => x
  | k + 1, x => T.adjoint (adjPow T k x)

theorem map_zero (T : BoundedOp R H) : T.toFun AddCommGroup.vzero = AddCommGroup.vzero := by
  have h := T.map_smul Field.zero AddCommGroup.vzero
  rw [InnerProductSpace.zero_smul, InnerProductSpace.zero_smul] at h; exact h

theorem adj_zero (T : BoundedOp R H) : T.adjoint AddCommGroup.vzero = AddCommGroup.vzero := by
  have h := T.adj_smul Field.zero AddCommGroup.vzero
  rw [InnerProductSpace.zero_smul, InnerProductSpace.zero_smul] at h; exact h

theorem adj_neg (T : BoundedOp R H) (x : H) :
    T.adjoint (AddCommGroup.vneg x) = AddCommGroup.vneg (T.adjoint x) := by
  apply AddCommGroup.vneg_eq_of_vadd_eq_zero
  rw [← T.adj_add, AddCommGroup.vadd_neg, T.adj_zero]

theorem pow_add_one (T : BoundedOp R H) (k : Nat) (x : H) :
    pow T (k + 1) x = pow T k (T.toFun x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change T.toFun (pow T (k + 1) x) = T.toFun (pow T k (T.toFun x))
    rw [ih]

/-- Binomial coefficients C(m, k). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, k + 1 => binom m k + binom m (k + 1)

/-- Signed scalar (-1)^d * c as a Complex R. -/
def signedNat (d c : Nat) : Complex R :=
  if d % 2 = 0 then Complex.ofReal (Field.natCast c)
  else Field.neg (Complex.ofReal (Field.natCast c))

theorem signedNat_add (d c₁ c₂ : Nat) :
    signedNat (R := R) d (c₁ + c₂) = Field.add (signedNat d c₁) (signedNat d c₂) := by
  unfold signedNat
  by_cases h : d % 2 = 0
  · simp only [h, ↓reduceIte]
    apply Complex.ext
    · exact Field.natCast_add c₁ c₂
    · exact (Field.zero_add Field.zero).symm
  · simp only [h, ↓reduceIte]
    rw [← Field.neg_add_distrib]
    congr 1
    apply Complex.ext
    · exact Field.natCast_add c₁ c₂
    · exact (Field.zero_add Field.zero).symm

theorem signedNat_succ (d c : Nat) :
    signedNat (R := R) (d + 1) c = Field.neg (signedNat d c) := by
  unfold signedNat
  by_cases h : d % 2 = 0
  · have h1 : (d + 1) % 2 ≠ 0 := by omega
    simp only [h, h1, ↓reduceIte]
  · have h1 : (d + 1) % 2 = 0 := by omega
    simp only [h, h1, ↓reduceIte, Field.neg_neg]

/-- Partial sum ∑_{k=0}^{j} (-1)^{m-k} C(m, k) T^{*k} T^k x. -/
def betaPartial (m : Nat) (T : BoundedOp R H) (x : H) : Nat → H
  | 0 => InnerProductSpace.smul (signedNat (R := R) m (binom m 0)) x
  | j + 1 => AddCommGroup.vadd (betaPartial m T x j)
               (InnerProductSpace.smul (signedNat (R := R) (m - (j + 1)) (binom m (j + 1)))
                 (adjPow T (j + 1) (pow T (j + 1) x)))

/-- The exact m-isometry operator β_m(T) x = ∑_{k=0}^{m} (-1)^{m-k} C(m, k) T^{*k} T^k x. -/
def betaOp (m : Nat) (T : BoundedOp R H) (x : H) : H :=
  betaPartial m T x m

/-- Exact definition of an m-isometry from Agler-Stankus and Müller (Question 11). -/
def IsMIsometry (m : Nat) (T : BoundedOp R H) : Prop :=
  ∀ x : H, betaOp m T x = AddCommGroup.vzero

theorem betaPartial_pascal (m : Nat) (T : BoundedOp R H) (x : H) :
    ∀ j, j ≤ m →
      betaPartial (m + 1) T x j =
      AddCommGroup.vadd
        (AddCommGroup.vneg (betaPartial m T x j))
        (match j with
         | 0 => AddCommGroup.vzero
         | j' + 1 => T.adjoint (betaPartial m T (T.toFun x) j')) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [betaPartial, binom, signedNat_succ, InnerProductSpace.neg_smul,
               AddCommGroup.vadd_zero]
  | succ j ih =>
    intro hj
    have hjle : j ≤ m := by omega
    have hprev := ih hjle
    simp only [betaPartial]
    rw [hprev]
    have hsub1 : m + 1 - (j + 1) = m - j := by omega
    have hsub2 : m - j = (m - (j + 1)) + 1 := by omega
    rw [hsub1, binom, signedNat_add, InnerProductSpace.add_smul]
    have hterm1 : InnerProductSpace.smul (signedNat (R := R) (m - j) (binom m j))
                    (adjPow T (j + 1) (pow T (j + 1) x)) =
                  T.adjoint (InnerProductSpace.smul (signedNat (R := R) (m - j) (binom m j))
                    (adjPow T j (pow T j (T.toFun x)))) := by
      rw [T.adj_smul, pow_add_one]; rfl
    have hterm2 : InnerProductSpace.smul (signedNat (R := R) (m - j) (binom m (j + 1)))
                    (adjPow T (j + 1) (pow T (j + 1) x)) =
                  AddCommGroup.vneg (InnerProductSpace.smul (signedNat (R := R) (m - (j + 1)) (binom m (j + 1)))
                    (adjPow T (j + 1) (pow T (j + 1) x))) := by
      rw [hsub2, signedNat_succ, InnerProductSpace.neg_smul]
    rw [hterm1, hterm2]
    cases j with
    | zero =>
      simp only [betaPartial, AddCommGroup.vadd_zero, AddCommGroup.vneg_vadd, Nat.sub_zero]
      rw [AddCommGroup.vadd_comm (T.adjoint _), ← AddCommGroup.vadd_assoc]; rfl
    | succ j' =>
      simp only [betaPartial, T.adj_add, AddCommGroup.vneg_vadd]
      rw [AddCommGroup.vadd_comm (T.adjoint _), AddCommGroup.vadd_assoc,
          ← AddCommGroup.vadd_assoc (T.adjoint _),
          AddCommGroup.vadd_comm (T.adjoint _) (AddCommGroup.vneg _),
          AddCommGroup.vadd_assoc (AddCommGroup.vneg _),
          ← AddCommGroup.vadd_assoc, ← AddCommGroup.vadd_assoc,
          AddCommGroup.vadd_assoc (AddCommGroup.vadd _ _),
          AddCommGroup.vadd_assoc (AddCommGroup.vneg _),
          ← AddCommGroup.vadd_assoc (AddCommGroup.vadd _ _)]
      simp only [AddCommGroup.vadd_assoc]

theorem binom_gt_zero : ∀ m k, m < k → binom m k = 0 := by
  intro m
  induction m with
  | zero => intro k hk; cases k with | zero => omega | succ k' => rfl
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      simp only [binom]
      rw [ih k' (by omega), ih (k' + 1) (by omega)]

theorem binom_self (m : Nat) : binom m m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [binom, ih, binom_gt_zero m (m + 1) (by omega)]

/-- Exact Pascal recurrence: β_{m+1}(T) x = T* (β_m(T) (T x)) - β_m(T) x. -/
theorem betaOp_succ (m : Nat) (T : BoundedOp R H) (x : H) :
    betaOp (m + 1) T x =
    AddCommGroup.vadd (AddCommGroup.vneg (betaOp m T x))
                           (T.adjoint (betaOp m T (T.toFun x))) := by
  unfold betaOp
  simp only [betaPartial]
  rw [betaPartial_pascal m T x m (Nat.le_refl m)]
  have hcone : Complex.ofReal (Field.one : R) = (Field.one : Complex R) := rfl
  cases m with
  | zero =>
    simp only [betaPartial, binom, signedNat, Nat.sub_self, Nat.zero_mod, ↓reduceIte,
               Nat.add_zero, Field.natCast_one, AddCommGroup.vadd_zero, adjPow, pow]
    rw [hcone, InnerProductSpace.one_smul, InnerProductSpace.one_smul, InnerProductSpace.one_smul]
  | succ m' =>
    simp only [betaPartial, Nat.sub_self, binom_self, signedNat, Nat.zero_mod,
               ↓reduceIte, Field.natCast_one, T.adj_add]
    rw [hcone, InnerProductSpace.one_smul, InnerProductSpace.one_smul, InnerProductSpace.one_smul,
        AddCommGroup.vadd_assoc, pow_add_one, pow_add_one]
    rfl

/-- Every m-isometry is an m'-isometry for all m' ≥ m. -/
theorem isMIsometry_of_le {m m' : Nat} (hle : m ≤ m') {T : BoundedOp R H}
    (hT : IsMIsometry m T) : IsMIsometry m' T := by
  induction m' with
  | zero =>
    have hm : m = 0 := by omega
    rw [← hm]; exact hT
  | succ k ih =>
    by_cases hmk : m ≤ k
    · intro x
      rw [betaOp_succ, ih hmk x, ih hmk (T.toFun x), AddCommGroup.vneg_zero,
          T.adj_zero, AddCommGroup.vzero_add]
    · have hm : m = k + 1 := by omega
      rw [← hm]; exact hT

/-- Characterization of 1-isometries: β₁(T) = 0 ↔ T* T = I. -/
theorem isMIsometry_one_spec {T : BoundedOp R H} (hT : IsMIsometry 1 T) (x : H) :
    T.adjoint (T.toFun x) = x := by
  have h := hT x
  unfold betaOp betaPartial at h
  unfold betaPartial at h
  simp only [binom, Nat.sub_self, Nat.add_zero, signedNat, Nat.zero_mod, Nat.reduceMod,
             ↓reduceIte, Field.natCast_one, adjPow, pow] at h
  have hcone : Complex.ofReal (Field.one : R) = (Field.one : Complex R) := rfl
  have h10 : (1 : Nat) ≠ 0 := by omega
  simp only [h10, ↓reduceIte] at h
  rw [hcone, InnerProductSpace.neg_smul, InnerProductSpace.one_smul, InnerProductSpace.one_smul] at h
  have h3 := AddCommGroup.vneg_eq_of_vadd_eq_zero h
  rw [AddCommGroup.vneg_vneg] at h3
  exact h3

theorem isMIsometry_one_inner {T : BoundedOp R H} (hT : IsMIsometry 1 T) (x y : H) :
    InnerProductSpace.inner (R := R) (T.toFun x) (T.toFun y) =
    InnerProductSpace.inner (R := R) x y := by
  rw [T.adjoint_spec, isMIsometry_one_spec hT y]

end BoundedOp

/-- T ∈ L(H) is unitarily equivalent to A|_M for an A-invariant subspace M ⊂ K:
    there exists a linear isometry U : H → K intertwining T and A (so M = ran(U) is
    A-invariant and U : H → M is a unitary equivalence between T and A|_M). -/
def IsUnitarilyEquivToRestriction {R : Type u} {K : Type v} {H : Type w}
    [CompleteOrderedField R] [InnerProductSpace R K] [InnerProductSpace R H]
    (A : BoundedOp R K) (T : BoundedOp R H) : Prop :=
  ∃ U : H → K,
    (∀ x y, InnerProductSpace.inner (R := R) (U x) (U y) = InnerProductSpace.inner (R := R) x y) ∧
    (∀ x, U (T.toFun x) = A.toFun (U x))

/-- Key obstruction lemma: unitary equivalence to A|_M forces ‖T x‖² ≤ M ‖x‖² for any bound M of A. -/
theorem norm_bound_of_unitarily_equiv {R : Type u} {K : Type v} {H : Type w}
    [CompleteOrderedField R] [InnerProductSpace R K] [InnerProductSpace R H]
    {A : BoundedOp R K} {T : BoundedOp R H} {M : R}
    (hA : ∀ v : K, CompleteOrderedField.le (InnerProductSpace.normSqVec (R := R) (A.toFun v))
                                           (Field.mul M (InnerProductSpace.normSqVec (R := R) v)))
    (heq : IsUnitarilyEquivToRestriction A T) (x : H) :
    CompleteOrderedField.le (InnerProductSpace.normSqVec (R := R) (T.toFun x))
                            (Field.mul M (InnerProductSpace.normSqVec (R := R) x)) := by
  obtain ⟨U, hisom, hinter⟩ := heq
  have hTx : InnerProductSpace.normSqVec (R := R) (T.toFun x) =
             InnerProductSpace.normSqVec (R := R) (A.toFun (U x)) := by
    unfold InnerProductSpace.normSqVec
    rw [← hinter x, hisom (T.toFun x) (T.toFun x)]
  have hx : InnerProductSpace.normSqVec (R := R) x =
            InnerProductSpace.normSqVec (R := R) (U x) := by
    unfold InnerProductSpace.normSqVec
    rw [hisom x x]
  rw [hTx, hx]
  exact hA (U x)

/-! ## 3. Complete Disproof for m ≥ 3 via 2D Jordan Blocks on ℂ² -/

/-- The 2-dimensional complex Hilbert space ℂ². -/
abbrev C2 (R : Type u) := Complex R × Complex R

namespace C2

variable {R : Type u} [CompleteOrderedField R]

instance : InnerProductSpace R (C2 R) where
  vzero := (Field.zero, Field.zero)
  vadd x y := (Field.add x.1 y.1, Field.add x.2 y.2)
  vneg x := (Field.neg x.1, Field.neg x.2)
  smul a x := (Field.mul a x.1, Field.mul a x.2)
  inner x y := Field.add (Field.mul x.1 (Complex.conj y.1)) (Field.mul x.2 (Complex.conj y.2))
  vadd_assoc x y z := Prod.ext (Field.add_assoc _ _ _) (Field.add_assoc _ _ _)
  vzero_add x := Prod.ext (Field.zero_add _) (Field.zero_add _)
  vadd_neg x := Prod.ext (Field.add_neg _) (Field.add_neg _)
  vadd_comm x y := Prod.ext (Field.add_comm _ _) (Field.add_comm _ _)
  smul_add a x y := Prod.ext (Field.left_distrib _ _ _) (Field.left_distrib _ _ _)
  add_smul a b x := Prod.ext (Field.right_distrib _ _ _) (Field.right_distrib _ _ _)
  mul_smul a b x := Prod.ext (Field.mul_assoc _ _ _) (Field.mul_assoc _ _ _)
  one_smul x := Prod.ext (Field.one_mul _) (Field.one_mul _)
  inner_add_left x y z := by
    simp only [Field.right_distrib, Field.add_swap]
  inner_smul_left a x y := by
    simp only [Field.left_distrib, Field.mul_assoc]
  inner_conj_symm x y := by
    rw [Complex.conj_add, Complex.conj_mul, Complex.conj_mul,
        Complex.conj_conj, Complex.conj_conj, Field.mul_comm y.1, Field.mul_comm y.2]
  inner_self_im x := by
    rw [Complex.mul_conj_self, Complex.mul_conj_self]
    exact Field.zero_add Field.zero
  inner_self_nonneg x := by
    rw [Complex.mul_conj_self, Complex.mul_conj_self]
    exact CompleteOrderedField.add_nonneg (Complex.normSq_nonneg x.1) (Complex.normSq_nonneg x.2)
  inner_self_eq_zero x h := by
    rw [Complex.mul_conj_self, Complex.mul_conj_self] at h
    have h' : Field.add (Complex.normSq x.1) (Complex.normSq x.2) = Field.zero := h
    have h1 : CompleteOrderedField.le (Complex.normSq x.1) Field.zero := by
      have := CompleteOrderedField.add_le_add_left Field.zero (Complex.normSq x.2) (Complex.normSq x.1)
                (Complex.normSq_nonneg x.2)
      rw [Field.add_zero, h'] at this; exact this
    have hx1 : Complex.normSq x.1 = Field.zero :=
      CompleteOrderedField.le_antisymm _ _ h1 (Complex.normSq_nonneg x.1)
    have hx2 : Complex.normSq x.2 = Field.zero := by
      rw [hx1, Field.zero_add] at h'; exact h'
    exact Prod.ext ((Complex.normSq_eq_zero_iff x.1).mp hx1) ((Complex.normSq_eq_zero_iff x.2).mp hx2)

/-- Jordan block operator T_c = [[1, c], [0, 1]] on ℂ². -/
def jordanOp (c : Nat) : BoundedOp R (C2 R) where
  toFun x := (Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast c)) x.2), x.2)
  map_add x y := Prod.ext (by
    show Field.add (Field.add x.1 y.1) (Field.mul (Complex.ofReal (Field.natCast c)) (Field.add x.2 y.2)) =
         Field.add (Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast c)) x.2))
                   (Field.add y.1 (Field.mul (Complex.ofReal (Field.natCast c)) y.2))
    rw [Field.left_distrib, Field.add_swap]) rfl
  map_smul a x := Prod.ext (by
    show Field.add (Field.mul a x.1) (Field.mul (Complex.ofReal (Field.natCast c)) (Field.mul a x.2)) =
         Field.mul a (Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast c)) x.2))
    rw [Field.left_distrib, ← Field.mul_assoc, Field.mul_comm (Complex.ofReal _) a, Field.mul_assoc]) rfl
  adjoint x := (x.1, Field.add (Field.mul (Complex.ofReal (Field.natCast c)) x.1) x.2)
  adj_add x y := Prod.ext rfl (by
    show Field.add (Field.mul (Complex.ofReal (Field.natCast c)) (Field.add x.1 y.1)) (Field.add x.2 y.2) =
         Field.add (Field.add (Field.mul (Complex.ofReal (Field.natCast c)) x.1) x.2)
                   (Field.add (Field.mul (Complex.ofReal (Field.natCast c)) y.1) y.2)
    rw [Field.left_distrib, Field.add_swap])
  adj_smul a x := Prod.ext rfl (by
    show Field.add (Field.mul (Complex.ofReal (Field.natCast c)) (Field.mul a x.1)) (Field.mul a x.2) =
         Field.mul a (Field.add (Field.mul (Complex.ofReal (Field.natCast c)) x.1) x.2)
    rw [Field.left_distrib, ← Field.mul_assoc, Field.mul_comm (Complex.ofReal _) a, Field.mul_assoc])
  adjoint_spec x y := by
    show Field.add (Field.mul (Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast c)) x.2)) (Complex.conj y.1))
                   (Field.mul x.2 (Complex.conj y.2)) =
         Field.add (Field.mul x.1 (Complex.conj y.1))
                   (Field.mul x.2 (Complex.conj (Field.add (Field.mul (Complex.ofReal (Field.natCast c)) y.1) y.2)))
    have hconj : Complex.conj (Complex.ofReal (Field.natCast c : R)) = Complex.ofReal (Field.natCast c : R) :=
      Complex.ext rfl Field.neg_zero
    rw [Field.right_distrib, Complex.conj_add, Complex.conj_mul, hconj, Field.left_distrib, Field.add_assoc]
    congr 1; congr 1
    rw [Field.mul_assoc, ← Field.mul_assoc (Complex.ofReal (Field.natCast c : R)) x.2,
        Field.mul_comm (Complex.ofReal (Field.natCast c : R)) x.2, Field.mul_assoc]
  bounded := by
    let cc : R := Field.natCast c
    let M : R := Field.add (Field.add Field.one Field.one)
                           (Field.add (Field.mul cc cc) (Field.mul cc cc))
    refine ⟨Field.add M Field.one, ?_, fun x => ?_⟩
    · exact CompleteOrderedField.add_nonneg
        (CompleteOrderedField.add_nonneg
          (CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one CompleteOrderedField.zero_le_one)
          (CompleteOrderedField.add_nonneg (CompleteOrderedField.sq_nonneg cc) (CompleteOrderedField.sq_nonneg cc)))
        CompleteOrderedField.zero_le_one
    · have hnormL : InnerProductSpace.normSqVec (R := R)
          ((Field.add x.1 (Field.mul (Complex.ofReal cc) x.2), x.2) : C2 R) =
          Field.add (Complex.normSq (Field.add x.1 (Field.mul (Complex.ofReal cc) x.2))) (Complex.normSq x.2) := by
        unfold InnerProductSpace.normSqVec
        show (Field.add (Field.mul (Field.add x.1 (Field.mul (Complex.ofReal cc) x.2))
                                   (Complex.conj (Field.add x.1 (Field.mul (Complex.ofReal cc) x.2))))
                        (Field.mul x.2 (Complex.conj x.2))).re = _
        rw [Complex.mul_conj_self, Complex.mul_conj_self]; rfl
      have hnormR : InnerProductSpace.normSqVec (R := R) x =
          Field.add (Complex.normSq x.1) (Complex.normSq x.2) := by
        unfold InnerProductSpace.normSqVec
        show (Field.add (Field.mul x.1 (Complex.conj x.1)) (Field.mul x.2 (Complex.conj x.2))).re = _
        rw [Complex.mul_conj_self, Complex.mul_conj_self]; rfl
      rw [hnormL, hnormR]
      have h1 := Complex.normSq_add_le x.1 (Field.mul (Complex.ofReal cc) x.2)
      rw [Complex.normSq_mul, Complex.normSq_ofReal] at h1
      have h2 := CompleteOrderedField.add_le_add h1 (CompleteOrderedField.le_refl (Complex.normSq x.2))
      have htwo_le : CompleteOrderedField.le (Field.add Field.one Field.one) (Field.add M Field.one) := by
        have hnn := CompleteOrderedField.add_nonneg
          (CompleteOrderedField.add_nonneg (CompleteOrderedField.sq_nonneg cc) (CompleteOrderedField.sq_nonneg cc))
          CompleteOrderedField.zero_le_one
        have := CompleteOrderedField.add_le_add_left Field.zero _ (Field.add Field.one Field.one) hnn
        rw [Field.add_zero, ← Field.add_assoc] at this; exact this
      have h2c1_le : CompleteOrderedField.le
          (Field.add (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one)
          (Field.add M Field.one) := by
        have hnn : CompleteOrderedField.le (Field.zero : R) (Field.add Field.one Field.one) :=
          CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one CompleteOrderedField.zero_le_one
        have := CompleteOrderedField.add_le_add_left Field.zero _
          (Field.add (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one) hnn
        rw [Field.add_zero] at this
        have heq : Field.add (Field.add (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one)
                             (Field.add Field.one Field.one) = Field.add M Field.one := by
          simp only [M]
          rw [Field.add_comm (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one,
              Field.add_assoc, Field.add_comm (Field.add (Field.mul cc cc) (Field.mul cc cc)),
              ← Field.add_assoc, Field.add_comm Field.one (Field.add Field.one Field.one),
              Field.add_assoc (Field.add Field.one Field.one),
              Field.add_comm Field.one (Field.add (Field.mul cc cc) (Field.mul cc cc)),
              ← Field.add_assoc]
        rw [heq] at this; exact this
      have hL1 : Field.add (Complex.normSq x.1) (Complex.normSq x.1) =
                 Field.mul (Field.add Field.one Field.one) (Complex.normSq x.1) := by
        rw [Field.right_distrib, Field.one_mul]
      have hL2 : Field.add (Field.add (Field.mul (Field.mul cc cc) (Complex.normSq x.2))
                                      (Field.mul (Field.mul cc cc) (Complex.normSq x.2)))
                           (Complex.normSq x.2) =
                 Field.mul (Field.add (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one)
                           (Complex.normSq x.2) := by
        rw [Field.right_distrib, Field.right_distrib, Field.one_mul]
      rw [Field.add_assoc, hL1, hL2] at h2
      rw [Field.left_distrib]
      have hM1 : CompleteOrderedField.le
          (Field.mul (Field.add Field.one Field.one) (Complex.normSq x.1))
          (Field.mul (Field.add M Field.one) (Complex.normSq x.1)) := by
        rw [Field.mul_comm _ (Complex.normSq x.1), Field.mul_comm _ (Complex.normSq x.1)]
        exact CompleteOrderedField.mul_le_mul_of_nonneg_left (Complex.normSq_nonneg x.1) htwo_le
      have hM2 : CompleteOrderedField.le
          (Field.mul (Field.add (Field.add (Field.mul cc cc) (Field.mul cc cc)) Field.one) (Complex.normSq x.2))
          (Field.mul (Field.add M Field.one) (Complex.normSq x.2)) := by
        rw [Field.mul_comm _ (Complex.normSq x.2), Field.mul_comm _ (Complex.normSq x.2)]
        exact CompleteOrderedField.mul_le_mul_of_nonneg_left (Complex.normSq_nonneg x.2) h2c1_le
      exact CompleteOrderedField.le_trans _ _ _ h2 (CompleteOrderedField.add_le_add hM1 hM2)

/-- T_c = [[1, c], [0, 1]] is a 3-isometry on ℂ²! -/
theorem jordanOp_is3Isometry (c : Nat) :
    BoundedOp.IsMIsometry 3 (jordanOp (R := R) c) := by
  intro x
  let C : Complex R := Complex.ofReal (Field.natCast c)
  have hpow : ∀ k : Nat, BoundedOp.pow (jordanOp (R := R) c) k x =
      (Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast k)) (Field.mul C x.2)), x.2) := by
    intro k
    induction k with
    | zero =>
      simp only [BoundedOp.pow]
      apply Prod.ext
      · change x.1 = Field.add x.1 (Field.mul (Complex.ofReal (Field.natCast (K := R) 0)) (Field.mul C x.2))
        have hz : Complex.ofReal (Field.natCast (K := R) 0) = (Field.zero : Complex R) := rfl
        rw [hz, Field.zero_mul, Field.add_zero]
      · rfl
    | succ k ih =>
      change (jordanOp (R := R) c).toFun (BoundedOp.pow (jordanOp (R := R) c) k x) = _
      rw [ih]
      simp only [jordanOp]
      apply Prod.ext
      · rw [Field.add_assoc, Field.natCast_succ]
        have hadd : Complex.ofReal (Field.add (Field.natCast (K := R) k) Field.one) =
                    Field.add (Complex.ofReal (Field.natCast (K := R) k)) Field.one :=
          Complex.ext rfl (Field.zero_add Field.zero).symm
        rw [hadd, Field.right_distrib, Field.one_mul]
      · rfl
  have hadj : ∀ k : Nat, ∀ y : C2 R, BoundedOp.adjPow (jordanOp (R := R) c) k y =
      (y.1, Field.add (Field.mul (Complex.ofReal (Field.natCast k)) (Field.mul C y.1)) y.2) := by
    intro k y
    induction k with
    | zero =>
      simp only [BoundedOp.adjPow]
      apply Prod.ext
      · rfl
      · change y.2 = Field.add (Field.mul (Complex.ofReal (Field.natCast (K := R) 0)) (Field.mul C y.1)) y.2
        have hz : Complex.ofReal (Field.natCast (K := R) 0) = (Field.zero : Complex R) := rfl
        rw [hz, Field.zero_mul, Field.zero_add]
    | succ k ih =>
      change (jordanOp (R := R) c).adjoint (BoundedOp.adjPow (jordanOp (R := R) c) k y) = _
      rw [ih]
      simp only [jordanOp]
      apply Prod.ext
      · rfl
      · rw [← Field.add_assoc, Field.natCast_succ]
        have hadd : Complex.ofReal (Field.add (Field.natCast (K := R) k) Field.one) =
                    Field.add (Complex.ofReal (Field.natCast (K := R) k)) Field.one :=
          Complex.ext rfl (Field.zero_add Field.zero).symm
        rw [hadd, Field.right_distrib, Field.one_mul, Field.add_comm (Field.mul C y.1)]
  -- Direct expansion of β₃(T_c) x = -x + 3 T*T x - 3 T*²T² x + T*³T³ x
  -- Since (T*^k T^k x) has coordinates quadratic in k, the 3rd finite difference is 0!
  unfold BoundedOp.betaOp BoundedOp.betaPartial
  unfold BoundedOp.betaPartial
  unfold BoundedOp.betaPartial
  unfold BoundedOp.betaPartial
  simp only [BoundedOp.binom, BoundedOp.signedNat, hpow, hadj]
  -- Evaluate the 4 terms cleanly using 3 = 1 + 1 + 1
  have h1 : Complex.ofReal (Field.natCast (K := R) 1) = Field.one := Complex.ext Field.natCast_one rfl
  have h2 : Complex.ofReal (Field.natCast (K := R) 2) = Field.add Field.one Field.one :=
    Complex.ext (by rw [Field.natCast_succ, Field.natCast_one]; rfl) (Field.zero_add Field.zero).symm
  have h3 : Complex.ofReal (Field.natCast (K := R) 3) =
      Field.add (Field.add Field.one Field.one) Field.one :=
    Complex.ext (by rw [Field.natCast_succ, Field.natCast_succ, Field.natCast_one]; rfl)
      (by show Field.zero = Field.add (Field.add Field.zero Field.zero) Field.zero; rw [Field.zero_add, Field.zero_add])
  have h32 : (3 - (1 + 1)) % 2 ≠ 0 := by omega
  simp only [Nat.reduceMod, Nat.add_zero, h32, ↓reduceIte, h1, h2, h3]
  -- Helper: -a + 3(a + b) - 3(a + 2b) + (a + 3b) = 0, and -a + 3(a+b+d) - 3(a+2b+4d) + (a+3b+9d) = 0
  have hlin : ∀ u v : Complex R,
      Field.add (Field.add (Field.add (Field.neg u)
        (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.add u v)))
        (Field.mul (Field.neg (Field.add (Field.add Field.one Field.one) Field.one))
          (Field.add u (Field.mul (Field.add Field.one Field.one) v))))
        (Field.add u (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) v)) =
      Field.zero := by
    intro u v
    rw [Field.neg_mul]
    -- Expand 3(u+v) and -3(u+2v)
    have h3x : ∀ z : Complex R,
        Field.mul (Field.add (Field.add Field.one Field.one) Field.one) z =
        Field.add (Field.add z z) z := fun z => by
      rw [Field.right_distrib, Field.right_distrib, Field.one_mul]
    have h2x : ∀ z : Complex R,
        Field.mul (Field.add Field.one Field.one) z = Field.add z z := fun z => by
      rw [Field.right_distrib, Field.one_mul]
    rw [h3x, h3x, h3x, h2x]
    -- Simplify by collecting u's and v's
    have hcollect_u : ∀ a b : Complex R,
        Field.add (Field.add (Field.add (Field.neg a) (Field.add (Field.add (Field.add a b) (Field.add a b)) (Field.add a b)))
                             (Field.neg (Field.add (Field.add (Field.add a (Field.add b b)) (Field.add a (Field.add b b)))
                                                   (Field.add a (Field.add b b)))))
                  (Field.add a (Field.add (Field.add b b) b)) = Field.zero := by
      intro a b
      -- Pair (-a) with (+a), and (+3(a+b)) with (-3(a+2b)) + 3b
      have h1 : Field.add (Field.add (Field.add a b) (Field.add a b)) (Field.add a b) =
                Field.add (Field.add (Field.add a a) a) (Field.add (Field.add b b) b) := by
        rw [Field.add_swap a b a b, Field.add_swap (Field.add a a) (Field.add b b) a b]
      have h2 : Field.add (Field.add (Field.add a (Field.add b b)) (Field.add a (Field.add b b)))
                          (Field.add a (Field.add b b)) =
                Field.add (Field.add (Field.add a a) a)
                          (Field.add (Field.add (Field.add b b) b) (Field.add (Field.add b b) b)) := by
        rw [Field.add_swap a (Field.add b b) a (Field.add b b),
            Field.add_swap (Field.add a a) _ a (Field.add b b)]
        congr 1
        rw [Field.add_assoc (Field.add b b) (Field.add b b) (Field.add b b),
            Field.add_swap (Field.add b b) b (Field.add b b) b]
        rw [Field.add_assoc (Field.add b b) (Field.add b b) (Field.add b b)]
      rw [h1, h2, Field.neg_add_distrib (Field.add (Field.add a a) a),
          Field.neg_add_distrib (Field.add (Field.add b b) b)]
      let A := Field.add (Field.add a a) a
      let B := Field.add (Field.add b b) b
      change Field.add (Field.add (Field.add (Field.neg a) (Field.add A B))
                                  (Field.add (Field.neg A) (Field.add (Field.neg B) (Field.neg B))))
                       (Field.add a B) = Field.zero
      rw [Field.add_swap (Field.neg a) (Field.add A B) (Field.neg A) (Field.add (Field.neg B) (Field.neg B)),
          Field.add_assoc A B (Field.add (Field.neg B) (Field.neg B)),
          ← Field.add_assoc B (Field.neg B) (Field.neg B), Field.add_neg, Field.zero_add,
          Field.add_assoc (Field.neg a) (Field.neg A),
          ← Field.add_assoc (Field.neg A) A (Field.neg B), Field.neg_add, Field.zero_add,
          Field.add_swap (Field.neg a) (Field.neg B) a B,
          Field.neg_add, Field.neg_add, Field.zero_add]
    exact hcollect_u u v
  have hquad : ∀ u v d : Complex R,
      Field.add (Field.add (Field.add (Field.neg u)
        (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
          (Field.add (Field.add v d) u)))
        (Field.mul (Field.neg (Field.add (Field.add Field.one Field.one) Field.one))
          (Field.add (Field.mul (Field.add Field.one Field.one)
            (Field.add v (Field.mul (Field.add Field.one Field.one) d))) u)))
        (Field.add (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
          (Field.add v (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) d))) u) =
      Field.zero := by
    intro u v d
    -- Split into linear part in (u, v) + pure d part: 3d - 3(4d) + 9d = 0!
    have h3x : ∀ z : Complex R,
        Field.mul (Field.add (Field.add Field.one Field.one) Field.one) z =
        Field.add (Field.add z z) z := fun z => by
      rw [Field.right_distrib, Field.right_distrib, Field.one_mul]
    have h2x : ∀ z : Complex R,
        Field.mul (Field.add Field.one Field.one) z = Field.add z z := fun z => by
      rw [Field.right_distrib, Field.one_mul]
    -- Rewrite each term as (linear part) + (d part)
    have hA : Field.add (Field.add v d) u = Field.add (Field.add u v) d := by
      rw [Field.add_comm (Field.add v d) u, ← Field.add_assoc]
    have hB : Field.add (Field.mul (Field.add Field.one Field.one)
                (Field.add v (Field.mul (Field.add Field.one Field.one) d))) u =
              Field.add (Field.add u (Field.mul (Field.add Field.one Field.one) v))
                        (Field.mul (Field.add Field.one Field.one) (Field.mul (Field.add Field.one Field.one) d)) := by
      rw [Field.left_distrib, Field.add_comm _ u, ← Field.add_assoc]
    have hC : Field.add (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
                (Field.add v (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) d))) u =
              Field.add (Field.add u (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) v))
                        (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
                          (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) d)) := by
      rw [Field.left_distrib, Field.add_comm _ u, ← Field.add_assoc]
    rw [hA, hB, hC,
        Field.left_distrib (Field.add (Field.add Field.one Field.one) Field.one) (Field.add u v) d,
        Field.left_distrib (Field.neg (Field.add (Field.add Field.one Field.one) Field.one))]
    -- Group linear parts together (which sum to 0 by hlin u v) and d parts together!
    let three : Complex R := Field.add (Field.add Field.one Field.one) Field.one
    let two : Complex R := Field.add Field.one Field.one
    let L0 := Field.neg u
    let L1 := Field.mul three (Field.add u v)
    let L2 := Field.mul (Field.neg three) (Field.add u (Field.mul two v))
    let L3 := Field.add u (Field.mul three v)
    let D1 := Field.mul three d
    let D2 := Field.mul (Field.neg three) (Field.mul two (Field.mul two d))
    let D3 := Field.mul three (Field.mul three d)
    change Field.add (Field.add (Field.add L0 (Field.add L1 D1)) (Field.add L2 D2)) (Field.add L3 D3) = Field.zero
    have hgroup : Field.add (Field.add (Field.add L0 (Field.add L1 D1)) (Field.add L2 D2)) (Field.add L3 D3) =
                  Field.add (Field.add (Field.add (Field.add L0 L1) L2) L3) (Field.add (Field.add D1 D2) D3) := by
      rw [← Field.add_assoc L0 L1 D1, Field.add_swap (Field.add L0 L1) D1 L2 D2,
          Field.add_swap (Field.add (Field.add L0 L1) L2) (Field.add D1 D2) L3 D3]
    rw [hgroup, hlin u v, Field.zero_add]
    -- Now prove D1 + D2 + D3 = 3d - 12d + 9d = 0!
    change Field.add (Field.add (Field.mul three d) (Field.mul (Field.neg three) (Field.mul two (Field.mul two d))))
                     (Field.mul three (Field.mul three d)) = Field.zero
    rw [Field.neg_mul, ← Field.mul_neg, ← Field.left_distrib, ← Field.left_distrib]
    -- Show d + (-(two*(two*d))) + (three*d) = 0, i.e., 1 - 4 + 3 = 0!
    have h143 : Field.add (Field.add d (Field.neg (Field.mul two (Field.mul two d)))) (Field.mul three d) = Field.zero := by
      simp only [two, three]
      rw [h2x, h2x, h3x]
      -- d + (-(d+d+(d+d))) + (d+d+d) = 0
      rw [Field.add_comm (Field.add d _), ← Field.add_assoc,
          Field.add_comm (Field.add (Field.add d d) d) d]
      have h4 : Field.add d (Field.add (Field.add d d) d) = Field.add (Field.add d d) (Field.add d d) := by
        rw [← Field.add_assoc d (Field.add d d) d, Field.add_comm d (Field.add d d), Field.add_assoc]
      rw [h4, Field.add_neg]
    rw [h143, Field.mul_zero]
  apply Prod.ext
  · change Field.add (Field.add (Field.add (Field.mul (Field.neg Field.one) x.1)
        (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.add x.1 (Field.mul Field.one (Field.mul C x.2)))))
        (Field.mul (Field.neg (Field.add (Field.add Field.one Field.one) Field.one))
          (Field.add x.1 (Field.mul (Field.add Field.one Field.one) (Field.mul C x.2)))))
        (Field.mul Field.one (Field.add x.1 (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.mul C x.2)))) = Field.zero
    rw [Field.neg_mul, Field.one_mul, Field.one_mul, Field.one_mul]
    exact hlin x.1 (Field.mul C x.2)
  · change Field.add (Field.add (Field.add (Field.mul (Field.neg Field.one) x.2)
        (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
          (Field.add (Field.mul Field.one (Field.mul C (Field.add x.1 (Field.mul Field.one (Field.mul C x.2))))) x.2)))
        (Field.mul (Field.neg (Field.add (Field.add Field.one Field.one) Field.one))
          (Field.add (Field.mul (Field.add Field.one Field.one)
            (Field.mul C (Field.add x.1 (Field.mul (Field.add Field.one Field.one) (Field.mul C x.2))))) x.2)))
        (Field.mul Field.one (Field.add (Field.mul (Field.add (Field.add Field.one Field.one) Field.one)
          (Field.mul C (Field.add x.1 (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.mul C x.2))))) x.2)) = Field.zero
    rw [Field.neg_mul, Field.one_mul, Field.one_mul, Field.one_mul, Field.one_mul,
        Field.left_distrib C, Field.left_distrib C, Field.left_distrib C]
    have hc1 : Field.mul C (Field.mul (Field.add Field.one Field.one) (Field.mul C x.2)) =
               Field.mul (Field.add Field.one Field.one) (Field.mul C (Field.mul C x.2)) := by
      rw [← Field.mul_assoc, Field.mul_comm C _, Field.mul_assoc]
    have hc2 : Field.mul C (Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.mul C x.2)) =
               Field.mul (Field.add (Field.add Field.one Field.one) Field.one) (Field.mul C (Field.mul C x.2)) := by
      rw [← Field.mul_assoc, Field.mul_comm C _, Field.mul_assoc]
    rw [hc1, hc2]
    exact hquad x.2 (Field.mul C x.1) (Field.mul C (Field.mul C x.2))

theorem normSq_jordanOp_e2 (c : Nat) :
    InnerProductSpace.normSqVec (R := R) ((jordanOp (R := R) c).toFun (Field.zero, Field.one)) =
    Field.add (Field.mul (Field.natCast c) (Field.natCast c)) Field.one := by
  unfold InnerProductSpace.normSqVec jordanOp
  show (Field.add (Field.mul (Field.add Field.zero (Field.mul (Complex.ofReal (Field.natCast c)) Field.one))
                             (Complex.conj (Field.add Field.zero (Field.mul (Complex.ofReal (Field.natCast c)) Field.one))))
                  (Field.mul Field.one (Complex.conj Field.one))).re = _
  rw [Field.zero_add, Field.mul_one, Complex.mul_conj_self, Complex.mul_conj_self,
      Complex.normSq_ofReal]
  show Field.add (Field.mul (Field.natCast c) (Field.natCast c))
                 (Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero)) = _
  rw [Field.one_mul, Field.mul_zero, Field.add_zero]

theorem normSq_e2 :
    InnerProductSpace.normSqVec (R := R) ((Field.zero, Field.one) : C2 R) = Field.one := by
  unfold InnerProductSpace.normSqVec
  show (Field.add (Field.mul Field.zero (Complex.conj Field.zero))
                  (Field.mul Field.one (Complex.conj Field.one))).re = Field.one
  rw [Field.zero_mul, Field.zero_add, Complex.mul_conj_self]
  show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
  rw [Field.one_mul, Field.mul_zero, Field.add_zero]

end C2

/-- Question 11 (Complete Disproof for all m ≥ 3, using finite-dimensional ℂ²):
    For every m ≥ 3, NO bounded m-isometry A ∈ L(K) on ANY inner product / Hilbert space K
    (separable or non-separable!) can be universal for all m-isometries on ℂ². -/
theorem muller_q11_no_universal_ge_3 {R : Type u} {K : Type v}
    [CompleteOrderedField R] [InnerProductSpace R K]
    (m : Nat) (hm : 3 ≤ m) (A : BoundedOp R K) :
    ¬ (∀ (T : BoundedOp R (C2 R)), BoundedOp.IsMIsometry m T → IsUnitarilyEquivToRestriction A T) := by
  intro huniv
  obtain ⟨M, _, hM⟩ := A.bounded
  obtain ⟨c, hc⟩ := CompleteOrderedField.archimedean M
  have hT3 : BoundedOp.IsMIsometry 3 (C2.jordanOp (R := R) c) := C2.jordanOp_is3Isometry c
  have hTm : BoundedOp.IsMIsometry m (C2.jordanOp (R := R) c) := BoundedOp.isMIsometry_of_le hm hT3
  have hbd := norm_bound_of_unitarily_equiv hM (huniv _ hTm) (Field.zero, Field.one)
  rw [C2.normSq_jordanOp_e2, C2.normSq_e2, Field.mul_one] at hbd
  -- We have c² + 1 ≤ M < c, impossible since c ≤ c² < c² + 1!
  have hc_le_sq : CompleteOrderedField.le (Field.natCast c : R) (Field.mul (Field.natCast c) (Field.natCast c)) := by
    cases c with
    | zero => rw [Field.natCast_zero, Field.zero_mul]; exact CompleteOrderedField.le_refl _
    | succ k =>
      have h1 : CompleteOrderedField.le (Field.one : R) (Field.natCast (k + 1)) := by
        rw [← Field.natCast_one]
        exact CompleteOrderedField.natCast_le_natCast (by omega)
      have h2 := CompleteOrderedField.mul_le_mul_of_nonneg_left (CompleteOrderedField.natCast_nonneg (k + 1)) h1
      rw [Field.mul_one] at h2; exact h2
  have hlt1 : CompleteOrderedField.lt (Field.natCast c : R)
      (Field.add (Field.mul (Field.natCast c) (Field.natCast c)) Field.one) := by
    have h1 := CompleteOrderedField.add_lt_add_left (Field.mul (Field.natCast c : R) (Field.natCast c))
                 CompleteOrderedField.zero_lt_one
    rw [Field.add_zero] at h1
    exact CompleteOrderedField.lt_of_le_of_lt hc_le_sq h1
  exact CompleteOrderedField.not_le_of_lt (CompleteOrderedField.lt_trans hc hlt1) hbd

/-! ## 4. Complete Disproof for ALL m ≥ 2 via Separable Weighted Hilbert Space H_c = ℓ²_{1+cn}(ℕ, ℂ) -/

/-- Weight function w_c(n) = 1 + c * n > 0. -/
def weight (R : Type u) [CompleteOrderedField R] (c n : Nat) : R :=
  Field.add Field.one (Field.mul (Field.natCast c) (Field.natCast n))

theorem weight_pos {R : Type u} [CompleteOrderedField R] (c n : Nat) :
    CompleteOrderedField.lt (Field.zero : R) (weight R c n) := by
  unfold weight
  have hnn : CompleteOrderedField.le (Field.zero : R) (Field.mul (Field.natCast c) (Field.natCast n)) :=
    CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c) (CompleteOrderedField.natCast_nonneg n)
  have h1 := CompleteOrderedField.add_le_add_left Field.zero _ (Field.one : R) hnn
  rw [Field.add_zero] at h1
  exact CompleteOrderedField.lt_of_lt_of_le CompleteOrderedField.zero_lt_one h1

theorem one_le_weight {R : Type u} [CompleteOrderedField R] (c n : Nat) :
    CompleteOrderedField.le (Field.one : R) (weight R c n) := by
  unfold weight
  have hnn : CompleteOrderedField.le (Field.zero : R) (Field.mul (Field.natCast c) (Field.natCast n)) :=
    CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c) (CompleteOrderedField.natCast_nonneg n)
  have h1 := CompleteOrderedField.add_le_add_left Field.zero _ (Field.one : R) hnn
  rw [Field.add_zero] at h1; exact h1

/-- The separable weighted Hilbert space H_c = ℓ²_{1+cn}(ℕ, ℂ). -/
def WeightedL2 (R : Type u) [CompleteOrderedField R] (c : Nat) :=
  { x : Nat → Complex R //
    ∃ M : R, ∀ N : Nat, CompleteOrderedField.le
      (CompleteOrderedField.finSum (fun k => Field.mul (weight R c k) (Complex.normSq (x k))) N) M }

namespace WeightedL2

variable {R : Type u} [CompleteOrderedField R] {c : Nat}

/-- Squared norm ‖x‖²_{H_c} = ∑_{k=0}^∞ (1 + ck) |x_k|². -/
noncomputable def normSqL2 (x : WeightedL2 R c) : R :=
  CompleteOrderedField.seriesSum (fun k => Field.mul (weight R c k) (Complex.normSq (x.1 k)))

theorem term_nonneg (x : WeightedL2 R c) (k : Nat) :
    CompleteOrderedField.le Field.zero (Field.mul (weight R c k) (Complex.normSq (x.1 k))) :=
  CompleteOrderedField.mul_nonneg _ _ (weight_pos c k).1 (Complex.normSq_nonneg (x.1 k))

theorem finSum_le_normSqL2 (x : WeightedL2 R c) (N : Nat) :
    CompleteOrderedField.le
      (CompleteOrderedField.finSum (fun k => Field.mul (weight R c k) (Complex.normSq (x.1 k))) N)
      (normSqL2 x) := by
  obtain ⟨M, hM⟩ := x.2
  exact CompleteOrderedField.finSum_le_seriesSum hM N

theorem normSqL2_nonneg (x : WeightedL2 R c) :
    CompleteOrderedField.le Field.zero (normSqL2 x) := by
  obtain ⟨M, hM⟩ := x.2
  exact CompleteOrderedField.seriesSum_nonneg hM

def zeroL2 : WeightedL2 R c :=
  ⟨fun _ => Field.zero, ⟨Field.zero, fun N => by
    have h : CompleteOrderedField.finSum (fun k => Field.mul (weight R c k) (Complex.normSq (Field.zero : Complex R))) N = Field.zero := by
      induction N with
      | zero => rfl
      | succ n ih =>
        simp only [CompleteOrderedField.finSum]
        rw [ih, Field.zero_add, Complex.normSq_zero, Field.mul_zero]
    rw [h]; exact CompleteOrderedField.le_refl _⟩⟩

def addL2 (x y : WeightedL2 R c) : WeightedL2 R c :=
  ⟨fun k => Field.add (x.1 k) (y.1 k), by
    obtain ⟨Mx, hMx⟩ := x.2
    obtain ⟨My, hMy⟩ := y.2
    refine ⟨Field.add (Field.add Mx Mx) (Field.add My My), fun N => ?_⟩
    have hpt : ∀ k, CompleteOrderedField.le
        (Field.mul (weight R c k) (Complex.normSq (Field.add (x.1 k) (y.1 k))))
        (Field.add (Field.add (Field.mul (weight R c k) (Complex.normSq (x.1 k)))
                              (Field.mul (weight R c k) (Complex.normSq (x.1 k))))
                   (Field.add (Field.mul (weight R c k) (Complex.normSq (y.1 k)))
                              (Field.mul (weight R c k) (Complex.normSq (y.1 k))))) := fun k => by
      have h1 := CompleteOrderedField.mul_le_mul_of_nonneg_left (weight_pos c k).1
                   (Complex.normSq_add_le (x.1 k) (y.1 k))
      rw [Field.left_distrib, Field.left_distrib, Field.left_distrib] at h1; exact h1
    have hsum := CompleteOrderedField.finSum_le_finSum hpt N
    rw [CompleteOrderedField.finSum_add, CompleteOrderedField.finSum_add, CompleteOrderedField.finSum_add] at hsum
    exact CompleteOrderedField.le_trans _ _ _ hsum
      (CompleteOrderedField.add_le_add (CompleteOrderedField.add_le_add (hMx N) (hMx N))
                                       (CompleteOrderedField.add_le_add (hMy N) (hMy N)))⟩

def negL2 (x : WeightedL2 R c) : WeightedL2 R c :=
  ⟨fun k => Field.neg (x.1 k), by
    obtain ⟨Mx, hMx⟩ := x.2
    refine ⟨Mx, fun N => ?_⟩
    have heq : (fun k => Field.mul (weight R c k) (Complex.normSq (Field.neg (x.1 k)))) =
               (fun k => Field.mul (weight R c k) (Complex.normSq (x.1 k))) :=
      funext fun k => by rw [Complex.normSq_neg]
    rw [heq]; exact hMx N⟩

def smulL2 (a : Complex R) (x : WeightedL2 R c) : WeightedL2 R c :=
  ⟨fun k => Field.mul a (x.1 k), by
    obtain ⟨Mx, hMx⟩ := x.2
    refine ⟨Field.mul (Complex.normSq a) Mx, fun N => ?_⟩
    have heq : (fun k => Field.mul (weight R c k) (Complex.normSq (Field.mul a (x.1 k)))) =
               (fun k => Field.mul (Complex.normSq a) (Field.mul (weight R c k) (Complex.normSq (x.1 k)))) :=
      funext fun k => by
        rw [Complex.normSq_mul, ← Field.mul_assoc, Field.mul_comm (weight R c k) (Complex.normSq a), Field.mul_assoc]
    rw [heq, CompleteOrderedField.finSum_mul_left]
    exact CompleteOrderedField.mul_le_mul_of_nonneg_left (Complex.normSq_nonneg a) (hMx N)⟩

/-- Polarization inner product on H_c = ℓ²_{1+cn}(ℕ, ℂ):
    ⟨x, y⟩ = (1/4)(‖x+y‖² - ‖x-y‖²) + (i/4)(‖x+iy‖² - ‖x-iy‖²). -/
noncomputable def innerL2 (x y : WeightedL2 R c) : Complex R :=
  let four : R := Field.natCast 4
  let inv4 : R := Field.inv four
  let rePart := Field.mul inv4 (Field.sub (normSqL2 (addL2 x y)) (normSqL2 (addL2 x (negL2 y))))
  let imPart := Field.mul inv4 (Field.sub (normSqL2 (addL2 x (smulL2 Complex.cI y)))
                                          (normSqL2 (addL2 x (negL2 (smulL2 Complex.cI y)))))
  ⟨rePart, Field.neg imPart⟩

/-- Helper: exact coordinate identity for the polarization formula! -/
private theorem coord_polar_re (z w : Complex R) :
    Field.sub (Complex.normSq (Field.add z w)) (Complex.normSq (Field.sub z w)) =
    Field.mul (Field.natCast 4) (Field.mul z (Complex.conj w)).re := by
  show Field.sub (Complex.normSq (Complex.cadd z w)) (Complex.normSq (Complex.cadd z (Complex.cneg w))) =
       Field.mul (Field.natCast 4) (Field.sub (Field.mul z.re w.re) (Field.mul z.im (Field.neg w.im)))
  have h4 : ∀ a : R, Field.mul (Field.natCast (K := R) 4) a = Field.add (Field.add a a) (Field.add a a) := fun a => by
    rw [Field.natCast_succ, Field.natCast_succ, Field.natCast_succ, Field.natCast_one,
        Field.right_distrib, Field.right_distrib, Field.right_distrib, Field.one_mul, Field.add_assoc]
  have h1d : ∀ a b : R,
      Field.sub (Field.mul (Field.add a b) (Field.add a b))
                (Field.mul (Field.add a (Field.neg b)) (Field.add a (Field.neg b))) =
      Field.add (Field.add (Field.mul a b) (Field.mul a b))
                (Field.add (Field.mul a b) (Field.mul a b)) := fun a b => by
    simp only [Field.sub]
    rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.mul_neg, Field.neg_mul, Field.mul_neg, Field.neg_mul, Field.neg_neg,
        Field.mul_comm b a, Field.neg_add_distrib, Field.neg_add_distrib, Field.neg_add_distrib,
        Field.neg_neg]
    let a2 := Field.mul a a
    let b2 := Field.mul b b
    let ab := Field.mul a b
    change Field.add (Field.add (Field.add a2 ab) (Field.add ab b2))
                     (Field.add (Field.add (Field.neg a2) ab) (Field.add ab (Field.neg b2))) =
           Field.add (Field.add ab ab) (Field.add ab ab)
    rw [Field.add_swap (Field.add a2 ab) (Field.add ab b2),
        Field.add_swap a2 ab (Field.neg a2) ab, Field.add_neg, Field.zero_add,
        Field.add_swap ab b2 ab (Field.neg b2), Field.add_neg, Field.add_zero]
  simp only [Complex.normSq, Complex.cadd, Complex.cneg, Field.sub]
  rw [Field.neg_add_distrib, Field.add_swap]
  have hr := h1d z.re w.re
  have hi := h1d z.im w.im
  simp only [Field.sub] at hr hi
  rw [hr, hi, Field.mul_neg, Field.neg_neg, h4, Field.add_swap,
      Field.add_swap (Field.mul z.re w.re) (Field.mul z.re w.re)]

/-- Exact forward shift S : H_c → H_c, (S x)_0 = 0, (S x)_{n+1} = x_n. -/
def shiftFun (x : WeightedL2 R c) : WeightedL2 R c :=
  ⟨fun n => match n with | 0 => Field.zero | k + 1 => x.1 k, by
    obtain ⟨Mx, hMx⟩ := x.2
    refine ⟨Field.mul (Field.add Field.one (Field.natCast c)) Mx, fun N => ?_⟩
    cases N with
    | zero =>
      simp only [CompleteOrderedField.finSum]
      have hMx0 : CompleteOrderedField.le Field.zero Mx :=
        CompleteOrderedField.le_trans _ _ _ (CompleteOrderedField.le_refl _) (hMx 0)
      exact CompleteOrderedField.mul_nonneg _ _
        (CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one (CompleteOrderedField.natCast_nonneg c)) hMx0
    | succ N =>
      rw [CompleteOrderedField.finSum_shift]
      have h0 : Field.mul (weight R c 0) (Complex.normSq (Field.zero : Complex R)) = Field.zero := by
        rw [Complex.normSq_zero, Field.mul_zero]
      rw [h0, Field.zero_add]
      -- w_c(k+1) = 1 + c(k+1) ≤ (1 + c)(1 + ck) = (1 + c) w_c(k)
      have hw : ∀ k, CompleteOrderedField.le (weight R c (k + 1))
          (Field.mul (Field.add Field.one (Field.natCast c)) (weight R c k)) := fun k => by
        unfold weight
        rw [Field.natCast_succ, Field.left_distrib, Field.mul_one,
            Field.left_distrib, Field.right_distrib, Field.one_mul, Field.mul_one,
            Field.right_distrib, Field.one_mul]
        -- Goal: 1 + (c*k + c) ≤ (1 + c) + (c*k + c*(c*k))
        have hnn : CompleteOrderedField.le Field.zero
            (Field.mul (Field.natCast c : R) (Field.mul (Field.natCast c) (Field.natCast k))) :=
          CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c)
            (CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c) (CompleteOrderedField.natCast_nonneg k))
        have h1 := CompleteOrderedField.add_le_add_left Field.zero _
          (Field.add Field.one (Field.add (Field.mul (Field.natCast c : R) (Field.natCast k)) (Field.natCast c))) hnn
        rw [Field.add_zero] at h1
        have heq : Field.add (Field.add Field.one (Field.add (Field.mul (Field.natCast c : R) (Field.natCast k)) (Field.natCast c)))
                             (Field.mul (Field.natCast c) (Field.mul (Field.natCast c) (Field.natCast k))) =
                   Field.add (Field.add Field.one (Field.natCast c))
                             (Field.add (Field.mul (Field.natCast c) (Field.natCast k))
                                        (Field.mul (Field.natCast c) (Field.mul (Field.natCast c) (Field.natCast k)))) := by
          rw [Field.add_comm (Field.mul (Field.natCast c) (Field.natCast k)) (Field.natCast c),
              ← Field.add_assoc Field.one (Field.natCast c), Field.add_assoc (Field.add Field.one (Field.natCast c))]
        rw [heq] at h1; exact h1
      have hpt : ∀ k, CompleteOrderedField.le
          (Field.mul (weight R c (k + 1)) (Complex.normSq (x.1 k)))
          (Field.mul (Field.add Field.one (Field.natCast c)) (Field.mul (weight R c k) (Complex.normSq (x.1 k)))) := fun k => by
        rw [← Field.mul_assoc, Field.mul_comm _ (Complex.normSq (x.1 k)), Field.mul_comm _ (Complex.normSq (x.1 k))]
        exact CompleteOrderedField.mul_le_mul_of_nonneg_left (Complex.normSq_nonneg (x.1 k)) (hw k)
      have hsum := CompleteOrderedField.finSum_le_finSum hpt N
      rw [CompleteOrderedField.finSum_mul_left] at hsum
      exact CompleteOrderedField.le_trans _ _ _ hsum
        (CompleteOrderedField.mul_le_mul_of_nonneg_left
          (CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one (CompleteOrderedField.natCast_nonneg c)) (hMx N))⟩

/-- Exact adjoint S* : H_c → H_c, (S* y)_n = (w_c(n+1) / w_c(n)) y_{n+1}. -/
def shiftAdjFun (y : WeightedL2 R c) : WeightedL2 R c :=
  ⟨fun n => Field.mul (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n)))) (y.1 (n + 1)), by
    obtain ⟨My, hMy⟩ := y.2
    refine ⟨Field.mul (Field.add Field.one (Field.natCast c)) My, fun N => ?_⟩
    -- w_c(n) * (w_c(n+1)/w_c(n))² |y_{n+1}|² = (w_c(n+1)/w_c(n)) * w_c(n+1) |y_{n+1}|² ≤ (1+c) w_c(n+1) |y_{n+1}|²
    have hpt : ∀ k, CompleteOrderedField.le
        (Field.mul (weight R c k) (Complex.normSq
          (Field.mul (Complex.ofReal (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k)))) (y.1 (k + 1)))))
        (Field.mul (Field.add Field.one (Field.natCast c))
          (Field.mul (weight R c (k + 1)) (Complex.normSq (y.1 (k + 1))))) := fun k => by
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
      have hwk := (weight_pos (R := R) c k).2.symm
      have hsimpl : Field.mul (weight R c k)
          (Field.mul (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k)))
                     (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k)))) =
          Field.mul (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k))) (weight R c (k + 1)) := by
        rw [← Field.mul_assoc (weight R c k),
            Field.mul_comm (weight R c k) (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k))),
            Field.mul_assoc (weight R c (k + 1)) (Field.inv (weight R c k)) (weight R c k),
            Field.inv_mul _ hwk, Field.mul_one, Field.mul_comm (weight R c (k + 1))]
      rw [← Field.mul_assoc, hsimpl, Field.mul_assoc]
      have hratio : CompleteOrderedField.le
          (Field.mul (weight R c (k + 1)) (Field.inv (weight R c k)))
          (Field.add Field.one (Field.natCast c)) := by
        have hw : CompleteOrderedField.le (weight R c (k + 1))
            (Field.mul (Field.add Field.one (Field.natCast c)) (weight R c k)) := by
          unfold weight
          rw [Field.natCast_succ, Field.left_distrib, Field.mul_one,
              Field.left_distrib, Field.right_distrib, Field.one_mul, Field.mul_one,
              Field.right_distrib, Field.one_mul]
          have hnn : CompleteOrderedField.le Field.zero
              (Field.mul (Field.natCast c : R) (Field.mul (Field.natCast c) (Field.natCast k))) :=
            CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c)
              (CompleteOrderedField.mul_nonneg _ _ (CompleteOrderedField.natCast_nonneg c) (CompleteOrderedField.natCast_nonneg k))
          have h1 := CompleteOrderedField.add_le_add_left Field.zero _
            (Field.add Field.one (Field.add (Field.mul (Field.natCast c : R) (Field.natCast k)) (Field.natCast c))) hnn
          rw [Field.add_zero] at h1
          have heq : Field.add (Field.add Field.one (Field.add (Field.mul (Field.natCast c : R) (Field.natCast k)) (Field.natCast c)))
                               (Field.mul (Field.natCast c) (Field.mul (Field.natCast c) (Field.natCast k))) =
                     Field.add (Field.add Field.one (Field.natCast c))
                               (Field.add (Field.mul (Field.natCast c) (Field.natCast k))
                                          (Field.mul (Field.natCast c) (Field.mul (Field.natCast c) (Field.natCast k)))) := by
            rw [Field.add_comm (Field.mul (Field.natCast c) (Field.natCast k)) (Field.natCast c),
                ← Field.add_assoc Field.one (Field.natCast c), Field.add_assoc (Field.add Field.one (Field.natCast c))]
          rw [heq] at h1; exact h1
        have hinv := (CompleteOrderedField.inv_pos (weight_pos (R := R) c k)).1
        have h1 := CompleteOrderedField.mul_le_mul_of_nonneg_left hinv hw
        rw [Field.mul_comm (Field.inv _) (weight R c (k + 1)),
            Field.mul_comm (Field.inv _) (Field.mul _ (weight R c k)),
            Field.mul_assoc, Field.mul_inv _ hwk, Field.mul_one] at h1
        exact h1
      rw [Field.mul_comm _ (Field.mul (weight R c (k + 1)) (Complex.normSq (y.1 (k + 1)))),
          Field.mul_comm _ (Field.mul (weight R c (k + 1)) (Complex.normSq (y.1 (k + 1))))]
      exact CompleteOrderedField.mul_le_mul_of_nonneg_left
        (CompleteOrderedField.mul_nonneg _ _ (weight_pos c (k + 1)).1 (Complex.normSq_nonneg (y.1 (k + 1)))) hratio
    have hsum := CompleteOrderedField.finSum_le_finSum hpt N
    rw [CompleteOrderedField.finSum_mul_left] at hsum
    have hshift : CompleteOrderedField.le
        (CompleteOrderedField.finSum (fun k => Field.mul (weight R c (k + 1)) (Complex.normSq (y.1 (k + 1)))) N) My := by
      have h1 := hMy (N + 1)
      rw [CompleteOrderedField.finSum_shift] at h1
      have h0 : CompleteOrderedField.le Field.zero (Field.mul (weight R c 0) (Complex.normSq (y.1 0))) :=
        CompleteOrderedField.mul_nonneg _ _ (weight_pos c 0).1 (Complex.normSq_nonneg (y.1 0))
      have h2 := CompleteOrderedField.add_le_add_left Field.zero _
        (CompleteOrderedField.finSum (fun k => Field.mul (weight R c (k + 1)) (Complex.normSq (y.1 (k + 1)))) N) h0
      rw [Field.add_zero, Field.add_comm] at h2
      exact CompleteOrderedField.le_trans _ _ _ h2 h1
    exact CompleteOrderedField.le_trans _ _ _ hsum
      (CompleteOrderedField.mul_le_mul_of_nonneg_left
        (CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one (CompleteOrderedField.natCast_nonneg c)) hshift)⟩

/-- Unit vector e₀ = (1, 0, 0, ...) ∈ H_c. -/
def e0L2 : WeightedL2 R c :=
  ⟨fun n => match n with | 0 => Field.one | _ + 1 => Field.zero,
   ⟨Field.one, fun N => by
     cases N with
     | zero => exact CompleteOrderedField.zero_le_one
     | succ N =>
       rw [CompleteOrderedField.finSum_shift]
       have hrest : CompleteOrderedField.finSum
           (fun k => Field.mul (weight R c (k + 1)) (Complex.normSq (Field.zero : Complex R))) N = Field.zero := by
         induction N with
         | zero => rfl
         | succ k ih =>
           simp only [CompleteOrderedField.finSum]
           rw [ih, Field.zero_add, Complex.normSq_zero, Field.mul_zero]
       have h0 : Field.mul (weight R c 0) (Complex.normSq (Field.one : Complex R)) = Field.one := by
         unfold weight
         rw [Field.natCast_zero, Field.mul_zero, Field.add_zero, Field.one_mul]
         show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
         rw [Field.one_mul, Field.mul_zero, Field.add_zero]
       rw [h0, hrest, Field.add_zero]
       exact CompleteOrderedField.le_refl _⟩⟩

theorem normSqL2_e0 : normSqL2 (R := R) (c := c) e0L2 = Field.one := by
  unfold normSqL2
  have h1 : ∀ N, CompleteOrderedField.finSum
      (fun k => Field.mul (weight R c k) (Complex.normSq ((e0L2 (R := R) (c := c)).1 k))) (N + 1) = Field.one := by
    intro N
    rw [CompleteOrderedField.finSum_shift]
    have hrest : CompleteOrderedField.finSum
        (fun k => Field.mul (weight R c (k + 1)) (Complex.normSq (Field.zero : Complex R))) N = Field.zero := by
      induction N with
      | zero => rfl
      | succ k ih =>
        simp only [CompleteOrderedField.finSum]
        rw [ih, Field.zero_add, Complex.normSq_zero, Field.mul_zero]
    have h0 : Field.mul (weight R c 0) (Complex.normSq (Field.one : Complex R)) = Field.one := by
      unfold weight
      rw [Field.natCast_zero, Field.mul_zero, Field.add_zero, Field.one_mul]
      show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
      rw [Field.one_mul, Field.mul_zero, Field.add_zero]
    change Field.add (Field.mul (weight R c 0) (Complex.normSq (Field.one : Complex R)))
      (CompleteOrderedField.finSum (fun k => Field.mul (weight R c (k + 1)) (Complex.normSq (Field.zero : Complex R))) N) = Field.one
    rw [h0, hrest, Field.add_zero]
  apply CompleteOrderedField.le_antisymm
  · apply CompleteOrderedField.seriesSum_le; intro N
    cases N with
    | zero => exact CompleteOrderedField.zero_le_one
    | succ N => rw [h1 N]; exact CompleteOrderedField.le_refl _
  · have hfin := finSum_le_normSqL2 (R := R) (c := c) e0L2 1
    exact h1 0 ▸ hfin

theorem normSqL2_shift_e0 :
    normSqL2 (R := R) (c := c) (shiftFun e0L2) = Field.add Field.one (Field.natCast c) := by
  unfold normSqL2
  have h0 : Field.mul (weight R c 0) (Complex.normSq (Field.zero : Complex R)) = Field.zero := by
    rw [Complex.normSq_zero, Field.mul_zero]
  have h1 : Field.mul (weight R c 1) (Complex.normSq (Field.one : Complex R)) =
            Field.add Field.one (Field.natCast c) := by
    unfold weight
    rw [Field.natCast_one, Field.mul_one]
    have hns1 : Complex.normSq (Field.one : Complex R) = Field.one := by
      show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
      rw [Field.one_mul, Field.mul_zero, Field.add_zero]
    rw [hns1, Field.mul_one]
  have hge2 : ∀ N, CompleteOrderedField.finSum
      (fun k => Field.mul (weight R c k) (Complex.normSq ((shiftFun (e0L2 (R := R) (c := c))).1 k))) (N + 2) =
      Field.add Field.one (Field.natCast c) := by
    intro N
    rw [CompleteOrderedField.finSum_shift, CompleteOrderedField.finSum_shift]
    have hrest : CompleteOrderedField.finSum
        (fun k => Field.mul (weight R c (k + 2)) (Complex.normSq (Field.zero : Complex R))) N = Field.zero := by
      induction N with
      | zero => rfl
      | succ k ih =>
        simp only [CompleteOrderedField.finSum]
        rw [ih, Field.zero_add, Complex.normSq_zero, Field.mul_zero]
    change Field.add (Field.mul (weight R c 0) (Complex.normSq (Field.zero : Complex R)))
      (Field.add (Field.mul (weight R c 1) (Complex.normSq (Field.one : Complex R)))
        (CompleteOrderedField.finSum (fun k => Field.mul (weight R c (k + 2)) (Complex.normSq (Field.zero : Complex R))) N)) = _
    rw [h0, h1, hrest, Field.zero_add, Field.add_zero]
  apply CompleteOrderedField.le_antisymm
  · apply CompleteOrderedField.seriesSum_le; intro N
    cases N with
    | zero =>
      exact CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one (CompleteOrderedField.natCast_nonneg c)
    | succ N =>
      cases N with
      | zero =>
        simp only [CompleteOrderedField.finSum, Field.zero_add]
        show CompleteOrderedField.le (Field.mul (weight R c 0) (Complex.normSq (Field.zero : Complex R))) _
        rw [h0]
        exact CompleteOrderedField.add_nonneg CompleteOrderedField.zero_le_one (CompleteOrderedField.natCast_nonneg c)
      | succ N =>
        rw [hge2 N]; exact CompleteOrderedField.le_refl _
  · have hfin := finSum_le_normSqL2 (R := R) (c := c) (shiftFun e0L2) 2
    rw [hge2 0] at hfin; exact hfin

/-- Exact 2-isometry coordinate identity: (S*² S² - 2 S* S + I) x = 0 for every x ∈ H_c! -/
theorem shift_two_isometry_coord (x : WeightedL2 R c) (n : Nat) :
    Field.add
      (Field.add (x.1 n)
                 (Field.mul (Field.neg (Complex.ofReal (Field.natCast 2)))
                   ((shiftAdjFun (shiftFun x)).1 n)))
      ((shiftAdjFun (shiftAdjFun (shiftFun (shiftFun x)))).1 n) = Field.zero := by
  have hwn := (weight_pos (R := R) c n).2.symm
  have hwn1 := (weight_pos (R := R) c (n + 1)).2.symm
  -- (S* S x)_n = (w_{n+1} / w_n) x_n
  have h1 : (shiftAdjFun (shiftFun x)).1 n =
      Field.mul (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n)))) (x.1 n) := rfl
  -- (S*² S² x)_n = (w_{n+1}/w_n) * (w_{n+2}/w_{n+1}) x_n = (w_{n+2}/w_n) x_n
  have h2 : (shiftAdjFun (shiftAdjFun (shiftFun (shiftFun x)))).1 n =
      Field.mul (Complex.ofReal (Field.mul (weight R c (n + 2)) (Field.inv (weight R c n)))) (x.1 n) := by
    show Field.mul (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n))))
           (Field.mul (Complex.ofReal (Field.mul (weight R c (n + 2)) (Field.inv (weight R c (n + 1))))) (x.1 n)) = _
    rw [← Field.mul_assoc]
    congr 1
    apply Complex.ext
    · show Field.sub (Field.mul (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n)))
                                (Field.mul (weight R c (n + 2)) (Field.inv (weight R c (n + 1)))))
                     (Field.mul Field.zero Field.zero) =
           Field.mul (weight R c (n + 2)) (Field.inv (weight R c n))
      simp only [Field.sub]
      rw [Field.mul_zero, Field.neg_zero, Field.add_zero,
          Field.mul_assoc (weight R c (n + 1)) (Field.inv (weight R c n)),
          Field.mul_comm (Field.inv (weight R c n)),
          ← Field.mul_assoc (weight R c (n + 1)) (Field.mul (weight R c (n + 2)) (Field.inv (weight R c (n + 1)))),
          Field.mul_comm (weight R c (n + 2)) (Field.inv (weight R c (n + 1))),
          ← Field.mul_assoc (weight R c (n + 1)) (Field.inv (weight R c (n + 1))),
          Field.mul_inv _ hwn1, Field.one_mul]
    · show Field.add (Field.mul _ Field.zero) (Field.mul Field.zero _) = Field.zero
      rw [Field.mul_zero, Field.zero_mul, Field.zero_add]
  rw [h1, h2]
  -- Factor out x.1 n: (1 - 2 w_{n+1}/w_n + w_{n+2}/w_n) * x_n = ((w_n - 2 w_{n+1} + w_{n+2})/w_n) * x_n = 0!
  have hlin_w : Field.add (Field.add (weight R c n) (Field.neg (Field.add (weight R c (n + 1)) (weight R c (n + 1)))))
                          (weight R c (n + 2)) = Field.zero := by
    unfold weight
    rw [Field.natCast_succ (n + 1), Field.natCast_succ n,
        Field.left_distrib, Field.left_distrib, Field.left_distrib, Field.mul_one]
    let a : R := Field.add Field.one (Field.mul (Field.natCast c) (Field.natCast n))
    let b : R := Field.natCast c
    change Field.add (Field.add a (Field.neg (Field.add (Field.add Field.one (Field.add (Field.mul b (Field.natCast n)) b))
                                                        (Field.add Field.one (Field.add (Field.mul b (Field.natCast n)) b)))))
                     (Field.add Field.one (Field.add (Field.add (Field.mul b (Field.natCast n)) b) b)) = Field.zero
    have heq1 : Field.add Field.one (Field.add (Field.mul b (Field.natCast n)) b) = Field.add a b :=
      (Field.add_assoc Field.one _ b).symm
    have heq2 : Field.add Field.one (Field.add (Field.add (Field.mul b (Field.natCast n)) b) b) =
                Field.add (Field.add a b) b := by
      simp only [a]
      rw [← Field.add_assoc Field.one, ← Field.add_assoc Field.one]
    rw [heq1, heq2, Field.neg_add_distrib, Field.neg_add_distrib]
    have hcancel : ∀ u v : R,
        Field.add (Field.add u (Field.add (Field.add (Field.neg u) (Field.neg v)) (Field.add (Field.neg u) (Field.neg v))))
                  (Field.add (Field.add u v) v) = Field.zero := fun u v => by
      rw [Field.add_assoc (Field.neg u) (Field.neg v) (Field.add (Field.neg u) (Field.neg v)),
          ← Field.add_assoc u (Field.neg u), Field.add_neg, Field.zero_add,
          Field.add_swap (Field.neg v) (Field.add (Field.neg u) (Field.neg v)) (Field.add u v) v,
          Field.add_comm (Field.neg v) (Field.add u v), Field.add_assoc u v (Field.neg v),
          Field.add_neg, Field.add_zero,
          Field.add_assoc (Field.neg u) (Field.neg v) v, Field.neg_add, Field.add_zero, Field.add_neg]
    exact hcancel a b
  -- Now finish: (1 - 2 w_{n+1}/w_n + w_{n+2}/w_n) = (w_n - 2 w_{n+1} + w_{n+2}) / w_n = 0
  have hcoeff : Field.add (Field.add (Field.one : Complex R)
      (Field.mul (Field.neg (Complex.ofReal (Field.natCast 2)))
                 (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n))))))
      (Complex.ofReal (Field.mul (weight R c (n + 2)) (Field.inv (weight R c n)))) = Field.zero := by
    apply Complex.ext
    · show Field.add (Field.add Field.one
        (Field.sub (Field.mul (Field.neg (Field.natCast 2)) (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n))))
                   (Field.mul (Field.neg Field.zero) Field.zero)))
        (Field.mul (weight R c (n + 2)) (Field.inv (weight R c n))) = Field.zero
      simp only [Field.sub]
      rw [Field.mul_zero, Field.neg_zero, Field.add_zero,
          Field.natCast_succ, Field.natCast_one, Field.neg_add_distrib,
          Field.right_distrib, Field.neg_mul, Field.one_mul,
          ← Field.neg_add_distrib, ← Field.right_distrib]
      have h1_eq : (Field.one : R) = Field.mul (weight R c n) (Field.inv (weight R c n)) :=
        (Field.mul_inv _ hwn).symm
      rw [h1_eq, ← Field.neg_mul, ← Field.right_distrib, ← Field.right_distrib, hlin_w, Field.zero_mul]
    · show Field.add (Field.add Field.zero
        (Field.add (Field.mul _ Field.zero) (Field.mul (Field.neg Field.zero) _))) Field.zero = Field.zero
      rw [Field.mul_zero, Field.neg_zero, Field.zero_mul, Field.zero_add, Field.zero_add, Field.add_zero]
  have hfac : Field.add (Field.add (x.1 n)
      (Field.mul (Field.neg (Complex.ofReal (Field.natCast 2)))
        (Field.mul (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n)))) (x.1 n))))
      (Field.mul (Complex.ofReal (Field.mul (weight R c (n + 2)) (Field.inv (weight R c n)))) (x.1 n)) =
      Field.mul (Field.add (Field.add (Field.one : Complex R)
        (Field.mul (Field.neg (Complex.ofReal (Field.natCast 2)))
                   (Complex.ofReal (Field.mul (weight R c (n + 1)) (Field.inv (weight R c n))))))
        (Complex.ofReal (Field.mul (weight R c (n + 2)) (Field.inv (weight R c n))))) (x.1 n) := by
    rw [Field.right_distrib, Field.right_distrib, Field.one_mul, Field.mul_assoc]
  rw [hfac, hcoeff, Field.zero_mul]

/-- Exact 2-isometry identity on H_c = ℓ²_{1+cn}(ℕ, ℂ): S*² S² - 2 S* S + I = 0. -/
theorem shift_two_isometry (x : WeightedL2 R c) :
    addL2 (addL2 x (smulL2 (Field.neg (Complex.ofReal (Field.natCast 2))) (shiftAdjFun (shiftFun x))))
          (shiftAdjFun (shiftAdjFun (shiftFun (shiftFun x)))) = zeroL2 :=
  Subtype.ext (funext fun n => shift_two_isometry_coord x n)

/-- Question 11 (Complete Disproof for ALL m ≥ 2, including m = 2):
    For every m ≥ 2, NO bounded operator A ∈ L(K) on ANY Hilbert space K (separable or
    non-separable) can contain every 2-isometry (hence every m-isometry) S on the separable
    weighted Hilbert spaces H_c = ℓ²_{1+cn}(ℕ, ℂ) up to unitary equivalence on an invariant
    subspace, because ‖S e₀‖²_{H_c} = 1 + c → ∞ exceeds any operator norm bound M of A. -/
theorem muller_q11_no_universal_ge_2 {K : Type v} [InnerProductSpace R K]
    (A : BoundedOp R K) :
    ¬ (∀ (c : Nat), ∃ U : WeightedL2 R c → K,
        (∀ x, InnerProductSpace.normSqVec (R := R) (U x) = normSqL2 x) ∧
        (∀ x, U (shiftFun x) = A.toFun (U x))) := by
  intro huniv
  obtain ⟨M, _, hM⟩ := A.bounded
  obtain ⟨c, hc⟩ := CompleteOrderedField.archimedean M
  obtain ⟨U, hisom, hinter⟩ := huniv c
  have hbd := hM (U e0L2)
  rw [← hinter e0L2, hisom (shiftFun e0L2), hisom e0L2, normSqL2_shift_e0, normSqL2_e0, Field.mul_one] at hbd
  -- We have 1 + c ≤ M < c, contradiction!
  have hlt : CompleteOrderedField.lt (Field.natCast c : R) (Field.add Field.one (Field.natCast c)) := by
    have h1 := CompleteOrderedField.add_lt_add_left (Field.natCast c : R) CompleteOrderedField.zero_lt_one
    rw [Field.add_zero, Field.add_comm] at h1; exact h1
  exact CompleteOrderedField.not_le_of_lt (CompleteOrderedField.lt_trans hc hlt) hbd

end WeightedL2

/-! ## 5. Complete Disproof for m = 1 on ANY Separable Hilbert Space K -/

/-- Cantor's diagonal theorem: there is NO injection (ℕ → Bool) → ℕ. -/
theorem cantor_no_injection (f : (Nat → Bool) → Nat) :
    ¬ (∀ b₁ b₂, f b₁ = f b₂ → b₁ = b₂) := by
  intro hinj
  -- Define diagonal sequence d(n) = !(b n) if ∃ b, f b = n, else false
  let d : Nat → Bool := fun n =>
    open Classical in
    if h : ∃ b : Nat → Bool, f b = n then !(Classical.choose h n) else false
  have hd : ∃ b : Nat → Bool, f b = f d := ⟨d, rfl⟩
  have hchoose : Classical.choose hd = d := hinj _ _ (Classical.choose_spec hd)
  have hval : d (f d) = !(d (f d)) := by
    show (open Classical in if h : ∃ b : Nat → Bool, f b = f d then !(Classical.choose h (f d)) else false) = !(d (f d))
    simp only [hd, ↓reduceDIte, hchoose]
  cases hc : d (f d) <;> rw [hc] at hval <;> cases hval

/-- Powers of 1/3 in R: inv3Pow n = (1/3)^{n+1}. -/
def inv3Pow {R : Type u} [CompleteOrderedField R] : Nat → R
  | 0 => Field.inv (Field.natCast 3)
  | n + 1 => Field.mul (Field.inv (Field.natCast 3)) (inv3Pow n)

theorem inv3Pow_pos {R : Type u} [CompleteOrderedField R] (n : Nat) :
    CompleteOrderedField.lt (Field.zero : R) (inv3Pow n) := by
  have h3 : CompleteOrderedField.lt (Field.zero : R) (Field.natCast 3) :=
    CompleteOrderedField.natCast_pos (by omega)
  have hinv3 := CompleteOrderedField.inv_pos h3
  induction n with
  | zero => exact hinv3
  | succ n ih => exact CompleteOrderedField.mul_pos hinv3 ih

/-- Exact geometric sum identity: 2 * ∑_{k=0}^{N-1} (1/3)^{k+1} = 1 - (1/3)^N. -/
def inv3Tail {R : Type u} [CompleteOrderedField R] : Nat → R
  | 0 => Field.one
  | k + 1 => inv3Pow k

theorem two_mul_finSum_inv3Pow {R : Type u} [CompleteOrderedField R] (N : Nat) :
    Field.add (Field.mul (Field.natCast 2) (CompleteOrderedField.finSum (inv3Pow (R := R)) N))
              (inv3Tail (R := R) N) = Field.one := by
  have h3pos : CompleteOrderedField.lt (Field.zero : R) (Field.natCast 3) :=
    CompleteOrderedField.natCast_pos (by omega)
  have h3ne : (Field.natCast 3 : R) ≠ Field.zero := h3pos.2.symm
  have h2add1 : Field.add (Field.natCast 2 : R) Field.one = Field.natCast 3 := rfl
  induction N with
  | zero =>
    simp only [CompleteOrderedField.finSum, inv3Tail, Field.mul_zero, Field.zero_add]
  | succ N ih =>
    simp only [CompleteOrderedField.finSum, inv3Tail]
    rw [Field.left_distrib, Field.add_assoc]
    have hstep : Field.add (Field.mul (Field.natCast 2) (inv3Pow (R := R) N)) (inv3Pow (R := R) N) =
                 inv3Tail (R := R) N := by
      have hfac : Field.add (Field.mul (Field.natCast 2) (inv3Pow (R := R) N)) (inv3Pow (R := R) N) =
                  Field.mul (Field.natCast 3) (inv3Pow (R := R) N) := by
        rw [← h2add1, Field.right_distrib, Field.one_mul]
      rw [hfac]
      cases N with
      | zero => exact Field.mul_inv _ h3ne
      | succ k =>
        simp only [inv3Pow, inv3Tail]
        rw [← Field.mul_assoc, Field.mul_inv _ h3ne, Field.one_mul]
    rw [hstep]
    exact ih

/-- Ternary encoding t(b) = ∑_{n=0}^∞ bit(b_n) · 3^{-(n+1)} ∈ [0, 1/2]. -/
def bitTerm {R : Type u} [CompleteOrderedField R] (b : Nat → Bool) (n : Nat) : R :=
  if b n then inv3Pow n else Field.zero

theorem bitTerm_nonneg {R : Type u} [CompleteOrderedField R] (b : Nat → Bool) (n : Nat) :
    CompleteOrderedField.le Field.zero (bitTerm (R := R) b n) := by
  unfold bitTerm
  cases b n with
  | false => exact CompleteOrderedField.le_refl _
  | true => exact (inv3Pow_pos n).1

theorem bitTerm_le_inv3Pow {R : Type u} [CompleteOrderedField R] (b : Nat → Bool) (n : Nat) :
    CompleteOrderedField.le (bitTerm (R := R) b n) (inv3Pow n) := by
  unfold bitTerm
  cases b n with
  | false => exact (inv3Pow_pos n).1
  | true => exact CompleteOrderedField.le_refl _

theorem finSum_inv3Pow_le_half {R : Type u} [CompleteOrderedField R] (N : Nat) :
    CompleteOrderedField.le (CompleteOrderedField.finSum (inv3Pow (R := R)) N)
                            (Field.inv (Field.natCast 2)) := by
  have h2pos : CompleteOrderedField.lt (Field.zero : R) (Field.natCast 2) :=
    CompleteOrderedField.natCast_pos (by omega)
  have hlast : CompleteOrderedField.le Field.zero (inv3Tail (R := R) N) := by
    cases N with
    | zero => exact CompleteOrderedField.zero_le_one
    | succ k => exact (inv3Pow_pos k).1
  have h1 := CompleteOrderedField.add_le_add_left Field.zero _
    (Field.mul (Field.natCast 2) (CompleteOrderedField.finSum (inv3Pow (R := R)) N)) hlast
  rw [Field.add_zero, two_mul_finSum_inv3Pow N] at h1
  have hinv2 := (CompleteOrderedField.inv_pos h2pos).1
  have h2 := CompleteOrderedField.mul_le_mul_of_nonneg_left hinv2 h1
  rw [← Field.mul_assoc, Field.inv_mul _ h2pos.2.symm, Field.one_mul, Field.mul_one] at h2
  exact h2

noncomputable def ternaryEncode {R : Type u} [CompleteOrderedField R] (b : Nat → Bool) : R :=
  CompleteOrderedField.seriesSum (bitTerm (R := R) b)

theorem ternaryEncode_nonneg {R : Type u} [CompleteOrderedField R] (b : Nat → Bool) :
    CompleteOrderedField.le Field.zero (ternaryEncode (R := R) b) :=
  CompleteOrderedField.seriesSum_nonneg (fun N =>
    CompleteOrderedField.le_trans _ _ _
      (CompleteOrderedField.finSum_le_finSum (bitTerm_le_inv3Pow b) N)
      (finSum_inv3Pow_le_half N))

private theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
  have haux : ∀ n, (∃ m, m ≤ n ∧ P m) → ∃ k, P k ∧ ∀ j, j < k → ¬ P j := by
    intro n
    induction n with
    | zero =>
      rintro ⟨m, hm, hPm⟩
      have hm0 : m = 0 := by omega
      exact ⟨0, hm0 ▸ hPm, fun j hj => by omega⟩
    | succ n ih =>
      intro hex
      by_cases hprev : ∃ m, m ≤ n ∧ P m
      · exact ih hprev
      · obtain ⟨m, hm, hPm⟩ := hex
        have hmeq : m = n + 1 := by
          by_cases hle : m ≤ n
          · exact absurd ⟨m, hle, hPm⟩ hprev
          · omega
        refine ⟨n + 1, hmeq ▸ hPm, fun j hj hPj => hprev ⟨j, by omega, hPj⟩⟩
  obtain ⟨n, hPn⟩ := h
  exact haux n ⟨n, Nat.le_refl n, hPn⟩

/-- Injectivity of ternary encoding: b₁ ≠ b₂ → ternaryEncode b₁ ≠ ternaryEncode b₂. -/
theorem ternaryEncode_injective {R : Type u} [CompleteOrderedField R]
    {b₁ b₂ : Nat → Bool} (hne : b₁ ≠ b₂) :
    ternaryEncode (R := R) b₁ ≠ ternaryEncode (R := R) b₂ := by
  -- Find minimal index k where b₁ k ≠ b₂ k
  have hex : ∃ k : Nat, b₁ k ≠ b₂ k := by
    apply Classical.byContradiction
    intro hall; apply hne; funext k
    apply Classical.byContradiction; intro hk; exact hall ⟨k, hk⟩
  have hleast : ∃ k : Nat, b₁ k ≠ b₂ k ∧ ∀ j < k, b₁ j = b₂ j := by
    obtain ⟨k, hkne, hmin⟩ := exists_least hex
    refine ⟨k, hkne, fun j hj => ?_⟩
    apply Classical.byContradiction
    exact hmin j hj
  obtain ⟨k, hkne, hagree⟩ := hleast
  -- WLOG assume b₁ k = false and b₂ k = true (symmetric otherwise)
  have hsep : ∀ (a c : Nat → Bool),
      (∀ j < k, a j = c j) → a k = false → c k = true →
      CompleteOrderedField.lt (ternaryEncode (R := R) a) (ternaryEncode (R := R) c) := by
    intro a c hag ha hc
    -- Tail bound for a after index k: ∑_{j ≥ k+1} a_j 3^{-(j+1)} ≤ (1/2) * 3^{-(k+1)} < 3^{-(k+1)}
    have htail : ∀ N, CompleteOrderedField.le
        (CompleteOrderedField.finSum (bitTerm (R := R) a) (k + 1 + N))
        (Field.add (CompleteOrderedField.finSum (bitTerm (R := R) a) k)
                   (Field.mul (Field.inv (Field.natCast 2)) (inv3Pow k))) := by
      intro N
      have hsplit : ∀ m, CompleteOrderedField.finSum (bitTerm (R := R) a) (k + 1 + m) =
          Field.add (CompleteOrderedField.finSum (bitTerm (R := R) a) k)
            (CompleteOrderedField.finSum (fun j => bitTerm a (k + 1 + j)) m) := by
        intro m
        induction m with
        | zero =>
          simp only [CompleteOrderedField.finSum, Field.add_zero, bitTerm, ha]
          exact Field.add_zero _
        | succ m ihm =>
          rw [Nat.add_succ, CompleteOrderedField.finSum, ihm, CompleteOrderedField.finSum, Field.add_assoc]
      rw [hsplit N]
      apply CompleteOrderedField.add_le_add_left
      -- Each term bitTerm a (k+1+j) ≤ inv3Pow (k+1+j) = inv3Pow k * inv3Pow j
      have hmul : ∀ j, inv3Pow (R := R) (k + 1 + j) = Field.mul (inv3Pow k) (inv3Pow j) := by
        intro j
        induction j with
        | zero =>
          rw [Nat.add_zero]; simp only [inv3Pow]; rw [Field.mul_comm]
        | succ j ihj =>
          rw [Nat.add_succ]; simp only [inv3Pow]; rw [ihj, ← Field.mul_assoc,
              Field.mul_comm (Field.inv (Field.natCast 3)) (inv3Pow k), Field.mul_assoc]
      have hle_j : ∀ j, CompleteOrderedField.le (bitTerm (R := R) a (k + 1 + j))
                                                (Field.mul (inv3Pow k) (inv3Pow j)) := fun j => by
        rw [← hmul j]; exact bitTerm_le_inv3Pow a (k + 1 + j)
      have hsum := CompleteOrderedField.finSum_le_finSum hle_j N
      rw [CompleteOrderedField.finSum_mul_left] at hsum
      have hhalf := CompleteOrderedField.mul_le_mul_of_nonneg_left (inv3Pow_pos (R := R) k).1 (finSum_inv3Pow_le_half (R := R) N)
      rw [Field.mul_comm (inv3Pow (R := R) k) (Field.inv (Field.natCast 2))] at hhalf
      exact CompleteOrderedField.le_trans _ _ _ hsum hhalf
    have ha_le : CompleteOrderedField.le (ternaryEncode (R := R) a)
        (Field.add (CompleteOrderedField.finSum (bitTerm (R := R) a) k)
                   (Field.mul (Field.inv (Field.natCast 2)) (inv3Pow k))) := by
      apply CompleteOrderedField.seriesSum_le; intro N
      have hmono := CompleteOrderedField.finSum_mono (bitTerm_nonneg (R := R) a) (show N ≤ k + 1 + N by omega)
      exact CompleteOrderedField.le_trans _ _ _ hmono (htail N)
    have hprefix : CompleteOrderedField.finSum (bitTerm (R := R) a) k =
                   CompleteOrderedField.finSum (bitTerm (R := R) c) k := by
      have haux : ∀ m, m ≤ k → CompleteOrderedField.finSum (bitTerm (R := R) a) m =
                               CompleteOrderedField.finSum (bitTerm (R := R) c) m := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ m ihm =>
          intro hm
          simp only [CompleteOrderedField.finSum]
          rw [ihm (by omega)]
          unfold bitTerm; rw [hag m (by omega)]
      exact haux k (Nat.le_refl k)
    have hc_ge : CompleteOrderedField.le
        (Field.add (CompleteOrderedField.finSum (bitTerm (R := R) a) k) (inv3Pow k))
        (ternaryEncode (R := R) c) := by
      have hM : ∀ N, CompleteOrderedField.le (CompleteOrderedField.finSum (bitTerm (R := R) c) N) (Field.inv (Field.natCast 2)) :=
        fun N => CompleteOrderedField.le_trans _ _ _
          (CompleteOrderedField.finSum_le_finSum (bitTerm_le_inv3Pow c) N) (finSum_inv3Pow_le_half N)
      have h1 := CompleteOrderedField.finSum_le_seriesSum hM (k + 1)
      simp only [CompleteOrderedField.finSum, bitTerm, hc, ↓reduceIte] at h1
      rw [← hprefix] at h1
      exact h1
    have hhalf_lt : CompleteOrderedField.lt (Field.mul (Field.inv (Field.natCast 2)) (inv3Pow (R := R) k)) (inv3Pow k) := by
      have h2pos : CompleteOrderedField.lt (Field.zero : R) (Field.natCast 2) :=
        CompleteOrderedField.natCast_pos (by omega)
      have hinv2_lt : CompleteOrderedField.lt (Field.inv (Field.natCast 2) : R) Field.one := by
        have h1lt2 : CompleteOrderedField.lt (Field.one : R) (Field.natCast 2) := by
          have h := CompleteOrderedField.add_lt_add_left (Field.one : R) CompleteOrderedField.zero_lt_one
          rw [Field.add_zero] at h
          rw [Field.natCast_succ 1, Field.natCast_one]
          exact h
        have hinv2 := CompleteOrderedField.inv_pos h2pos
        have hmul_lt : CompleteOrderedField.lt (Field.mul (Field.inv (Field.natCast 2)) (Field.one : R))
                                               (Field.mul (Field.inv (Field.natCast 2)) (Field.natCast 2)) := by
          have hdiff : CompleteOrderedField.lt Field.zero (Field.sub (Field.natCast 2 : R) Field.one) := by
            have := CompleteOrderedField.add_lt_add_left (Field.neg (Field.one : R)) h1lt2
            rw [Field.neg_add, Field.add_comm] at this; exact this
          have hprod := CompleteOrderedField.mul_pos hinv2 hdiff
          simp only [Field.sub] at hprod
          rw [Field.left_distrib, Field.mul_neg] at hprod
          have := CompleteOrderedField.add_lt_add_left (Field.mul (Field.inv (Field.natCast 2)) Field.one) hprod
          rw [Field.add_zero, Field.add_comm (Field.mul (Field.inv (Field.natCast 2)) (Field.natCast 2)),
              ← Field.add_assoc, Field.add_neg, Field.zero_add] at this
          exact this
        rw [Field.mul_one, Field.inv_mul _ h2pos.2.symm] at hmul_lt
        exact hmul_lt
      have hdiff : CompleteOrderedField.lt Field.zero (Field.sub (Field.one : R) (Field.inv (Field.natCast 2))) := by
        have := CompleteOrderedField.add_lt_add_left (Field.neg (Field.inv (Field.natCast 2) : R)) hinv2_lt
        rw [Field.neg_add, Field.add_comm] at this; exact this
      have hprod := CompleteOrderedField.mul_pos hdiff (inv3Pow_pos (R := R) k)
      simp only [Field.sub] at hprod
      rw [Field.right_distrib, Field.one_mul, Field.neg_mul] at hprod
      have := CompleteOrderedField.add_lt_add_left (Field.mul (Field.inv (Field.natCast 2)) (inv3Pow (R := R) k)) hprod
      rw [Field.add_zero, Field.add_comm (inv3Pow k), ← Field.add_assoc, Field.add_neg, Field.zero_add] at this
      exact this
    have hlt_mid := CompleteOrderedField.add_lt_add_left (CompleteOrderedField.finSum (bitTerm (R := R) a) k) hhalf_lt
    exact CompleteOrderedField.lt_of_le_of_lt ha_le (CompleteOrderedField.lt_of_lt_of_le hlt_mid hc_ge)
  cases hb1 : b₁ k <;> cases hb2 : b₂ k
  · exact absurd (hb1.trans hb2.symm) hkne
  · exact (hsep b₁ b₂ hagree hb1 hb2).2
  · exact (hsep b₂ b₁ (fun j hj => (hagree j hj).symm) hb2 hb1).2.symm
  · exact absurd (hb1.trans hb2.symm) hkne

/-- Rational Cayley transform t ↦ ((1 - t²)/(1 + t²), 2t/(1 + t²)) ∈ 𝕋 (unit circle). -/
def cayleyCircle {R : Type u} [CompleteOrderedField R] (t : R) : Complex R :=
  let d := Field.add Field.one (Field.mul t t)
  let invd := Field.inv d
  ⟨Field.mul (Field.sub Field.one (Field.mul t t)) invd,
   Field.mul (Field.add t t) invd⟩

theorem cayleyCircle_normSq {R : Type u} [CompleteOrderedField R] (t : R) :
    Complex.normSq (cayleyCircle t) = Field.one := by
  let t2 := Field.mul t t
  let d := Field.add Field.one t2
  have hdpos : CompleteOrderedField.lt Field.zero d := by
    have h1 := CompleteOrderedField.add_le_add_left Field.zero t2 Field.one (CompleteOrderedField.sq_nonneg t)
    rw [Field.add_zero] at h1
    exact CompleteOrderedField.lt_of_lt_of_le CompleteOrderedField.zero_lt_one h1
  have hdne : d ≠ Field.zero := hdpos.2.symm
  unfold cayleyCircle Complex.normSq
  simp only
  -- (1 - t²)² + (2t)² = (1 + t²)²
  have hnum : Field.add (Field.mul (Field.sub Field.one t2) (Field.sub Field.one t2))
                        (Field.mul (Field.add t t) (Field.add t t)) = Field.mul d d := by
    simp only [Field.sub, d, t2]
    rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.left_distrib, Field.left_distrib,
        Field.one_mul, Field.mul_one, Field.one_mul, Field.mul_one, Field.one_mul,
        Field.mul_neg, Field.neg_mul, Field.neg_neg]
    let x := Field.mul t t
    let x2 := Field.mul x x
    change Field.add (Field.add (Field.add Field.one (Field.neg x)) (Field.add (Field.neg x) x2))
                     (Field.add (Field.add x x) (Field.add x x)) =
           Field.add (Field.add Field.one x) (Field.add x x2)
    rw [Field.add_swap (Field.add Field.one (Field.neg x)) (Field.add (Field.neg x) x2) (Field.add x x) (Field.add x x),
        Field.add_swap Field.one (Field.neg x) x x, Field.neg_add, Field.add_zero,
        Field.add_swap (Field.neg x) x2 x x, Field.neg_add, Field.zero_add, Field.add_comm x2 x]
  have hfac : Field.add (Field.mul (Field.mul (Field.sub Field.one t2) (Field.inv d))
                                   (Field.mul (Field.sub Field.one t2) (Field.inv d)))
                        (Field.mul (Field.mul (Field.add t t) (Field.inv d))
                                   (Field.mul (Field.add t t) (Field.inv d))) =
              Field.mul (Field.add (Field.mul (Field.sub Field.one t2) (Field.sub Field.one t2))
                                   (Field.mul (Field.add t t) (Field.add t t)))
                        (Field.mul (Field.inv d) (Field.inv d)) := by
    have hsq : ∀ u v : R, Field.mul (Field.mul u v) (Field.mul u v) = Field.mul (Field.mul u u) (Field.mul v v) :=
      fun u v => by rw [Field.mul_assoc, Field.mul_assoc, ← Field.mul_assoc v u v, Field.mul_comm v u, Field.mul_assoc]
    rw [hsq, hsq, ← Field.right_distrib]
  rw [hfac, hnum]
  rw [Field.mul_assoc, ← Field.mul_assoc d (Field.inv d) (Field.inv d),
      Field.mul_inv d hdne, Field.one_mul, Field.mul_inv d hdne]

theorem cayleyCircle_injective {R : Type u} [CompleteOrderedField R] {t₁ t₂ : R}
    (_ht₁ : CompleteOrderedField.le Field.zero t₁) (_ht₂ : CompleteOrderedField.le Field.zero t₂)
    (heq : cayleyCircle t₁ = cayleyCircle t₂) : t₁ = t₂ := by
  -- From re = (1 - t²)/(1 + t²) = 2/(1 + t²) - 1, we get t₁² = t₂², hence t₁ = t₂!
  have hre := congrArg Complex.re heq
  have him := congrArg Complex.im heq
  let d₁ := Field.add Field.one (Field.mul t₁ t₁)
  let d₂ := Field.add Field.one (Field.mul t₂ t₂)
  have hd₁ : d₁ ≠ Field.zero := (CompleteOrderedField.lt_of_lt_of_le CompleteOrderedField.zero_lt_one (by
    have := CompleteOrderedField.add_le_add_left Field.zero _ Field.one (CompleteOrderedField.sq_nonneg t₁)
    rw [Field.add_zero] at this; exact this)).2.symm
  have hd₂ : d₂ ≠ Field.zero := (CompleteOrderedField.lt_of_lt_of_le CompleteOrderedField.zero_lt_one (by
    have := CompleteOrderedField.add_le_add_left Field.zero _ Field.one (CompleteOrderedField.sq_nonneg t₂)
    rw [Field.add_zero] at this; exact this)).2.symm
  -- Multiply hre by d₁ * d₂: (1 - t₁²)(1 + t₂²) = (1 - t₂²)(1 + t₁²) => 2 t₂² = 2 t₁² => t₁² = t₂²
  have hcross : Field.mul (Field.sub Field.one (Field.mul t₁ t₁)) d₂ =
                Field.mul (Field.sub Field.one (Field.mul t₂ t₂)) d₁ := by
    have h1 := congrArg (fun z => Field.mul (Field.mul z d₁) d₂) hre
    simp only [cayleyCircle] at h1
    rw [Field.mul_assoc _ (Field.inv d₁) d₁, Field.inv_mul d₁ hd₁, Field.mul_one,
        Field.mul_assoc _ (Field.inv d₂) d₁, Field.mul_comm (Field.inv d₂) d₁,
        ← Field.mul_assoc _ d₁ (Field.inv d₂), Field.mul_assoc _ (Field.inv d₂) d₂,
        Field.inv_mul d₂ hd₂, Field.mul_one] at h1
    exact h1
  have hsq_eq : Field.mul t₁ t₁ = Field.mul t₂ t₂ := by
    simp only [Field.sub, d₁, d₂] at hcross
    rw [Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.left_distrib, Field.right_distrib, Field.right_distrib,
        Field.one_mul, Field.mul_one, Field.one_mul, Field.mul_one, Field.one_mul,
        Field.neg_mul, Field.neg_mul, Field.mul_comm (Field.mul t₂ t₂) (Field.mul t₁ t₁)] at hcross
    have h1 : Field.add (Field.neg (Field.mul t₁ t₁))
                (Field.add (Field.mul t₂ t₂) (Field.neg (Field.mul (Field.mul t₁ t₁) (Field.mul t₂ t₂)))) =
              Field.add (Field.neg (Field.mul t₂ t₂))
                (Field.add (Field.mul t₁ t₁) (Field.neg (Field.mul (Field.mul t₁ t₁) (Field.mul t₂ t₂)))) := by
      rw [Field.add_assoc, Field.add_assoc] at hcross
      exact Field.add_left_cancel hcross
    have h2 : Field.add (Field.neg (Field.mul t₁ t₁)) (Field.mul t₂ t₂) =
              Field.add (Field.neg (Field.mul t₂ t₂)) (Field.mul t₁ t₁) := by
      rw [← Field.add_assoc (Field.neg (Field.mul t₁ t₁)), Field.add_comm (Field.add (Field.neg (Field.mul t₁ t₁)) _),
          ← Field.add_assoc (Field.neg (Field.mul t₂ t₂)), Field.add_comm (Field.add (Field.neg (Field.mul t₂ t₂)) _)] at h1
      exact Field.add_left_cancel h1
    have h3 := congrArg (fun z => Field.add (Field.add z (Field.mul t₁ t₁)) (Field.mul t₂ t₂)) h2
    rw [Field.add_comm (Field.neg (Field.mul t₁ t₁)), Field.add_assoc _ (Field.neg (Field.mul t₁ t₁)),
        Field.neg_add, Field.add_zero,
        Field.add_assoc (Field.neg (Field.mul t₂ t₂)) (Field.mul t₁ t₁) (Field.mul t₁ t₁),
        Field.add_comm (Field.neg (Field.mul t₂ t₂)), Field.add_assoc _ (Field.neg (Field.mul t₂ t₂)),
        Field.neg_add, Field.add_zero] at h3
    have h2ne : (Field.natCast 2 : R) ≠ Field.zero := (CompleteOrderedField.natCast_pos (by omega)).2.symm
    have h4 : Field.mul (Field.natCast 2) (Field.mul t₂ t₂) = Field.mul (Field.natCast 2) (Field.mul t₁ t₁) := by
      rw [Field.natCast_succ, Field.natCast_one, Field.right_distrib, Field.right_distrib, Field.one_mul, Field.one_mul]
      exact h3
    have h5 := congrArg (Field.mul (Field.inv (Field.natCast 2))) h4
    rw [← Field.mul_assoc, Field.inv_mul _ h2ne, Field.one_mul,
        ← Field.mul_assoc, Field.inv_mul _ h2ne, Field.one_mul] at h5
    exact h5.symm
  have hd_eq : d₁ = d₂ := congrArg (Field.add Field.one) hsq_eq
  simp only [cayleyCircle] at him
  have him2 : Field.mul (Field.add t₁ t₁) (Field.inv d₁) = Field.mul (Field.add t₂ t₂) (Field.inv d₁) := by
    change Field.mul (Field.add t₁ t₁) (Field.inv d₁) = Field.mul (Field.add t₂ t₂) (Field.inv d₂) at him
    rw [← hd_eq] at him; exact him
  have him3 := congrArg (fun z => Field.mul z d₁) him2
  rw [Field.mul_assoc, Field.mul_assoc, Field.inv_mul d₁ hd₁, Field.mul_one, Field.mul_one] at him3
  have h2ne : (Field.natCast 2 : R) ≠ Field.zero := (CompleteOrderedField.natCast_pos (by omega)).2.symm
  have h4 : Field.mul (Field.natCast 2) t₁ = Field.mul (Field.natCast 2) t₂ := by
    rw [Field.natCast_succ, Field.natCast_one, Field.right_distrib, Field.right_distrib, Field.one_mul, Field.one_mul]
    exact him3
  have h5 := congrArg (Field.mul (Field.inv (Field.natCast 2))) h4
  rw [← Field.mul_assoc, Field.inv_mul _ h2ne, Field.one_mul,
      ← Field.mul_assoc, Field.inv_mul _ h2ne, Field.one_mul] at h5
  exact h5

/-- The 1-dimensional complex Hilbert space ℂ¹ = Complex R. -/
instance instInnerC1 {R : Type u} [CompleteOrderedField R] : InnerProductSpace R (Complex R) where
  vzero := Field.zero
  vadd := Field.add
  vneg := Field.neg
  smul := Field.mul
  inner x y := Field.mul x (Complex.conj y)
  vadd_assoc := Field.add_assoc
  vzero_add := Field.zero_add
  vadd_neg := Field.add_neg
  vadd_comm := Field.add_comm
  smul_add := Field.left_distrib
  add_smul := Field.right_distrib
  mul_smul := Field.mul_assoc
  one_smul := Field.one_mul
  inner_add_left x y z := Field.right_distrib x y (Complex.conj z)
  inner_smul_left a x y := Field.mul_assoc a x (Complex.conj y)
  inner_conj_symm x y := by rw [Complex.conj_mul, Complex.conj_conj, Field.mul_comm]
  inner_self_im x := by rw [Complex.mul_conj_self]; rfl
  inner_self_nonneg x := by rw [Complex.mul_conj_self]; exact Complex.normSq_nonneg x
  inner_self_eq_zero x h := by
    rw [Complex.mul_conj_self] at h
    exact (Complex.normSq_eq_zero_iff x).mp h

/-- Multiplication by a unit-modulus scalar λ ∈ 𝕋 on ℂ¹ is a 1-isometry! -/
def unitScalarOp {R : Type u} [CompleteOrderedField R] (lam : Complex R)
    (hlam : Complex.normSq lam = Field.one) : BoundedOp R (Complex R) where
  toFun z := Field.mul lam z
  map_add x y := Field.left_distrib lam x y
  map_smul a x := by
    show Field.mul lam (Field.mul a x) = Field.mul a (Field.mul lam x)
    rw [← Field.mul_assoc, Field.mul_comm lam a, Field.mul_assoc]
  adjoint z := Field.mul (Complex.conj lam) z
  adj_add x y := Field.left_distrib _ x y
  adj_smul a x := by
    show Field.mul (Complex.conj lam) (Field.mul a x) = Field.mul a (Field.mul (Complex.conj lam) x)
    rw [← Field.mul_assoc, Field.mul_comm (Complex.conj lam) a, Field.mul_assoc]
  adjoint_spec x y := by
    show Field.mul (Field.mul lam x) (Complex.conj y) =
         Field.mul x (Complex.conj (Field.mul (Complex.conj lam) y))
    rw [Complex.conj_mul, Complex.conj_conj, Field.mul_assoc, Field.mul_comm lam (Complex.conj y),
        Field.mul_comm lam (Field.mul x (Complex.conj y)), Field.mul_assoc]
  bounded := ⟨Field.one, CompleteOrderedField.zero_le_one, fun x => by
    have hL : InnerProductSpace.normSqVec (R := R) (Field.mul lam x) = Complex.normSq (Field.mul lam x) := by
      unfold InnerProductSpace.normSqVec
      show (Field.mul (Field.mul lam x) (Complex.conj (Field.mul lam x))).re = _
      rw [Complex.mul_conj_self]; rfl
    have hR : InnerProductSpace.normSqVec (R := R) x = Complex.normSq x := by
      unfold InnerProductSpace.normSqVec
      show (Field.mul x (Complex.conj x)).re = _
      rw [Complex.mul_conj_self]; rfl
    rw [hL, hR, Complex.normSq_mul, hlam, Field.one_mul]
    exact CompleteOrderedField.le_refl _⟩

theorem unitScalarOp_is1Isometry {R : Type u} [CompleteOrderedField R] (lam : Complex R)
    (hlam : Complex.normSq lam = Field.one) :
    BoundedOp.IsMIsometry 1 (unitScalarOp lam hlam) := by
  intro x
  unfold BoundedOp.betaOp BoundedOp.betaPartial
  unfold BoundedOp.betaPartial
  simp only [BoundedOp.binom, Nat.sub_self, Nat.add_zero, BoundedOp.signedNat,
             Nat.zero_mod, Nat.reduceMod, ↓reduceIte, Field.natCast_one,
             BoundedOp.adjPow, BoundedOp.pow, unitScalarOp]
  have hcone : Complex.ofReal (Field.one : R) = (Field.one : Complex R) := rfl
  rw [hcone]
  show Field.add (Field.mul (Field.neg Field.one) x)
                 (Field.mul Field.one (Field.mul (Complex.conj lam) (Field.mul lam x))) = Field.zero
  rw [Field.neg_mul, Field.one_mul, Field.one_mul, ← Field.mul_assoc,
      Field.mul_comm (Complex.conj lam) lam, Complex.mul_conj_self, hlam]
  change Field.add (Field.neg x) (Field.mul Field.one x) = Field.zero
  rw [Field.one_mul, Field.neg_add]

/-- Question 11 (Complete Disproof for m = 1 on any separable Hilbert space K):
    NO 1-isometry A ∈ L(K) on a separable Hilbert space K can be universal for all
    1-isometries on separable Hilbert spaces (not even for 1D unitaries on ℂ!). -/
theorem muller_q11_no_separable_universal_1 {R : Type u} {K : Type v}
    [CompleteOrderedField R] [InnerProductSpace R K]
    (hsep : IsSeparable R K) (A : BoundedOp R K) (hA : BoundedOp.IsMIsometry 1 A) :
    ¬ (∀ (T : BoundedOp R (Complex R)), BoundedOp.IsMIsometry 1 T → IsUnitarilyEquivToRestriction A T) := by
  intro huniv
  obtain ⟨d, hdense⟩ := hsep
  -- For each b : Nat → Bool, get eigenvector v b ∈ K with ‖v b‖² = 1 and A (v b) = λ(b) • (v b)
  let lam : (Nat → Bool) → Complex R := fun b => cayleyCircle (ternaryEncode b)
  have hlam_norm : ∀ b, Complex.normSq (lam b) = Field.one := fun b => cayleyCircle_normSq _
  have hU : ∀ b : Nat → Bool, ∃ v : K,
      InnerProductSpace.normSqVec (R := R) v = Field.one ∧
      A.toFun v = InnerProductSpace.smul (lam b) v := by
    intro b
    obtain ⟨U, hisom, hinter⟩ := huniv (unitScalarOp (lam b) (hlam_norm b)) (unitScalarOp_is1Isometry _ _)
    refine ⟨U Field.one, ?_, ?_⟩
    · unfold InnerProductSpace.normSqVec
      rw [hisom Field.one Field.one]
      show (Field.mul Field.one (Complex.conj (Field.one : Complex R))).re = Field.one
      rw [Complex.mul_conj_self]
      show Field.add (Field.mul Field.one Field.one) (Field.mul Field.zero Field.zero) = Field.one
      rw [Field.one_mul, Field.mul_zero, Field.add_zero]
    · have h1 := (hinter Field.one).symm
      -- Also U is linear? Wait: we only assumed hisom, which implies U (a • x) = a • U x!
      -- Prove U (a • 1) = a • U 1 directly from ‖U(a•1) - a•U(1)‖² = 0!
      have hsmul : U (lam b) = InnerProductSpace.smul (lam b) (U Field.one) := by
        apply AddCommGroup.vadd_left_cancel (x := AddCommGroup.vneg (InnerProductSpace.smul (lam b) (U Field.one)))
        rw [AddCommGroup.vneg_add, AddCommGroup.vadd_comm]
        apply InnerProductSpace.inner_self_eq_zero (R := R)
        -- Expand ⟨U(λ) - λ•U(1), U(λ) - λ•U(1)⟩ = |λ|² - λ*conj(λ) - λ*conj(λ) + |λ|² = 0!
        have hexp : InnerProductSpace.inner (R := R)
            (AddCommGroup.vadd (U (lam b)) (AddCommGroup.vneg (InnerProductSpace.smul (lam b) (U Field.one))))
            (AddCommGroup.vadd (U (lam b)) (AddCommGroup.vneg (InnerProductSpace.smul (lam b) (U Field.one)))) =
            Field.zero := by
          rw [InnerProductSpace.inner_add_left, InnerProductSpace.inner_add_right, InnerProductSpace.inner_add_right,
              InnerProductSpace.inner_neg_right, InnerProductSpace.inner_neg_left, InnerProductSpace.inner_neg_right,
              InnerProductSpace.inner_neg_left, Field.neg_neg, InnerProductSpace.inner_smul_right,
              InnerProductSpace.inner_smul_left, InnerProductSpace.inner_smul_left, InnerProductSpace.inner_smul_right,
              hisom (lam b) (lam b), hisom (lam b) Field.one, hisom Field.one (lam b), hisom Field.one Field.one]
          show Field.add (Field.add (Field.mul (lam b) (Complex.conj (lam b)))
                                    (Field.neg (Field.mul (Complex.conj (lam b)) (Field.mul (lam b) (Complex.conj Field.one)))))
                         (Field.add (Field.neg (Field.mul (lam b) (Field.mul Field.one (Complex.conj (lam b)))))
                                    (Field.mul (lam b) (Field.mul (Complex.conj (lam b)) (Field.mul Field.one (Complex.conj Field.one))))) = Field.zero
          have hc1 : Complex.conj (Field.one : Complex R) = Field.one := Complex.ext rfl Field.neg_zero
          rw [hc1, Field.mul_one, Field.one_mul, Field.mul_one, Field.mul_one,
              Field.mul_comm (Complex.conj (lam b)) (lam b),
              Field.add_neg, Field.neg_add, Field.zero_add]
        exact congrArg Complex.re hexp
      rw [h1]
      show U (Field.mul (lam b) Field.one) = InnerProductSpace.smul (lam b) (U Field.one)
      rw [Field.mul_one]
      exact hsmul
  let v : (Nat → Bool) → K := fun b => Classical.choose (hU b)
  have hv_norm : ∀ b, InnerProductSpace.normSqVec (R := R) (v b) = Field.one :=
    fun b => (Classical.choose_spec (hU b)).1
  have hv_eig : ∀ b, A.toFun (v b) = InnerProductSpace.smul (lam b) (v b) :=
    fun b => (Classical.choose_spec (hU b)).2
  -- Orthogonality: b₁ ≠ b₂ → ⟨v b₁, v b₂⟩ = 0
  have horth : ∀ b₁ b₂, b₁ ≠ b₂ → InnerProductSpace.inner (R := R) (v b₁) (v b₂) = Field.zero := by
    intro b₁ b₂ hne
    have hlam_ne : lam b₁ ≠ lam b₂ := fun h =>
      ternaryEncode_injective hne (cayleyCircle_injective (ternaryEncode_nonneg b₁) (ternaryEncode_nonneg b₂) h)
    have hiso := BoundedOp.isMIsometry_one_inner hA (v b₁) (v b₂)
    rw [hv_eig b₁, hv_eig b₂, InnerProductSpace.inner_smul_left, InnerProductSpace.inner_smul_right,
        ← Field.mul_assoc] at hiso
    -- (lam b₁ * conj (lam b₂) - 1) * ⟨v b₁, v b₂⟩ = 0, and lam b₁ * conj (lam b₂) ≠ 1
    have hprod_ne : Field.sub (Field.mul (lam b₁) (Complex.conj (lam b₂))) Field.one ≠ Field.zero := by
      intro h0
      have heq1 : Field.mul (lam b₁) (Complex.conj (lam b₂)) = Field.one := by
        have := congrArg (fun z => Field.add z Field.one) h0
        simp only [Field.sub] at this
        rw [Field.add_assoc, Field.neg_add, Field.add_zero, Field.zero_add] at this; exact this
      have heq2 := congrArg (fun z => Field.mul z (lam b₂)) heq1
      rw [Field.mul_assoc, Field.mul_comm (Complex.conj (lam b₂)) (lam b₂),
          Complex.mul_conj_self, hlam_norm b₂] at heq2
      change Field.mul (lam b₁) Field.one = Field.mul Field.one (lam b₂) at heq2
      rw [Field.mul_one, Field.one_mul] at heq2
      exact hlam_ne heq2
    have hzero_prod : Field.mul (Field.sub (Field.mul (lam b₁) (Complex.conj (lam b₂))) Field.one)
                                (InnerProductSpace.inner (R := R) (v b₁) (v b₂)) = Field.zero := by
      simp only [Field.sub]
      rw [Field.right_distrib, Field.neg_mul, Field.one_mul, hiso, Field.add_neg]
    apply Classical.byContradiction
    intro hne_inn
    exact Field.mul_ne_zero hprod_ne hne_inn hzero_prod
  -- Choose index f(b) ∈ ℕ with ‖v b - d (f b)‖² < 1/2
  have hhalf_pos : CompleteOrderedField.lt (Field.zero : R) (Field.inv (Field.natCast 2)) :=
    CompleteOrderedField.inv_pos (CompleteOrderedField.natCast_pos (by omega))
  let f : (Nat → Bool) → Nat := fun b => Classical.choose (hdense (v b) (Field.inv (Field.natCast 2)) hhalf_pos)
  have hf_spec : ∀ b, CompleteOrderedField.lt
      (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b) (d (f b))))
      (Field.inv (Field.natCast 2)) :=
    fun b => Classical.choose_spec (hdense (v b) (Field.inv (Field.natCast 2)) hhalf_pos)
  -- Show f is injective, contradicting Cantor's theorem!
  apply cantor_no_injection f
  intro b₁ b₂ hfeq
  apply Classical.byContradiction
  intro hne
  have hdist : InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₁) (v b₂)) =
               Field.natCast 2 := by
    rw [InnerProductSpace.normSqVec_sub_of_orthog (horth b₁ b₂ hne), hv_norm b₁, hv_norm b₂]
    rw [Field.natCast_succ 1, Field.natCast_one]
  -- v b₁ - v b₂ = (v b₁ - d n) + (d n - v b₂), so ‖v b₁ - v b₂‖² ≤ 2‖v b₁ - d n‖² + 2‖v b₂ - d n‖² < 2*(1/2) + 2*(1/2) = 2!
  have hsub_eq : AddCommGroup.vsub (v b₁) (v b₂) =
      AddCommGroup.vadd (AddCommGroup.vsub (v b₁) (d (f b₁)))
                             (AddCommGroup.vneg (AddCommGroup.vsub (v b₂) (d (f b₂)))) := by
    simp only [AddCommGroup.vsub]
    rw [hfeq, AddCommGroup.vneg_vadd, AddCommGroup.vneg_vneg,
        AddCommGroup.vadd_comm (AddCommGroup.vneg (v b₂)) (d (f b₂)),
        ← AddCommGroup.vadd_assoc, AddCommGroup.vadd_assoc (v b₁),
        AddCommGroup.vneg_add, AddCommGroup.vadd_zero]
  have hneg_norm : InnerProductSpace.normSqVec (R := R)
      (AddCommGroup.vneg (AddCommGroup.vsub (v b₂) (d (f b₂)))) =
      InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₂) (d (f b₂))) := by
    unfold InnerProductSpace.normSqVec
    rw [InnerProductSpace.inner_neg_left, InnerProductSpace.inner_neg_right, Field.neg_neg]
  have hpar := InnerProductSpace.normSqVec_add_le (R := R)
      (AddCommGroup.vsub (v b₁) (d (f b₁)))
      (AddCommGroup.vneg (AddCommGroup.vsub (v b₂) (d (f b₂))))
  rw [← hsub_eq, hdist, hneg_norm] at hpar
  have hlt1 : CompleteOrderedField.lt
      (Field.add (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₁) (d (f b₁))))
                 (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₁) (d (f b₁)))))
      Field.one := by
    have h := CompleteOrderedField.add_lt_add (hf_spec b₁) (hf_spec b₁)
    have h2inv : Field.add (Field.inv (Field.natCast 2) : R) (Field.inv (Field.natCast 2)) = Field.one := by
      have h2ne : (Field.natCast 2 : R) ≠ Field.zero := (CompleteOrderedField.natCast_pos (by omega)).2.symm
      have : Field.add (Field.inv (Field.natCast 2) : R) (Field.inv (Field.natCast 2)) =
             Field.mul (Field.natCast 2) (Field.inv (Field.natCast 2)) := by
        rw [Field.natCast_succ, Field.natCast_one, Field.right_distrib, Field.one_mul]
      rw [this, Field.mul_inv _ h2ne]
    rw [h2inv] at h; exact h
  have hlt2 : CompleteOrderedField.lt
      (Field.add (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₂) (d (f b₂))))
                 (InnerProductSpace.normSqVec (R := R) (AddCommGroup.vsub (v b₂) (d (f b₂)))))
      Field.one := by
    have h := CompleteOrderedField.add_lt_add (hf_spec b₂) (hf_spec b₂)
    have h2inv : Field.add (Field.inv (Field.natCast 2) : R) (Field.inv (Field.natCast 2)) = Field.one := by
      have h2ne : (Field.natCast 2 : R) ≠ Field.zero := (CompleteOrderedField.natCast_pos (by omega)).2.symm
      have : Field.add (Field.inv (Field.natCast 2) : R) (Field.inv (Field.natCast 2)) =
             Field.mul (Field.natCast 2) (Field.inv (Field.natCast 2)) := by
        rw [Field.natCast_succ, Field.natCast_one, Field.right_distrib, Field.one_mul]
      rw [this, Field.mul_inv _ h2ne]
    rw [h2inv] at h; exact h
  have hlt_two := CompleteOrderedField.add_lt_add hlt1 hlt2
  have h11 : Field.add (Field.one : R) Field.one = Field.natCast 2 := by
    rw [Field.natCast_succ, Field.natCast_one]
  rw [h11] at hlt_two
  exact CompleteOrderedField.not_le_of_lt hlt_two hpar

end MullerUniversalMIsometry

#print axioms MullerUniversalMIsometry.muller_q11_no_universal_ge_3
#print axioms MullerUniversalMIsometry.WeightedL2.shift_two_isometry
#print axioms MullerUniversalMIsometry.WeightedL2.muller_q11_no_universal_ge_2
#print axioms MullerUniversalMIsometry.muller_q11_no_separable_universal_1

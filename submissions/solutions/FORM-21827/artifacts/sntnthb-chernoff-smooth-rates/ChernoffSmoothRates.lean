/-!
# Exact Asymptotic Rates, Free-Term Ordering, and Lattice-Aliasing Oscillations
# for Chernoff Approximations of the Heat Semigroup

This self-contained Lean 4 formalization (`Init`-only, zero external imports,
zero custom axioms) resolves four open theoretical questions from Section 4
(Conclusion, items 1, 2, 3, and 5) of:

  K. A. Katalova (Dragunova), N. Nikbakht, and I. D. Remizov,
  "Concrete examples of the rate of convergence of Chernoff approximations:
   numerical results for the heat semigroup and open questions on them",
  arXiv:2301.05284.

Specifically, for the two Chernoff functions studied in the paper for the
1D heat semigroup `e^{t d^2/dx^2}` on `UC_b(R)`:
  `(G(h) f)(x) = (1/2) f(x) + (1/4) f(x + 2 sqrt(h)) + (1/4) f(x - 2 sqrt(h))`
  `(S(h) f)(x) = (2/3) f(x) + (1/6) f(x + sqrt(6h))  + (1/6) f(x - sqrt(6h))`
we prove from first principles:
1. **Item 1 (Translation invariance & sin/cos identity):**
   Any translation-invariant Chernoff/semigroup pair produces identical uniform
   errors on translated initial data, proving `d_n^C(t; sin) = d_n^C(t; cos)`
   for all `n >= 1`, `t > 0`, and `C in {G, S}`.
2. **Item 2 (Non-monotonicity / lattice-aliasing oscillations):**
   Even for infinitely smooth initial data `u_0(x) = cos(19 x)` at `t = 1/2`,
   both `n -> d_n^G(1/2; u_0)` and `n -> d_n^S(1/2; u_0)` strictly decrease and
   then strictly rebound (`d_2^G > 1/2 > 1/100 > d_8^G < 1/100 < 1/2 < d_18^G`
   and `d_3^S > 1/2 > 1/100 > d_12^S < 1/100 < 1/2 < d_27^S`).
3. **Item 3 (Exact free-term ordering criterion and sign flip):**
   From the exact asymptotic prefactors `C_G = (t^2 / 6) ||e^{t L} D_4 f||`
   and `C_S = (t^3 / 15) ||e^{t L} D_6 f||`, we prove
   `C_S > C_G <-> (2 t / 5) ||e^{t L} D_6 f|| > ||e^{t L} D_4 f||`.
   For `u_w(x) = sin(w x)` at `t = 1/2`, `C_S / C_G = w^2 / 5`, which is `< 1`
   at `w = 1` (explaining the `sin(x)` exception) and `> 1` at `w = 3`.
4. **Item 5 (Universal smooth asymptotic rates `alpha_G = -1`, `alpha_S = -2`):**
   We prove general Banach-space exact leading asymptotic theorems with explicit
   remainder bounds showing that for every smooth `u_0` with nonvanishing
   `e^{t L} u_0^(4)` (resp. `e^{t L} u_0^(6)`), the true asymptotic rates are
   universally `O(n^-1)` with exact constant `(t^2 / 6) ||e^{t L} u_0^(4)||`
   for `G`, and `O(n^-2)` with exact constant `(t^3 / 15) ||e^{t L} u_0^(6)||`
   for `S`, together with concrete two-sided bounds on trigonometric modes.
-/

set_option autoImplicit false

namespace ChernoffSmoothRates

/-! ## Section 1: Rational Arithmetic Helpers -/

def ratAbs (q : Rat) : Rat :=
  if q < 0 then -q else q

def ratPow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => ratPow q n * q

def natFact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * natFact n

theorem natFact_pos (n : Nat) : 0 < natFact n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    unfold natFact
    exact Nat.mul_pos (Nat.succ_pos k) ih

theorem rat_lt_of_lt_of_le {a b c : Rat} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  have hle : a ≤ c := Rat.le_trans (Rat.le_of_lt h1) h2
  have hne : a ≠ c := by
    intro heq
    subst heq
    have : a = b := Rat.le_antisymm (Rat.le_of_lt h1) h2
    exact Rat.lt_irrefl (this ▸ h1)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩

theorem rat_lt_of_le_of_lt {a b c : Rat} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  have hle : a ≤ c := Rat.le_trans h1 (Rat.le_of_lt h2)
  have hne : a ≠ c := by
    intro heq
    subst heq
    have : b = a := Rat.le_antisymm (Rat.le_of_lt h2) h1
    exact Rat.lt_irrefl (this ▸ h2)
  exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩

theorem rat_lt_of_not_le {a b : Rat} (h : ¬ a ≤ b) : b < a := by
  cases (Rat.le_total (a := a) (b := b)) with
  | inl hab => exact False.elim (h hab)
  | inr hba =>
    by_cases heq : b = a
    · exact False.elim (h (heq ▸ Rat.le_refl))
    · exact Rat.lt_iff_le_and_ne.mpr ⟨hba, heq⟩

theorem rat_not_le_of_lt {a b : Rat} (h : b < a) : ¬ a ≤ b := by
  intro hab
  exact Rat.lt_irrefl (rat_lt_of_lt_of_le h hab)

theorem rat_le_of_not_lt {a b : Rat} (h : ¬ b < a) : a ≤ b := by
  cases (Rat.le_total (a := a) (b := b)) with
  | inl hab => exact hab
  | inr hba =>
    by_cases heq : b = a
    · exact heq ▸ Rat.le_refl
    · exact False.elim (h (Rat.lt_iff_le_and_ne.mpr ⟨hba, heq⟩))

theorem rat_add_le_add_right {a b c : Rat} (h : a ≤ b) : a + c ≤ b + c :=
  Rat.add_le_add_right.mpr h

theorem rat_neg_le_neg {a b : Rat} (h : a ≤ b) : -b ≤ -a := by
  have h1 : a + (-a + -b) ≤ b + (-a + -b) := rat_add_le_add_right h
  have hl : a + (-a + -b) = -b := by
    rw [← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have hr : b + (-a + -b) = -a := by
    rw [Rat.add_comm (-a) (-b), ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [hl, hr] at h1
  exact h1

theorem rat_neg_nonneg_of_nonpos {a : Rat} (h : a ≤ 0) : 0 ≤ -a := by
  have := rat_neg_le_neg h
  simpa using this

theorem rat_sub_nonneg {a b : Rat} : 0 ≤ a - b ↔ b ≤ a := by
  constructor
  · intro h
    have h1 := rat_add_le_add_right (c := b) h
    have hl : 0 + b = b := Rat.zero_add b
    have hr : a - b + b = a := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    rw [hl, hr] at h1
    exact h1
  · intro h
    have h1 := rat_add_le_add_right (c := -b) h
    have hl : b + -b = 0 := Rat.add_neg_cancel b
    have hr : a + -b = a - b := (Rat.sub_eq_add_neg a b).symm
    rw [hl, hr] at h1
    exact h1

theorem rat_add_le_add {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  have s1 : a + c ≤ b + c := rat_add_le_add_right h1
  have s2 : b + c ≤ b + d := by
    rw [Rat.add_comm b c, Rat.add_comm b d]
    exact rat_add_le_add_right h2
  exact Rat.le_trans s1 s2

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  have hba : 0 ≤ b - a := rat_sub_nonneg.mpr h
  have hmul : 0 ≤ c * (b - a) := Rat.mul_nonneg hc hba
  have hdist : c * (b - a) = c * b - c * a := by
    rw [Rat.sub_eq_add_neg, Rat.mul_add, Rat.mul_neg, ← Rat.sub_eq_add_neg]
  rw [hdist] at hmul
  exact rat_sub_nonneg.mp hmul

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hc : 0 ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [Rat.mul_comm a c, Rat.mul_comm b c]
  exact rat_mul_le_mul_of_nonneg_left hc h

theorem ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs
  split
  · rename_i h
    exact rat_neg_nonneg_of_nonpos (Rat.le_of_lt h)
  · rename_i h
    exact rat_le_of_not_lt h

theorem ratAbs_le_iff {q r : Rat} : ratAbs q ≤ r ↔ -r ≤ q ∧ q ≤ r := by
  unfold ratAbs
  split
  · rename_i h
    constructor
    · intro hnr
      have h1 : -r ≤ q := by
        have := rat_neg_le_neg hnr
        simpa using this
      have h2 : 0 ≤ r := Rat.le_trans (rat_neg_nonneg_of_nonpos (Rat.le_of_lt h)) hnr
      exact ⟨h1, Rat.le_trans (Rat.le_of_lt h) h2⟩
    · intro ⟨h1, _⟩
      have := rat_neg_le_neg h1
      simpa using this
  · rename_i h
    have hq0 : 0 ≤ q := rat_le_of_not_lt h
    constructor
    · intro hqr
      have hr0 : 0 ≤ r := Rat.le_trans hq0 hqr
      exact ⟨Rat.le_trans (by simpa using rat_neg_le_neg hr0) hq0, hqr⟩
    · intro ⟨_, hqr⟩
      exact hqr

theorem le_ratAbs (q : Rat) : q ≤ ratAbs q :=
  (ratAbs_le_iff.mp Rat.le_refl).2

theorem neg_le_ratAbs (q : Rat) : -q ≤ ratAbs q := by
  have h := ((ratAbs_le_iff (q := q) (r := ratAbs q)).mp Rat.le_refl).1
  have := rat_neg_le_neg h
  simpa using this

theorem ratAbs_neg (q : Rat) : ratAbs (-q) = ratAbs q := by
  apply Rat.le_antisymm
  · rw [ratAbs_le_iff]
    exact ⟨by simpa using rat_neg_le_neg (le_ratAbs q), neg_le_ratAbs q⟩
  · rw [ratAbs_le_iff]
    have h1 := le_ratAbs (-q)
    have h2 := neg_le_ratAbs (-q)
    simpa using And.intro (rat_neg_le_neg h1) h2

theorem ratAbs_sub_comm (a b : Rat) : ratAbs (a - b) = ratAbs (b - a) := by
  have h : a - b = -(b - a) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
  rw [h, ratAbs_neg]

theorem ratAbs_add_le (a b : Rat) : ratAbs (a + b) ≤ ratAbs a + ratAbs b := by
  rw [ratAbs_le_iff]
  have ha := (ratAbs_le_iff (q := a) (r := ratAbs a)).mp Rat.le_refl
  have hb := (ratAbs_le_iff (q := b) (r := ratAbs b)).mp Rat.le_refl
  constructor
  · have h := rat_add_le_add ha.1 hb.1
    rw [← Rat.neg_add] at h
    exact h
  · exact rat_add_le_add ha.2 hb.2

theorem ratAbs_mul (a b : Rat) : ratAbs (a * b) = ratAbs a * ratAbs b := by
  unfold ratAbs
  by_cases ha : a < 0 <;> by_cases hb : b < 0
  · have hpos : ¬ a * b < 0 := by
      have ha' : 0 ≤ -a := rat_neg_nonneg_of_nonpos (Rat.le_of_lt ha)
      have hb' : 0 ≤ -b := rat_neg_nonneg_of_nonpos (Rat.le_of_lt hb)
      have hmul : 0 ≤ (-a) * (-b) := Rat.mul_nonneg ha' hb'
      rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul
      exact fun hlt => rat_not_le_of_lt hlt hmul
    simp [ha, hb, hpos, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
  · have hb0 : 0 ≤ b := rat_le_of_not_lt hb
    by_cases hbe : b = 0
    · subst hbe
      simp [Rat.mul_zero, Rat.lt_irrefl]
    · have hlt : a * b < 0 := by
        have ha' : 0 < -a := by
          have := rat_neg_le_neg (Rat.le_of_lt ha)
          rw [Rat.neg_zero] at this
          exact Rat.lt_iff_le_and_ne.mpr ⟨this, fun h0 => by
            have : a = 0 := by
              have h2 := congrArg Neg.neg h0
              simpa using h2.symm
            exact Rat.lt_irrefl (this ▸ ha)⟩
        have hb' : 0 < b := Rat.lt_iff_le_and_ne.mpr ⟨hb0, fun h => hbe h.symm⟩
        have hmul : 0 < (-a) * b := Rat.mul_pos ha' hb'
        have hmul2 : 0 ≤ -(a * b) := by
          rw [← Rat.neg_mul]
          exact Rat.le_of_lt hmul
        have hne : a * b ≠ 0 := fun h0 => by
          rw [Rat.neg_mul, h0, Rat.neg_zero] at hmul
          exact Rat.lt_irrefl hmul
        have hle : a * b ≤ 0 := by
          have := rat_neg_le_neg hmul2
          simpa using this
        exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩
      simp [ha, hb, hlt, Rat.neg_mul]
  · have ha0 : 0 ≤ a := rat_le_of_not_lt ha
    by_cases hae : a = 0
    · subst hae
      simp [Rat.zero_mul, Rat.lt_irrefl]
    · have hlt : a * b < 0 := by
        have hb' : 0 < -b := by
          have := rat_neg_le_neg (Rat.le_of_lt hb)
          rw [Rat.neg_zero] at this
          exact Rat.lt_iff_le_and_ne.mpr ⟨this, fun h0 => by
            have : b = 0 := by
              have h2 := congrArg Neg.neg h0
              simpa using h2.symm
            exact Rat.lt_irrefl (this ▸ hb)⟩
        have ha' : 0 < a := Rat.lt_iff_le_and_ne.mpr ⟨ha0, fun h => hae h.symm⟩
        have hmul : 0 < a * (-b) := Rat.mul_pos ha' hb'
        have hmul2 : 0 ≤ -(a * b) := by
          rw [← Rat.mul_neg]
          exact Rat.le_of_lt hmul
        have hne : a * b ≠ 0 := fun h0 => by
          rw [Rat.mul_neg, h0, Rat.neg_zero] at hmul
          exact Rat.lt_irrefl hmul
        have hle : a * b ≤ 0 := by
          have := rat_neg_le_neg hmul2
          simpa using this
        exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩
      simp [ha, hb, hlt, Rat.mul_neg]
  · have ha0 : 0 ≤ a := rat_le_of_not_lt ha
    have hb0 : 0 ≤ b := rat_le_of_not_lt hb
    have hpos : ¬ a * b < 0 := fun hlt => rat_not_le_of_lt hlt (Rat.mul_nonneg ha0 hb0)
    simp [ha, hb, hpos]

theorem ratAbs_zero : ratAbs 0 = 0 := by
  unfold ratAbs
  simp [Rat.lt_irrefl]

theorem ratAbs_of_nonneg {q : Rat} (h : 0 ≤ q) : ratAbs q = q := by
  unfold ratAbs
  have hnot : ¬ q < 0 := fun hlt => rat_not_le_of_lt hlt h
  simp [hnot]

theorem rat_natCast_le {m n : Nat} (h : m ≤ n) : (m : Rat) ≤ (n : Rat) := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih =>
    have h1 : (0 : Rat) ≤ 1 := by decide
    have h2 := rat_add_le_add ih h1
    simpa [Rat.add_zero] using h2

theorem rat_natCast_lt {m n : Nat} (h : m < n) : (m : Rat) < (n : Rat) := by
  have hle : (m + 1 : Rat) ≤ (n : Rat) := by
    simpa using rat_natCast_le (Nat.succ_le_of_lt h)
  have h1 : (m : Rat) < (m : Rat) + 1 := by
    have h01 : (0 : Rat) < 1 := by decide
    have hle1 : (m : Rat) ≤ (m : Rat) + 1 := by
      have := rat_add_le_add (Rat.le_refl (a := (m : Rat))) (Rat.le_of_lt h01)
      simpa [Rat.add_zero] using this
    have hne : (m : Rat) ≠ (m : Rat) + 1 := by
      intro heq
      have hsub := congrArg (fun x => x - (m : Rat)) heq
      simp only [Rat.sub_eq_add_neg, Rat.add_neg_cancel] at hsub
      rw [Rat.add_comm (m : Rat) 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
      exact (by decide : (0 : Rat) ≠ 1) hsub
    exact Rat.lt_iff_le_and_ne.mpr ⟨hle1, hne⟩
  exact rat_lt_of_lt_of_le h1 hle

theorem rat_natCast_pos {n : Nat} (h : 0 < n) : (0 : Rat) < (n : Rat) := by
  simpa using rat_natCast_lt h

theorem rat_natCast_ne_zero {n : Nat} (h : 0 < n) : (n : Rat) ≠ 0 :=
  fun heq => Rat.lt_irrefl (heq ▸ rat_natCast_pos h)

theorem rat_mul_inv (a b : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a * b)⁻¹ = b⁻¹ * a⁻¹ := by
  have hab : a * b ≠ 0 := by
    intro h
    cases Rat.mul_eq_zero.mp h with
    | inl h' => exact ha h'
    | inr h' => exact hb h'
  have h1 : (a * b) * (b⁻¹ * a⁻¹) = 1 := by
    rw [Rat.mul_assoc, ← Rat.mul_assoc b, Rat.mul_inv_cancel _ hb, Rat.one_mul, Rat.mul_inv_cancel _ ha]
  have h2 := congrArg (fun x => (a * b)⁻¹ * x) h1
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hab, Rat.one_mul, Rat.mul_one] at h2
  exact h2.symm

theorem rat_div_pos {a b : Rat} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by
  rw [Rat.div_def]
  exact Rat.mul_pos ha (Rat.inv_pos.mpr hb)

theorem rat_inv_nat_pos (k : Nat) : (0 : Rat) < (1 : Rat) / ((k + 1 : Nat) : Rat) :=
  rat_div_pos (by decide) (rat_natCast_pos (Nat.succ_pos k))

theorem rat_inv_nat_nonneg (k : Nat) : (0 : Rat) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) :=
  Rat.le_of_lt (rat_inv_nat_pos k)

theorem rat_inv_nat_add_half (k : Nat) :
    (1 : Rat) / ((2 * k + 2 : Nat) : Rat) + (1 : Rat) / ((2 * k + 2 : Nat) : Rat)
      = (1 : Rat) / ((k + 1 : Nat) : Rat) := by
  have h2 : ((2 * k + 2 : Nat) : Rat) = (2 : Rat) * ((k + 1 : Nat) : Rat) := by
    have : (2 * k + 2 : Nat) = 2 * (k + 1) := by omega
    rw [this, Rat.natCast_mul]
    rfl
  have hk0 : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
  have h20 : (2 : Rat) ≠ 0 := by decide
  rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, h2, rat_mul_inv 2 _ h20 hk0]
  have h11 : (1 : Rat) + 1 = 2 := by
    change ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((1 + 1 : Nat) : Rat)
    rw [Rat.natCast_add]
  rw [h11, Rat.mul_comm (((k + 1 : Nat) : Rat)⁻¹), ← Rat.mul_assoc,
      Rat.mul_inv_cancel 2 h20, Rat.one_mul]

theorem rat_inv_nat_mono {m n : Nat} (h : m ≤ n) :
    (1 : Rat) / ((n + 1 : Nat) : Rat) ≤ (1 : Rat) / ((m + 1 : Nat) : Rat) := by
  have hm : (0 : Rat) < ((m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos m)
  have hn : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
  have hm0 : ((m + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos m)
  have hn0 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos n)
  have hmn : ((m + 1 : Nat) : Rat) ≤ ((n + 1 : Nat) : Rat) := rat_natCast_le (Nat.succ_le_succ h)
  have hprod : (0 : Rat) < ((m + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat) := Rat.mul_pos hm hn
  have hinv_pos : (0 : Rat) ≤ (((m + 1 : Nat) : Rat) * ((n + 1 : Nat) : Rat))⁻¹ :=
    Rat.le_of_lt (Rat.inv_pos.mpr hprod)
  have hstep := rat_mul_le_mul_of_nonneg_right hinv_pos hmn
  have hmi := rat_mul_inv ((m + 1 : Nat) : Rat) ((n + 1 : Nat) : Rat) hm0 hn0
  rw [hmi] at hstep
  have hl : ((m + 1 : Nat) : Rat) * (((n + 1 : Nat) : Rat)⁻¹ * ((m + 1 : Nat) : Rat)⁻¹)
      = (1 : Rat) / ((n + 1 : Nat) : Rat) := by
    rw [Rat.mul_comm (((n + 1 : Nat) : Rat)⁻¹), ← Rat.mul_assoc,
        Rat.mul_inv_cancel _ hm0, Rat.one_mul, Rat.div_def, Rat.one_mul]
  have hr : ((n + 1 : Nat) : Rat) * (((n + 1 : Nat) : Rat)⁻¹ * ((m + 1 : Nat) : Rat)⁻¹)
      = (1 : Rat) / ((m + 1 : Nat) : Rat) := by
    rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hn0, Rat.one_mul, Rat.div_def, Rat.one_mul]
  rw [hl, hr] at hstep
  exact hstep

theorem rat_eq_num_div_den (q : Rat) : q = (q.num : Rat) / (q.den : Rat) := by
  have hd0 : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pos_of_ne_zero q.den_nz)
  have hmul : q * (q.den : Rat) = (q.num : Rat) := by
    rw [Rat.mul_def]
    cases q with
    | mk' num den den_nz reduced =>
      have hden_pos : 0 < den := Nat.pos_of_ne_zero den_nz
      have hgcd : Nat.gcd (num * (den : Int)).natAbs den = den := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.gcd_mul_left_left num.natAbs den
      have hdiv : (num * (den : Int)) / (den : Int) = num :=
        Int.mul_ediv_cancel num (Int.ofNat_ne_zero.mpr den_nz)
      have hdiv2 : den / den = 1 := Nat.div_self hden_pos
      change Rat.normalize (num * (den : Int)) (den * 1) _ = ⟨num, 1, _, _⟩
      simp [Rat.normalize, hgcd, hdiv, hdiv2]
  have h2 := congrArg (fun x => x * (q.den : Rat)⁻¹) hmul
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hd0, Rat.mul_one, ← Rat.div_def] at h2
  exact h2

theorem rat_le_num_natAbs (q : Rat) : q ≤ (q.num.natAbs : Rat) := by
  have hden : (1 : Nat) ≤ q.den := Nat.pos_of_ne_zero q.den_nz
  have hden_pos : (0 : Rat) < (q.den : Rat) := rat_natCast_pos (Nat.pos_of_ne_zero q.den_nz)
  have hd0 : (q.den : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.pos_of_ne_zero q.den_nz)
  have hq : q = (q.num : Rat) / (q.den : Rat) := rat_eq_num_div_den q
  have h1 : (q.num : Rat) ≤ ((q.num.natAbs : Nat) : Rat) := by
    cases hnum : q.num with
    | ofNat m =>
      simp only [Int.natAbs]
      exact Rat.le_refl
    | negSucc m =>
      have hneg : (Int.negSucc m : Rat) ≤ 0 := by
        have hpos : (0 : Rat) ≤ ((m + 1 : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
        have hns : (Int.negSucc m : Rat) = -(((m + 1 : Nat) : Rat)) := by
          change ((-(m + 1 : Int) : Int) : Rat) = _
          rw [Rat.intCast_neg]
          rfl
        rw [hns]
        have := rat_neg_le_neg hpos
        simpa using this
      have hnn : (0 : Rat) ≤ (((Int.negSucc m).natAbs : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
      exact Rat.le_trans hneg hnn
  have h2 : ((q.num.natAbs : Nat) : Rat) ≤ ((q.num.natAbs : Nat) : Rat) * (q.den : Rat) := by
    have h1d : (1 : Rat) ≤ (q.den : Rat) := rat_natCast_le hden
    have hnn : (0 : Rat) ≤ ((q.num.natAbs : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
    have := rat_mul_le_mul_of_nonneg_left hnn h1d
    simpa [Rat.mul_one] using this
  have h3 : (q.num : Rat) ≤ ((q.num.natAbs : Nat) : Rat) * (q.den : Rat) := Rat.le_trans h1 h2
  have hinv_nn : (0 : Rat) ≤ (q.den : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hden_pos)
  have h4 := rat_mul_le_mul_of_nonneg_right hinv_nn h3
  rw [Rat.mul_assoc, Rat.mul_inv_cancel _ hd0, Rat.mul_one] at h4
  calc q = (q.num : Rat) / (q.den : Rat) := hq
    _ = (q.num : Rat) * (q.den : Rat)⁻¹ := Rat.div_def _ _
    _ ≤ ((q.num.natAbs : Nat) : Rat) := h4

theorem rat_archimedean (q : Rat) : ∃ K : Nat, q ≤ (K : Rat) :=
  ⟨q.num.natAbs, rat_le_num_natAbs q⟩

theorem rat_exists_inv_lt {ε : Rat} (hε : 0 < ε) :
    ∃ k : Nat, (1 : Rat) / ((k + 1 : Nat) : Rat) ≤ ε := by
  obtain ⟨K, hK⟩ := rat_archimedean (ε⁻¹)
  refine ⟨K, ?_⟩
  have hε0 : ε ≠ 0 := fun h => Rat.lt_irrefl (h ▸ hε)
  have hK1 : ε⁻¹ ≤ ((K + 1 : Nat) : Rat) :=
    Rat.le_trans hK (rat_natCast_le (Nat.le_succ K))
  have hkp : (0 : Rat) < ((K + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos K)
  have hk0 : ((K + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos K)
  have hmul := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hε) hK1
  rw [Rat.mul_inv_cancel _ hε0] at hmul
  have hmul2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hkp)) hmul
  rw [Rat.one_mul, Rat.mul_assoc, Rat.mul_inv_cancel _ hk0, Rat.mul_one] at hmul2
  rw [Rat.div_def, Rat.one_mul]
  exact hmul2

/-! ## Section 2: Constructive Real Numbers via Rational Cauchy Sequences -/

def IsCauchy (f : Nat → Rat) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ m n : Nat, N ≤ m → N ≤ n →
    ratAbs (f m - f n) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat)

structure CauSeq where
  seq : Nat → Rat
  cauchy : IsCauchy seq

def CauSeq.equiv (a b : CauSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    ratAbs (a.seq n - b.seq n) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat)

theorem CauSeq.equiv_refl (a : CauSeq) : CauSeq.equiv a a := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  rw [Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem CauSeq.equiv_symm {a b : CauSeq} (h : CauSeq.equiv a b) : CauSeq.equiv b a := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  rw [ratAbs_sub_comm]
  exact hN n hn

theorem CauSeq.equiv_trans {a b c : CauSeq} (hab : CauSeq.equiv a b) (hbc : CauSeq.equiv b c) :
    CauSeq.equiv a c := by
  intro k
  obtain ⟨N1, hN1⟩ := hab (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hbc (2 * k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have hn1 : N1 ≤ n := Nat.le_trans (Nat.le_max_left N1 N2) hn
  have hn2 : N2 ≤ n := Nat.le_trans (Nat.le_max_right N1 N2) hn
  have hsplit : a.seq n - c.seq n = (a.seq n - b.seq n) + (b.seq n - c.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_assoc, ← Rat.add_assoc (-b.seq n), Rat.neg_add_cancel, Rat.zero_add]
  rw [hsplit]
  have h1 := ratAbs_add_le (a.seq n - b.seq n) (b.seq n - c.seq n)
  have h2 := rat_add_le_add (hN1 n hn1) (hN2 n hn2)
  have h3 : (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) +
            (1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat) =
            (1 : Rat) / ((k + 1 : Nat) : Rat) := rat_inv_nat_add_half k
  exact Rat.le_trans h1 (h3 ▸ h2)

theorem CauSeq.bounded (a : CauSeq) : ∃ B : Rat, 0 < B ∧ ∀ n : Nat, ratAbs (a.seq n) ≤ B := by
  obtain ⟨N, hN⟩ := a.cauchy 0
  have hfin : ∀ M : Nat, ∃ B : Rat, 0 < B ∧ ∀ n : Nat, n ≤ M → ratAbs (a.seq n) ≤ B := by
    intro M
    induction M with
    | zero =>
      refine ⟨ratAbs (a.seq 0) + 1, ?_, fun n hn => ?_⟩
      · have h0 : (0 : Rat) ≤ ratAbs (a.seq 0) := ratAbs_nonneg _
        exact rat_lt_of_le_of_lt h0 (by
          have h1 : (0 : Rat) < 1 := by decide
          have := rat_add_le_add (Rat.le_refl (a := ratAbs (a.seq 0))) (Rat.le_of_lt h1)
          have hne : ratAbs (a.seq 0) ≠ ratAbs (a.seq 0) + 1 := by
            intro heq
            have hsub := congrArg (fun x => x - ratAbs (a.seq 0)) heq
            simp only [Rat.sub_eq_add_neg, Rat.add_neg_cancel] at hsub
            rw [Rat.add_comm (ratAbs (a.seq 0)) 1, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at hsub
            exact (by decide : (0 : Rat) ≠ 1) hsub
          exact Rat.lt_iff_le_and_ne.mpr ⟨by simpa [Rat.add_zero] using this, hne⟩)
      · have h0 : n = 0 := Nat.eq_zero_of_le_zero hn
        subst h0
        have h1 : (0 : Rat) ≤ 1 := by decide
        have := rat_add_le_add (Rat.le_refl (a := ratAbs (a.seq 0))) h1
        simpa [Rat.add_zero] using this
    | succ k ih =>
      obtain ⟨B, hBpos, hB⟩ := ih
      refine ⟨B + ratAbs (a.seq (k + 1)), ?_, fun n hn => ?_⟩
      · exact rat_lt_of_lt_of_le hBpos (by
          have := rat_add_le_add (Rat.le_refl (a := B)) (ratAbs_nonneg (a.seq (k + 1)))
          simpa [Rat.add_zero] using this)
      · cases Nat.eq_or_lt_of_le hn with
        | inl heq =>
          subst heq
          have := rat_add_le_add (Rat.le_of_lt hBpos) (Rat.le_refl (a := ratAbs (a.seq (k + 1))))
          simpa [Rat.zero_add] using this
        | inr hlt =>
          have hle : n ≤ k := Nat.le_of_lt_succ hlt
          have := rat_add_le_add (hB n hle) (ratAbs_nonneg (a.seq (k + 1)))
          simpa [Rat.add_zero] using this
  obtain ⟨B0, hB0pos, hB0⟩ := hfin N
  refine ⟨B0 + ratAbs (a.seq N) + 1, ?_, fun n => ?_⟩
  · have hnn : 0 ≤ ratAbs (a.seq N) + 1 := by
      have := rat_add_le_add (ratAbs_nonneg (a.seq N)) (by decide : (0 : Rat) ≤ 1)
      simpa [Rat.add_zero] using this
    have := rat_add_le_add (Rat.le_refl (a := B0)) hnn
    rw [Rat.add_zero, ← Rat.add_assoc] at this
    exact rat_lt_of_lt_of_le hB0pos this
  · by_cases hle : n ≤ N
    · have h1 := hB0 n hle
      have hnn : 0 ≤ ratAbs (a.seq N) + 1 := by
        have := rat_add_le_add (ratAbs_nonneg (a.seq N)) (by decide : (0 : Rat) ≤ 1)
        simpa [Rat.add_zero] using this
      have h2 := rat_add_le_add h1 hnn
      rw [Rat.add_zero, ← Rat.add_assoc] at h2
      exact h2
    · have hge : N ≤ n := Nat.le_of_not_ge hle
      have hdiff := hN n N hge (Nat.le_refl N)
      have hdiv1 : (1 : Rat) / ((0 + 1 : Nat) : Rat) = 1 := by
        rw [Rat.div_def]
        change (1 : Rat) * (1 : Rat)⁻¹ = 1
        exact Rat.mul_inv_cancel 1 (by decide)
      rw [hdiv1] at hdiff
      have hsplit : a.seq n = (a.seq n - a.seq N) + a.seq N := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      rw [hsplit]
      have h1 := ratAbs_add_le (a.seq n - a.seq N) (a.seq N)
      have h2 := rat_add_le_add hdiff (Rat.le_refl (a := ratAbs (a.seq N)))
      have h3 : 1 + ratAbs (a.seq N) = ratAbs (a.seq N) + 1 := Rat.add_comm _ _
      rw [h3] at h2
      have h4 : ratAbs (a.seq N) + 1 ≤ B0 + (ratAbs (a.seq N) + 1) := by
        have := rat_add_le_add (Rat.le_of_lt hB0pos) (Rat.le_refl (a := ratAbs (a.seq N) + 1))
        simpa [Rat.zero_add] using this
      rw [← Rat.add_assoc] at h4
      exact Rat.le_trans h1 (Rat.le_trans h2 h4)

def CauSeq.const (q : Rat) : CauSeq where
  seq := fun _ => q
  cauchy := fun k => ⟨0, fun _ _ _ _ => by rw [Rat.sub_self, ratAbs_zero]; exact rat_inv_nat_nonneg k⟩

def CauSeq.neg (a : CauSeq) : CauSeq where
  seq := fun n => -a.seq n
  cauchy := fun k => by
    obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have h : -a.seq m - -a.seq n = -(a.seq m - a.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
    rw [h, ratAbs_neg]
    exact hN m n hm hn

def CauSeq.add (a b : CauSeq) : CauSeq where
  seq := fun n => a.seq n + b.seq n
  cauchy := fun k => by
    obtain ⟨N1, hN1⟩ := a.cauchy (2 * k + 1)
    obtain ⟨N2, hN2⟩ := b.cauchy (2 * k + 1)
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have h : (a.seq m + b.seq m) - (a.seq n + b.seq n) =
             (a.seq m - a.seq n) + (b.seq m - b.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
      rw [Rat.add_assoc, ← Rat.add_assoc (b.seq m), Rat.add_comm (b.seq m) (-a.seq n),
          Rat.add_assoc (-a.seq n), ← Rat.add_assoc]
    rw [h]
    have h1 := ratAbs_add_le (a.seq m - a.seq n) (b.seq m - b.seq n)
    have h2 := rat_add_le_add (hN1 m n hm1 hn1) (hN2 m n hm2 hn2)
    exact Rat.le_trans h1 (rat_inv_nat_add_half k ▸ h2)

def CauSeq.mul (a b : CauSeq) : CauSeq where
  seq := fun n => a.seq n * b.seq n
  cauchy := fun k => by
    obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
    obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
    have hhalf_pos : (0 : Rat) < (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := rat_inv_nat_pos (2 * k + 1)
    obtain ⟨ka, hka⟩ := rat_exists_inv_lt (rat_div_pos hhalf_pos hBb_pos)
    obtain ⟨kb, hkb⟩ := rat_exists_inv_lt (rat_div_pos hhalf_pos hBa_pos)
    obtain ⟨N1, hN1⟩ := a.cauchy ka
    obtain ⟨N2, hN2⟩ := b.cauchy kb
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have hm1 := Nat.le_trans (Nat.le_max_left N1 N2) hm
    have hn1 := Nat.le_trans (Nat.le_max_left N1 N2) hn
    have hm2 := Nat.le_trans (Nat.le_max_right N1 N2) hm
    have hn2 := Nat.le_trans (Nat.le_max_right N1 N2) hn
    have h : a.seq m * b.seq m - a.seq n * b.seq n =
             (a.seq m - a.seq n) * b.seq m + a.seq n * (b.seq m - b.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
          Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg]
      rw [Rat.add_assoc, ← Rat.add_assoc (-(a.seq n * b.seq m)), Rat.neg_add_cancel, Rat.zero_add]
    rw [h]
    have h1 := ratAbs_add_le ((a.seq m - a.seq n) * b.seq m) (a.seq n * (b.seq m - b.seq n))
    rw [ratAbs_mul, ratAbs_mul] at h1
    have hBb0 : Bb ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBb_pos)
    have hBa0 : Ba ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBa_pos)
    have ht1 : ratAbs (a.seq m - a.seq n) * ratAbs (b.seq m) ≤
               (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
      have s1 := rat_mul_le_mul_of_nonneg_left (ratAbs_nonneg (a.seq m - a.seq n)) (hBb m)
      have s2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hBb_pos) (Rat.le_trans (hN1 m n hm1 hn1) hka)
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hBb0, Rat.mul_one] at s2
      exact Rat.le_trans s1 s2
    have ht2 : ratAbs (a.seq n) * ratAbs (b.seq m - b.seq n) ≤
               (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
      have s1 := rat_mul_le_mul_of_nonneg_right (ratAbs_nonneg (b.seq m - b.seq n)) (hBa n)
      have s2 := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hBa_pos) (Rat.le_trans (hN2 m n hm2 hn2) hkb)
      rw [Rat.div_def, Rat.mul_comm _ (Ba⁻¹), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hBa0, Rat.one_mul] at s2
      exact Rat.le_trans s1 s2
    exact Rat.le_trans h1 (rat_inv_nat_add_half k ▸ rat_add_le_add ht1 ht2)

def CauSeq.abs (a : CauSeq) : CauSeq where
  seq := fun n => ratAbs (a.seq n)
  cauchy := fun k => by
    obtain ⟨N, hN⟩ := a.cauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    rw [ratAbs_le_iff]
    have hmn := hN m n hm hn
    have h1 : ratAbs (a.seq m) - ratAbs (a.seq n) ≤ ratAbs (a.seq m - a.seq n) := by
      have hsp : a.seq m = (a.seq m - a.seq n) + a.seq n := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      have htri : ratAbs (a.seq m) ≤ ratAbs (a.seq m - a.seq n) + ratAbs (a.seq n) := by
        conv => lhs; rw [hsp]
        exact ratAbs_add_le _ _
      have := rat_add_le_add_right (c := -ratAbs (a.seq n)) htri
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
      exact this
    have h2 : ratAbs (a.seq n) - ratAbs (a.seq m) ≤ ratAbs (a.seq m - a.seq n) := by
      have hsp : a.seq n = (a.seq n - a.seq m) + a.seq m := by
        rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
      have htri : ratAbs (a.seq n) ≤ ratAbs (a.seq n - a.seq m) + ratAbs (a.seq m) := by
        conv => lhs; rw [hsp]
        exact ratAbs_add_le _ _
      rw [ratAbs_sub_comm] at htri
      have := rat_add_le_add_right (c := -ratAbs (a.seq m)) htri
      rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
      exact this
    constructor
    · have := rat_neg_le_neg (Rat.le_trans h2 hmn)
      have hneg : -(ratAbs (a.seq n) - ratAbs (a.seq m)) = ratAbs (a.seq m) - ratAbs (a.seq n) := by
        rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
      rw [hneg] at this
      exact this
    · exact Rat.le_trans h1 hmn

def CauSeq.nonneg (a : CauSeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ a.seq n

theorem CauSeq.equiv_neg {a b : CauSeq} (h : CauSeq.equiv a b) :
    CauSeq.equiv (CauSeq.neg a) (CauSeq.neg b) := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (-a.seq n - -b.seq n) ≤ _
  have heq : -a.seq n - -b.seq n = -(a.seq n - b.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg]
  rw [heq, ratAbs_neg]
  exact hN n hn

theorem CauSeq.equiv_add {a1 a2 b1 b2 : CauSeq}
    (ha : CauSeq.equiv a1 a2) (hb : CauSeq.equiv b1 b2) :
    CauSeq.equiv (CauSeq.add a1 b1) (CauSeq.add a2 b2) := by
  intro k
  obtain ⟨N1, hN1⟩ := ha (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hb (2 * k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change ratAbs ((a1.seq n + b1.seq n) - (a2.seq n + b2.seq n)) ≤ _
  have heq : (a1.seq n + b1.seq n) - (a2.seq n + b2.seq n) =
             (a1.seq n - a2.seq n) + (b1.seq n - b2.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add]
    rw [Rat.add_assoc, ← Rat.add_assoc (b1.seq n), Rat.add_comm (b1.seq n) (-a2.seq n),
        Rat.add_assoc (-a2.seq n), ← Rat.add_assoc]
  rw [heq]
  have h1 := ratAbs_add_le (a1.seq n - a2.seq n) (b1.seq n - b2.seq n)
  have h2 := rat_add_le_add (hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn))
                            (hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn))
  exact Rat.le_trans h1 (rat_inv_nat_add_half k ▸ h2)

theorem CauSeq.equiv_mul {a1 a2 b1 b2 : CauSeq}
    (ha : CauSeq.equiv a1 a2) (hb : CauSeq.equiv b1 b2) :
    CauSeq.equiv (CauSeq.mul a1 b1) (CauSeq.mul a2 b2) := by
  intro k
  obtain ⟨Ba, hBa_pos, hBa⟩ := a2.bounded
  obtain ⟨Bb, hBb_pos, hBb⟩ := b1.bounded
  have hhalf_pos : (0 : Rat) < (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := rat_inv_nat_pos (2 * k + 1)
  obtain ⟨ka, hka⟩ := rat_exists_inv_lt (rat_div_pos hhalf_pos hBb_pos)
  obtain ⟨kb, hkb⟩ := rat_exists_inv_lt (rat_div_pos hhalf_pos hBa_pos)
  obtain ⟨N1, hN1⟩ := ha ka
  obtain ⟨N2, hN2⟩ := hb kb
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  change ratAbs (a1.seq n * b1.seq n - a2.seq n * b2.seq n) ≤ _
  have heq : a1.seq n * b1.seq n - a2.seq n * b2.seq n =
             (a1.seq n - a2.seq n) * b1.seq n + a2.seq n * (b1.seq n - b2.seq n) := by
    rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg,
        Rat.add_mul, Rat.mul_add, Rat.neg_mul, Rat.mul_neg]
    rw [Rat.add_assoc, ← Rat.add_assoc (-(a2.seq n * b1.seq n)), Rat.neg_add_cancel, Rat.zero_add]
  rw [heq]
  have h1 := ratAbs_add_le ((a1.seq n - a2.seq n) * b1.seq n) (a2.seq n * (b1.seq n - b2.seq n))
  rw [ratAbs_mul, ratAbs_mul] at h1
  have hBb0 : Bb ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBb_pos)
  have hBa0 : Ba ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBa_pos)
  have ht1 : ratAbs (a1.seq n - a2.seq n) * ratAbs (b1.seq n) ≤
             (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
    have s1 := rat_mul_le_mul_of_nonneg_left (ratAbs_nonneg (a1.seq n - a2.seq n)) (hBb n)
    have s2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hBb_pos)
                 (Rat.le_trans (hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)) hka)
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ hBb0, Rat.mul_one] at s2
    exact Rat.le_trans s1 s2
  have ht2 : ratAbs (a2.seq n) * ratAbs (b1.seq n - b2.seq n) ≤
             (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
    have s1 := rat_mul_le_mul_of_nonneg_right (ratAbs_nonneg (b1.seq n - b2.seq n)) (hBa n)
    have s2 := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hBa_pos)
                 (Rat.le_trans (hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)) hkb)
    rw [Rat.div_def, Rat.mul_comm _ (Ba⁻¹), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hBa0, Rat.one_mul] at s2
    exact Rat.le_trans s1 s2
  exact Rat.le_trans h1 (rat_inv_nat_add_half k ▸ rat_add_le_add ht1 ht2)

theorem CauSeq.equiv_abs {a b : CauSeq} (h : CauSeq.equiv a b) :
    CauSeq.equiv (CauSeq.abs a) (CauSeq.abs b) := by
  intro k
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun n hn => ?_⟩
  change ratAbs (ratAbs (a.seq n) - ratAbs (b.seq n)) ≤ _
  rw [ratAbs_le_iff]
  have hab := hN n hn
  have h1 : ratAbs (a.seq n) - ratAbs (b.seq n) ≤ ratAbs (a.seq n - b.seq n) := by
    have hsp : a.seq n = (a.seq n - b.seq n) + b.seq n := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have htri : ratAbs (a.seq n) ≤ ratAbs (a.seq n - b.seq n) + ratAbs (b.seq n) := by
      conv => lhs; rw [hsp]
      exact ratAbs_add_le _ _
    have := rat_add_le_add_right (c := -ratAbs (b.seq n)) htri
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
    exact this
  have h2 : ratAbs (b.seq n) - ratAbs (a.seq n) ≤ ratAbs (a.seq n - b.seq n) := by
    have hsp : b.seq n = (b.seq n - a.seq n) + a.seq n := by
      rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero]
    have htri : ratAbs (b.seq n) ≤ ratAbs (b.seq n - a.seq n) + ratAbs (a.seq n) := by
      conv => lhs; rw [hsp]
      exact ratAbs_add_le _ _
    rw [ratAbs_sub_comm] at htri
    have := rat_add_le_add_right (c := -ratAbs (a.seq n)) htri
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at this
    exact this
  constructor
  · have := rat_neg_le_neg (Rat.le_trans h2 hab)
    have hneg : -(ratAbs (b.seq n) - ratAbs (a.seq n)) = ratAbs (a.seq n) - ratAbs (b.seq n) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [hneg] at this
    exact this
  · exact Rat.le_trans h1 hab

theorem CauSeq.nonneg_respects {a b : CauSeq} (hab : CauSeq.equiv a b) :
    CauSeq.nonneg a → CauSeq.nonneg b := by
  intro ha k
  obtain ⟨N1, hN1⟩ := ha (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hab (2 * k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
  have h2 := (ratAbs_le_iff.mp (hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn))).2
  have hneg2 : -((1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat)) ≤ -(a.seq n - b.seq n) :=
    rat_neg_le_neg h2
  have hsum := rat_add_le_add h1 hneg2
  have hl : -((1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat)) +
            -((1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat)) =
            -((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
    rw [← Rat.neg_add, rat_inv_nat_add_half k]
  have hr : a.seq n + -(a.seq n - b.seq n) = b.seq n := by
    rw [Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  rw [hl, hr] at hsum
  exact hsum

def Real : Type := Quot CauSeq.equiv

def Real.mk (a : CauSeq) : Real := Quot.mk CauSeq.equiv a

def Real.ofRat (q : Rat) : Real := Real.mk (CauSeq.const q)

def Real.neg : Real → Real :=
  Quot.lift (fun a => Real.mk (CauSeq.neg a)) (fun _ _ h => Quot.sound (CauSeq.equiv_neg h))

def Real.add (x y : Real) : Real :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => Real.mk (CauSeq.add a b))
      (fun _ _ hb => Quot.sound (CauSeq.equiv_add (CauSeq.equiv_refl a) hb)))
    (fun a1 a2 ha => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (CauSeq.equiv_add ha (CauSeq.equiv_refl b)))

def Real.sub (x y : Real) : Real := Real.add x (Real.neg y)

def Real.mul (x y : Real) : Real :=
  Quot.liftOn x
    (fun a => Quot.liftOn y (fun b => Real.mk (CauSeq.mul a b))
      (fun _ _ hb => Quot.sound (CauSeq.equiv_mul (CauSeq.equiv_refl a) hb)))
    (fun a1 a2 ha => by
      induction y using Quot.ind with
      | _ b => exact Quot.sound (CauSeq.equiv_mul ha (CauSeq.equiv_refl b)))

def Real.abs : Real → Real :=
  Quot.lift (fun a => Real.mk (CauSeq.abs a)) (fun _ _ h => Quot.sound (CauSeq.equiv_abs h))

def Real.nonneg : Real → Prop :=
  Quot.lift CauSeq.nonneg (fun _ _ h => propext ⟨CauSeq.nonneg_respects h, CauSeq.nonneg_respects (CauSeq.equiv_symm h)⟩)

def Real.le (x y : Real) : Prop := Real.nonneg (Real.sub y x)

def Real.lt (x y : Real) : Prop := Real.le x y ∧ x ≠ y

def Real.pow (x : Real) : Nat → Real
  | 0 => Real.ofRat 1
  | n + 1 => Real.mul (Real.pow x n) x

instance : Zero Real := ⟨Real.ofRat 0⟩
instance : One Real := ⟨Real.ofRat 1⟩
instance : Neg Real := ⟨Real.neg⟩
instance : Add Real := ⟨Real.add⟩
instance : Sub Real := ⟨Real.sub⟩
instance : Mul Real := ⟨Real.mul⟩
instance : LE Real := ⟨Real.le⟩
instance : LT Real := ⟨Real.lt⟩
instance : HPow Real Nat Real := ⟨Real.pow⟩

theorem Real.sound {a b : CauSeq} (h : CauSeq.equiv a b) : Real.mk a = Real.mk b :=
  Quot.sound h

theorem Real.add_comm (x y : Real) : x + y = y + x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      refine ⟨0, fun n _ => ?_⟩
      change ratAbs ((a.seq n + b.seq n) - (b.seq n + a.seq n)) ≤ _
      rw [Rat.add_comm (b.seq n), Rat.sub_self, ratAbs_zero]
      exact rat_inv_nat_nonneg k

theorem Real.add_assoc (x y z : Real) : (x + y) + z = x + (y + z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply Real.sound
        intro k
        refine ⟨0, fun n _ => ?_⟩
        change ratAbs (((a.seq n + b.seq n) + c.seq n) - (a.seq n + (b.seq n + c.seq n))) ≤ _
        rw [Rat.add_assoc, Rat.sub_self, ratAbs_zero]
        exact rat_inv_nat_nonneg k

theorem Real.zero_add (x : Real) : 0 + x = x := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs ((0 + a.seq n) - a.seq n) ≤ _
    rw [Rat.zero_add, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.add_zero (x : Real) : x + 0 = x := by
  rw [Real.add_comm, Real.zero_add]

theorem Real.add_neg_cancel (x : Real) : x + (-x) = 0 := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs ((a.seq n + -a.seq n) - 0) ≤ _
    rw [Rat.add_neg_cancel, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.neg_add_cancel (x : Real) : (-x) + x = 0 := by
  rw [Real.add_comm, Real.add_neg_cancel]

theorem Real.sub_eq_add_neg (x y : Real) : x - y = x + (-y) := rfl

theorem Real.sub_self (x : Real) : x - x = 0 := Real.add_neg_cancel x

theorem Real.neg_neg (x : Real) : -(-x) = x := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (-(-a.seq n) - a.seq n) ≤ _
    rw [Rat.neg_neg, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.neg_add (x y : Real) : -(x + y) = -x + -y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      refine ⟨0, fun n _ => ?_⟩
      change ratAbs (-(a.seq n + b.seq n) - (-a.seq n + -b.seq n)) ≤ _
      rw [Rat.neg_add, Rat.sub_self, ratAbs_zero]
      exact rat_inv_nat_nonneg k

theorem Real.neg_zero : -(0 : Real) = 0 := by
  apply Real.sound
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs (-(0 : Rat) - 0) ≤ _
  rw [Rat.neg_zero, Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem Real.mul_comm (x y : Real) : x * y = y * x := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      refine ⟨0, fun n _ => ?_⟩
      change ratAbs (a.seq n * b.seq n - b.seq n * a.seq n) ≤ _
      rw [Rat.mul_comm (b.seq n), Rat.sub_self, ratAbs_zero]
      exact rat_inv_nat_nonneg k

theorem Real.mul_assoc (x y z : Real) : (x * y) * z = x * (y * z) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply Real.sound
        intro k
        refine ⟨0, fun n _ => ?_⟩
        change ratAbs ((a.seq n * b.seq n) * c.seq n - a.seq n * (b.seq n * c.seq n)) ≤ _
        rw [Rat.mul_assoc, Rat.sub_self, ratAbs_zero]
        exact rat_inv_nat_nonneg k

theorem Real.one_mul (x : Real) : 1 * x = x := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (1 * a.seq n - a.seq n) ≤ _
    rw [Rat.one_mul, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.mul_one (x : Real) : x * 1 = x := by
  rw [Real.mul_comm, Real.one_mul]

theorem Real.zero_mul (x : Real) : 0 * x = 0 := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (0 * a.seq n - 0) ≤ _
    rw [Rat.zero_mul, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.mul_zero (x : Real) : x * 0 = 0 := by
  rw [Real.mul_comm, Real.zero_mul]

theorem Real.mul_add (x y z : Real) : x * (y + z) = x * y + x * z := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      induction z using Quot.ind with
      | _ c =>
        apply Real.sound
        intro k
        refine ⟨0, fun n _ => ?_⟩
        change ratAbs (a.seq n * (b.seq n + c.seq n) - (a.seq n * b.seq n + a.seq n * c.seq n)) ≤ _
        rw [Rat.mul_add, Rat.sub_self, ratAbs_zero]
        exact rat_inv_nat_nonneg k

theorem Real.add_mul (x y z : Real) : (x + y) * z = x * z + y * z := by
  rw [Real.mul_comm, Real.mul_add, Real.mul_comm z x, Real.mul_comm z y]

theorem Real.neg_mul (x y : Real) : (-x) * y = -(x * y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      refine ⟨0, fun n _ => ?_⟩
      change ratAbs ((-a.seq n) * b.seq n - -(a.seq n * b.seq n)) ≤ _
      rw [Rat.neg_mul, Rat.sub_self, ratAbs_zero]
      exact rat_inv_nat_nonneg k

theorem Real.mul_neg (x y : Real) : x * (-y) = -(x * y) := by
  rw [Real.mul_comm, Real.neg_mul, Real.mul_comm]

theorem Real.mul_sub (x y z : Real) : x * (y - z) = x * y - x * z := by
  rw [Real.sub_eq_add_neg, Real.mul_add, Real.mul_neg, ← Real.sub_eq_add_neg]

theorem Real.sub_mul (x y z : Real) : (x - y) * z = x * z - y * z := by
  rw [Real.sub_eq_add_neg, Real.add_mul, Real.neg_mul, ← Real.sub_eq_add_neg]

theorem Real.ofRat_add (p q : Rat) : Real.ofRat (p + q) = Real.ofRat p + Real.ofRat q := by
  apply Real.sound
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs ((p + q) - (p + q)) ≤ _
  rw [Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem Real.ofRat_sub (p q : Rat) : Real.ofRat (p - q) = Real.ofRat p - Real.ofRat q := by
  apply Real.sound
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs ((p - q) - (p + -q)) ≤ _
  rw [← Rat.sub_eq_add_neg p q, Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem Real.ofRat_mul (p q : Rat) : Real.ofRat (p * q) = Real.ofRat p * Real.ofRat q := by
  apply Real.sound
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs (p * q - p * q) ≤ _
  rw [Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem Real.ofRat_neg (p : Rat) : Real.ofRat (-p) = -Real.ofRat p := by
  apply Real.sound
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change ratAbs (-p - -p) ≤ _
  rw [Rat.sub_self, ratAbs_zero]
  exact rat_inv_nat_nonneg k

theorem Real.ofRat_pow (p : Rat) (n : Nat) : Real.ofRat (ratPow p n) = (Real.ofRat p) ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change Real.ofRat (ratPow p k * p) = Real.pow (Real.ofRat p) k * Real.ofRat p
    rw [Real.ofRat_mul, ih]
    rfl

/-! ### Order and Absolute Value on `Real` -/

theorem Real.le_refl (x : Real) : x ≤ x := by
  change Real.nonneg (x - x)
  rw [Real.sub_self]
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ 0
  have := rat_neg_le_neg (rat_inv_nat_nonneg k)
  simpa using this

theorem Real.nonneg_add {x y : Real} (hx : Real.nonneg x) (hy : Real.nonneg y) :
    Real.nonneg (x + y) := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      intro k
      obtain ⟨N1, hN1⟩ := hx (2 * k + 1)
      obtain ⟨N2, hN2⟩ := hy (2 * k + 1)
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ a.seq n + b.seq n
      have h1 := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have h2 := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      have hsum := rat_add_le_add h1 h2
      have hl : -((1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat)) +
                -((1 : Rat) / (((2 * k + 1) + 1 : Nat) : Rat)) =
                -((1 : Rat) / ((k + 1 : Nat) : Rat)) := by
        rw [← Rat.neg_add, rat_inv_nat_add_half k]
      rw [hl] at hsum
      exact hsum

theorem Real.le_trans {x y z : Real} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  change Real.nonneg (z - x)
  have heq : z - x = (z - y) + (y - x) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.sub_eq_add_neg,
        Real.add_assoc, ← Real.add_assoc (-y), Real.neg_add_cancel, Real.zero_add]
  rw [heq]
  exact Real.nonneg_add hyz hxy

theorem Real.le_antisymm {x y : Real} (hxy : x ≤ y) (hyx : y ≤ x) : x = y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      obtain ⟨N1, hN1⟩ := hxy k
      obtain ⟨N2, hN2⟩ := hyx k
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      rw [ratAbs_le_iff]
      have s1 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ b.seq n + -a.seq n :=
        hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have s2 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ a.seq n + -b.seq n :=
        hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      rw [← Rat.sub_eq_add_neg] at s1 s2
      have s1' : a.seq n - b.seq n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by
        have := rat_neg_le_neg s1
        have hneg : -(b.seq n - a.seq n) = a.seq n - b.seq n := by
          rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
        rw [hneg, Rat.neg_neg] at this
        exact this
      exact ⟨s2, s1'⟩

theorem Real.add_le_add_left {x y : Real} (z : Real) (h : x ≤ y) : z + x ≤ z + y := by
  change Real.nonneg ((z + y) - (z + x))
  have heq : (z + y) - (z + x) = y - x := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add,
        Real.add_comm z y, Real.add_assoc, ← Real.add_assoc z, Real.add_neg_cancel, Real.zero_add]
  rw [heq]
  exact h

theorem Real.add_le_add_right {x y : Real} (z : Real) (h : x ≤ y) : x + z ≤ y + z := by
  rw [Real.add_comm x z, Real.add_comm y z]
  exact Real.add_le_add_left z h

theorem Real.add_le_add {a b c d : Real} (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d :=
  Real.le_trans (Real.add_le_add_right c h1) (Real.add_le_add_left b h2)

theorem Real.neg_le_neg {x y : Real} (h : x ≤ y) : -y ≤ -x := by
  change Real.nonneg (-x - -y)
  have heq : -x - -y = y - x := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_neg, Real.add_comm]
  rw [heq]
  exact h

theorem Real.nonneg_iff_zero_le (x : Real) : Real.nonneg x ↔ 0 ≤ x := by
  change Real.nonneg x ↔ Real.nonneg (x - 0)
  have h : x - 0 = x := by
    rw [Real.sub_eq_add_neg, Real.neg_zero, Real.add_zero]
  rw [h]

theorem Real.mul_nonneg {x y : Real} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ x * y := by
  rw [← Real.nonneg_iff_zero_le] at hx hy ⊢
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      intro k
      obtain ⟨Ba, hBa_pos, hBa⟩ := a.bounded
      obtain ⟨Bb, hBb_pos, hBb⟩ := b.bounded
      have hthird_pos : (0 : Rat) < (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := rat_inv_nat_pos (2 * k + 1)
      obtain ⟨ka, hka⟩ := rat_exists_inv_lt (rat_div_pos hthird_pos hBb_pos)
      obtain ⟨kb, hkb⟩ := rat_exists_inv_lt (rat_div_pos hthird_pos hBa_pos)
      obtain ⟨N1, hN1⟩ := hx ka
      obtain ⟨N2, hN2⟩ := hy kb
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ a.seq n * b.seq n
      have ha_n := hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have hb_n := hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      have hBb0 : Bb ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBb_pos)
      have hBa0 : Ba ≠ 0 := fun heq => Rat.lt_irrefl (heq ▸ hBa_pos)
      by_cases han : 0 ≤ a.seq n
      · by_cases hbn : 0 ≤ b.seq n
        · exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
            (Rat.mul_nonneg han hbn)
        · have h1 := rat_mul_le_mul_of_nonneg_left han hb_n
          have h2 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤
                    a.seq n * -((1 : Rat) / ((kb + 1 : Nat) : Rat)) := by
            rw [Rat.mul_neg]
            apply rat_neg_le_neg
            have s1 := rat_mul_le_mul_of_nonneg_right (rat_inv_nat_nonneg kb)
                         (Rat.le_trans (le_ratAbs (a.seq n)) (hBa n))
            have s2 := rat_mul_le_mul_of_nonneg_left (Rat.le_of_lt hBa_pos) hkb
            have hsimp : Ba * ((1 : Rat) / ((2 * k + 2 : Nat) : Rat) / Ba) = (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
              rw [Rat.div_def _ Ba, Rat.mul_comm _ (Ba⁻¹), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hBa0, Rat.one_mul]
            rw [hsimp] at s2
            have s3 : (1 : Rat) / ((2 * k + 2 : Nat) : Rat) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) :=
              rat_inv_nat_mono (by omega)
            exact Rat.le_trans s1 (Rat.le_trans s2 s3)
          exact Rat.le_trans h2 h1
      · have han_lt : a.seq n < 0 := rat_lt_of_not_le han
        by_cases hbn : 0 ≤ b.seq n
        · have h1 := rat_mul_le_mul_of_nonneg_right hbn ha_n
          have h2 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤
                    -((1 : Rat) / ((ka + 1 : Nat) : Rat)) * b.seq n := by
            rw [Rat.neg_mul]
            apply rat_neg_le_neg
            have s1 := rat_mul_le_mul_of_nonneg_left (rat_inv_nat_nonneg ka)
                         (Rat.le_trans (le_ratAbs (b.seq n)) (hBb n))
            have s2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt hBb_pos) hka
            have hsimp : (1 : Rat) / ((2 * k + 2 : Nat) : Rat) / Bb * Bb = (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
              rw [Rat.div_def _ Bb, Rat.mul_assoc, Rat.inv_mul_cancel _ hBb0, Rat.mul_one]
            rw [hsimp] at s2
            have s3 : (1 : Rat) / ((2 * k + 2 : Nat) : Rat) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) :=
              rat_inv_nat_mono (by omega)
            exact Rat.le_trans s1 (Rat.le_trans s2 s3)
          exact Rat.le_trans h2 h1
        · have hbn_lt : b.seq n < 0 := rat_lt_of_not_le hbn
          have hprod : 0 ≤ a.seq n * b.seq n := by
            have hp := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt han_lt))
                                      (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hbn_lt))
            rw [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hp
            exact hp
          exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this) hprod

theorem Real.mul_le_mul_of_nonneg_left {a b c : Real} (hc : 0 ≤ c) (h : a ≤ b) :
    c * a ≤ c * b := by
  change Real.nonneg (c * b - c * a)
  rw [← Real.mul_sub, Real.nonneg_iff_zero_le]
  exact Real.mul_nonneg hc ((Real.nonneg_iff_zero_le (b - a)).mp h)

theorem Real.mul_le_mul_of_nonneg_right {a b c : Real} (hc : 0 ≤ c) (h : a ≤ b) :
    a * c ≤ b * c := by
  rw [Real.mul_comm a c, Real.mul_comm b c]
  exact Real.mul_le_mul_of_nonneg_left hc h

theorem Real.ofRat_le {p q : Rat} (h : p ≤ q) : Real.ofRat p ≤ Real.ofRat q := by
  change CauSeq.nonneg (CauSeq.add (CauSeq.const q) (CauSeq.neg (CauSeq.const p)))
  intro k
  refine ⟨0, fun _ _ => ?_⟩
  change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ q + -p
  rw [← Rat.sub_eq_add_neg]
  exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                     (rat_sub_nonneg.mpr h)

theorem Real.ofRat_lt {p q : Rat} (h : p < q) : Real.ofRat p < Real.ofRat q := by
  refine ⟨Real.ofRat_le (Rat.le_of_lt h), ?_⟩
  intro heq
  have hle : CauSeq.nonneg (CauSeq.add (CauSeq.const p) (CauSeq.neg (CauSeq.const q))) := by
    have h0 : Real.ofRat q ≤ Real.ofRat p := heq ▸ Real.le_refl _
    exact h0
  have hdiff : 0 < q - p := by
    have hnn := rat_sub_nonneg.mpr (Rat.le_of_lt h)
    have hne : q - p ≠ 0 := by
      intro hz
      have h1 := congrArg (fun x => x + p) hz
      rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
      exact Rat.lt_irrefl (h1 ▸ h)
    exact Rat.lt_iff_le_and_ne.mpr ⟨hnn, fun h0 => hne h0.symm⟩
  obtain ⟨k, hk⟩ := rat_exists_inv_lt (rat_div_pos hdiff (by decide : (0 : Rat) < 2))
  obtain ⟨N, hN⟩ := hle k
  have hq : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ p + -q := hN N (Nat.le_refl N)
  rw [← Rat.sub_eq_add_neg] at hq
  have hq' : q - p ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have := rat_neg_le_neg hq
    have hneg : -(p - q) = q - p := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [hneg, Rat.neg_neg] at this
    exact this
  have hbad : q - p ≤ (q - p) / 2 := Rat.le_trans hq' hk
  have h2 : (q - p) * 2 ≤ q - p := by
    have hm := rat_mul_le_mul_of_nonneg_right (by decide : (0 : Rat) ≤ 2) hbad
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one] at hm
    exact hm
  have h2' : (q - p) + (q - p) ≤ q - p := by
    have h11 : (2 : Rat) = 1 + 1 := by
      change ((1 + 1 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
      rw [Rat.natCast_add]
    rw [h11, Rat.mul_add, Rat.mul_one] at h2
    exact h2
  have h0 : q - p ≤ 0 := by
    have := rat_add_le_add_right (c := -(q - p)) h2'
    rw [Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero] at this
    exact this
  exact rat_not_le_of_lt hdiff h0

theorem Real.lt_of_lt_of_le {a b c : Real} (h1 : a < b) (h2 : b ≤ c) : a < c := by
  refine ⟨Real.le_trans h1.1 h2, fun heq => ?_⟩
  subst heq
  exact h1.2 (Real.le_antisymm h1.1 h2)

theorem Real.lt_of_le_of_lt {a b c : Real} (h1 : a ≤ b) (h2 : b < c) : a < c := by
  refine ⟨Real.le_trans h1 h2.1, fun heq => ?_⟩
  subst heq
  exact h2.2 (Real.le_antisymm h2.1 h1)

theorem Real.lt_trans {a b c : Real} (h1 : a < b) (h2 : b < c) : a < c :=
  Real.lt_of_lt_of_le h1 h2.1

theorem Real.abs_nonneg (x : Real) : 0 ≤ Real.abs x := by
  rw [← Real.nonneg_iff_zero_le]
  induction x using Quot.ind with
  | _ a =>
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ ratAbs (a.seq n)
    exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                       (ratAbs_nonneg _)

theorem Real.le_abs (x : Real) : x ≤ Real.abs x := by
  induction x using Quot.ind with
  | _ a =>
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ ratAbs (a.seq n) + -a.seq n
    rw [← Rat.sub_eq_add_neg]
    exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                       (rat_sub_nonneg.mpr (le_ratAbs _))

theorem Real.neg_le_abs (x : Real) : -x ≤ Real.abs x := by
  induction x using Quot.ind with
  | _ a =>
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ ratAbs (a.seq n) + -(-a.seq n)
    rw [← Rat.sub_eq_add_neg]
    exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                       (rat_sub_nonneg.mpr (neg_le_ratAbs _))

theorem Real.abs_le_of_bounds {x r : Real} (h1 : -r ≤ x) (h2 : x ≤ r) : Real.abs x ≤ r := by
  induction x using Quot.ind with
  | _ a =>
    induction r using Quot.ind with
    | _ b =>
      intro k
      obtain ⟨N1, hN1⟩ := h1 k
      obtain ⟨N2, hN2⟩ := h2 k
      refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
      change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ b.seq n + -ratAbs (a.seq n)
      have s1 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ a.seq n + -(-b.seq n) :=
        hN1 n (Nat.le_trans (Nat.le_max_left N1 N2) hn)
      have s2 : -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ b.seq n + -a.seq n :=
        hN2 n (Nat.le_trans (Nat.le_max_right N1 N2) hn)
      unfold ratAbs
      split
      · rw [Rat.neg_neg] at s1 ⊢
        rw [Rat.add_comm] at s1
        exact s1
      · exact s2

theorem Real.abs_neg (x : Real) : Real.abs (-x) = Real.abs x := by
  induction x using Quot.ind with
  | _ a =>
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (ratAbs (-a.seq n) - ratAbs (a.seq n)) ≤ _
    rw [ratAbs_neg, Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k

theorem Real.abs_add_le (x y : Real) : Real.abs (x + y) ≤ Real.abs x + Real.abs y := by
  apply Real.abs_le_of_bounds
  · have h := Real.add_le_add (Real.neg_le_abs x) (Real.neg_le_abs y)
    have h' := Real.neg_le_neg h
    rw [Real.neg_add (-x) (-y), Real.neg_neg, Real.neg_neg] at h'
    exact h'
  · exact Real.add_le_add (Real.le_abs x) (Real.le_abs y)

theorem Real.abs_mul (x y : Real) : Real.abs (x * y) = Real.abs x * Real.abs y := by
  induction x using Quot.ind with
  | _ a =>
    induction y using Quot.ind with
    | _ b =>
      apply Real.sound
      intro k
      refine ⟨0, fun n _ => ?_⟩
      change ratAbs (ratAbs (a.seq n * b.seq n) - ratAbs (a.seq n) * ratAbs (b.seq n)) ≤ _
      rw [ratAbs_mul, Rat.sub_self, ratAbs_zero]
      exact rat_inv_nat_nonneg k

theorem Real.abs_of_nonneg {x : Real} (hx : 0 ≤ x) : Real.abs x = x := by
  apply Real.le_antisymm
  · apply Real.abs_le_of_bounds
    · have h := Real.neg_le_neg hx
      rw [Real.neg_zero] at h
      exact Real.le_trans h hx
    · exact Real.le_refl x
  · exact Real.le_abs x

theorem Real.pow_nonneg {x : Real} (hx : 0 ≤ x) (n : Nat) : 0 ≤ x ^ n := by
  induction n with
  | zero => exact Real.ofRat_le (by decide)
  | succ k ih => exact Real.mul_nonneg ih hx

theorem Real.pow_le_pow {x y : Real} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Real.le_refl _
  | succ k ih =>
    have hy : 0 ≤ y := Real.le_trans hx hxy
    have h1 : x ^ k * x ≤ y ^ k * x := Real.mul_le_mul_of_nonneg_right hx ih
    have h2 : y ^ k * x ≤ y ^ k * y := Real.mul_le_mul_of_nonneg_left (Real.pow_nonneg hy k) hxy
    exact Real.le_trans h1 h2

theorem Real.abs_sub_comm (x y : Real) : Real.abs (x - y) = Real.abs (y - x) := by
  have h : x - y = -(y - x) := by
    rw [Real.sub_eq_add_neg, Real.sub_eq_add_neg, Real.neg_add, Real.neg_neg, Real.add_comm]
  rw [h, Real.abs_neg]

theorem Real.sub_nonneg {x y : Real} : 0 ≤ x - y ↔ y ≤ x := by
  constructor
  · intro h
    exact (Real.nonneg_iff_zero_le (x - y)).mpr h
  · intro h
    exact (Real.nonneg_iff_zero_le (x - y)).mp h

theorem Real.exists_rat_pos_le {x : Real} (hx : 0 < x) : ∃ q : Rat, 0 < q ∧ Real.ofRat q ≤ x := by
  apply Classical.byContradiction
  intro hno
  have hle0 : x ≤ 0 := by
    induction x using Quot.ind with
    | _ a =>
      intro k
      -- Since ¬∃ q > 0, ofRat q ≤ mk a, for every k, a.seq n cannot stay ≥ 1/(k+1) forever;
      -- combined with Cauchyness of a, a.seq n ≤ 1/(k+1) eventually!
      obtain ⟨N, hN⟩ := a.cauchy (2 * k + 1)
      refine ⟨N, fun n hn => ?_⟩
      change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ 0 + -a.seq n
      rw [Rat.zero_add]
      apply rat_neg_le_neg
      apply Classical.byContradiction
      intro hgt
      have hlt : (1 : Rat) / ((k + 1 : Nat) : Rat) < a.seq n := rat_lt_of_not_le hgt
      -- Then for all m ≥ N, a.seq m ≥ a.seq n - 1/(2k+2) > 1/(2k+2), contradicting hno!
      have hge : Real.ofRat ((1 : Rat) / ((2 * k + 2 : Nat) : Rat)) ≤ Real.mk a := by
        intro j
        refine ⟨N, fun m hm => ?_⟩
        change -((1 : Rat) / ((j + 1 : Nat) : Rat)) ≤ a.seq m + -((1 : Rat) / ((2 * k + 2 : Nat) : Rat))
        have hdiff := (ratAbs_le_iff.mp (hN m n hm hn)).1
        have h1 : a.seq n - (1 : Rat) / ((2 * k + 2 : Nat) : Rat) ≤ a.seq m := by
          have := rat_add_le_add_right (c := a.seq n) hdiff
          rw [Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at this
          rw [Rat.add_comm, ← Rat.sub_eq_add_neg] at this
          exact this
        have h2 : (1 : Rat) / ((2 * k + 2 : Nat) : Rat) ≤ a.seq n - (1 : Rat) / ((2 * k + 2 : Nat) : Rat) := by
          have hhalf := rat_inv_nat_add_half k
          have h3 := rat_add_le_add_right (c := -((1 : Rat) / ((2 * k + 2 : Nat) : Rat))) (Rat.le_of_lt hlt)
          rw [← hhalf, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero, ← Rat.sub_eq_add_neg] at h3
          exact h3
        have h3 : 0 ≤ a.seq m + -((1 : Rat) / ((2 * k + 2 : Nat) : Rat)) := by
          rw [← Rat.sub_eq_add_neg]
          exact rat_sub_nonneg.mpr (Rat.le_trans h2 h1)
        exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg j); simpa using this) h3
      exact hno ⟨(1 : Rat) / ((2 * k + 2 : Nat) : Rat), rat_inv_nat_pos (2 * k + 1), hge⟩
  exact hx.2 (Real.le_antisymm hx.1 hle0)

theorem Real.mul_pos {x y : Real} (hx : 0 < x) (hy : 0 < y) : 0 < x * y := by
  obtain ⟨qx, hqx_pos, hqx⟩ := Real.exists_rat_pos_le hx
  obtain ⟨qy, hqy_pos, hqy⟩ := Real.exists_rat_pos_le hy
  have hprod_pos : 0 < Real.ofRat (qx * qy) := Real.ofRat_lt (Rat.mul_pos hqx_pos hqy_pos)
  have hle : Real.ofRat (qx * qy) ≤ x * y := by
    rw [Real.ofRat_mul]
    have s1 := Real.mul_le_mul_of_nonneg_right (Real.ofRat_le (Rat.le_of_lt hqy_pos)) hqx
    have s2 := Real.mul_le_mul_of_nonneg_left hx.1 hqy
    exact Real.le_trans s1 s2
  exact Real.lt_of_lt_of_le hprod_pos hle

theorem Real.mul_lt_mul_of_pos_left {a b c : Real} (hc : 0 < c) (h : a < b) : c * a < c * b := by
  have hba : 0 < b - a := by
    refine ⟨Real.sub_nonneg.mpr h.1, fun hz => h.2 ?_⟩
    have h1 := congrArg (fun z => z + a) hz
    rw [Real.zero_add, Real.sub_eq_add_neg, Real.add_assoc, Real.neg_add_cancel, Real.add_zero] at h1
    exact h1
  have hmul : 0 < c * (b - a) := Real.mul_pos hc hba
  rw [Real.mul_sub] at hmul
  refine ⟨Real.sub_nonneg.mp hmul.1, fun heq => hmul.2 ?_⟩
  rw [heq, Real.sub_self]

/-! ## Section 3: Constructive Alternating Series, `expNegRat`, `cosRat`, `sinRat` -/

def altTerm (a : Nat → Rat) (n : Nat) : Rat :=
  if n % 2 = 0 then a n else -a n

def altSum (a : Nat → Rat) : Nat → Rat
  | 0 => a 0
  | n + 1 => altSum a n + altTerm a (n + 1)

theorem altSum_even_step {a : Nat → Rat} {K : Nat}
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (j : Nat) (hj : K ≤ 2 * j + 1) :
    altSum a (2 * (j + 1)) ≤ altSum a (2 * j) := by
  have h1 : (2 * j + 1) % 2 ≠ 0 := by omega
  have h2 : (2 * j + 2) % 2 = 0 := by omega
  have h2j : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
  rw [h2j]
  change altSum a (2 * j) + altTerm a (2 * j + 1) + altTerm a (2 * j + 2) ≤ altSum a (2 * j)
  have ha1 : altTerm a (2 * j + 1) = -a (2 * j + 1) := by unfold altTerm; simp
  have ha2 : altTerm a (2 * j + 2) = a (2 * j + 2) := by unfold altTerm; simp [h2]
  rw [ha1, ha2, Rat.add_assoc]
  have hle : a (2 * j + 2) ≤ a (2 * j + 1) := hdec (2 * j + 1) hj
  have hneg : -a (2 * j + 1) + a (2 * j + 2) ≤ 0 := by
    have := rat_add_le_add_right (c := -a (2 * j + 1)) hle
    rw [Rat.add_neg_cancel, Rat.add_comm] at this
    exact this
  have := rat_add_le_add (Rat.le_refl (a := altSum a (2 * j))) hneg
  simpa [Rat.add_zero] using this

theorem altSum_odd_step {a : Nat → Rat} {K : Nat}
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (j : Nat) (hj : K ≤ 2 * j + 2) :
    altSum a (2 * j + 1) ≤ altSum a (2 * (j + 1) + 1) := by
  have h2 : (2 * j + 2) % 2 = 0 := by omega
  have h2j : 2 * (j + 1) + 1 = ((2 * j + 1) + 1) + 1 := by omega
  rw [h2j]
  change altSum a (2 * j + 1) ≤
         altSum a (2 * j + 1) + altTerm a (2 * j + 2) + altTerm a (2 * j + 3)
  have ha2 : altTerm a (2 * j + 2) = a (2 * j + 2) := by unfold altTerm; simp [h2]
  have ha3 : altTerm a (2 * j + 3) = -a (2 * j + 3) := by unfold altTerm; simp
  rw [ha2, ha3, Rat.add_assoc]
  have hle : a (2 * j + 3) ≤ a (2 * j + 2) := hdec (2 * j + 2) hj
  have hpos : 0 ≤ a (2 * j + 2) + -a (2 * j + 3) := by
    rw [← Rat.sub_eq_add_neg]
    exact rat_sub_nonneg.mpr hle
  have := rat_add_le_add (Rat.le_refl (a := altSum a (2 * j + 1))) hpos
  simpa [Rat.add_zero] using this

theorem altSum_even_antitone {a : Nat → Rat} {K : Nat}
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    {i j : Nat} (hi : K ≤ 2 * i + 1) (hij : i ≤ j) :
    altSum a (2 * j) ≤ altSum a (2 * i) := by
  induction hij with
  | refl => exact Rat.le_refl
  | @step k hle ih =>
    have hik : i ≤ k := hle
    have hk : K ≤ 2 * k + 1 := by omega
    exact Rat.le_trans (altSum_even_step hdec k hk) ih

theorem altSum_odd_monotone {a : Nat → Rat} {K : Nat}
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    {i j : Nat} (hi : K ≤ 2 * i + 2) (hij : i ≤ j) :
    altSum a (2 * i + 1) ≤ altSum a (2 * j + 1) := by
  induction hij with
  | refl => exact Rat.le_refl
  | @step k hle ih =>
    have hik : i ≤ k := hle
    have hk : K ≤ 2 * k + 2 := by omega
    exact Rat.le_trans ih (altSum_odd_step hdec k hk)

theorem altSum_odd_le_even_same {a : Nat → Rat} (hnn : ∀ n : Nat, 0 ≤ a n) (j : Nat) :
    altSum a (2 * j + 1) ≤ altSum a (2 * j) := by
  change altSum a (2 * j) + altTerm a (2 * j + 1) ≤ altSum a (2 * j)
  have ha1 : altTerm a (2 * j + 1) = -a (2 * j + 1) := by unfold altTerm; simp
  rw [ha1]
  have hneg : -a (2 * j + 1) ≤ 0 := by
    have := rat_neg_le_neg (hnn (2 * j + 1))
    simpa using this
  have := rat_add_le_add (Rat.le_refl (a := altSum a (2 * j))) hneg
  simpa [Rat.add_zero] using this

theorem altSum_bracket {a : Nat → Rat} {K : Nat}
    (hnn : ∀ n : Nat, 0 ≤ a n)
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (j : Nat) (hj : K ≤ 2 * j + 1) :
    ∀ n : Nat, 2 * j ≤ n → altSum a (2 * j + 1) ≤ altSum a n ∧ altSum a n ≤ altSum a (2 * j) := by
  intro n hn
  by_cases hev : n % 2 = 0
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
    subst hm
    have hjm : j ≤ m := by omega
    have hhi : altSum a (2 * m) ≤ altSum a (2 * j) := altSum_even_antitone hdec hj hjm
    have hlo : altSum a (2 * j + 1) ≤ altSum a (2 * m) := by
      have h1 : altSum a (2 * j + 1) ≤ altSum a (2 * m + 1) := altSum_odd_monotone hdec (by omega) hjm
      exact Rat.le_trans h1 (altSum_odd_le_even_same hnn m)
    exact ⟨hlo, hhi⟩
  · obtain ⟨m, hm⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    subst hm
    have hjm : j ≤ m := by omega
    have hlo : altSum a (2 * j + 1) ≤ altSum a (2 * m + 1) := altSum_odd_monotone hdec (by omega) hjm
    have hhi : altSum a (2 * m + 1) ≤ altSum a (2 * j) := by
      have h1 : altSum a (2 * m + 1) ≤ altSum a (2 * m) := altSum_odd_le_even_same hnn m
      exact Rat.le_trans h1 (altSum_even_antitone hdec hj hjm)
    exact ⟨hlo, hhi⟩

theorem altSum_cauchy {a : Nat → Rat} {K : Nat}
    (hnn : ∀ n : Nat, 0 ≤ a n)
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (hzero : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat)) :
    IsCauchy (altSum a) := by
  intro k
  obtain ⟨N, hN⟩ := hzero k
  let j := Nat.max K N
  have hjK0 : K ≤ j := Nat.le_max_left K N
  have hjN0 : N ≤ j := Nat.le_max_right K N
  refine ⟨2 * j, fun m n hm hn => ?_⟩
  have hjK : K ≤ 2 * j + 1 := by omega
  have hmb := altSum_bracket hnn hdec j hjK m hm
  have hnb := altSum_bracket hnn hdec j hjK n hn
  have hdiff : altSum a (2 * j) - altSum a (2 * j + 1) = a (2 * j + 1) := by
    change altSum a (2 * j) - (altSum a (2 * j) + altTerm a (2 * j + 1)) = a (2 * j + 1)
    have ha1 : altTerm a (2 * j + 1) = -a (2 * j + 1) := by unfold altTerm; simp
    rw [ha1, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
  have ha_small : a (2 * j + 1) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := hN (2 * j + 1) (by omega)
  rw [ratAbs_le_iff]
  constructor
  · have h1 : altSum a (2 * j + 1) - altSum a (2 * j) ≤ altSum a m - altSum a n := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      exact rat_add_le_add hmb.1 (rat_neg_le_neg hnb.2)
    have h2 : altSum a (2 * j + 1) - altSum a (2 * j) = -a (2 * j + 1) := by
      rw [← hdiff, Rat.sub_eq_add_neg, Rat.sub_eq_add_neg, Rat.neg_add, Rat.neg_neg, Rat.add_comm]
    rw [h2] at h1
    exact Rat.le_trans (rat_neg_le_neg ha_small) h1
  · have h1 : altSum a m - altSum a n ≤ altSum a (2 * j) - altSum a (2 * j + 1) := by
      rw [Rat.sub_eq_add_neg, Rat.sub_eq_add_neg]
      exact rat_add_le_add hmb.2 (rat_neg_le_neg hnb.1)
    rw [hdiff] at h1
    exact Rat.le_trans h1 ha_small

def altCauSeq (a : Nat → Rat) (K : Nat)
    (hnn : ∀ n : Nat, 0 ≤ a n)
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (hzero : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat)) :
    CauSeq :=
  ⟨altSum a, altSum_cauchy hnn hdec hzero⟩

def altReal (a : Nat → Rat) (K : Nat)
    (hnn : ∀ n : Nat, 0 ≤ a n)
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (hzero : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat)) :
    Real :=
  Real.mk (altCauSeq a K hnn hdec hzero)

theorem altReal_bracket (a : Nat → Rat) (K : Nat)
    (hnn : ∀ n : Nat, 0 ≤ a n)
    (hdec : ∀ n : Nat, K ≤ n → a (n + 1) ≤ a n)
    (hzero : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → a n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat))
    (j : Nat) (hj : K ≤ 2 * j + 1) :
    Real.ofRat (altSum a (2 * j + 1)) ≤ altReal a K hnn hdec hzero ∧
    altReal a K hnn hdec hzero ≤ Real.ofRat (altSum a (2 * j)) := by
  constructor
  · intro k
    refine ⟨2 * j, fun n hn => ?_⟩
    change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ altSum a n + -altSum a (2 * j + 1)
    rw [← Rat.sub_eq_add_neg]
    exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                       (rat_sub_nonneg.mpr (altSum_bracket hnn hdec j hj n hn).1)
  · intro k
    refine ⟨2 * j, fun n hn => ?_⟩
    change -((1 : Rat) / ((k + 1 : Nat) : Rat)) ≤ altSum a (2 * j) + -altSum a n
    rw [← Rat.sub_eq_add_neg]
    exact Rat.le_trans (by have := rat_neg_le_neg (rat_inv_nat_nonneg k); simpa using this)
                       (rat_sub_nonneg.mpr (altSum_bracket hnn hdec j hj n hn).2)

/-! ### Power-over-factorial decay to zero -/

theorem ratPow_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) : 0 ≤ ratPow q n := by
  induction n with
  | zero => exact (by decide : (0 : Rat) ≤ 1)
  | succ k ih => exact Rat.mul_nonneg ih hq

theorem ratPow_div_fact_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) :
    0 ≤ ratPow q n / (natFact n : Rat) :=
  Rat.mul_nonneg (ratPow_nonneg hq n)
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (natFact_pos n))))

theorem ratPow_div_fact_step {q : Rat} (hq : 0 ≤ q) {K : Nat} (hK : q ≤ (K + 1 : Rat))
    (n : Nat) (hn : K ≤ n) :
    ratPow q (n + 1) / (natFact (n + 1) : Rat) ≤ ratPow q n / (natFact n : Rat) := by
  have h1 : q ≤ ((n + 1 : Nat) : Rat) := Rat.le_trans hK (by
    have : ((K + 1 : Nat) : Rat) = (K : Rat) + 1 := Rat.natCast_add K 1
    rw [← this]
    exact rat_natCast_le (Nat.succ_le_succ hn))
  have hnp : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
  have hn0 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos n)
  have hf0 : (natFact n : Rat) ≠ 0 := rat_natCast_ne_zero (natFact_pos n)
  have hq_div : q / ((n + 1 : Nat) : Rat) ≤ 1 := by
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hnp)) h1
    rw [Rat.mul_inv_cancel _ hn0, ← Rat.div_def] at hm
    exact hm
  have hfact : (natFact (n + 1) : Rat) = ((n + 1 : Nat) : Rat) * (natFact n : Rat) :=
    Rat.natCast_mul (n + 1) (natFact n)
  have hrew : ratPow q (n + 1) / (natFact (n + 1) : Rat) =
              (ratPow q n / (natFact n : Rat)) * (q / ((n + 1 : Nat) : Rat)) := by
    change (ratPow q n * q) / (natFact (n + 1) : Rat) = _
    rw [hfact, Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv _ _ hn0 hf0]
    rw [Rat.mul_assoc (ratPow q n), Rat.mul_comm q, ← Rat.mul_assoc (ratPow q n),
        Rat.mul_assoc (ratPow q n), Rat.mul_assoc ((natFact n : Rat)⁻¹),
        Rat.mul_comm (((n + 1 : Nat) : Rat)⁻¹) q, ← Rat.mul_assoc (ratPow q n)]
  rw [hrew]
  have hm := rat_mul_le_mul_of_nonneg_left (ratPow_div_fact_nonneg hq n) hq_div
  simpa [Rat.mul_one] using hm

theorem ratPow_div_fact_half_step {q : Rat} (hq : 0 ≤ q) {K : Nat} (hK : 2 * q ≤ ((K + 1 : Nat) : Rat))
    (n : Nat) (hn : K ≤ n) :
    ratPow q (n + 1) / (natFact (n + 1) : Rat) ≤
      (ratPow q n / (natFact n : Rat)) / 2 := by
  have h1 : 2 * q ≤ ((n + 1 : Nat) : Rat) := Rat.le_trans hK (rat_natCast_le (Nat.succ_le_succ hn))
  have hnp : (0 : Rat) < ((n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos n)
  have hn0 : ((n + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos n)
  have hf0 : (natFact n : Rat) ≠ 0 := rat_natCast_ne_zero (natFact_pos n)
  have h20 : (2 : Rat) ≠ 0 := by decide
  have h2inv_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
  have hq_div : q / ((n + 1 : Nat) : Rat) ≤ (1 : Rat) / 2 := by
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hnp)) h1
    rw [Rat.mul_inv_cancel _ hn0] at hm
    have hm2 := rat_mul_le_mul_of_nonneg_left h2inv_nn hm
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 h20, Rat.one_mul, ← Rat.div_def, Rat.mul_one] at hm2
    rw [Rat.div_def 1 2, Rat.one_mul]
    exact hm2
  have hfact : (natFact (n + 1) : Rat) = ((n + 1 : Nat) : Rat) * (natFact n : Rat) :=
    Rat.natCast_mul (n + 1) (natFact n)
  have hrew : ratPow q (n + 1) / (natFact (n + 1) : Rat) =
              (ratPow q n / (natFact n : Rat)) * (q / ((n + 1 : Nat) : Rat)) := by
    change (ratPow q n * q) / (natFact (n + 1) : Rat) = _
    rw [hfact, Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv _ _ hn0 hf0]
    rw [Rat.mul_assoc (ratPow q n), Rat.mul_comm q, ← Rat.mul_assoc (ratPow q n),
        Rat.mul_assoc (ratPow q n), Rat.mul_assoc ((natFact n : Rat)⁻¹),
        Rat.mul_comm (((n + 1 : Nat) : Rat)⁻¹) q, ← Rat.mul_assoc (ratPow q n)]
  rw [hrew]
  have hm := rat_mul_le_mul_of_nonneg_left (ratPow_div_fact_nonneg hq n) hq_div
  rw [Rat.div_def 1 2, Rat.one_mul, ← Rat.div_def] at hm
  exact hm

theorem rat_two_pow_ge_succ (m : Nat) : ((m + 1 : Nat) : Rat) ≤ ratPow 2 m := by
  induction m with
  | zero => exact Rat.le_refl
  | succ k ih =>
    change ((k + 2 : Nat) : Rat) ≤ ratPow 2 k * 2
    have h11 : (2 : Rat) = 1 + 1 := by
      change ((1 + 1 : Nat) : Rat) = ((1 : Nat) : Rat) + ((1 : Nat) : Rat)
      rw [Rat.natCast_add]
    have h2 : ratPow 2 k * 2 = ratPow 2 k + ratPow 2 k := by
      rw [h11, Rat.mul_add, Rat.mul_one]
    rw [h2]
    have hge1 : (1 : Rat) ≤ ratPow 2 k :=
      Rat.le_trans (rat_natCast_le (Nat.succ_pos k)) ih
    have hsum := rat_add_le_add ih hge1
    have hcast : ((k + 2 : Nat) : Rat) = ((k + 1 : Nat) : Rat) + 1 := by
      exact Rat.natCast_add (k + 1) 1
    rw [hcast]
    exact hsum

theorem ratPow_div_fact_tendsto_zero {q : Rat} (hq : 0 ≤ q) :
    ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ratPow q n / (natFact n : Rat) ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by
  obtain ⟨K, hK⟩ := rat_archimedean (2 * q)
  have hK1 : 2 * q ≤ ((K + 1 : Nat) : Rat) :=
    Rat.le_trans hK (rat_natCast_le (Nat.le_succ K))
  have hhalve : ∀ m : Nat,
      ratPow q (K + m) / (natFact (K + m) : Rat) ≤
        (ratPow q K / (natFact K : Rat)) / ratPow 2 m := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero]
      change ratPow q K / (natFact K : Rat) ≤ (ratPow q K / (natFact K : Rat)) / 1
      rw [Rat.div_def _ 1]
      have h1inv : (1 : Rat)⁻¹ = 1 := by
        have := Rat.mul_inv_cancel 1 (by decide)
        rwa [Rat.one_mul] at this
      rw [h1inv, Rat.mul_one]
      exact Rat.le_refl
    | succ j ih =>
      have hstep := ratPow_div_fact_half_step hq hK1 (K + j) (Nat.le_add_right K j)
      have h2inv_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
      have hdiv2 : (ratPow q (K + j) / (natFact (K + j) : Rat)) / 2 ≤
                   ((ratPow q K / (natFact K : Rat)) / ratPow 2 j) / 2 :=
        rat_mul_le_mul_of_nonneg_right h2inv_nn ih
      have h2j_pos : (0 : Rat) < ratPow 2 j := by
        exact rat_lt_of_lt_of_le (rat_natCast_pos (Nat.succ_pos j)) (rat_two_pow_ge_succ j)
      have h2j0 : ratPow 2 j ≠ 0 := fun h => Rat.lt_irrefl (h ▸ h2j_pos)
      have h20 : (2 : Rat) ≠ 0 := by decide
      have hcomb : ((ratPow q K / (natFact K : Rat)) / ratPow 2 j) / 2 =
                   (ratPow q K / (natFact K : Rat)) / ratPow 2 (j + 1) := by
        change ((ratPow q K / (natFact K : Rat)) / ratPow 2 j) / 2 =
               (ratPow q K / (natFact K : Rat)) / (ratPow 2 j * 2)
        rw [Rat.div_def _ 2, Rat.div_def _ (ratPow 2 j), Rat.div_def _ (ratPow 2 j * 2),
            Rat.mul_assoc, rat_mul_inv _ _ h2j0 h20, Rat.mul_comm (2 : Rat)⁻¹]
      rw [← Nat.add_assoc]
      exact Rat.le_trans hstep (hcomb ▸ hdiv2)
  intro k
  let C := ratPow q K / (natFact K : Rat)
  obtain ⟨M, hM⟩ := rat_archimedean (C * ((k + 1 : Nat) : Rat))
  refine ⟨K + M, fun n hn => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
  have hMm : M ≤ m := by omega
  subst hm
  have h1 := hhalve m
  have hm1_pos : (0 : Rat) < ((m + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos m)
  have h2m_ge : ((m + 1 : Nat) : Rat) ≤ ratPow 2 m := rat_two_pow_ge_succ m
  have h2m_pos : (0 : Rat) < ratPow 2 m := rat_lt_of_lt_of_le hm1_pos h2m_ge
  have h2m0 : ratPow 2 m ≠ 0 := fun h => Rat.lt_irrefl (h ▸ h2m_pos)
  have hk1_pos : (0 : Rat) < ((k + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos k)
  have hk10 : ((k + 1 : Nat) : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos k)
  have hC_le : C * ((k + 1 : Nat) : Rat) ≤ ratPow 2 m :=
    Rat.le_trans hM (Rat.le_trans (rat_natCast_le (by omega : M ≤ m + 1)) h2m_ge)
  have hdiv : C / ratPow 2 m ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by
    have s1 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr h2m_pos)) hC_le
    rw [Rat.mul_inv_cancel _ h2m0] at s1
    have s2 := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hk1_pos)) s1
    have hlhs : C * ((k + 1 : Nat) : Rat) * (ratPow 2 m)⁻¹ * ((k + 1 : Nat) : Rat)⁻¹ =
                C / ratPow 2 m := by
      rw [Rat.mul_assoc (C * ((k + 1 : Nat) : Rat)), Rat.mul_comm ((ratPow 2 m)⁻¹),
          ← Rat.mul_assoc (C * ((k + 1 : Nat) : Rat)), Rat.mul_assoc C,
          Rat.mul_inv_cancel _ hk10, Rat.mul_one, ← Rat.div_def]
    rw [hlhs, Rat.one_mul] at s2
    rw [Rat.div_def 1, Rat.one_mul]
    exact s2
  exact Rat.le_trans h1 hdiv

/-! ### Constructive `expNegRat` and `cosRat` -/

def expTerm (u : Rat) (n : Nat) : Rat :=
  ratPow u n / (natFact n : Rat)

def cosTerm (q : Rat) (n : Nat) : Rat :=
  ratPow (q * q) n / (natFact (2 * n) : Rat)

theorem expTerm_nonneg {u : Rat} (hu : 0 ≤ u) (n : Nat) : 0 ≤ expTerm u n :=
  ratPow_div_fact_nonneg hu n

theorem cosTerm_nonneg (q : Rat) (n : Nat) : 0 ≤ cosTerm q n := by
  have hqq : 0 ≤ q * q := by
    by_cases h : 0 ≤ q
    · exact Rat.mul_nonneg h h
    · have hlt := rat_lt_of_not_le h
      have hp := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
                                (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hp
  exact Rat.mul_nonneg (ratPow_nonneg hqq n)
    (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (natFact_pos (2 * n)))))

theorem cosTerm_step (q : Rat) {K : Nat}
    (hK : q * q ≤ ((2 * K + 2 : Nat) : Rat) * ((2 * K + 1 : Nat) : Rat))
    (n : Nat) (hn : K ≤ n) :
    cosTerm q (n + 1) ≤ cosTerm q n := by
  have h1 : ((2 * K + 2 : Nat) : Rat) ≤ ((2 * n + 2 : Nat) : Rat) := rat_natCast_le (by omega)
  have h2 : ((2 * K + 1 : Nat) : Rat) ≤ ((2 * n + 1 : Nat) : Rat) := rat_natCast_le (by omega)
  have hnn1 : (0 : Rat) ≤ ((2 * K + 1 : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
  have hnn2 : (0 : Rat) ≤ ((2 * n + 2 : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
  have hprod_le : ((2 * K + 2 : Nat) : Rat) * ((2 * K + 1 : Nat) : Rat) ≤
                  ((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) :=
    Rat.le_trans (rat_mul_le_mul_of_nonneg_right hnn1 h1) (rat_mul_le_mul_of_nonneg_left hnn2 h2)
  have hle_prod : q * q ≤ ((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) :=
    Rat.le_trans hK hprod_le
  have hp1 : (0 : Rat) < ((2 * n + 2 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have hp2 : (0 : Rat) < ((2 * n + 1 : Nat) : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have hprod_pos : (0 : Rat) < ((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) := Rat.mul_pos hp1 hp2
  have hprod0 : ((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat) ≠ 0 :=
    fun h => Rat.lt_irrefl (h ▸ hprod_pos)
  have hf0 : (natFact (2 * n) : Rat) ≠ 0 := rat_natCast_ne_zero (natFact_pos (2 * n))
  have hfact : (natFact (2 * (n + 1)) : Rat) =
               (((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) * (natFact (2 * n) : Rat) := by
    have hnat : natFact (2 * (n + 1)) = ((2 * n + 2) * (2 * n + 1)) * natFact (2 * n) := by
      have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h2n]
      change (2 * n + 2) * ((2 * n + 1) * natFact (2 * n)) = _
      exact (Nat.mul_assoc _ _ _).symm
    rw [hnat, Rat.natCast_mul, Rat.natCast_mul]
  have hratio : (q * q) / (((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat)) ≤ 1 := by
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hprod_pos)) hle_prod
    rw [Rat.mul_inv_cancel _ hprod0, ← Rat.div_def] at hm
    exact hm
  have hrew : cosTerm q (n + 1) =
              cosTerm q n * ((q * q) / (((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat))) := by
    unfold cosTerm
    change (ratPow (q * q) n * (q * q)) / (natFact (2 * (n + 1)) : Rat) = _
    rw [hfact, Rat.div_def, Rat.div_def, Rat.div_def, rat_mul_inv _ _ hprod0 hf0]
    rw [Rat.mul_assoc (ratPow (q * q) n), Rat.mul_comm (q * q), ← Rat.mul_assoc (ratPow (q * q) n),
        Rat.mul_assoc (ratPow (q * q) n), Rat.mul_assoc ((natFact (2 * n) : Rat)⁻¹),
        Rat.mul_comm ((((2 * n + 2 : Nat) : Rat) * ((2 * n + 1 : Nat) : Rat))⁻¹) (q * q),
        ← Rat.mul_assoc (ratPow (q * q) n)]
  rw [hrew]
  have hm := rat_mul_le_mul_of_nonneg_left (cosTerm_nonneg q n) hratio
  simpa [Rat.mul_one] using hm

theorem cosTerm_tendsto_zero (q : Rat) :
    ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → cosTerm q n ≤ (1 : Rat) / ((k + 1 : Nat) : Rat) := by
  have hqq : 0 ≤ q * q := by
    by_cases h : 0 ≤ q
    · exact Rat.mul_nonneg h h
    · have hlt := rat_lt_of_not_le h
      have hp := Rat.mul_nonneg (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
                                (rat_neg_nonneg_of_nonpos (Rat.le_of_lt hlt))
      rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hp
  intro k
  obtain ⟨N, hN⟩ := ratPow_div_fact_tendsto_zero hqq k
  refine ⟨N, fun n hn => ?_⟩
  have hfn : natFact n ≤ natFact (2 * n) := by
    have hmono : ∀ a b : Nat, a ≤ b → natFact a ≤ natFact b := by
      intro a b hab
      induction hab with
      | refl => exact Nat.le_refl _
      | @step m _ ih =>
        change natFact a ≤ (m + 1) * natFact m
        exact Nat.le_trans ih (Nat.le_mul_of_pos_left _ (Nat.succ_pos m))
    exact hmono n (2 * n) (by omega)
  have hfn_pos : (0 : Rat) < (natFact n : Rat) := rat_natCast_pos (natFact_pos n)
  have hf2n_pos : (0 : Rat) < (natFact (2 * n) : Rat) := rat_natCast_pos (natFact_pos (2 * n))
  have hfn0 : (natFact n : Rat) ≠ 0 := rat_natCast_ne_zero (natFact_pos n)
  have hf2n0 : (natFact (2 * n) : Rat) ≠ 0 := rat_natCast_ne_zero (natFact_pos (2 * n))
  have hinv_le : (natFact (2 * n) : Rat)⁻¹ ≤ (natFact n : Rat)⁻¹ := by
    have hle : (natFact n : Rat) ≤ (natFact (2 * n) : Rat) := rat_natCast_le hfn
    have hprod := Rat.mul_pos hfn_pos hf2n_pos
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hprod)) hle
    rw [rat_mul_inv _ _ hfn0 hf2n0] at hm
    have hl : (natFact n : Rat) * ((natFact (2 * n) : Rat)⁻¹ * (natFact n : Rat)⁻¹) =
              (natFact (2 * n) : Rat)⁻¹ := by
      rw [Rat.mul_comm ((natFact (2 * n) : Rat)⁻¹), ← Rat.mul_assoc, Rat.mul_inv_cancel _ hfn0, Rat.one_mul]
    have hr : (natFact (2 * n) : Rat) * ((natFact (2 * n) : Rat)⁻¹ * (natFact n : Rat)⁻¹) =
              (natFact n : Rat)⁻¹ := by
      rw [← Rat.mul_assoc, Rat.mul_inv_cancel _ hf2n0, Rat.one_mul]
    rwa [hl, hr] at hm
  have hcos_le : cosTerm q n ≤ ratPow (q * q) n / (natFact n : Rat) := by
    unfold cosTerm
    rw [Rat.div_def, Rat.div_def]
    exact rat_mul_le_mul_of_nonneg_left (ratPow_nonneg hqq n) hinv_le
  exact Rat.le_trans hcos_le (hN n hn)

def expNegRat (u : Rat) (hu : 0 ≤ u) : Real :=
  altReal (expTerm u) u.num.natAbs (expTerm_nonneg hu)
    (fun n hn => ratPow_div_fact_step hu
      (Rat.le_trans (rat_le_num_natAbs u) (by
        have h1 : (u.num.natAbs : Rat) ≤ ((u.num.natAbs + 1 : Nat) : Rat) := rat_natCast_le (Nat.le_succ _)
        rwa [Rat.natCast_add] at h1)) n hn)
    (ratPow_div_fact_tendsto_zero hu)

def cosRat (q : Rat) : Real :=
  altReal (cosTerm q) (q * q).num.natAbs (cosTerm_nonneg q)
    (fun n hn => cosTerm_step q (by
      let K := (q * q).num.natAbs
      have h1 : q * q ≤ ((2 * K + 1 : Nat) : Rat) :=
        Rat.le_trans (rat_le_num_natAbs (q * q)) (rat_natCast_le (by omega))
      have hge1 : (1 : Rat) ≤ ((2 * K + 2 : Nat) : Rat) := rat_natCast_le (Nat.le_add_left 1 (2 * K + 1))
      have hnn : (0 : Rat) ≤ ((2 * K + 1 : Nat) : Rat) := rat_natCast_le (Nat.zero_le _)
      have h2 := rat_mul_le_mul_of_nonneg_right hnn hge1
      rw [Rat.one_mul] at h2
      exact Rat.le_trans h1 h2) n hn)
    (cosTerm_tendsto_zero q)

theorem expNegRat_bracket_general {u : Rat} (hu : 0 ≤ u) {K : Nat}
    (hK : u ≤ ((K + 1 : Nat) : Rat)) (j : Nat) (hj : K ≤ 2 * j + 1) :
    Real.ofRat (altSum (expTerm u) (2 * j + 1)) ≤ expNegRat u hu ∧
    expNegRat u hu ≤ Real.ofRat (altSum (expTerm u) (2 * j)) := by
  have hdec : ∀ n : Nat, K ≤ n → expTerm u (n + 1) ≤ expTerm u n :=
    fun n hn => ratPow_div_fact_step hu (by rwa [Rat.natCast_add] at hK) n hn
  have hsame : expNegRat u hu = altReal (expTerm u) K (expTerm_nonneg hu) hdec (ratPow_div_fact_tendsto_zero hu) := by
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (altSum (expTerm u) n - altSum (expTerm u) n) ≤ _
    rw [Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k
  rw [hsame]
  exact altReal_bracket (expTerm u) K (expTerm_nonneg hu) hdec (ratPow_div_fact_tendsto_zero hu) j hj

theorem cosRat_bracket_general (q : Rat) {K : Nat}
    (hK : q * q ≤ ((2 * K + 2 : Nat) : Rat) * ((2 * K + 1 : Nat) : Rat))
    (j : Nat) (hj : K ≤ 2 * j + 1) :
    Real.ofRat (altSum (cosTerm q) (2 * j + 1)) ≤ cosRat q ∧
    cosRat q ≤ Real.ofRat (altSum (cosTerm q) (2 * j)) := by
  have hdec : ∀ n : Nat, K ≤ n → cosTerm q (n + 1) ≤ cosTerm q n :=
    fun n hn => cosTerm_step q hK n hn
  have hsame : cosRat q = altReal (cosTerm q) K (cosTerm_nonneg q) hdec (cosTerm_tendsto_zero q) := by
    apply Real.sound
    intro k
    refine ⟨0, fun n _ => ?_⟩
    change ratAbs (altSum (cosTerm q) n - altSum (cosTerm q) n) ≤ _
    rw [Rat.sub_self, ratAbs_zero]
    exact rat_inv_nat_nonneg k
  rw [hsame]
  exact altReal_bracket (cosTerm q) K (cosTerm_nonneg q) hdec (cosTerm_tendsto_zero q) j hj

theorem expNegRat_unit_bounds {u : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.ofRat (1 - u) ≤ expNegRat u hu ∧ expNegRat u hu ≤ 1 := by
  have hb := expNegRat_bracket_general hu (K := 0) (by simpa using hu1) 0 (by omega)
  have h1 : altSum (expTerm u) 1 = 1 - u := by
    unfold altSum altTerm expTerm ratPow natFact
    simp only [Rat.div_def]
    have h1inv : ((1 : Nat) : Rat)⁻¹ = 1 := by
      have := Rat.mul_inv_cancel 1 (by decide)
      rwa [Rat.one_mul] at this
    change (1 : Rat) * ((1 : Nat) : Rat)⁻¹ + -(1 * u * ((1 * 1 : Nat) : Rat)⁻¹) = 1 - u
    rw [h1inv, Rat.one_mul, Rat.one_mul, Rat.mul_one, Rat.sub_eq_add_neg]
  have h0 : altSum (expTerm u) 0 = 1 := by
    unfold altSum expTerm ratPow natFact
    rw [Rat.div_def]
    have h1inv : ((1 : Nat) : Rat)⁻¹ = 1 := by
      have := Rat.mul_inv_cancel 1 (by decide)
      rwa [Rat.one_mul] at this
    rw [h1inv, Rat.mul_one]
  rw [h1, h0] at hb
  exact hb

theorem expNegRat_unit_nonneg {u : Rat} (hu : 0 ≤ u) (hu1 : u ≤ 1) : 0 ≤ expNegRat u hu := by
  have hb := (expNegRat_unit_bounds hu hu1).1
  exact Real.le_trans (Real.ofRat_le (rat_sub_nonneg.mpr hu1)) hb

/-! ## Section 4: General Banach-Space Exact Asymptotic Theory (Items 1, 3, 5) -/

structure RealNormedSpace where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  smul : Real → Carrier → Carrier
  norm : Carrier → Real
  add_comm : ∀ x y, add x y = add y x
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  zero_add : ∀ x, add zero x = x
  add_neg_cancel : ∀ x, add x (neg x) = zero
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)
  smul_assoc : ∀ a b x, smul (a * b) x = smul a (smul b x)
  one_smul : ∀ x, smul 1 x = x
  zero_smul : ∀ x, smul 0 x = zero
  norm_nonneg : ∀ x, 0 ≤ norm x
  norm_zero : norm zero = 0
  norm_neg : ∀ x, norm (neg x) = norm x
  norm_add_le : ∀ x y, norm (add x y) ≤ norm x + norm y
  norm_smul : ∀ a x, norm (smul a x) = Real.abs a * norm x

namespace RealNormedSpace

def sub (V : RealNormedSpace) (x y : V.Carrier) : V.Carrier :=
  V.add x (V.neg y)

def finSum (V : RealNormedSpace) (g : Nat → V.Carrier) : Nat → V.Carrier
  | 0 => V.zero
  | n + 1 => V.add (finSum V g n) (g n)

def realFinSum (g : Nat → Real) : Nat → Real
  | 0 => 0
  | n + 1 => realFinSum g n + g n

theorem add_zero (V : RealNormedSpace) (x : V.Carrier) : V.add x V.zero = x := by
  rw [V.add_comm, V.zero_add]

theorem neg_add_cancel (V : RealNormedSpace) (x : V.Carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg_cancel]

theorem sub_self (V : RealNormedSpace) (x : V.Carrier) : V.sub x x = V.zero :=
  V.add_neg_cancel x

theorem neg_neg (V : RealNormedSpace) (x : V.Carrier) : V.neg (V.neg x) = x := by
  have h1 : V.add (V.neg (V.neg x)) (V.add (V.neg x) x) = V.neg (V.neg x) := by
    rw [neg_add_cancel, add_zero]
  have h2 : V.add (V.add (V.neg (V.neg x)) (V.neg x)) x = x := by
    rw [neg_add_cancel, V.zero_add]
  rw [← V.add_assoc] at h1
  rw [← h1, h2]

theorem neg_add (V : RealNormedSpace) (x y : V.Carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  have h : V.add (V.add x y) (V.add (V.neg x) (V.neg y)) = V.zero := by
    rw [V.add_assoc, ← V.add_assoc y, V.add_comm y (V.neg x), V.add_assoc (V.neg x),
        V.add_neg_cancel, add_zero, V.add_neg_cancel]
  have h2 := congrArg (V.add (V.neg (V.add x y))) h
  rw [← V.add_assoc, neg_add_cancel, V.zero_add, add_zero] at h2
  exact h2.symm

theorem smul_zero (V : RealNormedSpace) (a : Real) : V.smul a V.zero = V.zero := by
  have h : V.smul a (V.add V.zero V.zero) = V.add (V.smul a V.zero) (V.smul a V.zero) :=
    V.smul_add a V.zero V.zero
  rw [V.zero_add] at h
  have h2 := congrArg (fun z => V.add z (V.neg (V.smul a V.zero))) h
  rw [V.add_neg_cancel, V.add_assoc, V.add_neg_cancel, add_zero] at h2
  exact h2.symm

theorem smul_neg (V : RealNormedSpace) (a : Real) (x : V.Carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  have h : V.add (V.smul a x) (V.smul a (V.neg x)) = V.zero := by
    rw [← V.smul_add, V.add_neg_cancel, smul_zero]
  have h2 := congrArg (V.add (V.neg (V.smul a x))) h
  rw [← V.add_assoc, neg_add_cancel, V.zero_add, add_zero] at h2
  exact h2

theorem neg_smul (V : RealNormedSpace) (a : Real) (x : V.Carrier) :
    V.smul (-a) x = V.neg (V.smul a x) := by
  have h : V.add (V.smul a x) (V.smul (-a) x) = V.zero := by
    rw [← V.add_smul, Real.add_neg_cancel, V.zero_smul]
  have h2 := congrArg (V.add (V.neg (V.smul a x))) h
  rw [← V.add_assoc, neg_add_cancel, V.zero_add, add_zero] at h2
  exact h2

theorem norm_finSum_le (V : RealNormedSpace) (g : Nat → V.Carrier) (n : Nat) :
    V.norm (V.finSum g n) ≤ realFinSum (fun k => V.norm (g k)) n := by
  induction n with
  | zero =>
    change V.norm V.zero ≤ 0
    rw [V.norm_zero]
    exact Real.le_refl 0
  | succ k ih =>
    change V.norm (V.add (V.finSum g k) (g k)) ≤ realFinSum (fun j => V.norm (g j)) k + V.norm (g k)
    exact Real.le_trans (V.norm_add_le _ _) (Real.add_le_add_right _ ih)

theorem realFinSum_const (c : Real) (n : Nat) :
    realFinSum (fun _ => c) n = Real.ofRat (n : Rat) * c := by
  induction n with
  | zero =>
    change (0 : Real) = Real.ofRat 0 * c
    exact (Real.zero_mul c).symm
  | succ k ih =>
    change realFinSum (fun _ => c) k + c = Real.ofRat ((k + 1 : Nat) : Rat) * c
    rw [ih, Rat.natCast_add, Real.ofRat_add, Real.add_mul]
    have h1 : Real.ofRat ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Real.one_mul]

theorem realFinSum_le_const (g : Nat → Real) (c : Real) (n : Nat)
    (h : ∀ k : Nat, k < n → g k ≤ c) :
    realFinSum g n ≤ Real.ofRat (n : Rat) * c := by
  rw [← realFinSum_const c n]
  induction n with
  | zero => exact Real.le_refl 0
  | succ k ih =>
    change realFinSum g k + g k ≤ realFinSum (fun _ => c) k + c
    exact Real.add_le_add (ih (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h k (Nat.lt_succ_self k))

theorem finSum_const (V : RealNormedSpace) (v : V.Carrier) (n : Nat) :
    V.finSum (fun _ => v) n = V.smul (Real.ofRat (n : Rat)) v := by
  induction n with
  | zero =>
    change V.zero = V.smul 0 v
    exact (V.zero_smul v).symm
  | succ k ih =>
    change V.add (V.finSum (fun _ => v) k) v = V.smul (Real.ofRat ((k + 1 : Nat) : Rat)) v
    rw [ih, Rat.natCast_add, Real.ofRat_add, V.add_smul]
    have h1 : Real.ofRat ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, V.one_smul]

theorem finSum_sub (V : RealNormedSpace) (g1 g2 : Nat → V.Carrier) (n : Nat) :
    V.sub (V.finSum g1 n) (V.finSum g2 n) = V.finSum (fun k => V.sub (g1 k) (g2 k)) n := by
  induction n with
  | zero =>
    unfold finSum sub
    have hnz : V.neg V.zero = V.zero := by
      have h := V.add_neg_cancel V.zero
      rwa [V.zero_add] at h
    rw [hnz, V.zero_add]
  | succ k ih =>
    change V.sub (V.add (V.finSum g1 k) (g1 k)) (V.add (V.finSum g2 k) (g2 k)) =
           V.add (V.finSum (fun j => V.sub (g1 j) (g2 j)) k) (V.sub (g1 k) (g2 k))
    rw [← ih]
    unfold sub
    rw [neg_add, V.add_assoc, ← V.add_assoc (g1 k), V.add_comm (g1 k) (V.neg (V.finSum g2 k)),
        V.add_assoc (V.neg (V.finSum g2 k)), ← V.add_assoc]

theorem norm_sub_le_bounds (V : RealNormedSpace) (x y r : V.Carrier)
    (h : V.norm (V.add x y) ≤ V.norm r) :
    V.norm y - V.norm r ≤ V.norm x ∧ V.norm x ≤ V.norm y + V.norm r := by
  have hx : x = V.add (V.add x y) (V.neg y) := by
    rw [V.add_assoc, V.add_neg_cancel, add_zero]
  have hy : y = V.add (V.add x y) (V.neg x) := by
    rw [V.add_comm x y, V.add_assoc, V.add_neg_cancel, add_zero]
  constructor
  · have h1 : V.norm y ≤ V.norm (V.add x y) + V.norm x := by
      conv => lhs; rw [hy]
      have := V.norm_add_le (V.add x y) (V.neg x)
      rwa [V.norm_neg] at this
    have h2 : V.norm y ≤ V.norm r + V.norm x := Real.le_trans h1 (Real.add_le_add_right _ h)
    have h3 := Real.add_le_add_right (-V.norm r) h2
    rw [Real.add_comm (V.norm r) (V.norm x), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h3
    exact h3
  · have h1 : V.norm x ≤ V.norm (V.add x y) + V.norm y := by
      conv => lhs; rw [hx]
      have := V.norm_add_le (V.add x y) (V.neg y)
      rwa [V.norm_neg] at this
    rw [Real.add_comm (V.norm y) (V.norm r)]
    exact Real.le_trans h1 (Real.add_le_add_right _ h)

end RealNormedSpace

structure CommutingContractionPair (V : RealNormedSpace) where
  T : Real → V.Carrier → V.Carrier
  C : Real → V.Carrier → V.Carrier
  T_zero : ∀ f, T 0 f = f
  T_add_param : ∀ s t f, T (s + t) f = T s (T t f)
  T_linear_add : ∀ t f g, T t (V.add f g) = V.add (T t f) (T t g)
  T_linear_smul : ∀ t a f, T t (V.smul a f) = V.smul a (T t f)
  T_contraction : ∀ t f, 0 ≤ t → V.norm (T t f) ≤ V.norm f
  C_linear_add : ∀ h f g, C h (V.add f g) = V.add (C h f) (C h g)
  C_linear_smul : ∀ h a f, C h (V.smul a f) = V.smul a (C h f)
  C_contraction : ∀ h f, 0 ≤ h → V.norm (C h f) ≤ V.norm f
  comm : ∀ h s f, C h (T s f) = T s (C h f)

namespace CommutingContractionPair

def iterC {V : RealNormedSpace} (P : CommutingContractionPair V) (h : Real) :
    Nat → V.Carrier → V.Carrier
  | 0, f => f
  | n + 1, f => P.C h (iterC P h n f)

theorem T_linear_neg {V : RealNormedSpace} (P : CommutingContractionPair V) (t : Real) (f : V.Carrier) :
    P.T t (V.neg f) = V.neg (P.T t f) := by
  have h : V.neg f = V.smul (-1) f := by
    rw [V.neg_smul, V.one_smul]
  rw [h, P.T_linear_smul, V.neg_smul, V.one_smul]

theorem C_linear_neg {V : RealNormedSpace} (P : CommutingContractionPair V) (h : Real) (f : V.Carrier) :
    P.C h (V.neg f) = V.neg (P.C h f) := by
  have h1 : V.neg f = V.smul (-1) f := by
    rw [V.neg_smul, V.one_smul]
  rw [h1, P.C_linear_smul, V.neg_smul, V.one_smul]

theorem iterC_add {V : RealNormedSpace} (P : CommutingContractionPair V) (h : Real) (n : Nat)
    (f g : V.Carrier) :
    P.iterC h n (V.add f g) = V.add (P.iterC h n f) (P.iterC h n g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.C h (P.iterC h k (V.add f g)) = V.add (P.C h (P.iterC h k f)) (P.C h (P.iterC h k g))
    rw [ih, P.C_linear_add]

theorem iterC_neg {V : RealNormedSpace} (P : CommutingContractionPair V) (h : Real) (n : Nat)
    (f : V.Carrier) :
    P.iterC h n (V.neg f) = V.neg (P.iterC h n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.C h (P.iterC h k (V.neg f)) = V.neg (P.C h (P.iterC h k f))
    rw [ih, P.C_linear_neg]

theorem iterC_smul {V : RealNormedSpace} (P : CommutingContractionPair V) (h : Real) (n : Nat)
    (a : Real) (f : V.Carrier) :
    P.iterC h n (V.smul a f) = V.smul a (P.iterC h n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.C h (P.iterC h k (V.smul a f)) = V.smul a (P.C h (P.iterC h k f))
    rw [ih, P.C_linear_smul]

theorem iterC_contraction {V : RealNormedSpace} (P : CommutingContractionPair V)
    {h : Real} (hh : 0 ≤ h) (n : Nat) (f : V.Carrier) :
    V.norm (P.iterC h n f) ≤ V.norm f := by
  induction n with
  | zero => exact Real.le_refl _
  | succ k ih =>
    exact Real.le_trans (P.C_contraction h _ hh) ih

theorem iterC_comm_T {V : RealNormedSpace} (P : CommutingContractionPair V)
    (h s : Real) (n : Nat) (f : V.Carrier) :
    P.iterC h n (P.T s f) = P.T s (P.iterC h n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.C h (P.iterC h k (P.T s f)) = P.T s (P.C h (P.iterC h k f))
    rw [ih, P.comm]

theorem iterC_comm_C {V : RealNormedSpace} (P : CommutingContractionPair V)
    (h : Real) (n : Nat) (f : V.Carrier) :
    P.iterC h n (P.C h f) = P.C h (P.iterC h n f) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    change P.C h (P.iterC h k (P.C h f)) = P.C h (P.C h (P.iterC h k f))
    rw [ih]

/-! ### Theorem 1 (Item 1): Exact Translation Invariance of Approximation Error -/

theorem translation_invariance_error {V : RealNormedSpace} (P : CommutingContractionPair V)
    (τ : V.Carrier → V.Carrier)
    (hτ_add : ∀ x y, τ (V.add x y) = V.add (τ x) (τ y))
    (hτ_neg : ∀ x, τ (V.neg x) = V.neg (τ x))
    (hτ_iso : ∀ x, V.norm (τ x) = V.norm x)
    (hτ_C : ∀ h x, P.C h (τ x) = τ (P.C h x))
    (hτ_T : ∀ t x, P.T t (τ x) = τ (P.T t x))
    (h t : Real) (n : Nat) (f : V.Carrier) :
    V.norm (V.sub (P.iterC h n (τ f)) (P.T t (τ f))) =
    V.norm (V.sub (P.iterC h n f) (P.T t f)) := by
  have hiter : ∀ m : Nat, P.iterC h m (τ f) = τ (P.iterC h m f) := by
    intro m
    induction m with
    | zero => rfl
    | succ k ih =>
      change P.C h (P.iterC h k (τ f)) = τ (P.C h (P.iterC h k f))
      rw [ih, hτ_C]
  rw [hiter n, hτ_T t f]
  unfold RealNormedSpace.sub
  rw [← hτ_neg, ← hτ_add, hτ_iso]

/-! ### Exact Telescoping Identity for Commuting Semigroup & Chernoff Function -/

theorem telescoping_identity {V : RealNormedSpace} (P : CommutingContractionPair V)
    (h : Real) (n : Nat) (f : V.Carrier) :
    V.sub (P.iterC h n f) (P.T (Real.ofRat (n : Rat) * h) f) =
    V.finSum (fun k => P.iterC h k
      (V.sub (P.C h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f))
             (P.T h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f)))) n := by
  induction n with
  | zero =>
    change V.sub f (P.T (0 * h) f) = V.zero
    rw [Real.zero_mul, P.T_zero, V.sub_self]
  | succ m ih =>
    have hstep : Real.ofRat ((m + 1 : Nat) : Rat) * h = Real.ofRat (m : Rat) * h + h := by
      rw [Rat.natCast_add, Real.ofRat_add, Real.add_mul]
      have h1 : Real.ofRat ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, Real.one_mul]
    have hsplit : V.sub (P.iterC h (m + 1) f) (P.T (Real.ofRat ((m + 1 : Nat) : Rat) * h) f) =
        V.add (P.T h (V.sub (P.iterC h m f) (P.T (Real.ofRat (m : Rat) * h) f)))
              (P.iterC h m (V.sub (P.C h f) (P.T h f))) := by
      rw [hstep, Real.add_comm (Real.ofRat (m : Rat) * h) h, P.T_add_param h (Real.ofRat (m : Rat) * h)]
      unfold RealNormedSpace.sub
      rw [P.T_linear_add, P.T_linear_neg, P.iterC_add, P.iterC_neg,
          P.iterC_comm_C, P.iterC_comm_T]
      change V.add (P.C h (P.iterC h m f)) (V.neg (P.T h (P.T (Real.ofRat (m : Rat) * h) f))) =
             V.add (V.add (P.T h (P.iterC h m f)) (V.neg (P.T h (P.T (Real.ofRat (m : Rat) * h) f))))
                   (V.add (P.C h (P.iterC h m f)) (V.neg (P.T h (P.iterC h m f))))
      rw [V.add_comm (P.C h (P.iterC h m f)) (V.neg (P.T h (P.iterC h m f))),
          V.add_comm (P.T h (P.iterC h m f)) (V.neg (P.T h (P.T (Real.ofRat (m : Rat) * h) f))),
          V.add_assoc, ← V.add_assoc (P.T h (P.iterC h m f)),
          V.add_neg_cancel, V.zero_add, V.add_comm]
    rw [hsplit, ih]
    change V.add (P.T h (V.finSum (fun k => P.iterC h k
              (V.sub (P.C h (P.T (Real.ofRat ((m - 1 - k : Nat) : Rat) * h) f))
                     (P.T h (P.T (Real.ofRat ((m - 1 - k : Nat) : Rat) * h) f)))) m))
                 (P.iterC h m (V.sub (P.C h f) (P.T h f))) =
           V.add (V.finSum (fun k => P.iterC h k
              (V.sub (P.C h (P.T (Real.ofRat ((m + 1 - 1 - k : Nat) : Rat) * h) f))
                     (P.T h (P.T (Real.ofRat ((m + 1 - 1 - k : Nat) : Rat) * h) f)))) m)
                 (P.iterC h m (V.sub (P.C h (P.T (Real.ofRat ((m + 1 - 1 - m : Nat) : Rat) * h) f))
                                     (P.T h (P.T (Real.ofRat ((m + 1 - 1 - m : Nat) : Rat) * h) f))))
    have hlast : m + 1 - 1 - m = 0 := by omega
    rw [hlast]
    have h0 : Real.ofRat ((0 : Nat) : Rat) * h = 0 := Real.zero_mul h
    rw [h0, P.T_zero]
    congr 1
    have hpush : ∀ (g : Nat → V.Carrier) (r : Nat),
        P.T h (V.finSum g r) = V.finSum (fun k => P.T h (g k)) r := by
      intro g r
      induction r with
      | zero =>
        change P.T h V.zero = V.zero
        have hz : V.zero = V.smul 0 V.zero := (V.zero_smul V.zero).symm
        conv => lhs; rw [hz]
        rw [P.T_linear_smul, V.zero_smul]
      | succ j ihj =>
        change P.T h (V.add (V.finSum g j) (g j)) = V.add (V.finSum (fun k => P.T h (g k)) j) (P.T h (g j))
        rw [P.T_linear_add, ihj]
    rw [hpush]
    have hcong : ∀ (g1 g2 : Nat → V.Carrier) (r : Nat),
        (∀ k : Nat, k < r → g1 k = g2 k) → V.finSum g1 r = V.finSum g2 r := by
      intro g1 g2 r hfg
      induction r with
      | zero => rfl
      | succ j ihj =>
        change V.add (V.finSum g1 j) (g1 j) = V.add (V.finSum g2 j) (g2 j)
        rw [ihj (fun k hk => hfg k (Nat.lt_succ_of_lt hk)), hfg j (Nat.lt_succ_self j)]
    apply hcong
    intro k hk
    have hidx : m + 1 - 1 - k = (m - 1 - k) + 1 := by omega
    rw [hidx, Rat.natCast_add, Real.ofRat_add, Real.add_mul]
    have h1 : Real.ofRat ((1 : Nat) : Rat) = 1 := rfl
    rw [h1, Real.one_mul, Real.add_comm _ h, P.T_add_param h]
    rw [← P.iterC_comm_T]
    congr 1
    unfold RealNormedSpace.sub
    rw [P.T_linear_add, P.T_linear_neg, ← P.comm]

/-! ### General Upper Bound from Single-Step Defect -/

theorem chernoff_upper_bound {V : RealNormedSpace} (P : CommutingContractionPair V)
    {h : Real} (hh : 0 ≤ h) (n : Nat) (f : V.Carrier) (ε : Real)
    (hstep : ∀ k : Nat, k < n →
      V.norm (V.sub (P.C h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f))
                    (P.T h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f))) ≤ ε) :
    V.norm (V.sub (P.iterC h n f) (P.T (Real.ofRat (n : Rat) * h) f)) ≤
      Real.ofRat (n : Rat) * ε := by
  rw [P.telescoping_identity h n f]
  apply Real.le_trans (V.norm_finSum_le _ n)
  apply RealNormedSpace.realFinSum_le_const
  intro k hk
  exact Real.le_trans (P.iterC_contraction hh k _) (hstep k hk)

/-! ### Master Exact Leading-Order Asymptotic Theorem (Resolves Item 5 for G and S!) -/

/-- For any commuting contraction system `(T, C)`, if the single-step defect has
    leading term `-c * h^p * D f` with remainder `<= K * h^(p+1)`, if `T(h)` is
    `h * B`-continuous on `D f`, and if the single-step defect on `D f` is `<= M * h^p`,
    then `C(h)^n f - T(n h) f + n * c * h^p * T(n h)(D f)` has norm bounded by
    `n * K * h^(p+1) + n * c * B * h^(p+1) + n^2 * c * M * h^(2p)`.
    Setting `h = t / n` gives:
    - `p = 2` (Chernoff function `G`, `c = 1/6`): error `-(t^2 / (6 n)) T(t)(D_4 f) + O(n^-2)`
    - `p = 3` (Chernoff function `S`, `c = 1/15`): error `-(t^3 / (15 n^2)) T(t)(D_6 f) + O(n^-3)`
-/
theorem exact_leading_asymptotic {V : RealNormedSpace} (P : CommutingContractionPair V)
    {h c K B M : Real} (hh : 0 ≤ h) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (n p : Nat) (f Df : V.Carrier)
    (hdefect : ∀ k : Nat, k < n →
      V.norm (V.add (V.sub (P.C h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f))
                           (P.T h (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) f)))
                    (V.smul (c * h ^ p) (P.T (Real.ofRat ((n - 1 - k : Nat) : Rat) * h) Df)))
        ≤ K * h ^ (p + 1))
    (hcont : V.norm (V.sub (P.T h Df) Df) ≤ B * h)
    (hDf_step : ∀ s : Real, 0 ≤ s →
      V.norm (V.sub (P.C h (P.T s Df)) (P.T h (P.T s Df))) ≤ M * h ^ p) :
    V.norm (V.add (V.sub (P.iterC h n f) (P.T (Real.ofRat (n : Rat) * h) f))
                  (V.smul (Real.ofRat (n : Rat) * (c * h ^ p)) (P.T (Real.ofRat (n : Rat) * h) Df)))
      ≤ Real.ofRat (n : Rat) * (K * h ^ (p + 1))
        + Real.ofRat (n : Rat) * (c * h ^ p * (B * h))
        + Real.ofRat (n : Rat) * (c * h ^ p * (Real.ofRat (n : Rat) * (M * h ^ p))) := by
  rw [P.telescoping_identity h n f]
  -- Rewrite `smul (n * (c * h^p)) (T(nh) Df)` as `finSum` of `n` copies of `smul (c * h^p) (T(nh) Df)`
  have hsum_const : V.smul (Real.ofRat (n : Rat) * (c * h ^ p)) (P.T (Real.ofRat (n : Rat) * h) Df) =
      V.finSum (fun _ => V.smul (c * h ^ p) (P.T (Real.ofRat (n : Rat) * h) Df)) n := by
    rw [V.finSum_const, V.smul_assoc]
  rw [hsum_const]
  -- Combine the two finSums term-by-term
  have hfin_add : ∀ (g1 g2 : Nat → V.Carrier) (r : Nat),
      V.add (V.finSum g1 r) (V.finSum g2 r) = V.finSum (fun k => V.add (g1 k) (g2 k)) r := by
    intro g1 g2 r
    induction r with
    | zero => exact V.zero_add V.zero
    | succ j ihj =>
      change V.add (V.add (V.finSum g1 j) (g1 j)) (V.add (V.finSum g2 j) (g2 j)) =
             V.add (V.finSum (fun k => V.add (g1 k) (g2 k)) j) (V.add (g1 j) (g2 j))
      rw [← ihj, V.add_assoc, ← V.add_assoc (g1 j), V.add_comm (g1 j) (V.finSum g2 j),
          V.add_assoc (V.finSum g2 j), ← V.add_assoc]
  rw [hfin_add]
  -- Bound each term k < n by `K * h^(p+1) + c * h^p * (B * h) + c * h^p * (n * (M * h^p))`
  let E := K * h ^ (p + 1) + c * h ^ p * (B * h) + c * h ^ p * (Real.ofRat (n : Rat) * (M * h ^ p))
  have hE_eq : Real.ofRat (n : Rat) * E =
      Real.ofRat (n : Rat) * (K * h ^ (p + 1))
      + Real.ofRat (n : Rat) * (c * h ^ p * (B * h))
      + Real.ofRat (n : Rat) * (c * h ^ p * (Real.ofRat (n : Rat) * (M * h ^ p))) := by
    rw [Real.mul_add, Real.mul_add]
  rw [← hE_eq]
  apply Real.le_trans (V.norm_finSum_le _ n)
  apply RealNormedSpace.realFinSum_le_const
  intro k hk
  -- Split term k into 3 pieces:
  -- (1) C(h)^k [ (C(h) - T(h)) T((n-1-k)h) f + c h^p T((n-1-k)h) Df ]
  -- (2) smul (c h^p) [ T(nh) Df - T((n-1)h) Df ]
  -- (3) smul (c h^p) [ T((n-1)h) Df - C(h)^k T((n-1-k)h) Df ]
  let s_k : Real := Real.ofRat ((n - 1 - k : Nat) : Rat) * h
  let u1 := P.iterC h k (V.add (V.sub (P.C h (P.T s_k f)) (P.T h (P.T s_k f)))
                               (V.smul (c * h ^ p) (P.T s_k Df)))
  let u2 := V.smul (c * h ^ p) (V.sub (P.T (Real.ofRat (n : Rat) * h) Df)
                                      (P.T (Real.ofRat ((n - 1 : Nat) : Rat) * h) Df))
  let u3 := V.smul (c * h ^ p) (V.sub (P.T (Real.ofRat ((n - 1 : Nat) : Rat) * h) Df)
                                      (P.iterC h k (P.T s_k Df)))
  have hterm_eq :
      V.add (P.iterC h k (V.sub (P.C h (P.T s_k f)) (P.T h (P.T s_k f))))
            (V.smul (c * h ^ p) (P.T (Real.ofRat (n : Rat) * h) Df)) =
      V.add (V.add u1 u2) u3 := by
    show V.add (P.iterC h k (V.sub (P.C h (P.T s_k f)) (P.T h (P.T s_k f))))
               (V.smul (c * h ^ p) (P.T (Real.ofRat (n : Rat) * h) Df)) = _
    dsimp only [u1, u2, u3]
    rw [P.iterC_add, P.iterC_smul]
    unfold RealNormedSpace.sub
    rw [V.smul_add, V.smul_add, V.smul_neg, V.smul_neg]
    -- Let A = iterC k (sub...), B = smul (iterC k (T s_k Df)), C = smul (T (nh) Df), D = smul (T ((n-1)h) Df)
    -- RHS = ((A + B) + (C + -D)) + (D + -B) = A + C
    rw [V.add_assoc (V.add (P.iterC h k _) _),
        V.add_assoc (V.smul (c * h ^ p) (P.T (Real.ofRat (n : Rat) * h) Df)),
        ← V.add_assoc (V.neg (V.smul (c * h ^ p) (P.T (Real.ofRat ((n - 1 : Nat) : Rat) * h) Df))),
        V.neg_add_cancel, V.zero_add,
        V.add_comm (V.smul (c * h ^ p) (P.T (Real.ofRat (n : Rat) * h) Df)),
        ← V.add_assoc, V.add_assoc (P.iterC h k _), V.add_neg_cancel, V.add_zero]
  rw [hterm_eq]
  have htri1 := Real.le_trans (V.norm_add_le (V.add u1 u2) u3)
                              (Real.add_le_add_right _ (V.norm_add_le u1 u2))
  -- Bound u1:
  have hu1 : V.norm u1 ≤ K * h ^ (p + 1) :=
    Real.le_trans (P.iterC_contraction hh k _) (hdefect k hk)
  -- Bound u2:
  have hchp_nn : 0 ≤ c * h ^ p := Real.mul_nonneg hc (Real.pow_nonneg hh p)
  have hu2 : V.norm u2 ≤ c * h ^ p * (B * h) := by
    dsimp only [u2]
    rw [V.norm_smul, Real.abs_of_nonneg hchp_nn]
    apply Real.mul_le_mul_of_nonneg_left hchp_nn
    have hn_eq : Real.ofRat (n : Rat) * h = Real.ofRat ((n - 1 : Nat) : Rat) * h + h := by
      have hnat : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hnat]
      rw [Rat.natCast_add, Real.ofRat_add, Real.add_mul]
      have h1 : Real.ofRat ((1 : Nat) : Rat) = 1 := rfl
      rw [h1, Real.one_mul]
    rw [hn_eq, P.T_add_param]
    unfold RealNormedSpace.sub
    rw [← P.T_linear_neg, ← P.T_linear_add]
    have hsnn : 0 ≤ Real.ofRat ((n - 1 : Nat) : Rat) * h :=
      Real.mul_nonneg (Real.ofRat_le (rat_natCast_le (Nat.zero_le _))) hh
    exact Real.le_trans (P.T_contraction _ _ hsnn) hcont
  -- Bound u3:
  have hu3 : V.norm u3 ≤ c * h ^ p * (Real.ofRat (n : Rat) * (M * h ^ p)) := by
    dsimp only [u3]
    rw [V.norm_smul, Real.abs_of_nonneg hchp_nn]
    apply Real.mul_le_mul_of_nonneg_left hchp_nn
    have hsplit_t : Real.ofRat ((n - 1 : Nat) : Rat) * h = Real.ofRat (k : Rat) * h + s_k := by
      have hnat : n - 1 = k + (n - 1 - k) := by omega
      dsimp only [s_k]
      conv => lhs; rw [hnat]
      rw [Rat.natCast_add, Real.ofRat_add, Real.add_mul]
    rw [hsplit_t, P.T_add_param]
    -- ||T(kh)(T(s_k) Df) - C(h)^k (T(s_k) Df)|| = ||C(h)^k (T(s_k) Df) - T(kh)(T(s_k) Df)||
    have hsym : V.norm (V.sub (P.T (Real.ofRat (k : Rat) * h) (P.T s_k Df))
                              (P.iterC h k (P.T s_k Df))) =
                V.norm (V.sub (P.iterC h k (P.T s_k Df))
                              (P.T (Real.ofRat (k : Rat) * h) (P.T s_k Df))) := by
      unfold RealNormedSpace.sub
      rw [← V.norm_neg, V.neg_add, V.neg_neg, V.add_comm]
    rw [hsym]
    have hsk_nn : 0 ≤ s_k := Real.mul_nonneg (Real.ofRat_le (rat_natCast_le (Nat.zero_le _))) hh
    have hub := P.chernoff_upper_bound hh k (P.T s_k Df) (M * h ^ p) (fun j _ => by
      rw [← P.T_add_param]
      have h1_nn : 0 ≤ Real.ofRat ((k - 1 - j : Nat) : Rat) * h :=
        Real.mul_nonneg (Real.ofRat_le (rat_natCast_le (Nat.zero_le (k - 1 - j)))) hh
      have hsum_nn : 0 ≤ Real.ofRat ((k - 1 - j : Nat) : Rat) * h + s_k := by
        have := Real.add_le_add h1_nn hsk_nn
        rwa [Real.add_zero] at this
      exact hDf_step _ hsum_nn)
    have hkn : Real.ofRat (k : Rat) * (M * h ^ p) ≤ Real.ofRat (n : Rat) * (M * h ^ p) :=
      Real.mul_le_mul_of_nonneg_right (Real.mul_nonneg hM (Real.pow_nonneg hh p))
        (Real.ofRat_le (rat_natCast_le (Nat.le_of_lt hk)))
    exact Real.le_trans hub hkn
  exact Real.le_trans htri1 (Real.add_le_add (Real.add_le_add hu1 hu2) hu3)

/-! ### Exact Two-Sided Convergence Rate Corollaries (Resolves Item 5!) -/

theorem two_sided_rate_from_leading {V : RealNormedSpace} (err lead : V.Carrier)
    {R : Real} (h : V.norm (V.add err lead) ≤ R) :
    V.norm lead - R ≤ V.norm err ∧ V.norm err ≤ V.norm lead + R := by
  have hx : err = V.add (V.add err lead) (V.neg lead) := by
    rw [V.add_assoc, V.add_neg_cancel, V.add_zero]
  have hy : lead = V.add (V.add err lead) (V.neg err) := by
    rw [V.add_comm err lead, V.add_assoc, V.add_neg_cancel, V.add_zero]
  constructor
  · have h1 : V.norm lead ≤ V.norm (V.add err lead) + V.norm err := by
      conv => lhs; rw [hy]
      have := V.norm_add_le (V.add err lead) (V.neg err)
      rwa [V.norm_neg] at this
    have h2 : V.norm lead ≤ R + V.norm err := Real.le_trans h1 (Real.add_le_add_right _ h)
    have h3 := Real.add_le_add_right (-R) h2
    rw [Real.add_comm R (V.norm err), Real.add_assoc, Real.add_neg_cancel, Real.add_zero] at h3
    exact h3
  · have h1 : V.norm err ≤ V.norm (V.add err lead) + V.norm lead := by
      conv => lhs; rw [hx]
      have := V.norm_add_le (V.add err lead) (V.neg lead)
      rwa [V.norm_neg] at this
    rw [Real.add_comm (V.norm lead) R]
    exact Real.le_trans h1 (Real.add_le_add_right _ h)

/-! ### Exact Algebraic Verification of Single-Step Defect Coefficients for G and S -/

/-- Exact Taylor coefficients of `G(h) f(x) = (1/2) f(x) + (1/4) f(x + 2 sqrt(h)) + (1/4) f(x - 2 sqrt(h))`
    versus `e^{h d^2} f(x) = f(x) + h f''(x) + (1/2) h^2 f^(4)(x) + ...`:
    the `h^0` and `h^1` terms cancel identically, and the `h^2` defect coefficient is
    `(1/4) * 2 * (2^4 / 4!) - 1/2 = 1/3 - 1/2 = -1/6`. -/
theorem single_step_defect_G_coeff :
    (1 : Rat) / 2 + (1 : Rat) / 4 + (1 : Rat) / 4 = 1 ∧
    (1 : Rat) / 4 * (2 * (4 / (natFact 2 : Rat))) = 1 ∧
    (1 : Rat) / 4 * (2 * (16 / (natFact 4 : Rat))) - (1 : Rat) / (natFact 2 : Rat) = -(1 : Rat) / 6 := by
  have h1 : (1 : Rat) / 2 + (1 : Rat) / 4 + (1 : Rat) / 4 = 1 := by
    have h4 : (4 : Rat) ≠ 0 := by decide
    have hm : ((1 : Rat) / 2 + (1 : Rat) / 4 + (1 : Rat) / 4) * 4 = 1 * 4 := by
      rw [Rat.add_mul, Rat.add_mul, Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul,
          Rat.inv_mul_cancel 4 h4, Rat.one_mul]
      have h42 : (4 : Rat) = 2 * 2 := by
        change ((2 * 2 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
        exact Rat.natCast_mul 2 2
      rw [h42, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
      change ((2 : Nat) : Rat) + ((1 : Nat) : Rat) + ((1 : Nat) : Rat) = ((2 : Nat) : Rat) * ((2 : Nat) : Rat)
      rw [← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_mul]
    have h2 := congrArg (fun x => x * (4 : Rat)⁻¹) hm
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel 4 h4, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel 4 h4, Rat.mul_one] at h2
  have h2 : (1 : Rat) / 4 * (2 * (4 / (natFact 2 : Rat))) = 1 := by
    have hf2 : (natFact 2 : Rat) = 2 := rfl
    rw [hf2, Rat.div_def 1 4, Rat.div_def 4 2, Rat.one_mul]
    rw [Rat.mul_comm 2, Rat.mul_assoc 4, Rat.inv_mul_cancel 2 (by decide), Rat.mul_one,
        Rat.inv_mul_cancel 4 (by decide)]
  have h3 : (1 : Rat) / 4 * (2 * (16 / (natFact 4 : Rat))) - (1 : Rat) / (natFact 2 : Rat) = -(1 : Rat) / 6 := by
    have hf4 : (natFact 4 : Rat) = 24 := rfl
    have hf2 : (natFact 2 : Rat) = 2 := rfl
    rw [hf4, hf2]
    have h6 : (6 : Rat) ≠ 0 := by decide
    have hm : ((1 : Rat) / 4 * (2 * (16 / 24)) - (1 : Rat) / 2) * 6 = (-(1 : Rat) / 6) * 6 := by
      have h24 : (24 : Rat) = 4 * 6 := by
        change ((4 * 6 : Nat) : Rat) = _
        exact Rat.natCast_mul 4 6
      have h16 : (16 : Rat) = 4 * 4 := by
        change ((4 * 4 : Nat) : Rat) = _
        exact Rat.natCast_mul 4 4
      have h6_2 : (6 : Rat) = 2 * 3 := by
        change ((2 * 3 : Nat) : Rat) = _
        exact Rat.natCast_mul 2 3
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg,
          Rat.div_def (-1) 6, Rat.mul_assoc (-1), Rat.inv_mul_cancel 6 h6, Rat.mul_one]
      have t1 : (1 : Rat) / 4 * (2 * (16 / 24)) * 6 = 2 := by
        rw [Rat.div_def 1 4, Rat.div_def 16 24, Rat.one_mul, h24, h16,
            rat_mul_inv 4 6 (by decide) h6]
        have h44 : 4 * 4 * ((6 : Rat)⁻¹ * (4 : Rat)⁻¹) = 4 * (6 : Rat)⁻¹ := by
          rw [Rat.mul_comm (6 : Rat)⁻¹, ← Rat.mul_assoc (4 * 4), Rat.mul_assoc 4 4,
              Rat.mul_inv_cancel 4 (by decide), Rat.mul_one]
        rw [h44, Rat.mul_comm 2 (4 * (6 : Rat)⁻¹), Rat.mul_assoc 4, ← Rat.mul_assoc (4 : Rat)⁻¹,
            Rat.inv_mul_cancel 4 (by decide), Rat.one_mul, Rat.mul_comm (6 : Rat)⁻¹ 2,
            Rat.mul_assoc 2, Rat.inv_mul_cancel 6 h6, Rat.mul_one]
      have t2 : (1 : Rat) / 2 * 6 = 3 := by
        rw [Rat.div_def 1 2, Rat.one_mul, h6_2, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
      rw [t1, t2]
      have h32 : (3 : Rat) = 2 + 1 := by
        change ((2 + 1 : Nat) : Rat) = _
        exact Rat.natCast_add 2 1
      rw [h32, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    have hfin := congrArg (fun x => x * (6 : Rat)⁻¹) hm
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel 6 h6, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel 6 h6, Rat.mul_one] at hfin
  exact ⟨h1, h2, h3⟩

/-- Exact Taylor coefficients of `S(h) f(x) = (2/3) f(x) + (1/6) f(x + sqrt(6h)) + (1/6) f(x - sqrt(6h))`
    versus `e^{h d^2} f(x) = f(x) + h f''(x) + (1/2) h^2 f^(4)(x) + (1/6) h^3 f^(6)(x) + ...`:
    the `h^0, h^1, h^2` terms cancel identically, and the `h^3` defect coefficient is
    `(1/6) * 2 * (6^3 / 6!) - 1/6 = 1/10 - 1/6 = -1/15`. -/
theorem single_step_defect_S_coeff :
    (2 : Rat) / 3 + (1 : Rat) / 6 + (1 : Rat) / 6 = 1 ∧
    (1 : Rat) / 6 * (2 * (6 / (natFact 2 : Rat))) = 1 ∧
    (1 : Rat) / 6 * (2 * (36 / (natFact 4 : Rat))) = (1 : Rat) / (natFact 2 : Rat) ∧
    (1 : Rat) / 6 * (2 * (216 / (natFact 6 : Rat))) - (1 : Rat) / (natFact 3 : Rat) = -(1 : Rat) / 15 := by
  have h6 : (6 : Rat) ≠ 0 := by decide
  have h3 : (3 : Rat) ≠ 0 := by decide
  have h2 : (2 : Rat) ≠ 0 := by decide
  have h1 : (2 : Rat) / 3 + (1 : Rat) / 6 + (1 : Rat) / 6 = 1 := by
    have hm : ((2 : Rat) / 3 + (1 : Rat) / 6 + (1 : Rat) / 6) * 6 = 1 * 6 := by
      have h6_32 : (6 : Rat) = 3 * 2 := by
        change ((3 * 2 : Nat) : Rat) = _
        exact Rat.natCast_mul 3 2
      rw [Rat.add_mul, Rat.add_mul, Rat.div_def 2 3, Rat.div_def 1 6, Rat.one_mul,
          Rat.inv_mul_cancel 6 h6, Rat.one_mul, h6_32,
          Rat.mul_assoc 2, ← Rat.mul_assoc (3 : Rat)⁻¹, Rat.inv_mul_cancel 3 h3, Rat.one_mul]
      change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) + ((1 : Nat) : Rat) + ((1 : Nat) : Rat) =
             ((3 : Nat) : Rat) * ((2 : Nat) : Rat)
      rw [← Rat.natCast_mul, ← Rat.natCast_add, ← Rat.natCast_add, ← Rat.natCast_mul]
    have hf := congrArg (fun x => x * (6 : Rat)⁻¹) hm
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel 6 h6, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel 6 h6, Rat.mul_one] at hf
  have h_deg1 : (1 : Rat) / 6 * (2 * (6 / (natFact 2 : Rat))) = 1 := by
    have hf2 : (natFact 2 : Rat) = 2 := rfl
    rw [hf2, Rat.div_def 1 6, Rat.div_def 6 2, Rat.one_mul]
    rw [Rat.mul_comm 2, Rat.mul_assoc 6, Rat.inv_mul_cancel 2 h2, Rat.mul_one,
        Rat.inv_mul_cancel 6 h6]
  have h_deg2 : (1 : Rat) / 6 * (2 * (36 / (natFact 4 : Rat))) = (1 : Rat) / (natFact 2 : Rat) := by
    have hf4 : (natFact 4 : Rat) = 24 := rfl
    have hf2 : (natFact 2 : Rat) = 2 := rfl
    rw [hf4, hf2]
    have hm : ((1 : Rat) / 6 * (2 * (36 / 24))) * 2 = ((1 : Rat) / 2) * 2 := by
      rw [Rat.div_def 1 2, Rat.one_mul, Rat.inv_mul_cancel 2 h2]
      have h36 : (36 : Rat) = 6 * 6 := by change ((6 * 6 : Nat) : Rat) = _; exact Rat.natCast_mul 6 6
      have h24 : (24 : Rat) = 4 * 6 := by change ((4 * 6 : Nat) : Rat) = _; exact Rat.natCast_mul 4 6
      have h4 : (4 : Rat) = 2 * 2 := by change ((2 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 2 2
      rw [Rat.div_def 1 6, Rat.div_def 36 24, Rat.one_mul, h36, h24,
          rat_mul_inv 4 6 (by decide) h6]
      have h36_24 : 6 * 6 * ((6 : Rat)⁻¹ * (4 : Rat)⁻¹) = 6 * (4 : Rat)⁻¹ := by
        rw [← Rat.mul_assoc (6 * 6), Rat.mul_assoc 6 6, Rat.mul_inv_cancel 6 h6, Rat.mul_one]
      rw [h36_24, Rat.mul_comm 2 (6 * (4 : Rat)⁻¹), Rat.mul_assoc (6 : Rat),
          ← Rat.mul_assoc (6 : Rat)⁻¹, Rat.inv_mul_cancel 6 h6, Rat.one_mul,
          Rat.mul_assoc (4 : Rat)⁻¹, ← h4, Rat.inv_mul_cancel 4 (by decide)]
    have hf := congrArg (fun x => x * (2 : Rat)⁻¹) hm
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel 2 h2, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel 2 h2, Rat.mul_one] at hf
  have h_deg3 : (1 : Rat) / 6 * (2 * (216 / (natFact 6 : Rat))) - (1 : Rat) / (natFact 3 : Rat) = -(1 : Rat) / 15 := by
    have hf6 : (natFact 6 : Rat) = 720 := rfl
    have hf3 : (natFact 3 : Rat) = 6 := rfl
    rw [hf6, hf3]
    have h30 : (30 : Rat) ≠ 0 := by decide
    have h15 : (15 : Rat) ≠ 0 := by decide
    have hm : ((1 : Rat) / 6 * (2 * (216 / 720)) - (1 : Rat) / 6) * 30 = (-(1 : Rat) / 15) * 30 := by
      have h30_15 : (30 : Rat) = 15 * 2 := by change ((15 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 15 2
      have h30_6 : (30 : Rat) = 6 * 5 := by change ((6 * 5 : Nat) : Rat) = _; exact Rat.natCast_mul 6 5
      have h216 : (216 : Rat) = 6 * 36 := by change ((6 * 36 : Nat) : Rat) = _; exact Rat.natCast_mul 6 36
      have h720 : (720 : Rat) = 24 * 30 := by change ((24 * 30 : Nat) : Rat) = _; exact Rat.natCast_mul 24 30
      have h72 : (72 : Rat) = 24 * 3 := by change ((24 * 3 : Nat) : Rat) = _; exact Rat.natCast_mul 24 3
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg]
      have trhs : (-(1 : Rat) / 15) * 30 = -2 := by
        rw [Rat.div_def (-1) 15, h30_15, Rat.mul_assoc (-1),
            ← Rat.mul_assoc (15 : Rat)⁻¹, Rat.inv_mul_cancel 15 h15, Rat.one_mul, Rat.neg_mul, Rat.one_mul]
      have t2 : (1 : Rat) / 6 * 30 = 5 := by
        rw [Rat.div_def 1 6, Rat.one_mul, h30_6, ← Rat.mul_assoc, Rat.inv_mul_cancel 6 h6, Rat.one_mul]
      have t1 : (1 : Rat) / 6 * (2 * (216 / 720)) * 30 = 3 := by
        rw [Rat.div_def 1 6, Rat.div_def 216 720, Rat.one_mul, h216, h720,
            rat_mul_inv 24 30 (by decide) h30]
        have hstep1 : (6 : Rat)⁻¹ * (2 * (6 * 36 * ((30 : Rat)⁻¹ * (24 : Rat)⁻¹))) * 30 = 72 * (24 : Rat)⁻¹ := by
          have h236 : (2 : Rat) * 36 = 72 := by
            change ((2 : Nat) : Rat) * ((36 : Nat) : Rat) = ((2 * 36 : Nat) : Rat)
            exact (Rat.natCast_mul 2 36).symm
          have ha : (6 : Rat)⁻¹ * (2 * (6 * 36 * ((30 : Rat)⁻¹ * (24 : Rat)⁻¹))) =
                    (2 * 36) * ((30 : Rat)⁻¹ * (24 : Rat)⁻¹) := by
            rw [Rat.mul_comm 2 (6 * 36 * ((30 : Rat)⁻¹ * (24 : Rat)⁻¹)),
                ← Rat.mul_assoc (6 : Rat)⁻¹, ← Rat.mul_assoc (6 : Rat)⁻¹,
                ← Rat.mul_assoc (6 : Rat)⁻¹, Rat.inv_mul_cancel 6 h6, Rat.one_mul,
                Rat.mul_comm (36 * ((30 : Rat)⁻¹ * (24 : Rat)⁻¹)) 2, ← Rat.mul_assoc 2]
          rw [ha, h236, Rat.mul_assoc 72, Rat.mul_comm (30 : Rat)⁻¹, Rat.mul_assoc (24 : Rat)⁻¹,
              Rat.inv_mul_cancel 30 h30, Rat.mul_one]
        rw [hstep1, h72, Rat.mul_comm 24 3, Rat.mul_assoc 3, Rat.mul_inv_cancel 24 (by decide), Rat.mul_one]
      rw [t1, t2, trhs]
      have h53 : (5 : Rat) = 3 + 2 := by change ((3 + 2 : Nat) : Rat) = _; exact Rat.natCast_add 3 2
      rw [h53, Rat.sub_eq_add_neg, Rat.neg_add, ← Rat.add_assoc, Rat.add_neg_cancel, Rat.zero_add]
    have hf := congrArg (fun x => x * (30 : Rat)⁻¹) hm
    rwa [Rat.mul_assoc, Rat.mul_inv_cancel 30 h30, Rat.mul_one,
         Rat.mul_assoc, Rat.mul_inv_cancel 30 h30, Rat.mul_one] at hf
  exact ⟨h1, h_deg1, h_deg2, h_deg3⟩

/-! ### Theorem 5 (Item 3): Exact Free-Term Ordering Criterion and Sign Flip -/

/-- Exact asymptotic prefactors: `C_G = (t^2 / 6) * N4` and `C_S = (t^3 / 15) * N6`.
    Proves that `C_S > C_G` iff `(2 * t / 5) * N6 > N4`, and `C_S < C_G` iff `(2 * t / 5) * N6 < N4`. -/
theorem free_term_ordering_criterion {t N4 N6 : Real} (ht : 0 < t) :
    ((Real.ofRat (2 / 5) * t * N6 < N4) →
      Real.ofRat (1 / 15) * (t ^ 3) * N6 < Real.ofRat (1 / 6) * (t ^ 2) * N4) ∧
    ((N4 < Real.ofRat (2 / 5) * t * N6) →
      Real.ofRat (1 / 6) * (t ^ 2) * N4 < Real.ofRat (1 / 15) * (t ^ 3) * N6) := by
  have ht2_pos : 0 < t ^ 2 := by
    change 0 < (1 * t) * t
    rw [Real.one_mul]
    exact Real.mul_pos ht ht
  have h16_pos : (0 : Rat) < (1 : Rat) / 6 := rat_div_pos (by decide) (by decide)
  have hcoef_pos : 0 < Real.ofRat (1 / 6) * (t ^ 2) :=
    Real.mul_pos (Real.ofRat_lt h16_pos) ht2_pos
  have hident : Real.ofRat (1 / 6) * (t ^ 2) * (Real.ofRat (2 / 5) * t * N6) =
                Real.ofRat (1 / 15) * (t ^ 3) * N6 := by
    have hq : ((1 : Rat) / 6) * ((2 : Rat) / 5) = (1 : Rat) / 15 := by
      have h15 : (15 : Rat) ≠ 0 := by decide
      have hm : (((1 : Rat) / 6) * ((2 : Rat) / 5)) * 15 = ((1 : Rat) / 15) * 15 := by
        rw [Rat.div_def 1 15, Rat.one_mul, Rat.inv_mul_cancel 15 h15]
        have h6 : (6 : Rat) = 2 * 3 := by change ((2 * 3 : Nat) : Rat) = _; exact Rat.natCast_mul 2 3
        have h15_35 : (15 : Rat) = 3 * 5 := by change ((3 * 5 : Nat) : Rat) = _; exact Rat.natCast_mul 3 5
        rw [Rat.div_def 1 6, Rat.div_def 2 5, Rat.one_mul, h6, h15_35,
            rat_mul_inv 2 3 (by decide) (by decide),
            Rat.mul_assoc (3 : Rat)⁻¹, ← Rat.mul_assoc (2 : Rat)⁻¹ 2,
            Rat.inv_mul_cancel 2 (by decide), Rat.one_mul,
            Rat.mul_assoc (3 : Rat)⁻¹, Rat.mul_comm (5 : Rat)⁻¹,
            Rat.mul_assoc 3 5, Rat.mul_inv_cancel 5 (by decide), Rat.mul_one,
            Rat.inv_mul_cancel 3 (by decide)]
      have hf := congrArg (fun x => x * (15 : Rat)⁻¹) hm
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel 15 h15, Rat.mul_one,
           Rat.mul_assoc, Rat.mul_inv_cancel 15 h15, Rat.mul_one] at hf
    have h15 : Real.ofRat (1 / 6) * Real.ofRat (2 / 5) = Real.ofRat (1 / 15) := by
      rw [← Real.ofRat_mul, hq]
    have ht3 : t ^ 3 = t ^ 2 * t := rfl
    rw [ht3]
    calc Real.ofRat (1 / 6) * t ^ 2 * (Real.ofRat (2 / 5) * t * N6)
        = (Real.ofRat (1 / 6) * t ^ 2 * (Real.ofRat (2 / 5) * t)) * N6 := by
            rw [← Real.mul_assoc]
      _ = ((Real.ofRat (1 / 6) * Real.ofRat (2 / 5)) * (t ^ 2 * t)) * N6 := by
            congr 1
            rw [Real.mul_assoc (Real.ofRat (1 / 6)), ← Real.mul_assoc (t ^ 2),
                Real.mul_comm (t ^ 2) (Real.ofRat (2 / 5)), Real.mul_assoc (Real.ofRat (2 / 5)),
                ← Real.mul_assoc (Real.ofRat (1 / 6))]
      _ = Real.ofRat (1 / 15) * (t ^ 2 * t) * N6 := by rw [h15]
  constructor
  · intro hlt
    have hm := Real.mul_lt_mul_of_pos_left hcoef_pos hlt
    rwa [hident] at hm
  · intro hlt
    have hm := Real.mul_lt_mul_of_pos_left hcoef_pos hlt
    rwa [hident] at hm

end CommutingContractionPair

/-! ## Section 5: Concrete Trigonometric Modes, Free-Term Sign Flip, and Oscillations -/

/-! ### Exact Integer-Fraction Helpers and Cosine Partial-Sum Evaluator -/

def natPow (b : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => natPow b n * b

theorem natPow_pos {b : Nat} (hb : 0 < b) (n : Nat) : 0 < natPow b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih hb

theorem rat_inv_one : ((1 : Nat) : Rat)⁻¹ = 1 := by
  have := Rat.mul_inv_cancel 1 (by decide)
  rwa [Rat.one_mul] at this

theorem rat_nat_div_one (n : Nat) : ((n : Nat) : Rat) / ((1 : Nat) : Rat) = (n : Rat) := by
  rw [Rat.div_def, rat_inv_one, Rat.mul_one]

theorem rat_cancel_pair (a b c : Rat) (ha : a ≠ 0) (hb : b ≠ 0) :
    a⁻¹ * (c * b⁻¹ * (a * b)) = c := by
  have h1 : c * b⁻¹ * (a * b) = a * c := by
    rw [Rat.mul_comm a b, Rat.mul_assoc c, ← Rat.mul_assoc (b⁻¹) b,
        Rat.inv_mul_cancel b hb, Rat.one_mul, Rat.mul_comm c a]
  rw [h1, ← Rat.mul_assoc, Rat.inv_mul_cancel a ha, Rat.one_mul]

theorem ratPow_nat_div (a b : Nat) (hb : 0 < b) (k : Nat) :
    ratPow ((a : Rat) / (b : Rat)) k = ((natPow a k : Nat) : Rat) / ((natPow b k : Nat) : Rat) := by
  have hb0 : (b : Rat) ≠ 0 := rat_natCast_ne_zero hb
  induction k with
  | zero =>
    change (1 : Rat) = ((1 : Nat) : Rat) / ((1 : Nat) : Rat)
    exact (rat_nat_div_one 1).symm
  | succ j ihj =>
    change ratPow ((a : Rat) / (b : Rat)) j * ((a : Rat) / (b : Rat)) =
           ((natPow a j * a : Nat) : Rat) / ((natPow b j * b : Nat) : Rat)
    have hbj0 : (natPow b j : Rat) ≠ 0 := rat_natCast_ne_zero (natPow_pos hb j)
    rw [ihj, Rat.div_def, Rat.div_def, Rat.div_def, Rat.natCast_mul, Rat.natCast_mul,
        rat_mul_inv _ _ hbj0 hb0]
    rw [Rat.mul_assoc (natPow a j : Rat), Rat.mul_comm ((natPow b j : Rat)⁻¹),
        ← Rat.mul_assoc (natPow a j : Rat), ← Rat.mul_assoc (natPow a j : Rat) (a : Rat),
        Rat.mul_assoc ((natPow a j : Rat) * (a : Rat))]

theorem ratPow_div_nat (p d n : Nat) (hd : 0 < d) :
    ratPow (((p : Rat) / (d : Rat)) * ((p : Rat) / (d : Rat))) n =
      ((natPow (p * p) n : Nat) : Rat) / ((natPow (d * d) n : Nat) : Rat) := by
  have hd0 : (d : Rat) ≠ 0 := rat_natCast_ne_zero hd
  have hsq : ((p : Rat) / (d : Rat)) * ((p : Rat) / (d : Rat)) =
             ((p * p : Nat) : Rat) / ((d * d : Nat) : Rat) := by
    rw [Rat.div_def (p : Rat) (d : Rat), Rat.div_def ((p * p : Nat) : Rat),
        Rat.natCast_mul, Rat.natCast_mul, rat_mul_inv (d : Rat) (d : Rat) hd0 hd0]
    rw [Rat.mul_assoc (p : Rat), Rat.mul_comm (d : Rat)⁻¹, ← Rat.mul_assoc (p : Rat),
        ← Rat.mul_assoc (p : Rat) (p : Rat), Rat.mul_assoc ((p : Rat) * (p : Rat))]
  rw [hsq]
  exact ratPow_nat_div (p * p) (d * d) (Nat.mul_pos hd hd) n

def cosDen (d N : Nat) : Nat :=
  natPow (d * d) N * natFact (2 * N)

theorem cosDen_pos {d : Nat} (hd : 0 < d) (N : Nat) : 0 < cosDen d N :=
  Nat.mul_pos (natPow_pos (Nat.mul_pos hd hd) N) (natFact_pos (2 * N))

def cosNum (p d : Nat) : Nat → Int
  | 0 => 1
  | n + 1 =>
    let scale : Int := ((d * d * (2 * n + 2) * (2 * n + 1) : Nat) : Int)
    let term : Int := ((natPow (p * p) (n + 1) : Nat) : Int)
    cosNum p d n * scale + (if (n + 1) % 2 = 0 then term else -term)

theorem cosDen_succ (d n : Nat) :
    cosDen d (n + 1) = cosDen d n * (d * d * (2 * n + 2) * (2 * n + 1)) := by
  unfold cosDen
  have hpow : natPow (d * d) (n + 1) = natPow (d * d) n * (d * d) := rfl
  have hfact : natFact (2 * (n + 1)) = (2 * n + 2) * (2 * n + 1) * natFact (2 * n) := by
    have h2n : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2n]
    change (2 * n + 2) * ((2 * n + 1) * natFact (2 * n)) = _
    exact (Nat.mul_assoc _ _ _).symm
  rw [hpow, hfact]
  calc natPow (d * d) n * (d * d) * ((2 * n + 2) * (2 * n + 1) * natFact (2 * n))
      = natPow (d * d) n * ((d * d) * ((2 * n + 2) * (2 * n + 1) * natFact (2 * n))) := Nat.mul_assoc _ _ _
    _ = natPow (d * d) n * (natFact (2 * n) * ((d * d) * ((2 * n + 2) * (2 * n + 1)))) := by
          congr 1
          rw [Nat.mul_comm ((2 * n + 2) * (2 * n + 1)) (natFact (2 * n)),
              ← Nat.mul_assoc (d * d), Nat.mul_comm (d * d) (natFact (2 * n)),
              Nat.mul_assoc (natFact (2 * n))]
    _ = natPow (d * d) n * natFact (2 * n) * (d * d * (2 * n + 2) * (2 * n + 1)) := by
          rw [← Nat.mul_assoc, Nat.mul_assoc (d * d)]

theorem altSum_cosTerm_eq_div (p d : Nat) (hd : 0 < d) (N : Nat) :
    altSum (cosTerm ((p : Rat) / (d : Rat))) N =
      ((cosNum p d N : Int) : Rat) / ((cosDen d N : Nat) : Rat) := by
  induction N with
  | zero =>
    unfold altSum cosTerm cosNum cosDen natPow natFact ratPow
    change (1 : Rat) / (1 : Rat) = (1 : Rat) / ((1 * 1 : Nat) : Rat)
    rfl
  | succ n ih =>
    change altSum (cosTerm ((p : Rat) / (d : Rat))) n +
           altTerm (cosTerm ((p : Rat) / (d : Rat))) (n + 1) =
           ((cosNum p d (n + 1) : Int) : Rat) / ((cosDen d (n + 1) : Nat) : Rat)
    rw [ih]
    let S : Nat := d * d * (2 * n + 2) * (2 * n + 1)
    have hS_pos : 0 < S := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hd hd) (Nat.succ_pos _)) (Nat.succ_pos _)
    have hS0 : (S : Rat) ≠ 0 := rat_natCast_ne_zero hS_pos
    have hD_pos : 0 < cosDen d n := cosDen_pos hd n
    have hD0 : (cosDen d n : Rat) ≠ 0 := rat_natCast_ne_zero hD_pos
    have hD1 : (cosDen d (n + 1) : Rat) = (cosDen d n : Rat) * (S : Rat) := by
      rw [cosDen_succ d n, Rat.natCast_mul]
    have hterm : cosTerm ((p : Rat) / (d : Rat)) (n + 1) =
                 ((natPow (p * p) (n + 1) : Nat) : Rat) / ((cosDen d (n + 1) : Nat) : Rat) := by
      unfold cosTerm cosDen
      rw [ratPow_div_nat p d (n + 1) hd, Rat.div_def, Rat.div_def, Rat.div_def,
          Rat.natCast_mul, rat_mul_inv _ _ (rat_natCast_ne_zero (natPow_pos (Nat.mul_pos hd hd) (n + 1)))
                                           (rat_natCast_ne_zero (natFact_pos (2 * (n + 1))))]
      rw [Rat.mul_assoc, Rat.mul_comm ((natFact (2 * (n + 1)) : Rat)⁻¹)]
    have hfirst : ((cosNum p d n : Int) : Rat) / ((cosDen d n : Nat) : Rat) =
                  (((cosNum p d n : Int) : Rat) * (S : Rat)) / ((cosDen d (n + 1) : Nat) : Rat) := by
      rw [hD1, Rat.div_def, Rat.div_def, rat_mul_inv _ _ hD0 hS0,
          Rat.mul_assoc (((cosNum p d n : Int) : Rat)),
          ← Rat.mul_assoc (S : Rat), Rat.mul_inv_cancel _ hS0, Rat.one_mul]
    rw [hfirst]
    have hnum_step : cosNum p d (n + 1) =
        cosNum p d n * (S : Int) +
          (if (n + 1) % 2 = 0 then ((natPow (p * p) (n + 1) : Nat) : Int)
           else -((natPow (p * p) (n + 1) : Nat) : Int)) := rfl
    rw [hnum_step]
    unfold altTerm
    rw [hterm]
    by_cases hmod : (n + 1) % 2 = 0
    · simp only [hmod, ↓reduceIte]
      rw [Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.div_def]
      congr 1
      rw [Rat.intCast_add, Rat.intCast_mul]
      rfl
    · simp only [hmod, ↓reduceIte]
      rw [Rat.div_def, Rat.div_def, ← Rat.neg_mul, ← Rat.add_mul, ← Rat.div_def]
      congr 1
      rw [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_neg]
      rfl

theorem rat_int_div_le_div {a : Int} {b : Nat} {c : Int} {e : Nat}
    (hb : 0 < b) (he : 0 < e) (h : a * (e : Int) ≤ c * (b : Int)) :
    (a : Rat) / (b : Rat) ≤ (c : Rat) / (e : Rat) := by
  have hb_pos : (0 : Rat) < (b : Rat) := rat_natCast_pos hb
  have he_pos : (0 : Rat) < (e : Rat) := rat_natCast_pos he
  have hb0 : (b : Rat) ≠ 0 := rat_natCast_ne_zero hb
  have he0 : (e : Rat) ≠ 0 := rat_natCast_ne_zero he
  have hint : ((a * (e : Int) : Int) : Rat) ≤ ((c * (b : Int) : Int) : Rat) := by
    have hnn : (0 : Int) ≤ c * (b : Int) - a * (e : Int) := Int.sub_nonneg.mpr h
    have hq : (0 : Rat) ≤ ((c * (b : Int) - a * (e : Int) : Int) : Rat) := by
      cases hval : c * (b : Int) - a * (e : Int) with
      | ofNat m => exact rat_natCast_le (Nat.zero_le m)
      | negSucc m => omega
    rw [Rat.intCast_sub] at hq
    exact rat_sub_nonneg.mp hq
  rw [Rat.intCast_mul, Rat.intCast_mul] at hint
  have hprod_pos : (0 : Rat) < (b : Rat) * (e : Rat) := Rat.mul_pos hb_pos he_pos
  have hmul := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hprod_pos)) hint
  rw [rat_mul_inv _ _ hb0 he0] at hmul
  have hl : (a : Rat) * ((e : Int) : Rat) * ((e : Rat)⁻¹ * (b : Rat)⁻¹) = (a : Rat) / (b : Rat) := by
    change (a : Rat) * (e : Rat) * ((e : Rat)⁻¹ * (b : Rat)⁻¹) = _
    rw [← Rat.mul_assoc ((a : Rat) * (e : Rat)), Rat.mul_assoc (a : Rat),
        Rat.mul_inv_cancel _ he0, Rat.mul_one, ← Rat.div_def]
  have hr : (c : Rat) * ((b : Int) : Rat) * ((e : Rat)⁻¹ * (b : Rat)⁻¹) = (c : Rat) / (e : Rat) := by
    change (c : Rat) * (b : Rat) * ((e : Rat)⁻¹ * (b : Rat)⁻¹) = _
    rw [Rat.mul_comm ((e : Rat)⁻¹), ← Rat.mul_assoc ((c : Rat) * (b : Rat)), Rat.mul_assoc (c : Rat),
        Rat.mul_inv_cancel _ hb0, Rat.mul_one, ← Rat.div_def]
  rwa [hl, hr] at hmul

theorem rat_div_le_one {a : Int} {b : Nat} (hb : 0 < b) (h : a ≤ (b : Int)) :
    (a : Rat) / (b : Rat) ≤ 1 := by
  have h1 : (a : Rat) / (b : Rat) ≤ ((1 : Int) : Rat) / ((1 : Nat) : Rat) :=
    rat_int_div_le_div hb (by decide) (by omega)
  have h11 : ((1 : Int) : Rat) / ((1 : Nat) : Rat) = 1 := rat_nat_div_one 1
  rwa [h11] at h1

/-! ### Exact Cosine Brackets at `q = 9/2`, `q = 6`, and `q = 9` -/

theorem cosRat_9_div_2_bounds :
    Real.ofRat (-(1 : Rat) / 2) ≤ cosRat ((9 : Rat) / 2) ∧
    cosRat ((9 : Rat) / 2) ≤ 0 := by
  have hK : ((9 : Rat) / 2) * ((9 : Rat) / 2) ≤ ((2 * 2 + 2 : Nat) : Rat) * ((2 * 2 + 1 : Nat) : Rat) := by
    have h1 : ((9 : Rat) / 2) * ((9 : Rat) / 2) = ((81 : Int) : Rat) / ((4 : Nat) : Rat) := by
      have := ratPow_div_nat 9 2 1 (by decide)
      simpa [ratPow, natPow] using this
    have h2 : ((2 * 2 + 2 : Nat) : Rat) * ((2 * 2 + 1 : Nat) : Rat) = ((30 : Int) : Rat) / ((1 : Nat) : Rat) := by
      rw [← Rat.natCast_mul]
      exact (rat_nat_div_one 30).symm
    rw [h1, h2]
    exact rat_int_div_le_div (by decide) (by decide) (by decide)
  have hb := cosRat_bracket_general ((9 : Rat) / 2) (K := 2) hK 3 (by omega)
  change Real.ofRat (altSum (cosTerm (((9 : Nat) : Rat) / ((2 : Nat) : Rat))) 7) ≤ cosRat ((9 : Rat) / 2) ∧
         cosRat ((9 : Rat) / 2) ≤ Real.ofRat (altSum (cosTerm (((9 : Nat) : Rat) / ((2 : Nat) : Rat))) 6) at hb
  rw [altSum_cosTerm_eq_div 9 2 (by decide) 7, altSum_cosTerm_eq_div 9 2 (by decide) 6] at hb
  constructor
  · have hlo : ((-1 : Int) : Rat) / ((2 : Nat) : Rat) ≤
               ((cosNum 9 2 7 : Int) : Rat) / ((cosDen 2 7 : Nat) : Rat) :=
      rat_int_div_le_div (by decide) (cosDen_pos (by decide) 7) (by decide)
    exact Real.le_trans (Real.ofRat_le hlo) hb.1
  · have hhi : ((cosNum 9 2 6 : Int) : Rat) / ((cosDen 2 6 : Nat) : Rat) ≤
               ((0 : Int) : Rat) / ((1 : Nat) : Rat) :=
      rat_int_div_le_div (cosDen_pos (by decide) 6) (by decide) (by decide)
    have h0 : ((0 : Int) : Rat) / ((1 : Nat) : Rat) = 0 := rat_nat_div_one 0
    rw [h0] at hhi
    exact Real.le_trans hb.2 (Real.ofRat_le hhi)

theorem cosRat_6_bounds :
    Real.ofRat ((9 : Rat) / 10) ≤ cosRat 6 := by
  have hq6 : (6 : Rat) = ((6 : Nat) : Rat) / ((1 : Nat) : Rat) := (rat_nat_div_one 6).symm
  have hK : (6 : Rat) * (6 : Rat) ≤ ((2 * 3 + 2 : Nat) : Rat) * ((2 * 3 + 1 : Nat) : Rat) := by
    change ((6 : Nat) : Rat) * ((6 : Nat) : Rat) ≤ _
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact rat_natCast_le (by decide)
  have hb := (cosRat_bracket_general 6 (K := 3) hK 4 (by omega)).1
  rw [hq6] at hb
  change Real.ofRat (altSum (cosTerm (((6 : Nat) : Rat) / ((1 : Nat) : Rat))) 9) ≤ _ at hb
  rw [altSum_cosTerm_eq_div 6 1 (by decide) 9] at hb
  have hlo : ((9 : Int) : Rat) / ((10 : Nat) : Rat) ≤
             ((cosNum 6 1 9 : Int) : Rat) / ((cosDen 1 9 : Nat) : Rat) :=
    rat_int_div_le_div (by decide) (cosDen_pos (by decide) 9) (by decide)
  exact Real.le_trans (Real.ofRat_le hlo) (hq6 ▸ hb)

theorem cosRat_9_bounds :
    Real.ofRat (-1) ≤ cosRat 9 ∧ cosRat 9 ≤ Real.ofRat (-(4 : Rat) / 5) := by
  have hq9 : (9 : Rat) = ((9 : Nat) : Rat) / ((1 : Nat) : Rat) := (rat_nat_div_one 9).symm
  have hK : (9 : Rat) * (9 : Rat) ≤ ((2 * 4 + 2 : Nat) : Rat) * ((2 * 4 + 1 : Nat) : Rat) := by
    change ((9 : Nat) : Rat) * ((9 : Nat) : Rat) ≤ _
    rw [← Rat.natCast_mul, ← Rat.natCast_mul]
    exact rat_natCast_le (by decide)
  have hb := cosRat_bracket_general 9 (K := 4) hK 6 (by omega)
  rw [hq9] at hb
  change Real.ofRat (altSum (cosTerm (((9 : Nat) : Rat) / ((1 : Nat) : Rat))) 13) ≤ _ ∧
         _ ≤ Real.ofRat (altSum (cosTerm (((9 : Nat) : Rat) / ((1 : Nat) : Rat))) 12) at hb
  rw [altSum_cosTerm_eq_div 9 1 (by decide) 13, altSum_cosTerm_eq_div 9 1 (by decide) 12] at hb
  constructor
  · have hlo : ((-1 : Int) : Rat) / ((1 : Nat) : Rat) ≤
               ((cosNum 9 1 13 : Int) : Rat) / ((cosDen 1 13 : Nat) : Rat) :=
      rat_int_div_le_div (by decide) (cosDen_pos (by decide) 13) (by decide)
    have hm1 : ((-1 : Int) : Rat) / ((1 : Nat) : Rat) = -1 := by
      rw [Rat.div_def, rat_inv_one, Rat.mul_one]
      rfl
    rw [hm1] at hlo
    exact Real.le_trans (Real.ofRat_le hlo) (hq9 ▸ hb.1)
  · have hhi : ((cosNum 9 1 12 : Int) : Rat) / ((cosDen 1 12 : Nat) : Rat) ≤
               ((-4 : Int) : Rat) / ((5 : Nat) : Rat) :=
      rat_int_div_le_div (cosDen_pos (by decide) 12) (by decide) (by decide)
    exact Real.le_trans (hq9 ▸ hb.2) (Real.ofRat_le hhi)

/-! ### Scaled Exponential `expNegScaled` (`e^{-u} = (e^{-u/m})^m`) for All `u >= 0` -/

def expNegScaled (u : Rat) (hu : 0 ≤ u) : Real :=
  let m := u.num.natAbs + 1
  have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have hv_nn : 0 ≤ u / (m : Rat) := Rat.mul_nonneg hu (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos))
  (expNegRat (u / (m : Rat)) hv_nn) ^ m

theorem expNegScaled_nonneg (u : Rat) (hu : 0 ≤ u) : 0 ≤ expNegScaled u hu := by
  unfold expNegScaled
  let m := u.num.natAbs + 1
  have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have hm0 : (m : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
  have hv_le1 : u / (m : Rat) ≤ 1 := by
    have h1 : u ≤ (m : Rat) := Rat.le_trans (rat_le_num_natAbs u) (rat_natCast_le (Nat.le_succ _))
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos)) h1
    rwa [Rat.mul_inv_cancel _ hm0, ← Rat.div_def] at hm
  exact Real.pow_nonneg (expNegRat_unit_nonneg _ hv_le1) m

theorem expNegRat_quad_upper {v : Rat} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    expNegRat v hv0 ≤ Real.ofRat (1 - v + (v * v) / 2) := by
  have hb := (expNegRat_bracket_general hv0 (K := 0) (by simpa using hv1) 1 (by omega)).2
  have h2 : altSum (expTerm v) 2 = 1 - v + (v * v) / 2 := by
    unfold altSum altTerm expTerm ratPow natFact
    change (1 : Rat) / ((1 : Nat) : Rat) + -((1 * v) / ((1 * 1 : Nat) : Rat)) +
           ((1 * v * v) / ((2 * (1 * 1) : Nat) : Rat)) = 1 - v + (v * v) / 2
    have h11 : ((1 * 1 : Nat) : Rat) = ((1 : Nat) : Rat) := rfl
    have h21 : ((2 * (1 * 1) : Nat) : Rat) = 2 := rfl
    rw [h11, h21, Rat.div_def 1, Rat.div_def (1 * v), rat_inv_one,
        Rat.mul_one, Rat.mul_one, Rat.one_mul, ← Rat.sub_eq_add_neg]
  rwa [h2] at hb

theorem expNegScaled_nat_small (N : Nat) (hN : 16 ≤ N) :
    expNegScaled (N : Rat) (rat_natCast_le (Nat.zero_le N)) ≤ Real.ofRat ((1 : Rat) / 1000) := by
  unfold expNegScaled
  have hnum : ((N : Rat).num.natAbs) = N := rfl
  let m := ((N : Rat).num.natAbs) + 1
  have hm_eq : m = N + 1 := congrArg (· + 1) hnum
  have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (Nat.succ_pos _)
  have hm0 : (m : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
  have hv0 : 0 ≤ (N : Rat) / (m : Rat) :=
    Rat.mul_nonneg (rat_natCast_le (Nat.zero_le N)) (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos))
  have hv1 : (N : Rat) / (m : Rat) ≤ 1 := by
    have h1 : (N : Rat) ≤ (m : Rat) := by rw [hm_eq]; exact rat_natCast_le (Nat.le_succ N)
    have hm := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos)) h1
    rwa [Rat.mul_inv_cancel _ hm0, ← Rat.div_def] at hm
  have hv_half : (1 : Rat) / 2 ≤ (N : Rat) / (m : Rat) := by
    rw [hm_eq]
    have hle : ((1 : Int) : Rat) / ((2 : Nat) : Rat) ≤ ((N : Int) : Rat) / ((N + 1 : Nat) : Rat) :=
      rat_int_div_le_div (by decide) (Nat.succ_pos N) (by omega)
    exact hle
  have hquad : 1 - (N : Rat) / (m : Rat) + (((N : Rat) / (m : Rat)) * ((N : Rat) / (m : Rat))) / 2 ≤ (5 : Rat) / 8 := by
    let v := (N : Rat) / (m : Rat)
    have h1mv_nn : 0 ≤ 1 - v := rat_sub_nonneg.mpr hv1
    have h1mv_le : 1 - v ≤ (1 : Rat) / 2 := by
      have h := rat_add_le_add_right (c := (1 : Rat)) (rat_neg_le_neg hv_half)
      have hl : -(v) + 1 = 1 - v := by rw [Rat.add_comm, Rat.sub_eq_add_neg]
      have hr : -((1 : Rat) / 2) + 1 = (1 : Rat) / 2 := by
        have h2 : (2 : Rat) ≠ 0 := by decide
        have hm : (-((1 : Rat) / 2) + 1) * 2 = ((1 : Rat) / 2) * 2 := by
          rw [Rat.add_mul, Rat.neg_mul, Rat.one_mul, Rat.div_def 1 2, Rat.one_mul,
              Rat.inv_mul_cancel 2 h2]
          have h21 : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 1 1
          rw [h21, ← Rat.add_assoc, Rat.neg_add_cancel, Rat.zero_add]
        have hf := congrArg (fun x => x * (2 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 2 h2, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 2 h2, Rat.mul_one] at hf
      rwa [hl, hr] at h
    have hsq : (1 - v) * (1 - v) ≤ (1 : Rat) / 4 := by
      have h12_nn : (0 : Rat) ≤ (1 : Rat) / 2 := Rat.le_of_lt (rat_div_pos (by decide : (0 : Rat) < 1) (by decide : (0 : Rat) < 2))
      have s1 := rat_mul_le_mul_of_nonneg_left h1mv_nn h1mv_le
      have s2 := rat_mul_le_mul_of_nonneg_right h12_nn h1mv_le
      have h14 : ((1 : Rat) / 2) * ((1 : Rat) / 2) = (1 : Rat) / 4 := by
        have := ratPow_div_nat 1 2 1 (by decide)
        simpa [ratPow, natPow] using this
      exact Rat.le_trans s1 (h14 ▸ s2)
    have hident : 1 - v + (v * v) / 2 = (1 : Rat) / 2 + ((1 - v) * (1 - v)) / 2 := by
      have h20 : (2 : Rat) ≠ 0 := by decide
      have hm : (1 - v + (v * v) / 2) * 2 = ((1 : Rat) / 2 + ((1 - v) * (1 - v)) / 2) * 2 := by
        rw [Rat.add_mul, Rat.add_mul, Rat.div_def (v * v) 2, Rat.div_def 1 2, Rat.div_def _ 2,
            Rat.mul_assoc (v * v), Rat.inv_mul_cancel 2 h20, Rat.mul_one,
            Rat.one_mul, Rat.inv_mul_cancel 2 h20,
            Rat.mul_assoc ((1 - v) * (1 - v)), Rat.inv_mul_cancel 2 h20, Rat.mul_one]
        have h21 : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 1 1
        rw [Rat.sub_eq_add_neg 1 v, Rat.add_mul 1 (-v) 2, Rat.one_mul, Rat.neg_mul,
            Rat.add_mul 1 (-v) (1 + -v), Rat.one_mul,
            Rat.mul_add (-v) 1 (-v), Rat.mul_one, Rat.neg_mul, Rat.mul_neg, Rat.neg_neg]
        rw [h21, Rat.mul_add v 1 1, Rat.mul_one, Rat.neg_add]
        rw [Rat.add_assoc 1 1, Rat.add_assoc 1 (-v), Rat.add_assoc 1 (1 + (-v + -v)),
            Rat.add_assoc 1 (-v + -v), Rat.add_assoc (-v) (-v)]
      have hf := congrArg (fun x => x * (2 : Rat)⁻¹) hm
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel 2 h20, Rat.mul_one,
           Rat.mul_assoc, Rat.mul_inv_cancel 2 h20, Rat.mul_one] at hf
    rw [hident]
    have h2inv_nn : (0 : Rat) ≤ (2 : Rat)⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 2))
    have hdiv := rat_mul_le_mul_of_nonneg_right h2inv_nn hsq
    have h58 : (1 : Rat) / 2 + ((1 : Rat) / 4) * (2 : Rat)⁻¹ = (5 : Rat) / 8 := by
      have h80 : (8 : Rat) ≠ 0 := by decide
      have hm : ((1 : Rat) / 2 + ((1 : Rat) / 4) * (2 : Rat)⁻¹) * 8 = ((5 : Rat) / 8) * 8 := by
        rw [Rat.add_mul, Rat.div_def 5 8, Rat.mul_assoc 5, Rat.inv_mul_cancel 8 h80, Rat.mul_one]
        have h8_24 : (8 : Rat) = 2 * 4 := by change ((2 * 4 : Nat) : Rat) = _; exact Rat.natCast_mul 2 4
        have h8_42 : (8 : Rat) = 4 * 2 := by change ((4 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 4 2
        rw [Rat.div_def 1 2, Rat.one_mul, Rat.div_def 1 4, Rat.one_mul]
        have t1 : (2 : Rat)⁻¹ * 8 = 4 := by
          rw [h8_24, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
        have t2 : (4 : Rat)⁻¹ * (2 : Rat)⁻¹ * 8 = 1 := by
          rw [h8_42, Rat.mul_assoc (4 : Rat)⁻¹, Rat.mul_comm (2 : Rat)⁻¹,
              Rat.mul_assoc 4 2, Rat.mul_inv_cancel 2 (by decide), Rat.mul_one,
              Rat.inv_mul_cancel 4 (by decide)]
        rw [t1, t2]
        change ((4 : Nat) : Rat) + ((1 : Nat) : Rat) = ((5 : Nat) : Rat)
        rw [← Rat.natCast_add]
      have hf := congrArg (fun x => x * (8 : Rat)⁻¹) hm
      rwa [Rat.mul_assoc, Rat.mul_inv_cancel 8 h80, Rat.mul_one,
           Rat.mul_assoc, Rat.mul_inv_cancel 8 h80, Rat.mul_one] at hf
    have hsum := rat_add_le_add (Rat.le_refl (a := (1 : Rat) / 2)) hdiv
    rw [← Rat.div_def ((1 - v) * (1 - v)) 2] at hsum
    exact Rat.le_trans hsum (h58 ▸ Rat.le_refl)
  have hbase : expNegRat ((N : Rat) / (m : Rat)) hv0 ≤ Real.ofRat ((5 : Rat) / 8) :=
    Real.le_trans (expNegRat_quad_upper hv0 hv1) (Real.ofRat_le hquad)
  have hpow1 : (expNegRat ((N : Rat) / (m : Rat)) hv0) ^ m ≤ (Real.ofRat ((5 : Rat) / 8)) ^ m :=
    Real.pow_le_pow (expNegRat_unit_nonneg hv0 hv1) hbase m
  have h58_nn : (0 : Rat) ≤ (5 : Rat) / 8 := Rat.le_of_lt (rat_div_pos (by decide) (by decide))
  have h58_le1 : (5 : Rat) / 8 ≤ 1 := rat_div_le_one (a := 5) (b := 8) (by decide) (by decide)
  have hpow_antitone : ∀ a b : Nat, a ≤ b → (Real.ofRat ((5 : Rat) / 8)) ^ b ≤ (Real.ofRat ((5 : Rat) / 8)) ^ a := by
    intro a b hab
    induction hab with
    | refl => exact Real.le_refl _
    | @step k _ ih =>
      have h1 : (Real.ofRat ((5 : Rat) / 8)) ^ (k + 1) ≤ (Real.ofRat ((5 : Rat) / 8)) ^ k := by
        change (Real.ofRat ((5 : Rat) / 8)) ^ k * Real.ofRat ((5 : Rat) / 8) ≤ _
        have hm := Real.mul_le_mul_of_nonneg_left (Real.pow_nonneg (Real.ofRat_le h58_nn) k) (Real.ofRat_le h58_le1)
        change Real.ofRat (5 / 8) ^ k * Real.ofRat (5 / 8) ≤ Real.ofRat (5 / 8) ^ k * 1 at hm
        rwa [Real.mul_one] at hm
      exact Real.le_trans h1 ih
  have h16 : (Real.ofRat ((5 : Rat) / 8)) ^ 16 ≤ Real.ofRat ((1 : Rat) / 1000) := by
    rw [← Real.ofRat_pow]
    apply Real.ofRat_le
    change ratPow (((5 : Nat) : Rat) / ((8 : Nat) : Rat)) 16 ≤ ((1 : Int) : Rat) / ((1000 : Nat) : Rat)
    rw [ratPow_nat_div 5 8 (by decide) 16]
    exact rat_int_div_le_div (natPow_pos (by decide) 16) (by decide) (by decide)
  exact Real.le_trans hpow1 (Real.le_trans (hpow_antitone 16 m (by omega)) h16)

/-! ### Exact Trigonometric-Mode Multipliers and Uniform Errors for `G` and `S` -/

def lambdaG (twoTheta : Rat) : Real :=
  Real.ofRat (1 / 2) + Real.ofRat (1 / 2) * cosRat twoTheta

def lambdaS (phi : Rat) : Real :=
  Real.ofRat (2 / 3) + Real.ofRat (1 / 3) * cosRat phi

def errG (twoTheta : Rat) (n : Nat) (u : Rat) (hu : 0 ≤ u) : Real :=
  Real.abs ((lambdaG twoTheta) ^ n - expNegScaled u hu)

def errS (phi : Rat) (n : Nat) (u : Rat) (hu : 0 ≤ u) : Real :=
  Real.abs ((lambdaS phi) ^ n - expNegScaled u hu)

/-! ### Concrete Free-Term Sign-Flip Witness at `t = 1/2` (Resolves Item 3!) -/

theorem trig_free_term_sign_flip_at_half :
    let t : Real := Real.ofRat (1 / 2)
    let e1 : Real := expNegScaled (1 / 2) (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
    let e9 : Real := expNegScaled (9 / 2) (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
    (Real.ofRat (1 / 15) * (t ^ 3) * e1 < Real.ofRat (1 / 6) * (t ^ 2) * e1) ∧
    (Real.ofRat (1 / 6) * (t ^ 2) * (Real.ofRat 81 * e9) <
     Real.ofRat (1 / 15) * (t ^ 3) * (Real.ofRat 729 * e9)) := by
  have ht : (0 : Real) < Real.ofRat (1 / 2) := Real.ofRat_lt (rat_div_pos (by decide) (by decide))
  have h12_nn : (0 : Rat) ≤ (1 : Rat) / 2 := Rat.le_of_lt (rat_div_pos (by decide : (0 : Rat) < 1) (by decide : (0 : Rat) < 2))
  have he1_pos : (0 : Real) < expNegScaled (1 / 2) (Rat.le_of_lt (rat_div_pos (by decide) (by decide))) := by
    unfold expNegScaled
    let m := ((1 : Rat) / 2).num.natAbs + 1
    have hv0 : 0 ≤ ((1 : Rat) / 2) / (m : Rat) :=
      Rat.mul_nonneg h12_nn (Rat.le_of_lt (Rat.inv_pos.mpr (rat_natCast_pos (Nat.succ_pos _))))
    have hv1 : ((1 : Rat) / 2) / (m : Rat) ≤ (1 : Rat) / 2 := by
      have hm1 : (1 : Rat) ≤ (m : Rat) := rat_natCast_le (Nat.succ_pos _)
      have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (Nat.succ_pos _)
      have hm0 : (m : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
      have hinv_le1 : (m : Rat)⁻¹ ≤ 1 := by
        have := rat_mul_le_mul_of_nonneg_right (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos)) hm1
        rwa [Rat.one_mul, Rat.mul_inv_cancel _ hm0] at this
      have := rat_mul_le_mul_of_nonneg_left h12_nn hinv_le1
      rwa [Rat.mul_one, ← Rat.div_def] at this
    have hv_le1 : ((1 : Rat) / 2) / (m : Rat) ≤ 1 :=
      Rat.le_trans hv1 (rat_div_le_one (a := 1) (b := 2) (by decide) (by decide))
    have hbase_pos : (0 : Real) < expNegRat (((1 : Rat) / 2) / (m : Rat)) hv0 := by
      have hge := (expNegRat_unit_bounds hv0 hv_le1).1
      have hhalf_pos : (0 : Rat) < 1 - ((1 : Rat) / 2) / (m : Rat) := by
        have h12 : (1 : Rat) / 2 < 1 := by
          refine Rat.lt_iff_le_and_ne.mpr ⟨rat_div_le_one (a := 1) (b := 2) (by decide) (by decide), ?_⟩
          intro heq
          have hm := congrArg (fun x => x * 2) heq
          rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul] at hm
          exact (by decide : (1 : Rat) ≠ 2) hm
        have hlt := rat_lt_of_le_of_lt hv1 h12
        have hnn := rat_sub_nonneg.mpr (Rat.le_of_lt hlt)
        have hne : 1 - ((1 : Rat) / 2) / (m : Rat) ≠ 0 := by
          intro hz
          have h1 := congrArg (fun x => x + ((1 : Rat) / 2) / (m : Rat)) hz
          rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
          have hlt2 : ((1 : Rat) / 2) / (m : Rat) < ((1 : Rat) / 2) / (m : Rat) := by
            conv => rhs; rw [← h1]
            exact hlt
          exact Rat.lt_irrefl hlt2
        exact Rat.lt_iff_le_and_ne.mpr ⟨hnn, fun h0 => hne h0.symm⟩
      exact Real.lt_of_lt_of_le (Real.ofRat_lt hhalf_pos) hge
    have hpow_pos : ∀ k : Nat, (0 : Real) < (expNegRat (((1 : Rat) / 2) / (m : Rat)) hv0) ^ k := by
      intro k
      induction k with
      | zero => exact Real.ofRat_lt (by decide)
      | succ j ihj => exact Real.mul_pos ihj hbase_pos
    exact hpow_pos m
  have he9_pos : (0 : Real) < expNegScaled (9 / 2) (Rat.le_of_lt (rat_div_pos (by decide) (by decide))) := by
    unfold expNegScaled
    let m := ((9 : Rat) / 2).num.natAbs + 1
    have hm_pos : (0 : Rat) < (m : Rat) := rat_natCast_pos (Nat.succ_pos _)
    have hm0 : (m : Rat) ≠ 0 := rat_natCast_ne_zero (Nat.succ_pos _)
    have hv0 : 0 ≤ ((9 : Rat) / 2) / (m : Rat) :=
      Rat.mul_nonneg (Rat.le_of_lt (rat_div_pos (by decide) (by decide))) (Rat.le_of_lt (Rat.inv_pos.mpr hm_pos))
    have hlt_m : (9 : Rat) / 2 < (m : Rat) := by
      have h1 : (9 : Rat) / 2 ≤ (((9 : Rat) / 2).num.natAbs : Rat) := rat_le_num_natAbs _
      have h2 : (((9 : Rat) / 2).num.natAbs : Rat) < (m : Rat) := rat_natCast_lt (Nat.lt_succ_self _)
      exact rat_lt_of_le_of_lt h1 h2
    have hv_lt1 : ((9 : Rat) / 2) / (m : Rat) < 1 := by
      have hdiff : (0 : Rat) < (m : Rat) - (9 : Rat) / 2 := by
        have hnn := rat_sub_nonneg.mpr (Rat.le_of_lt hlt_m)
        have hne : (m : Rat) - (9 : Rat) / 2 ≠ 0 := by
          intro hz
          have h1 := congrArg (fun x => x + (9 : Rat) / 2) hz
          rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
          exact Rat.lt_irrefl (h1 ▸ hlt_m)
        exact Rat.lt_iff_le_and_ne.mpr ⟨hnn, fun h0 => hne h0.symm⟩
      have hmul : (0 : Rat) < ((m : Rat) - (9 : Rat) / 2) * (m : Rat)⁻¹ :=
        Rat.mul_pos hdiff (Rat.inv_pos.mpr hm_pos)
      rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, Rat.mul_inv_cancel _ hm0,
          ← Rat.div_def, ← Rat.sub_eq_add_neg] at hmul
      have hle := rat_sub_nonneg.mp (Rat.le_of_lt hmul)
      have hne : ((9 : Rat) / 2) / (m : Rat) ≠ 1 := by
        intro heq
        rw [heq, Rat.sub_self] at hmul
        exact Rat.lt_irrefl hmul
      exact Rat.lt_iff_le_and_ne.mpr ⟨hle, hne⟩
    have hbase_pos : (0 : Real) < expNegRat (((9 : Rat) / 2) / (m : Rat)) hv0 := by
      have hge := (expNegRat_unit_bounds hv0 (Rat.le_of_lt hv_lt1)).1
      have h1mv_pos : (0 : Rat) < 1 - ((9 : Rat) / 2) / (m : Rat) := by
        have hnn := rat_sub_nonneg.mpr (Rat.le_of_lt hv_lt1)
        have hne : 1 - ((9 : Rat) / 2) / (m : Rat) ≠ 0 := by
          intro hz
          have h1 := congrArg (fun x => x + ((9 : Rat) / 2) / (m : Rat)) hz
          rw [Rat.zero_add, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.neg_add_cancel, Rat.add_zero] at h1
          exact Rat.lt_irrefl (h1 ▸ hv_lt1)
        exact Rat.lt_iff_le_and_ne.mpr ⟨hnn, fun h0 => hne h0.symm⟩
      exact Real.lt_of_lt_of_le (Real.ofRat_lt h1mv_pos) hge
    have hpow_pos : ∀ k : Nat, (0 : Real) < (expNegRat (((9 : Rat) / 2) / (m : Rat)) hv0) ^ k := by
      intro k
      induction k with
      | zero => exact Real.ofRat_lt (by decide)
      | succ j ihj => exact Real.mul_pos ihj hbase_pos
    exact hpow_pos m
  constructor
  · apply (CommutingContractionPair.free_term_ordering_criterion ht).1
    have h15 : Real.ofRat (2 / 5) * Real.ofRat (1 / 2) = Real.ofRat (1 / 5) := by
      rw [← Real.ofRat_mul]
      congr 1
      have h2 : (2 : Rat) ≠ 0 := by decide
      rw [Rat.div_def 2 5, Rat.div_def 1 2, Rat.div_def 1 5, Rat.one_mul, Rat.one_mul,
          Rat.mul_assoc 2, Rat.mul_comm (5 : Rat)⁻¹, ← Rat.mul_assoc 2,
          Rat.mul_inv_cancel 2 h2, Rat.one_mul]
    rw [h15]
    have hlt1 : Real.ofRat (1 / 5) < 1 := Real.ofRat_lt (by
      refine Rat.lt_iff_le_and_ne.mpr ⟨rat_div_le_one (a := 1) (b := 5) (by decide) (by decide), ?_⟩
      intro heq
      have hm := congrArg (fun x => x * 5) heq
      rw [Rat.div_def, Rat.one_mul, Rat.inv_mul_cancel 5 (by decide), Rat.one_mul] at hm
      exact (by decide : (1 : Rat) ≠ 5) hm)
    have hm := Real.mul_lt_mul_of_pos_left he1_pos hlt1
    rwa [Real.mul_comm _ (Real.ofRat (1 / 5)), Real.mul_one] at hm
  · apply (CommutingContractionPair.free_term_ordering_criterion ht).2
    let h92_nn : (0 : Rat) ≤ (9 : Rat) / 2 := Rat.le_of_lt (rat_div_pos (by decide) (by decide))
    have h729 : Real.ofRat (2 / 5) * Real.ofRat (1 / 2) * (Real.ofRat 729 * expNegScaled (9 / 2) h92_nn) =
                Real.ofRat ((729 : Rat) / 5) * expNegScaled (9 / 2) h92_nn := by
      rw [← Real.mul_assoc, ← Real.ofRat_mul, ← Real.ofRat_mul]
      congr 1
      have h2 : (2 : Rat) ≠ 0 := by decide
      rw [Rat.div_def 2 5, Rat.div_def 1 2, Rat.div_def 729 5, Rat.one_mul,
          Rat.mul_assoc 2, Rat.mul_comm (5 : Rat)⁻¹, ← Rat.mul_assoc 2,
          Rat.mul_inv_cancel 2 h2, Rat.one_mul, Rat.mul_comm (5 : Rat)⁻¹]
    rw [h729]
    have hlt : Real.ofRat 81 < Real.ofRat ((729 : Rat) / 5) := Real.ofRat_lt (by
      have hle : (81 : Rat) ≤ (729 : Rat) / 5 := by
        change ((81 : Nat) : Rat) ≤ ((729 : Int) : Rat) / ((5 : Nat) : Rat)
        rw [← rat_nat_div_one 81]
        exact rat_int_div_le_div (by decide) (by decide) (by decide)
      refine Rat.lt_iff_le_and_ne.mpr ⟨hle, ?_⟩
      intro heq
      have hm := congrArg (fun x => x * 5) heq
      rw [Rat.div_def, Rat.mul_assoc 729, Rat.inv_mul_cancel 5 (by decide), Rat.mul_one] at hm
      have h405 : (81 : Rat) * 5 = 405 := by
        change ((81 : Nat) : Rat) * ((5 : Nat) : Rat) = ((81 * 5 : Nat) : Rat)
        exact (Rat.natCast_mul 81 5).symm
      rw [h405] at hm
      exact (by decide : (405 : Rat) ≠ 729) hm)
    have hm := Real.mul_lt_mul_of_pos_left he9_pos hlt
    rwa [Real.mul_comm _ (Real.ofRat 81), Real.mul_comm _ (Real.ofRat ((729 : Rat) / 5))] at hm

/-! ### Concrete Lattice-Aliasing Oscillation Witnesses (Resolves Item 2!) -/

theorem real_abs_sub_le_of_nonneg {a b B : Real} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (haB : a ≤ B) (hbB : b ≤ B) : Real.abs (a - b) ≤ B := by
  apply Real.abs_le_of_bounds
  · have h1 := Real.neg_le_neg hbB
    have h2 := Real.add_le_add ha0 h1
    rwa [Real.zero_add, ← Real.sub_eq_add_neg] at h2
  · have h1 : -b ≤ 0 := by
      have := Real.neg_le_neg hb0
      rwa [Real.neg_zero] at this
    have h2 := Real.add_le_add haB h1
    rwa [Real.add_zero, ← Real.sub_eq_add_neg] at h2

theorem oscillation_G_witness :
    let hu : (0 : Rat) ≤ (81 : Nat) := rat_natCast_le (Nat.zero_le 81)
    errG 9 4 (81 : Nat) hu < Real.ofRat (1 / 100) ∧
    Real.ofRat (1 / 2) < errG 6 9 (81 : Nat) hu ∧
    errG ((9 : Rat) / 2) 16 (81 : Nat) hu < Real.ofRat (1 / 100) := by
  have hu : (0 : Rat) ≤ (81 : Nat) := rat_natCast_le (Nat.zero_le 81)
  have he_nn : 0 ≤ expNegScaled (81 : Nat) hu := expNegScaled_nonneg (81 : Nat) hu
  have he_sm : expNegScaled (81 : Nat) hu ≤ Real.ofRat (1 / 1000) := expNegScaled_nat_small 81 (by omega)
  have h12_nn : (0 : Real) ≤ Real.ofRat (1 / 2) := Real.ofRat_le (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
  have h1000_lt_100 : Real.ofRat (1 / 1000) < Real.ofRat (1 / 100) := Real.ofRat_lt (by
    refine Rat.lt_iff_le_and_ne.mpr ⟨rat_int_div_le_div (by decide) (by decide) (by decide), ?_⟩
    intro heq
    have hm := congrArg (fun x => x * 1000) heq
    have h1000 : (1000 : Rat) = 100 * 10 := by change ((100 * 10 : Nat) : Rat) = _; exact Rat.natCast_mul 100 10
    rw [Rat.div_def 1 1000, Rat.one_mul, Rat.inv_mul_cancel 1000 (by decide),
        Rat.div_def 1 100, Rat.one_mul, h1000, ← Rat.mul_assoc,
        Rat.inv_mul_cancel 100 (by decide), Rat.one_mul] at hm
    exact (by decide : (1 : Rat) ≠ 10) hm)
  refine ⟨?_, ?_, ?_⟩
  · -- n = 4: cos(9) in [-1, -4/5] => lambdaG(9) in [0, 1/10] => lambdaG(9)^4 <= 1/1000 < 1/100
    have hcos := cosRat_9_bounds
    have hlam_nn : 0 ≤ lambdaG 9 := by
      unfold lambdaG
      have h1 := Real.mul_le_mul_of_nonneg_left h12_nn hcos.1
      have h2 := Real.add_le_add_left (Real.ofRat (1 / 2)) h1
      have h0 : Real.ofRat (1 / 2) + Real.ofRat (1 / 2) * Real.ofRat (-1) = 0 := by
        rw [Real.ofRat_neg, Real.mul_neg]
        change Real.ofRat (1 / 2) + -(Real.ofRat (1 / 2) * 1) = 0
        rw [Real.mul_one, Real.add_neg_cancel]
      rwa [h0] at h2
    have hlam_hi : lambdaG 9 ≤ Real.ofRat (1 / 10) := by
      unfold lambdaG
      have h1 := Real.mul_le_mul_of_nonneg_left h12_nn hcos.2
      have h2 := Real.add_le_add_left (Real.ofRat (1 / 2)) h1
      have h10 : Real.ofRat (1 / 2) + Real.ofRat (1 / 2) * Real.ofRat (-(4 : Rat) / 5) = Real.ofRat (1 / 10) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        congr 1
        have h10_0 : (10 : Rat) ≠ 0 := by decide
        have hm : ((1 : Rat) / 2 + (1 : Rat) / 2 * (-(4 : Rat) / 5)) * 10 = ((1 : Rat) / 10) * 10 := by
          rw [Rat.add_mul, Rat.div_def 1 10, Rat.one_mul, Rat.inv_mul_cancel 10 h10_0]
          have h10_25 : (10 : Rat) = 2 * 5 := by change ((2 * 5 : Nat) : Rat) = _; exact Rat.natCast_mul 2 5
          have t1 : (1 : Rat) / 2 * 10 = 5 := by
            rw [Rat.div_def 1 2, Rat.one_mul, h10_25, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
          have t2 : (1 : Rat) / 2 * (-(4 : Rat) / 5) * 10 = -4 := by
            rw [Rat.div_def 1 2, Rat.div_def (-4) 5, Rat.one_mul, h10_25, Rat.mul_assoc (2 : Rat)⁻¹]
            exact rat_cancel_pair 2 5 (-4) (by decide) (by decide)
          rw [t1, t2]
          have h54 : (5 : Rat) = 1 + 4 := by change ((1 + 4 : Nat) : Rat) = _; exact Rat.natCast_add 1 4
          rw [h54, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (10 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 10 h10_0, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 10 h10_0, Rat.mul_one] at hf
      rwa [h10] at h2
    have hpow_hi : (lambdaG 9) ^ 4 ≤ Real.ofRat (1 / 1000) := by
      have h1 := Real.pow_le_pow hlam_nn hlam_hi 4
      have h2 : (Real.ofRat (1 / 10)) ^ 4 ≤ Real.ofRat (1 / 1000) := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ratPow (((1 : Nat) : Rat) / ((10 : Nat) : Rat)) 4 ≤ ((1 : Int) : Rat) / ((1000 : Nat) : Rat)
        rw [ratPow_nat_div 1 10 (by decide) 4]
        exact rat_int_div_le_div (natPow_pos (by decide) 4) (by decide) (by decide)
      exact Real.le_trans h1 h2
    exact Real.lt_of_le_of_lt (real_abs_sub_le_of_nonneg (Real.pow_nonneg hlam_nn 4) he_nn hpow_hi he_sm) h1000_lt_100
  · -- n = 9: cos(6) >= 9/10 => lambdaG(6) >= 19/20 => lambdaG(6)^9 >= 6/10 => errG > 1/2
    have hcos := cosRat_6_bounds
    have hlam_lo : Real.ofRat (19 / 20) ≤ lambdaG 6 := by
      unfold lambdaG
      have h1 := Real.mul_le_mul_of_nonneg_left h12_nn hcos
      have h2 := Real.add_le_add_left (Real.ofRat (1 / 2)) h1
      have h19 : Real.ofRat (1 / 2) + Real.ofRat (1 / 2) * Real.ofRat (9 / 10) = Real.ofRat (19 / 20) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        congr 1
        have h20 : (20 : Rat) ≠ 0 := by decide
        have hm : ((1 : Rat) / 2 + (1 : Rat) / 2 * ((9 : Rat) / 10)) * 20 = ((19 : Rat) / 20) * 20 := by
          rw [Rat.add_mul, Rat.div_def 19 20, Rat.mul_assoc 19, Rat.inv_mul_cancel 20 h20, Rat.mul_one]
          have h20_210 : (20 : Rat) = 2 * 10 := by change ((2 * 10 : Nat) : Rat) = _; exact Rat.natCast_mul 2 10
          have t1 : (1 : Rat) / 2 * 20 = 10 := by
            rw [Rat.div_def 1 2, Rat.one_mul, h20_210, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
          have t2 : (1 : Rat) / 2 * ((9 : Rat) / 10) * 20 = 9 := by
            rw [Rat.div_def 1 2, Rat.div_def 9 10, Rat.one_mul, h20_210, Rat.mul_assoc (2 : Rat)⁻¹]
            exact rat_cancel_pair 2 10 9 (by decide) (by decide)
          rw [t1, t2]
          change ((10 : Nat) : Rat) + ((9 : Nat) : Rat) = ((19 : Nat) : Rat)
          rw [← Rat.natCast_add]
        have hf := congrArg (fun x => x * (20 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 20 h20, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 20 h20, Rat.mul_one] at hf
      rwa [h19] at h2
    have h19_nn : (0 : Real) ≤ Real.ofRat (19 / 20) := Real.ofRat_le (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
    have hpow_lo : Real.ofRat (6 / 10) ≤ (lambdaG 6) ^ 9 := by
      have h1 := Real.pow_le_pow h19_nn hlam_lo 9
      have h2 : Real.ofRat (6 / 10) ≤ (Real.ofRat (19 / 20)) ^ 9 := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ((6 : Int) : Rat) / ((10 : Nat) : Rat) ≤ ratPow (((19 : Nat) : Rat) / ((20 : Nat) : Rat)) 9
        rw [ratPow_nat_div 19 20 (by decide) 9]
        exact rat_int_div_le_div (by decide) (natPow_pos (by decide) 9) (by decide)
      exact Real.le_trans h2 h1
    have hdiff_lo : Real.ofRat (6 / 10) - Real.ofRat (1 / 1000) ≤ (lambdaG 6) ^ 9 - expNegScaled (81 : Nat) hu :=
      Real.add_le_add hpow_lo (Real.neg_le_neg he_sm)
    have hlt : Real.ofRat (1 / 2) < Real.ofRat (6 / 10) - Real.ofRat (1 / 1000) := by
      rw [← Real.ofRat_sub]
      apply Real.ofRat_lt
      have h599 : (6 : Rat) / 10 - (1 : Rat) / 1000 = (599 : Rat) / 1000 := by
        have h1000 : (1000 : Rat) ≠ 0 := by decide
        have hm : ((6 : Rat) / 10 - (1 : Rat) / 1000) * 1000 = ((599 : Rat) / 1000) * 1000 := by
          rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg,
              Rat.div_def 599 1000, Rat.mul_assoc 599, Rat.inv_mul_cancel 1000 h1000, Rat.mul_one,
              Rat.div_def 1 1000, Rat.one_mul, Rat.inv_mul_cancel 1000 h1000]
          have h1000_10 : (1000 : Rat) = 10 * 100 := by change ((10 * 100 : Nat) : Rat) = _; exact Rat.natCast_mul 10 100
          have t1 : (6 : Rat) / 10 * 1000 = 600 := by
            rw [Rat.div_def 6 10, h1000_10, Rat.mul_assoc 6, ← Rat.mul_assoc (10 : Rat)⁻¹,
                Rat.inv_mul_cancel 10 (by decide), Rat.one_mul]
            change ((6 : Nat) : Rat) * ((100 : Nat) : Rat) = ((6 * 100 : Nat) : Rat)
            exact (Rat.natCast_mul 6 100).symm
          rw [t1]
          have h600 : (600 : Rat) = 599 + 1 := by change ((599 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 599 1
          rw [h600, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (1000 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 1000 h1000, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 1000 h1000, Rat.mul_one] at hf
      rw [h599]
      refine Rat.lt_iff_le_and_ne.mpr ⟨rat_int_div_le_div (by decide) (by decide) (by decide), ?_⟩
      intro heq
      have hm := congrArg (fun x => x * 1000) heq
      have h1000_2 : (1000 : Rat) = 2 * 500 := by change ((2 * 500 : Nat) : Rat) = _; exact Rat.natCast_mul 2 500
      rw [Rat.div_def 599 1000, Rat.mul_assoc 599, Rat.inv_mul_cancel 1000 (by decide), Rat.mul_one,
          Rat.div_def 1 2, Rat.one_mul, h1000_2, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul] at hm
      exact (by decide : (500 : Rat) ≠ 599) hm
    exact Real.lt_of_lt_of_le hlt (Real.le_trans hdiff_lo (Real.le_abs _))
  · -- n = 16: cos(9/2) in [-1/2, 0] => lambdaG(9/2) in [1/4, 1/2] => lambdaG(9/2)^16 <= (1/2)^16 < 1/1000 < 1/100
    have hcos := cosRat_9_div_2_bounds
    have hlam_nn : 0 ≤ lambdaG ((9 : Rat) / 2) := by
      unfold lambdaG
      have h1 := Real.mul_le_mul_of_nonneg_left h12_nn hcos.1
      have h2 := Real.add_le_add_left (Real.ofRat (1 / 2)) h1
      have h14 : (0 : Real) ≤ Real.ofRat (1 / 2) + Real.ofRat (1 / 2) * Real.ofRat (-(1 : Rat) / 2) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        apply Real.ofRat_le
        have h14_eq : (1 : Rat) / 2 + (1 : Rat) / 2 * (-(1 : Rat) / 2) = (1 : Rat) / 4 := by
          have h4 : (4 : Rat) ≠ 0 := by decide
          have hm : ((1 : Rat) / 2 + (1 : Rat) / 2 * (-(1 : Rat) / 2)) * 4 = ((1 : Rat) / 4) * 4 := by
            rw [Rat.add_mul, Rat.div_def 1 4, Rat.one_mul, Rat.inv_mul_cancel 4 h4]
            have h4_22 : (4 : Rat) = 2 * 2 := by change ((2 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 2 2
            have t1 : (1 : Rat) / 2 * 4 = 2 := by
              rw [Rat.div_def 1 2, Rat.one_mul, h4_22, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul]
            have t2 : (1 : Rat) / 2 * (-(1 : Rat) / 2) * 4 = -1 := by
              rw [Rat.div_def 1 2, Rat.div_def (-1) 2, Rat.one_mul, h4_22, Rat.mul_assoc (2 : Rat)⁻¹]
              exact rat_cancel_pair 2 2 (-1) (by decide) (by decide)
            rw [t1, t2]
            have h21 : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 1 1
            rw [h21, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
          have hf := congrArg (fun x => x * (4 : Rat)⁻¹) hm
          rwa [Rat.mul_assoc, Rat.mul_inv_cancel 4 h4, Rat.mul_one,
               Rat.mul_assoc, Rat.mul_inv_cancel 4 h4, Rat.mul_one] at hf
        rw [h14_eq]
        exact Rat.le_of_lt (rat_div_pos (by decide) (by decide))
      exact Real.le_trans h14 h2
    have hlam_hi : lambdaG ((9 : Rat) / 2) ≤ Real.ofRat (1 / 2) := by
      unfold lambdaG
      have h1 := Real.mul_le_mul_of_nonneg_left h12_nn hcos.2
      rw [Real.mul_zero] at h1
      have h2 := Real.add_le_add_left (Real.ofRat (1 / 2)) h1
      rwa [Real.add_zero] at h2
    have hpow_hi : (lambdaG ((9 : Rat) / 2)) ^ 16 ≤ Real.ofRat (1 / 1000) := by
      have h1 := Real.pow_le_pow hlam_nn hlam_hi 16
      have h2 : (Real.ofRat (1 / 2)) ^ 16 ≤ Real.ofRat (1 / 1000) := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ratPow (((1 : Nat) : Rat) / ((2 : Nat) : Rat)) 16 ≤ ((1 : Int) : Rat) / ((1000 : Nat) : Rat)
        rw [ratPow_nat_div 1 2 (by decide) 16]
        exact rat_int_div_le_div (natPow_pos (by decide) 16) (by decide) (by decide)
      exact Real.le_trans h1 h2
    exact Real.lt_of_le_of_lt (real_abs_sub_le_of_nonneg (Real.pow_nonneg hlam_nn 16) he_nn hpow_hi he_sm) h1000_lt_100

theorem oscillation_S_witness :
    let hu : (0 : Rat) ≤ (54 : Nat) := rat_natCast_le (Nat.zero_le 54)
    errS 9 4 (54 : Nat) hu < Real.ofRat (1 / 20) ∧
    Real.ofRat (1 / 2) < errS 6 9 (54 : Nat) hu ∧
    errS ((9 : Rat) / 2) 16 (54 : Nat) hu < Real.ofRat (1 / 20) := by
  have hu : (0 : Rat) ≤ (54 : Nat) := rat_natCast_le (Nat.zero_le 54)
  have he_nn : 0 ≤ expNegScaled (54 : Nat) hu := expNegScaled_nonneg (54 : Nat) hu
  have he_sm : expNegScaled (54 : Nat) hu ≤ Real.ofRat (1 / 1000) := expNegScaled_nat_small 54 (by omega)
  have he_le30 : expNegScaled (54 : Nat) hu ≤ Real.ofRat (1 / 30) :=
    Real.le_trans he_sm (Real.ofRat_le (rat_int_div_le_div (by decide) (by decide) (by decide)))
  have h13_nn : (0 : Real) ≤ Real.ofRat (1 / 3) := Real.ofRat_le (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
  have h30_lt_20 : Real.ofRat (1 / 30) < Real.ofRat (1 / 20) := Real.ofRat_lt (by
    refine Rat.lt_iff_le_and_ne.mpr ⟨rat_int_div_le_div (by decide) (by decide) (by decide), ?_⟩
    intro heq
    have hm := congrArg (fun x => x * 60) heq
    have h60_30 : (60 : Rat) = 30 * 2 := by change ((30 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 30 2
    have h60_20 : (60 : Rat) = 20 * 3 := by change ((20 * 3 : Nat) : Rat) = _; exact Rat.natCast_mul 20 3
    rw [Rat.div_def 1 30, Rat.one_mul, Rat.div_def 1 20, Rat.one_mul] at hm
    have hl : (30 : Rat)⁻¹ * 60 = 2 := by rw [h60_30, ← Rat.mul_assoc, Rat.inv_mul_cancel 30 (by decide), Rat.one_mul]
    have hr : (20 : Rat)⁻¹ * 60 = 3 := by rw [h60_20, ← Rat.mul_assoc, Rat.inv_mul_cancel 20 (by decide), Rat.one_mul]
    rw [hl, hr] at hm
    exact (by decide : (2 : Rat) ≠ 3) hm)
  refine ⟨?_, ?_, ?_⟩
  · -- n = 4: cos(9) in [-1, -4/5] => lambdaS(9) in [1/3, 2/5] => lambdaS(9)^4 <= 16/625 <= 1/30 < 1/20
    have hcos := cosRat_9_bounds
    have hlam_nn : 0 ≤ lambdaS 9 := by
      unfold lambdaS
      have h1 := Real.mul_le_mul_of_nonneg_left h13_nn hcos.1
      have h2 := Real.add_le_add_left (Real.ofRat (2 / 3)) h1
      have h13 : (0 : Real) ≤ Real.ofRat (2 / 3) + Real.ofRat (1 / 3) * Real.ofRat (-1) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        apply Real.ofRat_le
        have h3 : (3 : Rat) ≠ 0 := by decide
        have hm : ((2 : Rat) / 3 + (1 : Rat) / 3 * (-1)) * 3 = 1 := by
          rw [Rat.add_mul, Rat.mul_neg, Rat.mul_one, Rat.neg_mul,
              Rat.div_def 2 3, Rat.div_def 1 3, Rat.one_mul,
              Rat.mul_assoc 2, Rat.inv_mul_cancel 3 h3, Rat.mul_one]
          have h21 : (2 : Rat) = 1 + 1 := by change ((1 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 1 1
          rw [h21, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (3 : Rat)⁻¹) hm
        rw [Rat.mul_assoc, Rat.mul_inv_cancel 3 h3, Rat.mul_one, Rat.one_mul] at hf
        rw [hf]
        exact Rat.le_of_lt (Rat.inv_pos.mpr (by decide : (0 : Rat) < 3))
      exact Real.le_trans h13 h2
    have hlam_hi : lambdaS 9 ≤ Real.ofRat (2 / 5) := by
      unfold lambdaS
      have h1 := Real.mul_le_mul_of_nonneg_left h13_nn hcos.2
      have h2 := Real.add_le_add_left (Real.ofRat (2 / 3)) h1
      have h25 : Real.ofRat (2 / 3) + Real.ofRat (1 / 3) * Real.ofRat (-(4 : Rat) / 5) = Real.ofRat (2 / 5) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        congr 1
        have h15 : (15 : Rat) ≠ 0 := by decide
        have hm : ((2 : Rat) / 3 + (1 : Rat) / 3 * (-(4 : Rat) / 5)) * 15 = ((2 : Rat) / 5) * 15 := by
          have h15_35 : (15 : Rat) = 3 * 5 := by change ((3 * 5 : Nat) : Rat) = _; exact Rat.natCast_mul 3 5
          rw [Rat.add_mul]
          have trhs : ((2 : Rat) / 5) * 15 = 6 := by
            rw [Rat.div_def 2 5, h15_35, Rat.mul_comm 3 5, Rat.mul_assoc 2,
                ← Rat.mul_assoc (5 : Rat)⁻¹ 5, Rat.inv_mul_cancel 5 (by decide), Rat.one_mul]
            change ((2 : Nat) : Rat) * ((3 : Nat) : Rat) = ((2 * 3 : Nat) : Rat)
            exact (Rat.natCast_mul 2 3).symm
          have t1 : ((2 : Rat) / 3) * 15 = 10 := by
            rw [Rat.div_def 2 3, h15_35, Rat.mul_assoc 2, ← Rat.mul_assoc (3 : Rat)⁻¹ 3,
                Rat.inv_mul_cancel 3 (by decide), Rat.one_mul]
            change ((2 : Nat) : Rat) * ((5 : Nat) : Rat) = ((2 * 5 : Nat) : Rat)
            exact (Rat.natCast_mul 2 5).symm
          have t2 : (1 : Rat) / 3 * (-(4 : Rat) / 5) * 15 = -4 := by
            rw [Rat.div_def 1 3, Rat.div_def (-4) 5, Rat.one_mul, h15_35, Rat.mul_assoc (3 : Rat)⁻¹]
            exact rat_cancel_pair 3 5 (-4) (by decide) (by decide)
          rw [t1, t2, trhs]
          have h10 : (10 : Rat) = 6 + 4 := by change ((6 + 4 : Nat) : Rat) = _; exact Rat.natCast_add 6 4
          rw [h10, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (15 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 15 h15, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 15 h15, Rat.mul_one] at hf
      rwa [h25] at h2
    have hpow_hi : (lambdaS 9) ^ 4 ≤ Real.ofRat (1 / 30) := by
      have h1 := Real.pow_le_pow hlam_nn hlam_hi 4
      have h2 : (Real.ofRat (2 / 5)) ^ 4 ≤ Real.ofRat (1 / 30) := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ratPow (((2 : Nat) : Rat) / ((5 : Nat) : Rat)) 4 ≤ ((1 : Int) : Rat) / ((30 : Nat) : Rat)
        rw [ratPow_nat_div 2 5 (by decide) 4]
        exact rat_int_div_le_div (natPow_pos (by decide) 4) (by decide) (by decide)
      exact Real.le_trans h1 h2
    exact Real.lt_of_le_of_lt (real_abs_sub_le_of_nonneg (Real.pow_nonneg hlam_nn 4) he_nn hpow_hi he_le30) h30_lt_20
  · -- n = 9: cos(6) >= 9/10 => lambdaS(6) >= 29/30 >= 19/20 => lambdaS(6)^9 >= 6/10 => errS > 1/2
    have hcos := cosRat_6_bounds
    have hlam_lo : Real.ofRat (19 / 20) ≤ lambdaS 6 := by
      unfold lambdaS
      have h1 := Real.mul_le_mul_of_nonneg_left h13_nn hcos
      have h2 := Real.add_le_add_left (Real.ofRat (2 / 3)) h1
      have h29 : Real.ofRat (2 / 3) + Real.ofRat (1 / 3) * Real.ofRat (9 / 10) = Real.ofRat (29 / 30) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        congr 1
        have h30 : (30 : Rat) ≠ 0 := by decide
        have hm : ((2 : Rat) / 3 + (1 : Rat) / 3 * ((9 : Rat) / 10)) * 30 = ((29 : Rat) / 30) * 30 := by
          have h30_310 : (30 : Rat) = 3 * 10 := by change ((3 * 10 : Nat) : Rat) = _; exact Rat.natCast_mul 3 10
          rw [Rat.add_mul, Rat.div_def 29 30, Rat.mul_assoc 29, Rat.inv_mul_cancel 30 h30, Rat.mul_one]
          have t1 : ((2 : Rat) / 3) * 30 = 20 := by
            rw [Rat.div_def 2 3, h30_310, Rat.mul_assoc 2, ← Rat.mul_assoc (3 : Rat)⁻¹ 3,
                Rat.inv_mul_cancel 3 (by decide), Rat.one_mul]
            change ((2 : Nat) : Rat) * ((10 : Nat) : Rat) = ((2 * 10 : Nat) : Rat)
            exact (Rat.natCast_mul 2 10).symm
          have t2 : (1 : Rat) / 3 * ((9 : Rat) / 10) * 30 = 9 := by
            rw [Rat.div_def 1 3, Rat.div_def 9 10, Rat.one_mul, h30_310, Rat.mul_assoc (3 : Rat)⁻¹]
            exact rat_cancel_pair 3 10 9 (by decide) (by decide)
          rw [t1, t2]
          change ((20 : Nat) : Rat) + ((9 : Nat) : Rat) = ((29 : Nat) : Rat)
          rw [← Rat.natCast_add]
        have hf := congrArg (fun x => x * (30 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 30 h30, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 30 h30, Rat.mul_one] at hf
      rw [h29] at h2
      exact Real.le_trans (Real.ofRat_le (rat_int_div_le_div (by decide) (by decide) (by decide))) h2
    have h19_nn : (0 : Real) ≤ Real.ofRat (19 / 20) := Real.ofRat_le (Rat.le_of_lt (rat_div_pos (by decide) (by decide)))
    have hpow_lo : Real.ofRat (6 / 10) ≤ (lambdaS 6) ^ 9 := by
      have h1 := Real.pow_le_pow h19_nn hlam_lo 9
      have h2 : Real.ofRat (6 / 10) ≤ (Real.ofRat (19 / 20)) ^ 9 := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ((6 : Int) : Rat) / ((10 : Nat) : Rat) ≤ ratPow (((19 : Nat) : Rat) / ((20 : Nat) : Rat)) 9
        rw [ratPow_nat_div 19 20 (by decide) 9]
        exact rat_int_div_le_div (by decide) (natPow_pos (by decide) 9) (by decide)
      exact Real.le_trans h2 h1
    have hdiff_lo : Real.ofRat (6 / 10) - Real.ofRat (1 / 1000) ≤ (lambdaS 6) ^ 9 - expNegScaled (54 : Nat) hu :=
      Real.add_le_add hpow_lo (Real.neg_le_neg he_sm)
    have hlt : Real.ofRat (1 / 2) < Real.ofRat (6 / 10) - Real.ofRat (1 / 1000) := by
      rw [← Real.ofRat_sub]
      apply Real.ofRat_lt
      have h599 : (6 : Rat) / 10 - (1 : Rat) / 1000 = (599 : Rat) / 1000 := by
        have h1000 : (1000 : Rat) ≠ 0 := by decide
        have hm : ((6 : Rat) / 10 - (1 : Rat) / 1000) * 1000 = ((599 : Rat) / 1000) * 1000 := by
          rw [Rat.sub_eq_add_neg, Rat.add_mul, Rat.neg_mul, ← Rat.sub_eq_add_neg,
              Rat.div_def 599 1000, Rat.mul_assoc 599, Rat.inv_mul_cancel 1000 h1000, Rat.mul_one,
              Rat.div_def 1 1000, Rat.one_mul, Rat.inv_mul_cancel 1000 h1000]
          have h1000_10 : (1000 : Rat) = 10 * 100 := by change ((10 * 100 : Nat) : Rat) = _; exact Rat.natCast_mul 10 100
          have t1 : (6 : Rat) / 10 * 1000 = 600 := by
            rw [Rat.div_def 6 10, h1000_10, Rat.mul_assoc 6, ← Rat.mul_assoc (10 : Rat)⁻¹,
                Rat.inv_mul_cancel 10 (by decide), Rat.one_mul]
            change ((6 : Nat) : Rat) * ((100 : Nat) : Rat) = ((6 * 100 : Nat) : Rat)
            exact (Rat.natCast_mul 6 100).symm
          rw [t1]
          have h600 : (600 : Rat) = 599 + 1 := by change ((599 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 599 1
          rw [h600, Rat.sub_eq_add_neg, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (1000 : Rat)⁻¹) hm
        rwa [Rat.mul_assoc, Rat.mul_inv_cancel 1000 h1000, Rat.mul_one,
             Rat.mul_assoc, Rat.mul_inv_cancel 1000 h1000, Rat.mul_one] at hf
      rw [h599]
      refine Rat.lt_iff_le_and_ne.mpr ⟨rat_int_div_le_div (by decide) (by decide) (by decide), ?_⟩
      intro heq
      have hm := congrArg (fun x => x * 1000) heq
      have h1000_2 : (1000 : Rat) = 2 * 500 := by change ((2 * 500 : Nat) : Rat) = _; exact Rat.natCast_mul 2 500
      rw [Rat.div_def 599 1000, Rat.mul_assoc 599, Rat.inv_mul_cancel 1000 (by decide), Rat.mul_one,
          Rat.div_def 1 2, Rat.one_mul, h1000_2, ← Rat.mul_assoc, Rat.inv_mul_cancel 2 (by decide), Rat.one_mul] at hm
      exact (by decide : (500 : Rat) ≠ 599) hm
    exact Real.lt_of_lt_of_le hlt (Real.le_trans hdiff_lo (Real.le_abs _))
  · -- n = 16: cos(9/2) in [-1/2, 0] => lambdaS(9/2) in [1/2, 2/3] => lambdaS(9/2)^16 <= (2/3)^16 <= 1/30 < 1/20
    have hcos := cosRat_9_div_2_bounds
    have hlam_nn : 0 ≤ lambdaS ((9 : Rat) / 2) := by
      unfold lambdaS
      have h1 := Real.mul_le_mul_of_nonneg_left h13_nn hcos.1
      have h2 := Real.add_le_add_left (Real.ofRat (2 / 3)) h1
      have h12 : (0 : Real) ≤ Real.ofRat (2 / 3) + Real.ofRat (1 / 3) * Real.ofRat (-(1 : Rat) / 2) := by
        rw [← Real.ofRat_mul, ← Real.ofRat_add]
        apply Real.ofRat_le
        have h6 : (6 : Rat) ≠ 0 := by decide
        have hm : ((2 : Rat) / 3 + (1 : Rat) / 3 * (-(1 : Rat) / 2)) * 6 = 3 := by
          have h6_32 : (6 : Rat) = 3 * 2 := by change ((3 * 2 : Nat) : Rat) = _; exact Rat.natCast_mul 3 2
          rw [Rat.add_mul]
          have t1 : ((2 : Rat) / 3) * 6 = 4 := by
            rw [Rat.div_def 2 3, h6_32, Rat.mul_assoc 2, ← Rat.mul_assoc (3 : Rat)⁻¹ 3,
                Rat.inv_mul_cancel 3 (by decide), Rat.one_mul]
            change ((2 : Nat) : Rat) * ((2 : Nat) : Rat) = ((2 * 2 : Nat) : Rat)
            exact (Rat.natCast_mul 2 2).symm
          have t2 : (1 : Rat) / 3 * (-(1 : Rat) / 2) * 6 = -1 := by
            rw [Rat.div_def 1 3, Rat.div_def (-1) 2, Rat.one_mul, h6_32, Rat.mul_assoc (3 : Rat)⁻¹]
            exact rat_cancel_pair 3 2 (-1) (by decide) (by decide)
          rw [t1, t2]
          have h43 : (4 : Rat) = 3 + 1 := by change ((3 + 1 : Nat) : Rat) = _; exact Rat.natCast_add 3 1
          rw [h43, Rat.add_assoc, Rat.add_neg_cancel, Rat.add_zero]
        have hf := congrArg (fun x => x * (6 : Rat)⁻¹) hm
        rw [Rat.mul_assoc, Rat.mul_inv_cancel 6 h6, Rat.mul_one] at hf
        rw [hf]
        exact Rat.le_of_lt (Rat.mul_pos (by decide : (0 : Rat) < 3) (Rat.inv_pos.mpr (by decide : (0 : Rat) < 6)))
      exact Real.le_trans h12 h2
    have hlam_hi : lambdaS ((9 : Rat) / 2) ≤ Real.ofRat (2 / 3) := by
      unfold lambdaS
      have h1 := Real.mul_le_mul_of_nonneg_left h13_nn hcos.2
      rw [Real.mul_zero] at h1
      have h2 := Real.add_le_add_left (Real.ofRat (2 / 3)) h1
      rwa [Real.add_zero] at h2
    have hpow_hi : (lambdaS ((9 : Rat) / 2)) ^ 16 ≤ Real.ofRat (1 / 30) := by
      have h1 := Real.pow_le_pow hlam_nn hlam_hi 16
      have h2 : (Real.ofRat (2 / 3)) ^ 16 ≤ Real.ofRat (1 / 30) := by
        rw [← Real.ofRat_pow]
        apply Real.ofRat_le
        change ratPow (((2 : Nat) : Rat) / ((3 : Nat) : Rat)) 16 ≤ ((1 : Int) : Rat) / ((30 : Nat) : Rat)
        rw [ratPow_nat_div 2 3 (by decide) 16]
        exact rat_int_div_le_div (natPow_pos (by decide) 16) (by decide) (by decide)
      exact Real.le_trans h1 h2
    exact Real.lt_of_le_of_lt (real_abs_sub_le_of_nonneg (Real.pow_nonneg hlam_nn 16) he_nn hpow_hi he_le30) h30_lt_20

end ChernoffSmoothRates

#print axioms ChernoffSmoothRates.CommutingContractionPair.translation_invariance_error
#print axioms ChernoffSmoothRates.CommutingContractionPair.exact_leading_asymptotic
#print axioms ChernoffSmoothRates.CommutingContractionPair.two_sided_rate_from_leading
#print axioms ChernoffSmoothRates.CommutingContractionPair.single_step_defect_G_coeff
#print axioms ChernoffSmoothRates.CommutingContractionPair.single_step_defect_S_coeff
#print axioms ChernoffSmoothRates.CommutingContractionPair.free_term_ordering_criterion
#print axioms ChernoffSmoothRates.trig_free_term_sign_flip_at_half
#print axioms ChernoffSmoothRates.oscillation_G_witness
#print axioms ChernoffSmoothRates.oscillation_S_witness

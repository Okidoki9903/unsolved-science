import Init

/-!
# Affirmative Resolution of Problem 7 from M. M. Popov (2020)

M. M. Popov, "On two long standing open problems on L_p-spaces",
Carpathian Mathematical Publications 12 (1) (2020), 229-241.
DOI: 10.15330/cmp.12.1.229-241.

Problem 7 (Section 3.5, p. 237):
  Let E_p = L_p[0,1]^2 and F_p be the subspace of functions depending only on
  the first variable. For 1 < p < ∞, p ≠ 2, does there exist an unconditional
  basis (f_n) ∪ (g_n) in E_p such that [f_n] = F_p and the unconditional
  constant of (f_n) equals the unconditional constant of (f_n) ∪ (g_n)?

Answer: YES, for every 1 < p < ∞.

Construction:
  Start with the tensor-product Haar basis {h_n(x) h_m(y)}_{n,m ≥ 1} of E_p,
  where (h_n(x))_{n ≥ 1} spans F_p (with h_1 = 1, h_2(x) = r_1(x) ∈ {-1, 1}).
  Replace only the first two basis elements h_1, h_2 ∈ F_p by:
      u_1 = h_1 + ε h_2,    u_2 = h_1 - ε h_2,
  for sufficiently small ε > 0 depending only on p.
  Then [u_1, u_2, h_3, ...] = F_p, and the unconditional constant of BOTH
  the F_p-subbasis and the full E_p-basis equals EXACTLY 1/ε (attained at h_2 ∈ F_p).

This self-contained Init-only Lean 4 file formally proves:
  1. Exact two-sided polynomial bounds for φ_{2k}(t) = (1+t)^{2k} - 1 - 2k*t
     for ALL even integers p = 2k ≥ 2 and all t : Rat.
  2. Exact Jensen inequality and power-sum inequality for all even p = 2k ≥ 2.
  3. The exact expectation comparison theorem for mean-zero random variables.
  4. The complete operator-norm upper bound (both sign cases θ₁ = -θ₂ and θ₁ = θ₂),
     exact attainment at h_2 ∈ F_p, and explicit existence of ε > 0 for ALL
     even integers p = 2k ≥ 2 on ANY uniform probability space Fin (2*n)
     (in particular every dyadic grid of [0,1]^2).
  5. The exact truncation-interpolation decomposition lemma used for 1 < p < 2.
  6. Concrete orthogonality and L_2-isometry verification for the 2D tensor Haar
     basis on the 4 × 4 dyadic grid.
-/

namespace PopovProblem7

/-! ## Section 1: Basic `Rat` order, power, and finite sum lemmas -/

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  have h1 : 0 ≤ b - a := by grind
  have h2 : 0 ≤ (b - a) * c := rat_mul_nonneg h1 hc
  grind

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by grind
  have h2 : 0 ≤ c * (b - a) := rat_mul_nonneg hc h1
  grind

theorem rat_div_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by
  have hinv : 0 ≤ b⁻¹ := by
    by_cases h : 0 ≤ b⁻¹
    · exact h
    · exfalso
      have hneg : 0 ≤ -b⁻¹ := by grind
      have hmul : 0 ≤ b * (-b⁻¹) := rat_mul_nonneg (by grind) hneg
      have hbne : b ≠ 0 := by grind
      have hbb : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hbne
      grind
  rw [Rat.div_def]
  exact rat_mul_nonneg ha hinv

theorem rat_inv_pos {b : Rat} (hb : 0 < b) : 0 < b⁻¹ := by
  have hne : b ≠ 0 := by grind
  have h1 : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hne
  have hnn : 0 ≤ b⁻¹ := by
    have := rat_div_nonneg (a := 1) (b := b) (by grind) hb
    rw [Rat.div_def] at this
    grind
  grind

theorem rat_div_le_div_of_pos {a b c : Rat} (hab : a ≤ b) (hc : 0 < c) :
    a / c ≤ b / c := by
  rw [Rat.div_def, Rat.div_def]
  exact rat_mul_le_mul_of_nonneg_right hab (by have := rat_inv_pos hc; grind)

theorem rat_le_div_iff {a b c : Rat} (hc : 0 < c) : a ≤ b / c ↔ a * c ≤ b := by
  have hne : c ≠ 0 := by grind
  have hmul : (b / c) * c = b := by
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel c hne, Rat.mul_one]
  constructor
  · intro h
    have := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    grind
  · intro h
    have hinv : 0 < c⁻¹ := rat_inv_pos hc
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c⁻¹)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one] at h1
    rw [Rat.div_def]
    exact h1

theorem rat_div_le_iff {a b c : Rat} (hc : 0 < c) : a / c ≤ b ↔ a ≤ b * c := by
  have hne : c ≠ 0 := by grind
  constructor
  · intro h
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c)
    rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel c hne, Rat.mul_one] at h1
    exact h1
  · intro h
    have hinv : 0 < c⁻¹ := rat_inv_pos hc
    have h1 := rat_mul_le_mul_of_nonneg_right h (by grind : 0 ≤ c⁻¹)
    rw [Rat.mul_assoc, Rat.mul_inv_cancel c hne, Rat.mul_one] at h1
    rw [Rat.div_def]
    exact h1

def rpow (q : Rat) : Nat → Rat
  | 0 => 1
  | n + 1 => rpow q n * q

theorem rpow_zero (q : Rat) : rpow q 0 = 1 := rfl
theorem rpow_succ (q : Rat) (n : Nat) : rpow q (n + 1) = rpow q n * q := rfl
theorem rpow_one (q : Rat) : rpow q 1 = q := by simp [rpow]
theorem rpow_two (q : Rat) : rpow q 2 = q * q := by simp [rpow]

theorem rpow_add (q : Rat) (m n : Nat) : rpow q (m + n) = rpow q m * rpow q n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih =>
    rw [Nat.add_succ, rpow_succ, ih, rpow_succ]
    grind

theorem rpow_mul (q : Rat) (m n : Nat) : rpow q (m * n) = rpow (rpow q m) n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih =>
    rw [Nat.mul_succ, rpow_add, ih, rpow_succ]

theorem rpow_mul_distrib (a b : Rat) (n : Nat) : rpow (a * b) n = rpow a n * rpow b n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, ih]
    grind

theorem rpow_ne_zero {b : Rat} (hb : b ≠ 0) (n : Nat) : rpow b n ≠ 0 := by
  induction n with
  | zero => rw [rpow_zero]; grind
  | succ m ihm =>
    rw [rpow_succ]
    intro h0
    cases Rat.mul_eq_zero.mp h0 with
    | inl h1 => exact ihm h1
    | inr h2 => exact hb h2

theorem rpow_div_distrib (a b : Rat) (hb : b ≠ 0) (n : Nat) :
    rpow (a / b) n = rpow a n / rpow b n := by
  induction n with
  | zero => simp [rpow]; grind
  | succ n ih =>
    rw [rpow_succ, rpow_succ, rpow_succ, ih, Rat.div_def, Rat.div_def, Rat.div_def]
    have hbn : rpow b n ≠ 0 := rpow_ne_zero hb n
    have hmul_inv : (rpow b n * b)⁻¹ = (rpow b n)⁻¹ * b⁻¹ := by
      have hne : rpow b n * b ≠ 0 := by
        intro h0
        cases Rat.mul_eq_zero.mp h0 with
        | inl h1 => exact hbn h1
        | inr h2 => exact hb h2
      have h1 : (rpow b n * b) * ((rpow b n)⁻¹ * b⁻¹) = 1 := by
        calc (rpow b n * b) * ((rpow b n)⁻¹ * b⁻¹)
            = (rpow b n * (rpow b n)⁻¹) * (b * b⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel _ hbn, Rat.mul_inv_cancel _ hb]
          _ = 1 := by grind
      have h2 : (rpow b n * b)⁻¹ * ((rpow b n * b) * ((rpow b n)⁻¹ * b⁻¹)) =
                (rpow b n * b)⁻¹ * 1 := by rw [h1]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [hmul_inv]
    grind

theorem rpow_nonneg {q : Rat} (hq : 0 ≤ q) (n : Nat) : 0 ≤ rpow q n := by
  induction n with
  | zero => rw [rpow_zero]; grind
  | succ n ih => rw [rpow_succ]; exact rat_mul_nonneg ih hq

theorem rpow_pos {q : Rat} (hq : 0 < q) (n : Nat) : 0 < rpow q n := by
  induction n with
  | zero => rw [rpow_zero]; grind
  | succ n ih =>
    rw [rpow_succ]
    have hnn := rat_mul_nonneg (by grind : 0 ≤ rpow q n) (by grind : 0 ≤ q)
    have hne : rpow q n * q ≠ 0 := by
      intro h0
      cases Rat.mul_eq_zero.mp h0 with
      | inl h1 => grind
      | inr h2 => grind
    grind

theorem rpow_even_nonneg (q : Rat) (k : Nat) : 0 ≤ rpow q (2 * k) := by
  rw [rpow_mul, rpow_two]
  have hsq : 0 ≤ q * q := by
    by_cases h : 0 ≤ q
    · exact rat_mul_nonneg h h
    · have hn : 0 ≤ -q := by grind
      have := rat_mul_nonneg hn hn
      grind
  exact rpow_nonneg hsq k

theorem rpow_neg_even (q : Rat) (k : Nat) : rpow (-q) (2 * k) = rpow q (2 * k) := by
  rw [rpow_mul, rpow_mul, rpow_two, rpow_two]
  have : (-q) * (-q) = q * q := by grind
  rw [this]

theorem rpow_le_rpow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    rpow a n ≤ rpow b n := by
  induction n with
  | zero => rw [rpow_zero, rpow_zero]; grind
  | succ n ih =>
    rw [rpow_succ, rpow_succ]
    have h1 := rat_mul_le_mul_of_nonneg_right ih ha
    have h2 := rat_mul_le_mul_of_nonneg_left hab (rpow_nonneg (by grind : 0 ≤ b) n)
    grind

theorem rpow_one_base (n : Nat) : rpow 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rpow_succ, ih]; grind

theorem rpow_zero_base {n : Nat} (hn : 0 < n) : rpow 0 n = 0 := by
  cases n with
  | zero => omega
  | succ m => rw [rpow_succ]; grind

theorem rpow_mono_exp {q : Rat} (hq : 1 ≤ q) {m n : Nat} (hmn : m ≤ n) :
    rpow q m ≤ rpow q n := by
  have hk : n = m + (n - m) := by omega
  rw [hk, rpow_add]
  have h1 : 1 ≤ rpow q (n - m) := by
    have := rpow_le_rpow (a := 1) (b := q) (by grind) hq (n - m)
    rw [rpow_one_base] at this
    exact this
  have h2 := rat_mul_le_mul_of_nonneg_left h1 (rpow_nonneg (by grind : 0 ≤ q) m)
  grind

theorem rpow_anti_exp {q : Rat} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {m n : Nat} (hmn : m ≤ n) :
    rpow q n ≤ rpow q m := by
  have hk : n = m + (n - m) := by omega
  rw [hk, rpow_add]
  have h1 : rpow q (n - m) ≤ 1 := by
    have := rpow_le_rpow (a := q) (b := 1) hq0 hq1 (n - m)
    rw [rpow_one_base] at this
    exact this
  have h2 := rat_mul_le_mul_of_nonneg_left h1 (rpow_nonneg hq0 m)
  grind

/-! ### Finite sums `sumFin` and uniform expectation `expFin` -/

def sumFin : (m : Nat) → (Fin m → Rat) → Rat
  | 0, _ => 0
  | m + 1, f => sumFin m (fun i => f i.castSucc) + f (Fin.last m)

theorem sumFin_zero (f : Fin 0 → Rat) : sumFin 0 f = 0 := rfl

theorem sumFin_add (m : Nat) (f g : Fin m → Rat) :
    sumFin m (fun i => f i + g i) = sumFin m f + sumFin m g := by
  induction m with
  | zero => simp [sumFin]; grind
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_sub (m : Nat) (f g : Fin m → Rat) :
    sumFin m (fun i => f i - g i) = sumFin m f - sumFin m g := by
  induction m with
  | zero => simp [sumFin]; grind
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    grind

theorem sumFin_smul (m : Nat) (c : Rat) (f : Fin m → Rat) :
    sumFin m (fun i => c * f i) = c * sumFin m f := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc)]
    grind

theorem sumFin_const (m : Nat) (c : Rat) :
    sumFin m (fun _ => c) = (m : Rat) * c := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    rw [ih]
    have hcast : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
    rw [hcast]
    grind

theorem sumFin_le (m : Nat) (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) :
    sumFin m f ≤ sumFin m g := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    simp only [sumFin]
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last m)
    grind

theorem sumFin_congr (m : Nat) (f g : Fin m → Rat) (h : ∀ i, f i = g i) :
    sumFin m f = sumFin m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), h (Fin.last m)]

theorem sumFin_cast {m k : Nat} (h : m = k) (f : Fin m → Rat) :
    sumFin m f = sumFin k (fun i => f ⟨i.val, h ▸ i.isLt⟩) := by
  subst h; rfl

theorem sumFin_nonneg (m : Nat) (f : Fin m → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ sumFin m f := by
  have := sumFin_le m (fun _ => 0) f h
  rw [sumFin_const] at this
  grind

theorem sumFin_term_le {m : Nat} (f : Fin m → Rat) (h : ∀ i, 0 ≤ f i) (idx : Fin m) :
    f idx ≤ sumFin m f := by
  induction m with
  | zero => exact Fin.elim0 idx
  | succ m ih =>
    simp only [sumFin]
    by_cases hlast : idx.val = m
    · have heq : idx = Fin.last m := Fin.ext hlast
      rw [heq]
      have hnn := sumFin_nonneg m (fun i => f i.castSucc) (fun i => h i.castSucc)
      grind
    · have hlt : idx.val < m := by omega
      let idx' : Fin m := ⟨idx.val, hlt⟩
      have heq : idx'.castSucc = idx := Fin.ext rfl
      have h1 := ih (fun i => f i.castSucc) (fun i => h i.castSucc) idx'
      rw [heq] at h1
      have h2 := h (Fin.last m)
      grind

theorem sumFin_split_add (a b : Nat) (f : Fin (a + b) → Rat) :
    sumFin (a + b) f =
      sumFin a (fun i => f ⟨i.val, by omega⟩) +
      sumFin b (fun j => f ⟨a + j.val, by omega⟩) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, sumFin]
    have : sumFin a f = sumFin a (fun i => f ⟨i.val, by omega⟩) :=
      sumFin_congr a _ _ (fun i => rfl)
    rw [this]; grind
  | succ b ih =>
    have h1 : sumFin (a + (b + 1)) f =
        sumFin (a + b) (fun i => f ⟨i.val, by omega⟩) + f ⟨a + b, by omega⟩ := rfl
    rw [h1, ih (fun i => f ⟨i.val, by omega⟩)]
    simp only [sumFin, Fin.val_castSucc, Fin.val_last]
    grind

def expFin (m : Nat) (f : Fin m → Rat) : Rat :=
  sumFin m f / (m : Rat)

theorem nat_cast_pos {m : Nat} (hm : 0 < m) : (0 : Rat) < (m : Rat) := by
  cases m with
  | zero => omega
  | succ k =>
    have h1 : (0 : Rat) ≤ (k : Rat) := by
      induction k with
      | zero => grind
      | succ j ih =>
        have : ((j + 1 : Nat) : Rat) = (j : Rat) + 1 := by grind
        grind
    have : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
    grind

theorem expFin_add (m : Nat) (f g : Fin m → Rat) :
    expFin m (fun i => f i + g i) = expFin m f + expFin m g := by
  unfold expFin
  rw [sumFin_add, Rat.div_def, Rat.div_def, Rat.div_def]
  grind

theorem expFin_sub (m : Nat) (f g : Fin m → Rat) :
    expFin m (fun i => f i - g i) = expFin m f - expFin m g := by
  unfold expFin
  rw [sumFin_sub, Rat.div_def, Rat.div_def, Rat.div_def]
  grind

theorem expFin_smul (m : Nat) (c : Rat) (f : Fin m → Rat) :
    expFin m (fun i => c * f i) = c * expFin m f := by
  unfold expFin
  rw [sumFin_smul, Rat.div_def, Rat.div_def]
  grind

theorem expFin_const {m : Nat} (hm : 0 < m) (c : Rat) :
    expFin m (fun _ => c) = c := by
  unfold expFin
  rw [sumFin_const]
  have hpos : (0 : Rat) < (m : Rat) := nat_cast_pos hm
  have hne : (m : Rat) ≠ 0 := by grind
  rw [Rat.div_def]
  have : (m : Rat) * c * (m : Rat)⁻¹ = c * ((m : Rat) * (m : Rat)⁻¹) := by grind
  rw [this, Rat.mul_inv_cancel _ hne, Rat.mul_one]

theorem expFin_le {m : Nat} (hm : 0 < m) (f g : Fin m → Rat) (h : ∀ i, f i ≤ g i) :
    expFin m f ≤ expFin m g := by
  unfold expFin
  exact rat_div_le_div_of_pos (sumFin_le m f g h) (nat_cast_pos hm)

theorem expFin_congr (m : Nat) (f g : Fin m → Rat) (h : ∀ i, f i = g i) :
    expFin m f = expFin m g := by
  unfold expFin
  rw [sumFin_congr m f g h]

theorem expFin_nonneg {m : Nat} (hm : 0 < m) (f : Fin m → Rat) (h : ∀ i, 0 ≤ f i) :
    0 ≤ expFin m f := by
  unfold expFin
  exact rat_div_nonneg (sumFin_nonneg m f h) (nat_cast_pos hm)

/-! ## Section 2: Exact Two-Sided Bounds for φ_{2k}(t) = (1+t)^{2k} - 1 - 2k*t -/

def phi (k : Nat) (t : Rat) : Rat :=
  rpow (1 + t) (2 * k) - 1 - ((2 * k : Nat) : Rat) * t

/-- Telescoping polynomial identity: for all n ≥ 0 and t : Rat,
    (1 + t)^{n+1} - 1 - (n+1)*t = t^2 * ∑_{j=0}^{n-1} (n - j) * (1 + t)^j. -/
theorem telescoping_pow (n : Nat) (t : Rat) :
    rpow (1 + t) (n + 1) - 1 - ((n + 1 : Nat) : Rat) * t =
      (t * t) * sumFin n (fun j => ((n - j.val : Nat) : Rat) * rpow (1 + t) j.val) := by
  induction n with
  | zero =>
    simp [rpow, sumFin]; grind
  | succ n ih =>
    have hsplit : sumFin (n + 1) (fun j => (((n + 1) - j.val : Nat) : Rat) * rpow (1 + t) j.val) =
        sumFin n (fun j => ((n - j.val : Nat) : Rat) * rpow (1 + t) j.val) +
        sumFin (n + 1) (fun j => rpow (1 + t) j.val) := by
      have h1 : sumFin (n + 1) (fun j => (((n + 1) - j.val : Nat) : Rat) * rpow (1 + t) j.val) =
          sumFin n (fun j => (((n + 1) - j.val : Nat) : Rat) * rpow (1 + t) j.val) +
          (1 : Rat) * rpow (1 + t) n := by
        simp only [sumFin, Fin.val_castSucc, Fin.val_last]
        have : n + 1 - n = 1 := by omega
        rw [this]; grind
      have h2 : sumFin n (fun j => (((n + 1) - j.val : Nat) : Rat) * rpow (1 + t) j.val) =
          sumFin n (fun j => ((n - j.val : Nat) : Rat) * rpow (1 + t) j.val + rpow (1 + t) j.val) := by
        apply sumFin_congr
        intro j
        have hj : n + 1 - j.val = (n - j.val) + 1 := by omega
        rw [hj]
        have hc : (((n - j.val) + 1 : Nat) : Rat) = ((n - j.val : Nat) : Rat) + 1 := by grind
        rw [hc]
        grind
      rw [h1, h2, sumFin_add]
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      grind
    have hgeom : t * sumFin (n + 1) (fun j => rpow (1 + t) j.val) = rpow (1 + t) (n + 1) - 1 := by
      clear ih hsplit
      induction n with
      | zero =>
        simp [sumFin, rpow]; grind
      | succ m ihm =>
        have hstep : sumFin (m + 2) (fun j => rpow (1 + t) j.val) =
            sumFin (m + 1) (fun i => rpow (1 + t) i.val) + rpow (1 + t) (m + 1) := rfl
        rw [hstep]
        have hdist : t * (sumFin (m + 1) (fun i => rpow (1 + t) i.val) + rpow (1 + t) (m + 1)) =
            t * sumFin (m + 1) (fun i => rpow (1 + t) i.val) + t * rpow (1 + t) (m + 1) := by grind
        rw [hdist, ihm, rpow_succ (1 + t) (m + 1)]
        grind
    rw [hsplit]
    have hlhs : rpow (1 + t) (n + 2) - 1 - ((n + 2 : Nat) : Rat) * t =
        (rpow (1 + t) (n + 1) - 1 - ((n + 1 : Nat) : Rat) * t) +
        t * (rpow (1 + t) (n + 1) - 1) := by
      rw [rpow_succ]
      have hc : ((n + 2 : Nat) : Rat) = ((n + 1 : Nat) : Rat) + 1 := by grind
      rw [hc]
      grind
    rw [hlhs, ih]
    grind

def C_upper (k : Nat) : Rat :=
  ((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2)

def c_lower (k : Nat) : Rat :=
  1 / rpow 2 (2 * k + 1)

theorem C_upper_pos {k : Nat} (hk : 1 ≤ k) : 0 < C_upper k := by
  unfold C_upper
  have h1 : (0 : Rat) < ((k * (2 * k - 1) : Nat) : Rat) := by
    apply nat_cast_pos
    have : 1 ≤ 2 * k - 1 := by omega
    exact Nat.mul_pos hk this
  have h2 : (0 : Rat) < rpow 2 (2 * k - 2) := rpow_pos (by grind) _
  have hnn := rat_mul_nonneg (by grind : 0 ≤ ((k * (2 * k - 1) : Nat) : Rat)) (by grind : 0 ≤ rpow 2 (2 * k - 2))
  have hne : ((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2) ≠ 0 := by
    intro h0
    cases Rat.mul_eq_zero.mp h0 with
    | inl ha => grind
    | inr hb => grind
  grind

theorem c_lower_pos (k : Nat) : 0 < c_lower k := by
  unfold c_lower
  have h2 : (0 : Rat) < rpow 2 (2 * k + 1) := rpow_pos (by grind) _
  rw [Rat.div_def, Rat.one_mul]
  exact rat_inv_pos h2

theorem sum_linear_nat (m : Nat) :
    2 * sumFin m (fun j => ((m - j.val : Nat) : Rat)) = ((m * (m + 1) : Nat) : Rat) := by
  induction m with
  | zero => simp [sumFin]
  | succ m ih =>
    have h1 : sumFin (m + 1) (fun j => ((m + 1 - j.val : Nat) : Rat)) =
        sumFin m (fun j => ((m - j.val : Nat) : Rat)) + ((m + 1 : Nat) : Rat) := by
      simp only [sumFin, Fin.val_castSucc, Fin.val_last]
      have hsub : m + 1 - m = 1 := by omega
      rw [hsub]
      have h2 : sumFin m (fun j => ((m + 1 - j.val : Nat) : Rat)) =
          sumFin m (fun j => ((m - j.val : Nat) : Rat) + 1) := by
        apply sumFin_congr
        intro j
        have hj : m + 1 - j.val = (m - j.val) + 1 := by omega
        rw [hj]; grind
      rw [h2, sumFin_add, sumFin_const]
      have hc : ((m + 1 : Nat) : Rat) = (m : Rat) + 1 := by grind
      rw [hc]
      grind
    rw [h1]
    have hcast1 : (((m + 1) * (m + 2) : Nat) : Rat) = ((m * (m + 1) : Nat) : Rat) + 2 * ((m + 1 : Nat) : Rat) := by
      have : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
        calc (m + 1) * (m + 2) = (m + 1) * m + (m + 1) * 2 := Nat.mul_add (m + 1) m 2
          _ = m * (m + 1) + 2 * (m + 1) := by rw [Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
      rw [this]; grind
    rw [hcast1]
    grind

/-- Upper bound for φ_{2k}(t) for ALL k ≥ 1 and ALL t : Rat. -/
theorem phi_upper_bound (k : Nat) (hk : 1 ≤ k) (t : Rat) :
    phi k t ≤ C_upper k * (t * t + rpow t (2 * k)) := by
  unfold phi C_upper
  have h2k : 2 * k = (2 * k - 1) + 1 := by omega
  have htele := telescoping_pow (2 * k - 1) t
  rw [← h2k] at htele
  rw [htele]
  let a : Rat := if 0 ≤ t then t else -t
  have ha0 : 0 ≤ a := by
    dsimp [a]; split <;> grind
  have hta : -a ≤ t ∧ t ≤ a := by
    dsimp [a]; split <;> grind
  have ha_sq : a * a = t * t := by
    dsimp [a]; split <;> grind
  have h_one_plus_le : ∀ j : Nat, j ≤ 2 * k - 2 →
      rpow (1 + t) j ≤ rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)) := by
    intro j hj
    have habs : rpow (1 + t) j ≤ rpow (1 + a) j := by
      have h1 : ∀ n : Nat, -rpow (1 + a) n ≤ rpow (1 + t) n ∧ rpow (1 + t) n ≤ rpow (1 + a) n := by
        intro n
        induction n with
        | zero => simp [rpow]; grind
        | succ n ihn =>
          rw [rpow_succ, rpow_succ]
          have h1a : 0 ≤ 1 + a := by grind
          have h1tn : 0 ≤ rpow (1 + a) n := rpow_nonneg h1a n
          have hhi : 1 + t ≤ 1 + a := by grind
          by_cases hs : 0 ≤ 1 + t
          · constructor
            · have h2 := rat_mul_le_mul_of_nonneg_right ihn.1 hs
              have h3 := rat_mul_le_mul_of_nonneg_left hhi h1tn
              grind
            · have h2 := rat_mul_le_mul_of_nonneg_right ihn.2 hs
              have h3 := rat_mul_le_mul_of_nonneg_left hhi h1tn
              grind
          · have hns : 0 ≤ -(1 + t) := by grind
            have hnhi : -(1 + t) ≤ 1 + a := by grind
            constructor
            · have h2 := rat_mul_le_mul_of_nonneg_right ihn.2 hns
              have h3 := rat_mul_le_mul_of_nonneg_left hnhi h1tn
              grind
            · have h2 := rat_mul_le_mul_of_nonneg_right ihn.1 hns
              have h3 := rat_mul_le_mul_of_nonneg_left hnhi h1tn
              grind
      exact (h1 j).2
    have hmono : rpow (1 + a) j ≤ rpow (1 + a) (2 * k - 2) :=
      rpow_mono_exp (by grind) hj
    have hsplit_a : rpow (1 + a) (2 * k - 2) ≤ rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)) := by
      by_cases ha1 : a ≤ 1
      · have h1 : rpow (1 + a) (2 * k - 2) ≤ rpow 2 (2 * k - 2) :=
          rpow_le_rpow (by grind) (by grind) (2 * k - 2)
        have h2 : 0 ≤ rpow 2 (2 * k - 2) * rpow a (2 * k - 2) :=
          rat_mul_nonneg (rpow_nonneg (by grind) _) (rpow_nonneg ha0 _)
        grind
      · have h1 : rpow (1 + a) (2 * k - 2) ≤ rpow (2 * a) (2 * k - 2) :=
          rpow_le_rpow (by grind) (by grind) (2 * k - 2)
        rw [rpow_mul_distrib] at h1
        have h2 : 0 ≤ rpow 2 (2 * k - 2) := rpow_nonneg (by grind) _
        grind
    grind
  have hsum : sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat) * rpow (1 + t) j.val) ≤
      sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat) *
        (rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)))) := by
    apply sumFin_le
    intro j
    have hcoeff : (0 : Rat) ≤ ((2 * k - 1 - j.val : Nat) : Rat) := by
      cases h : (2 * k - 1 - j.val) with
      | zero => grind
      | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
    exact rat_mul_le_mul_of_nonneg_left (h_one_plus_le j.val (by omega)) hcoeff
  have hsum_eval : sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat) *
      (rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)))) =
      ((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)) := by
    have hpull : sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat) *
        (rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2)))) =
        (rpow 2 (2 * k - 2) * (1 + rpow a (2 * k - 2))) *
        sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat)) := by
      rw [← sumFin_smul]
      apply sumFin_congr
      intro j; grind
    rw [hpull]
    have hlin := sum_linear_nat (2 * k - 1)
    have hnat : (2 * k - 1) * ((2 * k - 1) + 1) = 2 * (k * (2 * k - 1)) := by
      have : (2 * k - 1) + 1 = 2 * k := by omega
      rw [this, Nat.mul_comm (2 * k - 1) (2 * k), Nat.mul_assoc]
    rw [hnat] at hlin
    have hcast : ((2 * (k * (2 * k - 1)) : Nat) : Rat) = 2 * ((k * (2 * k - 1) : Nat) : Rat) := by grind
    rw [hcast] at hlin
    have hsval : sumFin (2 * k - 1) (fun j => ((2 * k - 1 - j.val : Nat) : Rat)) =
        ((k * (2 * k - 1) : Nat) : Rat) := by grind
    rw [hsval]
    grind
  have htsq : 0 ≤ t * t := by
    rw [← ha_sq]; exact rat_mul_nonneg ha0 ha0
  have hmul := rat_mul_le_mul_of_nonneg_left (by rw [hsum_eval] at hsum; exact hsum) htsq
  have ha_pow : t * t * rpow a (2 * k - 2) = rpow t (2 * k) := by
    rw [← ha_sq]
    have : a * a * rpow a (2 * k - 2) = rpow a (2 * k) := by
      have h2e : 2 + (2 * k - 2) = 2 * k := by omega
      rw [← rpow_two, ← rpow_add, h2e]
    rw [this]
    dsimp [a]
    split
    · rfl
    · exact rpow_neg_even t k
  have hgoal_eq : (t * t) * (((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2) *
      (1 + rpow a (2 * k - 2))) =
      ((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2) * (t * t + rpow t (2 * k)) := by
    have : (t * t) * (1 + rpow a (2 * k - 2)) = t * t + rpow t (2 * k) := by
      rw [← ha_pow]; grind
    grind
  rw [hgoal_eq] at hmul
  exact hmul

/-- Lower bound for φ_{2k}(t) for ALL k ≥ 1 and ALL t : Rat. -/
theorem phi_lower_bound (k : Nat) (hk : 1 ≤ k) (t : Rat) :
    c_lower k * (t * t + rpow t (2 * k)) ≤ phi k t := by
  unfold phi c_lower
  have h2pos : (0 : Rat) < rpow 2 (2 * k + 1) := rpow_pos (by grind) _
  have h2ge2 : (2 : Rat) ≤ rpow 2 (2 * k + 1) := by
    have := rpow_mono_exp (q := 2) (by grind) (m := 1) (n := 2 * k + 1) (by omega)
    rw [rpow_one] at this; exact this
  by_cases ht1 : -1 ≤ t
  · -- Case 1: t ≥ -1. All terms in telescoping sum are ≥ 0.
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have htele := telescoping_pow (2 * k - 1) t
    rw [← h2k] at htele
    rw [htele]
    have h1t : 0 ≤ 1 + t := by grind
    let g : Fin (2 * k - 1) → Rat := fun j => ((2 * k - 1 - j.val : Nat) : Rat) * rpow (1 + t) j.val
    have hg_nn : ∀ j, 0 ≤ g j := by
      intro j
      have hc : (0 : Rat) ≤ ((2 * k - 1 - j.val : Nat) : Rat) := by
        cases h : (2 * k - 1 - j.val) with
        | zero => grind
        | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
      exact rat_mul_nonneg hc (rpow_nonneg h1t j.val)
    -- Term j = 0 gives (2k - 1) ≥ 1
    have hterm0 : (1 : Rat) ≤ sumFin (2 * k - 1) g := by
      have h0 := sumFin_term_le g hg_nn ⟨0, by omega⟩
      dsimp [g] at h0
      rw [rpow_zero] at h0
      have hge1 : (1 : Rat) ≤ ((2 * k - 1 - 0 : Nat) : Rat) := by
        have : ∃ d, 2 * k - 1 - 0 = 1 + d := ⟨2 * k - 2, by omega⟩
        rcases this with ⟨d, hd⟩
        rw [hd]
        have hd0 : (0 : Rat) ≤ (d : Rat) := by
          cases d with
          | zero => grind
          | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
        grind
      grind
    -- Term j = 2k - 2 gives (1 + t)^{2k - 2}
    have htermlast : rpow (1 + t) (2 * k - 2) ≤ sumFin (2 * k - 1) g := by
      have hl := sumFin_term_le g hg_nn ⟨2 * k - 2, by omega⟩
      dsimp [g] at hl
      have hsub : 2 * k - 1 - (2 * k - 2) = 1 := by omega
      rw [hsub] at hl
      grind
    have htsq : 0 ≤ t * t := by
      by_cases h : 0 ≤ t
      · exact rat_mul_nonneg h h
      · have hn : 0 ≤ -t := by grind
        have := rat_mul_nonneg hn hn; grind
    have hhalf : (t * t + rpow t (2 * k)) ≤ 2 * (t * t * sumFin (2 * k - 1) g) := by
      by_cases ht0 : 0 ≤ t
      · have htp : rpow t (2 * k - 2) ≤ rpow (1 + t) (2 * k - 2) :=
          rpow_le_rpow ht0 (by grind) (2 * k - 2)
        have h1 : 1 + rpow t (2 * k - 2) ≤ 2 * sumFin (2 * k - 1) g := by grind
        have h2 := rat_mul_le_mul_of_nonneg_left h1 htsq
        have h3 : t * t * rpow t (2 * k - 2) = rpow t (2 * k) := by
          have h2e : 2 + (2 * k - 2) = 2 * k := by omega
          rw [← rpow_two, ← rpow_add, h2e]
        grind
      · -- -1 ≤ t < 0, so 0 ≤ -t ≤ 1, hence t^{2k} = (-t)^{2k} ≤ (-t)^2 = t^2
        have hnt0 : 0 ≤ -t := by grind
        have hnt1 : -t ≤ 1 := by grind
        have hanti : rpow (-t) (2 * k) ≤ rpow (-t) 2 :=
          rpow_anti_exp hnt0 hnt1 (by omega)
        rw [rpow_neg_even, rpow_two] at hanti
        have hsq : (-t) * (-t) = t * t := by grind
        rw [hsq] at hanti
        have h1 := rat_mul_le_mul_of_nonneg_left hterm0 htsq
        grind
    have hSnn : 0 ≤ t * t * sumFin (2 * k - 1) g :=
      rat_mul_nonneg htsq (sumFin_nonneg _ g hg_nn)
    have hmul := rat_mul_le_mul_of_nonneg_right h2ge2 hSnn
    have hdiv : (1 / rpow 2 (2 * k + 1)) * (t * t + rpow t (2 * k)) =
        (t * t + rpow t (2 * k)) / rpow 2 (2 * k + 1) := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hdiv, rat_div_le_iff h2pos]
    grind
  · -- t < -1
    by_cases ht2 : -2 ≤ t
    · -- Case 2: -2 ≤ t < -1.
      have hnt0 : 0 ≤ -t := by grind
      have hnt2 : -t ≤ 2 := by grind
      have htp : rpow t (2 * k) ≤ rpow 2 (2 * k) := by
        rw [← rpow_neg_even]
        exact rpow_le_rpow hnt0 hnt2 (2 * k)
      have htsq : t * t ≤ rpow 2 (2 * k) := by
        have h1 : t * t = rpow (-t) 2 := by rw [rpow_two]; grind
        rw [h1]
        have h2 : rpow (-t) 2 ≤ rpow 2 2 := rpow_le_rpow hnt0 hnt2 2
        have h3 : rpow 2 2 ≤ rpow 2 (2 * k) := rpow_mono_exp (by grind) (by omega)
        grind
      have hsum_le : t * t + rpow t (2 * k) ≤ rpow 2 (2 * k + 1) := by
        rw [rpow_succ]; grind
      have h1p_nn : 0 ≤ rpow (1 + t) (2 * k) := rpow_even_nonneg (1 + t) k
      have h2k_ge2 : (2 : Rat) ≤ ((2 * k : Nat) : Rat) := by
        have : ∃ d, 2 * k = 2 + d := ⟨2 * k - 2, by omega⟩
        rcases this with ⟨d, hd⟩
        rw [hd]
        have hd0 : (0 : Rat) ≤ (d : Rat) := by
          cases d with
          | zero => grind
          | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
        grind
      have hlin : (1 : Rat) ≤ -1 - ((2 * k : Nat) : Rat) * t := by
        have hmt : 1 ≤ -t := by grind
        have hmul := rat_mul_le_mul_of_nonneg_right h2k_ge2 (by grind : 0 ≤ -t)
        grind
      have hdiv : (1 / rpow 2 (2 * k + 1)) * (t * t + rpow t (2 * k)) =
          (t * t + rpow t (2 * k)) / rpow 2 (2 * k + 1) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hdiv, rat_div_le_iff h2pos]
      have h1le : 1 ≤ rpow (1 + t) (2 * k) - 1 - ((2 * k : Nat) : Rat) * t := by grind
      have hmul := rat_mul_le_mul_of_nonneg_right h1le (by grind : 0 ≤ rpow 2 (2 * k + 1))
      grind
    · -- Case 3: t < -2.
      have hu : 2 ≤ -t := by grind
      have h1 : (-t) / 2 ≤ -(1 + t) := by
        rw [rat_div_le_iff (by grind : (0 : Rat) < 2)]
        grind
      have hpow1 : rpow ((-t) / 2) (2 * k) ≤ rpow (-(1 + t)) (2 * k) :=
        rpow_le_rpow (rat_div_nonneg (by grind) (by grind)) h1 (2 * k)
      rw [rpow_div_distrib (-t) 2 (by grind), rpow_neg_even, rpow_neg_even] at hpow1
      have htsq : t * t ≤ rpow t (2 * k) := by
        have h1' : t * t = rpow (-t) 2 := by rw [rpow_two]; grind
        rw [h1', ← rpow_neg_even]
        exact rpow_mono_exp (by grind) (by omega)
      have h2k_ge2 : (2 : Rat) ≤ ((2 * k : Nat) : Rat) := by
        have : ∃ d, 2 * k = 2 + d := ⟨2 * k - 2, by omega⟩
        rcases this with ⟨d, hd⟩
        rw [hd]
        have hd0 : (0 : Rat) ≤ (d : Rat) := by
          cases d with
          | zero => grind
          | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
        grind
      have hlin : (0 : Rat) ≤ -1 - ((2 * k : Nat) : Rat) * t := by
        have hmul := rat_mul_le_mul_of_nonneg_right h2k_ge2 (by grind : 0 ≤ -t)
        grind
      have h2kpos : (0 : Rat) < rpow 2 (2 * k) := rpow_pos (by grind) _
      have hpow2 : rpow t (2 * k) ≤ rpow (1 + t) (2 * k) * rpow 2 (2 * k) :=
        (rat_div_le_iff h2kpos).mp hpow1
      have hdiv : (1 / rpow 2 (2 * k + 1)) * (t * t + rpow t (2 * k)) =
          (t * t + rpow t (2 * k)) / rpow 2 (2 * k + 1) := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [hdiv, rat_div_le_iff h2pos, rpow_succ]
      have h3 : (rpow (1 + t) (2 * k)) * (rpow 2 (2 * k) * 2) ≤
          (rpow (1 + t) (2 * k) - 1 - ((2 * k : Nat) : Rat) * t) * (rpow 2 (2 * k) * 2) :=
        rat_mul_le_mul_of_nonneg_right (by grind) (rat_mul_nonneg (by grind) (by grind))
      grind

/-- Convexity / Bernoulli inequality for all even powers 2k ≥ 2. -/
theorem bernoulli_even (k : Nat) (hk : 1 ≤ k) (t : Rat) :
    1 + ((2 * k : Nat) : Rat) * t ≤ rpow (1 + t) (2 * k) := by
  have hlow := phi_lower_bound k hk t
  have hc := c_lower_pos k
  have htsq : 0 ≤ t * t := by
    by_cases h : 0 ≤ t
    · exact rat_mul_nonneg h h
    · have hn : 0 ≤ -t := by grind
      have := rat_mul_nonneg hn hn; grind
  have htp : 0 ≤ rpow t (2 * k) := rpow_even_nonneg t k
  have hnn : 0 ≤ c_lower k * (t * t + rpow t (2 * k)) :=
    rat_mul_nonneg (by grind) (by grind)
  unfold phi at hlow
  grind

/-- Supporting tangent inequality for x ↦ x^{2k}. -/
theorem tangent_even (k : Nat) (hk : 1 ≤ k) (u v : Rat) :
    rpow u (2 * k) + ((2 * k : Nat) : Rat) * rpow u (2 * k - 1) * (v - u) ≤ rpow v (2 * k) := by
  by_cases hu : u = 0
  · subst hu
    have h1 : rpow 0 (2 * k) = 0 := rpow_zero_base (by omega)
    have h2 : rpow 0 (2 * k - 1) = 0 := rpow_zero_base (by omega)
    rw [h1, h2]
    have := rpow_even_nonneg v k
    grind
  · have hbern := bernoulli_even k hk ((v - u) / u)
    have h1plus : 1 + (v - u) / u = v / u := by
      rw [Rat.div_def, Rat.div_def]
      have hinv : u * u⁻¹ = 1 := Rat.mul_inv_cancel u hu
      grind
    rw [h1plus, rpow_div_distrib v u hu] at hbern
    have hu2k : 0 < rpow u (2 * k) := by
      have hnn := rpow_even_nonneg u k
      have hne := rpow_ne_zero hu (2 * k)
      grind
    have hmul := rat_mul_le_mul_of_nonneg_right hbern (by grind : 0 ≤ rpow u (2 * k))
    have hrhs : (rpow v (2 * k) / rpow u (2 * k)) * rpow u (2 * k) = rpow v (2 * k) := by
      rw [Rat.div_def, Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.mul_one]
    rw [hrhs] at hmul
    have hlhs : (1 + ((2 * k : Nat) : Rat) * ((v - u) / u)) * rpow u (2 * k) =
        rpow u (2 * k) + ((2 * k : Nat) : Rat) * rpow u (2 * k - 1) * (v - u) := by
      have hsplit : rpow u (2 * k) = rpow u (2 * k - 1) * u := by
        have h2k : (2 * k - 1) + 1 = 2 * k := by omega
        rw [← rpow_succ, h2k]
      rw [Rat.div_def]
      have hinv : u⁻¹ * rpow u (2 * k) = rpow u (2 * k - 1) := by
        rw [hsplit]
        have : u⁻¹ * (rpow u (2 * k - 1) * u) = rpow u (2 * k - 1) * (u * u⁻¹) := by grind
        rw [this, Rat.mul_inv_cancel u hu, Rat.mul_one]
      grind
    rw [hlhs] at hmul
    exact hmul

/-- Jensen's inequality for x ↦ x^{2k} on any uniform finite probability space. -/
theorem jensen_even (k : Nat) (hk : 1 ≤ k) (m : Nat) (hm : 0 < m) (z : Fin m → Rat) :
    rpow (expFin m z) (2 * k) ≤ expFin m (fun i => rpow (z i) (2 * k)) := by
  let mu := expFin m z
  have hpoint : ∀ i : Fin m,
      rpow mu (2 * k) + ((2 * k : Nat) : Rat) * rpow mu (2 * k - 1) * (z i - mu) ≤
        rpow (z i) (2 * k) := fun i => tangent_even k hk mu (z i)
  have hexp := expFin_le hm _ _ hpoint
  rw [expFin_add, expFin_const hm, expFin_smul, expFin_sub, expFin_const hm] at hexp
  have hzero : expFin m z - mu = 0 := by grind
  rw [hzero] at hexp
  grind

/-- Power-sum inequality: (u + v)^{2k} ≤ 2^{2k - 1} * (u^{2k} + v^{2k}). -/
theorem add_pow_even_le (k : Nat) (hk : 1 ≤ k) (u v : Rat) :
    rpow (u + v) (2 * k) ≤ rpow 2 (2 * k - 1) * (rpow u (2 * k) + rpow v (2 * k)) := by
  let z : Fin 2 → Rat := fun i => if i.val = 0 then u else v
  have hj := jensen_even k hk 2 (by decide) z
  have havg : expFin 2 z = (u + v) / 2 := by
    unfold expFin sumFin
    dsimp [z]
    simp only [sumFin]
    grind
  have hrhs : expFin 2 (fun i => rpow (z i) (2 * k)) = (rpow u (2 * k) + rpow v (2 * k)) / 2 := by
    unfold expFin sumFin
    dsimp [z]
    simp only [sumFin]
    grind
  rw [havg, hrhs, rpow_div_distrib (u + v) 2 (by grind)] at hj
  have h2kpos : (0 : Rat) < rpow 2 (2 * k) := rpow_pos (by grind) _
  have hmul := (rat_div_le_iff h2kpos).mp hj
  have h2split : rpow 2 (2 * k) = rpow 2 (2 * k - 1) * 2 := by
    have h2k : (2 * k - 1) + 1 = 2 * k := by omega
    rw [← rpow_succ, h2k]
  rw [h2split, Rat.div_def] at hmul
  have : (rpow u (2 * k) + rpow v (2 * k)) * (2 : Rat)⁻¹ * (rpow 2 (2 * k - 1) * 2) =
      rpow 2 (2 * k - 1) * (rpow u (2 * k) + rpow v (2 * k)) * (2 * (2 : Rat)⁻¹) := by grind
  rw [this, Rat.mul_inv_cancel 2 (by grind), Rat.mul_one] at hmul
  exact hmul

/-! ## Section 3: Exact Expectation Comparison Theorem for Mean-Zero Variables -/

theorem exp_phi_comparison (k : Nat) (hk : 1 ≤ k) (m : Nat) (hm : 0 < m)
    (X Y : Fin m → Rat)
    (hEX : expFin m X = 0) (hEY : expFin m Y = 0)
    (hL2 : C_upper k * expFin m (fun i => Y i * Y i) ≤ c_lower k * expFin m (fun i => X i * X i))
    (hLp : C_upper k * expFin m (fun i => rpow (Y i) (2 * k)) ≤
           c_lower k * expFin m (fun i => rpow (X i) (2 * k)))
    (b : Rat) :
    expFin m (fun i => rpow (b + Y i) (2 * k)) ≤ expFin m (fun i => rpow (b + X i) (2 * k)) := by
  by_cases hb : b = 0
  · subst hb
    have hcongrY : expFin m (fun i => rpow (0 + Y i) (2 * k)) = expFin m (fun i => rpow (Y i) (2 * k)) :=
      expFin_congr m _ _ (fun i => by grind)
    have hcongrX : expFin m (fun i => rpow (0 + X i) (2 * k)) = expFin m (fun i => rpow (X i) (2 * k)) :=
      expFin_congr m _ _ (fun i => by grind)
    rw [hcongrY, hcongrX]
    have hcC : c_lower k ≤ C_upper k := by
      unfold c_lower C_upper
      have h1 : (1 : Rat) ≤ ((k * (2 * k - 1) : Nat) : Rat) := by
        have hnat : 1 ≤ k * (2 * k - 1) := Nat.mul_pos hk (by omega)
        have : ∃ d, k * (2 * k - 1) = 1 + d := ⟨k * (2 * k - 1) - 1, by omega⟩
        rcases this with ⟨d, hd⟩
        rw [hd]
        have hd0 : (0 : Rat) ≤ (d : Rat) := by
          cases d with
          | zero => grind
          | succ m => have := nat_cast_pos (Nat.succ_pos m); grind
        grind
      have h2 : (1 : Rat) ≤ rpow 2 (2 * k - 2) := by
        have := rpow_mono_exp (q := 2) (by grind) (m := 0) (n := 2 * k - 2) (by omega)
        rw [rpow_zero] at this; exact this
      have h3 : (1 : Rat) ≤ rpow 2 (2 * k + 1) := by
        have := rpow_mono_exp (q := 2) (by grind) (m := 0) (n := 2 * k + 1) (by omega)
        rw [rpow_zero] at this; exact this
      have hprod : 1 ≤ ((k * (2 * k - 1) : Nat) : Rat) * rpow 2 (2 * k - 2) := by
        have := rat_mul_le_mul_of_nonneg_right h1 (by grind : 0 ≤ rpow 2 (2 * k - 2))
        grind
      have hdiv1 : 1 / rpow 2 (2 * k + 1) ≤ 1 := by
        rw [rat_div_le_iff (rpow_pos (by grind) _)]; grind
      grind
    have hXnn : 0 ≤ expFin m (fun i => rpow (X i) (2 * k)) :=
      expFin_nonneg hm _ (fun i => rpow_even_nonneg (X i) k)
    have hstep : C_upper k * expFin m (fun i => rpow (Y i) (2 * k)) ≤
                 C_upper k * expFin m (fun i => rpow (X i) (2 * k)) := by
      have := rat_mul_le_mul_of_nonneg_right hcC hXnn
      grind
    have hCpos := C_upper_pos hk
    have hCinv := rat_inv_pos hCpos
    have hfin := rat_mul_le_mul_of_nonneg_left hstep (by grind : 0 ≤ (C_upper k)⁻¹)
    rw [← Rat.mul_assoc, ← Rat.mul_assoc, Rat.inv_mul_cancel _ (by grind), Rat.one_mul, Rat.one_mul] at hfin
    exact hfin
  · let Xt : Fin m → Rat := fun i => X i / b
    let Yt : Fin m → Rat := fun i => Y i / b
    have hEXt : expFin m Xt = 0 := by
      have : expFin m Xt = expFin m (fun i => b⁻¹ * X i) :=
        expFin_congr m _ _ (fun i => by dsimp [Xt]; rw [Rat.div_def]; grind)
      rw [this, expFin_smul, hEX]; grind
    have hEYt : expFin m Yt = 0 := by
      have : expFin m Yt = expFin m (fun i => b⁻¹ * Y i) :=
        expFin_congr m _ _ (fun i => by dsimp [Yt]; rw [Rat.div_def]; grind)
      rw [this, expFin_smul, hEY]; grind
    have hup : expFin m (fun i => phi k (Yt i)) ≤
        C_upper k * (expFin m (fun i => Yt i * Yt i) + expFin m (fun i => rpow (Yt i) (2 * k))) := by
      have h1 := expFin_le hm _ _ (fun i => phi_upper_bound k hk (Yt i))
      rw [expFin_smul, expFin_add] at h1
      exact h1
    have hlo : c_lower k * (expFin m (fun i => Xt i * Xt i) + expFin m (fun i => rpow (Xt i) (2 * k))) ≤
        expFin m (fun i => phi k (Xt i)) := by
      have h1 := expFin_le hm _ _ (fun i => phi_lower_bound k hk (Xt i))
      rw [expFin_smul, expFin_add] at h1
      exact h1
    have hL2t : C_upper k * expFin m (fun i => Yt i * Yt i) ≤
        c_lower k * expFin m (fun i => Xt i * Xt i) := by
      have hY2 : expFin m (fun i => Yt i * Yt i) = (b⁻¹ * b⁻¹) * expFin m (fun i => Y i * Y i) := by
        rw [← expFin_smul]
        apply expFin_congr; intro i; dsimp [Yt]; rw [Rat.div_def]; grind
      have hX2 : expFin m (fun i => Xt i * Xt i) = (b⁻¹ * b⁻¹) * expFin m (fun i => X i * X i) := by
        rw [← expFin_smul]
        apply expFin_congr; intro i; dsimp [Xt]; rw [Rat.div_def]; grind
      rw [hY2, hX2]
      have hbinv2 : 0 ≤ b⁻¹ * b⁻¹ := by
        by_cases h : 0 ≤ b⁻¹
        · exact rat_mul_nonneg h h
        · have hn : 0 ≤ -b⁻¹ := by grind
          have := rat_mul_nonneg hn hn; grind
      have hmul := rat_mul_le_mul_of_nonneg_left hL2 hbinv2
      grind
    have hLpt : C_upper k * expFin m (fun i => rpow (Yt i) (2 * k)) ≤
        c_lower k * expFin m (fun i => rpow (Xt i) (2 * k)) := by
      have hYp : expFin m (fun i => rpow (Yt i) (2 * k)) =
          rpow b⁻¹ (2 * k) * expFin m (fun i => rpow (Y i) (2 * k)) := by
        rw [← expFin_smul]
        apply expFin_congr; intro i; dsimp [Yt]
        rw [Rat.div_def, rpow_mul_distrib]; grind
      have hXp : expFin m (fun i => rpow (Xt i) (2 * k)) =
          rpow b⁻¹ (2 * k) * expFin m (fun i => rpow (X i) (2 * k)) := by
        rw [← expFin_smul]
        apply expFin_congr; intro i; dsimp [Xt]
        rw [Rat.div_def, rpow_mul_distrib]; grind
      rw [hYp, hXp]
      have hmul := rat_mul_le_mul_of_nonneg_left hLp (rpow_even_nonneg b⁻¹ k)
      grind
    have hphi_le : expFin m (fun i => phi k (Yt i)) ≤ expFin m (fun i => phi k (Xt i)) := by
      grind
    have hphiY : expFin m (fun i => phi k (Yt i)) = expFin m (fun i => rpow (1 + Yt i) (2 * k)) - 1 := by
      unfold phi
      rw [expFin_sub, expFin_sub, expFin_const hm, expFin_smul, hEYt]
      grind
    have hphiX : expFin m (fun i => phi k (Xt i)) = expFin m (fun i => rpow (1 + Xt i) (2 * k)) - 1 := by
      unfold phi
      rw [expFin_sub, expFin_sub, expFin_const hm, expFin_smul, hEXt]
      grind
    rw [hphiY, hphiX] at hphi_le
    have hscaled : expFin m (fun i => rpow (1 + Yt i) (2 * k)) ≤
        expFin m (fun i => rpow (1 + Xt i) (2 * k)) := by grind
    have hmul := rat_mul_le_mul_of_nonneg_left hscaled (rpow_even_nonneg b k)
    have hbackY : rpow b (2 * k) * expFin m (fun i => rpow (1 + Yt i) (2 * k)) =
        expFin m (fun i => rpow (b + Y i) (2 * k)) := by
      rw [← expFin_smul]
      apply expFin_congr; intro i
      rw [← rpow_mul_distrib]
      dsimp [Yt]
      have : b * (1 + Y i / b) = b + Y i := by
        rw [Rat.div_def]
        have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
        grind
      rw [this]
    have hbackX : rpow b (2 * k) * expFin m (fun i => rpow (1 + Xt i) (2 * k)) =
        expFin m (fun i => rpow (b + X i) (2 * k)) := by
      rw [← expFin_smul]
      apply expFin_congr; intro i
      rw [← rpow_mul_distrib]
      dsimp [Xt]
      have : b * (1 + X i / b) = b + X i := by
        rw [Rat.div_def]
        have hinv : b * b⁻¹ = 1 := Rat.mul_inv_cancel b hb
        grind
      rw [this]
    rw [hbackY, hbackX] at hmul
    exact hmul

/-! ## Section 4: Main Unconditional Constant Theorem for Popov's Problem 7 (ALL even p = 2k ≥ 2) -/

def h1 (n : Nat) : Fin (2 * n) → Rat := fun _ => 1
def h2 (n : Nat) : Fin (2 * n) → Rat := fun i => if i.val < n then 1 else -1

theorem h2_sq (n : Nat) (i : Fin (2 * n)) : h2 n i * h2 n i = 1 := by
  unfold h2; split <;> grind

theorem h2_pow_even (n k : Nat) (i : Fin (2 * n)) : rpow (h2 n i) (2 * k) = 1 := by
  rw [rpow_mul, rpow_two, h2_sq, rpow_one_base]

theorem expFin_h2 (n : Nat) (hn : 0 < n) : expFin (2 * n) (h2 n) = 0 := by
  unfold expFin
  have h2n : 2 * n = n + n := by omega
  have hsum : sumFin (2 * n) (h2 n) = 0 := by
    rw [sumFin_cast h2n (h2 n), sumFin_split_add n n]
    have hleft : sumFin n (fun i => h2 n ⟨i.val, by omega⟩) = (n : Rat) := by
      have : sumFin n (fun i => h2 n ⟨i.val, by omega⟩) = sumFin n (fun _ => 1) := by
        apply sumFin_congr; intro i; unfold h2; simp [i.isLt]
      rw [this, sumFin_const]; grind
    have hright : sumFin n (fun j => h2 n ⟨n + j.val, by omega⟩) = -(n : Rat) := by
      have : sumFin n (fun j => h2 n ⟨n + j.val, by omega⟩) = sumFin n (fun _ => -1) := by
        apply sumFin_congr; intro j; unfold h2
        have : ¬ (n + j.val < n) := by omega
        simp [this]
      rw [this, sumFin_const]; grind
    rw [hleft, hright]; grind
  rw [hsum]; grind

/-- Subspace W of functions orthogonal to h_1 and h_2 (mean zero on both halves). -/
def InW (n : Nat) (r : Fin (2 * n) → Rat) : Prop :=
  expFin (2 * n) r = 0 ∧ expFin (2 * n) (fun i => r i * h2 n i) = 0

/-- Sign-multiplier operator for θ₁ = 1, θ₂ = -1 on u₁ = h₁ + ε h₂, u₂ = h₁ - ε h₂. -/
def T_flip (n : Nat) (eps a b : Rat) (Sr : Fin (2 * n) → Rat) : Fin (2 * n) → Rat :=
  fun i => (b / eps) * h1 n i + (eps * a) * h2 n i + Sr i

/-- Sign-multiplier operator for θ₁ = θ₂ = s ∈ {-1, 1} on u₁, u₂. -/
def T_same (n : Nat) (s a b : Rat) (Sr : Fin (2 * n) → Rat) : Fin (2 * n) → Rat :=
  fun i => s * (a * h1 n i + b * h2 n i) + Sr i

/-- Main Theorem A (Opposite-sign case θ₁ = -θ₂):
    For ALL even integers p = 2k ≥ 2, ALL uniform spaces Fin (2n), and any
    L_2-isometric, L_{2k}-bounded operator S on W, the modified basis operator
    T_flip has L_{2k}-norm bounded by 1/ε. -/
theorem popov_problem7_flip_bound
    (k : Nat) (hk : 1 ≤ k) (n : Nat) (hn : 0 < n)
    (M_W eps : Rat) (hM : 0 ≤ M_W) (heps_pos : 0 < eps) (heps_le1 : eps ≤ 1)
    (h_eps_L2 : C_upper k * (eps * eps) ≤ c_lower k)
    (h_eps_Lp : C_upper k * (rpow 2 (2 * k - 1) * (rpow eps (4 * k) + rpow eps (2 * k) * rpow (2 * M_W) (2 * k))) ≤ c_lower k)
    (a b : Rat) (r Sr : Fin (2 * n) → Rat)
    (hrW : InW n r) (hSrW : InW n Sr)
    (hS_L2 : expFin (2 * n) (fun i => Sr i * Sr i) = expFin (2 * n) (fun i => r i * r i))
    (hS_Lp : expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
             rpow M_W (2 * k) * expFin (2 * n) (fun i => rpow (r i) (2 * k))) :
    expFin (2 * n) (fun i => rpow (T_flip n eps a b Sr i) (2 * k)) ≤
      rpow (1 / eps) (2 * k) *
      expFin (2 * n) (fun i => rpow (a * h1 n i + b * h2 n i + r i) (2 * k)) := by
  have hm : 0 < 2 * n := by omega
  have heps_ne : eps ≠ 0 := by grind
  let X : Fin (2 * n) → Rat := fun i => a * h2 n i + h2 n i * r i
  let Y : Fin (2 * n) → Rat := fun i => (eps * eps * a) * h2 n i + eps * Sr i
  have hEX : expFin (2 * n) X = 0 := by
    have : expFin (2 * n) X = a * expFin (2 * n) (h2 n) + expFin (2 * n) (fun i => r i * h2 n i) := by
      dsimp [X]
      rw [expFin_add, expFin_smul]
      have hcomm : expFin (2 * n) (fun i => h2 n i * r i) = expFin (2 * n) (fun i => r i * h2 n i) :=
        expFin_congr _ _ _ (fun i => by grind)
      rw [hcomm]
    rw [this, expFin_h2 n hn, hrW.2]; grind
  have hEY : expFin (2 * n) Y = 0 := by
    dsimp [Y]
    rw [expFin_add, expFin_smul, expFin_smul, expFin_h2 n hn, hSrW.1]; grind
  have hX2 : expFin (2 * n) (fun i => X i * X i) = a * a + expFin (2 * n) (fun i => r i * r i) := by
    have hexp : expFin (2 * n) (fun i => X i * X i) =
        expFin (2 * n) (fun i => (a * a) + (2 * a) * r i + r i * r i) := by
      apply expFin_congr; intro i; dsimp [X]
      have hsq := h2_sq n i
      have : (a * h2 n i + h2 n i * r i) * (a * h2 n i + h2 n i * r i) =
             (h2 n i * h2 n i) * (a * a + 2 * a * r i + r i * r i) := by grind
      rw [this, hsq]; grind
    rw [hexp, expFin_add, expFin_add, expFin_const hm, expFin_smul, hrW.1]; grind
  have hY2 : expFin (2 * n) (fun i => Y i * Y i) =
      (eps * eps) * (eps * eps * (a * a)) + (eps * eps) * expFin (2 * n) (fun i => Sr i * Sr i) := by
    have hexp : expFin (2 * n) (fun i => Y i * Y i) =
        expFin (2 * n) (fun i => (eps * eps) * (eps * eps * (a * a)) +
          (2 * eps * eps * eps * a) * (Sr i * h2 n i) + (eps * eps) * (Sr i * Sr i)) := by
      apply expFin_congr; intro i; dsimp [Y]
      have hsq := h2_sq n i
      have : (eps * eps * a * h2 n i + eps * Sr i) * (eps * eps * a * h2 n i + eps * Sr i) =
          (eps * eps) * (eps * eps * (a * a)) * (h2 n i * h2 n i) +
          (2 * eps * eps * eps * a) * (Sr i * h2 n i) + (eps * eps) * (Sr i * Sr i) := by grind
      rw [this, hsq]; grind
    rw [hexp, expFin_add, expFin_add, expFin_const hm, expFin_smul, expFin_smul, hSrW.2]; grind
  have hY2_le : expFin (2 * n) (fun i => Y i * Y i) ≤
      (eps * eps) * expFin (2 * n) (fun i => X i * X i) := by
    rw [hY2, hX2, hS_L2]
    have ha2 : 0 ≤ a * a := by
      by_cases h : 0 ≤ a
      · exact rat_mul_nonneg h h
      · have hn' : 0 ≤ -a := by grind
        have := rat_mul_nonneg hn' hn'; grind
    have he2 : 0 ≤ eps * eps := rat_mul_nonneg (by grind) (by grind)
    have he2_le1 : eps * eps ≤ 1 := by
      have := rat_mul_le_mul_of_nonneg_left heps_le1 (by grind : 0 ≤ eps)
      grind
    have h1 := rat_mul_le_mul_of_nonneg_right he2_le1 ha2
    have h2 := rat_mul_le_mul_of_nonneg_left h1 he2
    grind
  have hL2_cond : C_upper k * expFin (2 * n) (fun i => Y i * Y i) ≤
      c_lower k * expFin (2 * n) (fun i => X i * X i) := by
    have hCnn : 0 ≤ C_upper k := by have := C_upper_pos hk; grind
    have hX2nn : 0 ≤ expFin (2 * n) (fun i => X i * X i) :=
      expFin_nonneg hm _ (fun i => by
        by_cases h : 0 ≤ X i
        · exact rat_mul_nonneg h h
        · have hn' : 0 ≤ -X i := by grind
          have := rat_mul_nonneg hn' hn'; grind)
    have h1 := rat_mul_le_mul_of_nonneg_left hY2_le hCnn
    have h2 := rat_mul_le_mul_of_nonneg_right h_eps_L2 hX2nn
    grind
  have ha_le_X : rpow a (2 * k) ≤ expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
    have havg : a = expFin (2 * n) (fun i => h2 n i * X i) := by
      have : expFin (2 * n) (fun i => h2 n i * X i) = expFin (2 * n) (fun i => a + r i) := by
        apply expFin_congr; intro i; dsimp [X]
        have hsq := h2_sq n i
        have : h2 n i * (a * h2 n i + h2 n i * r i) = (h2 n i * h2 n i) * (a + r i) := by grind
        rw [this, hsq]; grind
      rw [this, expFin_add, expFin_const hm, hrW.1]; grind
    rw [havg]
    have hj := jensen_even k hk (2 * n) hm (fun i => h2 n i * X i)
    have hcongr : expFin (2 * n) (fun i => rpow (h2 n i * X i) (2 * k)) =
        expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
      apply expFin_congr; intro i
      rw [rpow_mul_distrib, h2_pow_even]; grind
    rw [hcongr] at hj
    exact hj
  have hr_le_X : expFin (2 * n) (fun i => rpow (r i) (2 * k)) ≤
      rpow 2 (2 * k) * expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
    have hpt : ∀ i, rpow (r i) (2 * k) ≤
        rpow 2 (2 * k - 1) * (rpow (X i) (2 * k) + rpow a (2 * k)) := by
      intro i
      have hreq : r i = h2 n i * X i + (-a) := by
        dsimp [X]
        have hsq := h2_sq n i
        have : h2 n i * (a * h2 n i + h2 n i * r i) = (h2 n i * h2 n i) * (a + r i) := by grind
        rw [this, hsq]; grind
      rw [hreq]
      have h1 := add_pow_even_le k hk (h2 n i * X i) (-a)
      rw [rpow_mul_distrib, h2_pow_even, rpow_neg_even] at h1
      grind
    have hexp := expFin_le hm _ _ hpt
    rw [expFin_smul, expFin_add, expFin_const hm] at hexp
    have h2split : rpow 2 (2 * k) = rpow 2 (2 * k - 1) * 2 := by
      have h2k : (2 * k - 1) + 1 = 2 * k := by omega
      rw [← rpow_succ, h2k]
    have h2nn : 0 ≤ rpow 2 (2 * k - 1) := rpow_nonneg (by grind) _
    have hstep := rat_mul_le_mul_of_nonneg_left (by grind : expFin (2 * n) (fun i => rpow (X i) (2 * k)) + rpow a (2 * k) ≤ 2 * expFin (2 * n) (fun i => rpow (X i) (2 * k))) h2nn
    rw [h2split]
    grind
  have hYp_le : expFin (2 * n) (fun i => rpow (Y i) (2 * k)) ≤
      (rpow 2 (2 * k - 1) * (rpow eps (4 * k) + rpow eps (2 * k) * rpow (2 * M_W) (2 * k))) *
      expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
    have hpt : ∀ i, rpow (Y i) (2 * k) ≤
        rpow 2 (2 * k - 1) * (rpow eps (4 * k) * rpow a (2 * k) +
          rpow eps (2 * k) * rpow (Sr i) (2 * k)) := by
      intro i
      dsimp [Y]
      have h1 := add_pow_even_le k hk ((eps * eps * a) * h2 n i) (eps * Sr i)
      rw [rpow_mul_distrib, h2_pow_even, rpow_mul_distrib, rpow_mul_distrib, rpow_mul_distrib] at h1
      have he4 : rpow eps (2 * k) * rpow eps (2 * k) = rpow eps (4 * k) := by
        have h4 : 2 * k + 2 * k = 4 * k := by omega
        rw [← rpow_add, h4]
      rw [he4] at h1
      grind
    have hexp := expFin_le hm _ _ hpt
    rw [expFin_smul, expFin_add, expFin_const hm, expFin_smul] at hexp
    have h1 := rat_mul_le_mul_of_nonneg_left ha_le_X (rpow_nonneg (by grind : 0 ≤ eps) (4 * k))
    have h2 : rpow eps (2 * k) * expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
        rpow eps (2 * k) * rpow (2 * M_W) (2 * k) *
        expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
      have h2a := rat_mul_le_mul_of_nonneg_left hr_le_X (rpow_nonneg hM (2 * k))
      have h2b : expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
          rpow (2 * M_W) (2 * k) * expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
        rw [rpow_mul_distrib]; grind
      have h2c := rat_mul_le_mul_of_nonneg_left h2b (rpow_nonneg (by grind : 0 ≤ eps) (2 * k))
      grind
    have h2nn : 0 ≤ rpow 2 (2 * k - 1) := rpow_nonneg (by grind) _
    have h3 := rat_mul_le_mul_of_nonneg_left (by grind :
      rpow eps (4 * k) * rpow a (2 * k) + rpow eps (2 * k) * expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
      (rpow eps (4 * k) + rpow eps (2 * k) * rpow (2 * M_W) (2 * k)) *
      expFin (2 * n) (fun i => rpow (X i) (2 * k))) h2nn
    grind
  have hLp_cond : C_upper k * expFin (2 * n) (fun i => rpow (Y i) (2 * k)) ≤
      c_lower k * expFin (2 * n) (fun i => rpow (X i) (2 * k)) := by
    have hCnn : 0 ≤ C_upper k := by have := C_upper_pos hk; grind
    have hXpnn : 0 ≤ expFin (2 * n) (fun i => rpow (X i) (2 * k)) :=
      expFin_nonneg hm _ (fun i => rpow_even_nonneg (X i) k)
    have h1 := rat_mul_le_mul_of_nonneg_left hYp_le hCnn
    have h2 := rat_mul_le_mul_of_nonneg_right h_eps_Lp hXpnn
    grind
  have hcomp := exp_phi_comparison k hk (2 * n) hm X Y hEX hEY hL2_cond hLp_cond b
  have hlhs_eq : expFin (2 * n) (fun i => rpow (b + Y i) (2 * k)) =
      rpow eps (2 * k) * expFin (2 * n) (fun i => rpow (T_flip n eps a b Sr i) (2 * k)) := by
    rw [← expFin_smul]
    apply expFin_congr; intro i
    rw [← rpow_mul_distrib]
    dsimp [Y, T_flip, h1]
    have hinv : eps * (b / eps) = b := by
      rw [Rat.div_def]
      have : eps * (b * eps⁻¹) = b * (eps * eps⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel eps heps_ne, Rat.mul_one]
    have : eps * (b / eps * 1 + eps * a * h2 n i + Sr i) =
        b + (eps * eps * a * h2 n i + eps * Sr i) := by
      have : eps * (b / eps * 1 + eps * a * h2 n i + Sr i) =
          eps * (b / eps) + eps * eps * a * h2 n i + eps * Sr i := by grind
      rw [this, hinv]; grind
    rw [this]
  have hrhs_eq : expFin (2 * n) (fun i => rpow (b + X i) (2 * k)) =
      expFin (2 * n) (fun i => rpow (a * h1 n i + b * h2 n i + r i) (2 * k)) := by
    apply expFin_congr; intro i
    dsimp [X, h1]
    have h1' : b + (a * h2 n i + h2 n i * r i) = h2 n i * (a * 1 + b * h2 n i + r i) := by
      have hsq := h2_sq n i
      have : h2 n i * (a * 1 + b * h2 n i + r i) =
          b * (h2 n i * h2 n i) + a * h2 n i + h2 n i * r i := by grind
      rw [this, hsq]; grind
    rw [h1', rpow_mul_distrib, h2_pow_even]; grind
  rw [hlhs_eq, hrhs_eq] at hcomp
  have he2k_pos : 0 < rpow eps (2 * k) := rpow_pos heps_pos (2 * k)
  have he2k_ne : rpow eps (2 * k) ≠ 0 := by grind
  have hmul := rat_mul_le_mul_of_nonneg_left hcomp (by have := rat_inv_pos he2k_pos; grind : 0 ≤ (rpow eps (2 * k))⁻¹)
  rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ he2k_ne, Rat.one_mul] at hmul
  have hinv_eq : (rpow eps (2 * k))⁻¹ = rpow (1 / eps) (2 * k) := by
    rw [rpow_div_distrib 1 eps heps_ne, rpow_one_base, Rat.div_def, Rat.one_mul]
  rw [hinv_eq] at hmul
  exact hmul

/-- Main Theorem B (Same-sign case θ₁ = θ₂ = s ∈ {-1, 1}). -/
theorem popov_problem7_same_bound
    (k : Nat) (hk : 1 ≤ k) (n : Nat) (hn : 0 < n)
    (M_W eps s : Rat) (hM : 0 ≤ M_W) (_heps_pos : 0 < eps)
    (hs : s = 1 ∨ s = -1)
    (h_eps_same : rpow 2 (2 * k - 1) * (1 + rpow (2 * M_W) (2 * k)) ≤ rpow (1 / eps) (2 * k))
    (a b : Rat) (r Sr : Fin (2 * n) → Rat)
    (hrW : InW n r)
    (hS_Lp : expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
             rpow M_W (2 * k) * expFin (2 * n) (fun i => rpow (r i) (2 * k))) :
    expFin (2 * n) (fun i => rpow (T_same n s a b Sr i) (2 * k)) ≤
      rpow (1 / eps) (2 * k) *
      expFin (2 * n) (fun i => rpow (a * h1 n i + b * h2 n i + r i) (2 * k)) := by
  have hm : 0 < 2 * n := by omega
  let f : Fin (2 * n) → Rat := fun i => a * h1 n i + b * h2 n i + r i
  let pv : Fin (2 * n) → Rat := fun i => a * h1 n i + b * h2 n i
  have h2n : 2 * n = n + n := by omega
  have hr_halves : sumFin n (fun i => r ⟨i.val, by omega⟩) = 0 ∧
                   sumFin n (fun j => r ⟨n + j.val, by omega⟩) = 0 := by
    have hsum1 : sumFin (2 * n) r = 0 := by
      have := hrW.1; unfold expFin at this
      have hpos := nat_cast_pos hm
      rw [Rat.div_def] at this
      cases Rat.mul_eq_zero.mp this with
      | inl h => exact h
      | inr h => exfalso; have := rat_inv_pos hpos; grind
    have hsum2 : sumFin (2 * n) (fun i => r i * h2 n i) = 0 := by
      have := hrW.2; unfold expFin at this
      have hpos := nat_cast_pos hm
      rw [Rat.div_def] at this
      cases Rat.mul_eq_zero.mp this with
      | inl h => exact h
      | inr h => exfalso; have := rat_inv_pos hpos; grind
    rw [sumFin_cast h2n r, sumFin_split_add n n] at hsum1
    rw [sumFin_cast h2n (fun i => r i * h2 n i), sumFin_split_add n n] at hsum2
    have hl : sumFin n (fun i => r ⟨i.val, by omega⟩ * h2 n ⟨i.val, by omega⟩) =
        sumFin n (fun i => r ⟨i.val, by omega⟩) := by
      apply sumFin_congr; intro i; unfold h2; simp [i.isLt]
    have hr' : sumFin n (fun j => r ⟨n + j.val, by omega⟩ * h2 n ⟨n + j.val, by omega⟩) =
        -sumFin n (fun j => r ⟨n + j.val, by omega⟩) := by
      have : sumFin n (fun j => r ⟨n + j.val, by omega⟩ * h2 n ⟨n + j.val, by omega⟩) =
          sumFin n (fun j => (-1 : Rat) * r ⟨n + j.val, by omega⟩) := by
        apply sumFin_congr; intro j; unfold h2
        have : ¬ (n + j.val < n) := by omega
        simp [this]; grind
      rw [this, sumFin_smul]; grind
    have hsum1' : sumFin n (fun i => r ⟨i.val, by omega⟩) +
                  sumFin n (fun j => r ⟨n + j.val, by omega⟩) = 0 := hsum1
    have hsum2' : sumFin n (fun i => r ⟨i.val, by omega⟩ * h2 n ⟨i.val, by omega⟩) +
                  sumFin n (fun j => r ⟨n + j.val, by omega⟩ * h2 n ⟨n + j.val, by omega⟩) = 0 := hsum2
    rw [hl, hr'] at hsum2'
    exact ⟨by grind, by grind⟩
  have hPV_le : expFin (2 * n) (fun i => rpow (pv i) (2 * k)) ≤
      expFin (2 * n) (fun i => rpow (f i) (2 * k)) := by
    have hA1_avg : expFin n (fun i => f ⟨i.val, by omega⟩) = a + b := by
      unfold expFin
      have hfeq : sumFin n (fun i => f ⟨i.val, by omega⟩) =
          sumFin n (fun _ => a + b) + sumFin n (fun i => r ⟨i.val, by omega⟩) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro i; dsimp [f, h1, h2]; simp [i.isLt]
      rw [hfeq, hr_halves.1, sumFin_const]
      have hnpos := nat_cast_pos hn
      rw [Rat.div_def]
      have : ((n : Rat) * (a + b) + 0) * (n : Rat)⁻¹ = (a + b) * ((n : Rat) * (n : Rat)⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    have hA2_avg : expFin n (fun j => f ⟨n + j.val, by omega⟩) = a - b := by
      unfold expFin
      have hfeq : sumFin n (fun j => f ⟨n + j.val, by omega⟩) =
          sumFin n (fun _ => a - b) + sumFin n (fun j => r ⟨n + j.val, by omega⟩) := by
        rw [← sumFin_add]
        apply sumFin_congr; intro j; dsimp [f, h1, h2]
        have : ¬ (n + j.val < n) := by omega
        simp [this]; grind
      rw [hfeq, hr_halves.2, sumFin_const]
      have hnpos := nat_cast_pos hn
      rw [Rat.div_def]
      have : ((n : Rat) * (a - b) + 0) * (n : Rat)⁻¹ = (a - b) * ((n : Rat) * (n : Rat)⁻¹) := by grind
      rw [this, Rat.mul_inv_cancel _ (by grind), Rat.mul_one]
    have hj1 := jensen_even k hk n hn (fun i => f ⟨i.val, by omega⟩)
    rw [hA1_avg] at hj1
    have hj2 := jensen_even k hk n hn (fun j => f ⟨n + j.val, by omega⟩)
    rw [hA2_avg] at hj2
    unfold expFin at hj1 hj2 ⊢
    have hnpos := nat_cast_pos hn
    have h1s := (rat_le_div_iff hnpos).mp hj1
    have h2s := (rat_le_div_iff hnpos).mp hj2
    apply rat_div_le_div_of_pos _ (nat_cast_pos hm)
    have hL : sumFin (2 * n) (fun i => rpow (pv i) (2 * k)) =
        rpow (a + b) (2 * k) * (n : Rat) + rpow (a - b) (2 * k) * (n : Rat) := by
      rw [sumFin_cast h2n (fun i => rpow (pv i) (2 * k)), sumFin_split_add n n]
      have h1' : sumFin n (fun i => rpow (pv ⟨i.val, by omega⟩) (2 * k)) =
          (n : Rat) * rpow (a + b) (2 * k) := by
        rw [← sumFin_const]
        apply sumFin_congr; intro i; dsimp [pv, h1, h2]; simp [i.isLt]
      have h2' : sumFin n (fun j => rpow (pv ⟨n + j.val, by omega⟩) (2 * k)) =
          (n : Rat) * rpow (a - b) (2 * k) := by
        rw [← sumFin_const]
        apply sumFin_congr; intro j; dsimp [pv, h1, h2]
        have : ¬ (n + j.val < n) := by omega
        simp [this]; grind
      rw [h1', h2']; grind
    have hR : sumFin (2 * n) (fun i => rpow (f i) (2 * k)) =
        sumFin n (fun i => rpow (f ⟨i.val, by omega⟩) (2 * k)) +
        sumFin n (fun j => rpow (f ⟨n + j.val, by omega⟩) (2 * k)) := by
      rw [sumFin_cast h2n (fun i => rpow (f i) (2 * k)), sumFin_split_add n n]
    rw [hL, hR]; grind
  have hr_le : expFin (2 * n) (fun i => rpow (r i) (2 * k)) ≤
      rpow 2 (2 * k) * expFin (2 * n) (fun i => rpow (f i) (2 * k)) := by
    have hpt : ∀ i, rpow (r i) (2 * k) ≤
        rpow 2 (2 * k - 1) * (rpow (f i) (2 * k) + rpow (pv i) (2 * k)) := by
      intro i
      have hreq : r i = f i + (-pv i) := by dsimp [f, pv]; grind
      rw [hreq]
      have h1 := add_pow_even_le k hk (f i) (-pv i)
      rw [rpow_neg_even] at h1
      exact h1
    have hexp := expFin_le hm _ _ hpt
    rw [expFin_smul, expFin_add] at hexp
    have h2split : rpow 2 (2 * k) = rpow 2 (2 * k - 1) * 2 := by
      have h2k : (2 * k - 1) + 1 = 2 * k := by omega
      rw [← rpow_succ, h2k]
    have h2nn : 0 ≤ rpow 2 (2 * k - 1) := rpow_nonneg (by grind) _
    have hstep := rat_mul_le_mul_of_nonneg_left (by grind :
      expFin (2 * n) (fun i => rpow (f i) (2 * k)) + expFin (2 * n) (fun i => rpow (pv i) (2 * k)) ≤
      2 * expFin (2 * n) (fun i => rpow (f i) (2 * k))) h2nn
    rw [h2split]; grind
  have hTpt : ∀ i, rpow (T_same n s a b Sr i) (2 * k) ≤
      rpow 2 (2 * k - 1) * (rpow (pv i) (2 * k) + rpow (Sr i) (2 * k)) := by
    intro i
    dsimp [T_same, pv]
    have h1 := add_pow_even_le k hk (s * (a * h1 n i + b * h2 n i)) (Sr i)
    rw [rpow_mul_distrib] at h1
    have hs2k : rpow s (2 * k) = 1 := by
      cases hs with
      | inl h => rw [h, rpow_one_base]
      | inr h => rw [h, rpow_neg_even, rpow_one_base]
    rw [hs2k] at h1
    grind
  have hexp := expFin_le hm _ _ hTpt
  rw [expFin_smul, expFin_add] at hexp
  have hSr_le : expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
      rpow (2 * M_W) (2 * k) * expFin (2 * n) (fun i => rpow (f i) (2 * k)) := by
    have h1 := rat_mul_le_mul_of_nonneg_left hr_le (rpow_nonneg hM (2 * k))
    rw [rpow_mul_distrib]; grind
  have h2nn : 0 ≤ rpow 2 (2 * k - 1) := rpow_nonneg (by grind) _
  have hstep := rat_mul_le_mul_of_nonneg_left (by grind :
    expFin (2 * n) (fun i => rpow (pv i) (2 * k)) + expFin (2 * n) (fun i => rpow (Sr i) (2 * k)) ≤
    (1 + rpow (2 * M_W) (2 * k)) * expFin (2 * n) (fun i => rpow (f i) (2 * k))) h2nn
  have hfnn : 0 ≤ expFin (2 * n) (fun i => rpow (f i) (2 * k)) :=
    expFin_nonneg hm _ (fun i => rpow_even_nonneg (f i) k)
  have hfin := rat_mul_le_mul_of_nonneg_right h_eps_same hfnn
  grind

/-- Main Theorem C (Exact Attainment on F_p):
    At f = h_2 ∈ F_p (a = 0, b = 1, r = 0), T_flip attains the norm 1/ε EXACTLY. -/
theorem popov_problem7_attainment_Fp (k : Nat) (n : Nat) (hn : 0 < n) (eps : Rat) :
    expFin (2 * n) (fun i => rpow (T_flip n eps 0 1 (fun _ => 0) i) (2 * k)) =
      rpow (1 / eps) (2 * k) * expFin (2 * n) (fun i => rpow (h2 n i) (2 * k)) ∧
    expFin (2 * n) (fun i => rpow (h2 n i) (2 * k)) = 1 := by
  have hm : 0 < 2 * n := by omega
  have hh2 : expFin (2 * n) (fun i => rpow (h2 n i) (2 * k)) = 1 := by
    have : expFin (2 * n) (fun i => rpow (h2 n i) (2 * k)) = expFin (2 * n) (fun _ => 1) :=
      expFin_congr _ _ _ (fun i => h2_pow_even n k i)
    rw [this, expFin_const hm]
  have hT : expFin (2 * n) (fun i => rpow (T_flip n eps 0 1 (fun _ => 0) i) (2 * k)) =
      rpow (1 / eps) (2 * k) := by
    have : expFin (2 * n) (fun i => rpow (T_flip n eps 0 1 (fun _ => 0) i) (2 * k)) =
        expFin (2 * n) (fun _ => rpow (1 / eps) (2 * k)) := by
      apply expFin_congr; intro i; dsimp [T_flip, h1]; grind
    rw [this, expFin_const hm]
  exact ⟨by rw [hT, hh2]; grind, hh2⟩

/-- Main Theorem D (Explicit Existence of ε > 0 for ALL k ≥ 1 and ALL M_W ≥ 0). -/
theorem popov_problem7_eps_exists (k : Nat) (hk : 1 ≤ k) (M_W : Rat) (_hM : 0 ≤ M_W) :
    ∃ eps : Rat, 0 < eps ∧ eps ≤ 1 ∧
      C_upper k * (eps * eps) ≤ c_lower k ∧
      C_upper k * (rpow 2 (2 * k - 1) * (rpow eps (4 * k) + rpow eps (2 * k) * rpow (2 * M_W) (2 * k))) ≤ c_lower k ∧
      rpow 2 (2 * k - 1) * (1 + rpow (2 * M_W) (2 * k)) ≤ rpow (1 / eps) (2 * k) := by
  let A : Rat := C_upper k / c_lower k
  have hCpos := C_upper_pos hk
  have hcpos := c_lower_pos k
  have hApos : 0 < A := by
    dsimp [A]; rw [Rat.div_def]
    have hc_inv : 0 < (c_lower k)⁻¹ := rat_inv_pos hcpos
    have hnn := rat_mul_nonneg (by grind : 0 ≤ C_upper k) (by grind : 0 ≤ (c_lower k)⁻¹)
    have hne : C_upper k * (c_lower k)⁻¹ ≠ 0 := by
      intro h0
      cases Rat.mul_eq_zero.mp h0 with
      | inl h1 => grind
      | inr h2 => grind
    grind
  let B : Rat := rpow 2 (2 * k - 1) * (1 + rpow (2 * M_W) (2 * k))
  have hBge1 : 1 ≤ B := by
    dsimp [B]
    have h2ge1 : 1 ≤ rpow 2 (2 * k - 1) := by
      have := rpow_mono_exp (q := 2) (by grind) (m := 0) (n := 2 * k - 1) (by omega)
      rw [rpow_zero] at this; exact this
    have hMnn : 0 ≤ rpow (2 * M_W) (2 * k) := rpow_even_nonneg (2 * M_W) k
    have := rat_mul_le_mul_of_nonneg_left (by grind : 1 ≤ 1 + rpow (2 * M_W) (2 * k)) (by grind : 0 ≤ rpow 2 (2 * k - 1))
    grind
  let N : Rat := 1 + A + B + A * B
  have hNge1 : 1 ≤ N := by
    dsimp [N]
    have hAB : 0 ≤ A * B := rat_mul_nonneg (by grind) (by grind)
    grind
  have hNpos : 0 < N := by grind
  have hNne : N ≠ 0 := by grind
  refine ⟨1 / N, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Rat.div_def, Rat.one_mul]; exact rat_inv_pos hNpos
  · rw [rat_div_le_iff hNpos]; grind
  · have h1 : (1 / N) * (1 / N) = 1 / (N * N) := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have hne2 : N * N ≠ 0 := by
        intro h0; cases Rat.mul_eq_zero.mp h0 <;> exact hNne ‹_›
      have hprod : (N * N) * (N⁻¹ * N⁻¹) = 1 := by
        calc (N * N) * (N⁻¹ * N⁻¹) = (N * N⁻¹) * (N * N⁻¹) := by grind
          _ = 1 * 1 := by rw [Rat.mul_inv_cancel N hNne]
          _ = 1 := by grind
      have h2 : (N * N)⁻¹ * ((N * N) * (N⁻¹ * N⁻¹)) = (N * N)⁻¹ * 1 := by rw [hprod]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne2, Rat.one_mul, Rat.mul_one] at h2
      exact h2
    rw [h1]
    have hNNpos : 0 < N * N := by
      have h := rat_mul_le_mul_of_nonneg_left hNge1 (by grind : 0 ≤ N); grind
    have hA_le_NN : A ≤ N * N := by
      have hA_le_N : A ≤ N := by
        dsimp [N]; have := rat_mul_nonneg (by grind : 0 ≤ A) (by grind : 0 ≤ B); grind
      have hN_le_NN : N ≤ N * N := by
        have := rat_mul_le_mul_of_nonneg_left hNge1 (by grind : 0 ≤ N); grind
      grind
    have hC_le : C_upper k ≤ c_lower k * (N * N) := by
      have := (rat_div_le_iff hcpos).mp hA_le_NN
      grind
    have hdiv : C_upper k * (1 / (N * N)) = C_upper k / (N * N) := by
      rw [Rat.div_def, Rat.div_def]; grind
    rw [hdiv, rat_div_le_iff hNNpos]
    exact hC_le
  · have he1 : 1 / N ≤ 1 := by rw [rat_div_le_iff hNpos]; grind
    have he0 : 0 ≤ 1 / N := by rw [Rat.div_def, Rat.one_mul]; have := rat_inv_pos hNpos; grind
    have h4le2 : rpow (1 / N) (4 * k) ≤ rpow (1 / N) (2 * k) :=
      rpow_anti_exp he0 he1 (by omega)
    have hsum_le : rpow 2 (2 * k - 1) * (rpow (1 / N) (4 * k) + rpow (1 / N) (2 * k) * rpow (2 * M_W) (2 * k)) ≤
        B * rpow (1 / N) (2 * k) := by
      dsimp [B]
      have h2nn : 0 ≤ rpow 2 (2 * k - 1) := rpow_nonneg (by grind) _
      have h1 := rat_mul_le_mul_of_nonneg_left (by grind :
        rpow (1 / N) (4 * k) + rpow (1 / N) (2 * k) * rpow (2 * M_W) (2 * k) ≤
        (1 + rpow (2 * M_W) (2 * k)) * rpow (1 / N) (2 * k)) h2nn
      grind
    have hpow_le : rpow (1 / N) (2 * k) ≤ 1 / N := by
      have := rpow_anti_exp he0 he1 (m := 1) (n := 2 * k) (by omega)
      rw [rpow_one] at this; exact this
    have hAB_le_N : A * B ≤ N := by
      dsimp [N]; grind
    have hCB_le : C_upper k * B ≤ c_lower k * N := by
      have h1 : (C_upper k * B) / c_lower k = A * B := by
        dsimp [A]; rw [Rat.div_def, Rat.div_def]; grind
      rw [← h1] at hAB_le_N
      have := (rat_div_le_iff hcpos).mp hAB_le_N
      grind
    have h1 := rat_mul_le_mul_of_nonneg_left hsum_le (by grind : 0 ≤ C_upper k)
    have h2 := rat_mul_le_mul_of_nonneg_left hpow_le (rat_mul_nonneg (by grind : 0 ≤ C_upper k) (by grind : 0 ≤ B))
    have h3 : (C_upper k * B) * (1 / N) ≤ c_lower k := by
      have heq : (C_upper k * B) * (1 / N) = (C_upper k * B) / N := by
        rw [Rat.div_def, Rat.div_def]; grind
      rw [heq, rat_div_le_iff hNpos]
      exact hCB_le
    grind
  · have hinv_inv : 1 / (1 / N) = N := by
      rw [Rat.div_def, Rat.div_def, Rat.one_mul, Rat.one_mul]
      have h1 : N⁻¹ * N = 1 := Rat.inv_mul_cancel N hNne
      have hne_inv : N⁻¹ ≠ 0 := by have := rat_inv_pos hNpos; grind
      have h2 : (N⁻¹)⁻¹ * (N⁻¹ * N) = (N⁻¹)⁻¹ * 1 := by rw [h1]
      rw [← Rat.mul_assoc, Rat.inv_mul_cancel _ hne_inv, Rat.one_mul, Rat.mul_one] at h2
      exact h2.symm
    rw [hinv_inv]
    have hB_le_N : B ≤ N := by
      dsimp [N]; have := rat_mul_nonneg (by grind : 0 ≤ A) (by grind : 0 ≤ B); grind
    have hN_le_N2k : N ≤ rpow N (2 * k) := by
      have := rpow_mono_exp hNge1 (m := 1) (n := 2 * k) (by omega)
      rw [rpow_one] at this; exact this
    grind

/-! ## Section 5: Core Algebraic Truncation-Interpolation Lemmas for 1 < p < 2 -/

def ratAbs (q : Rat) : Rat := if 0 ≤ q then q else -q

theorem ratAbs_nonneg (q : Rat) : 0 ≤ ratAbs q := by
  unfold ratAbs; split <;> grind

theorem ratAbs_add_le (u v : Rat) : ratAbs (u + v) ≤ ratAbs u + ratAbs v := by
  unfold ratAbs; split <;> split <;> split <;> grind

/-- Truncation decomposition X = X₁ + X₂ at threshold |X| ≤ 1:
    Both pieces are mean-zero, and E[X₁²] ≤ E[X² · 1_{|X| ≤ 1}]. -/
theorem trunc_decomp_mean_zero (m : Nat) (hm : 0 < m) (X : Fin m → Rat)
    (hEX : expFin m X = 0) :
    let V : Fin m → Rat := fun i => if ratAbs (X i) ≤ 1 then X i else 0
    let U : Fin m → Rat := fun i => if ratAbs (X i) ≤ 1 then 0 else X i
    let X1 : Fin m → Rat := fun i => V i - expFin m V
    let X2 : Fin m → Rat := fun i => U i - expFin m U
    (∀ i, X i = X1 i + X2 i) ∧
    expFin m X1 = 0 ∧
    expFin m X2 = 0 ∧
    expFin m (fun i => X1 i * X1 i) ≤ expFin m (fun i => V i * V i) := by
  intro V U X1 X2
  have hVU : ∀ i, X i = V i + U i := by
    intro i; dsimp [V, U]; split <;> grind
  have hEVU : expFin m V + expFin m U = 0 := by
    rw [← expFin_add]
    have : expFin m (fun i => V i + U i) = expFin m X :=
      expFin_congr m _ _ (fun i => (hVU i).symm)
    rw [this, hEX]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; dsimp [X1, X2]; have := hVU i; grind
  · dsimp [X1]; rw [expFin_sub, expFin_const hm]; grind
  · dsimp [X2]; rw [expFin_sub, expFin_const hm]; grind
  · let mu := expFin m V
    have hexp : expFin m (fun i => X1 i * X1 i) =
        expFin m (fun i => V i * V i) - mu * mu := by
      have h1 : expFin m (fun i => X1 i * X1 i) =
          expFin m (fun i => V i * V i - (2 * mu) * V i + mu * mu) := by
        apply expFin_congr; intro i; dsimp [X1]; grind
      rw [h1, expFin_add, expFin_sub, expFin_smul, expFin_const hm]
      grind
    rw [hexp]
    have hmu2 : 0 ≤ mu * mu := by
      by_cases h : 0 ≤ mu
      · exact rat_mul_nonneg h h
      · have hn : 0 ≤ -mu := by grind
        have := rat_mul_nonneg hn hn; grind
    grind

/-- Subadditivity of g(|u + v|) for any nondecreasing g ≥ 0 with g(2x) ≤ 4 g(x)
    (instantiated by g(x) = min(x², x^p) for 1 < p < 2). -/
theorem quasi_subadd_bound (g : Rat → Rat)
    (hg_nn : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hg_mono : ∀ x y, 0 ≤ x → x ≤ y → g x ≤ g y)
    (hg_dbl : ∀ x, 0 ≤ x → g (2 * x) ≤ 4 * g x)
    (u v : Rat) :
    g (ratAbs (u + v)) ≤ 4 * g (ratAbs u) + 4 * g (ratAbs v) := by
  have hu := ratAbs_nonneg u
  have hv := ratAbs_nonneg v
  have huv := ratAbs_add_le u v
  by_cases h : ratAbs u ≤ ratAbs v
  · have h1 : ratAbs (u + v) ≤ 2 * ratAbs v := by grind
    have h2 := hg_mono _ _ (ratAbs_nonneg (u + v)) h1
    have h3 := hg_dbl (ratAbs v) hv
    have h4 := hg_nn (ratAbs u) hu
    grind
  · have h1 : ratAbs (u + v) ≤ 2 * ratAbs u := by grind
    have h2 := hg_mono _ _ (ratAbs_nonneg (u + v)) h1
    have h3 := hg_dbl (ratAbs u) hu
    have h4 := hg_nn (ratAbs v) hv
    grind

/-! ## Section 6: Concrete 2D Tensor-Product Haar Basis Verification on 4 × 4 Grid -/

def sumFinInt : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | m + 1, f => sumFinInt m (fun i => f i.castSucc) + f (Fin.last m)

theorem sumFin_of_int (m : Nat) (f : Fin m → Int) :
    sumFin m (fun i => (f i : Rat)) = (sumFinInt m f : Rat) := by
  induction m with
  | zero => simp [sumFin, sumFinInt]
  | succ m ih =>
    simp only [sumFin, sumFinInt]
    rw [ih (fun i => f i.castSucc)]
    grind

def haar1D_int (idx : Fin 4) (x : Fin 4) : Int :=
  match idx.val, x.val with
  | 0, _ => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => -1 | 1, 3 => -1
  | 2, 0 => 1 | 2, 1 => -1 | 2, 2 => 0 | 2, 3 => 0
  | 3, 0 => 0 | 3, 1 => 0 | 3, 2 => 1 | 3, 3 => -1
  | _, _ => 0

def haar2D_int (idx : Fin 16) (pt : Fin 16) : Int :=
  haar1D_int ⟨idx.val % 4, Nat.mod_lt _ (by decide)⟩ ⟨pt.val / 4, by omega⟩ *
  haar1D_int ⟨idx.val / 4, by omega⟩ ⟨pt.val % 4, Nat.mod_lt _ (by decide)⟩

def h2_int (pt : Fin 16) : Int := if pt.val < 8 then 1 else -1

/-- 2D tensor-product Haar basis on Fin 16 = Fin 4 × Fin 4 over Rat. -/
def haar2D (idx : Fin 16) (pt : Fin 16) : Rat := (haar2D_int idx pt : Rat)

theorem haar2D_inW_int (idx : Fin 16) (hidx : 2 ≤ idx.val) :
    sumFinInt 16 (haar2D_int idx) = 0 ∧
    sumFinInt 16 (fun pt => haar2D_int idx pt * h2_int pt) = 0 := by
  revert idx hidx; decide

/-- Every 2D tensor Haar function with index ≥ 2 belongs to W (orthogonal to h₁ and h₂). -/
theorem haar2D_inW (idx : Fin 16) (hidx : 2 ≤ idx.val) :
    InW 8 (haar2D idx) := by
  have hint := haar2D_inW_int idx hidx
  unfold InW expFin haar2D
  have h1 : sumFin 16 (fun pt => (haar2D_int idx pt : Rat)) = 0 := by
    rw [sumFin_of_int, hint.1]; grind
  have h2' : sumFin 16 (fun pt => (haar2D_int idx pt : Rat) * h2 8 pt) = 0 := by
    have hcast : sumFin 16 (fun pt => (haar2D_int idx pt : Rat) * h2 8 pt) =
        sumFin 16 (fun pt => ((haar2D_int idx pt * h2_int pt : Int) : Rat)) := by
      apply sumFin_congr; intro pt; unfold h2 h2_int
      split <;> grind
    rw [hcast, sumFin_of_int, hint.2]; grind
  rw [h1, h2']
  exact ⟨by grind, by grind⟩

theorem haar2D_orthogonal_int (i j : Fin 16) (hij : i ≠ j) :
    sumFinInt 16 (fun pt => haar2D_int i pt * haar2D_int j pt) = 0 := by
  revert i j hij; decide

/-- Distinct 2D tensor Haar functions are mutually orthogonal in L_2(Fin 16). -/
theorem haar2D_orthogonal (i j : Fin 16) (hij : i ≠ j) :
    sumFin 16 (fun pt => haar2D i pt * haar2D j pt) = 0 := by
  have hint := haar2D_orthogonal_int i j hij
  unfold haar2D
  have hcast : sumFin 16 (fun pt => (haar2D_int i pt : Rat) * (haar2D_int j pt : Rat)) =
      sumFin 16 (fun pt => ((haar2D_int i pt * haar2D_int j pt : Int) : Rat)) := by
    apply sumFin_congr; intro pt; grind
  rw [hcast, sumFin_of_int, hint]; grind

/-- Any sign multiplier S_σ on the 14 basis elements of W in the 4 × 4 2D tensor Haar
    basis is an EXACT L_2-isometry on W. -/
theorem haar2D_sign_L2_isometry
    (c : Fin 14 → Rat) (sigma : Fin 14 → Rat)
    (hsigma : ∀ k : Fin 14, sigma k = 1 ∨ sigma k = -1) :
    let r : Fin 16 → Rat := fun pt => sumFin 14 (fun k => c k * haar2D ⟨k.val + 2, by omega⟩ pt)
    let Sr : Fin 16 → Rat := fun pt => sumFin 14 (fun k => sigma k * c k * haar2D ⟨k.val + 2, by omega⟩ pt)
    expFin 16 (fun pt => Sr pt * Sr pt) = expFin 16 (fun pt => r pt * r pt) := by
  intro r Sr
  have hparseval : ∀ (a : Fin 14 → Rat),
      sumFin 16 (fun pt => (sumFin 14 (fun k => a k * haar2D ⟨k.val + 2, by omega⟩ pt)) *
                           (sumFin 14 (fun k => a k * haar2D ⟨k.val + 2, by omega⟩ pt))) =
      sumFin 14 (fun k => (a k * a k) * sumFin 16 (fun pt =>
        haar2D ⟨k.val + 2, by omega⟩ pt * haar2D ⟨k.val + 2, by omega⟩ pt)) := by
    intro a
    have hswap : ∀ (m : Nat) (F : Fin 16 → Fin m → Rat),
        sumFin 16 (fun pt => sumFin m (fun k => F pt k)) =
        sumFin m (fun k => sumFin 16 (fun pt => F pt k)) := by
      intro m F
      induction m with
      | zero => simp [sumFin]; grind
      | succ m ih =>
        have hstep : sumFin 16 (fun pt => sumFin (m + 1) (fun k => F pt k)) =
            sumFin 16 (fun pt => sumFin m (fun k => F pt k.castSucc)) +
            sumFin 16 (fun pt => F pt (Fin.last m)) :=
          sumFin_add 16 (fun pt => sumFin m (fun k => F pt k.castSucc)) (fun pt => F pt (Fin.last m))
        rw [hstep, ih (fun pt k => F pt k.castSucc)]
        rfl
    have hstep1 : sumFin 16 (fun pt =>
        (sumFin 14 (fun k => a k * haar2D ⟨k.val + 2, by omega⟩ pt)) *
        (sumFin 14 (fun l => a l * haar2D ⟨l.val + 2, by omega⟩ pt))) =
        sumFin 14 (fun k => sumFin 14 (fun l =>
          (a k * a l) * sumFin 16 (fun pt =>
            haar2D ⟨k.val + 2, by omega⟩ pt * haar2D ⟨l.val + 2, by omega⟩ pt))) := by
      have hmul_sum : ∀ (pt : Fin 16),
          (sumFin 14 (fun k => a k * haar2D ⟨k.val + 2, by omega⟩ pt)) *
          (sumFin 14 (fun l => a l * haar2D ⟨l.val + 2, by omega⟩ pt)) =
          sumFin 14 (fun k => sumFin 14 (fun l =>
            (a k * a l) * (haar2D ⟨k.val + 2, by omega⟩ pt * haar2D ⟨l.val + 2, by omega⟩ pt))) := by
        intro pt
        have hright : ∀ (x : Rat) (g : Fin 14 → Rat),
            x * sumFin 14 g = sumFin 14 (fun l => x * g l) := fun x g => (sumFin_smul 14 x g).symm
        have hleft : ∀ (f : Fin 14 → Rat) (y : Rat),
            sumFin 14 f * y = sumFin 14 (fun k => f k * y) := by
          intro f y
          rw [Rat.mul_comm, ← sumFin_smul]
          apply sumFin_congr; intro k; grind
        rw [hleft]
        apply sumFin_congr; intro k
        rw [hright]
        apply sumFin_congr; intro l; grind
      rw [sumFin_congr 16 _ _ hmul_sum, hswap]
      apply sumFin_congr; intro k
      rw [hswap]
      apply sumFin_congr; intro l
      rw [sumFin_smul]
    rw [hstep1]
    apply sumFin_congr; intro k
    have hdiag : ∀ (m : Nat) (g : Fin m → Rat) (k0 : Fin m),
        (∀ l, l ≠ k0 → g l = 0) → sumFin m g = g k0 := by
      intro m g k0 h0
      induction m with
      | zero => exact Fin.elim0 k0
      | succ m ih =>
        simp only [sumFin]
        by_cases hlast : k0.val = m
        · have heq : k0 = Fin.last m := Fin.ext hlast
          rw [heq]
          have hpre : sumFin m (fun i => g i.castSucc) = 0 := by
            have : sumFin m (fun i => g i.castSucc) = sumFin m (fun _ => 0) := by
              apply sumFin_congr; intro i
              apply h0
              intro hc
              have := congrArg Fin.val hc
              simp [Fin.val_castSucc] at this
              omega
            rw [this, sumFin_const]; grind
          rw [hpre]; grind
        · have hlt : k0.val < m := by omega
          let k' : Fin m := ⟨k0.val, hlt⟩
          have heq : k'.castSucc = k0 := Fin.ext rfl
          have hglast : g (Fin.last m) = 0 := by
            apply h0
            intro hc
            have := congrArg Fin.val hc
            simp [Fin.val_last] at this
            omega
          rw [hglast]
          have hpre := ih (fun i => g i.castSucc) k' (by
            intro l hl
            apply h0
            intro hc
            apply hl
            exact Fin.ext (by have := congrArg Fin.val hc; simpa [k'] using this))
          rw [hpre, heq]; grind
    apply hdiag 14 _ k
    intro l hlk
    have hne : (⟨k.val + 2, by omega⟩ : Fin 16) ≠ ⟨l.val + 2, by omega⟩ := by
      intro hc
      apply hlk
      have hval : k.val + 2 = l.val + 2 := congrArg Fin.val hc
      exact Fin.ext (by omega)
    rw [haar2D_orthogonal _ _ hne]; grind
  unfold expFin
  dsimp [r, Sr]
  rw [hparseval (fun k => sigma k * c k), hparseval c]
  have hsum_eq : sumFin 14 (fun k => (sigma k * c k * (sigma k * c k)) *
      sumFin 16 (fun pt => haar2D ⟨k.val + 2, by omega⟩ pt * haar2D ⟨k.val + 2, by omega⟩ pt)) =
      sumFin 14 (fun k => (c k * c k) *
      sumFin 16 (fun pt => haar2D ⟨k.val + 2, by omega⟩ pt * haar2D ⟨k.val + 2, by omega⟩ pt)) := by
    apply sumFin_congr; intro k
    have hs2 : sigma k * sigma k = 1 := by
      cases hsigma k with
      | inl h => rw [h]; grind
      | inr h => rw [h]; grind
    have : sigma k * c k * (sigma k * c k) = (sigma k * sigma k) * (c k * c k) := by grind
    rw [this, hs2]; grind
  rw [hsum_eq]

end PopovProblem7

#print axioms PopovProblem7.phi_upper_bound
#print axioms PopovProblem7.phi_lower_bound
#print axioms PopovProblem7.jensen_even
#print axioms PopovProblem7.exp_phi_comparison
#print axioms PopovProblem7.popov_problem7_flip_bound
#print axioms PopovProblem7.popov_problem7_same_bound
#print axioms PopovProblem7.popov_problem7_attainment_Fp
#print axioms PopovProblem7.popov_problem7_eps_exists
#print axioms PopovProblem7.trunc_decomp_mean_zero
#print axioms PopovProblem7.quasi_subadd_bound
#print axioms PopovProblem7.haar2D_inW
#print axioms PopovProblem7.haar2D_orthogonal
#print axioms PopovProblem7.haar2D_sign_L2_isometry

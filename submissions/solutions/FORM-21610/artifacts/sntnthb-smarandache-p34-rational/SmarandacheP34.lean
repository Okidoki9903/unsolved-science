/-
  SmarandacheP34.lean
  Complete resolution of Unsolved Problem 34 (Case 12: rational exponents y = m/n ∈ ℚ \ ℤ)
  from Florentin Smarandache, "Thirty-Six Unsolved Problems in Number Theory" (arXiv:math/0010143).

  Pure standalone Lean 4 (Init-only, zero external imports, zero incomplete proofs, zero custom axioms).
-/

namespace SmarandacheP34

/-! ## Section 1: Elementary Nat Power and Exponential Inequalities -/

theorem nat_pow_pos {a : Nat} (ha : 0 < a) (k : Nat) : 0 < a ^ k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih => exact Nat.mul_pos ih ha

theorem nat_pow_le_pow_left {a b : Nat} (h : a ≤ b) (k : Nat) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Nat.le_refl 1
  | succ k ih => exact Nat.mul_le_mul ih h

theorem nat_pow_lt_pow_left {a b : Nat} (h : a < b) {k : Nat} (hk : 1 ≤ k) : a ^ k < b ^ k := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have h1 : a ^ (k + 1) < b ^ (k + 1) := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) h
      have h2 : a ^ (k + 1) * a ≤ a ^ (k + 1) * b := Nat.mul_le_mul_left _ (Nat.le_of_lt h)
      have h3 : a ^ (k + 1) * b < b ^ (k + 1) * b := Nat.mul_lt_mul_of_pos_right h1 hb
      exact Nat.lt_of_le_of_lt h2 h3

theorem nat_pow_le_pow_right {a : Nat} (ha : 1 ≤ a) {m n : Nat} (h : m ≤ n) : a ^ m ≤ a ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    calc a ^ m ≤ a ^ _ := ih
      _ = a ^ _ * 1 := (Nat.mul_one _).symm
      _ ≤ a ^ _ * a := Nat.mul_le_mul_left _ ha

theorem nat_pow_lt_pow_right {a : Nat} (ha : 2 ≤ a) {m n : Nat} (h : m < n) : a ^ m < a ^ n := by
  have h1 : a ^ m * 1 < a ^ m * a :=
    Nat.mul_lt_mul_of_pos_left (Nat.lt_of_lt_of_le (by decide) ha) (nat_pow_pos (by omega) m)
  rw [Nat.mul_one] at h1
  exact Nat.lt_of_lt_of_le h1 (nat_pow_le_pow_right (by omega) h)

/-- Bernoulli's inequality in Nat: `a^(n+1) + n * a^n * b ≤ a * (a + b)^n`. -/
theorem bernoulli_nat (a b n : Nat) : a ^ (n + 1) + n * a ^ n * b ≤ a * (a + b) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : a * (a + b) ^ (n + 1) = a * (a + b) ^ n * a + a * (a + b) ^ n * b := by
      rw [Nat.pow_succ, Nat.mul_add, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc]
    have h1 : (a ^ (n + 1) + n * a ^ n * b) * a ≤ a * (a + b) ^ n * a :=
      Nat.mul_le_mul_right a ih
    have h2 : a ^ (n + 1) * b ≤ a * (a + b) ^ n * b := by
      have ha : a ^ n ≤ (a + b) ^ n := nat_pow_le_pow_left (Nat.le_add_right a b) n
      have hmul : a * a ^ n ≤ a * (a + b) ^ n := Nat.mul_le_mul_left a ha
      have heq : a ^ (n + 1) = a * a ^ n := by rw [Nat.pow_succ]; ac_rfl
      rw [heq]
      exact Nat.mul_le_mul_right b hmul
    rw [hstep]
    have hlhs : a ^ (n + 2) + (n + 1) * a ^ (n + 1) * b =
        (a ^ (n + 1) + n * a ^ n * b) * a + a ^ (n + 1) * b := by
      have hpow : a ^ (n + 2) = a ^ (n + 1) * a := Nat.pow_succ a (n + 1)
      have hcomm : n * a ^ n * b * a = n * a ^ (n + 1) * b := by
        rw [Nat.pow_succ]; ac_rfl
      have hdist : (n + 1) * a ^ (n + 1) * b = n * a ^ (n + 1) * b + a ^ (n + 1) * b := by
        rw [Nat.add_mul n 1, Nat.one_mul, Nat.add_mul]
      rw [hpow, hdist, Nat.add_mul, hcomm, Nat.add_assoc]
    rw [hlhs]
    exact Nat.add_le_add h1 h2

/-- Key lemma: `(2*n + 1)^j * n ≤ (n + j) * (2*n)^j` for all `j ≤ n` and `n ≥ 1`. -/
theorem one_plus_inv_2n_aux {n : Nat} (_hn : 1 ≤ n) :
    ∀ j, j ≤ n → (2 * n + 1) ^ j * n ≤ (n + j) * (2 * n) ^ j := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have hj_le : j ≤ n := Nat.le_of_succ_le hj
    have hprev := ih hj_le
    have h2 : (2 * n + 1) ^ j * n * (2 * n + 1) ≤ (n + j) * (2 * n) ^ j * (2 * n + 1) :=
      Nat.mul_le_mul_right (2 * n + 1) hprev
    have h3 : (n + j) * (2 * n + 1) ≤ (n + (j + 1)) * (2 * n) := by
      have e1 : (n + j) * (2 * n + 1) = (n + j) * (2 * n) + (n + j) := by
        rw [Nat.mul_add, Nat.mul_one]
      have e2 : (n + (j + 1)) * (2 * n) = (n + j) * (2 * n) + 2 * n := by
        have : n + (j + 1) = (n + j) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      omega
    have h4 : (n + j) * (2 * n) ^ j * (2 * n + 1) ≤ (n + (j + 1)) * (2 * n) ^ (j + 1) := by
      rw [Nat.pow_succ]
      have e1 : (n + j) * (2 * n) ^ j * (2 * n + 1) = (n + j) * (2 * n + 1) * (2 * n) ^ j := by ac_rfl
      have e2 : (n + (j + 1)) * ((2 * n) ^ j * (2 * n)) = (n + (j + 1)) * (2 * n) * (2 * n) ^ j := by ac_rfl
      rw [e1, e2]
      exact Nat.mul_le_mul_right _ h3
    have h5 : (2 * n + 1) ^ (j + 1) * n = (2 * n + 1) ^ j * n * (2 * n + 1) := by
      rw [Nat.pow_succ]; ac_rfl
    rw [h5]
    exact Nat.le_trans h2 h4

/-- Strict bound: `(2*n + 1)^n < 2 * (2*n)^n` for all `n ≥ 1`. -/
theorem one_plus_inv_2n_pow_lt_two {n : Nat} (hn : 1 ≤ n) :
    (2 * n + 1) ^ n < 2 * (2 * n) ^ n := by
  have hprev := one_plus_inv_2n_aux hn (n - 1) (Nat.sub_le n 1)
  have hsub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hstep : (n + (n - 1)) * (2 * n + 1) < 2 * n * (2 * n) := by
    have e1 : (n + (n - 1)) * (2 * n + 1) = (2 * n - 1) * (2 * n) + (2 * n - 1) := by
      have : n + (n - 1) = 2 * n - 1 := by omega
      rw [this, Nat.mul_add, Nat.mul_one]
    have e2 : (2 * n - 1) * (2 * n) + 2 * n = 2 * n * (2 * n) := by
      have h2n : 1 ≤ 2 * n := by omega
      have h := Nat.add_mul (2 * n - 1) 1 (2 * n)
      rw [Nat.one_mul, Nat.sub_add_cancel h2n] at h
      exact h.symm
    omega
  have hmul : (2 * n + 1) ^ n * n < 2 * (2 * n) ^ n * n := by
    have hpow : (2 * n + 1) ^ n * n = (2 * n + 1) ^ (n - 1) * n * (2 * n + 1) := by
      have hp : (2 * n + 1) ^ n = (2 * n + 1) ^ (n - 1) * (2 * n + 1) := by
        have := Nat.pow_succ (2 * n + 1) (n - 1)
        exact hsub ▸ this
      rw [hp]; ac_rfl
    have h1 : (2 * n + 1) ^ (n - 1) * n * (2 * n + 1) ≤
        (n + (n - 1)) * (2 * n) ^ (n - 1) * (2 * n + 1) :=
      Nat.mul_le_mul_right _ hprev
    have h2 : (n + (n - 1)) * (2 * n) ^ (n - 1) * (2 * n + 1) <
        2 * n * (2 * n) * (2 * n) ^ (n - 1) := by
      have e : (n + (n - 1)) * (2 * n) ^ (n - 1) * (2 * n + 1) =
          (n + (n - 1)) * (2 * n + 1) * (2 * n) ^ (n - 1) := by ac_rfl
      rw [e]
      exact Nat.mul_lt_mul_of_pos_right hstep (nat_pow_pos (by omega) (n - 1))
    have h3 : 2 * n * (2 * n) * (2 * n) ^ (n - 1) = 2 * (2 * n) ^ n * n := by
      have hp : (2 * n) ^ n = (2 * n) ^ (n - 1) * (2 * n) := by
        have := Nat.pow_succ (2 * n) (n - 1)
        exact hsub ▸ this
      rw [hp]; ac_rfl
    rw [hpow]
    exact Nat.lt_of_le_of_lt h1 (h3 ▸ h2)
  exact Nat.lt_of_mul_lt_mul_right hmul

/-- For `a ≥ 2*n ≥ 2`, `(a + 1)^n < 2 * a^n`. -/
theorem step_pow_lt_two {a n : Nat} (hn : 1 ≤ n) (ha : 2 * n ≤ a) :
    (a + 1) ^ n < 2 * a ^ n := by
  have h1 : (a + 1) * (2 * n) ≤ a * (2 * n + 1) := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one]
    have : a * (2 * n) = (2 * n) * a := Nat.mul_comm _ _
    omega
  have h2 : (a + 1) ^ n * (2 * n) ^ n ≤ a ^ n * (2 * n + 1) ^ n := by
    have h := nat_pow_le_pow_left h1 n
    rw [Nat.mul_pow (a + 1) (2 * n), Nat.mul_pow a (2 * n + 1)] at h
    exact h
  have h3 : a ^ n * (2 * n + 1) ^ n < a ^ n * (2 * (2 * n) ^ n) :=
    Nat.mul_lt_mul_of_pos_left (one_plus_inv_2n_pow_lt_two hn) (nat_pow_pos (by omega) n)
  have h4 : (a + 1) ^ n * (2 * n) ^ n < (2 * a ^ n) * (2 * n) ^ n := by
    have heq : a ^ n * (2 * (2 * n) ^ n) = (2 * a ^ n) * (2 * n) ^ n := by ac_rfl
    exact Nat.lt_of_le_of_lt h2 (heq ▸ h3)
  exact Nat.lt_of_mul_lt_mul_right h4

/-- For all `m ≥ 1, n ≥ 1`, `m^n < 2^m * n^n`. -/
theorem m_pow_lt_two_pow {m n : Nat} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    m ^ n < 2 ^ m * n ^ n := by
  by_cases hle : m ≤ 2 * n
  · by_cases hle1 : m ≤ n
    · have h1 : m ^ n ≤ n ^ n := nat_pow_le_pow_left hle1 n
      have h2 : 1 < 2 ^ m := nat_pow_lt_pow_right (by decide) hm
      have h3 : 1 * n ^ n < 2 ^ m * n ^ n :=
        Nat.mul_lt_mul_of_pos_right h2 (nat_pow_pos hn n)
      rw [Nat.one_mul] at h3
      exact Nat.lt_of_le_of_lt h1 h3
    · have hgt : n < m := Nat.lt_of_not_le hle1
      have h1 : m ^ n ≤ (2 * n) ^ n := nat_pow_le_pow_left hle n
      rw [Nat.mul_pow] at h1
      have h2 : 2 ^ n < 2 ^ m := nat_pow_lt_pow_right (by decide) hgt
      have h3 : 2 ^ n * n ^ n < 2 ^ m * n ^ n :=
        Nat.mul_lt_mul_of_pos_right h2 (nat_pow_pos hn n)
      exact Nat.lt_of_le_of_lt h1 h3
  · have haux : ∀ d, (2 * n + d) ^ n < 2 ^ (2 * n + d) * n ^ n := by
      intro d
      induction d with
      | zero =>
        rw [Nat.add_zero, Nat.mul_pow]
        have h2 : 2 ^ n < 2 ^ (2 * n) := nat_pow_lt_pow_right (by decide) (by omega)
        exact Nat.mul_lt_mul_of_pos_right h2 (nat_pow_pos hn n)
      | succ d ih =>
        have hstep := step_pow_lt_two hn (a := 2 * n + d) (by omega)
        have hadd : 2 * n + (d + 1) = (2 * n + d) + 1 := by omega
        rw [hadd]
        calc ((2 * n + d) + 1) ^ n
            < 2 * (2 * n + d) ^ n := hstep
          _ < 2 * (2 ^ (2 * n + d) * n ^ n) := Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 2 ^ ((2 * n + d) + 1) * n ^ n := by rw [Nat.pow_succ]; ac_rfl
    have heq : 2 * n + (m - 2 * n) = m := by omega
    rw [← heq]
    exact haux (m - 2 * n)

/-- For all `n ≥ 1` and `m > n`, `(n + m)^n < 2^m * n^n`. -/
theorem nm_pow_lt_two_pow {m n : Nat} (hn : 1 ≤ n) (hm : n < m) :
    (n + m) ^ n < 2 ^ m * n ^ n := by
  have haux : ∀ d, (n + (n + 1 + d)) ^ n < 2 ^ (n + 1 + d) * n ^ n := by
    intro d
    induction d with
    | zero =>
      have h1 : n + (n + 1 + 0) = 2 * n + 1 := by omega
      rw [h1, Nat.add_zero]
      have h2 := one_plus_inv_2n_pow_lt_two hn
      have h3 : 2 * (2 * n) ^ n = 2 ^ (n + 1) * n ^ n := by
        rw [Nat.mul_pow, Nat.pow_succ]; ac_rfl
      exact h3 ▸ h2
    | succ d ih =>
      have hstep := step_pow_lt_two hn (a := n + (n + 1 + d)) (by omega)
      have h1 : n + (n + 1 + (d + 1)) = (n + (n + 1 + d)) + 1 := by omega
      have h2 : n + 1 + (d + 1) = (n + 1 + d) + 1 := by omega
      rw [h1, h2]
      calc ((n + (n + 1 + d)) + 1) ^ n
          < 2 * (n + (n + 1 + d)) ^ n := hstep
        _ < 2 * (2 ^ (n + 1 + d) * n ^ n) := Nat.mul_lt_mul_of_pos_left ih (by decide)
        _ = 2 ^ ((n + 1 + d) + 1) * n ^ n := by rw [Nat.pow_succ]; ac_rfl
  have heq : n + 1 + (m - (n + 1)) = m := by omega
  rw [← heq]
  exact haux (m - (n + 1))

/-- Helper: `(a + r)^n < 2^r * a^n` for `a ≥ 2*n ≥ 2` and `r ≥ 1`. -/
theorem add_r_pow_lt_two_pow {a n r : Nat} (hn : 1 ≤ n) (ha : 2 * n ≤ a) (hr : 1 ≤ r) :
    (a + r) ^ n < 2 ^ r * a ^ n := by
  cases r with
  | zero => omega
  | succ r =>
    induction r with
    | zero => simpa using step_pow_lt_two hn ha
    | succ r ih =>
      have hprev := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hstep := step_pow_lt_two hn (a := a + (r + 1)) (by omega)
      have hadd : a + (r + 2) = (a + (r + 1)) + 1 := by omega
      rw [hadd]
      calc ((a + (r + 1)) + 1) ^ n
          < 2 * (a + (r + 1)) ^ n := hstep
        _ < 2 * (2 ^ (r + 1) * a ^ n) := Nat.mul_lt_mul_of_pos_left hprev (by decide)
        _ = 2 ^ (r + 2) * a ^ n := by rw [Nat.pow_succ 2 (r + 1)]; ac_rfl

/-- Regime A1 (`m > 2*n`, `k ≥ 2`): `(k*n + m)^n < k^m * n^n`. -/
theorem pos_gt_two_no_ge_two {k m n : Nat} (hk : 2 ≤ k) (hn : 1 ≤ n) (hm : 2 * n < m) :
    (k * n + m) ^ n < k ^ m * n ^ n := by
  let r := m - 2 * n
  have hr : 1 ≤ r := by omega
  have hm_eq : m = 2 * n + r := by omega
  have h1 : k * n + m ≤ k * k * n + r := by
    have hk2 : k + 2 ≤ k * k := by
      have hmul : 2 * k ≤ k * k := Nat.mul_le_mul_right k hk
      omega
    have hkn : (k + 2) * n ≤ k * k * n := Nat.mul_le_mul_right n hk2
    rw [hm_eq]
    have : k * n + (2 * n + r) = (k + 2) * n + r := by
      rw [Nat.add_mul]; omega
    omega
  have h2 : (k * n + m) ^ n ≤ (k * k * n + r) ^ n := nat_pow_le_pow_left h1 n
  have ha : 2 * n ≤ k * k * n := by
    have : 2 * 2 ≤ k * k := Nat.mul_le_mul hk hk
    exact Nat.mul_le_mul_right n (by omega)
  have h3 : (k * k * n + r) ^ n < 2 ^ r * (k * k * n) ^ n :=
    add_r_pow_lt_two_pow hn ha hr
  have h4 : 2 ^ r * (k * k * n) ^ n ≤ k ^ r * (k * k * n) ^ n :=
    Nat.mul_le_mul_right _ (nat_pow_le_pow_left hk r)
  have h5 : k ^ r * (k * k * n) ^ n = k ^ m * n ^ n := by
    rw [hm_eq, Nat.mul_pow, Nat.mul_pow, Nat.pow_add]
    have hkk : k ^ n * k ^ n = k ^ (2 * n) := by
      rw [← Nat.pow_add]
      have : n + n = 2 * n := by omega
      rw [this]
    calc k ^ r * (k ^ n * k ^ n * n ^ n)
        = k ^ r * (k ^ (2 * n) * n ^ n) := by rw [hkk]
      _ = k ^ (2 * n) * k ^ r * n ^ n := by ac_rfl
  exact Nat.lt_of_le_of_lt h2 (Nat.lt_of_lt_of_le h3 (h5 ▸ h4))

/-- Regime A2 (`n < m`, `k ≥ 1`): upper bound `(k*n + m)^n < (k+1)^m * n^n` ALWAYS holds. -/
theorem pos_one_two_upper {k m n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm1 : n < m) :
    (k * n + m) ^ n < (k + 1) ^ m * n ^ n := by
  let r := m - n
  have hr : 1 ≤ r := by omega
  have hm_eq : m = n + r := by omega
  have hsum : k * n + m = (k + 1) * n + r := by
    rw [hm_eq, Nat.add_mul, Nat.one_mul]; omega
  rw [hsum]
  have ha : 2 * n ≤ (k + 1) * n := Nat.mul_le_mul_right n (by omega)
  have h1 : ((k + 1) * n + r) ^ n < 2 ^ r * ((k + 1) * n) ^ n :=
    add_r_pow_lt_two_pow hn ha hr
  have h2 : 2 ^ r * ((k + 1) * n) ^ n ≤ (k + 1) ^ r * ((k + 1) * n) ^ n :=
    Nat.mul_le_mul_right _ (nat_pow_le_pow_left (by omega) r)
  have h3 : (k + 1) ^ r * ((k + 1) * n) ^ n = (k + 1) ^ m * n ^ n := by
    rw [hm_eq, Nat.mul_pow, Nat.pow_add]; ac_rfl
  exact Nat.lt_of_lt_of_le h1 (h3 ▸ h2)

/-- Regime A2 monotonicity: once `(k*n + m)^n < k^m * n^n`, it stays strict for `k + 1`. -/
theorem pos_one_two_mono {k m n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) (hm : n < m)
    (h : (k * n + m) ^ n < k ^ m * n ^ n) :
    ((k + 1) * n + m) ^ n < (k + 1) ^ m * n ^ n := by
  have hbase : ((k + 1) * n + m) * k < (k + 1) * (k * n + m) := by
    rw [Nat.add_mul, Nat.mul_add]
    have h1 : (k + 1) * (k * n) = (k + 1) * n * k := by ac_rfl
    have h2 : k * m < (k + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    have h3 : m * k = k * m := Nat.mul_comm m k
    omega
  have hpow : (((k + 1) * n + m) * k) ^ n < ((k + 1) * (k * n + m)) ^ n :=
    nat_pow_lt_pow_left hbase hn
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hmul1 : ((k + 1) * n + m) ^ n * k ^ m < (k + 1) ^ n * (k * n + m) ^ n * k ^ (m - n) := by
    have hkm : k ^ m = k ^ n * k ^ (m - n) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hm)]
    rw [hkm, ← Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right hpow (nat_pow_pos hk (m - n))
  have hmul2 : (k + 1) ^ n * (k * n + m) ^ n * k ^ (m - n) <
      (k + 1) ^ n * (k ^ m * n ^ n) * k ^ (m - n) :=
    Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left h (nat_pow_pos (by omega) n))
      (nat_pow_pos hk (m - n))
  have hmul3 : (k + 1) ^ n * (k ^ m * n ^ n) * k ^ (m - n) ≤
      (k + 1) ^ m * n ^ n * k ^ m := by
    have h1 : (k + 1) ^ n * k ^ (m - n) ≤ (k + 1) ^ m := by
      have hm_eq : (k + 1) ^ m = (k + 1) ^ n * (k + 1) ^ (m - n) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hm)]
      rw [hm_eq]
      exact Nat.mul_le_mul_left _ (nat_pow_le_pow_left (Nat.le_succ k) (m - n))
    have h2 : (k + 1) ^ n * (k ^ m * n ^ n) * k ^ (m - n) =
        ((k + 1) ^ n * k ^ (m - n)) * (n ^ n * k ^ m) := by ac_rfl
    have h3 : (k + 1) ^ m * n ^ n * k ^ m = (k + 1) ^ m * (n ^ n * k ^ m) := by ac_rfl
    rw [h2, h3]
    exact Nat.mul_le_mul_right _ h1
  exact Nat.lt_of_mul_lt_mul_right (Nat.lt_of_lt_of_le (Nat.lt_trans hmul1 hmul2) hmul3)

/-- Regime A2 finiteness bound: for `k ≥ 3^n`, `(k*n + m)^n < k^m * n^n`. -/
theorem pos_one_two_bound {k m n : Nat} (hn : 1 ≤ n) (hm1 : n < m) (hm2 : m < 2 * n)
    (hk : 3 ^ n ≤ k) :
    (k * n + m) ^ n < k ^ m * n ^ n := by
  have hk1 : 1 ≤ k := Nat.le_trans (nat_pow_pos (by decide) n) hk
  have h1 : k * n + m < 3 * k * n := by
    have : 2 * n ≤ 2 * k * n := Nat.mul_le_mul_right n (by omega)
    have : 3 * k * n = k * n + 2 * k * n := by
      have : 3 * k = k + 2 * k := by omega
      rw [this, Nat.add_mul]
    omega
  have h2 : (k * n + m) ^ n < (3 * k * n) ^ n := nat_pow_lt_pow_left h1 hn
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  have h3 : 3 ^ n * k ^ n * n ^ n ≤ k ^ m * n ^ n := by
    have h4 : 3 ^ n * k ^ n ≤ k ^ (n + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm (k ^ n) k]
      exact Nat.mul_le_mul_right (k ^ n) hk
    have h5 : k ^ (n + 1) ≤ k ^ m := nat_pow_le_pow_right hk1 hm1
    exact Nat.mul_le_mul_right (n ^ n) (Nat.le_trans h4 h5)
  exact Nat.lt_of_lt_of_le h2 h3

/-- Strict log-concavity helper for Regime A3:
    For `k ≥ 1, 1 ≤ m < n`, `(k + 1)^m * k^(n - m) * n^n < (k * n + m)^n`. -/
theorem weighted_am_gm_step {k n : Nat} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    ∀ m, 1 ≤ m → m < n → (k + 1) ^ m * k ^ (n - m) * n ^ n < (k * n + m) ^ n := by
  have hdesc : ∀ m, 1 ≤ m → m < n →
      (k * n + m) ^ n * k ≤ (k * n + (m - 1)) ^ n * (k + 1) →
      ∀ r, m < r → r ≤ n →
        (k * n + r) ^ n * (k + 1) ^ m * k ^ (n - m) <
        (k * n + m) ^ n * (k + 1) ^ r * k ^ (n - r) := by
    intro m hm1 hmn hrat r hmr hrn
    have hstep_rat : ∀ t, m ≤ t → (k * n + (t + 1)) ^ n * k < (k * n + t) ^ n * (k + 1) := by
      intro t hmt
      have hsq : (k * n + (t + 1)) * (k * n + (m - 1)) < (k * n + t) * (k * n + m) := by
        have h1 : t + 1 + (m - 1) = t + m := by omega
        have h2 : (t + 1) * (m - 1) < t * m := by
          have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm1).symm
          conv => rhs; rw [hm_eq]
          rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
          omega
        have e1 : (k * n + (t + 1)) * (k * n + (m - 1)) =
            k * n * (k * n) + k * n * (t + 1 + (m - 1)) + (t + 1) * (m - 1) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have c1 : (t + 1) * (k * n) = k * n * (t + 1) := Nat.mul_comm _ _
          omega
        have e2 : (k * n + t) * (k * n + m) =
            k * n * (k * n) + k * n * (t + m) + t * m := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have c1 : t * (k * n) = k * n * t := Nat.mul_comm _ _
          omega
        rw [e1, e2, h1]
        omega
      have hpow : ((k * n + (t + 1)) * (k * n + (m - 1))) ^ n <
          ((k * n + t) * (k * n + m)) ^ n := nat_pow_lt_pow_left hsq hn
      rw [Nat.mul_pow, Nat.mul_pow] at hpow
      have hmul1 : (k * n + (t + 1)) ^ n * (k * n + (m - 1)) ^ n * k <
          (k * n + t) ^ n * (k * n + m) ^ n * k :=
        Nat.mul_lt_mul_of_pos_right hpow hk
      have hmul2 : (k * n + t) ^ n * ((k * n + m) ^ n * k) ≤
          (k * n + t) ^ n * ((k * n + (m - 1)) ^ n * (k + 1)) :=
        Nat.mul_le_mul_left _ hrat
      have hcomb : (k * n + (t + 1)) ^ n * k * (k * n + (m - 1)) ^ n <
          (k * n + t) ^ n * (k + 1) * (k * n + (m - 1)) ^ n := by
        have e1 : (k * n + (t + 1)) ^ n * k * (k * n + (m - 1)) ^ n =
            (k * n + (t + 1)) ^ n * (k * n + (m - 1)) ^ n * k := by ac_rfl
        have e2 : (k * n + t) ^ n * (k + 1) * (k * n + (m - 1)) ^ n =
            (k * n + t) ^ n * ((k * n + (m - 1)) ^ n * (k + 1)) := by ac_rfl
        rw [e1, e2]
        rw [Nat.mul_assoc ((k * n + t) ^ n)] at hmul1
        exact Nat.lt_of_lt_of_le hmul1 hmul2
      exact Nat.lt_of_mul_lt_mul_right hcomb
    have hind : ∀ d, m + 1 + d ≤ n →
        (k * n + (m + 1 + d)) ^ n * (k + 1) ^ m * k ^ (n - m) <
        (k * n + m) ^ n * (k + 1) ^ (m + 1 + d) * k ^ (n - (m + 1 + d)) := by
      intro d
      induction d with
      | zero =>
        intro hd
        rw [Nat.add_zero]
        have hs := hstep_rat m (Nat.le_refl m)
        have hsub : n - m = (n - (m + 1)) + 1 := by omega
        rw [hsub, Nat.pow_succ k, Nat.pow_succ (k + 1)]
        have hl : (k * n + (m + 1)) ^ n * (k + 1) ^ m * (k ^ (n - (m + 1)) * k) =
            ((k * n + (m + 1)) ^ n * k) * ((k + 1) ^ m * k ^ (n - (m + 1))) := by ac_rfl
        have hr_eq : (k * n + m) ^ n * ((k + 1) ^ m * (k + 1)) * k ^ (n - (m + 1)) =
            ((k * n + m) ^ n * (k + 1)) * ((k + 1) ^ m * k ^ (n - (m + 1))) := by ac_rfl
        rw [hl, hr_eq]
        exact Nat.mul_lt_mul_of_pos_right hs
          (Nat.mul_pos (nat_pow_pos (by omega) m) (nat_pow_pos hk _))
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        have hs := hstep_rat (m + 1 + d) (by omega)
        have hsub : n - (m + 1 + d) = (n - (m + 1 + d + 1)) + 1 := by omega
        have heq1 : m + 1 + (d + 1) = m + 1 + d + 1 := by omega
        rw [heq1]
        have hmul1 : (k * n + (m + 1 + d + 1)) ^ n * (k + 1) ^ m * k ^ (n - m) * k <
            (k * n + (m + 1 + d)) ^ n * (k + 1) ^ m * k ^ (n - m) * (k + 1) := by
          have e1 : (k * n + (m + 1 + d + 1)) ^ n * (k + 1) ^ m * k ^ (n - m) * k =
              ((k * n + (m + 1 + d + 1)) ^ n * k) * ((k + 1) ^ m * k ^ (n - m)) := by ac_rfl
          have e2 : (k * n + (m + 1 + d)) ^ n * (k + 1) ^ m * k ^ (n - m) * (k + 1) =
              ((k * n + (m + 1 + d)) ^ n * (k + 1)) * ((k + 1) ^ m * k ^ (n - m)) := by ac_rfl
          rw [e1, e2]
          exact Nat.mul_lt_mul_of_pos_right hs
            (Nat.mul_pos (nat_pow_pos (by omega) m) (nat_pow_pos hk _))
        have hmul2 : (k * n + (m + 1 + d)) ^ n * (k + 1) ^ m * k ^ (n - m) * (k + 1) <
            (k * n + m) ^ n * (k + 1) ^ (m + 1 + d) * k ^ (n - (m + 1 + d)) * (k + 1) :=
          Nat.mul_lt_mul_of_pos_right hprev (by omega)
        have hmul3 : (k * n + m) ^ n * (k + 1) ^ (m + 1 + d) * k ^ (n - (m + 1 + d)) * (k + 1) =
            (k * n + m) ^ n * (k + 1) ^ (m + 1 + d + 1) * k ^ (n - (m + 1 + d + 1)) * k := by
          rw [hsub, Nat.pow_succ k, Nat.pow_succ (k + 1)]; ac_rfl
        exact Nat.lt_of_mul_lt_mul_right (hmul3 ▸ Nat.lt_trans hmul1 hmul2)
    have hr_eq : m + 1 + (r - (m + 1)) = r := by omega
    rw [← hr_eq]
    exact hind (r - (m + 1)) (by omega)
  intro m hm1 hmn
  induction m with
  | zero => omega
  | succ m' ih =>
    by_cases hcontra : (k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) * n ^ n < (k * n + (m' + 1)) ^ n
    · exact hcontra
    · exfalso
      have hle : (k * n + (m' + 1)) ^ n ≤ (k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) * n ^ n :=
        Nat.le_of_not_lt hcontra
      have hrat : (k * n + (m' + 1)) ^ n * k ≤ (k * n + m') ^ n * (k + 1) := by
        have hprev : (k + 1) ^ m' * k ^ (n - m') * n ^ n ≤ (k * n + m') ^ n := by
          cases m' with
          | zero => simp [Nat.mul_pow]
          | succ m'' => exact Nat.le_of_lt (ih (by omega) (by omega))
        have hsub : n - m' = (n - (m' + 1)) + 1 := by omega
        have h1 : (k * n + (m' + 1)) ^ n * k ≤
            (k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) * n ^ n * k :=
          Nat.mul_le_mul_right k hle
        have h2 : (k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) * n ^ n * k =
            (k + 1) ^ m' * k ^ (n - m') * n ^ n * (k + 1) := by
          rw [hsub, Nat.pow_succ k, Nat.pow_succ (k + 1)]; ac_rfl
        have h3 : (k + 1) ^ m' * k ^ (n - m') * n ^ n * (k + 1) ≤ (k * n + m') ^ n * (k + 1) :=
          Nat.mul_le_mul_right (k + 1) hprev
        exact Nat.le_trans h1 (h2 ▸ h3)
      have hdesc_n := hdesc (m' + 1) (by omega) hmn (by simpa using hrat) n hmn (Nat.le_refl n)
      have hlhs : k * n + n = (k + 1) * n := by rw [Nat.add_mul, Nat.one_mul]
      rw [hlhs, Nat.mul_pow, Nat.sub_self, Nat.pow_zero, Nat.mul_one] at hdesc_n
      have heq1 : (k + 1) ^ n * n ^ n * (k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) =
          ((k + 1) ^ (m' + 1) * k ^ (n - (m' + 1)) * n ^ n) * (k + 1) ^ n := by ac_rfl
      rw [heq1] at hdesc_n
      exact Nat.not_lt_of_ge hle (Nat.lt_of_mul_lt_mul_right hdesc_n)

/-- Regime A3 (`0 < m < n`, `k ≥ 1`): `(k + 1)^m * n^n < (k * n + m)^n`. -/
theorem pos_zero_one_no_ge_one {k m n : Nat} (hk : 1 ≤ k) (hm1 : 1 ≤ m) (hmn : m < n) :
    (k + 1) ^ m * n ^ n < (k * n + m) ^ n := by
  have h1 := weighted_am_gm_step hk (by omega) m hm1 hmn
  have hkpow : 1 ≤ k ^ (n - m) := nat_pow_pos hk (n - m)
  have h2 : (k + 1) ^ m * n ^ n ≤ (k + 1) ^ m * k ^ (n - m) * n ^ n := by
    calc (k + 1) ^ m * n ^ n = (k + 1) ^ m * 1 * n ^ n := by rw [Nat.mul_one]
      _ ≤ (k + 1) ^ m * k ^ (n - m) * n ^ n :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hkpow)
  exact Nat.lt_of_le_of_lt h2 h1

/-- Regime N3 monotonicity (`0 < m < n`, `j ≥ 1`):
    once `j^m * n^n < (j*n - m)^n`, it stays strict for `j + 1`. -/
theorem neg_odd_zero_one_mono {j m n : Nat} (hj : 1 ≤ j) (hm1 : 1 ≤ m) (hmn : m < n)
    (h : j ^ m * n ^ n < (j * n - m) ^ n) :
    (j + 1) ^ m * n ^ n < ((j + 1) * n - m) ^ n := by
  have hbase : (j + 1) * (j * n - m) < j * ((j + 1) * n - m) := by
    have hjn : m ≤ j * n := Nat.le_trans (Nat.le_of_lt hmn) (Nat.le_mul_of_pos_left n hj)
    have hj1n : m ≤ (j + 1) * n := by
      have : j * n ≤ (j + 1) * n := Nat.mul_le_mul_right n (Nat.le_succ j)
      omega
    have h1 : (j + 1) * (j * n - m) + (j + 1) * m = (j + 1) * (j * n) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hjn]
    have h2 : j * ((j + 1) * n - m) + j * m = j * ((j + 1) * n) := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hj1n]
    have h3 : (j + 1) * (j * n) = j * ((j + 1) * n) := by ac_rfl
    have h4 : j * m < (j + 1) * m := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega
  have hpow : ((j + 1) * (j * n - m)) ^ n < (j * ((j + 1) * n - m)) ^ n :=
    nat_pow_lt_pow_left hbase (by omega)
  rw [Nat.mul_pow, Nat.mul_pow] at hpow
  have hle_pow : (j + 1) ^ m * j ^ (n - m) ≤ (j + 1) ^ n := by
    have heq : (j + 1) ^ n = (j + 1) ^ m * (j + 1) ^ (n - m) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hmn)]
    rw [heq]
    exact Nat.mul_le_mul_left _ (nat_pow_le_pow_left (Nat.le_succ j) (n - m))
  have hA : (j + 1) ^ m * n ^ n * j ^ n ≤ (j + 1) ^ n * (j ^ m * n ^ n) := by
    have hjn : j ^ n = j ^ m * j ^ (n - m) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.le_of_lt hmn)]
    rw [hjn]
    have e1 : (j + 1) ^ m * n ^ n * (j ^ m * j ^ (n - m)) =
        ((j + 1) ^ m * j ^ (n - m)) * (j ^ m * n ^ n) := by ac_rfl
    rw [e1]
    exact Nat.mul_le_mul_right _ hle_pow
  have hB : (j + 1) ^ n * (j ^ m * n ^ n) < (j + 1) ^ n * (j * n - m) ^ n :=
    Nat.mul_lt_mul_of_pos_left h (nat_pow_pos (by omega) n)
  have hC : (j + 1) ^ m * n ^ n * j ^ n < ((j + 1) * n - m) ^ n * j ^ n := by
    rw [Nat.mul_comm (j ^ n)] at hpow
    exact Nat.lt_trans (Nat.lt_of_le_of_lt hA hB) hpow
  exact Nat.lt_of_mul_lt_mul_right hC

/-- Regime N3 finiteness bound: for `j > 2^n`, `j^m * n^n < (j*n - m)^n`. -/
theorem neg_odd_zero_one_bound {j m n : Nat} (hm1 : 1 ≤ m) (hmn : m < n) (hj : 2 ^ n < j) :
    j ^ m * n ^ n < (j * n - m) ^ n := by
  have hj2 : 2 ≤ j := by
    have : 2 ^ 1 ≤ 2 ^ n := nat_pow_le_pow_right (by decide) (by omega)
    simp at this
    omega
  have h1 : (j - 1) * n < j * n - m := by
    have hsub : (j - 1) * n + n = j * n := by
      have h := Nat.add_mul (j - 1) 1 n
      rw [Nat.one_mul, Nat.sub_add_cancel (by omega)] at h
      exact h.symm
    omega
  have h2 : ((j - 1) * n) ^ n < (j * n - m) ^ n := nat_pow_lt_pow_left h1 (by omega)
  rw [Nat.mul_pow] at h2
  have h3 : j ≤ 2 * (j - 1) := by omega
  have h4 : j ^ n ≤ (2 * (j - 1)) ^ n := nat_pow_le_pow_left h3 n
  rw [Nat.mul_pow] at h4
  have h5 : j ^ m * 2 ^ n < j ^ n := by
    have h6 : j ^ m * j ≤ j ^ n := by
      have : j ^ (m + 1) ≤ j ^ n := nat_pow_le_pow_right (by omega) hmn
      rwa [Nat.pow_succ] at this
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (nat_pow_pos (by omega) m)) h6
  have h6 : j ^ m < (j - 1) ^ n := by
    have h7 : j ^ m * 2 ^ n < (j - 1) ^ n * 2 ^ n := by
      rw [Nat.mul_comm (2 ^ n)] at h4
      exact Nat.lt_of_lt_of_le h5 h4
    exact Nat.lt_of_mul_lt_mul_right h7
  exact Nat.lt_trans (Nat.mul_lt_mul_of_pos_right h6 (nat_pow_pos (by omega) n)) h2

/-- Unbounded positive solutions in `(1, 2)`: for `n = K^2 + 2`, `m = n + 1`,
    every `1 ≤ k ≤ K` satisfies `k^(n+1) * n^n ≤ (k*n + n + 1)^n`. -/
theorem pos_unbounded_ineq (K k : Nat) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    let n := K * K + 2
    k ^ (n + 1) * n ^ n ≤ (k * n + (n + 1)) ^ n := by
  intro n
  have hn : 1 ≤ n := by omega
  have hbern := bernoulli_nat (k * n) (n + 1) n
  have hkk : k * k ≤ K * K := Nat.mul_le_mul hkK hkK
  have h1 : k ^ (n + 1) * n ^ n * (k * n) ≤ (k * n) ^ (n + 1) + n * (k * n) ^ n * (n + 1) := by
    have e1 : k ^ (n + 1) * n ^ n * (k * n) = k * k * ((k * n) ^ n * n) := by
      rw [Nat.pow_succ, Nat.mul_pow]; ac_rfl
    have e2 : (k * n) ^ (n + 1) + n * (k * n) ^ n * (n + 1) =
        (k + (n + 1)) * ((k * n) ^ n * n) := by
      have a1 : (k * n) ^ (n + 1) = k * ((k * n) ^ n * n) := by
        rw [Nat.pow_succ]; ac_rfl
      have a2 : n * (k * n) ^ n * (n + 1) = (n + 1) * ((k * n) ^ n * n) := by ac_rfl
      rw [a1, a2, ← Nat.add_mul]
    rw [e1, e2]
    exact Nat.mul_le_mul_right _ (by omega)
  have h2 : k ^ (n + 1) * n ^ n * (k * n) ≤ (k * n + (n + 1)) ^ n * (k * n) := by
    rw [Nat.mul_comm (k * n)] at hbern
    exact Nat.le_trans h1 hbern
  exact Nat.le_of_mul_le_mul_right h2 (Nat.mul_pos hk1 hn)

/-- Unbounded negative solutions in `(0, 1)`: for `n = 2*J^3 + 3`, `m = n - 2`,
    every `1 ≤ j ≤ J` satisfies `(j*n - m)^n ≤ j^m * n^n`. -/
theorem neg_unbounded_ineq (J j : Nat) (hj1 : 1 ≤ j) (hjJ : j ≤ J) :
    let n := 2 * J ^ 3 + 3
    (j * n - (n - 2)) ^ n ≤ j ^ (n - 2) * n ^ n := by
  intro n
  have hn3 : 3 ≤ n := by omega
  let a := j * n - (n - 2)
  let b := n - 2
  have ha_pos : 1 ≤ a := by
    have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1
    omega
  have hab : a + b = j * n := by
    have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1
    omega
  have hbern := bernoulli_nat a b n
  rw [hab] at hbern
  have hj3 : j * j * j ≤ J ^ 3 := by
    have h1 : j * j ≤ J * J := Nat.mul_le_mul hjJ hjJ
    have h2 : j * j * j ≤ J * J * J := Nat.mul_le_mul h1 hjJ
    have h3 : J ^ 3 = J * J * J := by simp [Nat.pow_succ]
    omega
  have ha_lt : a ≤ j * n := Nat.sub_le _ _
  have hcoeff : j * j * a ≤ a + n * b := by
    have h1 : j * j * a ≤ j * j * (j * n) := Nat.mul_le_mul_left _ ha_lt
    have h2 : j * j * (j * n) = j * j * j * n := by ac_rfl
    have h3 : j * j * j ≤ b := by omega
    have h4 : j * j * j * n ≤ b * n := Nat.mul_le_mul_right n h3
    rw [Nat.mul_comm n b]
    omega
  have h1 : a * (j * j * a ^ n) ≤ a ^ (n + 1) + n * a ^ n * b := by
    have e1 : a * (j * j * a ^ n) = (j * j * a) * a ^ n := by ac_rfl
    have e2 : a ^ (n + 1) + n * a ^ n * b = (a + n * b) * a ^ n := by
      have a1 : a ^ (n + 1) = a * a ^ n := by rw [Nat.pow_succ]; ac_rfl
      have a2 : n * a ^ n * b = n * b * a ^ n := by ac_rfl
      rw [a1, a2, ← Nat.add_mul]
    rw [e1, e2]
    exact Nat.mul_le_mul_right (a ^ n) hcoeff
  have h2 : j * j * a ^ n ≤ (j * n) ^ n :=
    Nat.le_of_mul_le_mul_left (Nat.le_trans h1 hbern) ha_pos
  have h3 : j * j * a ^ n ≤ j * j * (j ^ (n - 2) * n ^ n) := by
    rw [Nat.mul_pow] at h2
    have hjn : j ^ n * n ^ n = j * j * (j ^ (n - 2) * n ^ n) := by
      have hpow : j ^ n = j * j * j ^ (n - 2) := by
        have : n = (n - 2) + 2 := by omega
        conv => lhs; rw [this, Nat.pow_add, Nat.pow_succ, Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
        ac_rfl
      rw [hpow]; ac_rfl
    exact hjn ▸ h2
  exact Nat.le_of_mul_le_mul_left h3 (Nat.mul_pos hj1 hj1)

end SmarandacheP34


/-! ## Section 2A: Exact Rationals `Q` -/

namespace SmarandacheP34

structure QRaw where
  num : Int
  den : Nat
  den_pos : 0 < den

def qEquiv (a b : QRaw) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

theorem qEquiv_refl (a : QRaw) : qEquiv a a := rfl

theorem qEquiv_symm {a b : QRaw} (h : qEquiv a b) : qEquiv b a := h.symm

theorem qEquiv_trans {a b c : QRaw} (hab : qEquiv a b) (hbc : qEquiv b c) : qEquiv a c := by
  unfold qEquiv at *
  have h1 : a.num * (c.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by ac_rfl
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [hab]
  have h2 : c.num * (a.den : Int) * (b.den : Int) = b.num * (a.den : Int) * (c.den : Int) := by
    calc c.num * (a.den : Int) * (b.den : Int)
        = (c.num * (b.den : Int)) * (a.den : Int) := by ac_rfl
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [← hbc]
      _ = b.num * (a.den : Int) * (c.den : Int) := by ac_rfl
  have h3 : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) :=
    h1.trans h2.symm
  have hb : (b.den : Int) ≠ 0 := by
    have := b.den_pos
    omega
  exact Int.eq_of_mul_eq_mul_right hb h3

instance qSetoid : Setoid QRaw where
  r := qEquiv
  iseqv := ⟨qEquiv_refl, qEquiv_symm, qEquiv_trans⟩

abbrev Q : Type := Quotient qSetoid

namespace Q

def mk (a : Int) (b : Nat) (hb : 0 < b) : Q := Quotient.mk qSetoid ⟨a, b, hb⟩
def ofInt (z : Int) : Q := mk z 1 (by decide)
def ofNat (n : Nat) : Q := ofInt (n : Int)

theorem sound {a b : QRaw} (h : qEquiv a b) : (Quotient.mk qSetoid a : Q) = Quotient.mk qSetoid b :=
  Quotient.sound h

def addRaw (a b : QRaw) : QRaw :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def negRaw (a : QRaw) : QRaw := ⟨-a.num, a.den, a.den_pos⟩

def mulRaw (a b : QRaw) : QRaw :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def absRaw (a : QRaw) : QRaw := ⟨Int.natAbs a.num, a.den, a.den_pos⟩

def halfRaw (a : QRaw) : QRaw := ⟨a.num, 2 * a.den, Nat.mul_pos (by decide) a.den_pos⟩

theorem addRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (addRaw a₁ b₁) (addRaw a₂ b₂) := by
  unfold qEquiv addRaw at *
  simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have h1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
      _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
      _ = a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  have h2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
      b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by
    calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
        = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
      _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
      _ = b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
  rw [h1, h2]

theorem negRaw_resp {a b : QRaw} (h : qEquiv a b) : qEquiv (negRaw a) (negRaw b) := by
  unfold qEquiv negRaw at *
  rw [Int.neg_mul, Int.neg_mul, h]

theorem mulRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    qEquiv (mulRaw a₁ b₁) (mulRaw a₂ b₂) := by
  unfold qEquiv mulRaw at *
  simp only [Int.natCast_mul]
  calc a₁.num * b₁.num * ((a₂.den : Int) * (b₂.den : Int))
      = (a₁.num * (a₂.den : Int)) * (b₁.num * (b₂.den : Int)) := by ac_rfl
    _ = (a₂.num * (a₁.den : Int)) * (b₂.num * (b₁.den : Int)) := by rw [ha, hb]
    _ = a₂.num * b₂.num * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl

theorem absRaw_resp {a b : QRaw} (h : qEquiv a b) : qEquiv (absRaw a) (absRaw b) := by
  unfold qEquiv absRaw at *
  dsimp only
  have h1 : Int.natAbs (a.num * (b.den : Int)) = Int.natAbs (b.num * (a.den : Int)) := by rw [h]
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  have h2 : ((Int.natAbs a.num * b.den : Nat) : Int) = ((Int.natAbs b.num * a.den : Nat) : Int) :=
    congrArg Int.ofNat h1
  simpa only [Int.natCast_mul] using h2

theorem halfRaw_resp {a b : QRaw} (h : qEquiv a b) : qEquiv (halfRaw a) (halfRaw b) := by
  unfold qEquiv halfRaw at *
  simp only [Int.natCast_mul]
  calc a.num * ((2 : Int) * (b.den : Int)) = (2 : Int) * (a.num * (b.den : Int)) := by ac_rfl
    _ = (2 : Int) * (b.num * (a.den : Int)) := by rw [h]
    _ = b.num * ((2 : Int) * (a.den : Int)) := by ac_rfl

def add : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (addRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (addRaw_resp ha hb))
def neg : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (negRaw a))
  (fun _ _ h => Quotient.sound (negRaw_resp h))
def sub (x y : Q) : Q := add x (neg y)
def mul : Q → Q → Q := Quotient.lift₂ (fun a b => Quotient.mk qSetoid (mulRaw a b))
  (fun _ _ _ _ ha hb => Quotient.sound (mulRaw_resp ha hb))
def abs : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (absRaw a))
  (fun _ _ h => Quotient.sound (absRaw_resp h))
def half : Q → Q := Quotient.lift (fun a => Quotient.mk qSetoid (halfRaw a))
  (fun _ _ h => Quotient.sound (halfRaw_resp h))

def pow (x : Q) : Nat → Q
  | 0 => ofNat 1
  | k + 1 => mul (pow x k) x

def leRaw (a b : QRaw) : Bool := decide (a.num * (b.den : Int) ≤ b.num * (a.den : Int))

theorem leRaw_resp {a₁ a₂ b₁ b₂ : QRaw} (ha : qEquiv a₁ a₂) (hb : qEquiv b₁ b₂) :
    leRaw a₁ b₁ = leRaw a₂ b₂ := by
  unfold leRaw qEquiv at *
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  have ha2 : (0 : Int) < (a₂.den : Int) := by have := a₂.den_pos; omega
  have hb2 : (0 : Int) < (b₂.den : Int) := by have := b₂.den_pos; omega
  have ha1 : (0 : Int) < (a₁.den : Int) := by have := a₁.den_pos; omega
  have hb1 : (0 : Int) < (b₁.den : Int) := by have := b₁.den_pos; omega
  constructor
  · intro h
    have hmul : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) ≤
        b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha2 hb2))
    have e1 : a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
        (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc a₁.num * (b₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
        _ = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [ha]
        _ = (a₂.num * (b₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
    have e2 : b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int)) =
        (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by
      calc b₁.num * (a₁.den : Int) * ((a₂.den : Int) * (b₂.den : Int))
          = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
        _ = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [hb]
        _ = (b₂.num * (a₂.den : Int)) * ((a₁.den : Int) * (b₁.den : Int)) := by ac_rfl
    rw [e1, e2] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos ha1 hb1)
  · intro h
    have hmul : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) ≤
        b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) :=
      Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos ha1 hb1))
    have e1 : a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
        (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
      calc a₂.num * (b₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
          = (a₂.num * (a₁.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by ac_rfl
        _ = (a₁.num * (a₂.den : Int)) * ((b₁.den : Int) * (b₂.den : Int)) := by rw [← ha]
        _ = (a₁.num * (b₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by ac_rfl
    have e2 : b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int)) =
        (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by
      calc b₂.num * (a₂.den : Int) * ((a₁.den : Int) * (b₁.den : Int))
          = (b₂.num * (b₁.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by ac_rfl
        _ = (b₁.num * (b₂.den : Int)) * ((a₁.den : Int) * (a₂.den : Int)) := by rw [← hb]
        _ = (b₁.num * (a₁.den : Int)) * ((a₂.den : Int) * (b₂.den : Int)) := by ac_rfl
    rw [e1, e2] at hmul
    exact Int.le_of_mul_le_mul_right hmul (Int.mul_pos ha2 hb2)

def leBool : Q → Q → Bool := Quotient.lift₂ leRaw (fun _ _ _ _ ha hb => leRaw_resp ha hb)
def le (x y : Q) : Prop := leBool x y = true
def lt (x y : Q) : Prop := ¬ le y x

instance (x y : Q) : Decidable (le x y) := inferInstanceAs (Decidable (leBool x y = true))
instance (x y : Q) : Decidable (lt x y) := inferInstanceAs (Decidable (¬ le y x))

theorem le_mk (a b : QRaw) :
    le (Quotient.mk qSetoid a) (Quotient.mk qSetoid b) ↔
    a.num * (b.den : Int) ≤ b.num * (a.den : Int) :=
  Iff.of_eq (decide_eq_true_eq (p := a.num * (b.den : Int) ≤ b.num * (a.den : Int)))

theorem lt_mk (a b : QRaw) :
    lt (Quotient.mk qSetoid a) (Quotient.mk qSetoid b) ↔
    a.num * (b.den : Int) < b.num * (a.den : Int) := by
  unfold lt
  rw [le_mk]
  omega

-- Basic Q ring & order lemmas
theorem add_comm (x y : Q) : add x y = add y x := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv addRaw; simp only [Int.natCast_mul]
  rw [Int.add_comm]; ac_rfl

theorem add_assoc (x y z : Q) : add (add x y) z = add x (add y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => sound ?_
  unfold qEquiv addRaw; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_mul, Int.add_assoc]
  have h1 : a.num * (b.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      a.num * ((b.den : Int) * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h2 : b.num * (a.den : Int) * (c.den : Int) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      b.num * (c.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  have h3 : c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) =
      c.num * (b.den : Int) * (a.den : Int) * ((a.den : Int) * (b.den : Int) * (c.den : Int)) := by ac_rfl
  rw [h1, h2, h3]

theorem add_zero (x : Q) : add x (ofNat 0) = x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv addRaw; simp

theorem zero_add (x : Q) : add (ofNat 0) x = x := by
  rw [add_comm, add_zero]

theorem add_neg (x : Q) : add x (neg x) = ofNat 0 := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv addRaw negRaw; simp [Int.neg_mul, Int.add_right_neg]

theorem sub_self (x : Q) : sub x x = ofNat 0 := add_neg x

theorem neg_neg (x : Q) : neg (neg x) = x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv negRaw; simp

theorem mul_comm (x y : Q) : mul x y = mul y x := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv mulRaw; simp only [Int.natCast_mul]; ac_rfl

theorem mul_assoc (x y z : Q) : mul (mul x y) z = mul x (mul y z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => sound ?_
  unfold qEquiv mulRaw; simp only [Int.natCast_mul]; ac_rfl

theorem mul_one (x : Q) : mul x (ofNat 1) = x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv mulRaw; simp

theorem one_mul (x : Q) : mul (ofNat 1) x = x := by
  rw [mul_comm, mul_one]

theorem mul_zero (x : Q) : mul x (ofNat 0) = ofNat 0 := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv mulRaw; simp

theorem zero_mul (x : Q) : mul (ofNat 0) x = ofNat 0 := by
  rw [mul_comm, mul_zero]

theorem left_distrib (x y z : Q) : mul x (add y z) = add (mul x y) (mul x z) := by
  refine Quotient.inductionOn₃ x y z fun a b c => sound ?_
  unfold qEquiv addRaw mulRaw; simp only [Int.natCast_mul]
  rw [Int.mul_add, Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.num * (c.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * b.num * ((a.den : Int) * (c.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  have h2 : a.num * (c.num * (b.den : Int)) * ((a.den : Int) * (b.den : Int) * ((a.den : Int) * (c.den : Int))) =
      a.num * c.num * ((a.den : Int) * (b.den : Int)) * ((a.den : Int) * ((b.den : Int) * (c.den : Int))) := by ac_rfl
  rw [h1, h2]

theorem right_distrib (x y z : Q) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : Q) : mul (neg x) y = neg (mul x y) := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv mulRaw negRaw; simp [Int.neg_mul]

theorem mul_neg (x y : Q) : mul x (neg y) = neg (mul x y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem neg_add (x y : Q) : neg (add x y) = add (neg x) (neg y) := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv addRaw negRaw; simp [Int.neg_add, Int.neg_mul]

theorem add_sub_cancel (x y : Q) : sub (add x y) y = x := by
  unfold sub; rw [add_assoc, add_neg, add_zero]

theorem sub_add_cancel (x y : Q) : add (sub x y) y = x := by
  unfold sub; rw [add_assoc, add_comm (neg y) y, add_neg, add_zero]

theorem half_add_half (x : Q) : add (half x) (half x) = x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv addRaw halfRaw; simp only [Int.natCast_mul]
  change (a.num * (2 * (a.den : Int)) + a.num * (2 * (a.den : Int))) * (a.den : Int) =
      a.num * (2 * (a.den : Int) * (2 * (a.den : Int)))
  have h : a.num * (2 * (a.den : Int)) + a.num * (2 * (a.den : Int)) =
      a.num * (2 * (a.den : Int) * 2) := by
    have : (2 : Int) * (a.den : Int) + 2 * (a.den : Int) = 2 * (a.den : Int) * 2 := by omega
    rw [← Int.mul_add, this]
  rw [h]; ac_rfl

theorem half_add (x y : Q) : half (add x y) = add (half x) (half y) := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv addRaw halfRaw; simp only [Int.natCast_mul]
  change (a.num * (b.den : Int) + b.num * (a.den : Int)) * (2 * (a.den : Int) * (2 * (b.den : Int))) =
      (a.num * (2 * (b.den : Int)) + b.num * (2 * (a.den : Int))) * (2 * ((a.den : Int) * (b.den : Int)))
  rw [Int.add_mul, Int.add_mul]
  have h1 : a.num * (b.den : Int) * (2 * (a.den : Int) * (2 * (b.den : Int))) =
      a.num * (2 * (b.den : Int)) * (2 * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  have h2 : b.num * (a.den : Int) * (2 * (a.den : Int) * (2 * (b.den : Int))) =
      b.num * (2 * (a.den : Int)) * (2 * ((a.den : Int) * (b.den : Int))) := by ac_rfl
  rw [h1, h2]

theorem half_sub (x y : Q) : half (sub x y) = sub (half x) (half y) := by
  unfold sub; rw [half_add]
  have : half (neg y) = neg (half y) := by
    refine Quotient.inductionOn y fun a => sound ?_
    unfold qEquiv halfRaw negRaw; rfl
  rw [this]

theorem half_mul_two (x : Q) : mul (half x) (ofNat 2) = x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv mulRaw halfRaw; simp only [Int.natCast_mul]; ac_rfl

theorem le_refl (x : Q) : le x x := by
  refine Quotient.inductionOn x fun a => (le_mk a a).mpr (Int.le_refl _)

theorem le_antisymm {x y : Q} (h1 : le x y) (h2 : le y x) : x = y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => sound ?_) h1 h2
  rw [le_mk] at h1 h2
  unfold qEquiv; omega

theorem le_trans {x y z : Q} (h1 : le x y) (h2 : le y z) : le x z := by
  refine Quotient.inductionOn₃ x y z (fun a b c h1 h2 => ?_) h1 h2
  rw [le_mk] at h1 h2 ⊢
  have hb : (0 : Int) < (b.den : Int) := by have := b.den_pos; omega
  have ha : (0 : Int) < (a.den : Int) := by have := a.den_pos; omega
  have hc : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt hc)
  have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt ha)
  have e : b.num * (a.den : Int) * (c.den : Int) = b.num * (c.den : Int) * (a.den : Int) := by ac_rfl
  have m3 : a.num * (b.den : Int) * (c.den : Int) ≤ c.num * (b.den : Int) * (a.den : Int) :=
    Int.le_trans m1 (e ▸ m2)
  have e1 : a.num * (b.den : Int) * (c.den : Int) = (a.num * (c.den : Int)) * (b.den : Int) := by ac_rfl
  have e2 : c.num * (b.den : Int) * (a.den : Int) = (c.num * (a.den : Int)) * (b.den : Int) := by ac_rfl
  rw [e1, e2] at m3
  exact Int.le_of_mul_le_mul_right m3 hb

theorem le_total (x y : Q) : le x y ∨ le y x := by
  refine Quotient.inductionOn₂ x y fun a b => ?_
  rw [le_mk, le_mk]; omega

theorem lt_irrefl (x : Q) : ¬ lt x x := fun h => h (le_refl x)

theorem le_of_lt {x y : Q} (h : lt x y) : le x y := by
  cases le_total x y with
  | inl hxy => exact hxy
  | inr hyx => exact absurd hyx h

theorem lt_of_le_of_lt {x y z : Q} (h1 : le x y) (h2 : lt y z) : lt x z :=
  fun hzx => h2 (le_trans hzx h1)

theorem lt_of_lt_of_le {x y z : Q} (h1 : lt x y) (h2 : le y z) : lt x z :=
  fun hzx => h1 (le_trans h2 hzx)

theorem lt_trans {x y z : Q} (h1 : lt x y) (h2 : lt y z) : lt x z :=
  lt_of_le_of_lt (le_of_lt h1) h2

theorem add_le_add_left {x y : Q} (h : le x y) (z : Q) : le (add z x) (add z y) := by
  refine Quotient.inductionOn₃ x y z (fun a b c h => ?_) h
  change le (Quotient.mk qSetoid (addRaw c a)) (Quotient.mk qSetoid (addRaw c b))
  rw [le_mk] at h ⊢
  unfold addRaw; simp only [Int.natCast_mul]
  rw [Int.add_mul, Int.add_mul]
  have e1 : c.num * (a.den : Int) * ((c.den : Int) * (b.den : Int)) =
      c.num * (b.den : Int) * ((c.den : Int) * (a.den : Int)) := by ac_rfl
  have e2 : a.num * (c.den : Int) * ((c.den : Int) * (b.den : Int)) =
      (a.num * (b.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  have e3 : b.num * (c.den : Int) * ((c.den : Int) * (a.den : Int)) =
      (b.num * (a.den : Int)) * ((c.den : Int) * (c.den : Int)) := by ac_rfl
  rw [e1, e2, e3]
  have hc : (0 : Int) ≤ (c.den : Int) * (c.den : Int) :=
    Int.le_of_lt (Int.mul_pos (by have := c.den_pos; omega) (by have := c.den_pos; omega))
  have hm := Int.mul_le_mul_of_nonneg_right h hc
  omega

theorem add_le_add_right {x y : Q} (h : le x y) (z : Q) : le (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]; exact add_le_add_left h z

theorem add_lt_add_left {x y : Q} (h : lt x y) (z : Q) : lt (add z x) (add z y) := by
  intro hle
  have h1 := add_le_add_left hle (neg z)
  rw [← add_assoc, ← add_assoc, add_comm (neg z) z, add_neg, zero_add, zero_add] at h1
  exact h h1

theorem add_lt_add_right {x y : Q} (h : lt x y) (z : Q) : lt (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem add_le_add {a b c d : Q} (h1 : le a b) (h2 : le c d) : le (add a c) (add b d) :=
  le_trans (add_le_add_right h1 c) (add_le_add_left h2 b)

theorem neg_le_neg {x y : Q} (h : le x y) : le (neg y) (neg x) := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change le (Quotient.mk qSetoid (negRaw b)) (Quotient.mk qSetoid (negRaw a))
  rw [le_mk] at h ⊢
  unfold negRaw; dsimp only; rw [Int.neg_mul, Int.neg_mul]; omega

theorem mul_le_mul_of_nonneg_right {x y z : Q} (h : le x y) (hz : le (ofNat 0) z) :
    le (mul x z) (mul y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c h hz => ?_) h hz
  change le (Quotient.mk qSetoid (mulRaw a c)) (Quotient.mk qSetoid (mulRaw b c))
  dsimp [ofNat, ofInt, mk] at hz
  rw [le_mk] at h hz ⊢
  unfold mulRaw; simp only [Int.natCast_mul]
  have hc0 : (0 : Int) ≤ c.num := by
    have : (0 : Int) * (c.den : Int) ≤ c.num * (1 : Int) := hz
    omega
  have hcd : (0 : Int) ≤ (c.den : Int) := by have := c.den_pos; omega
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg hc0 hcd)

theorem mul_le_mul_of_nonneg_left {x y z : Q} (h : le x y) (hz : le (ofNat 0) z) :
    le (mul z x) (mul z y) := by
  rw [mul_comm z x, mul_comm z y]; exact mul_le_mul_of_nonneg_right h hz

theorem mul_lt_mul_of_pos_right {x y z : Q} (h : lt x y) (hz : lt (ofNat 0) z) :
    lt (mul x z) (mul y z) := by
  refine Quotient.inductionOn₃ x y z (fun a b c h hz => ?_) h hz
  change lt (Quotient.mk qSetoid (mulRaw a c)) (Quotient.mk qSetoid (mulRaw b c))
  dsimp [ofNat, ofInt, mk] at hz
  rw [lt_mk] at h hz ⊢
  unfold mulRaw; simp only [Int.natCast_mul]
  have hc0 : (0 : Int) < c.num := by
    have : (0 : Int) * (c.den : Int) < c.num * (1 : Int) := hz
    omega
  have hcd : (0 : Int) < (c.den : Int) := by have := c.den_pos; omega
  have e1 : a.num * c.num * ((b.den : Int) * (c.den : Int)) =
      (a.num * (b.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  have e2 : b.num * c.num * ((a.den : Int) * (c.den : Int)) =
      (b.num * (a.den : Int)) * (c.num * (c.den : Int)) := by ac_rfl
  rw [e1, e2]
  exact Int.mul_lt_mul_of_pos_right h (Int.mul_pos hc0 hcd)

theorem mul_lt_mul_of_pos_left {x y z : Q} (h : lt x y) (hz : lt (ofNat 0) z) :
    lt (mul z x) (mul z y) := by
  rw [mul_comm z x, mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

theorem mul_pos {x y : Q} (hx : lt (ofNat 0) x) (hy : lt (ofNat 0) y) :
    lt (ofNat 0) (mul x y) := by
  have := mul_lt_mul_of_pos_right hx hy
  rwa [zero_mul] at this

theorem half_le_half {x y : Q} (h : le x y) : le (half x) (half y) := by
  refine Quotient.inductionOn₂ x y (fun a b h => ?_) h
  change le (Quotient.mk qSetoid (halfRaw a)) (Quotient.mk qSetoid (halfRaw b))
  rw [le_mk] at h ⊢
  unfold halfRaw; simp only [Int.natCast_mul]
  change a.num * (2 * (b.den : Int)) ≤ b.num * (2 * (a.den : Int))
  have e1 : a.num * (2 * (b.den : Int)) = (a.num * (b.den : Int)) * 2 := by ac_rfl
  have e2 : b.num * (2 * (a.den : Int)) = (b.num * (a.den : Int)) * 2 := by ac_rfl
  rw [e1, e2]; omega

theorem abs_nonneg (x : Q) : le (ofNat 0) (abs x) := by
  refine Quotient.inductionOn x fun a => ?_
  change le (Quotient.mk qSetoid ⟨0, 1, by decide⟩) (Quotient.mk qSetoid (absRaw a))
  rw [le_mk]; unfold absRaw; simp

theorem le_abs (x : Q) : le x (abs x) := by
  refine Quotient.inductionOn x fun a => ?_
  change le (Quotient.mk qSetoid a) (Quotient.mk qSetoid (absRaw a))
  rw [le_mk]; unfold absRaw
  have h : a.num ≤ (Int.natAbs a.num : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h (by have := a.den_pos; omega)

theorem neg_le_abs (x : Q) : le (neg x) (abs x) := by
  refine Quotient.inductionOn x fun a => ?_
  change le (Quotient.mk qSetoid (negRaw a)) (Quotient.mk qSetoid (absRaw a))
  rw [le_mk]; unfold absRaw negRaw
  have h : -a.num ≤ (Int.natAbs a.num : Int) := by omega
  exact Int.mul_le_mul_of_nonneg_right h (by have := a.den_pos; omega)

theorem abs_le_of_le_of_neg_le {x y : Q} (h1 : le x y) (h2 : le (neg x) y) : le (abs x) y := by
  refine Quotient.inductionOn₂ x y (fun a b h1 h2 => ?_) h1 h2
  change le (Quotient.mk qSetoid (absRaw a)) (Quotient.mk qSetoid b)
  change le (Quotient.mk qSetoid (negRaw a)) (Quotient.mk qSetoid b) at h2
  rw [le_mk] at h1 h2 ⊢
  unfold absRaw negRaw at *
  rw [Int.neg_mul] at h2
  have h : (Int.natAbs a.num : Int) * (b.den : Int) = a.num * (b.den : Int) ∨
      (Int.natAbs a.num : Int) * (b.den : Int) = -(a.num * (b.den : Int)) := by
    by_cases ha : 0 ≤ a.num
    · left; have : (Int.natAbs a.num : Int) = a.num := by omega
      rw [this]
    · right; have : (Int.natAbs a.num : Int) = -a.num := by omega
      rw [this, Int.neg_mul]
  cases h with
  | inl he => rw [he]; exact h1
  | inr he => rw [he]; exact h2

theorem abs_add_le (x y : Q) : le (abs (add x y)) (add (abs x) (abs y)) := by
  apply abs_le_of_le_of_neg_le
  · exact add_le_add (le_abs x) (le_abs y)
  · rw [neg_add]; exact add_le_add (neg_le_abs x) (neg_le_abs y)

theorem abs_mul (x y : Q) : abs (mul x y) = mul (abs x) (abs y) := by
  refine Quotient.inductionOn₂ x y fun a b => sound ?_
  unfold qEquiv absRaw mulRaw
  simp only [Int.natAbs_mul, Int.natCast_mul]

theorem abs_neg (x : Q) : abs (neg x) = abs x := by
  refine Quotient.inductionOn x fun a => sound ?_
  unfold qEquiv absRaw negRaw; simp

theorem abs_sub_comm (x y : Q) : abs (sub x y) = abs (sub y x) := by
  have h : neg (sub x y) = sub y x := by
    unfold sub; rw [neg_add, neg_neg, add_comm]
  rw [← abs_neg (sub x y), h]

theorem abs_of_nonneg {x : Q} (h : le (ofNat 0) x) : abs x = x := by
  refine Quotient.inductionOn x (fun a h => sound ?_) h
  dsimp [ofNat, ofInt, mk] at h
  rw [le_mk] at h
  dsimp only at h
  unfold qEquiv absRaw
  have ha : 0 ≤ a.num := by omega
  have : (Int.natAbs a.num : Int) = a.num := by omega
  rw [this]

theorem ofNat_lt {a b : Nat} : lt (ofNat a) (ofNat b) ↔ a < b := by
  unfold ofNat ofInt mk; rw [lt_mk]; simp

theorem ofNat_le {a b : Nat} : le (ofNat a) (ofNat b) ↔ a ≤ b := by
  unfold ofNat ofInt mk; rw [le_mk]; simp

theorem ofInt_lt {a b : Int} : lt (ofInt a) (ofInt b) ↔ a < b := by
  unfold ofInt mk; rw [lt_mk]; simp

theorem ofInt_le {a b : Int} : le (ofInt a) (ofInt b) ↔ a ≤ b := by
  unfold ofInt mk; rw [le_mk]; simp

theorem ofNat_add (a b : Nat) : add (ofNat a) (ofNat b) = ofNat (a + b) := by
  apply sound; unfold qEquiv addRaw; simp

theorem ofNat_mul (a b : Nat) : mul (ofNat a) (ofNat b) = ofNat (a * b) := by
  apply sound; unfold qEquiv mulRaw; simp

theorem ofInt_add (a b : Int) : add (ofInt a) (ofInt b) = ofInt (a + b) := by
  apply sound; unfold qEquiv addRaw; simp

theorem ofInt_mul (a b : Int) : mul (ofInt a) (ofInt b) = ofInt (a * b) := by
  apply sound; unfold qEquiv mulRaw; simp

theorem ofInt_neg (a : Int) : neg (ofInt a) = ofInt (-a) := by
  apply sound; unfold qEquiv negRaw; simp

theorem archimedean (x : Q) : ∃ N : Nat, lt x (ofNat N) := by
  refine Quotient.inductionOn x fun a => ?_
  refine ⟨Int.natAbs a.num + 1, ?_⟩
  unfold ofNat ofInt mk; rw [lt_mk]
  dsimp only
  have hd : (1 : Int) ≤ (a.den : Int) := by have := a.den_pos; omega
  have h2 : ((Int.natAbs a.num + 1 : Nat) : Int) * 1 ≤ ((Int.natAbs a.num + 1 : Nat) : Int) * (a.den : Int) :=
    Int.mul_le_mul_of_nonneg_left hd (by omega)
  omega

theorem pow_nonneg {x : Q} (hx : le (ofNat 0) x) (k : Nat) : le (ofNat 0) (pow x k) := by
  induction k with
  | zero => exact ofNat_le.mpr (Nat.zero_le 1)
  | succ k ih =>
    unfold pow
    have := mul_le_mul_of_nonneg_right ih hx
    rwa [zero_mul] at this

theorem pow_le_pow_left {x y : Q} (hx : le (ofNat 0) x) (hxy : le x y) (k : Nat) :
    le (pow x k) (pow y k) := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    unfold pow
    have hy : le (ofNat 0) y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy k))

end Q
end SmarandacheP34


/-! ## Section 2B: Cauchy Real Numbers `R`, Floor Function, and Positive `k`-th Roots -/

namespace SmarandacheP34

/-- A Cauchy sequence of rationals: for every `k`, eventually `|f m - f n| * (k + 1) < 1`. -/
structure CauchySeq where
  seq : Nat → Q
  isCauchy : ∀ k : Nat, ∃ N : Nat, ∀ m n, N ≤ m → N ≤ n →
    Q.lt (Q.mul (Q.abs (Q.sub (seq m) (seq n))) (Q.ofNat (k + 1))) (Q.ofNat 1)

def cEquiv (f g : CauchySeq) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n, N ≤ n →
    Q.lt (Q.mul (Q.abs (Q.sub (f.seq n) (g.seq n))) (Q.ofNat (k + 1))) (Q.ofNat 1)

theorem q_mul_two_lt_of_add {a b : Q} (ha : Q.lt (Q.mul a (Q.ofNat 2)) (Q.ofNat 1))
    (hb : Q.lt (Q.mul b (Q.ofNat 2)) (Q.ofNat 1)) : Q.lt (Q.add a b) (Q.ofNat 1) := by
  have h1 : Q.lt (Q.add (Q.mul a (Q.ofNat 2)) (Q.mul b (Q.ofNat 2))) (Q.ofNat 2) := by
    have h := Q.lt_trans (Q.add_lt_add_right ha (Q.mul b (Q.ofNat 2)))
      (Q.add_lt_add_left hb (Q.ofNat 1))
    rwa [Q.ofNat_add] at h
  rw [← Q.right_distrib] at h1
  have h2 : Q.lt (Q.mul (Q.add a b) (Q.ofNat 2)) (Q.mul (Q.ofNat 1) (Q.ofNat 2)) := by
    rwa [Q.one_mul]
  intro hle
  have h3 := Q.mul_le_mul_of_nonneg_right hle (Q.ofNat_le.mpr (Nat.zero_le 2))
  exact h2 h3

theorem cEquiv_refl (f : CauchySeq) : cEquiv f f := by
  intro k; refine ⟨0, fun n _ => ?_⟩
  rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl _), Q.zero_mul]
  exact Q.ofNat_lt.mpr (by decide)

theorem cEquiv_symm {f g : CauchySeq} (h : cEquiv f g) : cEquiv g f := by
  intro k
  obtain ⟨N, hN⟩ := h k
  exact ⟨N, fun n hn => by rw [Q.abs_sub_comm]; exact hN n hn⟩

theorem cEquiv_trans {f g h : CauchySeq} (hfg : cEquiv f g) (hgh : cEquiv g h) : cEquiv f h := by
  intro k
  obtain ⟨N1, hN1⟩ := hfg (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hgh (2 * k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have htri : Q.le (Q.abs (Q.sub (f.seq n) (h.seq n)))
      (Q.add (Q.abs (Q.sub (f.seq n) (g.seq n))) (Q.abs (Q.sub (g.seq n) (h.seq n)))) := by
    have heq : Q.sub (f.seq n) (h.seq n) = Q.add (Q.sub (f.seq n) (g.seq n)) (Q.sub (g.seq n) (h.seq n)) := by
      unfold Q.sub
      rw [Q.add_assoc, ← Q.add_assoc (Q.neg (g.seq n)), Q.add_comm (Q.neg (g.seq n)), Q.add_neg, Q.zero_add]
    rw [heq]; exact Q.abs_add_le _ _
  have hk_nn : Q.le (Q.ofNat 0) (Q.ofNat (k + 1)) := Q.ofNat_le.mpr (Nat.zero_le _)
  have hmul := Q.mul_le_mul_of_nonneg_right htri hk_nn
  rw [Q.right_distrib] at hmul
  have h2k : Q.ofNat (2 * k + 1 + 1) = Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2) := by
    rw [Q.ofNat_mul]; congr 1; omega
  rw [h2k, ← Q.mul_assoc] at h1 h2
  exact Q.lt_of_le_of_lt hmul (q_mul_two_lt_of_add h1 h2)

instance cSetoid : Setoid CauchySeq where
  r := cEquiv
  iseqv := ⟨cEquiv_refl, cEquiv_symm, cEquiv_trans⟩

abbrev R : Type := Quotient cSetoid

/-- Every Cauchy sequence is bounded by some natural number `B ≥ 1`. -/
theorem cauchy_bounded (f : CauchySeq) : ∃ B : Nat, 1 ≤ B ∧ ∀ n, Q.le (Q.abs (f.seq n)) (Q.ofNat B) := by
  obtain ⟨N, hN⟩ := f.isCauchy 0
  -- Bound the finite prefix 0..N
  have hpref : ∀ M, ∃ B : Nat, 1 ≤ B ∧ ∀ n, n ≤ M → Q.le (Q.abs (f.seq n)) (Q.ofNat B) := by
    intro M
    induction M with
    | zero =>
      obtain ⟨B, hB⟩ := Q.archimedean (Q.abs (f.seq 0))
      refine ⟨B + 1, by omega, fun n hn => ?_⟩
      have : n = 0 := by omega
      rw [this]
      exact Q.le_of_lt (Q.lt_trans hB (Q.ofNat_lt.mpr (by omega)))
    | succ M ih =>
      obtain ⟨B1, hB1, hM⟩ := ih
      obtain ⟨B2, hB2⟩ := Q.archimedean (Q.abs (f.seq (M + 1)))
      refine ⟨Nat.max B1 (B2 + 1), Nat.le_trans hB1 (Nat.le_max_left _ _), fun n hn => ?_⟩
      by_cases hle : n ≤ M
      · exact Q.le_trans (hM n hle) (Q.ofNat_le.mpr (Nat.le_max_left _ _))
      · have heq : n = M + 1 := by omega
        rw [heq]
        exact Q.le_trans (Q.le_of_lt hB2) (Q.ofNat_le.mpr (Nat.le_trans (by omega) (Nat.le_max_right _ _)))
  obtain ⟨B, hB1, hB⟩ := hpref N
  refine ⟨B + 1, by omega, fun n => ?_⟩
  by_cases hn : n ≤ N
  · exact Q.le_trans (hB n hn) (Q.ofNat_le.mpr (by omega))
  · have hge : N ≤ n := by omega
    have hdiff := hN n N hge (Nat.le_refl N)
    rw [Q.mul_one] at hdiff
    have htri : Q.le (Q.abs (f.seq n)) (Q.add (Q.abs (Q.sub (f.seq n) (f.seq N))) (Q.abs (f.seq N))) := by
      have heq : f.seq n = Q.add (Q.sub (f.seq n) (f.seq N)) (f.seq N) := (Q.sub_add_cancel _ _).symm
      conv => lhs; rw [heq]
      exact Q.abs_add_le _ _
    have hsum : Q.le (Q.add (Q.abs (Q.sub (f.seq n) (f.seq N))) (Q.abs (f.seq N)))
        (Q.add (Q.ofNat 1) (Q.ofNat B)) :=
      Q.add_le_add (Q.le_of_lt hdiff) (hB N (Nat.le_refl N))
    rw [Q.ofNat_add, Nat.add_comm] at hsum
    exact Q.le_trans htri hsum

namespace R

theorem sound {f g : CauchySeq} (h : cEquiv f g) : (Quotient.mk cSetoid f : R) = Quotient.mk cSetoid g :=
  Quotient.sound h

def constSeq (q : Q) : CauchySeq where
  seq := fun _ => q
  isCauchy := fun k => ⟨0, fun _ _ _ _ => by
    rw [Q.sub_self, Q.abs_of_nonneg (Q.le_refl _), Q.zero_mul]
    exact Q.ofNat_lt.mpr (by decide)⟩

def ofRat (q : Q) : R := Quotient.mk cSetoid (constSeq q)
def ofInt (z : Int) : R := ofRat (Q.ofInt z)
def ofNat (n : Nat) : R := ofRat (Q.ofNat n)

def addSeq (f g : CauchySeq) : CauchySeq where
  seq := fun n => Q.add (f.seq n) (g.seq n)
  isCauchy := fun k => by
    obtain ⟨N1, hN1⟩ := f.isCauchy (2 * k + 1)
    obtain ⟨N2, hN2⟩ := g.isCauchy (2 * k + 1)
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : Q.sub (Q.add (f.seq m) (g.seq m)) (Q.add (f.seq n) (g.seq n)) =
        Q.add (Q.sub (f.seq m) (f.seq n)) (Q.sub (g.seq m) (g.seq n)) := by
      unfold Q.sub; rw [Q.neg_add, Q.add_assoc, Q.add_assoc, Q.add_comm (g.seq m), Q.add_assoc,
        Q.add_comm (Q.neg (g.seq n)) (g.seq m)]
    rw [heq]
    have htri := Q.mul_le_mul_of_nonneg_right
      (Q.abs_add_le (Q.sub (f.seq m) (f.seq n)) (Q.sub (g.seq m) (g.seq n)))
      (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
    rw [Q.right_distrib] at htri
    have h2k : Q.ofNat (2 * k + 1 + 1) = Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2) := by
      rw [Q.ofNat_mul]; congr 1; omega
    rw [h2k, ← Q.mul_assoc] at h1 h2
    exact Q.lt_of_le_of_lt htri (q_mul_two_lt_of_add h1 h2)

def negSeq (f : CauchySeq) : CauchySeq where
  seq := fun n => Q.neg (f.seq n)
  isCauchy := fun k => by
    obtain ⟨N, hN⟩ := f.isCauchy k
    refine ⟨N, fun m n hm hn => ?_⟩
    have heq : Q.sub (Q.neg (f.seq m)) (Q.neg (f.seq n)) = Q.neg (Q.sub (f.seq m) (f.seq n)) := by
      unfold Q.sub; rw [Q.neg_add]
    rw [heq, Q.abs_neg]
    exact hN m n hm hn

def mulSeq (f g : CauchySeq) : CauchySeq where
  seq := fun n => Q.mul (f.seq n) (g.seq n)
  isCauchy := fun k => by
    obtain ⟨Bf, hBf1, hBf⟩ := cauchy_bounded f
    obtain ⟨Bg, hBg1, hBg⟩ := cauchy_bounded g
    let B := Nat.max Bf Bg
    have hB1 : 1 ≤ B := Nat.le_trans hBf1 (Nat.le_max_left _ _)
    obtain ⟨N1, hN1⟩ := f.isCauchy (2 * B * (k + 1))
    obtain ⟨N2, hN2⟩ := g.isCauchy (2 * B * (k + 1))
    refine ⟨Nat.max N1 N2, fun m n hm hn => ?_⟩
    have h1 := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
    have h2 := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
    have heq : Q.sub (Q.mul (f.seq m) (g.seq m)) (Q.mul (f.seq n) (g.seq n)) =
        Q.add (Q.mul (Q.sub (f.seq m) (f.seq n)) (g.seq m)) (Q.mul (f.seq n) (Q.sub (g.seq m) (g.seq n))) := by
      unfold Q.sub
      rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg, Q.add_assoc,
        ← Q.add_assoc (Q.neg (Q.mul (f.seq n) (g.seq m))), Q.add_comm (Q.neg _), Q.add_neg, Q.zero_add]
    rw [heq]
    have htri := Q.abs_add_le (Q.mul (Q.sub (f.seq m) (f.seq n)) (g.seq m))
      (Q.mul (f.seq n) (Q.sub (g.seq m) (g.seq n)))
    rw [Q.abs_mul, Q.abs_mul] at htri
    have hgB : Q.le (Q.abs (g.seq m)) (Q.ofNat B) :=
      Q.le_trans (hBg m) (Q.ofNat_le.mpr (Nat.le_max_right _ _))
    have hfB : Q.le (Q.abs (f.seq n)) (Q.ofNat B) :=
      Q.le_trans (hBf n) (Q.ofNat_le.mpr (Nat.le_max_left _ _))
    have ht1 : Q.le (Q.mul (Q.abs (Q.sub (f.seq m) (f.seq n))) (Q.abs (g.seq m)))
        (Q.mul (Q.abs (Q.sub (f.seq m) (f.seq n))) (Q.ofNat B)) :=
      Q.mul_le_mul_of_nonneg_left hgB (Q.abs_nonneg _)
    have ht2 : Q.le (Q.mul (Q.abs (f.seq n)) (Q.abs (Q.sub (g.seq m) (g.seq n))))
        (Q.mul (Q.abs (Q.sub (g.seq m) (g.seq n))) (Q.ofNat B)) := by
      rw [Q.mul_comm (Q.abs (f.seq n))]
      exact Q.mul_le_mul_of_nonneg_left hfB (Q.abs_nonneg _)
    have hcomb := Q.mul_le_mul_of_nonneg_right (Q.le_trans htri (Q.add_le_add ht1 ht2))
      (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
    rw [Q.right_distrib] at hcomb
    have hlt1 : Q.lt (Q.mul (Q.mul (Q.mul (Q.abs (Q.sub (f.seq m) (f.seq n))) (Q.ofNat B)) (Q.ofNat (k + 1))) (Q.ofNat 2)) (Q.ofNat 1) := by
      have hle_c : Q.le (Q.mul (Q.ofNat B) (Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2)))
          (Q.ofNat (2 * B * (k + 1) + 1)) := by
        rw [Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_le]
        have : B * ((k + 1) * 2) = 2 * B * (k + 1) := by ac_rfl
        omega
      have hle_m := Q.mul_le_mul_of_nonneg_left hle_c (Q.abs_nonneg (Q.sub (f.seq m) (f.seq n)))
      rw [Q.mul_assoc, Q.mul_assoc]
      exact Q.lt_of_le_of_lt hle_m h1
    have hlt2 : Q.lt (Q.mul (Q.mul (Q.mul (Q.abs (Q.sub (g.seq m) (g.seq n))) (Q.ofNat B)) (Q.ofNat (k + 1))) (Q.ofNat 2)) (Q.ofNat 1) := by
      have hle_c : Q.le (Q.mul (Q.ofNat B) (Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2)))
          (Q.ofNat (2 * B * (k + 1) + 1)) := by
        rw [Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_le]
        have : B * ((k + 1) * 2) = 2 * B * (k + 1) := by ac_rfl
        omega
      have hle_m := Q.mul_le_mul_of_nonneg_left hle_c (Q.abs_nonneg (Q.sub (g.seq m) (g.seq n)))
      rw [Q.mul_assoc, Q.mul_assoc]
      exact Q.lt_of_le_of_lt hle_m h2
    exact Q.lt_of_le_of_lt hcomb (q_mul_two_lt_of_add hlt1 hlt2)

theorem addSeq_resp {f₁ f₂ g₁ g₂ : CauchySeq} (hf : cEquiv f₁ f₂) (hg : cEquiv g₁ g₂) :
    cEquiv (addSeq f₁ g₁) (addSeq f₂ g₂) := by
  intro k
  obtain ⟨N1, hN1⟩ := hf (2 * k + 1)
  obtain ⟨N2, hN2⟩ := hg (2 * k + 1)
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  dsimp [addSeq]
  have heq : Q.sub (Q.add (f₁.seq n) (g₁.seq n)) (Q.add (f₂.seq n) (g₂.seq n)) =
      Q.add (Q.sub (f₁.seq n) (f₂.seq n)) (Q.sub (g₁.seq n) (g₂.seq n)) := by
    unfold Q.sub; rw [Q.neg_add, Q.add_assoc, Q.add_assoc, Q.add_comm (g₁.seq n), Q.add_assoc,
      Q.add_comm (Q.neg (g₂.seq n)) (g₁.seq n)]
  rw [heq]
  have htri := Q.mul_le_mul_of_nonneg_right
    (Q.abs_add_le (Q.sub (f₁.seq n) (f₂.seq n)) (Q.sub (g₁.seq n) (g₂.seq n)))
    (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
  rw [Q.right_distrib] at htri
  have h2k : Q.ofNat (2 * k + 1 + 1) = Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2) := by
    rw [Q.ofNat_mul]; congr 1; omega
  rw [h2k, ← Q.mul_assoc] at h1 h2
  exact Q.lt_of_le_of_lt htri (q_mul_two_lt_of_add h1 h2)

theorem negSeq_resp {f₁ f₂ : CauchySeq} (hf : cEquiv f₁ f₂) : cEquiv (negSeq f₁) (negSeq f₂) := by
  intro k
  obtain ⟨N, hN⟩ := hf k
  refine ⟨N, fun n hn => ?_⟩
  dsimp [negSeq]
  have heq : Q.sub (Q.neg (f₁.seq n)) (Q.neg (f₂.seq n)) = Q.neg (Q.sub (f₁.seq n) (f₂.seq n)) := by
    unfold Q.sub; rw [Q.neg_add]
  rw [heq, Q.abs_neg]
  exact hN n hn

theorem mulSeq_resp {f₁ f₂ g₁ g₂ : CauchySeq} (hf : cEquiv f₁ f₂) (hg : cEquiv g₁ g₂) :
    cEquiv (mulSeq f₁ g₁) (mulSeq f₂ g₂) := by
  intro k
  obtain ⟨Bf, hBf1, hBf⟩ := cauchy_bounded f₂
  obtain ⟨Bg, hBg1, hBg⟩ := cauchy_bounded g₁
  let B := Nat.max Bf Bg
  obtain ⟨N1, hN1⟩ := hf (2 * B * (k + 1))
  obtain ⟨N2, hN2⟩ := hg (2 * B * (k + 1))
  refine ⟨Nat.max N1 N2, fun n hn => ?_⟩
  have h1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  dsimp [mulSeq]
  have heq : Q.sub (Q.mul (f₁.seq n) (g₁.seq n)) (Q.mul (f₂.seq n) (g₂.seq n)) =
      Q.add (Q.mul (Q.sub (f₁.seq n) (f₂.seq n)) (g₁.seq n)) (Q.mul (f₂.seq n) (Q.sub (g₁.seq n) (g₂.seq n))) := by
    unfold Q.sub
    rw [Q.right_distrib, Q.left_distrib, Q.neg_mul, Q.mul_neg, Q.add_assoc,
      ← Q.add_assoc (Q.neg (Q.mul (f₂.seq n) (g₁.seq n))), Q.add_comm (Q.neg _), Q.add_neg, Q.zero_add]
  rw [heq]
  have htri := Q.abs_add_le (Q.mul (Q.sub (f₁.seq n) (f₂.seq n)) (g₁.seq n))
    (Q.mul (f₂.seq n) (Q.sub (g₁.seq n) (g₂.seq n)))
  rw [Q.abs_mul, Q.abs_mul] at htri
  have hgB : Q.le (Q.abs (g₁.seq n)) (Q.ofNat B) :=
    Q.le_trans (hBg n) (Q.ofNat_le.mpr (Nat.le_max_right _ _))
  have hfB : Q.le (Q.abs (f₂.seq n)) (Q.ofNat B) :=
    Q.le_trans (hBf n) (Q.ofNat_le.mpr (Nat.le_max_left _ _))
  have ht1 : Q.le (Q.mul (Q.abs (Q.sub (f₁.seq n) (f₂.seq n))) (Q.abs (g₁.seq n)))
      (Q.mul (Q.abs (Q.sub (f₁.seq n) (f₂.seq n))) (Q.ofNat B)) :=
    Q.mul_le_mul_of_nonneg_left hgB (Q.abs_nonneg _)
  have ht2 : Q.le (Q.mul (Q.abs (f₂.seq n)) (Q.abs (Q.sub (g₁.seq n) (g₂.seq n))))
      (Q.mul (Q.abs (Q.sub (g₁.seq n) (g₂.seq n))) (Q.ofNat B)) := by
    rw [Q.mul_comm (Q.abs (f₂.seq n))]
    exact Q.mul_le_mul_of_nonneg_left hfB (Q.abs_nonneg _)
  have hcomb := Q.mul_le_mul_of_nonneg_right (Q.le_trans htri (Q.add_le_add ht1 ht2))
    (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
  rw [Q.right_distrib] at hcomb
  have hle_c : Q.le (Q.mul (Q.ofNat B) (Q.mul (Q.ofNat (k + 1)) (Q.ofNat 2)))
      (Q.ofNat (2 * B * (k + 1) + 1)) := by
    rw [Q.ofNat_mul, Q.ofNat_mul, Q.ofNat_le]
    have : B * ((k + 1) * 2) = 2 * B * (k + 1) := by ac_rfl
    omega
  have hlt1 : Q.lt (Q.mul (Q.mul (Q.mul (Q.abs (Q.sub (f₁.seq n) (f₂.seq n))) (Q.ofNat B)) (Q.ofNat (k + 1))) (Q.ofNat 2)) (Q.ofNat 1) := by
    rw [Q.mul_assoc, Q.mul_assoc]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hle_c (Q.abs_nonneg _)) h1
  have hlt2 : Q.lt (Q.mul (Q.mul (Q.mul (Q.abs (Q.sub (g₁.seq n) (g₂.seq n))) (Q.ofNat B)) (Q.ofNat (k + 1))) (Q.ofNat 2)) (Q.ofNat 1) := by
    rw [Q.mul_assoc, Q.mul_assoc]
    exact Q.lt_of_le_of_lt (Q.mul_le_mul_of_nonneg_left hle_c (Q.abs_nonneg _)) h2
  exact Q.lt_of_le_of_lt hcomb (q_mul_two_lt_of_add hlt1 hlt2)

def add : R → R → R := Quotient.lift₂ (fun f g => Quotient.mk cSetoid (addSeq f g))
  (fun _ _ _ _ hf hg => Quotient.sound (addSeq_resp hf hg))
def neg : R → R := Quotient.lift (fun f => Quotient.mk cSetoid (negSeq f))
  (fun _ _ hf => Quotient.sound (negSeq_resp hf))
def sub (x y : R) : R := add x (neg y)
def mul : R → R → R := Quotient.lift₂ (fun f g => Quotient.mk cSetoid (mulSeq f g))
  (fun _ _ _ _ hf hg => Quotient.sound (mulSeq_resp hf hg))

def pow (x : R) : Nat → R
  | 0 => ofNat 1
  | k + 1 => mul (pow x k) x

-- Ring laws on R (lifted in 2 lines each from Q!)
theorem eq_of_pointwise {f g : CauchySeq} (h : ∀ n, f.seq n = g.seq n) :
    (Quotient.mk cSetoid f : R) = Quotient.mk cSetoid g := by
  apply sound; intro k; refine ⟨0, fun n _ => ?_⟩
  rw [h n, Q.sub_self, Q.abs_of_nonneg (Q.le_refl _), Q.zero_mul]
  exact Q.ofNat_lt.mpr (by decide)

theorem add_comm (x y : R) : add x y = add y x :=
  Quotient.inductionOn₂ x y fun _ _ => eq_of_pointwise fun _ => Q.add_comm _ _

theorem add_assoc (x y z : R) : add (add x y) z = add x (add y z) :=
  Quotient.inductionOn₃ x y z fun _ _ _ => eq_of_pointwise fun _ => Q.add_assoc _ _ _

theorem add_zero (x : R) : add x (ofNat 0) = x :=
  Quotient.inductionOn x fun _ => eq_of_pointwise fun _ => Q.add_zero _

theorem zero_add (x : R) : add (ofNat 0) x = x := by rw [add_comm, add_zero]

theorem add_neg (x : R) : add x (neg x) = ofNat 0 :=
  Quotient.inductionOn x fun _ => eq_of_pointwise fun _ => Q.add_neg _

theorem neg_neg (x : R) : neg (neg x) = x :=
  Quotient.inductionOn x fun _ => eq_of_pointwise fun _ => Q.neg_neg _

theorem mul_comm (x y : R) : mul x y = mul y x :=
  Quotient.inductionOn₂ x y fun _ _ => eq_of_pointwise fun _ => Q.mul_comm _ _

theorem mul_assoc (x y z : R) : mul (mul x y) z = mul x (mul y z) :=
  Quotient.inductionOn₃ x y z fun _ _ _ => eq_of_pointwise fun _ => Q.mul_assoc _ _ _

theorem mul_one (x : R) : mul x (ofNat 1) = x :=
  Quotient.inductionOn x fun _ => eq_of_pointwise fun _ => Q.mul_one _

theorem one_mul (x : R) : mul (ofNat 1) x = x := by rw [mul_comm, mul_one]

theorem mul_zero (x : R) : mul x (ofNat 0) = ofNat 0 :=
  Quotient.inductionOn x fun _ => eq_of_pointwise fun _ => Q.mul_zero _

theorem zero_mul (x : R) : mul (ofNat 0) x = ofNat 0 := by rw [mul_comm, mul_zero]

theorem left_distrib (x y z : R) : mul x (add y z) = add (mul x y) (mul x z) :=
  Quotient.inductionOn₃ x y z fun _ _ _ => eq_of_pointwise fun _ => Q.left_distrib _ _ _

theorem right_distrib (x y z : R) : mul (add x y) z = add (mul x z) (mul y z) := by
  rw [mul_comm, left_distrib, mul_comm z x, mul_comm z y]

theorem neg_mul (x y : R) : mul (neg x) y = neg (mul x y) :=
  Quotient.inductionOn₂ x y fun _ _ => eq_of_pointwise fun _ => Q.neg_mul _ _

theorem mul_neg (x y : R) : mul x (neg y) = neg (mul x y) := by
  rw [mul_comm, neg_mul, mul_comm]

theorem ofRat_add (p q : Q) : add (ofRat p) (ofRat q) = ofRat (Q.add p q) :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_neg (p : Q) : neg (ofRat p) = ofRat (Q.neg p) :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_mul (p q : Q) : mul (ofRat p) (ofRat q) = ofRat (Q.mul p q) :=
  eq_of_pointwise fun _ => rfl

theorem ofRat_pow (p : Q) (k : Nat) : pow (ofRat p) k = ofRat (Q.pow p k) := by
  induction k with
  | zero => rfl
  | succ k ih => unfold pow Q.pow; rw [ih, ofRat_mul]

theorem mul_pow (x y : R) (k : Nat) : pow (mul x y) k = mul (pow x k) (pow y k) := by
  induction k with
  | zero => unfold pow; rw [mul_one]
  | succ k ih =>
    unfold pow; rw [ih]
    calc mul (mul (pow x k) (pow y k)) (mul x y)
        = mul (pow x k) (mul (pow y k) (mul x y)) := mul_assoc _ _ _
      _ = mul (pow x k) (mul x (mul (pow y k) y)) := by
            rw [← mul_assoc (pow y k) x y, mul_comm (pow y k) x, mul_assoc x (pow y k) y]
      _ = mul (mul (pow x k) x) (mul (pow y k) y) := (mul_assoc _ _ _).symm

theorem neg_pow_even (x : R) (k : Nat) : pow (neg x) (2 * k) = pow x (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2]
    unfold pow; unfold pow
    rw [ih, mul_neg, mul_neg, neg_mul, neg_neg]

theorem neg_pow_odd (x : R) (k : Nat) : pow (neg x) (2 * k + 1) = neg (pow x (2 * k + 1)) := by
  unfold pow
  rw [neg_pow_even, mul_neg]

-- Order on R
def ltSeq (f g : CauchySeq) : Prop :=
  ∃ k N : Nat, ∀ n, N ≤ n → Q.le (Q.ofNat 1) (Q.mul (Q.sub (g.seq n) (f.seq n)) (Q.ofNat (k + 1)))

theorem ltSeq_resp_left {f₁ f₂ g₁ g₂ : CauchySeq} (hf : cEquiv f₁ f₂) (hg : cEquiv g₁ g₂)
    (h : ltSeq f₁ g₁) : ltSeq f₂ g₂ := by
  obtain ⟨k, N0, hN0⟩ := h
  obtain ⟨N1, hN1⟩ := hf (4 * (k + 1) - 1)
  obtain ⟨N2, hN2⟩ := hg (4 * (k + 1) - 1)
  refine ⟨2 * k + 1, Nat.max N0 (Nat.max N1 N2), fun n hn => ?_⟩
  have h0 := hN0 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have h1 := hN1 n (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hn)
  have h2 := hN2 n (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hn)
  have h4k : 4 * (k + 1) - 1 + 1 = 4 * (k + 1) := by omega
  rw [h4k] at h1 h2
  -- g₂ - f₂ = (g₁ - f₁) + (f₁ - f₂) + (g₂ - g₁)
  have heq : Q.sub (g₂.seq n) (f₂.seq n) =
      Q.add (Q.sub (g₁.seq n) (f₁.seq n)) (Q.add (Q.sub (f₁.seq n) (f₂.seq n)) (Q.sub (g₂.seq n) (g₁.seq n))) := by
    unfold Q.sub
    calc Q.add (g₂.seq n) (Q.neg (f₂.seq n))
        = Q.add (Q.add (g₂.seq n) (Q.add (Q.neg (g₁.seq n)) (g₁.seq n)))
            (Q.add (Q.add (Q.neg (f₁.seq n)) (f₁.seq n)) (Q.neg (f₂.seq n))) := by
            rw [Q.add_comm (Q.neg (g₁.seq n)), Q.add_neg, Q.add_zero,
                Q.add_comm (Q.neg (f₁.seq n)), Q.add_neg, Q.zero_add]
      _ = Q.add (Q.add (g₁.seq n) (Q.neg (f₁.seq n)))
            (Q.add (Q.add (f₁.seq n) (Q.neg (f₂.seq n))) (Q.add (g₂.seq n) (Q.neg (g₁.seq n)))) := by
            simp only [Q.add_assoc]
            rw [Q.add_comm (g₂.seq n), Q.add_assoc, Q.add_comm (Q.neg (g₁.seq n)), Q.add_assoc]
            simp only [Q.add_assoc]
  -- Multiply by 4*(k+1):
  -- (g₁ - f₁) * 4*(k+1) ≥ 4, and |(f₁ - f₂) + (g₂ - g₁)| * 4*(k+1) < 2, so (g₂ - f₂) * 4*(k+1) > 2 => * 2*(k+1) ≥ 1!
  have hd1 : Q.le (Q.neg (Q.mul (Q.sub (f₁.seq n) (f₂.seq n)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
    have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (f₁.seq n) (f₂.seq n))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
    rw [Q.neg_mul] at ha
    exact Q.le_trans ha (Q.le_of_lt h1)
  have hd2 : Q.le (Q.neg (Q.mul (Q.sub (g₂.seq n) (g₁.seq n)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
    have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (g₂.seq n) (g₁.seq n))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
    rw [Q.neg_mul, Q.abs_sub_comm] at ha
    exact Q.le_trans ha (Q.le_of_lt h2)
  have hmain : Q.le (Q.ofNat 4) (Q.mul (Q.sub (g₁.seq n) (f₁.seq n)) (Q.ofNat (4 * (k + 1)))) := by
    have hm := Q.mul_le_mul_of_nonneg_right h0 (Q.ofNat_le.mpr (Nat.zero_le 4))
    rw [Q.one_mul, Q.mul_assoc, Q.ofNat_mul] at hm
    have : (k + 1) * 4 = 4 * (k + 1) := Nat.mul_comm _ _
    rwa [this] at hm
  -- From hmain, hd1, hd2: 2 ≤ (g₂ - f₂) * (4*(k+1))
  have hsum4 : Q.le (Q.ofNat 2) (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (4 * (k + 1)))) := by
    rw [heq, Q.right_distrib, Q.right_distrib]
    have hadd_neg := Q.add_le_add hd1 hd2
    rw [Q.ofNat_add] at hadd_neg
    have hneg_le : Q.le (Q.neg (Q.ofNat 2))
        (Q.add (Q.mul (Q.sub (f₁.seq n) (f₂.seq n)) (Q.ofNat (4 * (k + 1))))
          (Q.mul (Q.sub (g₂.seq n) (g₁.seq n)) (Q.ofNat (4 * (k + 1))))) := by
      have := Q.neg_le_neg hadd_neg
      rwa [Q.neg_add, Q.neg_neg, Q.neg_neg] at this
    have hcomb := Q.add_le_add hmain hneg_le
    have h42 : Q.add (Q.ofNat 4) (Q.neg (Q.ofNat 2)) = Q.ofNat 2 := by
      unfold Q.ofNat; rw [Q.ofInt_neg, Q.ofInt_add]; rfl
    rwa [h42] at hcomb
  -- Divide by 2: (2*(k+1)) * 2 = 4*(k+1)
  have h4eq : Q.ofNat (4 * (k + 1)) = Q.mul (Q.ofNat (2 * k + 1 + 1)) (Q.ofNat 2) := by
    rw [Q.ofNat_mul]; congr 1; omega
  rw [h4eq, ← Q.mul_assoc] at hsum4
  have hhalf := Q.half_le_half hsum4
  have h2half : Q.half (Q.ofNat 2) = Q.ofNat 1 := by
    apply Q.sound; unfold qEquiv Q.halfRaw; rfl
  have hmulhalf : Q.half (Q.mul (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
      Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1)) := by
    have := Q.half_mul_two (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1)))
    have hcomm : Q.half (Q.mul (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
        Q.mul (Q.half (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1)))) (Q.ofNat 2) := by
      refine Quotient.inductionOn (Q.mul (Q.sub (g₂.seq n) (f₂.seq n)) (Q.ofNat (2 * k + 1 + 1))) fun a => Q.sound ?_
      unfold qEquiv Q.halfRaw Q.mulRaw; simp only [Int.natCast_mul]; ac_rfl
    rw [hcomm, this]
  rwa [h2half, hmulhalf] at hhalf

def lt : R → R → Prop := Quotient.lift₂ ltSeq
  (fun _ _ _ _ hf hg => propext ⟨ltSeq_resp_left hf hg, ltSeq_resp_left (cEquiv_symm hf) (cEquiv_symm hg)⟩)

def le (x y : R) : Prop := ¬ lt y x

theorem lt_irrefl (x : R) : ¬ lt x x := by
  refine Quotient.inductionOn x fun f h => ?_
  obtain ⟨k, N, hN⟩ := h
  have h1 := hN N (Nat.le_refl N)
  rw [Q.sub_self, Q.zero_mul] at h1
  exact Q.ofNat_lt.mpr (by decide : 0 < 1) h1

theorem lt_trans {x y z : R} (h1 : lt x y) (h2 : lt y z) : lt x z := by
  refine Quotient.inductionOn₃ x y z (fun f g h h1 h2 => ?_) h1 h2
  obtain ⟨k1, N1, hN1⟩ := h1
  obtain ⟨k2, N2, hN2⟩ := h2
  let K := Nat.max k1 k2
  refine ⟨K, Nat.max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have a2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  have hpos1 : Q.le (Q.ofNat 0) (Q.sub (g.seq n) (f.seq n)) := by
    cases Q.le_total (Q.ofNat 0) (Q.sub (g.seq n) (f.seq n)) with
    | inl h => exact h
    | inr hle =>
      have hm := Q.mul_le_mul_of_nonneg_right hle (Q.ofNat_le.mpr (Nat.zero_le (k1 + 1)))
      rw [Q.zero_mul] at hm
      exact absurd (Q.le_trans a1 hm) (Q.ofNat_lt.mpr (by decide : 0 < 1))
  have hpos2 : Q.le (Q.ofNat 0) (Q.sub (h.seq n) (g.seq n)) := by
    cases Q.le_total (Q.ofNat 0) (Q.sub (h.seq n) (g.seq n)) with
    | inl h => exact h
    | inr hle =>
      have hm := Q.mul_le_mul_of_nonneg_right hle (Q.ofNat_le.mpr (Nat.zero_le (k2 + 1)))
      rw [Q.zero_mul] at hm
      exact absurd (Q.le_trans a2 hm) (Q.ofNat_lt.mpr (by decide : 0 < 1))
  have b1 := Q.le_trans a1 (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le.mpr (Nat.succ_le_succ (Nat.le_max_left k1 k2))) hpos1)
  have b2 := Q.le_trans a2 (Q.mul_le_mul_of_nonneg_left (Q.ofNat_le.mpr (Nat.succ_le_succ (Nat.le_max_right k1 k2))) hpos2)
  have hsum := Q.add_le_add b1 b2
  rw [Q.ofNat_add, ← Q.right_distrib] at hsum
  have heq : Q.add (Q.sub (g.seq n) (f.seq n)) (Q.sub (h.seq n) (g.seq n)) = Q.sub (h.seq n) (f.seq n) := by
    unfold Q.sub
    rw [Q.add_comm (Q.add (g.seq n) _), Q.add_assoc, ← Q.add_assoc (Q.neg (g.seq n)),
      Q.add_comm (Q.neg (g.seq n)), Q.add_neg, Q.zero_add]
  rw [heq] at hsum
  exact Q.le_trans (Q.ofNat_le.mpr (by decide : 1 ≤ 2)) hsum

theorem lt_trichotomy (x y : R) : lt x y ∨ x = y ∨ lt y x := by
  refine Quotient.inductionOn₂ x y fun f g => ?_
  by_cases h1 : ltSeq f g
  · exact Or.inl h1
  · by_cases h2 : ltSeq g f
    · exact Or.inr (Or.inr h2)
    · right; left
      apply sound
      intro k
      obtain ⟨N1, hN1⟩ := f.isCauchy (4 * (k + 1) - 1)
      obtain ⟨N2, hN2⟩ := g.isCauchy (4 * (k + 1) - 1)
      let N := Nat.max N1 N2
      refine ⟨N, fun n hn => ?_⟩
      -- If |f n - g n| * (k + 1) ≥ 1, then for all m ≥ N, |f m - g m| * (2*(k+1)) ≥ 1 with fixed sign -> ltSeq!
      intro hle1
      have h4k : 4 * (k + 1) - 1 + 1 = 4 * (k + 1) := by omega
      -- Case split on sign of f n - g n
      cases Q.le_total (f.seq n) (g.seq n) with
      | inl hfg =>
        apply h1
        refine ⟨2 * k + 1, N, fun m hm => ?_⟩
        have hf_m := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hg_m := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        rw [h4k] at hf_m hg_m
        have hsub_nn : Q.le (Q.ofNat 0) (Q.sub (g.seq n) (f.seq n)) := by
          have := Q.add_le_add_right hfg (Q.neg (f.seq n))
          rwa [Q.add_neg] at this
        rw [Q.abs_sub_comm, Q.abs_of_nonneg hsub_nn] at hle1
        have hmain : Q.le (Q.ofNat 4) (Q.mul (Q.sub (g.seq n) (f.seq n)) (Q.ofNat (4 * (k + 1)))) := by
          have hm4 := Q.mul_le_mul_of_nonneg_right hle1 (Q.ofNat_le.mpr (Nat.zero_le 4))
          rw [Q.one_mul, Q.mul_assoc, Q.ofNat_mul] at hm4
          have : (k + 1) * 4 = 4 * (k + 1) := Nat.mul_comm _ _
          rwa [this] at hm4
        have heq : Q.sub (g.seq m) (f.seq m) =
            Q.add (Q.sub (g.seq n) (f.seq n)) (Q.add (Q.sub (f.seq n) (f.seq m)) (Q.sub (g.seq m) (g.seq n))) := by
          unfold Q.sub
          calc Q.add (g.seq m) (Q.neg (f.seq m))
              = Q.add (Q.add (g.seq m) (Q.add (Q.neg (g.seq n)) (g.seq n)))
                  (Q.add (Q.add (Q.neg (f.seq n)) (f.seq n)) (Q.neg (f.seq m))) := by
                  rw [Q.add_comm (Q.neg (g.seq n)), Q.add_neg, Q.add_zero,
                      Q.add_comm (Q.neg (f.seq n)), Q.add_neg, Q.zero_add]
            _ = Q.add (Q.add (g.seq n) (Q.neg (f.seq n)))
                  (Q.add (Q.add (f.seq n) (Q.neg (f.seq m))) (Q.add (g.seq m) (Q.neg (g.seq n)))) := by
                  simp only [Q.add_assoc]
                  rw [Q.add_comm (g.seq m), Q.add_assoc, Q.add_comm (Q.neg (g.seq n)), Q.add_assoc]
                  simp only [Q.add_assoc]
        have hd1 : Q.le (Q.neg (Q.mul (Q.sub (f.seq n) (f.seq m)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
          have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (f.seq n) (f.seq m))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
          rw [Q.neg_mul, Q.abs_sub_comm] at ha
          exact Q.le_trans ha (Q.le_of_lt hf_m)
        have hd2 : Q.le (Q.neg (Q.mul (Q.sub (g.seq m) (g.seq n)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
          have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (g.seq m) (g.seq n))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
          rw [Q.neg_mul] at ha
          exact Q.le_trans ha (Q.le_of_lt hg_m)
        have hsum4 : Q.le (Q.ofNat 2) (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (4 * (k + 1)))) := by
          rw [heq, Q.right_distrib, Q.right_distrib]
          have hadd_neg := Q.add_le_add hd1 hd2
          rw [Q.ofNat_add] at hadd_neg
          have hneg_le : Q.le (Q.neg (Q.ofNat 2))
              (Q.add (Q.mul (Q.sub (f.seq n) (f.seq m)) (Q.ofNat (4 * (k + 1))))
                (Q.mul (Q.sub (g.seq m) (g.seq n)) (Q.ofNat (4 * (k + 1))))) := by
            have := Q.neg_le_neg hadd_neg
            rwa [Q.neg_add, Q.neg_neg, Q.neg_neg] at this
          have hcomb := Q.add_le_add hmain hneg_le
          have h42 : Q.add (Q.ofNat 4) (Q.neg (Q.ofNat 2)) = Q.ofNat 2 := by
            unfold Q.ofNat; rw [Q.ofInt_neg, Q.ofInt_add]; rfl
          rwa [h42] at hcomb
        have h4eq : Q.ofNat (4 * (k + 1)) = Q.mul (Q.ofNat (2 * k + 1 + 1)) (Q.ofNat 2) := by
          rw [Q.ofNat_mul]; congr 1; omega
        rw [h4eq, ← Q.mul_assoc] at hsum4
        have hhalf := Q.half_le_half hsum4
        have h2half : Q.half (Q.ofNat 2) = Q.ofNat 1 := by
          apply Q.sound; unfold qEquiv Q.halfRaw; rfl
        have hmulhalf : Q.half (Q.mul (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
            Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1)) := by
          have := Q.half_mul_two (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1)))
          have hcomm : Q.half (Q.mul (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
              Q.mul (Q.half (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1)))) (Q.ofNat 2) := by
            refine Quotient.inductionOn (Q.mul (Q.sub (g.seq m) (f.seq m)) (Q.ofNat (2 * k + 1 + 1))) fun a => Q.sound ?_
            unfold qEquiv Q.halfRaw Q.mulRaw; simp only [Int.natCast_mul]; ac_rfl
          rw [hcomm, this]
        rwa [h2half, hmulhalf] at hhalf
      | inr hgf =>
        apply h2
        refine ⟨2 * k + 1, N, fun m hm => ?_⟩
        have hf_m := hN1 m n (Nat.le_trans (Nat.le_max_left _ _) hm) (Nat.le_trans (Nat.le_max_left _ _) hn)
        have hg_m := hN2 m n (Nat.le_trans (Nat.le_max_right _ _) hm) (Nat.le_trans (Nat.le_max_right _ _) hn)
        rw [h4k] at hf_m hg_m
        have hsub_nn : Q.le (Q.ofNat 0) (Q.sub (f.seq n) (g.seq n)) := by
          have := Q.add_le_add_right hgf (Q.neg (g.seq n))
          rwa [Q.add_neg] at this
        rw [Q.abs_of_nonneg hsub_nn] at hle1
        have hmain : Q.le (Q.ofNat 4) (Q.mul (Q.sub (f.seq n) (g.seq n)) (Q.ofNat (4 * (k + 1)))) := by
          have hm4 := Q.mul_le_mul_of_nonneg_right hle1 (Q.ofNat_le.mpr (Nat.zero_le 4))
          rw [Q.one_mul, Q.mul_assoc, Q.ofNat_mul] at hm4
          have : (k + 1) * 4 = 4 * (k + 1) := Nat.mul_comm _ _
          rwa [this] at hm4
        have heq : Q.sub (f.seq m) (g.seq m) =
            Q.add (Q.sub (f.seq n) (g.seq n)) (Q.add (Q.sub (g.seq n) (g.seq m)) (Q.sub (f.seq m) (f.seq n))) := by
          unfold Q.sub
          calc Q.add (f.seq m) (Q.neg (g.seq m))
              = Q.add (Q.add (f.seq m) (Q.add (Q.neg (f.seq n)) (f.seq n)))
                  (Q.add (Q.add (Q.neg (g.seq n)) (g.seq n)) (Q.neg (g.seq m))) := by
                  rw [Q.add_comm (Q.neg (f.seq n)), Q.add_neg, Q.add_zero,
                      Q.add_comm (Q.neg (g.seq n)), Q.add_neg, Q.zero_add]
            _ = Q.add (Q.add (f.seq n) (Q.neg (g.seq n)))
                  (Q.add (Q.add (g.seq n) (Q.neg (g.seq m))) (Q.add (f.seq m) (Q.neg (f.seq n)))) := by
                  simp only [Q.add_assoc]
                  rw [Q.add_comm (f.seq m), Q.add_assoc, Q.add_comm (Q.neg (f.seq n)), Q.add_assoc]
                  simp only [Q.add_assoc]
        have hd1 : Q.le (Q.neg (Q.mul (Q.sub (g.seq n) (g.seq m)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
          have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (g.seq n) (g.seq m))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
          rw [Q.neg_mul, Q.abs_sub_comm] at ha
          exact Q.le_trans ha (Q.le_of_lt hg_m)
        have hd2 : Q.le (Q.neg (Q.mul (Q.sub (f.seq m) (f.seq n)) (Q.ofNat (4 * (k + 1))))) (Q.ofNat 1) := by
          have ha := Q.mul_le_mul_of_nonneg_right (Q.neg_le_abs (Q.sub (f.seq m) (f.seq n))) (Q.ofNat_le.mpr (Nat.zero_le (4 * (k + 1))))
          rw [Q.neg_mul] at ha
          exact Q.le_trans ha (Q.le_of_lt hf_m)
        have hsum4 : Q.le (Q.ofNat 2) (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (4 * (k + 1)))) := by
          rw [heq, Q.right_distrib, Q.right_distrib]
          have hadd_neg := Q.add_le_add hd1 hd2
          rw [Q.ofNat_add] at hadd_neg
          have hneg_le : Q.le (Q.neg (Q.ofNat 2))
              (Q.add (Q.mul (Q.sub (g.seq n) (g.seq m)) (Q.ofNat (4 * (k + 1))))
                (Q.mul (Q.sub (f.seq m) (f.seq n)) (Q.ofNat (4 * (k + 1))))) := by
            have := Q.neg_le_neg hadd_neg
            rwa [Q.neg_add, Q.neg_neg, Q.neg_neg] at this
          have hcomb := Q.add_le_add hmain hneg_le
          have h42 : Q.add (Q.ofNat 4) (Q.neg (Q.ofNat 2)) = Q.ofNat 2 := by
            unfold Q.ofNat; rw [Q.ofInt_neg, Q.ofInt_add]; rfl
          rwa [h42] at hcomb
        have h4eq : Q.ofNat (4 * (k + 1)) = Q.mul (Q.ofNat (2 * k + 1 + 1)) (Q.ofNat 2) := by
          rw [Q.ofNat_mul]; congr 1; omega
        rw [h4eq, ← Q.mul_assoc] at hsum4
        have hhalf := Q.half_le_half hsum4
        have h2half : Q.half (Q.ofNat 2) = Q.ofNat 1 := by
          apply Q.sound; unfold qEquiv Q.halfRaw; rfl
        have hmulhalf : Q.half (Q.mul (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
            Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1)) := by
          have := Q.half_mul_two (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1)))
          have hcomm : Q.half (Q.mul (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1))) (Q.ofNat 2)) =
              Q.mul (Q.half (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1)))) (Q.ofNat 2) := by
            refine Quotient.inductionOn (Q.mul (Q.sub (f.seq m) (g.seq m)) (Q.ofNat (2 * k + 1 + 1))) fun a => Q.sound ?_
            unfold qEquiv Q.halfRaw Q.mulRaw; simp only [Int.natCast_mul]; ac_rfl
          rw [hcomm, this]
        rwa [h2half, hmulhalf] at hhalf

theorem le_refl (x : R) : le x x := lt_irrefl x
theorem le_of_lt {x y : R} (h : lt x y) : le x y := fun hyx => lt_irrefl x (lt_trans h hyx)
theorem le_antisymm {x y : R} (h1 : le x y) (h2 : le y x) : x = y := by
  rcases lt_trichotomy x y with h | h | h
  · exact absurd h h2
  · exact h
  · exact absurd h h1
theorem lt_of_le_of_lt {x y z : R} (h1 : le x y) (h2 : lt y z) : lt x z := by
  rcases lt_trichotomy x y with h | rfl | h
  · exact lt_trans h h2
  · exact h2
  · exact absurd h h1
theorem lt_of_lt_of_le {x y z : R} (h1 : lt x y) (h2 : le y z) : lt x z := by
  rcases lt_trichotomy y z with h | rfl | h
  · exact lt_trans h1 h
  · exact h1
  · exact absurd h h2
theorem le_trans {x y z : R} (h1 : le x y) (h2 : le y z) : le x z :=
  fun hzx => h1 (lt_of_le_of_lt h2 hzx)

theorem neg_lt_neg {x y : R} (h : lt x y) : lt (neg y) (neg x) := by
  refine Quotient.inductionOn₂ x y (fun f g h => ?_) h
  obtain ⟨k, N, hN⟩ := h
  refine ⟨k, N, fun n hn => ?_⟩
  change Q.le (Q.ofNat 1) (Q.mul (Q.sub (Q.neg (f.seq n)) (Q.neg (g.seq n))) (Q.ofNat (k + 1)))
  have heq : Q.sub (Q.neg (f.seq n)) (Q.neg (g.seq n)) = Q.sub (g.seq n) (f.seq n) := by
    unfold Q.sub; rw [Q.neg_neg, Q.add_comm]
  rw [heq]; exact hN n hn

theorem neg_le_neg {x y : R} (h : le x y) : le (neg y) (neg x) := by
  intro hlt
  have h1 := neg_lt_neg hlt
  rw [neg_neg, neg_neg] at h1
  exact h h1

theorem add_lt_add_left {x y : R} (h : lt x y) (z : R) : lt (add z x) (add z y) := by
  refine Quotient.inductionOn₃ x y z (fun f g w h => ?_) h
  obtain ⟨k, N, hN⟩ := h
  refine ⟨k, N, fun n hn => ?_⟩
  change Q.le (Q.ofNat 1) (Q.mul (Q.sub (Q.add (w.seq n) (g.seq n)) (Q.add (w.seq n) (f.seq n))) (Q.ofNat (k + 1)))
  have heq : Q.sub (Q.add (w.seq n) (g.seq n)) (Q.add (w.seq n) (f.seq n)) = Q.sub (g.seq n) (f.seq n) := by
    unfold Q.sub
    rw [Q.neg_add, Q.add_comm (w.seq n) (g.seq n), Q.add_assoc, ← Q.add_assoc (w.seq n), Q.add_neg, Q.zero_add]
  rw [heq]; exact hN n hn

theorem add_lt_add_right {x y : R} (h : lt x y) (z : R) : lt (add x z) (add y z) := by
  rw [add_comm x z, add_comm y z]; exact add_lt_add_left h z

theorem mul_pos {x y : R} (hx : lt (ofNat 0) x) (hy : lt (ofNat 0) y) : lt (ofNat 0) (mul x y) := by
  refine Quotient.inductionOn₂ x y (fun f g hx hy => ?_) hx hy
  obtain ⟨k1, N1, hN1⟩ := hx
  obtain ⟨k2, N2, hN2⟩ := hy
  refine ⟨(k1 + 1) * (k2 + 1) - 1, Nat.max N1 N2, fun n hn => ?_⟩
  have a1 := hN1 n (Nat.le_trans (Nat.le_max_left _ _) hn)
  have a2 := hN2 n (Nat.le_trans (Nat.le_max_right _ _) hn)
  dsimp [constSeq] at a1 a2
  change Q.le (Q.ofNat 1) (Q.mul (Q.sub (Q.mul (f.seq n) (g.seq n)) (Q.ofNat 0)) (Q.ofNat ((k1 + 1) * (k2 + 1) - 1 + 1)))
  have hsub0 : ∀ q : Q, Q.sub q (Q.ofNat 0) = q := fun q => by
    unfold Q.sub
    have : Q.neg (Q.ofNat 0) = Q.ofNat 0 := by apply Q.sound; unfold qEquiv Q.negRaw; rfl
    rw [this, Q.add_zero]
  rw [hsub0] at a1 a2 ⊢
  have hk : (k1 + 1) * (k2 + 1) - 1 + 1 = (k1 + 1) * (k2 + 1) := by
    have : 1 ≤ (k1 + 1) * (k2 + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  rw [hk, ← Q.ofNat_mul]
  have h1nn : Q.le (Q.ofNat 0) (Q.mul (f.seq n) (Q.ofNat (k1 + 1))) :=
    Q.le_trans (Q.ofNat_le.mpr (Nat.zero_le 1)) a1
  have hm1 := Q.mul_le_mul_of_nonneg_left a2 h1nn
  rw [Q.mul_one] at hm1
  have hm := Q.le_trans a1 hm1
  have heq : Q.mul (Q.mul (f.seq n) (Q.ofNat (k1 + 1))) (Q.mul (g.seq n) (Q.ofNat (k2 + 1))) =
      Q.mul (Q.mul (f.seq n) (g.seq n)) (Q.mul (Q.ofNat (k1 + 1)) (Q.ofNat (k2 + 1))) := by
    rw [Q.mul_assoc, ← Q.mul_assoc (Q.ofNat (k1 + 1)), Q.mul_comm (Q.ofNat (k1 + 1)) (g.seq n),
        Q.mul_assoc (g.seq n), ← Q.mul_assoc]
  rwa [heq] at hm

theorem mul_lt_mul_of_pos_right {x y z : R} (h : lt x y) (hz : lt (ofNat 0) z) :
    lt (mul x z) (mul y z) := by
  have hpos : lt (ofNat 0) (sub y x) := by
    have := add_lt_add_right h (neg x)
    rwa [add_neg] at this
  have hm := mul_pos hpos hz
  have hd : mul (sub y x) z = sub (mul y z) (mul x z) := by
    unfold sub; rw [right_distrib, neg_mul]
  rw [hd] at hm
  have := add_lt_add_right hm (mul x z)
  rw [zero_add] at this
  unfold sub at this
  rwa [add_assoc, add_comm (neg (mul x z)), add_neg, add_zero] at this

theorem mul_lt_mul_of_pos_left {x y z : R} (h : lt x y) (hz : lt (ofNat 0) z) :
    lt (mul z x) (mul z y) := by
  rw [mul_comm z x, mul_comm z y]; exact mul_lt_mul_of_pos_right h hz

theorem mul_le_mul_of_nonneg_right {x y z : R} (h : le x y) (hz : le (ofNat 0) z) :
    le (mul x z) (mul y z) := by
  rcases lt_trichotomy (ofNat 0) z with hz_pos | rfl | hz_neg
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact le_of_lt (mul_lt_mul_of_pos_right hxy hz_pos)
    · exact le_refl _
    · exact absurd hyx h
  · rw [mul_zero, mul_zero]; exact le_refl _
  · exact absurd hz_neg hz

theorem mul_le_mul_of_nonneg_left {x y z : R} (h : le x y) (hz : le (ofNat 0) z) :
    le (mul z x) (mul z y) := by
  rw [mul_comm z x, mul_comm z y]; exact mul_le_mul_of_nonneg_right h hz

theorem pow_pos {x : R} (hx : lt (ofNat 0) x) (k : Nat) : lt (ofNat 0) (pow x k) := by
  induction k with
  | zero =>
    change ltSeq (constSeq (Q.ofNat 0)) (constSeq (Q.ofNat 1))
    refine ⟨0, 0, fun _ _ => ?_⟩
    dsimp [constSeq]; rw [Q.mul_one]
    have : Q.sub (Q.ofNat 1) (Q.ofNat 0) = Q.ofNat 1 := by
      unfold Q.sub
      have : Q.neg (Q.ofNat 0) = Q.ofNat 0 := by apply Q.sound; unfold qEquiv Q.negRaw; rfl
      rw [this, Q.add_zero]
    rw [this]; exact Q.le_refl _
  | succ k ih => exact mul_pos ih hx

theorem pow_nonneg {x : R} (hx : le (ofNat 0) x) (k : Nat) : le (ofNat 0) (pow x k) := by
  rcases lt_trichotomy (ofNat 0) x with hpos | rfl | hneg
  · exact le_of_lt (pow_pos hpos k)
  · cases k with
    | zero =>
      unfold pow
      exact le_of_lt (by
        change ltSeq (constSeq (Q.ofNat 0)) (constSeq (Q.ofNat 1))
        refine ⟨0, 0, fun _ _ => ?_⟩
        dsimp [constSeq]; rw [Q.mul_one]
        have : Q.sub (Q.ofNat 1) (Q.ofNat 0) = Q.ofNat 1 := by
          unfold Q.sub
          have : Q.neg (Q.ofNat 0) = Q.ofNat 0 := by apply Q.sound; unfold qEquiv Q.negRaw; rfl
          rw [this, Q.add_zero]
        rw [this]; exact Q.le_refl _)
    | succ k => unfold pow; rw [mul_zero]; exact le_refl _
  · exact absurd hneg hx

theorem pow_le_pow_left {x y : R} (hx : le (ofNat 0) x) (hxy : le x y) (k : Nat) :
    le (pow x k) (pow y k) := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    unfold pow
    have hy : le (ofNat 0) y := le_trans hx hxy
    exact le_trans (mul_le_mul_of_nonneg_right ih hx) (mul_le_mul_of_nonneg_left hxy (pow_nonneg hy k))

theorem pow_lt_pow_left {x y : R} (hx : le (ofNat 0) x) (hxy : lt x y) {k : Nat} (hk : 1 ≤ k) :
    lt (pow x k) (pow y k) := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => unfold pow; unfold pow; rw [one_mul, one_mul]; exact hxy
    | succ k ih =>
      have h1 := ih (Nat.succ_le_succ (Nat.zero_le _))
      have hy : lt (ofNat 0) y := lt_of_le_of_lt hx hxy
      unfold pow
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt hxy) (pow_nonneg hx (k + 1)))
        (mul_lt_mul_of_pos_right h1 hy)

theorem pow_inj_nonneg {x y : R} (hx : le (ofNat 0) x) (hy : le (ofNat 0) y)
    {k : Nat} (hk : 1 ≤ k) (h : pow x k = pow y k) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · exact absurd h (fun he => lt_irrefl _ (he ▸ pow_lt_pow_left hx hlt hk))
  · exact heq
  · exact absurd h (fun he => lt_irrefl _ (he.symm ▸ pow_lt_pow_left hy hgt hk))

theorem ofRat_lt {p q : Q} : lt (ofRat p) (ofRat q) ↔ Q.lt p q := by
  constructor
  · intro ⟨k, N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    dsimp [constSeq] at h1
    intro hqp
    have hsub : Q.le (Q.sub q p) (Q.ofNat 0) := by
      have := Q.add_le_add_right hqp (Q.neg p)
      rwa [Q.add_neg] at this
    have hm := Q.mul_le_mul_of_nonneg_right hsub (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
    rw [Q.zero_mul] at hm
    exact Q.ofNat_lt.mpr (by decide : 0 < 1) (Q.le_trans h1 hm)
  · intro hpq
    -- Q.lt p q => q - p > 0, so by Q.archimedean on 1/(q-p) or directly on QRaw:
    refine Quotient.inductionOn₂ p q (fun a b hpq => ?_) hpq
    rw [Q.lt_mk] at hpq
    have hd : 0 < a.den * b.den := Nat.mul_pos a.den_pos b.den_pos
    refine ⟨a.den * b.den - 1, 0, fun _ _ => ?_⟩
    dsimp [constSeq]
    have hsub_eq : Q.sub (Quotient.mk qSetoid b) (Quotient.mk qSetoid a) =
        Q.mk (b.num * (a.den : Int) - a.num * (b.den : Int)) (a.den * b.den) hd := by
      apply Q.sound; unfold qEquiv Q.addRaw Q.negRaw; dsimp only; simp only [Int.natCast_mul]
      rw [Int.neg_mul]; have : b.num * (a.den : Int) + -(a.num * (b.den : Int)) = b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
      rw [this]; ac_rfl
    rw [hsub_eq]
    have hk : a.den * b.den - 1 + 1 = a.den * b.den := Nat.sub_add_cancel hd
    rw [hk]
    change Q.le (Quotient.mk qSetoid ⟨1, 1, by decide⟩)
      (Quotient.mk qSetoid (Q.mulRaw ⟨b.num * (a.den : Int) - a.num * (b.den : Int), a.den * b.den, hd⟩
        ⟨(a.den * b.den : Int), 1, by decide⟩))
    rw [Q.le_mk]; unfold Q.mulRaw; dsimp only
    simp only [Int.natCast_mul]
    have h1 : (1 : Int) ≤ b.num * (a.den : Int) - a.num * (b.den : Int) := by omega
    have hm := Int.mul_le_mul_of_nonneg_right h1 (by omega : (0 : Int) ≤ (a.den : Int) * (b.den : Int))
    omega

theorem ofRat_le {p q : Q} : le (ofRat p) (ofRat q) ↔ Q.le p q := by
  unfold le; rw [ofRat_lt]
  constructor
  · intro h
    by_cases hpq : Q.le p q
    · exact hpq
    · exact absurd hpq h
  · intro hpq hqp; exact hqp hpq

theorem ofRat_inj {p q : Q} (h : ofRat p = ofRat q) : p = q :=
  Q.le_antisymm (ofRat_le.mp (h ▸ le_refl _)) (ofRat_le.mp (h ▸ le_refl _))

/-- Archimedean property & floor function on `R`. -/
theorem archimedean (x : R) : ∃ k : Int, le (ofInt k) x ∧ lt x (ofInt (k + 1)) := by
  refine Quotient.inductionOn x fun f => ?_
  obtain ⟨B, _, hB⟩ := cauchy_bounded f
  -- -B ≤ x ≤ B; find the largest integer k in [-B, B] with ofInt k ≤ x!
  have hlow : le (ofInt (-(B : Int) - 1)) (Quotient.mk cSetoid f) := by
    intro ⟨k, N, hN⟩
    have h1 := hN N (Nat.le_refl N)
    dsimp [constSeq] at h1
    have hfB : Q.le (Q.neg (Q.ofNat B)) (f.seq N) := by
      have := Q.neg_le_neg (Q.le_trans (Q.neg_le_abs (f.seq N)) (hB N))
      rwa [Q.neg_neg] at this
    have hlt0 : Q.lt (Q.sub (Q.ofInt (-(B : Int) - 1)) (f.seq N)) (Q.ofNat 0) := by
      have hsub : Q.le (Q.sub (Q.ofInt (-(B : Int) - 1)) (f.seq N))
          (Q.sub (Q.ofInt (-(B : Int) - 1)) (Q.neg (Q.ofNat B))) :=
        Q.add_le_add_left (Q.neg_le_neg hfB) _
      have heval : Q.sub (Q.ofInt (-(B : Int) - 1)) (Q.neg (Q.ofNat B)) = Q.ofInt (-1) := by
        unfold Q.sub Q.ofNat
        rw [Q.neg_neg, Q.ofInt_add]
        have : (-(B : Int) - 1) + (B : Int) = -1 := by omega
        rw [this]
      rw [heval] at hsub
      exact Q.lt_of_le_of_lt hsub (Q.ofInt_lt.mpr (by decide : (-1 : Int) < 0))
    have hm := Q.mul_lt_mul_of_pos_right hlt0 (Q.ofNat_lt.mpr (Nat.succ_pos k))
    rw [Q.zero_mul] at hm
    exact Q.lt_trans hm (Q.ofNat_lt.mpr (by decide : 0 < 1)) h1
  have hhigh : lt (Quotient.mk cSetoid f) (ofInt ((B : Int) + 1)) := by
    refine ⟨0, 0, fun n _ => ?_⟩
    dsimp [constSeq]; rw [Q.mul_one]
    have hfB : Q.le (f.seq n) (Q.ofNat B) := Q.le_trans (Q.le_abs (f.seq n)) (hB n)
    have h1 := Q.add_le_add_left (Q.neg_le_neg hfB) (Q.ofInt ((B : Int) + 1))
    have heval : Q.add (Q.ofInt ((B : Int) + 1)) (Q.neg (Q.ofNat B)) = Q.ofNat 1 := by
      unfold Q.ofNat; rw [Q.ofInt_neg, Q.ofInt_add]
      have : ((B : Int) + 1) + -(B : Int) = ((1 : Nat) : Int) := by omega
      rw [this]
    rwa [heval] at h1
  -- Induct on d = 2*B + 2 steps from -(B+1) to (B+1)
  have hsearch : ∀ (d : Nat) (a : Int),
      le (ofInt a) (Quotient.mk cSetoid f) →
      lt (Quotient.mk cSetoid f) (ofInt (a + (d : Int))) →
      ∃ k : Int, le (ofInt k) (Quotient.mk cSetoid f) ∧ lt (Quotient.mk cSetoid f) (ofInt (k + 1)) := by
    intro d
    induction d with
    | zero =>
      intro a h1 h2
      have h0 : a + ((0 : Nat) : Int) = a := by omega
      rw [h0] at h2
      exact absurd h2 h1
    | succ d ih =>
      intro a h1 h2
      by_cases hmid : lt (Quotient.mk cSetoid f) (ofInt (a + 1))
      · exact ⟨a, h1, hmid⟩
      · have hge : le (ofInt (a + 1)) (Quotient.mk cSetoid f) := hmid
        have h2' : lt (Quotient.mk cSetoid f) (ofInt ((a + 1) + (d : Int))) := by
          have : (a + 1) + (d : Int) = a + ((d + 1 : Nat) : Int) := by omega
          rwa [this]
        exact ih (a + 1) hge h2'
  have heq : (-(B : Int) - 1) + ((2 * B + 2 : Nat) : Int) = (B : Int) + 1 := by omega
  exact hsearch (2 * B + 2) (-(B : Int) - 1) hlow (heq ▸ hhigh)

noncomputable def floor (x : R) : Int := Classical.choose (archimedean x)

theorem floor_spec (x : R) : le (ofInt (floor x)) x ∧ lt x (ofInt (floor x + 1)) :=
  Classical.choose_spec (archimedean x)

theorem floor_unique {x : R} {k : Int} (h1 : le (ofInt k) x) (h2 : lt x (ofInt (k + 1))) :
    floor x = k := by
  have ⟨hf1, hf2⟩ := floor_spec x
  have hlt1 : lt (ofInt (floor x)) (ofInt (k + 1)) := lt_of_le_of_lt hf1 h2
  have hlt2 : lt (ofInt k) (ofInt (floor x + 1)) := lt_of_le_of_lt h1 hf2
  have hi1 : floor x < k + 1 := Q.ofInt_lt.mp (ofRat_lt.mp hlt1)
  have hi2 : k < floor x + 1 := Q.ofInt_lt.mp (ofRat_lt.mp hlt2)
  omega

/-- Exact rational bisection for positive `k`-th roots of positive rationals `q > 0`. -/
def bisectStep (q : Q) (k : Nat) (ab : Q × Q) : Q × Q :=
  let mid := Q.half (Q.add ab.1 ab.2)
  if Q.le (Q.pow mid k) q then (mid, ab.2) else (ab.1, mid)

def bisectIter (q : Q) (k : Nat) : Nat → Q × Q
  | 0 => (Q.ofNat 0, Q.add q (Q.ofNat 1))
  | n + 1 => bisectStep q k (bisectIter q k n)

theorem bisect_inv (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) :
    ∀ n,
      Q.le (Q.ofNat 0) (bisectIter q k n).1 ∧
      Q.le (bisectIter q k n).1 (bisectIter q k n).2 ∧
      Q.le (Q.pow (bisectIter q k n).1 k) q ∧
      Q.lt q (Q.pow (bisectIter q k n).2 k) ∧
      Q.mul (Q.sub (bisectIter q k n).2 (bisectIter q k n).1) (Q.ofNat (2 ^ n)) = Q.add q (Q.ofNat 1) := by
  intro n
  induction n with
  | zero =>
    dsimp [bisectIter]
    refine ⟨Q.le_refl _, Q.le_of_lt (Q.lt_trans hq (by
      have := Q.add_lt_add_left (Q.ofNat_lt.mpr (by decide : 0 < 1)) q
      rwa [Q.add_zero] at this)), ?_, ?_, ?_⟩
    · cases k with
      | zero => omega
      | succ k' => unfold Q.pow; rw [Q.mul_zero]; exact Q.le_of_lt hq
    · -- q < (q + 1)^k for q > 0, k ≥ 1
      have hq1 : Q.lt q (Q.add q (Q.ofNat 1)) := by
        have := Q.add_lt_add_left (Q.ofNat_lt.mpr (by decide : 0 < 1)) q
        rwa [Q.add_zero] at this
      have hge1 : Q.le (Q.ofNat 1) (Q.add q (Q.ofNat 1)) := by
        have := Q.add_le_add_right (Q.le_of_lt hq) (Q.ofNat 1)
        rwa [Q.zero_add] at this
      have hpow_ge : ∀ m, 1 ≤ m → Q.le (Q.add q (Q.ofNat 1)) (Q.pow (Q.add q (Q.ofNat 1)) m) := by
        intro m hm
        cases m with
        | zero => omega
        | succ m =>
          induction m with
          | zero => unfold Q.pow; unfold Q.pow; rw [Q.one_mul]; exact Q.le_refl _
          | succ m ihm =>
            have hp := ihm (Nat.succ_le_succ (Nat.zero_le _))
            unfold Q.pow
            have h1 := Q.mul_le_mul_of_nonneg_left hge1 (Q.le_trans (Q.ofNat_le.mpr (Nat.zero_le 1)) (Q.le_trans hge1 hp))
            rw [Q.mul_one] at h1
            exact Q.le_trans hp h1
      exact Q.lt_of_lt_of_le hq1 (hpow_ge k hk)
    · rw [Q.mul_one]
      unfold Q.sub
      have : Q.neg (Q.ofNat 0) = Q.ofNat 0 := by apply Q.sound; unfold qEquiv Q.negRaw; rfl
      rw [this, Q.add_zero]
  | succ n ih =>
    obtain ⟨h0, hab, ha_pow, hb_pow, hwidth⟩ := ih
    dsimp [bisectIter, bisectStep]
    let a := (bisectIter q k n).1
    let b := (bisectIter q k n).2
    let mid := Q.half (Q.add a b)
    have ha_mid : Q.le a mid := by
      have h1 := Q.add_le_add_left hab a
      have h2 := Q.half_le_half h1
      rw [Q.half_add a a, Q.half_add_half a] at h2
      exact h2
    have hmid_b : Q.le mid b := by
      have h1 := Q.add_le_add_right hab b
      have h2 := Q.half_le_half h1
      rw [Q.half_add b b, Q.half_add_half b] at h2
      exact h2
    have hdiff_l : Q.sub b mid = Q.half (Q.sub b a) := by
      have h1 : Q.add (Q.half (Q.sub b a)) mid = b := by
        show Q.add (Q.half (Q.sub b a)) (Q.half (Q.add a b)) = b
        rw [← Q.half_add]
        have : Q.add (Q.sub b a) (Q.add a b) = Q.add b b := by
          unfold Q.sub; rw [Q.add_assoc, ← Q.add_assoc (Q.neg a), Q.add_comm (Q.neg a) a, Q.add_neg, Q.zero_add]
        rw [this, Q.half_add, Q.half_add_half]
      conv => lhs; rw [← h1]
      exact Q.add_sub_cancel (Q.half (Q.sub b a)) mid
    have hdiff_r : Q.sub mid a = Q.half (Q.sub b a) := by
      have h1 : Q.add (Q.half (Q.sub b a)) a = mid := by
        show Q.add (Q.half (Q.sub b a)) a = Q.half (Q.add a b)
        have ha2 : a = Q.half (Q.add a a) := by rw [Q.half_add, Q.half_add_half]
        conv => lhs; arg 2; rw [ha2]
        rw [← Q.half_add]
        have : Q.add (Q.sub b a) (Q.add a a) = Q.add a b := by
          rw [← Q.add_assoc, Q.sub_add_cancel, Q.add_comm]
        rw [this]
      conv => lhs; rw [← h1]
      exact Q.add_sub_cancel (Q.half (Q.sub b a)) a
    have hmul_half : Q.mul (Q.half (Q.sub b a)) (Q.ofNat (2 ^ (n + 1))) = Q.add q (Q.ofNat 1) := by
      rw [Nat.pow_succ, ← Q.ofNat_mul, Q.mul_comm (Q.ofNat (2 ^ n)) (Q.ofNat 2),
        ← Q.mul_assoc, Q.half_mul_two]
      exact hwidth
    split
    · rename_i hle
      exact ⟨Q.le_trans h0 ha_mid, hmid_b, hle, hb_pow, hdiff_l ▸ hmul_half⟩
    · rename_i hgt
      exact ⟨h0, ha_mid, ha_pow, hgt, hdiff_r ▸ hmul_half⟩

theorem bisect_mono (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) :
    ∀ n m, n ≤ m →
      Q.le (bisectIter q k n).1 (bisectIter q k m).1 ∧
      Q.le (bisectIter q k m).2 (bisectIter q k n).2 := by
  intro n m hnm
  induction hnm with
  | refl => exact ⟨Q.le_refl _, Q.le_refl _⟩
  | step _ ih =>
    rename_i m' _
    obtain ⟨_, hab, _, _, _⟩ := bisect_inv q hq k hk m'
    dsimp [bisectIter, bisectStep]
    have ha_mid : Q.le (bisectIter q k m').1 (Q.half (Q.add (bisectIter q k m').1 (bisectIter q k m').2)) := by
      have h := Q.half_le_half (Q.add_le_add_left hab (bisectIter q k m').1)
      rw [Q.half_add (bisectIter q k m').1 (bisectIter q k m').1, Q.half_add_half] at h
      exact h
    have hmid_b : Q.le (Q.half (Q.add (bisectIter q k m').1 (bisectIter q k m').2)) (bisectIter q k m').2 := by
      have h := Q.half_le_half (Q.add_le_add_right hab (bisectIter q k m').2)
      rw [Q.half_add (bisectIter q k m').2 (bisectIter q k m').2, Q.half_add_half] at h
      exact h
    split
    · exact ⟨Q.le_trans ih.1 ha_mid, ih.2⟩
    · exact ⟨ih.1, Q.le_trans hmid_b ih.2⟩

theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

def bisectSeqL (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) : CauchySeq where
  seq := fun n => (bisectIter q k n).1
  isCauchy := fun j => by
    obtain ⟨B, hB⟩ := Q.archimedean (Q.add q (Q.ofNat 1))
    let N := B * (j + 1) + 1
    refine ⟨N, fun m n hm hn => ?_⟩
    have hstep : ∀ p r, N ≤ p → p ≤ r →
        Q.lt (Q.mul (Q.abs (Q.sub (bisectIter q k r).1 (bisectIter q k p).1)) (Q.ofNat (j + 1))) (Q.ofNat 1) := by
      intro p r hp hpr
      have ⟨hmonoL, _⟩ := bisect_mono q hq k hk p r hpr
      have ⟨_, hlr, _, _, _⟩ := bisect_inv q hq k hk r
      have ⟨_, _, _, _, hwp⟩ := bisect_inv q hq k hk p
      have ⟨_, hmonoR⟩ := bisect_mono q hq k hk p r hpr
      have hnn : Q.le (Q.ofNat 0) (Q.sub (bisectIter q k r).1 (bisectIter q k p).1) := by
        have := Q.add_le_add_right hmonoL (Q.neg (bisectIter q k p).1)
        rwa [Q.add_neg] at this
      rw [Q.abs_of_nonneg hnn]
      have hle_diff : Q.le (Q.sub (bisectIter q k r).1 (bisectIter q k p).1)
          (Q.sub (bisectIter q k p).2 (bisectIter q k p).1) :=
        Q.add_le_add_right (Q.le_trans hlr hmonoR) _
      -- Multiply by 2^p: diff * (j+1) * 2^p ≤ (q+1) * (j+1) < B*(j+1) < N ≤ p < 2^p!
      have hm1 := Q.mul_le_mul_of_nonneg_right
        (Q.mul_le_mul_of_nonneg_right hle_diff (Q.ofNat_le.mpr (Nat.zero_le (j + 1))))
        (Q.ofNat_le.mpr (Nat.zero_le (2 ^ p)))
      have heq1 : Q.mul (Q.mul (Q.sub (bisectIter q k p).2 (bisectIter q k p).1) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ p)) =
          Q.mul (Q.add q (Q.ofNat 1)) (Q.ofNat (j + 1)) := by
        rw [Q.mul_assoc, Q.mul_comm (Q.ofNat (j + 1)), ← Q.mul_assoc, hwp]
      rw [heq1] at hm1
      have hlt2 : Q.lt (Q.mul (Q.add q (Q.ofNat 1)) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ p)) := by
        have h1 := Q.mul_lt_mul_of_pos_right hB (Q.ofNat_lt.mpr (Nat.succ_pos j))
        rw [Q.ofNat_mul] at h1
        have h2 : B * (j + 1) < 2 ^ p := Nat.lt_of_le_of_lt (by omega : B * (j + 1) ≤ p) (nat_lt_two_pow p)
        exact Q.lt_trans h1 (Q.ofNat_lt.mpr h2)
      have hcomb := Q.lt_of_le_of_lt hm1 hlt2
      intro hge1
      have hm2 := Q.mul_le_mul_of_nonneg_right hge1 (Q.ofNat_le.mpr (Nat.zero_le (2 ^ p)))
      rw [Q.one_mul] at hm2
      exact hcomb hm2
    by_cases hmn : m ≤ n
    · rw [Q.abs_sub_comm]; exact hstep m n hm hmn
    · exact hstep n m hn (by omega)

def bisectSeqR (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) : CauchySeq where
  seq := fun n => (bisectIter q k n).2
  isCauchy := fun j => by
    -- Since b_n - a_n → 0 and a_n is Cauchy, b_n is Cauchy; even simpler, prove directly by same width bound!
    obtain ⟨B, hB⟩ := Q.archimedean (Q.add q (Q.ofNat 1))
    let N := B * (j + 1) + 1
    refine ⟨N, fun m n hm hn => ?_⟩
    have hstep : ∀ p r, N ≤ p → p ≤ r →
        Q.lt (Q.mul (Q.abs (Q.sub (bisectIter q k p).2 (bisectIter q k r).2)) (Q.ofNat (j + 1))) (Q.ofNat 1) := by
      intro p r hp hpr
      have ⟨hmonoL, hmonoR⟩ := bisect_mono q hq k hk p r hpr
      have ⟨_, hlr, _, _, _⟩ := bisect_inv q hq k hk r
      have ⟨_, _, _, _, hwp⟩ := bisect_inv q hq k hk p
      have hnn : Q.le (Q.ofNat 0) (Q.sub (bisectIter q k p).2 (bisectIter q k r).2) := by
        have := Q.add_le_add_right hmonoR (Q.neg (bisectIter q k r).2)
        rwa [Q.add_neg] at this
      rw [Q.abs_of_nonneg hnn]
      have hle_diff : Q.le (Q.sub (bisectIter q k p).2 (bisectIter q k r).2)
          (Q.sub (bisectIter q k p).2 (bisectIter q k p).1) :=
        Q.add_le_add_left (Q.neg_le_neg (Q.le_trans hmonoL hlr)) _
      have hm1 := Q.mul_le_mul_of_nonneg_right
        (Q.mul_le_mul_of_nonneg_right hle_diff (Q.ofNat_le.mpr (Nat.zero_le (j + 1))))
        (Q.ofNat_le.mpr (Nat.zero_le (2 ^ p)))
      have heq1 : Q.mul (Q.mul (Q.sub (bisectIter q k p).2 (bisectIter q k p).1) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ p)) =
          Q.mul (Q.add q (Q.ofNat 1)) (Q.ofNat (j + 1)) := by
        rw [Q.mul_assoc, Q.mul_comm (Q.ofNat (j + 1)), ← Q.mul_assoc, hwp]
      rw [heq1] at hm1
      have hlt2 : Q.lt (Q.mul (Q.add q (Q.ofNat 1)) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ p)) := by
        have h1 := Q.mul_lt_mul_of_pos_right hB (Q.ofNat_lt.mpr (Nat.succ_pos j))
        rw [Q.ofNat_mul] at h1
        have h2 : B * (j + 1) < 2 ^ p := Nat.lt_of_le_of_lt (by omega : B * (j + 1) ≤ p) (nat_lt_two_pow p)
        exact Q.lt_trans h1 (Q.ofNat_lt.mpr h2)
      have hcomb := Q.lt_of_le_of_lt hm1 hlt2
      intro hge1
      have hm2 := Q.mul_le_mul_of_nonneg_right hge1 (Q.ofNat_le.mpr (Nat.zero_le (2 ^ p)))
      rw [Q.one_mul] at hm2
      exact hcomb hm2
    by_cases hmn : m ≤ n
    · exact hstep m n hm hmn
    · rw [Q.abs_sub_comm]; exact hstep n m hn (by omega)

def rootPos (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) : R :=
  Quotient.mk cSetoid (bisectSeqL q hq k hk)

theorem bisect_L_eq_R (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) :
    (Quotient.mk cSetoid (bisectSeqL q hq k hk) : R) = Quotient.mk cSetoid (bisectSeqR q hq k hk) := by
  apply sound; intro j
  obtain ⟨B, hB⟩ := Q.archimedean (Q.add q (Q.ofNat 1))
  let N := B * (j + 1) + 1
  refine ⟨N, fun n hn => ?_⟩
  dsimp [bisectSeqL, bisectSeqR]
  have ⟨_, hab, _, _, hwn⟩ := bisect_inv q hq k hk n
  have hnn : Q.le (Q.ofNat 0) (Q.sub (bisectIter q k n).2 (bisectIter q k n).1) := by
    have := Q.add_le_add_right hab (Q.neg (bisectIter q k n).1)
    rwa [Q.add_neg] at this
  rw [Q.abs_sub_comm, Q.abs_of_nonneg hnn]
  have h1 : Q.lt (Q.mul (Q.mul (Q.sub (bisectIter q k n).2 (bisectIter q k n).1) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ n)))
      (Q.ofNat (2 ^ n)) := by
    have heq : Q.mul (Q.mul (Q.sub (bisectIter q k n).2 (bisectIter q k n).1) (Q.ofNat (j + 1))) (Q.ofNat (2 ^ n)) =
        Q.mul (Q.add q (Q.ofNat 1)) (Q.ofNat (j + 1)) := by
      rw [Q.mul_assoc, Q.mul_comm (Q.ofNat (j + 1)), ← Q.mul_assoc, hwn]
    rw [heq]
    have hlt := Q.mul_lt_mul_of_pos_right hB (Q.ofNat_lt.mpr (Nat.succ_pos j))
    rw [Q.ofNat_mul] at hlt
    exact Q.lt_trans hlt (Q.ofNat_lt.mpr (Nat.lt_of_le_of_lt (by omega : B * (j + 1) ≤ n) (nat_lt_two_pow n)))
  intro hge1
  have hm := Q.mul_le_mul_of_nonneg_right hge1 (Q.ofNat_le.mpr (Nat.zero_le (2 ^ n)))
  rw [Q.one_mul] at hm
  exact h1 hm

theorem pow_seq_eq (f : CauchySeq) (k : Nat) :
    ∃ g : CauchySeq, (∀ n, g.seq n = Q.pow (f.seq n) k) ∧
      pow (Quotient.mk cSetoid f) k = Quotient.mk cSetoid g := by
  induction k with
  | zero => exact ⟨constSeq (Q.ofNat 1), fun _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨g, hg_seq, hg_eq⟩ := ih
    refine ⟨mulSeq g f, fun n => ?_, ?_⟩
    · dsimp [mulSeq, Q.pow]; rw [hg_seq n]
    · unfold pow; rw [hg_eq]; rfl

theorem le_of_pointwise {f g : CauchySeq} (h : ∀ n, Q.le (f.seq n) (g.seq n)) :
    le (Quotient.mk cSetoid f) (Quotient.mk cSetoid g) := by
  intro ⟨k, N, hN⟩
  have h1 := hN N (Nat.le_refl N)
  have hsub : Q.le (Q.sub (f.seq N) (g.seq N)) (Q.ofNat 0) := by
    have := Q.add_le_add_right (h N) (Q.neg (g.seq N))
    rwa [Q.add_neg] at this
  have hm := Q.mul_le_mul_of_nonneg_right hsub (Q.ofNat_le.mpr (Nat.zero_le (k + 1)))
  rw [Q.zero_mul] at hm
  exact Q.ofNat_lt.mpr (by decide : 0 < 1) (Q.le_trans h1 hm)

theorem rootPos_pow (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) :
    pow (rootPos q hq k hk) k = ofRat q := by
  apply le_antisymm
  · obtain ⟨gL, hgL_seq, hgL_eq⟩ := pow_seq_eq (bisectSeqL q hq k hk) k
    unfold rootPos
    rw [hgL_eq]
    apply le_of_pointwise
    intro n; rw [hgL_seq n]; dsimp [bisectSeqL, constSeq]; exact (bisect_inv q hq k hk n).2.2.1
  · obtain ⟨gR, hgR_seq, hgR_eq⟩ := pow_seq_eq (bisectSeqR q hq k hk) k
    unfold rootPos
    rw [bisect_L_eq_R q hq k hk, hgR_eq]
    apply le_of_pointwise
    intro n; rw [hgR_seq n]; dsimp [bisectSeqR, constSeq]; exact Q.le_of_lt (bisect_inv q hq k hk n).2.2.2.1

theorem rootPos_pos (q : Q) (hq : Q.lt (Q.ofNat 0) q) (k : Nat) (hk : 1 ≤ k) :
    lt (ofNat 0) (rootPos q hq k hk) := by
  have hnn : le (ofNat 0) (rootPos q hq k hk) := by
    unfold rootPos
    exact le_of_pointwise fun n => by dsimp [bisectSeqL, constSeq]; exact (bisect_inv q hq k hk n).1
  rcases lt_trichotomy (ofNat 0) (rootPos q hq k hk) with hpos | heq | hneg
  · exact hpos
  · exfalso
    have hp := rootPos_pow q hq k hk
    rw [← heq] at hp
    cases k with
    | zero => omega
    | succ k' =>
      unfold pow at hp; rw [mul_zero] at hp
      have : Q.ofNat 0 = q := ofRat_inj hp
      exact Q.lt_irrefl q (this ▸ hq)
  · exact absurd hneg hnn

end R
end SmarandacheP34


/-! ## Section 3: Complete Resolution of Smarandache's Unsolved Problem 34 (Case 12 & Case 5) -/

namespace SmarandacheP34

/-- Exact definition of `x ^ (m / n) = y` in `R` for a reduced rational exponent `m / n` (`n ≥ 2, m ≠ 0`). -/
def HasRatPow (x : R) (m : Int) (n : Nat) (y : R) : Prop :=
  (R.lt (R.ofNat 0) x ∧
    ((0 < m ∧ R.lt (R.ofNat 0) y ∧ R.pow x m.natAbs = R.pow y n) ∨
     (m < 0 ∧ R.lt (R.ofNat 0) y ∧ R.mul (R.pow x m.natAbs) (R.pow y n) = R.ofNat 1))) ∨
  (x = R.ofNat 0 ∧ 0 < m ∧ y = R.ofNat 0) ∨
  (R.lt x (R.ofNat 0) ∧ n % 2 = 1 ∧
    ((0 < m ∧ m.natAbs % 2 = 0 ∧ R.lt (R.ofNat 0) y ∧ R.pow (R.neg x) m.natAbs = R.pow y n) ∨
     (0 < m ∧ m.natAbs % 2 = 1 ∧ R.lt y (R.ofNat 0) ∧ R.pow (R.neg x) m.natAbs = R.pow (R.neg y) n) ∨
     (m < 0 ∧ m.natAbs % 2 = 0 ∧ R.lt (R.ofNat 0) y ∧ R.mul (R.pow (R.neg x) m.natAbs) (R.pow y n) = R.ofNat 1) ∨
     (m < 0 ∧ m.natAbs % 2 = 1 ∧ R.lt y (R.ofNat 0) ∧ R.mul (R.pow (R.neg x) m.natAbs) (R.pow (R.neg y) n) = R.ofNat 1)))

/-- `x ∈ R` is a real solution of Smarandache's Problem 34 equation `x^(m/n) - ⌊x⌋ = m/n`. -/
def IsSol (m : Int) (n : Nat) (hn : 0 < n) (x : R) : Prop :=
  HasRatPow x m n (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk m n hn)))

/-! ### Helper lemmas for `Q.mk` and `R` arithmetic -/

theorem q_mk_pos {a : Nat} {b : Nat} (ha : 0 < a) (hb : 0 < b) :
    Q.lt (Q.ofNat 0) (Q.mk (a : Int) b hb) := by
  unfold Q.ofNat Q.ofInt Q.mk
  rw [Q.lt_mk]; dsimp only; omega

theorem q_mk_pow (a : Nat) (b : Nat) (hb : 0 < b) (k : Nat) :
    Q.pow (Q.mk (a : Int) b hb) k = Q.mk ((a ^ k : Nat) : Int) (b ^ k) (nat_pow_pos hb k) := by
  induction k with
  | zero =>
    apply Q.sound; unfold qEquiv; dsimp only; simp
  | succ k ih =>
    unfold Q.pow; rw [ih]
    apply Q.sound; unfold qEquiv Q.mulRaw; dsimp only
    simp only [Nat.pow_succ, Int.natCast_mul]

theorem q_mk_add_int (z : Int) (m : Int) (n : Nat) (hn : 0 < n) :
    Q.add (Q.ofInt z) (Q.mk m n hn) = Q.mk (z * (n : Int) + m) n hn := by
  apply Q.sound; unfold qEquiv Q.addRaw; dsimp only; simp only [Int.natCast_mul]
  change (z * (n : Int) + m * 1) * (n : Int) = (z * (n : Int) + m) * (1 * (n : Int))
  rw [Int.mul_one, Int.one_mul]

theorem q_mk_le_mk {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    Q.le (Q.mk (a : Int) b hb) (Q.mk (c : Int) d hd) ↔ a * d ≤ c * b := by
  unfold Q.mk; rw [Q.le_mk]; dsimp only
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_le]

theorem q_mk_lt_mk {a b c d : Nat} (hb : 0 < b) (hd : 0 < d) :
    Q.lt (Q.mk (a : Int) b hb) (Q.mk (c : Int) d hd) ↔ a * d < c * b := by
  unfold Q.mk; rw [Q.lt_mk]; dsimp only
  rw [← Int.natCast_mul, ← Int.natCast_mul, Int.ofNat_lt]

theorem q_mk_mul_inv (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    Q.mul (Q.mk (a : Int) b hb) (Q.mk (b : Int) a ha) = Q.ofNat 1 := by
  apply Q.sound; unfold qEquiv Q.mulRaw; dsimp only; simp only [Int.natCast_mul]; ac_rfl

theorem r_ofNat_pow (a k : Nat) : R.pow (R.ofNat a) k = R.ofNat (a ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    unfold R.pow; rw [ih]
    unfold R.ofNat; rw [R.ofRat_mul, Q.ofNat_mul, Nat.pow_succ]

theorem r_ofNat_eq_ofRat_mk (a : Nat) : R.ofNat a = R.ofRat (Q.mk (a : Int) 1 (by decide)) := rfl

theorem r_neg_ofNat (j : Nat) : R.neg (R.ofNat j) = R.ofInt (-(j : Int)) := by
  unfold R.ofNat R.ofInt Q.ofNat; rw [R.ofRat_neg, Q.ofInt_neg]

theorem r_neg_lt_zero_iff {x : R} : R.lt (R.neg x) (R.ofNat 0) ↔ R.lt (R.ofNat 0) x := by
  have h0 : R.neg (R.ofNat 0) = R.ofNat 0 := by
    unfold R.ofNat; rw [R.ofRat_neg]; congr 1
  constructor
  · intro h
    have := R.neg_lt_neg h
    rwa [R.neg_neg, h0] at this
  · intro h
    have := R.neg_lt_neg h
    rwa [h0] at this

theorem r_zero_lt_neg_iff {x : R} : R.lt (R.ofNat 0) (R.neg x) ↔ R.lt x (R.ofNat 0) := by
  have h := r_neg_lt_zero_iff (x := R.neg x)
  rw [R.neg_neg] at h
  exact h.symm

theorem r_mul_cancel_pos {a b c : R} (hc : R.lt (R.ofNat 0) c) (h : R.mul a c = R.mul b c) : a = b := by
  rcases R.lt_trichotomy a b with hlt | heq | hgt
  · exact absurd h (fun he => R.lt_irrefl _ (he ▸ R.mul_lt_mul_of_pos_right hlt hc))
  · exact heq
  · exact absurd h (fun he => R.lt_irrefl _ (he.symm ▸ R.mul_lt_mul_of_pos_right hgt hc))

/-- Helper: positive `m`-th root of `(a / b)^n` for `a, b, m, n ≥ 1`. -/
def ratRoot (a b : Nat) (ha : 0 < a) (hb : 0 < b) (n m : Nat) (hm : 1 ≤ m) : R :=
  R.rootPos (Q.mk ((a ^ n : Nat) : Int) (b ^ n) (nat_pow_pos hb n))
    (q_mk_pos (nat_pow_pos ha n) (nat_pow_pos hb n)) m hm

theorem ratRoot_pos (a b : Nat) (ha : 0 < a) (hb : 0 < b) (n m : Nat) (hm : 1 ≤ m) :
    R.lt (R.ofNat 0) (ratRoot a b ha hb n m hm) :=
  R.rootPos_pos _ _ m hm

theorem ratRoot_pow (a b : Nat) (ha : 0 < a) (hb : 0 < b) (n m : Nat) (hm : 1 ≤ m) :
    R.pow (ratRoot a b ha hb n m hm) m = R.pow (R.ofRat (Q.mk (a : Int) b hb)) n := by
  unfold ratRoot
  rw [R.rootPos_pow, R.ofRat_pow, q_mk_pow]

theorem ratRoot_ge_nat_iff {a b n m k : Nat} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    R.le (R.ofNat k) (ratRoot a b ha hb n m hm) ↔ k ^ m * b ^ n ≤ a ^ n := by
  have hr_nn : R.le (R.ofNat 0) (ratRoot a b ha hb n m hm) := R.le_of_lt (ratRoot_pos a b ha hb n m hm)
  have hk_nn : R.le (R.ofNat 0) (R.ofNat k) := R.ofRat_le.mpr (Q.ofNat_le.mpr (Nat.zero_le k))
  have hpow_iff : R.le (R.ofNat k) (ratRoot a b ha hb n m hm) ↔
      R.le (R.pow (R.ofNat k) m) (R.pow (ratRoot a b ha hb n m hm) m) := by
    constructor
    · intro h; exact R.pow_le_pow_left hk_nn h m
    · intro h hlt; exact h (R.pow_lt_pow_left hr_nn hlt hm)
  rw [hpow_iff, r_ofNat_pow, ratRoot_pow, R.ofRat_pow, q_mk_pow, r_ofNat_eq_ofRat_mk, R.ofRat_le, q_mk_le_mk]
  rw [Nat.mul_one]

theorem ratRoot_lt_nat_iff {a b n m k : Nat} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    R.lt (ratRoot a b ha hb n m hm) (R.ofNat k) ↔ a ^ n < k ^ m * b ^ n := by
  have hr_nn : R.le (R.ofNat 0) (ratRoot a b ha hb n m hm) := R.le_of_lt (ratRoot_pos a b ha hb n m hm)
  have hk_nn : R.le (R.ofNat 0) (R.ofNat k) := R.ofRat_le.mpr (Q.ofNat_le.mpr (Nat.zero_le k))
  have hpow_iff : R.lt (ratRoot a b ha hb n m hm) (R.ofNat k) ↔
      R.lt (R.pow (ratRoot a b ha hb n m hm) m) (R.pow (R.ofNat k) m) := by
    constructor
    · intro h; exact R.pow_lt_pow_left hr_nn h hm
    · intro h
      rcases R.lt_trichotomy (ratRoot a b ha hb n m hm) (R.ofNat k) with hlt | heq | hgt
      · exact hlt
      · exact absurd h (heq ▸ R.lt_irrefl _)
      · exact absurd (R.pow_lt_pow_left hk_nn hgt hm) (R.le_of_lt h)
  rw [hpow_iff, r_ofNat_pow, ratRoot_pow, R.ofRat_pow, q_mk_pow, r_ofNat_eq_ofRat_mk, R.ofRat_lt, q_mk_lt_mk]
  rw [Nat.mul_one]

theorem ratRoot_gt_nat_iff {a b n m k : Nat} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    R.lt (R.ofNat k) (ratRoot a b ha hb n m hm) ↔ k ^ m * b ^ n < a ^ n := by
  have hr_nn : R.le (R.ofNat 0) (ratRoot a b ha hb n m hm) := R.le_of_lt (ratRoot_pos a b ha hb n m hm)
  have hk_nn : R.le (R.ofNat 0) (R.ofNat k) := R.ofRat_le.mpr (Q.ofNat_le.mpr (Nat.zero_le k))
  have hpow_iff : R.lt (R.ofNat k) (ratRoot a b ha hb n m hm) ↔
      R.lt (R.pow (R.ofNat k) m) (R.pow (ratRoot a b ha hb n m hm) m) := by
    constructor
    · intro h; exact R.pow_lt_pow_left hk_nn h hm
    · intro h
      rcases R.lt_trichotomy (R.ofNat k) (ratRoot a b ha hb n m hm) with hlt | heq | hgt
      · exact hlt
      · exact absurd h (heq ▸ R.lt_irrefl _)
      · exact absurd (R.pow_lt_pow_left hr_nn hgt hm) (R.le_of_lt h)
  rw [hpow_iff, r_ofNat_pow, ratRoot_pow, R.ofRat_pow, q_mk_pow, r_ofNat_eq_ofRat_mk, R.ofRat_lt, q_mk_lt_mk]
  rw [Nat.mul_one]

theorem ratRoot_le_nat_iff {a b n m k : Nat} (ha : 0 < a) (hb : 0 < b) (hm : 1 ≤ m) :
    R.le (ratRoot a b ha hb n m hm) (R.ofNat k) ↔ a ^ n ≤ k ^ m * b ^ n := by
  unfold R.le; rw [ratRoot_gt_nat_iff ha hb hm]; omega

/-! ### Theorem 0: `x = 0` is NEVER a solution for any `m ≠ 0` -/

theorem zero_not_sol (m : Int) (_hm : m ≠ 0) (n : Nat) (hn : 0 < n) :
    ¬ IsSol m n hn (R.ofNat 0) := by
  unfold IsSol HasRatPow
  rintro (⟨hpos, _⟩ | ⟨_, _, heq⟩ | ⟨hneg, _⟩)
  · exact R.lt_irrefl _ hpos
  · have hf0 : R.floor (R.ofNat 0) = 0 :=
      R.floor_unique (R.le_refl _) (R.ofRat_lt.mpr (Q.ofNat_lt.mpr (by decide : 0 < 1)))
    rw [hf0] at heq
    have hzero : R.ofInt 0 = R.ofNat 0 := rfl
    rw [hzero, R.zero_add] at heq
    have hq : Q.mk m n hn = Q.ofNat 0 := R.ofRat_inj heq
    have hle1 : Q.le (Q.mk m n hn) (Q.ofNat 0) := hq ▸ Q.le_refl _
    have hle2 : Q.le (Q.ofNat 0) (Q.mk m n hn) := hq ▸ Q.le_refl _
    unfold Q.ofNat Q.ofInt Q.mk at hle1 hle2
    rw [Q.le_mk] at hle1 hle2; dsimp only at hle1 hle2
    omega
  · exact R.lt_irrefl _ hneg

/-! ### Bridge Theorems for Positive Solutions (`x > 0`) -/

/-- Positive `x > 0`, positive exponent `m > 0`: exact characterization via `k = ⌊x⌋`. -/
theorem bridge_pos_pos (m n : Nat) (hm : 1 ≤ m) (hn : 0 < n) (x : R) :
    (IsSol (m : Int) n hn x ∧ R.lt (R.ofNat 0) x) ↔
    ∃ k : Nat,
      k ^ m * n ^ n ≤ (k * n + m) ^ n ∧
      (k * n + m) ^ n < (k + 1) ^ m * n ^ n ∧
      x = ratRoot (k * n + m) n (by omega) hn n m hm := by
  constructor
  · rintro ⟨hsol, hxpos⟩
    have ⟨hf1, hf2⟩ := R.floor_spec x
    have hf_nn : 0 ≤ R.floor x := by
      have h1 : R.lt (R.ofInt 0) (R.ofInt (R.floor x + 1)) := R.lt_trans hxpos hf2
      have h2 : (0 : Int) < R.floor x + 1 := Q.ofInt_lt.mp (R.ofRat_lt.mp h1)
      omega
    let k : Nat := (R.floor x).toNat
    have hk_eq : (k : Int) = R.floor x := Int.toNat_of_nonneg hf_nn
    unfold IsSol HasRatPow at hsol
    have hpow : R.pow x (m : Int).natAbs = R.pow (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (m : Int) n hn))) n := by
      rcases hsol with ⟨_, ⟨_, _, hp⟩ | ⟨hmneg, _⟩⟩ | ⟨hx0, _⟩ | ⟨hxneg, _⟩
      · exact hp
      · omega
      · exact absurd hx0 (fun h => R.lt_irrefl _ (h ▸ hxpos))
      · exact absurd (R.lt_trans hxpos hxneg) (R.lt_irrefl _)
    rw [← hk_eq, R.ofInt, R.ofRat_add, q_mk_add_int] at hpow
    have hmabs : (m : Int).natAbs = m := Int.natAbs_natCast m
    rw [hmabs] at hpow
    have hkn : (k : Int) * (n : Int) + (m : Int) = ((k * n + m : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]
    rw [hkn] at hpow
    have hx_eq : x = ratRoot (k * n + m) n (by omega) hn n m hm := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hm
      rw [hpow, ratRoot_pow]
    have hlow : k ^ m * n ^ n ≤ (k * n + m) ^ n := by
      rw [← ratRoot_ge_nat_iff (by omega) hn hm, ← hx_eq]
      change R.le (R.ofInt (k : Int)) x
      rw [hk_eq]; exact hf1
    have hhigh : (k * n + m) ^ n < (k + 1) ^ m * n ^ n := by
      rw [← ratRoot_lt_nat_iff (by omega) hn hm, ← hx_eq]
      change R.lt x (R.ofInt ((k + 1 : Nat) : Int))
      have hk1 : ((k + 1 : Nat) : Int) = R.floor x + 1 := by omega
      rw [hk1]; exact hf2
    exact ⟨k, hlow, hhigh, hx_eq⟩
  · rintro ⟨k, hlow, hhigh, rfl⟩
    have hxpos : R.lt (R.ofNat 0) (ratRoot (k * n + m) n (by omega) hn n m hm) :=
      ratRoot_pos _ _ _ _ _ _ _
    refine ⟨?_, hxpos⟩
    have hf1 : R.le (R.ofInt (k : Int)) (ratRoot (k * n + m) n (by omega) hn n m hm) :=
      (ratRoot_ge_nat_iff (by omega) hn hm).mpr hlow
    have hf2 : R.lt (ratRoot (k * n + m) n (by omega) hn n m hm) (R.ofInt ((k : Int) + 1)) := by
      have : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by omega
      rw [this]; exact (ratRoot_lt_nat_iff (by omega) hn hm).mpr hhigh
    have hfl : R.floor (ratRoot (k * n + m) n (by omega) hn n m hm) = (k : Int) :=
      R.floor_unique hf1 hf2
    unfold IsSol HasRatPow
    left
    refine ⟨hxpos, Or.inl ?_⟩
    rw [hfl, R.ofInt, R.ofRat_add, q_mk_add_int]
    have hkn : (k : Int) * (n : Int) + (m : Int) = ((k * n + m : Nat) : Int) := by
      rw [Int.natCast_add, Int.natCast_mul]
    rw [hkn, Int.natAbs_natCast]
    exact ⟨by omega, R.ofRat_lt.mpr (q_mk_pos (by omega) hn), ratRoot_pow _ _ _ _ _ _ _⟩

/-! ### Main Theorem 1: Positive Solutions for `y = m/n > 2` (Unique Solution) -/

theorem sol_pos_gt_two (m n : Nat) (hn : 2 ≤ n) (hm : 2 * n < m) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt (R.ofNat 0) x) ↔
    x = ratRoot (n + m) n (by omega) (by omega) n m (by omega) := by
  rw [bridge_pos_pos m n (by omega) (by omega) x]
  constructor
  · rintro ⟨k, hlow, hhigh, hx⟩
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_pow, Nat.one_mul] at hhigh
      have hbad : n ^ n < m ^ n := nat_pow_lt_pow_left (by omega) (by omega)
      omega
    | succ k' =>
      cases k' with
      | zero =>
        simpa only [Nat.zero_add, Nat.one_mul] using hx
      | succ k'' =>
        have hbad := pos_gt_two_no_ge_two (k := k'' + 2) (by omega) (by omega) hm
        have heq : k'' + 1 + 1 = k'' + 2 := rfl
        rw [heq] at hlow
        omega
  · intro hx
    refine ⟨1, ?_, ?_, by simpa only [Nat.one_mul] using hx⟩
    · simp only [Nat.one_pow, Nat.one_mul]
      exact nat_pow_le_pow_left (by omega) n
    · simp only [Nat.one_mul]
      exact nm_pow_lt_two_pow (by omega) (by omega)

/-! ### Main Theorem 2: Positive Solutions for `1 < y = m/n < 2` (Finite Nonempty Initial Segment, Unbounded) -/

theorem sol_pos_between_one_and_two (m n : Nat) (hn : 2 ≤ n) (hm1 : n < m) (hm2 : m < 2 * n) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt (R.ofNat 0) x) ↔
    ∃ k : Nat, 1 ≤ k ∧ k ^ m * n ^ n ≤ (k * n + m) ^ n ∧
      x = ratRoot (k * n + m) n (by omega) (by omega) n m (by omega) := by
  rw [bridge_pos_pos m n (by omega) (by omega) x]
  constructor
  · rintro ⟨k, hlow, hhigh, hx⟩
    cases k with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, Nat.one_pow, Nat.one_mul] at hhigh
      have hbad : n ^ n < m ^ n := nat_pow_lt_pow_left hm1 (by omega)
      omega
    | succ k' =>
      exact ⟨k' + 1, Nat.succ_le_succ (Nat.zero_le _), hlow, hx⟩
  · rintro ⟨k, hk1, hlow, hx⟩
    exact ⟨k, hlow, pos_one_two_upper hk1 (by omega) hm1, hx⟩

/-- In `(1, 2)`, the valid floor values `k` form a finite nonempty initial segment `{1, ..., K}` with `1 ≤ K < 3^n`. -/
theorem sol_pos_between_one_and_two_initial_segment (m n : Nat) (hn : 2 ≤ n) (hm1 : n < m) (hm2 : m < 2 * n) :
    (1 ^ m * n ^ n ≤ (1 * n + m) ^ n) ∧
    (∀ k, 1 ≤ k → (k * n + m) ^ n < k ^ m * n ^ n → ((k + 1) * n + m) ^ n < (k + 1) ^ m * n ^ n) ∧
    (∀ k, 3 ^ n ≤ k → (k * n + m) ^ n < k ^ m * n ^ n) :=
  ⟨by simp only [Nat.one_pow, Nat.one_mul]; exact nat_pow_le_pow_left (by omega) n,
   fun k hk h => pos_one_two_mono hk (by omega) hm1 h,
   fun k hk => pos_one_two_bound (by omega) hm1 hm2 hk⟩

/-- Unboundedness in `(1, 2)`: for every `K ≥ 1`, taking `n = K^2 + 2`, `m = n + 1` (coprime, `1 < m/n < 2`),
    every `k ∈ {1, ..., K}` yields a distinct positive real solution with floor `k`. -/
theorem sol_pos_unbounded (K : Nat) :
    let n := K * K + 2
    let m := n + 1
    2 ≤ n ∧ n < m ∧ m < 2 * n ∧ Nat.gcd m n = 1 ∧
    ∀ k, 1 ≤ k → k ≤ K →
      ∃ x : R, R.lt (R.ofNat 0) x ∧ R.floor x = (k : Int) ∧ IsSol (m : Int) n (by omega) x := by
  intro n m
  have hgcd : Nat.gcd m n = 1 := by
    show Nat.gcd (n + 1) n = 1
    rw [Nat.add_comm, Nat.gcd_comm, Nat.gcd_add_self_right, Nat.gcd_one_right]
  refine ⟨by omega, by omega, by omega, hgcd, fun k hk1 hkK => ?_⟩
  have hineq := pos_unbounded_ineq K k hk1 hkK
  let x := ratRoot (k * n + m) n (by omega) (by omega) n m (by omega)
  have hsol : IsSol (m : Int) n (by omega) x ∧ R.lt (R.ofNat 0) x :=
    (sol_pos_between_one_and_two m n (by omega) (by omega) (by omega) x).mpr ⟨k, hk1, hineq, rfl⟩
  have hfl : R.floor x = (k : Int) := by
    apply R.floor_unique
    · exact (ratRoot_ge_nat_iff (by omega) (by omega) (by omega)).mpr hineq
    · have : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by omega
      rw [this]
      exact (ratRoot_lt_nat_iff (by omega) (by omega) (by omega)).mpr
        (pos_one_two_upper hk1 (by omega) (by omega))
  exact ⟨x, hsol.2, hfl, hsol.1⟩

/-! ### Main Theorem 3: Positive Solutions for `0 < y = m/n < 1` (Unique Solution) -/

theorem sol_pos_between_zero_and_one (m n : Nat) (hm1 : 1 ≤ m) (hmn : m < n) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt (R.ofNat 0) x) ↔
    x = ratRoot m n hm1 (by omega) n m hm1 := by
  rw [bridge_pos_pos m n hm1 (by omega) x]
  constructor
  · rintro ⟨k, _, hhigh, hx⟩
    cases k with
    | zero => simpa only [Nat.zero_mul, Nat.zero_add] using hx
    | succ k' =>
      have hbad := pos_zero_one_no_ge_one (k := k' + 1) (Nat.succ_le_succ (Nat.zero_le _)) hm1 hmn
      omega
  · intro hx
    refine ⟨0, ?_, ?_, by simpa only [Nat.zero_mul, Nat.zero_add] using hx⟩
    · simp only [Nat.zero_mul, Nat.zero_add]
      have : 0 ^ m = 0 := Nat.zero_pow (by omega)
      rw [this, Nat.zero_mul]; exact Nat.zero_le _
    · simp only [Nat.zero_mul, Nat.zero_add, Nat.one_pow, Nat.one_mul]
      exact nat_pow_lt_pow_left hmn (by omega)

/-! ### Main Theorem 4: Positive Solutions for `y = -p/n < 0` (At Most One Solution, Sharp Criterion) -/

theorem sol_pos_neg_exp (p n : Nat) (hp : 1 ≤ p) (hn : 2 ≤ n) (hndiv : ¬ (n ∣ p)) (x : R) :
    let k := p / n + 1
    let r := k * n - p
    (IsSol (-(p : Int)) n (by omega) x ∧ R.lt (R.ofNat 0) x) ↔
    (k ^ p * r ^ n ≤ n ^ n ∧ n ^ n < (k + 1) ^ p * r ^ n ∧
      x = ratRoot n r (by omega) (by
        have hlt_kn : p < (p / n + 1) * n := by
          have hmod := Nat.div_add_mod p n
          have hlt := Nat.mod_lt p (by omega : 0 < n)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (p / n) n]
          omega
        show 0 < (p / n + 1) * n - p
        omega) n p hp) := by
  intro k r
  have hkn_eq : k * n = n * (p / n) + n := by
    change (p / n + 1) * n = n * (p / n) + n
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  have hkn_gt : p < k * n := by
    have hmod := Nat.div_add_mod p n
    have hlt := Nat.mod_lt p (by omega : 0 < n)
    omega
  have hr_pos : 0 < r := by
    change 0 < k * n - p; omega
  have hr_lt_n : r < n := by
    have hmod := Nat.div_add_mod p n
    have hmod_ne : p % n ≠ 0 := fun h0 => hndiv (Nat.dvd_of_mod_eq_zero h0)
    change k * n - p < n; omega
  constructor
  · rintro ⟨hsol, hxpos⟩
    have ⟨hf1, hf2⟩ := R.floor_spec x
    have hf_nn : 0 ≤ R.floor x := by
      have h1 : R.lt (R.ofInt 0) (R.ofInt (R.floor x + 1)) := R.lt_trans hxpos hf2
      have h2 : (0 : Int) < R.floor x + 1 := Q.ofInt_lt.mp (R.ofRat_lt.mp h1)
      omega
    let j : Nat := (R.floor x).toNat
    have hj_eq : (j : Int) = R.floor x := Int.toNat_of_nonneg hf_nn
    unfold IsSol HasRatPow at hsol
    have ⟨hypos, hmul⟩ : R.lt (R.ofNat 0) (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (-(p : Int)) n (by omega)))) ∧
        R.mul (R.pow x (-(p : Int)).natAbs) (R.pow (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (-(p : Int)) n (by omega)))) n) = R.ofNat 1 := by
      rcases hsol with ⟨_, ⟨hmpos, _⟩ | ⟨_, hy, hm⟩⟩ | ⟨hx0, _⟩ | ⟨hxneg, _⟩
      · omega
      · exact ⟨hy, hm⟩
      · exact absurd hx0 (fun h => R.lt_irrefl _ (h ▸ hxpos))
      · exact absurd (R.lt_trans hxpos hxneg) (R.lt_irrefl _)
    rw [← hj_eq, R.ofInt, R.ofRat_add, q_mk_add_int] at hypos hmul
    have hj_gt : p < j * n := by
      have hq := R.ofRat_lt.mp hypos
      unfold Q.ofNat Q.ofInt Q.mk at hq
      rw [Q.lt_mk] at hq; dsimp only at hq
      have : (j : Int) * (n : Int) + -(p : Int) > 0 := by omega
      have hcast : ((j * n : Nat) : Int) = (j : Int) * (n : Int) := Int.natCast_mul j n
      omega
    have hge_k : k ≤ j := by
      have hdiv := Nat.div_add_mod p n
      have hmod := Nat.mod_lt p (by omega : 0 < n)
      by_cases hlt : j < k
      · exfalso
        have hj_le : j ≤ p / n := by
          have hk_def : k = p / n + 1 := rfl
          omega
        have : j * n ≤ p / n * n := Nat.mul_le_mul_right n hj_le
        rw [Nat.mul_comm (p / n) n] at this
        omega
      · omega
    -- Show j = k! If j ≥ k + 1, then j*n - p ≥ n, so y ≥ 1, so x^p ≤ 1, so x ≤ 1, contradicting j ≥ 2!
    have hj_eq_k : j = k := by
      by_cases hgt : k < j
      · exfalso
        have hj2 : 2 ≤ j := by
          have hk_ge1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le (p / n))
          omega
        have hjn_ge : n ≤ j * n - p := by
          have : (k + 1) * n ≤ j * n := Nat.mul_le_mul_right n hgt
          rw [Nat.add_mul, Nat.one_mul] at this
          omega
        have hy_ge1 : R.le (R.ofNat 1) (R.ofRat (Q.mk ((j : Int) * (n : Int) + -(p : Int)) n (by omega))) := by
          rw [r_ofNat_eq_ofRat_mk, R.ofRat_le]
          unfold Q.mk; rw [Q.le_mk]; dsimp only
          have hcast : ((j * n : Nat) : Int) = (j : Int) * (n : Int) := Int.natCast_mul j n
          omega
        have hx_ge2 : R.lt (R.ofNat 1) x := by
          have h12 : R.lt (R.ofNat 1) (R.ofNat j) := R.ofRat_lt.mpr (Q.ofNat_lt.mpr (by omega))
          have hfx : R.le (R.ofNat j) x := by change R.le (R.ofInt (j : Int)) x; rw [hj_eq]; exact hf1
          exact R.lt_of_lt_of_le h12 hfx
        have hxp_gt1 : R.lt (R.ofNat 1) (R.pow x (-(p : Int)).natAbs) := by
          have h1 : R.pow (R.ofNat 1) p = R.ofNat 1 := by rw [r_ofNat_pow, Nat.one_pow]
          have habs : (-(p : Int)).natAbs = p := by omega
          rw [habs, ← h1]
          exact R.pow_lt_pow_left (R.ofRat_le.mpr (Q.ofNat_le.mpr (Nat.zero_le 1))) hx_ge2 hp
        have hyn_ge1 : R.le (R.ofNat 1) (R.pow (R.ofRat (Q.mk ((j : Int) * (n : Int) + -(p : Int)) n (by omega))) n) := by
          have h1 : R.pow (R.ofNat 1) n = R.ofNat 1 := by rw [r_ofNat_pow, Nat.one_pow]
          rw [← h1]
          exact R.pow_le_pow_left (R.ofRat_le.mpr (Q.ofNat_le.mpr (Nat.zero_le 1))) hy_ge1 n
        have hprod_gt1 : R.lt (R.ofNat 1)
            (R.mul (R.pow x (-(p : Int)).natAbs)
              (R.pow (R.ofRat (Q.mk ((j : Int) * (n : Int) + -(p : Int)) n (by omega))) n)) := by
          have hm1 := R.mul_lt_mul_of_pos_right hxp_gt1 (R.ofRat_lt.mpr (Q.ofNat_lt.mpr (by decide : 0 < 1)))
          rw [R.one_mul] at hm1
          have hm2 := R.mul_le_mul_of_nonneg_left hyn_ge1 (R.le_of_lt (R.lt_trans (R.ofRat_lt.mpr (Q.ofNat_lt.mpr (by decide : 0 < 1))) hxp_gt1))
          exact R.lt_of_lt_of_le hm1 hm2
        rw [hmul] at hprod_gt1
        exact R.lt_irrefl _ hprod_gt1
      · omega
    rw [hj_eq_k] at hmul hj_eq
    have habs : (-(p : Int)).natAbs = p := by omega
    rw [habs] at hmul
    have hr_cast : (k : Int) * (n : Int) + -(p : Int) = (r : Int) := by
      have hcast : ((k * n : Nat) : Int) = (k : Int) * (n : Int) := Int.natCast_mul k n
      omega
    rw [hr_cast] at hmul
    have hx_eq : x = ratRoot n r (by omega) hr_pos n p hp := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hp
      apply r_mul_cancel_pos (c := R.pow (R.ofRat (Q.mk (r : Int) n (by omega))) n)
        (R.pow_pos (R.ofRat_lt.mpr (q_mk_pos hr_pos (by omega))) n)
      rw [hmul, ratRoot_pow, ← R.mul_pow, R.ofRat_mul, q_mk_mul_inv n r (by omega) hr_pos]
      change R.ofNat 1 = R.pow (R.ofNat 1) n
      rw [r_ofNat_pow, Nat.one_pow]
    have hlow : k ^ p * r ^ n ≤ n ^ n := by
      rw [← ratRoot_ge_nat_iff (by omega) hr_pos hp, ← hx_eq]
      change R.le (R.ofInt (k : Int)) x; rw [hj_eq]; exact hf1
    have hhigh : n ^ n < (k + 1) ^ p * r ^ n := by
      rw [← ratRoot_lt_nat_iff (by omega) hr_pos hp, ← hx_eq]
      change R.lt x (R.ofInt ((k + 1 : Nat) : Int))
      have hk1 : ((k + 1 : Nat) : Int) = R.floor x + 1 := by omega
      rw [hk1]; exact hf2
    exact ⟨hlow, hhigh, hx_eq⟩
  · rintro ⟨hlow, hhigh, rfl⟩
    have hxpos := ratRoot_pos n r (by omega) hr_pos n p hp
    refine ⟨?_, hxpos⟩
    have hf1 : R.le (R.ofInt (k : Int)) (ratRoot n r (by omega) hr_pos n p hp) :=
      (ratRoot_ge_nat_iff (by omega) hr_pos hp).mpr hlow
    have hf2 : R.lt (ratRoot n r (by omega) hr_pos n p hp) (R.ofInt ((k : Int) + 1)) := by
      have : ((k : Int) + 1) = ((k + 1 : Nat) : Int) := by omega
      rw [this]; exact (ratRoot_lt_nat_iff (by omega) hr_pos hp).mpr hhigh
    have hfl : R.floor (ratRoot n r (by omega) hr_pos n p hp) = (k : Int) :=
      R.floor_unique hf1 hf2
    unfold IsSol HasRatPow
    left
    refine ⟨hxpos, Or.inr ⟨by omega, ?_⟩⟩
    rw [hfl, R.ofInt, R.ofRat_add, q_mk_add_int]
    have habs : (-(p : Int)).natAbs = p := by omega
    have hr_cast : (k : Int) * (n : Int) + -(p : Int) = (r : Int) := by
      have hcast : ((k * n : Nat) : Int) = (k : Int) * (n : Int) := Int.natCast_mul k n
      omega
    rw [habs, hr_cast]
    refine ⟨R.ofRat_lt.mpr (q_mk_pos hr_pos (by omega)), ?_⟩
    rw [ratRoot_pow, ← R.mul_pow, R.ofRat_mul, q_mk_mul_inv n r (by omega) hr_pos]
    change R.pow (R.ofNat 1) n = R.ofNat 1
    rw [r_ofNat_pow, Nat.one_pow]

/-- Concrete witness for Regime 4: `y = -7/4` HAS a positive real solution `x = 4^(4/7) ∈ [2, 3)`. -/
theorem sol_pos_neg_exp_witness_exists :
    ∃ x : R, R.lt (R.ofNat 0) x ∧ R.floor x = 2 ∧ IsSol (-7) 4 (by decide) x := by
  have hndiv : ¬ (4 ∣ 7) := by decide
  let x := ratRoot 4 1 (by decide) (by decide) 4 7 (by decide)
  have hsol : IsSol (-7) 4 (by decide) x ∧ R.lt (R.ofNat 0) x :=
    (sol_pos_neg_exp 7 4 (by decide) (by decide) hndiv x).mpr ⟨by decide, by decide, rfl⟩
  have hfl : R.floor x = 2 :=
    R.floor_unique
      ((ratRoot_ge_nat_iff (by decide) (by decide) (by decide)).mpr (by decide))
      ((ratRoot_lt_nat_iff (by decide) (by decide) (by decide)).mpr (by decide))
  exact ⟨x, hsol.2, hfl, hsol.1⟩

/-- Concrete witness for Regime 4: `y = -3/2` has NO positive real solution. -/
theorem sol_pos_neg_exp_witness_empty :
    ∀ x : R, R.lt (R.ofNat 0) x → ¬ IsSol (-3) 2 (by decide) x := by
  intro x hx hsol
  have hndiv : ¬ (2 ∣ 3) := by decide
  have ⟨hlow, _, _⟩ := (sol_pos_neg_exp 3 2 (by decide) (by decide) hndiv x).mp ⟨hsol, hx⟩
  exact absurd hlow (by decide)

/-! ### Main Theorem 5: Negative Solutions (`x < 0`) -/

/-- If `n` is even, NO negative solution exists. -/
theorem sol_neg_even_den (m : Int) (n : Nat) (hn : 0 < n) (heven : n % 2 = 0) (x : R)
    (hx : R.lt x (R.ofNat 0)) : ¬ IsSol m n hn x := by
  unfold IsSol HasRatPow
  rintro (⟨hpos, _⟩ | ⟨hx0, _⟩ | ⟨_, hodd, _⟩)
  · exact R.lt_irrefl _ (R.lt_trans hpos hx)
  · exact R.lt_irrefl _ (hx0 ▸ hx)
  · omega

/-- Negative `x < 0`, `n` odd, `m = -p < 0`:
    if `p` is even -> NO negative solution; if `p` is odd -> UNIQUE negative solution `x = -(n/(n+p))^(n/p) ∈ (-1, 0)`. -/
theorem sol_neg_neg_exp_even (p n : Nat) (hp : 1 ≤ p) (hn : 2 ≤ n) (hpeven : p % 2 = 0)
    (x : R) (hx : R.lt x (R.ofNat 0)) : ¬ IsSol (-(p : Int)) n (by omega) x := by
  unfold IsSol HasRatPow
  rintro (⟨hpos, _⟩ | ⟨hx0, _⟩ | ⟨_, _, hrest⟩)
  · exact R.lt_irrefl _ (R.lt_trans hpos hx)
  · exact R.lt_irrefl _ (hx0 ▸ hx)
  · have habs : (-(p : Int)).natAbs = p := by omega
    have hypos : R.lt (R.ofNat 0) (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (-(p : Int)) n (by omega)))) := by
      rcases hrest with ⟨hmpos, _⟩ | ⟨hmpos, _⟩ | ⟨_, _, hy, _⟩ | ⟨_, hodd, _⟩
      · omega
      · omega
      · exact hy
      · omega
    have ⟨hf1, _⟩ := R.floor_spec x
    have hf_neg : R.floor x ≤ -1 := by
      have hlt : R.lt (R.ofInt (R.floor x)) (R.ofInt 0) := R.lt_of_le_of_lt hf1 hx
      have : R.floor x < 0 := Q.ofInt_lt.mp (R.ofRat_lt.mp hlt)
      omega
    rw [R.ofInt, R.ofRat_add, q_mk_add_int] at hypos
    have hq := R.ofRat_lt.mp hypos
    unfold Q.ofNat Q.ofInt Q.mk at hq
    rw [Q.lt_mk] at hq; dsimp only at hq
    have hprod : R.floor x * (n : Int) ≤ -(n : Int) := by
      have := Int.mul_le_mul_of_nonneg_right hf_neg (by omega : (0 : Int) ≤ (n : Int))
      omega
    omega

theorem sol_neg_neg_exp_odd (p n : Nat) (hp : 1 ≤ p) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hpodd : p % 2 = 1)
    (x : R) :
    (IsSol (-(p : Int)) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    x = R.neg (ratRoot n (n + p) (by omega) (by omega) n p hp) := by
  have habs : (-(p : Int)).natAbs = p := by omega
  constructor
  · rintro ⟨hsol, hxneg⟩
    unfold IsSol HasRatPow at hsol
    have hmul : R.mul (R.pow (R.neg x) p)
        (R.pow (R.neg (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (-(p : Int)) n (by omega))))) n) = R.ofNat 1 := by
      rcases hsol with ⟨hpos, _⟩ | ⟨hx0, _⟩ | ⟨_, _, hrest⟩
      · exact absurd (R.lt_trans hpos hxneg) (R.lt_irrefl _)
      · exact absurd hx0 (fun h => R.lt_irrefl _ (h ▸ hxneg))
      · rcases hrest with ⟨hmpos, _⟩ | ⟨hmpos, _⟩ | ⟨_, heven, _⟩ | ⟨_, _, _, hm⟩
        · omega
        · omega
        · omega
        · rwa [habs] at hm
    have ⟨hf1, hf2⟩ := R.floor_spec x
    have hf_neg : R.floor x ≤ -1 := by
      have : R.floor x < 0 := Q.ofInt_lt.mp (R.ofRat_lt.mp (R.lt_of_le_of_lt hf1 hxneg))
      omega
    let j : Nat := (-(R.floor x)).toNat
    have hj1 : 1 ≤ j := by omega
    have hj_eq : R.floor x = -(j : Int) := by omega
    rw [hj_eq, R.ofInt, R.ofRat_add, q_mk_add_int, R.ofRat_neg] at hmul
    have hneg_q : Q.neg (Q.mk (-(j : Int) * (n : Int) + -(p : Int)) n (by omega)) =
        Q.mk ((j * n + p : Nat) : Int) n (by omega) := by
      apply Q.sound; unfold qEquiv Q.negRaw; dsimp only
      congr 1; rw [Int.natCast_add, Int.natCast_mul, Int.neg_mul]; omega
    rw [hneg_q] at hmul
    have hxpos : R.lt (R.ofNat 0) (R.neg x) := r_zero_lt_neg_iff.mpr hxneg
    have hnx_eq : R.neg x = ratRoot n (j * n + p) (by omega) (by omega) n p hp := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hp
      apply r_mul_cancel_pos (c := R.pow (R.ofRat (Q.mk ((j * n + p : Nat) : Int) n (by omega))) n)
        (R.pow_pos (R.ofRat_lt.mpr (q_mk_pos (by omega) (by omega))) n)
      rw [hmul, ratRoot_pow, ← R.mul_pow, R.ofRat_mul, q_mk_mul_inv n (j * n + p) (by omega) (by omega)]
      change R.ofNat 1 = R.pow (R.ofNat 1) n
      rw [r_ofNat_pow, Nat.one_pow]
    have hlt1 : R.lt (R.neg x) (R.ofNat 1) := by
      rw [hnx_eq, ratRoot_lt_nat_iff (by omega) (by omega) hp, Nat.one_pow, Nat.one_mul]
      have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1
      exact nat_pow_lt_pow_left (by omega) (by omega)
    have hgt_m1 : R.lt (R.ofInt (-1)) x := by
      have h1 := R.neg_lt_neg hlt1
      rw [R.neg_neg, r_neg_ofNat] at h1
      exact h1
    have hj_val : j = 1 := by
      have hfl : R.floor x = -1 := R.floor_unique (R.le_of_lt hgt_m1) hxneg
      omega
    have hnx_eq1 : R.neg x = ratRoot n (n + p) (by omega) (by omega) n p hp := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hp
      rw [hnx_eq, ratRoot_pow, ratRoot_pow]
      congr 2
      apply Q.sound; unfold qEquiv; dsimp only; rw [hj_val, Nat.one_mul]
    rw [← R.neg_neg x, hnx_eq1]
  · intro hx
    rw [hx]
    have hr_pos := ratRoot_pos n (n + p) (by omega) (by omega) n p hp
    have hxneg : R.lt (R.neg (ratRoot n (n + p) (by omega) (by omega) n p hp)) (R.ofNat 0) :=
      r_neg_lt_zero_iff.mpr hr_pos
    refine ⟨?_, hxneg⟩
    have hr_lt1 : R.lt (ratRoot n (n + p) (by omega) (by omega) n p hp) (R.ofNat 1) := by
      rw [ratRoot_lt_nat_iff (by omega) (by omega) hp, Nat.one_pow, Nat.one_mul]
      exact nat_pow_lt_pow_left (by omega) (by omega)
    have hgt_m1 : R.le (R.ofInt (-1)) (R.neg (ratRoot n (n + p) (by omega) (by omega) n p hp)) := by
      have h1 := R.neg_lt_neg hr_lt1
      rw [r_neg_ofNat] at h1
      exact R.le_of_lt h1
    have hfl : R.floor (R.neg (ratRoot n (n + p) (by omega) (by omega) n p hp)) = -1 :=
      R.floor_unique hgt_m1 hxneg
    unfold IsSol HasRatPow
    right; right
    refine ⟨hxneg, hnodd, Or.inr (Or.inr (Or.inr ?_))⟩
    rw [habs, hfl, R.neg_neg, R.ofInt, R.ofRat_add, q_mk_add_int]
    have hneg_q : Q.neg (Q.mk ((-1 : Int) * (n : Int) + -(p : Int)) n (by omega)) =
        Q.mk ((n + p : Nat) : Int) n (by omega) := by
      apply Q.sound; unfold qEquiv Q.negRaw; dsimp only; congr 1; rw [Int.natCast_add]; omega
    refine ⟨by omega, hpodd, ?_, ?_⟩
    · rw [← r_zero_lt_neg_iff, R.ofRat_neg, hneg_q]
      exact R.ofRat_lt.mpr (q_mk_pos (by omega) (by omega))
    · rw [R.ofRat_neg, hneg_q, ratRoot_pow, ← R.mul_pow, R.ofRat_mul,
        q_mk_mul_inv n (n + p) (by omega) (by omega)]
      change R.pow (R.ofNat 1) n = R.ofNat 1
      rw [r_ofNat_pow, Nat.one_pow]

/-- Bridge for negative `x < 0`, `n` odd, `m > 0`, `m` even. -/
theorem bridge_neg_pos_even (m n : Nat) (hm : 1 ≤ m) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmeven : m % 2 = 0)
    (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    ∃ j : Nat, ∃ _ : 1 ≤ j, ∃ hjn : j * n < m,
      (j - 1) ^ m * n ^ n < (m - j * n) ^ n ∧
      (m - j * n) ^ n ≤ j ^ m * n ^ n ∧
      x = R.neg (ratRoot (m - j * n) n (by omega) (by omega) n m hm) := by
  have habs : (m : Int).natAbs = m := Int.natAbs_natCast m
  constructor
  · rintro ⟨hsol, hxneg⟩
    unfold IsSol HasRatPow at hsol
    have ⟨hypos, hpow⟩ : R.lt (R.ofNat 0) (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (m : Int) n (by omega)))) ∧
        R.pow (R.neg x) m = R.pow (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (m : Int) n (by omega)))) n := by
      rcases hsol with ⟨hpos, _⟩ | ⟨hx0, _⟩ | ⟨_, _, hrest⟩
      · exact absurd (R.lt_trans hpos hxneg) (R.lt_irrefl _)
      · exact absurd hx0 (fun h => R.lt_irrefl _ (h ▸ hxneg))
      · rcases hrest with ⟨_, _, hy, hp⟩ | ⟨_, hodd, _⟩ | ⟨hmneg, _⟩ | ⟨hmneg, _⟩
        · rw [habs] at hp; exact ⟨hy, hp⟩
        · omega
        · omega
        · omega
    have ⟨hf1, hf2⟩ := R.floor_spec x
    have hf_neg : R.floor x ≤ -1 := by
      have : R.floor x < 0 := Q.ofInt_lt.mp (R.ofRat_lt.mp (R.lt_of_le_of_lt hf1 hxneg))
      omega
    let j : Nat := (-(R.floor x)).toNat
    have hj1 : 1 ≤ j := by omega
    have hj_eq : R.floor x = -(j : Int) := by omega
    rw [hj_eq, R.ofInt, R.ofRat_add, q_mk_add_int] at hypos hpow
    have hjn_lt : j * n < m := by
      have hq := R.ofRat_lt.mp hypos
      unfold Q.ofNat Q.ofInt Q.mk at hq
      rw [Q.lt_mk] at hq; dsimp only at hq
      rw [Int.neg_mul, ← Int.natCast_mul] at hq
      omega
    have hdiff : -(j : Int) * (n : Int) + (m : Int) = ((m - j * n : Nat) : Int) := by
      rw [Int.neg_mul, ← Int.natCast_mul]; omega
    rw [hdiff] at hpow
    have hxpos : R.lt (R.ofNat 0) (R.neg x) := r_zero_lt_neg_iff.mpr hxneg
    have hnx_eq : R.neg x = ratRoot (m - j * n) n (by omega) (by omega) n m hm := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hm
      rw [hpow, ratRoot_pow]
    have hlow : (j - 1) ^ m * n ^ n < (m - j * n) ^ n := by
      rw [← ratRoot_gt_nat_iff (by omega) (by omega) hm, ← hnx_eq]
      have hlt := R.neg_lt_neg hf2
      have heq : R.neg (R.ofInt (R.floor x + 1)) = R.ofNat (j - 1) := by
        unfold R.ofNat R.ofInt Q.ofNat; rw [R.ofRat_neg, Q.ofInt_neg]; congr 2; omega
      rwa [heq] at hlt
    have hhigh : (m - j * n) ^ n ≤ j ^ m * n ^ n := by
      rw [← ratRoot_le_nat_iff (by omega) (by omega) hm, ← hnx_eq]
      have hle := R.neg_le_neg hf1
      have heq : R.neg (R.ofInt (R.floor x)) = R.ofNat j := by
        unfold R.ofNat R.ofInt Q.ofNat; rw [R.ofRat_neg, Q.ofInt_neg]; congr 2; omega
      rwa [heq] at hle
    exact ⟨j, hj1, hjn_lt, hlow, hhigh, by rw [← R.neg_neg x, hnx_eq]⟩
  · rintro ⟨j, hj1, hjn_lt, hlow, hhigh, rfl⟩
    have hr_pos := ratRoot_pos (m - j * n) n (by omega) (by omega) n m hm
    have hxneg : R.lt (R.neg (ratRoot (m - j * n) n (by omega) (by omega) n m hm)) (R.ofNat 0) :=
      r_neg_lt_zero_iff.mpr hr_pos
    refine ⟨?_, hxneg⟩
    have hf1 : R.le (R.ofInt (-(j : Int))) (R.neg (ratRoot (m - j * n) n (by omega) (by omega) n m hm)) := by
      have hle := R.neg_le_neg ((ratRoot_le_nat_iff (by omega) (by omega) hm).mpr hhigh)
      rwa [r_neg_ofNat] at hle
    have hf2 : R.lt (R.neg (ratRoot (m - j * n) n (by omega) (by omega) n m hm)) (R.ofInt (-(j : Int) + 1)) := by
      have hlt := R.neg_lt_neg ((ratRoot_gt_nat_iff (by omega) (by omega) hm).mpr hlow)
      rw [r_neg_ofNat] at hlt
      have heq : -((j - 1 : Nat) : Int) = -(j : Int) + 1 := by omega
      rwa [heq] at hlt
    have hfl : R.floor (R.neg (ratRoot (m - j * n) n (by omega) (by omega) n m hm)) = -(j : Int) :=
      R.floor_unique hf1 hf2
    unfold IsSol HasRatPow
    right; right
    refine ⟨hxneg, hnodd, Or.inl ?_⟩
    rw [habs, hfl, R.neg_neg, R.ofInt, R.ofRat_add, q_mk_add_int]
    have hdiff : -(j : Int) * (n : Int) + (m : Int) = ((m - j * n : Nat) : Int) := by
      rw [Int.neg_mul, ← Int.natCast_mul]; omega
    rw [hdiff]
    exact ⟨by omega, hmeven, R.ofRat_lt.mpr (q_mk_pos (by omega) (by omega)), ratRoot_pow _ _ _ _ _ _ _⟩

/-- Complete 4-way phase transition for negative solutions when `n` odd, `m > 0`, `m` even:
    - `0 < m < n`: 0 solutions
    - `n < m < 2*n`: unique solution `x = -((m-n)/n)^(n/m) ∈ (-1, 0)`
    - `2*n < m < 3*n`: 0 solutions
    - `m > 3*n`: unique solution `x = -((m-2n)/n)^(n/m) ∈ (-2, -1)`. -/
theorem sol_neg_pos_even_lt_one (m n : Nat) (hm : 1 ≤ m) (hn : 2 ≤ n) (hnodd : n % 2 = 1)
    (hmeven : m % 2 = 0) (hmn : m < n) (x : R) (hx : R.lt x (R.ofNat 0)) :
    ¬ IsSol (m : Int) n (by omega) x := by
  intro hsol
  obtain ⟨j, hj1, hjn, _, _, _⟩ := (bridge_neg_pos_even m n hm hn hnodd hmeven x).mp ⟨hsol, hx⟩
  have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1
  omega

theorem sol_neg_pos_even_one_two (m n : Nat) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmeven : m % 2 = 0)
    (hm1 : n < m) (hm2 : m < 2 * n) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    x = R.neg (ratRoot (m - n) n (by omega) (by omega) n m (by omega)) := by
  rw [bridge_neg_pos_even m n (by omega) hn hnodd hmeven x]
  constructor
  · rintro ⟨j, hj1, hjn, _, _, hx⟩
    have hj_eq : j = 1 := by
      by_cases h2 : 2 ≤ j
      · have : 2 * n ≤ j * n := Nat.mul_le_mul_right n h2
        omega
      · omega
    subst hj_eq
    simpa only [Nat.one_mul] using hx
  · intro hx
    refine ⟨1, Nat.le_refl 1, by omega, ?_, ?_, by simpa only [Nat.one_mul] using hx⟩
    · simp only [Nat.sub_self, Nat.one_mul]
      rw [Nat.zero_pow (by omega), Nat.zero_mul]
      exact nat_pow_pos (by omega) n
    · simp only [Nat.one_pow, Nat.one_mul]
      exact nat_pow_le_pow_left (by omega) n

theorem sol_neg_pos_even_two_three (m n : Nat) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmeven : m % 2 = 0)
    (hm1 : 2 * n < m) (hm2 : m < 3 * n) (x : R) (hx : R.lt x (R.ofNat 0)) :
    ¬ IsSol (m : Int) n (by omega) x := by
  intro hsol
  obtain ⟨j, hj1, hjn, hlow, hhigh, _⟩ := (bridge_neg_pos_even m n (by omega) hn hnodd hmeven x).mp ⟨hsol, hx⟩
  have hj_le2 : j ≤ 2 := by
    by_cases h3 : 3 ≤ j
    · have : 3 * n ≤ j * n := Nat.mul_le_mul_right n h3
      omega
    · omega
  have hj_cases : j = 1 ∨ j = 2 := by omega
  rcases hj_cases with rfl | rfl
  · simp only [Nat.one_pow, Nat.one_mul] at hhigh
    have hbad : n ^ n < (m - n) ^ n := nat_pow_lt_pow_left (by omega) (by omega)
    omega
  · have h21 : 2 - 1 = 1 := rfl
    rw [h21, Nat.one_pow, Nat.one_mul] at hlow
    have hbad : (m - 2 * n) ^ n < n ^ n := nat_pow_lt_pow_left (by omega) (by omega)
    omega

theorem sol_neg_pos_even_gt_three (m n : Nat) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmeven : m % 2 = 0)
    (hm : 3 * n < m) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    x = R.neg (ratRoot (m - 2 * n) n (by omega) (by omega) n m (by omega)) := by
  rw [bridge_neg_pos_even m n (by omega) hn hnodd hmeven x]
  constructor
  · rintro ⟨j, hj1, hjn, hlow, hhigh, hx⟩
    by_cases hj1_eq : j = 1
    · subst hj1_eq
      simp only [Nat.one_pow, Nat.one_mul] at hhigh
      have hbad : n ^ n < (m - n) ^ n := nat_pow_lt_pow_left (by omega) (by omega)
      omega
    · by_cases hj2_eq : j = 2
      · subst hj2_eq; exact hx
      · exfalso
        have hj3 : 3 ≤ j := by omega
        have hjn_pos : 0 < j * n := Nat.mul_pos hj1 (by omega)
        have h1 : (m - j * n) ^ n < m ^ n := nat_pow_lt_pow_left (by omega) (by omega)
        have h2 : m ^ n < 2 ^ m * n ^ n := m_pow_lt_two_pow (by omega) (by omega)
        have h3 : 2 ^ m * n ^ n ≤ (j - 1) ^ m * n ^ n :=
          Nat.mul_le_mul_right _ (nat_pow_le_pow_left (by omega) m)
        omega
  · intro hx
    refine ⟨2, by decide, by omega, ?_, ?_, hx⟩
    · have h21 : 2 - 1 = 1 := rfl
      rw [h21, Nat.one_pow, Nat.one_mul]
      exact nat_pow_lt_pow_left (by omega) (by omega)
    · have h1 : (m - 2 * n) ^ n < m ^ n := nat_pow_lt_pow_left (by omega) (by omega)
      have h2 : m ^ n < 2 ^ m * n ^ n := m_pow_lt_two_pow (by omega) (by omega)
      omega

/-- Bridge for negative `x < 0`, `n` odd, `m > 0`, `m` odd. -/
theorem bridge_neg_pos_odd (m n : Nat) (hm : 1 ≤ m) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmodd : m % 2 = 1)
    (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    ∃ j : Nat, ∃ _ : 1 ≤ j, ∃ hjn : m < j * n,
      (j - 1) ^ m * n ^ n < (j * n - m) ^ n ∧
      (j * n - m) ^ n ≤ j ^ m * n ^ n ∧
      x = R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m hm) := by
  have habs : (m : Int).natAbs = m := Int.natAbs_natCast m
  constructor
  · rintro ⟨hsol, hxneg⟩
    unfold IsSol HasRatPow at hsol
    have ⟨hyneg, hpow⟩ : R.lt (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (m : Int) n (by omega)))) (R.ofNat 0) ∧
        R.pow (R.neg x) m = R.pow (R.neg (R.add (R.ofInt (R.floor x)) (R.ofRat (Q.mk (m : Int) n (by omega))))) n := by
      rcases hsol with ⟨hpos, _⟩ | ⟨hx0, _⟩ | ⟨_, _, hrest⟩
      · exact absurd (R.lt_trans hpos hxneg) (R.lt_irrefl _)
      · exact absurd hx0 (fun h => R.lt_irrefl _ (h ▸ hxneg))
      · rcases hrest with ⟨_, heven, _⟩ | ⟨_, _, hy, hp⟩ | ⟨hmneg, _⟩ | ⟨hmneg, _⟩
        · omega
        · rw [habs] at hp; exact ⟨hy, hp⟩
        · omega
        · omega
    have ⟨hf1, hf2⟩ := R.floor_spec x
    have hf_neg : R.floor x ≤ -1 := by
      have : R.floor x < 0 := Q.ofInt_lt.mp (R.ofRat_lt.mp (R.lt_of_le_of_lt hf1 hxneg))
      omega
    let j : Nat := (-(R.floor x)).toNat
    have hj1 : 1 ≤ j := by omega
    have hj_eq : R.floor x = -(j : Int) := by omega
    rw [hj_eq, R.ofInt, R.ofRat_add, q_mk_add_int] at hyneg hpow
    have hjn_gt : m < j * n := by
      have hq := R.ofRat_lt.mp hyneg
      unfold Q.ofNat Q.ofInt Q.mk at hq
      rw [Q.lt_mk] at hq; dsimp only at hq
      rw [Int.neg_mul, ← Int.natCast_mul] at hq
      omega
    have hneg_q : Q.neg (Q.mk (-(j : Int) * (n : Int) + (m : Int)) n (by omega)) =
        Q.mk ((j * n - m : Nat) : Int) n (by omega) := by
      apply Q.sound; unfold qEquiv Q.negRaw; dsimp only
      congr 1; rw [Int.neg_mul, ← Int.natCast_mul]; omega
    rw [R.ofRat_neg, hneg_q] at hpow
    have hxpos : R.lt (R.ofNat 0) (R.neg x) := r_zero_lt_neg_iff.mpr hxneg
    have hnx_eq : R.neg x = ratRoot (j * n - m) n (by omega) (by omega) n m hm := by
      apply R.pow_inj_nonneg (R.le_of_lt hxpos) (R.le_of_lt (ratRoot_pos _ _ _ _ _ _ _)) hm
      rw [hpow, ratRoot_pow]
    have hlow : (j - 1) ^ m * n ^ n < (j * n - m) ^ n := by
      rw [← ratRoot_gt_nat_iff (by omega) (by omega) hm, ← hnx_eq]
      have hlt := R.neg_lt_neg hf2
      have heq : R.neg (R.ofInt (R.floor x + 1)) = R.ofNat (j - 1) := by
        unfold R.ofNat R.ofInt Q.ofNat; rw [R.ofRat_neg, Q.ofInt_neg]; congr 2; omega
      rwa [heq] at hlt
    have hhigh : (j * n - m) ^ n ≤ j ^ m * n ^ n := by
      rw [← ratRoot_le_nat_iff (by omega) (by omega) hm, ← hnx_eq]
      have hle := R.neg_le_neg hf1
      have heq : R.neg (R.ofInt (R.floor x)) = R.ofNat j := by
        unfold R.ofNat R.ofInt Q.ofNat; rw [R.ofRat_neg, Q.ofInt_neg]; congr 2; omega
      rwa [heq] at hle
    exact ⟨j, hj1, hjn_gt, hlow, hhigh, by rw [← R.neg_neg x, hnx_eq]⟩
  · rintro ⟨j, hj1, hjn_gt, hlow, hhigh, rfl⟩
    have hr_pos := ratRoot_pos (j * n - m) n (by omega) (by omega) n m hm
    have hxneg : R.lt (R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m hm)) (R.ofNat 0) :=
      r_neg_lt_zero_iff.mpr hr_pos
    refine ⟨?_, hxneg⟩
    have hf1 : R.le (R.ofInt (-(j : Int))) (R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m hm)) := by
      have hle := R.neg_le_neg ((ratRoot_le_nat_iff (by omega) (by omega) hm).mpr hhigh)
      rwa [r_neg_ofNat] at hle
    have hf2 : R.lt (R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m hm)) (R.ofInt (-(j : Int) + 1)) := by
      have hlt := R.neg_lt_neg ((ratRoot_gt_nat_iff (by omega) (by omega) hm).mpr hlow)
      rw [r_neg_ofNat] at hlt
      have heq : -((j - 1 : Nat) : Int) = -(j : Int) + 1 := by omega
      rwa [heq] at hlt
    have hfl : R.floor (R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m hm)) = -(j : Int) :=
      R.floor_unique hf1 hf2
    unfold IsSol HasRatPow
    right; right
    refine ⟨hxneg, hnodd, Or.inr (Or.inl ?_)⟩
    rw [habs, hfl, R.neg_neg, R.ofInt, R.ofRat_add, q_mk_add_int]
    have hneg_q : Q.neg (Q.mk (-(j : Int) * (n : Int) + (m : Int)) n (by omega)) =
        Q.mk ((j * n - m : Nat) : Int) n (by omega) := by
      apply Q.sound; unfold qEquiv Q.negRaw; dsimp only
      congr 1; rw [Int.neg_mul, ← Int.natCast_mul]; omega
    refine ⟨by omega, hmodd, ?_, ?_⟩
    · rw [← r_zero_lt_neg_iff, R.ofRat_neg, hneg_q]
      exact R.ofRat_lt.mpr (q_mk_pos (by omega) (by omega))
    · rw [R.ofRat_neg, hneg_q]; exact ratRoot_pow _ _ _ _ _ _ _

/-- Negative solutions for `n` odd, `m` odd, `m > n`: ZERO negative solutions. -/
theorem sol_neg_pos_odd_gt_one (m n : Nat) (hn : 2 ≤ n) (hnodd : n % 2 = 1) (hmodd : m % 2 = 1)
    (hm : n < m) (x : R) (hx : R.lt x (R.ofNat 0)) : ¬ IsSol (m : Int) n (by omega) x := by
  intro hsol
  obtain ⟨j, hj1, hjn, hlow, _, _⟩ := (bridge_neg_pos_odd m n (by omega) hn hnodd hmodd x).mp ⟨hsol, hx⟩
  have hj2 : 2 ≤ j := by
    by_cases h1 : j = 1
    · subst h1; omega
    · omega
  have h1 : j * n - m < (j - 1) * n := by
    have : (j - 1) * n + n = j * n := by
      have h := Nat.add_mul (j - 1) 1 n
      rw [Nat.one_mul, Nat.sub_add_cancel hj1] at h
      exact h.symm
    omega
  have h2 : (j * n - m) ^ n < ((j - 1) * n) ^ n := nat_pow_lt_pow_left h1 (by omega)
  rw [Nat.mul_pow] at h2
  have h3 : (j - 1) ^ n * n ^ n ≤ (j - 1) ^ m * n ^ n :=
    Nat.mul_le_mul_right _ (nat_pow_le_pow_right (by omega) (Nat.le_of_lt hm))
  omega

/-- Negative solutions for `n` odd, `m` odd, `0 < m < n`: finite nonempty initial segment `{1, ..., J}`! -/
theorem sol_neg_pos_odd_zero_one (m n : Nat) (hm1 : 1 ≤ m) (hmn : m < n) (hnodd : n % 2 = 1)
    (hmodd : m % 2 = 1) (x : R) :
    (IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0)) ↔
    ∃ j : Nat, ∃ hj1 : 1 ≤ j, (j * n - m) ^ n ≤ j ^ m * n ^ n ∧
      x = R.neg (ratRoot (j * n - m) n (by
        have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1; omega) (by omega) n m hm1) := by
  rw [bridge_neg_pos_odd m n hm1 (by omega) hnodd hmodd x]
  constructor
  · rintro ⟨j, hj1, _, _, hhigh, hx⟩
    exact ⟨j, hj1, hhigh, hx⟩
  · rintro ⟨j, hj1, hhigh, hx⟩
    have hjn : m < j * n := by
      have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1; omega
    have hlow : (j - 1) ^ m * n ^ n < (j * n - m) ^ n := by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          simp only [Nat.sub_self]
          rw [Nat.zero_pow (by omega), Nat.zero_mul]
          exact nat_pow_pos (by omega) n
        | succ j'' =>
          have h1 : (j'' + 1) ^ m ≤ (j'' + 1) ^ n := nat_pow_le_pow_right (by omega) (Nat.le_of_lt hmn)
          have h2 : (j'' + 1) * n < (j'' + 2) * n - m := by
            have : (j'' + 2) * n = (j'' + 1) * n + n := by
              have h := Nat.add_mul (j'' + 1) 1 n; simpa only [Nat.one_mul] using h
            omega
          have h3 : ((j'' + 1) * n) ^ n < ((j'' + 2) * n - m) ^ n := nat_pow_lt_pow_left h2 (by omega)
          rw [Nat.mul_pow] at h3
          have h4 : (j'' + 1) ^ m * n ^ n ≤ (j'' + 1) ^ n * n ^ n := Nat.mul_le_mul_right _ h1
          exact Nat.lt_of_le_of_lt h4 h3
    exact ⟨j, hj1, hjn, hlow, hhigh, hx⟩

theorem sol_neg_pos_odd_zero_one_initial_segment (m n : Nat) (hm1 : 1 ≤ m) (hmn : m < n) :
    ((1 * n - m) ^ n ≤ 1 ^ m * n ^ n) ∧
    (∀ j, 1 ≤ j → j ^ m * n ^ n < (j * n - m) ^ n → (j + 1) ^ m * n ^ n < ((j + 1) * n - m) ^ n) ∧
    (∀ j, 2 ^ n < j → j ^ m * n ^ n < (j * n - m) ^ n) :=
  ⟨by simp only [Nat.one_pow, Nat.one_mul]; exact nat_pow_le_pow_left (by omega) n,
   fun j hj h => neg_odd_zero_one_mono hj hm1 hmn h,
   fun j hj => neg_odd_zero_one_bound hm1 hmn hj⟩

/-- Unbounded negative solutions in `(0, 1)`: for every `J ≥ 1`, taking `n = 2*J^3 + 3`, `m = n - 2`
    (both odd and coprime), every `j ∈ {1, ..., J}` yields a distinct negative real solution with floor `-j`. -/
theorem sol_neg_unbounded (J : Nat) :
    let n := 2 * J ^ 3 + 3
    let m := n - 2
    1 ≤ m ∧ m < n ∧ n % 2 = 1 ∧ m % 2 = 1 ∧ Nat.gcd m n = 1 ∧
    ∀ j, 1 ≤ j → j ≤ J →
      ∃ x : R, R.lt x (R.ofNat 0) ∧ R.floor x = -(j : Int) ∧ IsSol (m : Int) n (by omega) x := by
  intro n m
  have hnodd : n % 2 = 1 := by omega
  have hmodd : m % 2 = 1 := by omega
  have hgcd : Nat.gcd m n = 1 := by
    have h1 : n = 2 + m := by omega
    rw [h1, Nat.gcd_add_self_right, Nat.gcd_comm]
    have h2 : Nat.gcd 2 m = Nat.gcd (m % 2) 2 := Nat.gcd_rec 2 m
    rw [h2, hmodd]; decide
  refine ⟨by omega, by omega, hnodd, hmodd, hgcd, fun j hj1 hjJ => ?_⟩
  have hineq : (j * n - m) ^ n ≤ j ^ m * n ^ n := neg_unbounded_ineq J j hj1 hjJ
  have hjn : m < j * n := by
    have : n ≤ j * n := Nat.le_mul_of_pos_left n hj1; omega
  let x := R.neg (ratRoot (j * n - m) n (by omega) (by omega) n m (by omega))
  have hsol : IsSol (m : Int) n (by omega) x ∧ R.lt x (R.ofNat 0) :=
    (sol_neg_pos_odd_zero_one m n (by omega) (by omega) hnodd hmodd x).mpr ⟨j, hj1, hineq, rfl⟩
  have hfl : R.floor x = -(j : Int) := by
    have hlow : (j - 1) ^ m * n ^ n < (j * n - m) ^ n := by
      cases j with
      | zero => omega
      | succ j' =>
        cases j' with
        | zero =>
          simp only [Nat.sub_self]
          rw [Nat.zero_pow (by omega), Nat.zero_mul]
          exact nat_pow_pos (by omega) n
        | succ j'' =>
          have h1 : (j'' + 1) ^ m ≤ (j'' + 1) ^ n := nat_pow_le_pow_right (by omega) (by omega)
          have h2 : (j'' + 1) * n < (j'' + 2) * n - m := by
            have h : (j'' + 2) * n = (j'' + 1) * n + n := by
              have := Nat.add_mul (j'' + 1) 1 n; simpa only [Nat.one_mul] using this
            omega
          have h3 : ((j'' + 1) * n) ^ n < ((j'' + 2) * n - m) ^ n := nat_pow_lt_pow_left h2 (by omega)
          rw [Nat.mul_pow] at h3
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) h3
    apply R.floor_unique
    · have hle := R.neg_le_neg ((ratRoot_le_nat_iff (by omega) (by omega) (by omega)).mpr hineq)
      rwa [r_neg_ofNat] at hle
    · have hlt := R.neg_lt_neg ((ratRoot_gt_nat_iff (by omega) (by omega) (by omega)).mpr hlow)
      rw [r_neg_ofNat] at hlt
      have heq : -((j - 1 : Nat) : Int) = -(j : Int) + 1 := by omega
      rwa [heq] at hlt
  exact ⟨x, hsol.2, hfl, hsol.1⟩

/-! ### Bonus: Correction to Smarandache's Case (5) (`y = 2`) -/

/-- Smarandache (p. 31, Case 5) claimed that for `y = 2`, the only solutions to `x^2 - ⌊x⌋ = 2`
    are `x₁ = √3` and `x₂ = -1`. In fact `x₃ = 2` is a third real solution (`2^2 - ⌊2⌋ = 4 - 2 = 2`). -/
theorem case5_missing_solution_two :
    R.pow (R.ofNat 2) 2 = R.add (R.ofInt (R.floor (R.ofNat 2))) (R.ofNat 2) := by
  have hfl : R.floor (R.ofNat 2) = 2 :=
    R.floor_unique (R.le_refl _) (R.ofRat_lt.mpr (Q.ofNat_lt.mpr (by decide : 2 < 3)))
  rw [hfl, r_ofNat_pow]
  unfold R.ofNat R.ofInt
  rw [R.ofRat_add]
  congr 1

end SmarandacheP34

#print axioms SmarandacheP34.zero_not_sol
#print axioms SmarandacheP34.sol_pos_gt_two
#print axioms SmarandacheP34.sol_pos_between_one_and_two
#print axioms SmarandacheP34.sol_pos_between_one_and_two_initial_segment
#print axioms SmarandacheP34.sol_pos_unbounded
#print axioms SmarandacheP34.sol_pos_between_zero_and_one
#print axioms SmarandacheP34.sol_pos_neg_exp
#print axioms SmarandacheP34.sol_pos_neg_exp_witness_exists
#print axioms SmarandacheP34.sol_pos_neg_exp_witness_empty
#print axioms SmarandacheP34.sol_neg_even_den
#print axioms SmarandacheP34.sol_neg_neg_exp_even
#print axioms SmarandacheP34.sol_neg_neg_exp_odd
#print axioms SmarandacheP34.sol_neg_pos_even_lt_one
#print axioms SmarandacheP34.sol_neg_pos_even_one_two
#print axioms SmarandacheP34.sol_neg_pos_even_two_three
#print axioms SmarandacheP34.sol_neg_pos_even_gt_three
#print axioms SmarandacheP34.sol_neg_pos_odd_gt_one
#print axioms SmarandacheP34.sol_neg_pos_odd_zero_one
#print axioms SmarandacheP34.sol_neg_pos_odd_zero_one_initial_segment
#print axioms SmarandacheP34.sol_neg_unbounded
#print axioms SmarandacheP34.case5_missing_solution_two

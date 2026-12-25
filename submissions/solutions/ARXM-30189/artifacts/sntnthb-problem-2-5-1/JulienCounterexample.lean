/-
  Disproof of Antoine Julien's Open Problem 2.5.1 (arXiv:1604.06280):
  "Is it the case that for an aperiodic, repetitive tiling of dimension d,
   if p(n) = O(n^d), then rk(H*(Omega, Q)) < infinity?"

  We construct an explicit two-dimensional unit-square tiling (Z^2-subshift
  over Bool x Bool) T(x, y) = (Y(y), T0(x, y)) and prove:
    1. Every configuration in the hull X = closure(orbit(T)) is totally aperiodic.
    2. T is repetitive (its hull X is minimal).
    3. The n x n patch complexity satisfies p_T(n) <= 10 * n^2 for all n >= R 2
       (and hence p_T(n) = O(n^2) for all n >= 1).
    4. The rational top-degree cohomology H^2(Z^2, C_lc(X, Q)) = C_lc(X, Q) /
       ((T1 - I) C_lc(X, Q) + (T2 - I) C_lc(X, Q)) has infinite dimension over Q.
-/

namespace JulienCounterexample

/-! ## Section 1: Exact Parameters and Growth/Divisibility Lemmas -/

def mParam (k : Nat) : Nat := k + 1

def aParam (k : Nat) : Nat := 2 ^ k

def QParam : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 =>
    let qPrev := QParam (k + 1)
    let rPrev := 6 * (mParam (k + 3)) ^ 2 * aParam (k + 2) * qPrev
    100 * 4 ^ (k + 2) * rPrev

def RParam (k : Nat) : Nat :=
  6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) * QParam k

theorem QParam_succ (k : Nat) (hk : 1 ≤ k) :
    QParam (k + 1) = 100 * 4 ^ (k + 1) * RParam k := by
  cases k with
  | zero => contradiction
  | succ k' => rfl

theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem pow4_pos (k : Nat) : 0 < 4 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem aParam_pos (k : Nat) : 0 < aParam k := pow2_pos k

theorem aParam_succ (k : Nat) : aParam (k + 1) = 2 * aParam k := by
  simp only [aParam, Nat.pow_succ]
  omega

theorem aParam_dvd_mono {i j : Nat} (h : i ≤ j) : aParam i ∣ aParam j := by
  have hsub : j = i + (j - i) := (Nat.add_sub_of_le h).symm
  rw [hsub]
  exact ⟨2 ^ (j - i), by simp [aParam, Nat.pow_add]⟩

theorem aParam_le_mono {i j : Nat} (h : i ≤ j) : aParam i ≤ aParam j :=
  Nat.le_of_dvd (aParam_pos j) (aParam_dvd_mono h)

theorem aParam_lt_mono {i j : Nat} (h : i < j) : aParam i < aParam j := by
  have h1 : aParam (i + 1) ≤ aParam j := aParam_le_mono h
  have h2 : aParam (i + 1) = 2 * aParam i := aParam_succ i
  have h3 : 0 < aParam i := aParam_pos i
  omega

theorem mParam_pos (k : Nat) : 0 < mParam k := by
  simp [mParam]

theorem RParam_mult_pos (k : Nat) :
    0 < 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := by
  have h1 : 0 < (mParam (k + 2)) ^ 2 := by
    simp [mParam, Nat.pow_succ]
  have h2 : 0 < aParam (k + 1) := aParam_pos (k + 1)
  exact Nat.mul_pos (Nat.mul_pos (by decide) h1) h2

theorem QParam_pos (k : Nat) : 0 < QParam k := by
  induction k with
  | zero => decide
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      rw [QParam_succ (k' + 1) (by omega)]
      have h1 : 0 < 100 * 4 ^ (k' + 2) := Nat.mul_pos (by decide) (pow4_pos _)
      have h2 : 0 < RParam (k' + 1) := Nat.mul_pos (RParam_mult_pos _) ih
      exact Nat.mul_pos h1 h2

theorem RParam_pos (k : Nat) : 0 < RParam k :=
  Nat.mul_pos (RParam_mult_pos k) (QParam_pos k)

theorem QParam_dvd_RParam (k : Nat) : QParam k ∣ RParam k :=
  ⟨6 * (mParam (k + 2)) ^ 2 * aParam (k + 1), by simp [RParam, Nat.mul_comm]⟩

theorem RParam_dvd_QParam_succ (k : Nat) (hk : 1 ≤ k) : RParam k ∣ QParam (k + 1) := by
  rw [QParam_succ k hk]
  exact ⟨100 * 4 ^ (k + 1), Nat.mul_comm _ _⟩

theorem QParam_dvd_succ (k : Nat) : QParam k ∣ QParam (k + 1) := by
  cases k with
  | zero => exact ⟨2, by decide⟩
  | succ k' => exact Nat.dvd_trans (QParam_dvd_RParam (k' + 1)) (RParam_dvd_QParam_succ (k' + 1) (by omega))

theorem QParam_dvd_mono {i j : Nat} (h : i ≤ j) : QParam i ∣ QParam j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact Nat.dvd_refl _
  | succ j ih =>
    by_cases hij : i ≤ j
    · exact Nat.dvd_trans (ih hij) (QParam_dvd_succ j)
    · have : i = j + 1 := by omega
      subst this; exact Nat.dvd_refl _

theorem RParam_ge_mul_QParam (k : Nat) :
    6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) * QParam k = RParam k := rfl

theorem mParam_mul_QParam_le_RParam (k : Nat) : mParam k * QParam k ≤ RParam k := by
  unfold RParam
  apply Nat.mul_le_mul_right
  have hm : mParam k ≤ mParam (k + 2) := by simp [mParam]
  have h1 : mParam (k + 2) ≤ (mParam (k + 2)) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (mParam_pos _)
  have h2 : 1 ≤ aParam (k + 1) := aParam_pos (k + 1)
  have h3 : (mParam (k + 2)) ^ 2 ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := by
    have ha : (mParam (k + 2)) ^ 2 ≤ 6 * (mParam (k + 2)) ^ 2 := by omega
    calc (mParam (k + 2)) ^ 2
        ≤ 6 * (mParam (k + 2)) ^ 2 := ha
      _ = 6 * (mParam (k + 2)) ^ 2 * 1 := (Nat.mul_one _).symm
      _ ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := Nat.mul_le_mul_left _ h2
  exact Nat.le_trans (Nat.le_trans hm h1) h3

theorem two_mul_QParam_le_RParam (k : Nat) : 2 * QParam k ≤ RParam k := by
  unfold RParam
  apply Nat.mul_le_mul_right
  have h1 : 1 ≤ (mParam (k + 2)) ^ 2 := by
    rw [Nat.pow_two]
    exact Nat.mul_pos (mParam_pos _) (mParam_pos _)
  have h2 : 1 ≤ aParam (k + 1) := aParam_pos (k + 1)
  have h3 : 6 ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := by
    calc 6 = 6 * 1 * 1 := by decide
      _ ≤ 6 * (mParam (k + 2)) ^ 2 * 1 := Nat.mul_le_mul_right 1 (Nat.mul_le_mul_left 6 h1)
      _ ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := Nat.mul_le_mul_left _ h2
  omega

theorem QParam_lt_RParam (k : Nat) : QParam k < RParam k := by
  have h1 := two_mul_QParam_le_RParam k
  have h2 := QParam_pos k
  omega

theorem RParam_lt_QParam_succ (k : Nat) (hk : 1 ≤ k) : RParam k < QParam (k + 1) := by
  rw [QParam_succ k hk]
  have h1 : 1 ≤ 4 ^ (k + 1) := pow4_pos (k + 1)
  have h2 : 100 ≤ 100 * 4 ^ (k + 1) := by omega
  have h3 := RParam_pos k
  calc RParam k = 1 * RParam k := (Nat.one_mul _).symm
    _ < 100 * 4 ^ (k + 1) * RParam k := Nat.mul_lt_mul_of_pos_right (by omega) h3

theorem QParam_lt_succ (k : Nat) : QParam k < QParam (k + 1) := by
  cases k with
  | zero => decide
  | succ k' => exact Nat.lt_trans (QParam_lt_RParam (k' + 1)) (RParam_lt_QParam_succ (k' + 1) (by omega))

theorem QParam_lt_mono {i j : Nat} (h : i < j) : QParam i < QParam j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hij : i < j
    · exact Nat.lt_trans (ih hij) (QParam_lt_succ j)
    · have : i = j := by omega
      subst this; exact QParam_lt_succ i

theorem QParam_le_mono {i j : Nat} (h : i ≤ j) : QParam i ≤ QParam j := by
  by_cases hlt : i < j
  · exact Nat.le_of_lt (QParam_lt_mono hlt)
  · have : i = j := by omega
    subst this; exact Nat.le_refl _

theorem RParam_lt_succ (k : Nat) (hk : 1 ≤ k) : RParam k < RParam (k + 1) :=
  Nat.lt_trans (RParam_lt_QParam_succ k hk) (QParam_lt_RParam (k + 1))

theorem QParam_ge_id (k : Nat) : k < QParam k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hlt := QParam_lt_succ k
    omega

theorem RParam_ge_id (k : Nat) : k < RParam k :=
  Nat.lt_trans (QParam_ge_id k) (QParam_lt_RParam k)

/-- Number of Q_k-blocks in F_k = (W_{k,1})^{rBlocks k}. -/
def rBlocks (k : Nat) : Nat := 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1)

/-- Number of Q_k-blocks in a Q_{k+1}-block (for k >= 1). -/
def totalBlocks (k : Nat) : Nat := 100 * 4 ^ (k + 1) * rBlocks k

/-- Number of Q_k-blocks in the transition zone (prefix F_k + W_{k,1}..W_{k,k+1} + suffix F_k). -/
def transBlocks (k : Nat) : Nat := 2 * rBlocks k + mParam k

/-- Number of Q_k-blocks in the main body of W_{k+1, j}. -/
def mainBlocks (k : Nat) : Nat := totalBlocks k - transBlocks k

theorem rBlocks_mul_QParam (k : Nat) : rBlocks k * QParam k = RParam k := rfl

theorem totalBlocks_mul_QParam (k : Nat) (hk : 1 ≤ k) :
    totalBlocks k * QParam k = QParam (k + 1) := by
  rw [QParam_succ k hk, totalBlocks, RParam, rBlocks, Nat.mul_assoc]

theorem mParam_le_rBlocks (k : Nat) : mParam k ≤ rBlocks k := by
  have h := mParam_mul_QParam_le_RParam k
  rw [← rBlocks_mul_QParam] at h
  exact Nat.le_of_mul_le_mul_right h (QParam_pos k)

theorem two_le_rBlocks (k : Nat) : 2 ≤ rBlocks k := by
  have h := two_mul_QParam_le_RParam k
  rw [← rBlocks_mul_QParam] at h
  exact Nat.le_of_mul_le_mul_right h (QParam_pos k)

theorem transBlocks_le_three_rBlocks (k : Nat) : transBlocks k ≤ 3 * rBlocks k := by
  unfold transBlocks
  have := mParam_le_rBlocks k
  omega

theorem transBlocks_lt_totalBlocks (k : Nat) : transBlocks k < totalBlocks k := by
  have h1 := transBlocks_le_three_rBlocks k
  have h2 : 1 ≤ 4 ^ (k + 1) := pow4_pos (k + 1)
  have h3 : 2 ≤ rBlocks k := two_le_rBlocks k
  unfold totalBlocks
  have h4 : 100 * rBlocks k ≤ 100 * 4 ^ (k + 1) * rBlocks k := by
    apply Nat.mul_le_mul_right
    exact Nat.le_mul_of_pos_right 100 h2
  omega

/-- Key bound: transBlocks k * (25 * 4^k) <= totalBlocks k. -/
theorem eps_bound (k : Nat) : transBlocks k * (25 * 4 ^ k) ≤ totalBlocks k := by
  have h1 : transBlocks k ≤ 3 * rBlocks k := transBlocks_le_three_rBlocks k
  have h2 : transBlocks k * (25 * 4 ^ k) ≤ (3 * rBlocks k) * (25 * 4 ^ k) :=
    Nat.mul_le_mul_right _ h1
  have h3 : (3 * rBlocks k) * (25 * 4 ^ k) = 75 * 4 ^ k * rBlocks k := by
    rw [Nat.mul_comm (3 * rBlocks k), Nat.mul_assoc]
    have : 25 * 4 ^ k * (3 * rBlocks k) = 75 * 4 ^ k * rBlocks k := by
      have ha : 25 * 4 ^ k * 3 = 75 * 4 ^ k := by
        rw [Nat.mul_comm (25 * 4 ^ k) 3, ← Nat.mul_assoc]
      rw [← Nat.mul_assoc, ha]
    rw [← Nat.mul_assoc]; exact this
  have h4 : totalBlocks k = 400 * 4 ^ k * rBlocks k := by
    unfold totalBlocks
    rw [Nat.pow_succ]
    have : 100 * (4 ^ k * 4) = 400 * 4 ^ k := by
      rw [Nat.mul_comm (4 ^ k) 4, ← Nat.mul_assoc]
    rw [this]
  rw [h4]
  calc transBlocks k * (25 * 4 ^ k)
      ≤ 75 * 4 ^ k * rBlocks k := by rw [← h3]; exact h2
    _ ≤ 400 * 4 ^ k * rBlocks k := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        decide

/-! ## Section 2: The 1D Hierarchical Block System W and Infinite Sequence Y -/

/-- For stage k >= 1 and stage-(k+1) block index j (1 <= j <= k+2),
    subType k j s is the stage-k block index (in {1, ..., k+1}) at offset s < totalBlocks k. -/
def subType (k j s : Nat) : Nat :=
  if s < rBlocks k then 1
  else if s < rBlocks k + mParam k then (s - rBlocks k) + 1
  else if s < totalBlocks k - rBlocks k then
    if j ≤ mParam k then j
    else
      let t := s - (rBlocks k + mParam k)
      let qRep := mainBlocks k / mParam k
      if t < qRep * mParam k then
        if t % mParam k < k then 1 else 2
      else 1
  else 1

theorem subType_prefix (k j s : Nat) (hs : s < rBlocks k) :
    subType k j s = 1 := by
  unfold subType
  simp [hs]

theorem subType_suffix (k j s : Nat) (hs : totalBlocks k - rBlocks k ≤ s) :
    subType k j s = 1 := by
  have h1 : transBlocks k < totalBlocks k := transBlocks_lt_totalBlocks k
  have h2 : rBlocks k + mParam k ≤ totalBlocks k - rBlocks k := by
    unfold transBlocks at h1; omega
  have h3 : ¬ (s < rBlocks k) := by omega
  have h4 : ¬ (s < rBlocks k + mParam k) := by omega
  have h5 : ¬ (s < totalBlocks k - rBlocks k) := by omega
  unfold subType
  simp [h3, h4, h5]

theorem subType_trans (k j s : Nat) (h1 : rBlocks k ≤ s) (h2 : s < rBlocks k + mParam k) :
    subType k j s = (s - rBlocks k) + 1 := by
  unfold subType
  have hn1 : ¬ (s < rBlocks k) := by omega
  simp [hn1, h2]

theorem subType_bounds (k j s : Nat) (hk : 1 ≤ k) (hj1 : 1 ≤ j) :
    1 ≤ subType k j s ∧ subType k j s ≤ mParam k := by
  unfold subType
  split
  · exact ⟨Nat.le_refl 1, by simp [mParam]⟩
  · split
    · rename_i h1 h2
      exact ⟨by omega, by unfold mParam at *; omega⟩
    · split
      · split
        · rename_i hjle
          exact ⟨hj1, hjle⟩
        · dsimp only
          split
          · split
            · exact ⟨Nat.le_refl 1, by simp [mParam]⟩
            · exact ⟨by omega, by simp [mParam]; omega⟩
          · exact ⟨Nat.le_refl 1, by simp [mParam]⟩
      · exact ⟨Nat.le_refl 1, by simp [mParam]⟩

/-- Stage-k block W_{k, j} evaluated at position pos (periodic mod QParam k). -/
def W : Nat → Nat → Nat → Bool
  | 0, _, _ => false
  | 1, j, _ => if j = 1 then false else true
  | k + 2, j, pos =>
    let s := (pos / QParam (k + 1)) % totalBlocks (k + 1)
    let r := pos % QParam (k + 1)
    W (k + 1) (subType (k + 1) j s) r

theorem W_succ (k j pos : Nat) (hk : 1 ≤ k) :
    W (k + 1) j pos =
      W k (subType k j ((pos / QParam k) % totalBlocks k)) (pos % QParam k) := by
  cases k with
  | zero => omega
  | succ k' => rfl

theorem W_mod (k j pos : Nat) (hk : 1 ≤ k) :
    W k j (pos % QParam k) = W k j pos := by
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero => rfl
    | succ k'' =>
      rw [W_succ (k'' + 1) j (pos % QParam (k'' + 2)) (by omega)]
      rw [W_succ (k'' + 1) j pos (by omega)]
      have hQ : QParam (k'' + 2) = totalBlocks (k'' + 1) * QParam (k'' + 1) :=
        (totalBlocks_mul_QParam (k'' + 1) (by omega)).symm
      have hposQ : 0 < QParam (k'' + 1) := QParam_pos (k'' + 1)
      have hposT : 0 < totalBlocks (k'' + 1) := by
        have := transBlocks_lt_totalBlocks (k'' + 1); omega
      have hrem : (pos % QParam (k'' + 2)) % QParam (k'' + 1) = pos % QParam (k'' + 1) := by
        rw [hQ, Nat.mul_comm]
        exact Nat.mod_mul_right_mod pos (QParam (k'' + 1)) (totalBlocks (k'' + 1))
      have hdiv : ((pos % QParam (k'' + 2)) / QParam (k'' + 1)) % totalBlocks (k'' + 1) =
                  (pos / QParam (k'' + 1)) % totalBlocks (k'' + 1) := by
        rw [hQ, Nat.mul_comm]
        have h1 : pos % (QParam (k'' + 1) * totalBlocks (k'' + 1)) / QParam (k'' + 1) =
                  (pos / QParam (k'' + 1)) % totalBlocks (k'' + 1) := by
          rw [Nat.mod_mul_right_div_self]
        rw [h1, Nat.mod_mod]
      rw [hrem, hdiv]

theorem W_prefix_eq (k j pos : Nat) (hk : 1 ≤ k) (hpos : pos < RParam k) :
    W (k + 1) j pos = W k 1 (pos % QParam k) := by
  rw [W_succ k j pos hk]
  have hs : pos / QParam k < rBlocks k := by
    rw [Nat.div_lt_iff_lt_mul (QParam_pos k)]
    rw [rBlocks_mul_QParam]
    exact hpos
  have hltT : rBlocks k < totalBlocks k := by
    have h1 := transBlocks_lt_totalBlocks k
    unfold transBlocks at h1; omega
  have hmod : (pos / QParam k) % totalBlocks k = pos / QParam k :=
    Nat.mod_eq_of_lt (Nat.lt_trans hs hltT)
  rw [hmod, subType_prefix k j (pos / QParam k) hs]

theorem W_suffix_eq (k j pos : Nat) (hk : 1 ≤ k)
    (h1 : QParam (k + 1) - RParam k ≤ pos) (h2 : pos < QParam (k + 1)) :
    W (k + 1) j pos = W k 1 (pos % QParam k) := by
  rw [W_succ k j pos hk]
  have hQ : QParam (k + 1) = totalBlocks k * QParam k :=
    (totalBlocks_mul_QParam k hk).symm
  have hR : RParam k = rBlocks k * QParam k := (rBlocks_mul_QParam k).symm
  have hposQ : 0 < QParam k := QParam_pos k
  have hs_lt : pos / QParam k < totalBlocks k := by
    rw [Nat.div_lt_iff_lt_mul hposQ, ← hQ]
    exact h2
  have hs_ge : totalBlocks k - rBlocks k ≤ pos / QParam k := by
    have hsub : (totalBlocks k - rBlocks k) * QParam k = QParam (k + 1) - RParam k := by
      rw [Nat.mul_sub_right_distrib, ← hQ, ← hR]
    rw [← hsub] at h1
    exact (Nat.le_div_iff_mul_le hposQ).mpr h1
  rw [Nat.mod_eq_of_lt hs_lt, subType_suffix k j (pos / QParam k) hs_ge]

theorem W_prefix_one (k pos : Nat) (hk : 1 ≤ k) (hpos : pos < QParam k) :
    W (k + 1) 1 pos = W k 1 pos := by
  rw [W_prefix_eq k 1 pos hk (Nat.lt_trans hpos (QParam_lt_RParam k))]
  rw [Nat.mod_eq_of_lt hpos]

theorem W_suffix_one (k d : Nat) (hk : 1 ≤ k) (hd1 : 1 ≤ d) (hd2 : d ≤ QParam k) :
    W (k + 1) 1 (QParam (k + 1) - d) = W k 1 (QParam k - d) := by
  have hQlt : QParam k < RParam k := QParam_lt_RParam k
  have hRlt : RParam k < QParam (k + 1) := RParam_lt_QParam_succ k hk
  have h1 : QParam (k + 1) - RParam k ≤ QParam (k + 1) - d := by omega
  have h2 : QParam (k + 1) - d < QParam (k + 1) := by omega
  rw [W_suffix_eq k 1 (QParam (k + 1) - d) hk h1 h2]
  have hdvd : QParam k ∣ QParam (k + 1) := QParam_dvd_succ k
  rcases hdvd with ⟨c, hc⟩
  have hc_pos : 1 ≤ c := by
    have hqp := QParam_pos (k + 1)
    cases c with
    | zero => simp at hc; omega
    | succ c' => omega
  have hmod : (QParam (k + 1) - d) % QParam k = QParam k - d := by
    rw [hc]
    have hsplit : QParam k * c - d = QParam k * (c - 1) + (QParam k - d) := by
      have : QParam k * c = QParam k * (c - 1) + QParam k := by
        cases c with
        | zero => omega
        | succ c' => simp [Nat.mul_succ]
      omega
    rw [hsplit, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hmod]

/-- The infinite 1D sequence Y : Int -> Bool defined as the direct limit of W_{k, 1} centered at 0. -/
def Y (y : Int) : Bool :=
  let k := y.natAbs + 1
  if 0 ≤ y then W k 1 y.toNat
  else W k 1 (QParam k - y.natAbs)

theorem W_prefix_one_iter (k1 k2 pos : Nat) (hk1 : 1 ≤ k1) (hle : k1 ≤ k2) (hpos : pos < QParam k1) :
    W k2 1 pos = W k1 1 pos := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; rfl
    · have hle' : k1 ≤ k2 := by omega
      have hpos' : pos < QParam k2 := Nat.lt_of_lt_of_le hpos (QParam_le_mono hle')
      rw [W_prefix_one k2 pos (by omega) hpos', ih hle']

theorem W_suffix_one_iter (k1 k2 d : Nat) (hk1 : 1 ≤ k1) (hle : k1 ≤ k2)
    (hd1 : 1 ≤ d) (hd2 : d ≤ QParam k1) :
    W k2 1 (QParam k2 - d) = W k1 1 (QParam k1 - d) := by
  induction k2 with
  | zero => omega
  | succ k2 ih =>
    by_cases heq : k1 = k2 + 1
    · subst heq; rfl
    · have hle' : k1 ≤ k2 := by omega
      have hd2' : d ≤ QParam k2 := Nat.le_trans hd2 (QParam_le_mono hle')
      rw [W_suffix_one k2 d (by omega) hd1 hd2', ih hle']

theorem Y_eq_W_nonneg (k : Nat) (y : Int) (hk : 1 ≤ k) (hy0 : 0 ≤ y) (hyk : y < QParam k) :
    Y y = W k 1 y.toNat := by
  unfold Y
  simp only [hy0, ↓reduceIte]
  have h1 : y.toNat < QParam k := by omega
  have h2 : y.toNat < QParam (y.natAbs + 1) := by
    have := QParam_ge_id (y.natAbs + 1); omega
  by_cases hle : k ≤ y.natAbs + 1
  · exact W_prefix_one_iter k (y.natAbs + 1) y.toNat hk hle h1
  · exact (W_prefix_one_iter (y.natAbs + 1) k y.toNat (by omega) (by omega) h2).symm

theorem Y_eq_W_neg (k : Nat) (y : Int) (hk : 1 ≤ k) (hy0 : y < 0) (hyk : -(QParam k : Int) ≤ y) :
    Y y = W k 1 (QParam k - y.natAbs) := by
  unfold Y
  have hnot : ¬ (0 ≤ y) := by omega
  simp only [hnot, ↓reduceIte]
  have hd1 : 1 ≤ y.natAbs := by omega
  have hd2 : y.natAbs ≤ QParam k := by omega
  have hd3 : y.natAbs ≤ QParam (y.natAbs + 1) := by
    have := QParam_ge_id (y.natAbs + 1); omega
  by_cases hle : k ≤ y.natAbs + 1
  · exact W_suffix_one_iter k (y.natAbs + 1) y.natAbs hk hle hd1 hd2
  · exact (W_suffix_one_iter (y.natAbs + 1) k y.natAbs (by omega) (by omega) hd1 hd3).symm

/-- Unified evaluation of Y on [-QParam k, QParam k):
    Y y = W k 1 ((y % (QParam k : Int)).toNat). -/
theorem Y_eq_W_window (k : Nat) (y : Int) (hk : 1 ≤ k)
    (hlo : -(QParam k : Int) ≤ y) (hhi : y < QParam k) :
    Y y = W k 1 ((y % (QParam k : Int)).toNat) := by
  by_cases hy0 : 0 ≤ y
  · rw [Y_eq_W_nonneg k y hk hy0 hhi]
    have hem : y % (QParam k : Int) = y := Int.emod_eq_of_lt hy0 hhi
    rw [hem]
  · have hyneg : y < 0 := by omega
    rw [Y_eq_W_neg k y hk hyneg hlo]
    have hem : (y % (QParam k : Int)).toNat = QParam k - y.natAbs := by
      have h1 : 0 ≤ y + (QParam k : Int) := by omega
      have h2 : y + (QParam k : Int) < (QParam k : Int) := by omega
      have h3 : (y + (QParam k : Int)) % (QParam k : Int) = y % (QParam k : Int) :=
        Int.add_emod_right y (QParam k : Int)
      rw [← h3, Int.emod_eq_of_lt h1 h2]
      omega
    rw [hem]

/-- Recursive descent of block types from stage K down to stage k. -/
def descendType : Nat → Nat → Nat → Nat → Nat
  | _, 0, j, _ => j
  | k, d + 1, j, pos =>
    let stage := k + d
    let s := (pos / QParam stage) % totalBlocks stage
    let r := pos % QParam stage
    descendType k d (subType stage j s) r

theorem descendType_bounds (k d j pos : Nat) (hk : 1 ≤ k) (hj1 : 1 ≤ j) (hj2 : j ≤ mParam (k + d)) :
    1 ≤ descendType k d j pos ∧ descendType k d j pos ≤ mParam k := by
  induction d generalizing j pos with
  | zero => exact ⟨hj1, hj2⟩
  | succ d ih =>
    unfold descendType
    have hsb := subType_bounds (k + d) j ((pos / QParam (k + d)) % totalBlocks (k + d)) (by omega) hj1
    exact ih (subType (k + d) j ((pos / QParam (k + d)) % totalBlocks (k + d))) (pos % QParam (k + d)) hsb.1 hsb.2

theorem W_descend (k d j pos : Nat) (hk : 1 ≤ k) :
    W (k + d) j pos = W k (descendType k d j pos) (pos % QParam k) := by
  induction d generalizing j pos with
  | zero =>
    simp only [Nat.add_zero, descendType]
    exact (W_mod k j pos hk).symm
  | succ d ih =>
    have hstage : k + (d + 1) = (k + d) + 1 := by omega
    rw [hstage, W_succ (k + d) j pos (by omega)]
    rw [ih (subType (k + d) j ((pos / QParam (k + d)) % totalBlocks (k + d))) (pos % QParam (k + d))]
    have hmod : (pos % QParam (k + d)) % QParam k = pos % QParam k := by
      rcases QParam_dvd_mono (show k ≤ k + d by omega) with ⟨c, hc⟩
      rw [hc]
      exact Nat.mod_mul_right_mod pos (QParam k) c
    rw [hmod]
    rfl

/-- Every Q_k-block of Y is one of W_{k, 1}, ..., W_{k, k+1}:
    for any k >= 1 and any block index m : Int, there exists j in [1, mParam k]
    such that Y(m * Q_k + r) = W k j r for all 0 <= r < Q_k. -/
theorem Y_block_decomp (k : Nat) (m : Int) (hk : 1 ≤ k) :
    ∃ j : Nat, 1 ≤ j ∧ j ≤ mParam k ∧
      ∀ r : Nat, r < QParam k → Y (m * (QParam k : Int) + (r : Int)) = W k j r := by
  let d := m.natAbs * QParam k + QParam k + 1
  let K := k + d
  have hQbig : (m.natAbs + 1) * QParam k < QParam K := by
    have h1 := QParam_ge_id K
    have h2 : (m.natAbs + 1) * QParam k = m.natAbs * QParam k + QParam k := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hQbig_int : ((m.natAbs : Int) + 1) * (QParam k : Int) < (QParam K : Int) := by
    have h1 : (((m.natAbs + 1) * QParam k : Nat) : Int) < (QParam K : Int) := Int.ofNat_lt.mpr hQbig
    have h2 : (((m.natAbs + 1) * QParam k : Nat) : Int) = ((m.natAbs : Int) + 1) * (QParam k : Int) := by
      rw [Int.natCast_mul, Int.natCast_add]; rfl
    omega
  have hQbig_split : (m.natAbs : Int) * (QParam k : Int) + (QParam k : Int) < (QParam K : Int) := by
    have : ((m.natAbs : Int) + 1) * (QParam k : Int) = (m.natAbs : Int) * (QParam k : Int) + (QParam k : Int) := by
      rw [Int.add_mul, Int.one_mul]
    omega
  let basePos : Nat := ((m * (QParam k : Int)) % (QParam K : Int)).toNat
  have hdvd : QParam k ∣ QParam K := QParam_dvd_mono (show k ≤ K by omega)
  have hposK : (0 : Int) < (QParam K : Int) := by have := QParam_pos K; omega
  have hnn_mod : 0 ≤ (m * (QParam k : Int)) % (QParam K : Int) :=
    Int.emod_nonneg (m * (QParam k : Int)) (by omega)
  have hlt_mod : (m * (QParam k : Int)) % (QParam K : Int) < (QParam K : Int) :=
    Int.emod_lt_of_pos (m * (QParam k : Int)) hposK
  have hbase_eq : (basePos : Int) = (m * (QParam k : Int)) % (QParam K : Int) := by
    exact Int.toNat_of_nonneg hnn_mod
  have hbase_lt : basePos < QParam K := by omega
  have hbase_dvd : QParam k ∣ basePos := by
    rcases hdvd with ⟨c, hc⟩
    have hdvdI : (QParam k : Int) ∣ (m * (QParam k : Int)) % (QParam K : Int) := by
      have hdiv_eq := Int.emod_add_mul_ediv (m * (QParam k : Int)) (QParam K : Int)
      have hdk1 : (QParam k : Int) ∣ m * (QParam k : Int) := ⟨m, by rw [Int.mul_comm]⟩
      have hdk2 : (QParam k : Int) ∣ (QParam K : Int) * (m * (QParam k : Int) / (QParam K : Int)) := by
        have hkc : (QParam K : Int) = (QParam k : Int) * (c : Int) := by
          rw [hc]; exact Int.natCast_mul _ _
        rw [hkc, Int.mul_assoc]
        exact ⟨(c : Int) * (m * (QParam k : Int) / ((QParam k : Int) * (c : Int))), rfl⟩
      have hsub : (m * (QParam k : Int)) % (QParam K : Int) =
          m * (QParam k : Int) - (QParam K : Int) * (m * (QParam k : Int) / (QParam K : Int)) := by
        omega
      rw [hsub]
      exact Int.dvd_sub hdk1 hdk2
    rw [← hbase_eq] at hdvdI
    exact Int.ofNat_dvd.mp hdvdI
  refine ⟨descendType k d 1 basePos, ?_, ?_, ?_⟩
  · exact (descendType_bounds k d 1 basePos hk (Nat.le_refl 1) (by simp [mParam])).1
  · exact (descendType_bounds k d 1 basePos hk (Nat.le_refl 1) (by simp [mParam])).2
  · intro r hr
    have hqnn : (0 : Int) ≤ (QParam k : Int) := by omega
    have hlo : -(QParam K : Int) ≤ m * (QParam k : Int) + (r : Int) := by
      have hma : -(m.natAbs : Int) ≤ m := by omega
      have hm1 : -(m.natAbs : Int) * (QParam k : Int) ≤ m * (QParam k : Int) :=
        Int.mul_le_mul_of_nonneg_right hma hqnn
      have hneg : -(m.natAbs : Int) * (QParam k : Int) = -((m.natAbs : Int) * (QParam k : Int)) :=
        Int.neg_mul _ _
      omega
    have hhi : m * (QParam k : Int) + (r : Int) < (QParam K : Int) := by
      have h1 : m ≤ (m.natAbs : Int) := by omega
      have hm1 : m * (QParam k : Int) ≤ (m.natAbs : Int) * (QParam k : Int) :=
        Int.mul_le_mul_of_nonneg_right h1 hqnn
      omega
    rw [Y_eq_W_window K (m * (QParam k : Int) + (r : Int)) (by omega) hlo hhi]
    have hpos_eq : ((m * (QParam k : Int) + (r : Int)) % (QParam K : Int)).toNat = basePos + r := by
      rcases hbase_dvd with ⟨b, hb⟩
      rcases hdvd with ⟨c, hc⟩
      have hlt_bc : b < c := by
        rw [hb, hc] at hbase_lt
        exact Nat.lt_of_mul_lt_mul_left hbase_lt
      have hsum_lt : basePos + r < QParam K := by
        rw [hb, hc]
        have : QParam k * b + QParam k ≤ QParam k * c := by
          rw [← Nat.mul_succ]
          exact Nat.mul_le_mul_left _ hlt_bc
        omega
      have hmod_add : (m * (QParam k : Int) + (r : Int)) % (QParam K : Int) = (basePos + r : Int) := by
        rw [Int.add_emod, ← hbase_eq, Int.emod_eq_of_lt (by omega : (0 : Int) ≤ (r : Int)) (by omega)]
        exact Int.emod_eq_of_lt (by omega) (by omega)
      rw [hmod_add]
      omega
    rw [hpos_eq]
    rw [W_descend k d 1 (basePos + r) hk]
    have hdesc_eq : descendType k d 1 (basePos + r) = descendType k d 1 basePos := by
      have hgen : ∀ (d' j' b' : Nat), QParam k ∣ b' → r < QParam k →
          descendType k d' j' (b' + r) = descendType k d' j' b' := by
        intro d'
        induction d' with
        | zero => intro _ _ _ _; rfl
        | succ d' ih =>
          intro j' b' hbd hr'
          unfold descendType
          have hstage_dvd : QParam k ∣ QParam (k + d') := QParam_dvd_mono (by omega)
          rcases hbd with ⟨q, hq⟩
          rcases hstage_dvd with ⟨c, hc⟩
          have hc_pos : 0 < c := by
            have := QParam_pos (k + d')
            cases c with
            | zero => simp at hc; omega
            | succ _ => omega
          have hdiv_eq : (b' + r) / QParam (k + d') = b' / QParam (k + d') := by
            rw [hq, hc]
            have h1 : QParam k * q + r = QParam k * c * (q / c) + (QParam k * (q % c) + r) := by
              have hdm := Nat.div_add_mod q c
              have hmul : QParam k * q = QParam k * (c * (q / c)) + QParam k * (q % c) := by
                rw [← Nat.mul_add, hdm]
              rw [hmul, Nat.mul_assoc]
              omega
            have h2 : QParam k * q = QParam k * c * (q / c) + QParam k * (q % c) := by
              have hdm := Nat.div_add_mod q c
              have hmul : QParam k * q = QParam k * (c * (q / c)) + QParam k * (q % c) := by
                rw [← Nat.mul_add, hdm]
              rw [hmul, Nat.mul_assoc]
            have hrem1 : QParam k * (q % c) + r < QParam k * c := by
              have hlt : q % c < c := Nat.mod_lt q hc_pos
              have : QParam k * (q % c) + QParam k ≤ QParam k * c := by
                rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hlt
              omega
            have hrem2 : QParam k * (q % c) < QParam k * c := by omega
            have hpos_kc : 0 < QParam k * c := Nat.mul_pos (QParam_pos k) hc_pos
            rw [h1, Nat.mul_add_div hpos_kc, Nat.div_eq_of_lt hrem1]
            rw [h2, Nat.mul_add_div hpos_kc, Nat.div_eq_of_lt hrem2]
          have hmod_eq : (b' + r) % QParam (k + d') = b' % QParam (k + d') + r := by
            have hdm1 := Nat.div_add_mod (b' + r) (QParam (k + d'))
            have hdm2 := Nat.div_add_mod b' (QParam (k + d'))
            rw [hdiv_eq] at hdm1
            omega
          have hmod_dvd : QParam k ∣ b' % QParam (k + d') := by
            have hdm2 := Nat.div_add_mod b' (QParam (k + d'))
            have hd1 : QParam k ∣ b' := ⟨q, hq⟩
            have hd2 : QParam k ∣ QParam (k + d') * (b' / QParam (k + d')) :=
              Nat.dvd_mul_right_of_dvd ⟨c, hc⟩ _
            have hsub : b' % QParam (k + d') = b' - QParam (k + d') * (b' / QParam (k + d')) := by omega
            rw [hsub]
            exact Nat.dvd_sub hd1 hd2
          dsimp only
          rw [hdiv_eq, hmod_eq]
          exact ih _ _ hmod_dvd hr'
      exact hgen d 1 basePos hbase_dvd hr
    rw [hdesc_eq]
    have hrem_eq : (basePos + r) % QParam k = r := by
      rcases hbase_dvd with ⟨b, hb⟩
      rw [hb, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt hr
    rw [hrem_eq]

/-- Fixed Buffer Theorem: around ANY multiple y* = M * Q_{k+1},
    Y(y* + t) = W k 1 ((t % Q_k).toNat) for all -R_k <= t < R_k. -/
theorem Y_fixed_buffer (k : Nat) (M t : Int) (hk : 1 ≤ k)
    (hlo : -(RParam k : Int) ≤ t) (hhi : t < RParam k) :
    Y (M * (QParam (k + 1) : Int) + t) = W k 1 ((t % (QParam k : Int)).toNat) := by
  by_cases ht0 : 0 ≤ t
  · rcases Y_block_decomp (k + 1) M (by omega) with ⟨j, _, _, hj⟩
    have ht_lt : t.toNat < QParam (k + 1) := by
      have := RParam_lt_QParam_succ k hk; omega
    have hteq : (t.toNat : Int) = t := by omega
    rw [← hteq, hj t.toNat ht_lt]
    rw [W_prefix_eq k j t.toNat hk (by omega)]
    have hmod : ((t.toNat : Int) % (QParam k : Int)).toNat = t.toNat % QParam k := by
      have h1 : (t.toNat : Int) % (QParam k : Int) = ((t.toNat % QParam k : Nat) : Int) := rfl
      rw [h1]; rfl
    rw [hmod]
  · rcases Y_block_decomp (k + 1) (M - 1) (by omega) with ⟨j, _, _, hj⟩
    let pos : Nat := QParam (k + 1) - t.natAbs
    have hRlt : RParam k < QParam (k + 1) := RParam_lt_QParam_succ k hk
    have hpos_lt : pos < QParam (k + 1) := by omega
    have hpos_ge : QParam (k + 1) - RParam k ≤ pos := by omega
    have hy_eq : M * (QParam (k + 1) : Int) + t = (M - 1) * (QParam (k + 1) : Int) + (pos : Int) := by
      have hsub : (M - 1) * (QParam (k + 1) : Int) = M * (QParam (k + 1) : Int) - (QParam (k + 1) : Int) := by
        rw [Int.sub_mul, Int.one_mul]
      omega
    rw [hy_eq, hj pos hpos_lt, W_suffix_eq k j pos hk hpos_ge hpos_lt]
    have hmod : pos % QParam k = (t % (QParam k : Int)).toNat := by
      have hdvd : QParam k ∣ QParam (k + 1) := QParam_dvd_succ k
      have h1 : (pos : Int) = (QParam (k + 1) : Int) + t := by omega
      have h2 : (pos : Int) % (QParam k : Int) = t % (QParam k : Int) := by
        rw [h1]
        rcases hdvd with ⟨c, hc⟩
        have hkc : (QParam (k + 1) : Int) = (c : Int) * (QParam k : Int) := by
          rw [hc, Nat.mul_comm]; exact Int.natCast_mul _ _
        rw [hkc, Int.mul_add_emod_self_right]
      have hnn := Int.emod_nonneg t (by have := QParam_pos k; omega : (QParam k : Int) ≠ 0)
      have h3 : ((pos % QParam k : Nat) : Int) = (pos : Int) % (QParam k : Int) := rfl
      omega
    rw [hmod]

/-! ## Section 3: The 2D Tiling T = (Y, T0) and Total Aperiodicity of the Hull -/

def vQAux (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if QParam (k + 1) ∣ n then k + 1 else vQAux n k

def vQ (y : Int) : Nat := vQAux y.natAbs y.natAbs

theorem vQAux_dvd (n b : Nat) : QParam (vQAux n b) ∣ n := by
  induction b with
  | zero => exact Nat.one_dvd n
  | succ b ih =>
    unfold vQAux
    split
    · assumption
    · exact ih

theorem vQ_dvd (y : Int) : QParam (vQ y) ∣ y.natAbs := vQAux_dvd y.natAbs y.natAbs

theorem vQAux_ge_of_dvd (n b j : Nat) (hjb : j ≤ b) (hd : QParam j ∣ n) :
    j ≤ vQAux n b := by
  induction b with
  | zero =>
    have : j = 0 := by omega
    subst this; exact Nat.zero_le _
  | succ b ih =>
    unfold vQAux
    split
    · exact hjb
    · rename_i hnd
      have hne : j ≠ b + 1 := by
        intro heq; subst heq; exact hnd hd
      exact ih (by omega)

theorem QParam_dvd_iff_le_vQ (y : Int) (hy : y ≠ 0) (j : Nat) :
    QParam j ∣ y.natAbs ↔ j ≤ vQ y := by
  constructor
  · intro hd
    have hjb : j ≤ y.natAbs := by
      have h1 : QParam j ≤ y.natAbs := Nat.le_of_dvd (by omega) hd
      have h2 := QParam_ge_id j
      omega
    exact vQAux_ge_of_dvd y.natAbs y.natAbs j hjb hd
  · intro hle
    exact Nat.dvd_trans (QParam_dvd_mono hle) (vQ_dvd y)

theorem vQ_add_mul_QParam (k : Nat) (M y : Int) (hy0 : y ≠ 0) (hnot : ¬ (QParam k ∣ y.natAbs)) :
    vQ (M * (QParam k : Int) + y) = vQ y := by
  have hsum_ne : M * (QParam k : Int) + y ≠ 0 := by
    intro heq
    have hd : (QParam k : Int) ∣ y := by
      have : y = (QParam k : Int) * (-M) := by
        rw [Int.mul_neg, Int.mul_comm]; omega
      exact ⟨-M, this⟩
    exact hnot (Int.ofNat_dvd_left.mp hd)
  have hv_lt : vQ y < k := Decidable.byContradiction fun hge => by
    have hle : k ≤ vQ y := by omega
    exact hnot ((QParam_dvd_iff_le_vQ y hy0 k).mpr hle)
  have hiff : ∀ j : Nat, j ≤ vQ (M * (QParam k : Int) + y) ↔ j ≤ vQ y := by
    intro j
    rw [← QParam_dvd_iff_le_vQ _ hsum_ne j, ← QParam_dvd_iff_le_vQ y hy0 j]
    by_cases hjk : j ≤ k
    · have hdvd : (QParam j : Int) ∣ (QParam k : Int) :=
        Int.ofNat_dvd.mpr (QParam_dvd_mono hjk)
      have hdm : (QParam j : Int) ∣ M * (QParam k : Int) :=
        Int.dvd_mul_of_dvd_right hdvd
      constructor
      · intro h
        have hI : (QParam j : Int) ∣ M * (QParam k : Int) + y := Int.ofNat_dvd_left.mpr h
        have hyI : (QParam j : Int) ∣ y := by
          have : y = (M * (QParam k : Int) + y) - M * (QParam k : Int) := by omega
          rw [this]; exact Int.dvd_sub hI hdm
        exact Int.ofNat_dvd_left.mp hyI
      · intro h
        have hyI : (QParam j : Int) ∣ y := Int.ofNat_dvd_left.mpr h
        exact Int.ofNat_dvd_left.mp (Int.dvd_add hdm hyI)
    · have hlt : k < j := by omega
      constructor
      · intro h
        have hk_dvd : QParam k ∣ (M * (QParam k : Int) + y).natAbs :=
          Nat.dvd_trans (QParam_dvd_mono (by omega : k ≤ j)) h
        have hI : (QParam k : Int) ∣ M * (QParam k : Int) + y := Int.ofNat_dvd_left.mpr hk_dvd
        have hyI : (QParam k : Int) ∣ y := by
          have : y = (M * (QParam k : Int) + y) - M * (QParam k : Int) := by omega
          rw [this]; exact Int.dvd_sub hI ⟨M, by rw [Int.mul_comm]⟩
        exact absurd (Int.ofNat_dvd_left.mp hyI) hnot
      · intro h
        have hk_dvd : QParam k ∣ y.natAbs :=
          Nat.dvd_trans (QParam_dvd_mono (by omega : k ≤ j)) h
        exact absurd hk_dvd hnot
  have h1 := (hiff (vQ (M * (QParam k : Int) + y))).mp (Nat.le_refl _)
  have h2 := (hiff (vQ y)).mpr (Nat.le_refl _)
  omega

/-- Second channel T0(x, y): horizontal periodic lattice with period aParam (vQ y). -/
def T0 (x y : Int) : Bool :=
  if y = 0 then false
  else decide (x % (aParam (vQ y) : Int) = 0)

/-- The 2D counterexample tiling T : Z x Z -> Bool x Bool. -/
def T (x y : Int) : Bool × Bool := (Y y, T0 x y)

/-- A configuration z : Z x Z -> Bool x Bool belongs to the hull X = closure(orbit(T))
    iff every finite rectangular patch of z occurs somewhere in T. -/
def InHull (z : Int → Int → Bool × Bool) : Prop :=
  ∀ (x0 y0 : Int) (w h : Nat),
    ∃ (tx ty : Int), ∀ (i j : Nat), i < w → j < h →
      z (x0 + i) (y0 + j) = T (tx + i) (ty + j)

/-- Local detector of width 2 * aParam (j - 1) on a single horizontal row. -/
def hasPairAtDist (z : Int → Int → Bool × Bool) (j : Nat) (x0 y0 : Int) : Prop :=
  ∃ d : Nat, d < aParam (j - 1) ∧
    (z (x0 + d) y0).2 = true ∧ (z (x0 + d + aParam (j - 1)) y0).2 = true

theorem T0_true_iff (x y : Int) :
    T0 x y = true ↔ y ≠ 0 ∧ (aParam (vQ y) : Int) ∣ x := by
  unfold T0
  by_cases hy : y = 0
  · simp [hy]
  · simp only [hy, ↓reduceIte, decide_eq_true_eq, ne_eq, not_false_eq_true, true_and]
    exact Int.dvd_iff_emod_eq_zero.symm

/-- Key local-detectability lemma: for j >= 1, hasPairAtDist T j x0 y0 holds
    if and only if QParam j does NOT divide y0. -/
theorem hasPairAtDist_T_iff (j : Nat) (hj : 1 ≤ j) (x0 y0 : Int) :
    hasPairAtDist T j x0 y0 ↔ ¬ ((QParam j : Int) ∣ y0) := by
  constructor
  · rintro ⟨d, _, h1, h2⟩ hdvd
    simp only [T] at h1 h2
    rw [T0_true_iff] at h1 h2
    rcases h1 with ⟨hyne, hda1⟩
    rcases h2 with ⟨_, hda2⟩
    have hjle : j ≤ vQ y0 :=
      (QParam_dvd_iff_le_vQ y0 hyne j).mp (Int.ofNat_dvd_left.mp hdvd)
    have hdiff : (aParam (vQ y0) : Int) ∣ (aParam (j - 1) : Int) := by
      have : (aParam (j - 1) : Int) = (x0 + d + aParam (j - 1)) - (x0 + d) := by omega
      rw [this]; exact Int.dvd_sub hda2 hda1
    have hle : aParam (vQ y0) ≤ aParam (j - 1) :=
      Nat.le_of_dvd (aParam_pos (j - 1)) (Int.ofNat_dvd.mp hdiff)
    have hlt : aParam (j - 1) < aParam (vQ y0) := aParam_lt_mono (by omega)
    omega
  · intro hndvd
    have hyne : y0 ≠ 0 := by
      intro h0; subst h0; exact hndvd (Int.dvd_zero _)
    have hvle : vQ y0 ≤ j - 1 := Decidable.byContradiction fun hgt => by
      have hjle : j ≤ vQ y0 := by omega
      have hd := (QParam_dvd_iff_le_vQ y0 hyne j).mpr hjle
      exact hndvd (Int.ofNat_dvd_left.mpr hd)
    have hadvd : (aParam (vQ y0) : Int) ∣ (aParam (j - 1) : Int) :=
      Int.ofNat_dvd.mpr (aParam_dvd_mono hvle)
    let p : Nat := aParam (vQ y0)
    have hp_pos : 0 < p := aParam_pos (vQ y0)
    let r : Nat := (x0 % (p : Int)).toNat
    have hr_lt : r < p := by
      have h1 := Int.emod_nonneg x0 (by omega : (p : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (p : Int))
      omega
    let d : Nat := if r = 0 then 0 else p - r
    have hd_lt : d < aParam (j - 1) := by
      have hple : p ≤ aParam (j - 1) := aParam_le_mono hvle
      dsimp only [d]; split <;> omega
    have hdvd1 : (p : Int) ∣ (x0 + d) := by
      have h1 := Int.emod_nonneg x0 (by omega : (p : Int) ≠ 0)
      have hreq : (r : Int) = x0 % (p : Int) := Int.toNat_of_nonneg h1
      have hdm := Int.emod_add_mul_ediv x0 (p : Int)
      dsimp only [d]
      split
      · rename_i hr0
        have : x0 % (p : Int) = 0 := by omega
        simpa using Int.dvd_iff_emod_eq_zero.mpr this
      · have : x0 + ((p - r : Nat) : Int) = (p : Int) * (x0 / (p : Int) + 1) := by
          rw [Int.mul_add, Int.mul_one]; omega
        rw [this]; exact ⟨x0 / (p : Int) + 1, rfl⟩
    have hdvd2 : (p : Int) ∣ (x0 + d + aParam (j - 1)) := Int.dvd_add hdvd1 hadvd
    refine ⟨d, hd_lt, ?_, ?_⟩
    · simp only [T]; exact (T0_true_iff _ _).mpr ⟨hyne, hdvd1⟩
    · simp only [T]; exact (T0_true_iff _ _).mpr ⟨hyne, hdvd2⟩

/-- Theorem 1: Every configuration z in the hull X = closure(orbit(T)) is totally aperiodic:
    if z(x + dx, y + dy) = z(x, y) for all x, y, then dx = 0 and dy = 0. -/
theorem hull_totally_aperiodic (z : Int → Int → Bool × Bool) (hz : InHull z)
    (dx dy : Int) (hper : ∀ x y : Int, z (x + dx) (y + dy) = z x y) :
    dx = 0 ∧ dy = 0 := by
  have hdy : dy = 0 := Decidable.byContradiction fun hdy_ne => by
    let j := dy.natAbs + 1
    have hj : 1 ≤ j := by omega
    have hQgt : dy.natAbs < QParam j := Nat.lt_trans (by omega) (QParam_ge_id j)
    let w := 2 * aParam (j - 1)
    let h := QParam j + dy.natAbs + 1
    let yBase : Int := if 0 ≤ dy then 0 else dy
    let offset : Nat := if 0 ≤ dy then 0 else dy.natAbs
    have hposQ : (0 : Int) < (QParam j : Int) := by have := QParam_pos j; omega
    let xBase : Int := -(dx.natAbs : Int)
    let wBig : Nat := w + 2 * dx.natAbs
    rcases hz xBase yBase wBig h with ⟨tx', ty', hm'⟩
    let r1' : Nat := offset + ((-(ty' + offset)) % (QParam j : Int)).toNat
    have hr1'_lt : r1' < offset + QParam j := by
      have h1 := Int.emod_nonneg (-(ty' + offset)) (by omega : (QParam j : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (-(ty' + offset)) hposQ
      omega
    have hr1'_ge : offset ≤ r1' := by omega
    have hdvd1' : (QParam j : Int) ∣ (ty' + r1') := by
      have h1 := Int.emod_nonneg (-(ty' + offset)) (by omega : (QParam j : Int) ≠ 0)
      have h2 : ((r1' - offset : Nat) : Int) = (-(ty' + offset)) % (QParam j : Int) := by
        have := Int.toNat_of_nonneg h1; omega
      have h3 : (ty' + r1' : Int) = (ty' + offset) + ((r1' - offset : Nat) : Int) := by omega
      rw [h3, h2]
      have h4 : ((ty' + offset) + (-(ty' + offset)) % (QParam j : Int)) % (QParam j : Int) = 0 := by
        rw [Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have hzero : (ty' + offset) + -(ty' + offset) = 0 := by omega
        rw [hzero]; exact Int.zero_emod _
      exact Int.dvd_iff_emod_eq_zero.mpr h4
    let r2'Int : Int := (r1' : Int) + dy
    have hr2'_nn : 0 ≤ r2'Int := by
      dsimp only [r2'Int, offset] at *; split at hr1'_ge <;> omega
    have hr2'_lt : r2'Int < h := by
      dsimp only [r2'Int, offset, h] at *; split at hr1'_lt <;> omega
    let r2' : Nat := r2'Int.toNat
    have hr2'_eq : (r2' : Int) = (r1' : Int) + dy := by omega
    have hr2'_lt_h : r2' < h := by omega
    have hndvd2' : ¬ ((QParam j : Int) ∣ (ty' + r2')) := by
      intro hd2
      have hdy_dvd : (QParam j : Int) ∣ dy := by
        have : dy = (ty' + r2') - (ty' + r1') := by omega
        rw [this]; exact Int.dvd_sub hd2 hdvd1'
      have hle : QParam j ≤ dy.natAbs := Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.mp hdy_dvd)
      omega
    let shiftX : Nat := (dx.natAbs + dx).toNat
    have hshiftX_eq : (shiftX : Int) = (dx.natAbs : Int) + dx := by omega
    have hshiftX_le : shiftX ≤ 2 * dx.natAbs := by omega
    rcases (hasPairAtDist_T_iff j hj (tx' + shiftX) (ty' + r2')).mpr hndvd2' with ⟨d, hd, ht1, ht2⟩
    have hm1' := hm' (shiftX + d) r2' (by omega) hr2'_lt_h
    have hm2' := hm' (shiftX + d + aParam (j - 1)) r2' (by omega) hr2'_lt_h
    have hz1 : (z (d + dx) (yBase + r1' + dy)).2 = true := by
      have hx : xBase + ((shiftX + d : Nat) : Int) = (d : Int) + dx := by omega
      have hy : yBase + (r2' : Int) = yBase + r1' + dy := by omega
      have htx : tx' + ((shiftX + d : Nat) : Int) = tx' + shiftX + d := by omega
      rw [← hx, ← hy, hm1', htx]; exact ht1
    have hz2 : (z (d + aParam (j - 1) + dx) (yBase + r1' + dy)).2 = true := by
      have hx : xBase + ((shiftX + d + aParam (j - 1) : Nat) : Int) = (d : Int) + aParam (j - 1) + dx := by omega
      have hy : yBase + (r2' : Int) = yBase + r1' + dy := by omega
      have htx : tx' + ((shiftX + d + aParam (j - 1) : Nat) : Int) = tx' + shiftX + d + aParam (j - 1) := by omega
      rw [← hx, ← hy, hm2', htx]; exact ht2
    rw [hper] at hz1 hz2
    have hr1'_lt_h : r1' < h := by
      dsimp only [offset, h] at hr1'_lt; split at hr1'_lt <;> omega
    have hm3' := hm' (dx.natAbs + d) r1' (by omega) hr1'_lt_h
    have hm4' := hm' (dx.natAbs + d + aParam (j - 1)) r1' (by omega) hr1'_lt_h
    have ht3 : (T (tx' + dx.natAbs + d) (ty' + r1')).2 = true := by
      have hx : xBase + ((dx.natAbs + d : Nat) : Int) = (d : Int) := by omega
      have htx : tx' + ((dx.natAbs + d : Nat) : Int) = tx' + dx.natAbs + d := by omega
      rw [← htx, ← hm3', hx]; exact hz1
    have ht4 : (T (tx' + dx.natAbs + d + aParam (j - 1)) (ty' + r1')).2 = true := by
      have hx : xBase + ((dx.natAbs + d + aParam (j - 1) : Nat) : Int) = (d : Int) + aParam (j - 1) := by omega
      have htx : tx' + ((dx.natAbs + d + aParam (j - 1) : Nat) : Int) = tx' + dx.natAbs + d + aParam (j - 1) := by omega
      rw [← htx, ← hm4', hx]; exact hz2
    exact (hasPairAtDist_T_iff j hj (tx' + dx.natAbs) (ty' + r1')).mp ⟨d, hd, ht3, ht4⟩ hdvd1'
  refine ⟨?_, hdy⟩
  exact Decidable.byContradiction fun hdx_ne => by
    subst hdy
    let j := dx.natAbs + 1
    have hj : 1 ≤ j := by omega
    have hagt : dx.natAbs < aParam j := by
      have hpow : ∀ n : Nat, n < 2 ^ n := by
        intro n; induction n with
        | zero => decide
        | succ n ih => rw [Nat.pow_succ]; omega
      exact Nat.lt_of_le_of_lt (by omega : dx.natAbs ≤ j) (hpow j)
    let w := aParam j + dx.natAbs
    let h := 2 * QParam j
    rcases hz 0 0 w h with ⟨tx, ty, hmatch⟩
    have hposQ : (0 : Int) < (QParam j : Int) := by have := QParam_pos j; omega
    let r0 : Nat := ((-ty) % (QParam j : Int)).toNat
    have hr0_lt : r0 < QParam j := by
      have h1 := Int.emod_nonneg (-ty) (by omega : (QParam j : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (-ty) hposQ
      omega
    have hdvd0 : (QParam j : Int) ∣ (ty + r0) := by
      have h1 := Int.emod_nonneg (-ty) (by omega : (QParam j : Int) ≠ 0)
      have h2 : (r0 : Int) = (-ty) % (QParam j : Int) := Int.toNat_of_nonneg h1
      have h3 : (ty + r0) % (QParam j : Int) = 0 := by
        rw [h2, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have hzero : ty + -ty = 0 := by omega
        rw [hzero]; exact Int.zero_emod _
      exact Int.dvd_iff_emod_eq_zero.mpr h3
    have hex_row : ∃ r : Nat, r < 2 * QParam j ∧
        (QParam j : Int) ∣ (ty + r) ∧ ¬ ((QParam (j + 1) : Int) ∣ (ty + r)) := by
      by_cases h1 : (QParam (j + 1) : Int) ∣ (ty + r0)
      · refine ⟨r0 + QParam j, by omega, ?_, ?_⟩
        · have : (ty + ((r0 + QParam j : Nat) : Int)) = (ty + r0) + (QParam j : Int) := by omega
          rw [this]; exact Int.dvd_add hdvd0 (Int.dvd_refl _)
        · intro h2
          have hdq : (QParam (j + 1) : Int) ∣ (QParam j : Int) := by
            have : (QParam j : Int) = (ty + ((r0 + QParam j : Nat) : Int)) - (ty + r0) := by omega
            rw [this]; exact Int.dvd_sub h2 h1
          have hle := Nat.le_of_dvd (QParam_pos j) (Int.ofNat_dvd.mp hdq)
          have hlt := QParam_lt_succ j
          omega
      · exact ⟨r0, by omega, hdvd0, h1⟩
    rcases hex_row with ⟨r, hr_lt, hdvd_j, hndvd_j1⟩
    have hy_ne : ty + r ≠ 0 := by
      intro h0; rw [h0] at hndvd_j1; exact hndvd_j1 (Int.dvd_zero _)
    have hv_eq : vQ (ty + r) = j := by
      have h1 : j ≤ vQ (ty + r) := (QParam_dvd_iff_le_vQ _ hy_ne j).mp (Int.ofNat_dvd_left.mp hdvd_j)
      have h2 : ¬ (j + 1 ≤ vQ (ty + r)) := by
        intro hge
        exact hndvd_j1 (Int.ofNat_dvd_left.mpr ((QParam_dvd_iff_le_vQ _ hy_ne (j + 1)).mpr hge))
      omega
    have hposA : (0 : Int) < (aParam j : Int) := by have := aParam_pos j; omega
    let x1 : Nat := ((-tx) % (aParam j : Int)).toNat
    have hx1_lt : x1 < aParam j := by
      have h1 := Int.emod_nonneg (-tx) (by omega : (aParam j : Int) ≠ 0)
      have h2 := Int.emod_lt_of_pos (-tx) hposA
      omega
    have hdvd_tx1 : (aParam j : Int) ∣ (tx + x1) := by
      have h1 := Int.emod_nonneg (-tx) (by omega : (aParam j : Int) ≠ 0)
      have h2 : (x1 : Int) = (-tx) % (aParam j : Int) := Int.toNat_of_nonneg h1
      have h3 : (tx + x1) % (aParam j : Int) = 0 := by
        rw [h2, Int.add_emod, Int.emod_emod, ← Int.add_emod]
        have hzero : tx + -tx = 0 := by omega
        rw [hzero]; exact Int.zero_emod _
      exact Int.dvd_iff_emod_eq_zero.mpr h3
    have hper0 : ∀ x y : Int, z (x + dx) y = z x y := by
      intro x y; simpa [Int.add_zero] using hper x y
    have hper_abs : ∀ x y : Int, z (x + (dx.natAbs : Int)) y = z x y := by
      intro x y
      by_cases hdx0 : 0 ≤ dx
      · have : (dx.natAbs : Int) = dx := by omega
        rw [this]; exact hper0 x y
      · have h1 : (dx.natAbs : Int) = -dx := by omega
        rw [h1]
        have h2 := hper0 (x - dx) y
        have h3 : x - dx + dx = x := by omega
        have h4 : x + -dx = x - dx := by omega
        rw [h3] at h2
        rw [h4, h2]
    have hm1 := hmatch x1 r (by omega) hr_lt
    have hm2 := hmatch (x1 + dx.natAbs) r (by omega) hr_lt
    simp only [Int.zero_add] at hm1 hm2
    have ht1 : T0 (tx + x1) (ty + r) = true := by
      rw [T0_true_iff, hv_eq]; exact ⟨hy_ne, hdvd_tx1⟩
    have ht2 : T0 (tx + x1 + dx.natAbs) (ty + r) = true := by
      have h1 : (T (tx + ((x1 + dx.natAbs : Nat) : Int)) (ty + r)).2 =
                (z ((x1 : Int) + (dx.natAbs : Int)) r).2 := by
        have hx : ((x1 + dx.natAbs : Nat) : Int) = (x1 : Int) + (dx.natAbs : Int) := by omega
        rw [← hx, ← hm2]
      rw [hper_abs (x1 : Int) r, hm1] at h1
      have htx : tx + ((x1 + dx.natAbs : Nat) : Int) = tx + x1 + dx.natAbs := by omega
      rw [htx] at h1
      exact h1.trans ht1
    rw [T0_true_iff, hv_eq] at ht2
    have hdx_dvd : (aParam j : Int) ∣ (dx.natAbs : Int) := by
      have : (dx.natAbs : Int) = (tx + x1 + dx.natAbs) - (tx + x1) := by omega
      rw [this]; exact Int.dvd_sub ht2.2 hdvd_tx1
    have hle : aParam j ≤ dx.natAbs := Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp hdx_dvd)
    omega

/-! ## Section 4: Repetitivity (Minimality of the Hull X) -/

/-- Helper: given any base b, offset o, and modulus P > 0, there exists an integer q
    such that b <= o + q * P < b + P. -/
theorem exists_shift_in_box (b o : Int) (P : Nat) (hP : 0 < P) :
    ∃ q : Int, b ≤ o + q * (P : Int) ∧ o + q * (P : Int) < b + (P : Int) := by
  have hPpos : (0 : Int) < (P : Int) := by omega
  let d : Int := b - o
  -- Take q = (d + P - 1) / P (ceiling division)
  let r : Int := d % (P : Int)
  have hr0 : 0 ≤ r := Int.emod_nonneg d (by omega)
  have hrlt : r < (P : Int) := Int.emod_lt_of_pos d hPpos
  have hdm : r + (P : Int) * (d / (P : Int)) = d := Int.emod_add_mul_ediv d (P : Int)
  by_cases hr_zero : r = 0
  · refine ⟨d / (P : Int), ?_, ?_⟩
    · rw [Int.mul_comm]; omega
    · rw [Int.mul_comm]; omega
  · refine ⟨d / (P : Int) + 1, ?_, ?_⟩
    · rw [Int.add_mul, Int.one_mul, Int.mul_comm (d / (P : Int)) (P : Int)]; omega
    · rw [Int.add_mul, Int.one_mul, Int.mul_comm (d / (P : Int)) (P : Int)]; omega

/-- Helper: aParam r > n for r = n + 1. -/
theorem lt_aParam_succ (n : Nat) : n < aParam (n + 1) := by
  have hpow : ∀ k : Nat, k < 2 ^ k := by
    intro k; induction k with
    | zero => decide
    | succ k ih => rw [Nat.pow_succ]; omega
  exact Nat.lt_trans (by omega) (hpow (n + 1))

/-- Theorem 2: The tiling T is repetitive: every finite n x n patch occurring at (x0, y0)
    recurs inside every L x L box in Z^2 for an explicit repetitivity radius L. -/
theorem tiling_repetitive (n : Nat) (x0 y0 : Int) :
    ∃ L : Nat, 0 < L ∧ ∀ (bx by_ : Int),
      ∃ (tx ty : Int),
        bx ≤ tx ∧ tx < bx + (L : Int) ∧
        by_ ≤ ty ∧ ty < by_ + (L : Int) ∧
        ∀ (i j : Nat), i < n → j < n →
          T (tx + (i : Int)) (ty + (j : Int)) = T (x0 + (i : Int)) (y0 + (j : Int)) := by
  let r : Nat := y0.natAbs + n + 1
  have hr1 : 1 ≤ r := by omega
  have hQbig : y0.natAbs + n < QParam r := Nat.lt_trans (by omega) (QParam_ge_id r)
  have hAbig : n < aParam r := Nat.lt_of_lt_of_le (lt_aParam_succ n) (aParam_le_mono (by omega))
  let L : Nat := max (2 * aParam r) (QParam (r + 1))
  have hLpos : 0 < L := Nat.lt_of_lt_of_le (QParam_pos (r + 1)) (Nat.le_max_right _ _)
  refine ⟨L, hLpos, fun bx by_ => ?_⟩
  -- Choose M : Int so that ty = y0 + M * QParam (r + 1) lies in [by_, by_ + QParam (r + 1))
  rcases exists_shift_in_box by_ y0 (QParam (r + 1)) (QParam_pos (r + 1)) with ⟨M, hty_lo, hty_hi⟩
  -- Choose X : Int so that tx0 = x0 + X * aParam r lies in [bx, bx + aParam r)
  rcases exists_shift_in_box bx x0 (aParam r) (aParam_pos r) with ⟨X, htx_lo, htx_hi⟩
  let ty : Int := y0 + M * (QParam (r + 1) : Int)
  let tx0 : Int := x0 + X * (aParam r : Int)
  let tx1 : Int := tx0 + (aParam r : Int)
  -- For ANY tx = x0 + X' * aParam r, Y matches on all j < n, and T0 matches on all j < n with y0 + j ≠ 0!
  have hY_match : ∀ (j : Nat), j < n → Y (ty + (j : Int)) = Y (y0 + (j : Int)) := by
    intro j hj
    have hloQ : -(QParam r : Int) ≤ y0 + (j : Int) := by omega
    have hhiQ : y0 + (j : Int) < (QParam r : Int) := by omega
    have hQR : QParam r < RParam r := QParam_lt_RParam r
    have heq : ty + (j : Int) = M * (QParam (r + 1) : Int) + (y0 + (j : Int)) := by omega
    rw [heq, Y_fixed_buffer r M (y0 + (j : Int)) hr1 (by omega) (by omega)]
    rw [Y_eq_W_window r (y0 + (j : Int)) hr1 hloQ hhiQ]
  have hT0_nonzero : ∀ (X' : Int) (i j : Nat), j < n → y0 + (j : Int) ≠ 0 →
      T0 (x0 + X' * (aParam r : Int) + (i : Int)) (ty + (j : Int)) =
      T0 (x0 + (i : Int)) (y0 + (j : Int)) := by
    intro X' i j hj hyne
    have hndvd : ¬ (QParam r ∣ (y0 + (j : Int)).natAbs) := by
      intro hd
      have hle : QParam r ≤ (y0 + (j : Int)).natAbs := Nat.le_of_dvd (by omega) hd
      omega
    have hndvd1 : ¬ (QParam (r + 1) ∣ (y0 + (j : Int)).natAbs) := by
      intro hd
      exact hndvd (Nat.dvd_trans (QParam_dvd_succ r) hd)
    have hty_eq : ty + (j : Int) = M * (QParam (r + 1) : Int) + (y0 + (j : Int)) := by omega
    have hty_ne : ty + (j : Int) ≠ 0 := by
      intro h0
      have hd : (QParam (r + 1) : Int) ∣ (y0 + (j : Int)) := by
        have : y0 + (j : Int) = (QParam (r + 1) : Int) * (-M) := by
          rw [Int.mul_neg, Int.mul_comm]; omega
        exact ⟨-M, this⟩
      exact hndvd1 (Int.ofNat_dvd_left.mp hd)
    have hv_eq : vQ (ty + (j : Int)) = vQ (y0 + (j : Int)) := by
      rw [hty_eq]
      exact vQ_add_mul_QParam (r + 1) M (y0 + (j : Int)) hyne hndvd1
    have hv_lt : vQ (y0 + (j : Int)) < r := Decidable.byContradiction fun hge => by
      have hle : r ≤ vQ (y0 + (j : Int)) := by omega
      exact hndvd ((QParam_dvd_iff_le_vQ _ hyne r).mpr hle)
    have hadvd : (aParam (vQ (y0 + (j : Int))) : Int) ∣ (aParam r : Int) :=
      Int.ofNat_dvd.mpr (aParam_dvd_mono (by omega))
    -- Now compare T0 using Bool equality via iff
    have hiff : T0 (x0 + X' * (aParam r : Int) + (i : Int)) (ty + (j : Int)) = true ↔
                T0 (x0 + (i : Int)) (y0 + (j : Int)) = true := by
      rw [T0_true_iff, T0_true_iff, hv_eq]
      constructor
      · rintro ⟨_, hd⟩
        refine ⟨hyne, ?_⟩
        have hdm : (aParam (vQ (y0 + (j : Int))) : Int) ∣ X' * (aParam r : Int) :=
          Int.dvd_mul_of_dvd_right hadvd
        have : x0 + (i : Int) = (x0 + X' * (aParam r : Int) + (i : Int)) - X' * (aParam r : Int) := by omega
        rw [this]; exact Int.dvd_sub hd hdm
      · rintro ⟨_, hd⟩
        refine ⟨hty_ne, ?_⟩
        have hdm : (aParam (vQ (y0 + (j : Int))) : Int) ∣ X' * (aParam r : Int) :=
          Int.dvd_mul_of_dvd_right hadvd
        have : x0 + X' * (aParam r : Int) + (i : Int) = (x0 + (i : Int)) + X' * (aParam r : Int) := by omega
        rw [this]; exact Int.dvd_add hd hdm
    cases hb1 : T0 (x0 + X' * (aParam r : Int) + (i : Int)) (ty + (j : Int)) <;>
    cases hb2 : T0 (x0 + (i : Int)) (y0 + (j : Int))
    · rfl
    · exact absurd (hiff.mpr hb2) (by rw [hb1]; decide)
    · exact absurd (hiff.mp hb1) (by rw [hb2]; decide)
    · rfl
  -- Now check whether tx0 already avoids hitting a true on row M * QParam (r + 1)
  let yStar : Int := M * (QParam (r + 1) : Int)
  by_cases hhit0 : ∃ i : Nat, i < n ∧ T0 (tx0 + (i : Int)) yStar = true
  · -- Then tx1 = tx0 + aParam r CANNOT hit any true on row yStar!
    have hno1 : ∀ i : Nat, i < n → T0 (tx1 + (i : Int)) yStar = false := by
      intro i hi
      cases hb : T0 (tx1 + (i : Int)) yStar
      · rfl
      · exfalso
        rcases hhit0 with ⟨i1, hi1, ht1⟩
        rw [T0_true_iff] at ht1 hb
        rcases ht1 with ⟨hyStar_ne, hd1⟩
        rcases hb with ⟨_, hd2⟩
        have hv_ge : r + 1 ≤ vQ yStar := by
          have hdQ : (QParam (r + 1) : Int) ∣ yStar := ⟨M, by rw [Int.mul_comm]⟩
          exact (QParam_dvd_iff_le_vQ yStar hyStar_ne (r + 1)).mp (Int.ofNat_dvd_left.mp hdQ)
        have h2a_le : 2 * aParam r ≤ aParam (vQ yStar) := by
          rw [← aParam_succ r]
          exact aParam_le_mono hv_ge
        have hdiff_dvd : (aParam (vQ yStar) : Int) ∣ ((aParam r : Int) + (i : Int) - (i1 : Int)) := by
          have : (aParam r : Int) + (i : Int) - (i1 : Int) = (tx1 + (i : Int)) - (tx0 + (i1 : Int)) := by
            dsimp only [tx1]; omega
          rw [this]; exact Int.dvd_sub hd2 hd1
        have hdiff_pos : 0 < ((aParam r : Int) + (i : Int) - (i1 : Int)) := by omega
        have hdiff_lt : ((aParam r : Int) + (i : Int) - (i1 : Int)) < (2 * aParam r : Int) := by omega
        have hle := Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.mp hdiff_dvd)
        omega
    refine ⟨tx1, ty, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp only [tx1]; omega
    · have : 2 * aParam r ≤ L := Nat.le_max_left _ _
      dsimp only [tx1]; omega
    · exact hty_lo
    · have : QParam (r + 1) ≤ L := Nat.le_max_right _ _
      omega
    · intro i j hi hj
      unfold T
      have hY := hY_match j hj
      have hT0 : T0 (tx1 + (i : Int)) (ty + (j : Int)) = T0 (x0 + (i : Int)) (y0 + (j : Int)) := by
        by_cases hy0j : y0 + (j : Int) = 0
        · have htyj : ty + (j : Int) = yStar := by dsimp only [ty, yStar]; omega
          rw [htyj, hy0j, hno1 i hi]
          rfl
        · have htx1_eq : tx1 + (i : Int) = x0 + (X + 1) * (aParam r : Int) + (i : Int) := by
            dsimp only [tx1, tx0]; rw [Int.add_mul, Int.one_mul]; omega
          rw [htx1_eq]
          exact hT0_nonzero (X + 1) i j hj hy0j
      rw [hY, hT0]
  · -- tx0 already has T0(tx0 + i, yStar) = false for all i < n!
    have hno0 : ∀ i : Nat, i < n → T0 (tx0 + (i : Int)) yStar = false := by
      intro i hi
      cases hb : T0 (tx0 + (i : Int)) yStar
      · rfl
      · exact absurd ⟨i, hi, hb⟩ hhit0
    refine ⟨tx0, ty, ?_, ?_, ?_, ?_, ?_⟩
    · exact htx_lo
    · have : 2 * aParam r ≤ L := Nat.le_max_left _ _
      omega
    · exact hty_lo
    · have : QParam (r + 1) ≤ L := Nat.le_max_right _ _
      omega
    · intro i j hi hj
      unfold T
      have hY := hY_match j hj
      have hT0 : T0 (tx0 + (i : Int)) (ty + (j : Int)) = T0 (x0 + (i : Int)) (y0 + (j : Int)) := by
        by_cases hy0j : y0 + (j : Int) = 0
        · have htyj : ty + (j : Int) = yStar := by dsimp only [ty, yStar]; omega
          rw [htyj, hy0j, hno0 i hi]
          rfl
        · exact hT0_nonzero X i j hj hy0j
      rw [hY, hT0]

/-! ## Section 5: Quadratic Patch Complexity p_T(n) = O(n^2) -/

/-- The n x n patch of T with bottom-left corner (x0, y0). -/
def patchAt (n : Nat) (x0 y0 : Int) : Fin n → Fin n → Bool × Bool :=
  fun i j => T (x0 + (i.val : Int)) (y0 + (j.val : Int))

/-- ComplexityBound n B asserts that all n x n patches occurring anywhere in T
    are covered by a finite list of length at most B. -/
def ComplexityBound (n B : Nat) : Prop :=
  ∃ L : List (Fin n → Fin n → Bool × Bool),
    L.length ≤ B ∧ ∀ x0 y0 : Int, patchAt n x0 y0 ∈ L

/-- Helper: build a list of length M from a function Fin M -> α. -/
def listOfFin {α : Type} : (M : Nat) → (Fin M → α) → List α
  | 0, _ => []
  | M + 1, f => f ⟨0, Nat.zero_lt_succ M⟩ :: listOfFin M (fun i => f ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem listOfFin_length {α : Type} (M : Nat) (f : Fin M → α) :
    (listOfFin M f).length = M := by
  induction M with
  | zero => rfl
  | succ M ih => simp [listOfFin, ih]

theorem mem_listOfFin {α : Type} (M : Nat) (f : Fin M → α) (i : Fin M) :
    f i ∈ listOfFin M f := by
  induction M with
  | zero => exact Fin.elim0 i
  | succ M ih =>
    cases i with
    | mk val isLt =>
      cases val with
      | zero => exact List.mem_cons_self
      | succ v =>
        exact List.mem_cons_of_mem _ (ih (fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩) ⟨v, Nat.lt_of_succ_lt_succ isLt⟩)

/-- Helper: finite Cartesian product of two lists. -/
def listProd {α β : Type} (L1 : List α) (L2 : List β) : List (α × β) :=
  L1.flatMap (fun a => L2.map (fun b => (a, b)))

theorem listProd_length {α β : Type} (L1 : List α) (L2 : List β) :
    (listProd L1 L2).length = L1.length * L2.length := by
  induction L1 with
  | nil => simp [listProd]
  | cons a t ih =>
    simp only [listProd, List.flatMap_cons, List.length_append, List.length_map]
    have h1 : (t.flatMap fun a => L2.map fun b => (a, b)).length = t.length * L2.length := ih
    rw [h1, List.length_cons, Nat.succ_mul, Nat.add_comm]

theorem mem_listProd {α β : Type} {L1 : List α} {L2 : List β} {a : α} {b : β}
    (h1 : a ∈ L1) (h2 : b ∈ L2) : (a, b) ∈ listProd L1 L2 := by
  unfold listProd
  rw [List.mem_flatMap]
  exact ⟨a, h1, List.mem_map.mpr ⟨b, h2, rfl⟩⟩

/-- Helper: every n >= RParam 1 lies in [RParam k, RParam (k + 1)) for some k >= 1. -/
theorem exists_scale_k (n : Nat) (hn : RParam 1 ≤ n) :
    ∃ k : Nat, 1 ≤ k ∧ RParam k ≤ n ∧ n < RParam (k + 1) := by
  have hex : ∀ b : Nat, RParam 1 ≤ n → n < RParam (b + 1) →
      ∃ k : Nat, 1 ≤ k ∧ RParam k ≤ n ∧ n < RParam (k + 1) := by
    intro b
    induction b with
    | zero => intro hlo hlt; exact absurd hlt (Nat.not_lt.mpr hlo)
    | succ b ih =>
      intro hlo hhi
      by_cases hcmp : n < RParam (b + 1)
      · exact ih hlo hcmp
      · exact ⟨b + 1, by omega, by omega, hhi⟩
  exact hex n hn (Nat.lt_trans (by omega) (RParam_ge_id (n + 1)))

/-- Helper: periodicity of subType in the main body of W_{s+1, j}. -/
theorem subType_main_periodic (s j t1 t2 : Nat)
    (h1lo : rBlocks s + mParam s ≤ t1) (h1hi : t1 < totalBlocks s - rBlocks s)
    (h2lo : rBlocks s + mParam s ≤ t2) (h2hi : t2 < totalBlocks s - rBlocks s)
    (hq1 : t1 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s)
    (hq2 : t2 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s)
    (hmod : (t1 - (rBlocks s + mParam s)) % mParam s = (t2 - (rBlocks s + mParam s)) % mParam s) :
    subType s j t1 = subType s j t2 := by
  unfold subType
  have hn1a : ¬ (t1 < rBlocks s) := by omega
  have hn1b : ¬ (t1 < rBlocks s + mParam s) := by omega
  have hn2a : ¬ (t2 < rBlocks s) := by omega
  have hn2b : ¬ (t2 < rBlocks s + mParam s) := by omega
  simp only [hn1a, hn1b, h1hi, hn2a, hn2b, h2hi, ↓reduceIte]
  split
  · rfl
  · simp only [hmod]

/-- Core 1D+phase interior counting lemma (handles BOTH Case 3 and Case 4 simultaneously):
    For s >= 1 and n >= QParam s, the set of pairs
      (fun t : Fin n => W (s + 1) j (pos + t.val), pos % QParam s)
    over all 1 <= j <= mParam (s + 1) and all pos with pos + n <= QParam (s + 1)
    is covered by a list of length <= 6 * (mParam (s + 1))^2 * n. -/
theorem block_interior_pairs (s n : Nat) (hs : 1 ≤ s) (hn : QParam s ≤ n) :
    ∃ L : List ((Fin n → Bool) × Nat),
      L.length ≤ 6 * (mParam (s + 1)) ^ 2 * n ∧
      ∀ (j pos : Nat), 1 ≤ j → j ≤ mParam (s + 1) → pos + n ≤ QParam (s + 1) →
        ((fun t : Fin n => W (s + 1) j (pos + t.val)), pos % QParam s) ∈ L := by
  -- For each j in 1..mParam(s+1), decompose pos into 5 zones:
  -- Zone 1 (prefix F_s): pos + n <= RParam s -> depends only on pos % QParam s (<= QParam s <= n)
  -- Zone 2 (left transition): RParam s - n <= pos < RParam s + mParam s * QParam s (<= n + mParam s * QParam s <= (mParam s + 1) * n)
  -- Zone 3 (main periodic body): RParam s + mParam s * QParam s <= pos and pos + n <= mainEnd
  --         -> depends only on (pos - mainStart) % (mParam s * QParam s) (<= mParam s * QParam s <= mParam s * n)
  -- Zone 4 (right transition): mainEnd - n <= pos < QParam (s+1) - RParam s (<= n + mParam s * QParam s <= (mParam s + 1) * n)
  -- Zone 5 (suffix F_s): QParam (s+1) - RParam s <= pos -> depends only on pos % QParam s (<= QParam s <= n)
  let mainStart : Nat := RParam s + mParam s * QParam s
  let qRep : Nat := mainBlocks s / mParam s
  let mainEnd : Nat := mainStart + qRep * mParam s * QParam s
  let P : Nat := mParam s * QParam s
  have hQpos : 0 < QParam s := QParam_pos s
  have hPpos : 0 < P := Nat.mul_pos (mParam_pos s) hQpos
  have hQeq : QParam (s + 1) = totalBlocks s * QParam s := (totalBlocks_mul_QParam s hs).symm
  have hReq : RParam s = rBlocks s * QParam s := (rBlocks_mul_QParam s).symm
  have hmain_le : mainEnd ≤ QParam (s + 1) - RParam s := by
    have hq_le : qRep * mParam s ≤ mainBlocks s := Nat.div_mul_le_self (mainBlocks s) (mParam s)
    have h1 : rBlocks s + mParam s + qRep * mParam s ≤ totalBlocks s - rBlocks s := by
      have htb := transBlocks_lt_totalBlocks s
      unfold mainBlocks transBlocks at *; omega
    have h2 : (rBlocks s + mParam s + qRep * mParam s) * QParam s ≤ (totalBlocks s - rBlocks s) * QParam s :=
      Nat.mul_le_mul_right _ h1
    have h3 : (rBlocks s + mParam s + qRep * mParam s) * QParam s = mainEnd := by
      dsimp only [mainEnd, mainStart]
      rw [Nat.add_mul, Nat.add_mul, hReq]
    have h4 : (totalBlocks s - rBlocks s) * QParam s = QParam (s + 1) - RParam s := by
      rw [Nat.mul_sub_right_distrib, ← hQeq, ← hReq]
    omega
  have hrem_le : (QParam (s + 1) - RParam s) - mainEnd ≤ P := by
    have hmod_lt : mainBlocks s % mParam s < mParam s := Nat.mod_lt _ (mParam_pos s)
    have hdm : mParam s * qRep + mainBlocks s % mParam s = mainBlocks s :=
      Nat.div_add_mod (mainBlocks s) (mParam s)
    have h1 : (totalBlocks s - rBlocks s) - (rBlocks s + mParam s + qRep * mParam s) ≤ mParam s := by
      have htb := transBlocks_lt_totalBlocks s
      have hcm : qRep * mParam s = mParam s * qRep := Nat.mul_comm _ _
      unfold mainBlocks transBlocks at *; omega
    have h2 : ((totalBlocks s - rBlocks s) - (rBlocks s + mParam s + qRep * mParam s)) * QParam s ≤ P :=
      Nat.mul_le_mul_right _ h1
    have h3 : (rBlocks s + mParam s + qRep * mParam s) * QParam s = mainEnd := by
      dsimp only [mainEnd, mainStart]
      rw [Nat.add_mul, Nat.add_mul, hReq]
    have h4 : (totalBlocks s - rBlocks s) * QParam s = QParam (s + 1) - RParam s := by
      rw [Nat.mul_sub_right_distrib, ← hQeq, ← hReq]
    rw [Nat.mul_sub_right_distrib, h4, h3] at h2
    exact h2
  -- Build the list for each fixed j : Fin (mParam (s + 1)) (representing jVal = j.val + 1)
  let L_pref : List ((Fin n → Bool) × Nat) :=
    listOfFin (QParam s) (fun r => ((fun t : Fin n => W s 1 ((r.val + t.val) % QParam s)), r.val))
  let L_for_j (jVal : Nat) : List ((Fin n → Bool) × Nat) :=
    let L_ltrans := listOfFin (n + P) (fun u =>
      let p := (RParam s - n) + u.val
      ((fun t : Fin n => W (s + 1) jVal (p + t.val)), p % QParam s))
    let L_main := listOfFin P (fun u =>
      let p := mainStart + u.val
      ((fun t : Fin n => W (s + 1) jVal (p + t.val)), p % QParam s))
    let L_rtrans := listOfFin (n + P) (fun u =>
      let p := (mainEnd - n) + u.val
      ((fun t : Fin n => W (s + 1) jVal (p + t.val)), p % QParam s))
    L_ltrans ++ L_main ++ L_rtrans
  let L_all : List ((Fin n → Bool) × Nat) :=
    L_pref ++ (listOfFin (mParam (s + 1)) (fun j => j.val + 1)).flatMap L_for_j
  refine ⟨L_all, ?_, ?_⟩
  · -- Length bound: QParam s + mParam (s + 1) * (2 * n + 3 * P) <= 6 * (mParam (s + 1))^2 * n
    have hlen_for_j : ∀ jVal, (L_for_j jVal).length = 2 * n + 3 * P := by
      intro jVal
      dsimp only [L_for_j]
      simp only [List.length_append, listOfFin_length]
      omega
    have hflat_len : ∀ (xs : List Nat), (xs.flatMap L_for_j).length = xs.length * (2 * n + 3 * P) := by
      intro xs
      induction xs with
      | nil => simp
      | cons x t ih =>
        simp only [List.flatMap_cons, List.length_append, hlen_for_j, ih, List.length_cons, Nat.succ_mul]
        omega
    have hLall : L_all.length = QParam s + mParam (s + 1) * (2 * n + 3 * P) := by
      dsimp only [L_all, L_pref]
      rw [List.length_append, listOfFin_length, hflat_len, listOfFin_length]
    rw [hLall]
    have hP_le : P ≤ mParam s * n := Nat.mul_le_mul_left _ hn
    have hm_le : mParam s ≤ mParam (s + 1) := by simp [mParam]
    have hP_le2 : P ≤ mParam (s + 1) * n := Nat.le_trans hP_le (Nat.mul_le_mul_right _ hm_le)
    have h1 : 2 * n + 3 * P ≤ 5 * mParam (s + 1) * n := by
      have hm1 : 1 ≤ mParam (s + 1) := mParam_pos _
      have h2n : 2 * n ≤ 2 * mParam (s + 1) * n := by
        have : 2 ≤ 2 * mParam (s + 1) := by omega
        exact Nat.mul_le_mul_right n this
      have h3P : 3 * P ≤ 3 * mParam (s + 1) * n := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 3 hP_le2
      have hsum : 2 * mParam (s + 1) * n + 3 * mParam (s + 1) * n = 5 * mParam (s + 1) * n := by
        rw [← Nat.add_mul]
        have : 2 * mParam (s + 1) + 3 * mParam (s + 1) = 5 * mParam (s + 1) := by omega
        rw [this]
      omega
    have h2 : mParam (s + 1) * (2 * n + 3 * P) ≤ 5 * (mParam (s + 1)) ^ 2 * n := by
      have := Nat.mul_le_mul_left (mParam (s + 1)) h1
      have hsq : mParam (s + 1) * (5 * mParam (s + 1) * n) = 5 * (mParam (s + 1)) ^ 2 * n := by
        rw [Nat.pow_two]
        have ha : mParam (s + 1) * (5 * mParam (s + 1) * n) = (mParam (s + 1) * (5 * mParam (s + 1))) * n :=
          (Nat.mul_assoc _ _ _).symm
        have hb : mParam (s + 1) * (5 * mParam (s + 1)) = 5 * (mParam (s + 1) * mParam (s + 1)) := by
          rw [Nat.mul_comm (mParam (s + 1)) (5 * mParam (s + 1)), Nat.mul_assoc]
        rw [ha, hb]
      omega
    have h3 : QParam s ≤ (mParam (s + 1)) ^ 2 * n := by
      have hsq1 : 1 ≤ (mParam (s + 1)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_pos (mParam_pos _) (mParam_pos _)
      calc QParam s ≤ n := hn
        _ = 1 * n := (Nat.one_mul _).symm
        _ ≤ (mParam (s + 1)) ^ 2 * n := Nat.mul_le_mul_right n hsq1
    have h4 : (mParam (s + 1)) ^ 2 * n + 5 * (mParam (s + 1)) ^ 2 * n = 6 * (mParam (s + 1)) ^ 2 * n := by
      rw [← Nat.add_mul]
      have : (mParam (s + 1)) ^ 2 + 5 * (mParam (s + 1)) ^ 2 = 6 * (mParam (s + 1)) ^ 2 := by omega
      rw [this]
    omega
  · -- Membership proof across the 5 zones
    intro j pos hj1 hj2 hpos_le
    -- Helper: j is in listOfFin (mParam (s + 1)) (fun i => i.val + 1)
    have hj_mem : j ∈ listOfFin (mParam (s + 1)) (fun i => i.val + 1) := by
      have := mem_listOfFin (mParam (s + 1)) (fun i => i.val + 1) ⟨j - 1, by omega⟩
      have heq : j - 1 + 1 = j := by omega
      rwa [heq] at this
    by_cases hz1 : pos + n ≤ RParam s
    · -- Zone 1: prefix F_s
      apply List.mem_append_left
      let r : Fin (QParam s) := ⟨pos % QParam s, Nat.mod_lt pos hQpos⟩
      have hmem := mem_listOfFin (QParam s) (fun r => ((fun t : Fin n => W s 1 ((r.val + t.val) % QParam s)), r.val)) r
      have heq : ((fun t : Fin n => W (s + 1) j (pos + t.val)), pos % QParam s) =
                 ((fun t : Fin n => W s 1 ((r.val + t.val) % QParam s)), r.val) := by
        apply Prod.ext
        · funext t; dsimp only
          rw [W_prefix_eq s j (pos + t.val) hs (by omega)]
          have hmod : (pos + t.val) % QParam s = (pos % QParam s + t.val) % QParam s := by
            rw [Nat.add_mod pos t.val, Nat.add_mod (pos % QParam s) t.val, Nat.mod_mod]
          rw [hmod]
        · rfl
      rw [heq]; exact hmem
    · by_cases hz5 : QParam (s + 1) - RParam s ≤ pos
      · -- Zone 5: suffix F_s
        apply List.mem_append_left
        let r : Fin (QParam s) := ⟨pos % QParam s, Nat.mod_lt pos hQpos⟩
        have hmem := mem_listOfFin (QParam s) (fun r => ((fun t : Fin n => W s 1 ((r.val + t.val) % QParam s)), r.val)) r
        have heq : ((fun t : Fin n => W (s + 1) j (pos + t.val)), pos % QParam s) =
                   ((fun t : Fin n => W s 1 ((r.val + t.val) % QParam s)), r.val) := by
          apply Prod.ext
          · funext t; dsimp only
            rw [W_suffix_eq s j (pos + t.val) hs (by omega) (by omega)]
            have hmod : (pos + t.val) % QParam s = (pos % QParam s + t.val) % QParam s := by
              rw [Nat.add_mod pos t.val, Nat.add_mod (pos % QParam s) t.val, Nat.mod_mod]
            rw [hmod]
          · rfl
        rw [heq]; exact hmem
      · -- Otherwise in Zone 2, Zone 3, or Zone 4 -> in L_for_j j
        apply List.mem_append_right
        rw [List.mem_flatMap]
        refine ⟨j, hj_mem, ?_⟩
        dsimp only [L_for_j]
        by_cases hz2 : pos < mainStart
        · -- Zone 2: RParam s - n <= pos < RParam s + P
          apply List.mem_append_left
          apply List.mem_append_left
          have hlo : RParam s - n ≤ pos := by omega
          have hu_lt : pos - (RParam s - n) < n + P := by dsimp only [mainStart, P] at *; omega
          have hmem := mem_listOfFin (n + P) (fun u =>
            let p := (RParam s - n) + u.val
            ((fun t : Fin n => W (s + 1) j (p + t.val)), p % QParam s)) ⟨pos - (RParam s - n), hu_lt⟩
          have hp_eq : (RParam s - n) + (pos - (RParam s - n)) = pos := by omega
          simpa only [hp_eq] using hmem
        · by_cases hz3 : pos + n ≤ mainEnd
          · -- Zone 3: mainStart <= pos and pos + n <= mainEnd
            apply List.mem_append_left
            apply List.mem_append_right
            let uVal : Nat := (pos - mainStart) % P
            have hu_lt : uVal < P := Nat.mod_lt _ hPpos
            have hmem := mem_listOfFin P (fun u =>
              let p := mainStart + u.val
              ((fun t : Fin n => W (s + 1) j (p + t.val)), p % QParam s)) ⟨uVal, hu_lt⟩
            have heq : ((fun t : Fin n => W (s + 1) j (pos + t.val)), pos % QParam s) =
                       ((fun t : Fin n => W (s + 1) j (mainStart + uVal + t.val)), (mainStart + uVal) % QParam s) := by
              have hP_dvd : QParam s ∣ P := ⟨mParam s, Nat.mul_comm _ _⟩
              have hms_dvd : QParam s ∣ mainStart := by
                dsimp only [mainStart]
                exact Nat.dvd_add (QParam_dvd_RParam s) hP_dvd
              have hpos_mod : (mainStart + uVal) % QParam s = pos % QParam s := by
                have hdiff : pos = mainStart + (pos - mainStart) := by omega
                have hdm : P * ((pos - mainStart) / P) + uVal = pos - mainStart :=
                  Nat.div_add_mod (pos - mainStart) P
                have h1 : pos = (mainStart + uVal) + P * ((pos - mainStart) / P) := by omega
                rw [h1]
                rcases hP_dvd with ⟨c, hc⟩
                have h2 : P * ((pos - mainStart) / P) = QParam s * (c * ((pos - mainStart) / P)) := by
                  rw [hc, Nat.mul_assoc]
                rw [h2, Nat.add_comm (mainStart + uVal) _, Nat.mul_add_mod]
              apply Prod.ext
              · funext t; dsimp only
                rw [W_succ s j (pos + t.val) hs, W_succ s j (mainStart + uVal + t.val) hs]
                have hrem : (pos + t.val) % QParam s = (mainStart + uVal + t.val) % QParam s := by
                  rw [Nat.add_mod, ← hpos_mod, ← Nat.add_mod]
                rw [hrem]
                -- Compare block indices s1 = (pos + t.val) / QParam s and s2 = (mainStart + uVal + t.val) / QParam s
                let s1 := (pos + t.val) / QParam s
                let s2 := (mainStart + uVal + t.val) / QParam s
                have hs1_lt : s1 < totalBlocks s := by
                  rw [Nat.div_lt_iff_lt_mul hQpos, ← hQeq]; omega
                have hs2_lt : s2 < totalBlocks s := by
                  have hlt : mainStart + uVal + t.val < QParam (s + 1) := by
                    -- uVal < P and t.val < n, and mainStart <= pos, pos + n <= mainEnd => n <= mainEnd - mainStart = qRep * P
                    -- Wait: what if mainStart + uVal + t.val >= mainEnd?
                    -- Check! uVal = (pos - mainStart) % P <= pos - mainStart!
                    have hule : uVal ≤ pos - mainStart := Nat.mod_le _ _
                    omega
                  rw [Nat.div_lt_iff_lt_mul hQpos, ← hQeq]; exact hlt
                rw [Nat.mod_eq_of_lt hs1_lt, Nat.mod_eq_of_lt hs2_lt]
                have hule : uVal ≤ pos - mainStart := Nat.mod_le _ _
                have hms_div : mainStart = (rBlocks s + mParam s) * QParam s := by
                  dsimp only [mainStart]; rw [Nat.add_mul, hReq]
                have hs1_ge : rBlocks s + mParam s ≤ s1 := by
                  rw [Nat.le_div_iff_mul_le hQpos, ← hms_div]; omega
                have hs2_ge : rBlocks s + mParam s ≤ s2 := by
                  rw [Nat.le_div_iff_mul_le hQpos, ← hms_div]; omega
                have hme_div : mainEnd = (rBlocks s + mParam s + qRep * mParam s) * QParam s := by
                  dsimp only [mainEnd]; rw [Nat.add_mul, hms_div]
                have hs1_hi : s1 < rBlocks s + mParam s + qRep * mParam s := by
                  rw [Nat.div_lt_iff_lt_mul hQpos, ← hme_div]; omega
                have hs2_hi : s2 < rBlocks s + mParam s + qRep * mParam s := by
                  rw [Nat.div_lt_iff_lt_mul hQpos, ← hme_div]; omega
                have htb_bound : rBlocks s + mParam s + qRep * mParam s ≤ totalBlocks s - rBlocks s := by
                  have htb := transBlocks_lt_totalBlocks s
                  have hq_le : qRep * mParam s ≤ mainBlocks s := Nat.div_mul_le_self (mainBlocks s) (mParam s)
                  unfold mainBlocks transBlocks at *; omega
                -- Show (s1 - (rBlocks s + mParam s)) % mParam s = (s2 - (rBlocks s + mParam s)) % mParam s
                have hs_mod : (s1 - (rBlocks s + mParam s)) % mParam s = (s2 - (rBlocks s + mParam s)) % mParam s := by
                  have hdm : P * ((pos - mainStart) / P) + uVal = pos - mainStart :=
                    Nat.div_add_mod (pos - mainStart) P
                  have hdiff : pos + t.val = (mainStart + uVal + t.val) + mParam s * ((pos - mainStart) / P) * QParam s := by
                    have hmul_eq : mParam s * ((pos - mainStart) / P) * QParam s = P * ((pos - mainStart) / P) := by
                      dsimp only [P]; rw [Nat.mul_right_comm]
                    rw [hmul_eq]; omega
                  have hs_eq : s1 = s2 + mParam s * ((pos - mainStart) / P) := by
                    dsimp only [s1, s2]
                    rw [hdiff, Nat.add_mul_div_right _ _ hQpos]
                  have hsub : s1 - (rBlocks s + mParam s) = (s2 - (rBlocks s + mParam s)) + mParam s * ((pos - mainStart) / P) := by
                    omega
                  rw [hsub, Nat.add_comm (s2 - (rBlocks s + mParam s)) _, Nat.mul_add_mod]
                have hq1_lt : s1 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s := by
                  dsimp only [qRep] at hs1_hi; omega
                have hq2_lt : s2 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s := by
                  dsimp only [qRep] at hs2_hi; omega
                rw [subType_main_periodic s j s1 s2 hs1_ge (by omega) hs2_ge (by omega) hq1_lt hq2_lt hs_mod]
              · exact hpos_mod.symm
            rw [heq]; exact hmem
          · -- Zone 4: mainEnd - n <= pos < QParam (s + 1) - RParam s
            apply List.mem_append_right
            have hlo : mainEnd - n ≤ pos := by omega
            have hu_lt : pos - (mainEnd - n) < n + P := by omega
            have hmem := mem_listOfFin (n + P) (fun u =>
              let p := (mainEnd - n) + u.val
              ((fun t : Fin n => W (s + 1) j (p + t.val)), p % QParam s)) ⟨pos - (mainEnd - n), hu_lt⟩
            have hp_eq : (mainEnd - n) + (pos - (mainEnd - n)) = pos := by omega
            simpa only [hp_eq] using hmem

/-- Helper: (x % (a * c)) % a = x % a for integers. -/
theorem int_emod_mul_left (x a c : Int) : (x % (a * c)) % a = x % a := by
  have hdm := Int.emod_add_mul_ediv x (a * c)
  have h1 : x = a * (c * (x / (a * c))) + x % (a * c) := by
    rw [← Int.mul_assoc]; omega
  have h2 := Int.mul_add_emod_self_left a (c * (x / (a * c))) (x % (a * c))
  rw [← h1] at h2
  exact h2.symm

/-- Helper: build all periodic binary strings of length n with periods 2^d * A <= n (1 <= d <= D). -/
def buildPer (n A r : Nat) : Nat → List (Fin n → Bool)
  | 0 => []
  | d + 1 =>
    let prev := buildPer n A r d
    if 2 ^ (d + 1) * A ≤ n then
      let L_d := listOfFin (2 ^ (d + 1)) (fun q =>
        let per := 2 ^ (d + 1) * A
        let rx := r + q.val * A
        fun i : Fin n => decide ((rx + i.val) % per = 0))
      L_d ++ prev
    else prev

/-- Helper: count all length-n binary strings of T0(x0 + i, y*) on a single row y* with Q_{k+2} | y*,
    given r = (x0 % aParam (k + 1)).toNat. Total count <= 3 * n / aParam (k + 1) + 2. -/
theorem single_row_patterns (k n r : Nat) (hr : r < aParam (k + 1)) :
    ∃ L : List (Fin n → Bool),
      L.length ≤ 3 * n / aParam (k + 1) + 2 ∧
      ∀ (x0 yStar : Int),
        (x0 % (aParam (k + 1) : Int)).toNat = r →
        (QParam (k + 2) : Int) ∣ yStar →
        (fun i : Fin n => T0 (x0 + (i.val : Int)) yStar) ∈ L := by
  let A := aParam (k + 1)
  have hApos : 0 < A := aParam_pos (k + 1)
  let pFalse : Fin n → Bool := fun _ => false
  let offset : Nat := (A - r) % A
  let L_single : List (Fin n → Bool) :=
    listOfFin (n / A + 1) (fun q => fun i : Fin n => decide (i.val = offset + q.val * A))
  have hbuild_len : ∀ D : Nat, (buildPer n A r D).length ≤ 2 * (n / A) := by
    have hsum : ∀ D : Nat, (buildPer n A r D).length ≤ if 2 ^ D * A ≤ n then 2 ^ (D + 1) - 2 else 2 * (n / A) := by
      intro D
      induction D with
      | zero =>
        simp only [buildPer, List.length_nil]
        split <;> omega
      | succ D ih =>
        unfold buildPer
        by_cases hle : 2 ^ (D + 1) * A ≤ n
        · have hle_prev : 2 ^ D * A ≤ n := by
            have hpow : 2 ^ D ≤ 2 ^ (D + 1) := by rw [Nat.pow_succ]; omega
            exact Nat.le_trans (Nat.mul_le_mul_right A hpow) hle
          simp only [hle, hle_prev, ↓reduceIte, List.length_append, listOfFin_length] at ih ⊢
          have hpow : 2 ^ (D + 2) = 2 ^ (D + 1) + 2 ^ (D + 1) := by rw [Nat.pow_succ]; omega
          have hpos : 2 ≤ 2 ^ (D + 1) := by
            have := pow2_pos D; rw [Nat.pow_succ]; omega
          omega
        · simp only [hle, ↓reduceIte]
          by_cases hle_prev : 2 ^ D * A ≤ n
          · simp only [hle_prev, ↓reduceIte] at ih
            have hdiv : 2 ^ D ≤ n / A := (Nat.le_div_iff_mul_le hApos).mpr hle_prev
            have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ]; omega
            omega
          · simp only [hle_prev, ↓reduceIte] at ih
            exact ih
    intro D
    have hD := hsum D
    split at hD
    · rename_i hle
      have hdiv : 2 ^ D ≤ n / A := (Nat.le_div_iff_mul_le hApos).mpr hle
      have hpow : 2 ^ (D + 1) = 2 * 2 ^ D := by rw [Nat.pow_succ]; omega
      omega
    · exact hD
  let L_all := pFalse :: (L_single ++ buildPer n A r n)
  refine ⟨L_all, ?_, ?_⟩
  · dsimp only [L_all, L_single]
    simp only [List.length_cons, List.length_append, listOfFin_length]
    have hbl := hbuild_len n
    have hdiv3 : n / A + 2 * (n / A) ≤ 3 * n / A := by
      have h1 : 3 * (n / A) * A ≤ 3 * n := by
        rw [Nat.mul_assoc]
        exact Nat.mul_le_mul_left 3 (Nat.div_mul_le_self n A)
      have h2 : 3 * (n / A) ≤ 3 * n / A := (Nat.le_div_iff_mul_le hApos).mpr h1
      omega
    dsimp only [A] at hbl hdiv3 ⊢
    omega
  · intro x0 yStar hrx hdvd_y
    by_cases hy0 : yStar = 0
    · apply List.mem_cons_self |> fun h => by
        have heq : (fun i : Fin n => T0 (x0 + (i.val : Int)) yStar) = pFalse := by
          funext i; simp [T0, hy0, pFalse]
        rw [heq]; exact h
    · have hv_ge : k + 2 ≤ vQ yStar :=
        (QParam_dvd_iff_le_vQ yStar hy0 (k + 2)).mp (Int.ofNat_dvd_left.mp hdvd_y)
      let m := vQ yStar
      let per := aParam m
      have hper_pos : 0 < per := aParam_pos m
      by_cases hbig : n < per
      · by_cases hex : ∃ i : Fin n, T0 (x0 + (i.val : Int)) yStar = true
        · rcases hex with ⟨i0, hi0⟩
          apply List.mem_cons_of_mem
          apply List.mem_append_left
          have hdvd_i0 : (per : Int) ∣ (x0 + (i0.val : Int)) := ((T0_true_iff _ _).mp hi0).2
          have hAdvd_per : (A : Int) ∣ (per : Int) :=
            Int.ofNat_dvd.mpr (aParam_dvd_mono (by omega : k + 1 ≤ m))
          have hAdvd_i0 : (A : Int) ∣ (x0 + (i0.val : Int)) := Int.dvd_trans hAdvd_per hdvd_i0
          have hnn := Int.emod_nonneg x0 (by omega : (A : Int) ≠ 0)
          have hrx_eq : (r : Int) = x0 % (A : Int) := by
            have h1 : ((x0 % (A : Int)).toNat : Int) = x0 % (A : Int) := Int.toNat_of_nonneg hnn
            rw [← hrx]; exact h1
          have hmod_i0 : i0.val % A = offset := by
            have h1 : (x0 + (i0.val : Int)) % (A : Int) = 0 := Int.dvd_iff_emod_eq_zero.mp hAdvd_i0
            have h2 : ((r : Int) + (i0.val : Int)) % (A : Int) = 0 := by
              rw [Int.add_emod, hrx_eq, Int.emod_emod, ← Int.add_emod]; exact h1
            have h3 : (r + i0.val) % A = 0 := by
              have : (((r + i0.val) % A : Nat) : Int) = ((r : Int) + (i0.val : Int)) % (A : Int) := rfl
              omega
            have h4 : (r + (i0.val % A)) % A = 0 := by
              rw [Nat.add_mod r (i0.val % A), Nat.mod_mod, ← Nat.add_mod]; exact h3
            have hlt : i0.val % A < A := Nat.mod_lt _ hApos
            dsimp only [offset]
            by_cases hr0 : r = 0
            · subst hr0; simp at h4 ⊢; exact h4
            · have hsum_lt : r + i0.val % A < 2 * A := by omega
              have hsum_pos : 0 < r + i0.val % A := by omega
              have hsum_eq : r + i0.val % A = A := by
                have hd : A ∣ (r + i0.val % A) := Nat.dvd_of_mod_eq_zero h4
                rcases hd with ⟨c, hc⟩
                cases c with
                | zero => simp at hc; omega
                | succ c' =>
                  cases c' with
                  | zero => rw [Nat.mul_one] at hc; exact hc
                  | succ c'' =>
                    have hle2 : 2 ≤ c'' + 1 + 1 := by omega
                    have hmul2 : 2 * A ≤ A * (c'' + 1 + 1) := by
                      rw [Nat.mul_comm 2 A]; exact Nat.mul_le_mul_left A hle2
                    omega
              have hsub_lt : A - r < A := by omega
              rw [Nat.mod_eq_of_lt hsub_lt]; omega
          let q : Nat := i0.val / A
          have hq_lt : q < n / A + 1 := by
            have : i0.val / A ≤ n / A := Nat.div_le_div_right (Nat.le_of_lt i0.isLt)
            omega
          have hi0_eq : i0.val = offset + q * A := by
            have hdm : A * q + i0.val % A = i0.val := Nat.div_add_mod i0.val A
            rw [hmod_i0, Nat.mul_comm A q] at hdm; omega
          have hmem := mem_listOfFin (n / A + 1)
            (fun q => fun i : Fin n => decide (i.val = offset + q.val * A)) ⟨q, hq_lt⟩
          have heq : (fun i : Fin n => T0 (x0 + (i.val : Int)) yStar) =
                     (fun i : Fin n => decide (i.val = offset + q * A)) := by
            funext i
            rw [← hi0_eq]
            by_cases hieq : i.val = i0.val
            · have hfin : i = i0 := Fin.ext hieq
              subst hfin; simp [hi0]
            · simp only [hieq, decide_false]
              cases hb : T0 (x0 + (i.val : Int)) yStar
              · rfl
              · exfalso
                have hdvd_i : (per : Int) ∣ (x0 + (i.val : Int)) := ((T0_true_iff _ _).mp hb).2
                have hdiff : (per : Int) ∣ ((i.val : Int) - (i0.val : Int)) := by
                  have : (i.val : Int) - (i0.val : Int) = (x0 + (i.val : Int)) - (x0 + (i0.val : Int)) := by omega
                  rw [this]; exact Int.dvd_sub hdvd_i hdvd_i0
                have hne : ((i.val : Int) - (i0.val : Int)).natAbs ≠ 0 := by omega
                have hle := Nat.le_of_dvd (by omega) (Int.ofNat_dvd_left.mp hdiff)
                have hlt_abs : ((i.val : Int) - (i0.val : Int)).natAbs < n := by
                  have hi_lt := i.isLt; have hi0_lt := i0.isLt; omega
                omega
          rw [heq]; exact hmem
        · apply List.mem_cons_self |> fun h => by
            have heq : (fun i : Fin n => T0 (x0 + (i.val : Int)) yStar) = pFalse := by
              funext i
              cases hb : T0 (x0 + (i.val : Int)) yStar
              · rfl
              · exact absurd ⟨i, hb⟩ hex
            rw [heq]; exact h
      · apply List.mem_cons_of_mem
        apply List.mem_append_right
        let d : Nat := m - (k + 1)
        have hd1 : 1 ≤ d := by omega
        have hper_eq : per = 2 ^ d * A := by
          dsimp only [per, A, aParam]
          have hm_eq : m = d + (k + 1) := by omega
          rw [hm_eq, Nat.pow_add]
        have hper_le : 2 ^ d * A ≤ n := by omega
        have hd_le_n : d ≤ n := by
          have hpow : d < 2 ^ d := by
            clear hper_le; induction d with
            | zero => decide
            | succ d' ih => rw [Nat.pow_succ]; omega
          have h1 : 2 ^ d ≤ 2 ^ d * A := Nat.le_mul_of_pos_right _ hApos
          omega
        let rx0 : Nat := (x0 % (per : Int)).toNat
        have hnn_p := Int.emod_nonneg x0 (by omega : (per : Int) ≠ 0)
        have hlt_p := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (per : Int))
        have hrx0_eq : (rx0 : Int) = x0 % (per : Int) := Int.toNat_of_nonneg hnn_p
        have hrx0_lt : rx0 < per := by omega
        have hrx0_modA : rx0 % A = r := by
          have hAdvd_per : (A : Int) ∣ (per : Int) :=
            Int.ofNat_dvd.mpr (aParam_dvd_mono (by omega : k + 1 ≤ m))
          have h1 : (rx0 : Int) % (A : Int) = x0 % (A : Int) := by
            rw [hrx0_eq]
            rcases hAdvd_per with ⟨c, hc⟩
            rw [hc]
            exact int_emod_mul_left x0 (A : Int) c
          have hnnA := Int.emod_nonneg x0 (by omega : (A : Int) ≠ 0)
          have hrx_eq : (r : Int) = x0 % (A : Int) := by
            have h2 := Int.toNat_of_nonneg hnnA; rw [← hrx]; exact h2
          have h2 : ((rx0 % A : Nat) : Int) = (rx0 : Int) % (A : Int) := rfl
          omega
        let q : Nat := rx0 / A
        have hq_lt : q < 2 ^ d := by
          rw [Nat.div_lt_iff_lt_mul hApos, ← hper_eq]; exact hrx0_lt
        have hrx0_decomp : r + q * A = rx0 := by
          have hdm : A * q + rx0 % A = rx0 := Nat.div_add_mod rx0 A
          rw [hrx0_modA, Nat.mul_comm A q] at hdm; omega
        have hfn_eq : (fun i : Fin n => T0 (x0 + (i.val : Int)) yStar) =
                      (fun i : Fin n => decide ((r + q * A + i.val) % (2 ^ d * A) = 0)) := by
          funext i
          rw [hrx0_decomp, ← hper_eq]
          unfold T0
          simp only [hy0, ↓reduceIte]
          have hmod_eq : (x0 + (i.val : Int)) % (per : Int) = (((rx0 + i.val) % per : Nat) : Int) := by
            rw [Int.add_emod, ← hrx0_eq]
            have : (i.val : Int) % (per : Int) = (((i.val % per : Nat) : Int)) := rfl
            rw [this]
            have h1 : ((rx0 : Int) + ((i.val % per : Nat) : Int)) % (per : Int) =
                      (((rx0 + i.val % per) % per : Nat) : Int) := rfl
            rw [h1]
            have h2 : (rx0 + i.val % per) % per = (rx0 + i.val) % per := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            rw [h2]
          rw [hmod_eq]
          cases hdec : decide ((rx0 + i.val) % per = 0)
          · simp only [decide_eq_false_iff_not] at hdec ⊢; omega
          · simp only [decide_eq_true_eq] at hdec ⊢; omega
        rw [hfn_eq]
        have hmem_D : ∀ D : Nat, d ≤ D →
            (fun i : Fin n => decide ((r + q * A + i.val) % (2 ^ d * A) = 0)) ∈ buildPer n A r D := by
          intro D
          induction D with
          | zero => intro hle; omega
          | succ D ih =>
            intro hle
            unfold buildPer
            by_cases heq : d = D + 1
            · rw [← heq]
              simp only [hper_le, ↓reduceIte]
              apply List.mem_append_left
              exact mem_listOfFin (2 ^ d) (fun q' =>
                let per := 2 ^ d * A
                let rx := r + q'.val * A
                fun i : Fin n => decide ((rx + i.val) % per = 0)) ⟨q, hq_lt⟩
            · have hle' : d ≤ D := by omega
              split
              · exact List.mem_append_right _ (ih hle')
              · exact ih hle'
        exact hmem_D n hd_le_n

/-- Theorem 3: Quadratic patch complexity p_T(n) <= 8 * n^2 for all n >= RParam 1. -/
theorem quadratic_complexity_ge_R1 (n : Nat) (hn : RParam 1 ≤ n) :
    ComplexityBound n (8 * n * n) := by
  rcases exists_scale_k n hn with ⟨k, hk, hRk_le, hn_lt_Rk1⟩
  have hQpos_k : 0 < QParam k := QParam_pos k
  have hQpos_k1 : 0 < QParam (k + 1) := QParam_pos (k + 1)
  have hQpos_k2 : 0 < QParam (k + 2) := QParam_pos (k + 2)
  have hApos_k : 0 < aParam k := aParam_pos k
  have hApos_k1 : 0 < aParam (k + 1) := aParam_pos (k + 1)
  -- Helper: evaluate T0(x, y) when y ≠ 0 and vQ y <= s using only (x % aParam s, y % QParam s)
  -- More directly: build the 4 lists L1, L2, L3, L4 for our 4 exhaustive cases!
  -- CASE 1: [y0, y0 + n) contains a multiple y* of QParam (k + 2)
  -- For each j < n and r < aParam (k + 1), use single_row_patterns k n r!
  let L1_for_jr (j : Fin n) (r : Fin (aParam (k + 1))) : List (Fin n → Fin n → Bool × Bool) :=
    let Lrow := Classical.choose (single_row_patterns k n r.val r.isLt)
    Lrow.map (fun rowFn => fun i t =>
      let yVal := W (k + 1) 1 ((((t.val : Int) - (j.val : Int)) % (QParam (k + 1) : Int)).toNat)
      let t0Val := if t.val = j.val then rowFn i
                   else T0 ((r.val : Int) + (i.val : Int)) ((t.val : Int) - (j.val : Int))
      (yVal, t0Val))
  let L1 : List (Fin n → Fin n → Bool × Bool) :=
    (listProd (listOfFin n id) (listOfFin (aParam (k + 1)) id)).flatMap (fun p => L1_for_jr p.1 p.2)
  have hL1_len : L1.length ≤ 5 * n * n := by
    have hbound : ∀ (p : Fin n × Fin (aParam (k + 1))),
        (L1_for_jr p.1 p.2).length ≤ 3 * n / aParam (k + 1) + 2 := by
      intro p
      dsimp only [L1_for_jr]
      rw [List.length_map]
      exact (Classical.choose_spec (single_row_patterns k n p.2.val p.2.isLt)).1
    have hflat_le : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
        (∀ x, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
      intro α β xs f B hB
      induction xs with
      | nil => simp
      | cons x t ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have := hB x; omega
    have h1 := hflat_le (listProd (listOfFin n id) (listOfFin (aParam (k + 1)) id))
      (fun p => L1_for_jr p.1 p.2) (3 * n / aParam (k + 1) + 2) hbound
    rw [listProd_length, listOfFin_length, listOfFin_length] at h1
    have ha_le_n : aParam (k + 1) ≤ n := by
      have h1 : aParam (k + 1) ≤ rBlocks k := by
        unfold rBlocks
        have hm : 1 ≤ (mParam (k + 2)) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_pos (mParam_pos _) (mParam_pos _)
        have h6 : 1 ≤ 6 * (mParam (k + 2)) ^ 2 := by omega
        calc aParam (k + 1) = 1 * aParam (k + 1) := (Nat.one_mul _).symm
          _ ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := Nat.mul_le_mul_right _ h6
      have h2 : rBlocks k ≤ RParam k := by
        rw [← rBlocks_mul_QParam]; exact Nat.le_mul_of_pos_right _ hQpos_k
      omega
    have h2 : aParam (k + 1) * (3 * n / aParam (k + 1) + 2) ≤ 5 * n := by
      rw [Nat.mul_add]
      have hdm : aParam (k + 1) * (3 * n / aParam (k + 1)) ≤ 3 * n := by
        rw [Nat.mul_comm]; exact Nat.div_mul_le_self (3 * n) (aParam (k + 1))
      omega
    calc L1.length ≤ n * aParam (k + 1) * (3 * n / aParam (k + 1) + 2) := h1
      _ = n * (aParam (k + 1) * (3 * n / aParam (k + 1) + 2)) := Nat.mul_assoc _ _ _
      _ ≤ n * (5 * n) := Nat.mul_le_mul_left n h2
      _ = 5 * n * n := by rw [Nat.mul_left_comm, Nat.mul_assoc]
  -- CASE 2: [y0, y0 + n) contains NO multiple of Q_{k+2}, R_k <= n < Q_{k+1}, contains multiple y* of Q_{k+1}
  let L2 : List (Fin n → Fin n → Bool × Bool) :=
    let pairsJ := listProd (listOfFin (mParam (k + 1)) (fun i => i.val + 1))
                           (listOfFin (mParam (k + 1)) (fun i => i.val + 1))
    let pairsJR := listProd (listOfFin n id) (listOfFin (aParam (k + 1)) id)
    (listProd pairsJ pairsJR).map (fun ((j1, j2), (j, r)) =>
      fun i t =>
        let yVal := if t.val < j.val
                    then W (k + 1) j1 (QParam (k + 1) - (j.val - t.val))
                    else W (k + 1) j2 (t.val - j.val)
        let t0Val := if t.val = j.val
                     then decide (((r.val + i.val) % aParam (k + 1)) = 0)
                     else T0 ((r.val : Int) + (i.val : Int)) ((t.val : Int) - (j.val : Int))
        (yVal, t0Val))
  have hL2_len : L2.length ≤ n * n := by
    dsimp only [L2]
    rw [List.length_map, listProd_length, listProd_length, listProd_length,
        listOfFin_length, listOfFin_length, listOfFin_length]
    have hcoeff : mParam (k + 1) * mParam (k + 1) * aParam (k + 1) ≤ RParam k := by
      have hm : mParam (k + 1) ≤ mParam (k + 2) := by simp [mParam]
      have hsq : mParam (k + 1) * mParam (k + 1) ≤ (mParam (k + 2)) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hm hm
      have h1 : mParam (k + 1) * mParam (k + 1) * aParam (k + 1) ≤
                6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) := by
        apply Nat.mul_le_mul_right
        omega
      unfold RParam
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hQpos_k)
    have hrearr : mParam (k + 1) * mParam (k + 1) * (n * aParam (k + 1)) =
                  (mParam (k + 1) * mParam (k + 1) * aParam (k + 1)) * n := by
      rw [Nat.mul_comm n (aParam (k + 1)), ← Nat.mul_assoc]
    rw [hrearr]
    exact Nat.mul_le_mul_right n (Nat.le_trans hcoeff hRk_le)
  -- CASE 3: [y0, y0 + n) contains NO multiple of Q_{k+1} (uses block_interior_pairs k n)
  have hQkle : QParam k ≤ n := Nat.le_trans (Nat.le_of_lt (QParam_lt_RParam k)) hRk_le
  rcases block_interior_pairs k n hk hQkle with ⟨L3_base, hL3_base_len, hL3_base_mem⟩
  let L3 : List (Fin n → Fin n → Bool × Bool) :=
    (listProd L3_base (listOfFin (aParam k) id)).map (fun ((yFn, ry), rx) =>
      fun i t =>
        let yVal := yFn t
        -- Since [y0, y0 + n) has no multiple of Q_{k+1}, every row has Q_{k+1} ∤ (y0 + t),
        -- and y0 % Q_k = ry, so Q_k | (y0 + t) iff Q_k | (ry + t);
        -- wait: if Q_k | (y0 + t), vQ (y0 + t) = k; else vQ (y0 + t) = vQ (ry + t) < k!
        let t0Val := if (ry + t.val) % QParam k = 0
                     then decide ((rx.val + i.val) % aParam k = 0)
                     else T0 ((rx.val : Int) + (i.val : Int)) ((ry : Int) + (t.val : Int))
        (yVal, t0Val))
  have hL3_len : L3.length ≤ n * n := by
    dsimp only [L3]
    rw [List.length_map, listProd_length, listOfFin_length]
    have hcoeff : 6 * (mParam (k + 1)) ^ 2 * aParam k ≤ RParam k := by
      have hm : mParam (k + 1) ≤ mParam (k + 2) := by simp [mParam]
      have hsq : (mParam (k + 1)) ^ 2 ≤ (mParam (k + 2)) ^ 2 := by
        rw [Nat.pow_two, Nat.pow_two]; exact Nat.mul_le_mul hm hm
      have ha : aParam k ≤ aParam (k + 1) := aParam_le_mono (by omega)
      have h1 : 6 * (mParam (k + 1)) ^ 2 * aParam k ≤ 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 6 hsq) ha
      unfold RParam
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hQpos_k)
    calc L3_base.length * aParam k
        ≤ (6 * (mParam (k + 1)) ^ 2 * n) * aParam k := Nat.mul_le_mul_right _ hL3_base_len
      _ = (6 * (mParam (k + 1)) ^ 2 * aParam k) * n := by rw [Nat.mul_right_comm]
      _ ≤ n * n := Nat.mul_le_mul_right n (Nat.le_trans hcoeff hRk_le)
  -- CASE 4: [y0, y0 + n) contains NO multiple of Q_{k+2}, and Q_{k+1} <= n < R_{k+1}
  let L4 : List (Fin n → Fin n → Bool × Bool) :=
    if hQn : QParam (k + 1) ≤ n then
      let L4_base := Classical.choose (block_interior_pairs (k + 1) n (by omega) hQn)
      (listProd L4_base (listOfFin (aParam (k + 1)) id)).map (fun ((yFn, ry), rx) =>
        fun i t =>
          let yVal := yFn t
          let t0Val := if (ry + t.val) % QParam (k + 1) = 0
                       then decide ((rx.val + i.val) % aParam (k + 1) = 0)
                       else T0 ((rx.val : Int) + (i.val : Int)) ((ry : Int) + (t.val : Int))
          (yVal, t0Val))
    else []
  have hL4_len : L4.length ≤ n * n := by
    dsimp only [L4]
    split
    · rename_i hQn
      rw [List.length_map, listProd_length, listOfFin_length]
      let L4_base := Classical.choose (block_interior_pairs (k + 1) n (by omega) hQn)
      have hbase_len : L4_base.length ≤ 6 * (mParam (k + 2)) ^ 2 * n :=
        (Classical.choose_spec (block_interior_pairs (k + 1) n (by omega) hQn)).1
      have hcoeff : 6 * (mParam (k + 2)) ^ 2 * aParam (k + 1) ≤ RParam k := by
        unfold RParam; exact Nat.le_mul_of_pos_right _ hQpos_k
      calc L4_base.length * aParam (k + 1)
          ≤ (6 * (mParam (k + 2)) ^ 2 * n) * aParam (k + 1) := Nat.mul_le_mul_right _ hbase_len
        _ = (6 * (mParam (k + 2)) ^ 2 * aParam (k + 1)) * n := by rw [Nat.mul_right_comm]
        _ ≤ n * n := Nat.mul_le_mul_right n (Nat.le_trans hcoeff hRk_le)
    · exact Nat.zero_le _
  -- Combine L1 ++ L2 ++ L3 ++ L4
  refine ⟨L1 ++ L2 ++ L3 ++ L4, ?_, ?_⟩
  · simp only [List.length_append]
    have h8 : 5 * n * n + n * n + n * n + n * n = 8 * n * n := by
      have : ∀ x : Nat, 5 * x + x + x + x = 8 * x := fun x => by omega
      have h5 : 5 * n * n = 5 * (n * n) := Nat.mul_assoc 5 n n
      have h8' : 8 * n * n = 8 * (n * n) := Nat.mul_assoc 8 n n
      rw [h5, h8']; exact this (n * n)
    omega
  · intro x0 y0
    -- Helper: T0(x0 + i, y) when y ≠ 0 and vQ y <= s depends only on (x0 % aParam s, y)
    have hT0_modX : ∀ (s : Nat) (x y : Int), vQ y ≤ s →
        T0 x y = T0 (((x % (aParam s : Int)).toNat : Int)) y := by
      intro s x y hvs
      by_cases hy0 : y = 0
      · simp [T0, hy0]
      · have hadvd : (aParam (vQ y) : Int) ∣ (aParam s : Int) :=
          Int.ofNat_dvd.mpr (aParam_dvd_mono hvs)
        have hposA : (0 : Int) < (aParam s : Int) := by have := aParam_pos s; omega
        have hnn := Int.emod_nonneg x (by omega : (aParam s : Int) ≠ 0)
        have hrx : (((x % (aParam s : Int)).toNat : Int)) = x % (aParam s : Int) :=
          Int.toNat_of_nonneg hnn
        have hiff : T0 x y = true ↔ T0 (x % (aParam s : Int)) y = true := by
          rw [T0_true_iff, T0_true_iff]
          constructor <;> rintro ⟨_, hd⟩ <;> refine ⟨hy0, ?_⟩
          · rcases hadvd with ⟨c, hc⟩
            have h1 : (x % (aParam s : Int)) % (aParam (vQ y) : Int) = x % (aParam (vQ y) : Int) := by
              rw [hc]; exact int_emod_mul_left x _ c
            exact Int.dvd_iff_emod_eq_zero.mpr (h1.trans (Int.dvd_iff_emod_eq_zero.mp hd))
          · rcases hadvd with ⟨c, hc⟩
            have h1 : (x % (aParam s : Int)) % (aParam (vQ y) : Int) = x % (aParam (vQ y) : Int) := by
              rw [hc]; exact int_emod_mul_left x _ c
            exact Int.dvd_iff_emod_eq_zero.mpr (h1.symm.trans (Int.dvd_iff_emod_eq_zero.mp hd))
        rw [hrx]
        cases hb1 : T0 x y <;> cases hb2 : T0 (x % (aParam s : Int)) y
        · rfl
        · exact absurd (hiff.mpr hb2) (by rw [hb1]; decide)
        · exact absurd (hiff.mp hb1) (by rw [hb2]; decide)
        · rfl
    have hT0_modX_add : ∀ (s : Nat) (x : Int) (i : Nat) (y : Int), vQ y ≤ s →
        T0 (x + (i : Int)) y = T0 (((x % (aParam s : Int)).toNat : Int) + (i : Int)) y := by
      intro s x i y hvs
      have h1 := hT0_modX s (x + (i : Int)) y hvs
      have h2 := hT0_modX s (((x % (aParam s : Int)).toNat : Int) + (i : Int)) y hvs
      have hposA : (0 : Int) < (aParam s : Int) := by have := aParam_pos s; omega
      have hnn := Int.emod_nonneg x (by omega : (aParam s : Int) ≠ 0)
      have hrx : (((x % (aParam s : Int)).toNat : Int)) = x % (aParam s : Int) := Int.toNat_of_nonneg hnn
      have hmod : (x + (i : Int)) % (aParam s : Int) = (((x % (aParam s : Int)).toNat : Int) + (i : Int)) % (aParam s : Int) := by
        rw [hrx, Int.add_emod x (i : Int), Int.add_emod (x % (aParam s : Int)) (i : Int), Int.emod_emod]
      rw [h1, h2, hmod]
    -- Split into the 4 exhaustive cases
    by_cases hc1 : ∃ j : Fin n, (QParam (k + 2) : Int) ∣ (y0 + (j.val : Int))
    · -- CASE 1
      apply List.mem_append_left
      apply List.mem_append_left
      apply List.mem_append_left
      rcases hc1 with ⟨j, hjdvd⟩
      have hnn := Int.emod_nonneg x0 (by omega : (aParam (k + 1) : Int) ≠ 0)
      have hlt := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (aParam (k + 1) : Int))
      let r : Fin (aParam (k + 1)) := ⟨(x0 % (aParam (k + 1) : Int)).toNat, by omega⟩
      dsimp only [L1]
      rw [List.mem_flatMap]
      refine ⟨(j, r), mem_listProd (mem_listOfFin n id j) (mem_listOfFin (aParam (k + 1)) id r), ?_⟩
      dsimp only [L1_for_jr]
      rw [List.mem_map]
      have hrow_mem := (Classical.choose_spec (single_row_patterns k n r.val r.isLt)).2 x0 (y0 + (j.val : Int)) rfl hjdvd
      refine ⟨fun i : Fin n => T0 (x0 + (i.val : Int)) (y0 + (j.val : Int)), hrow_mem, ?_⟩
      funext i t
      unfold patchAt T
      apply Prod.ext
      · -- Y coordinate: by Y_fixed_buffer (k + 1)
        rcases hjdvd with ⟨M, hM⟩
        have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 2) : Int) + ((t.val : Int) - (j.val : Int)) := by
          rw [Int.mul_comm]; omega
        rw [hy_eq]
        exact (Y_fixed_buffer (k + 1) M ((t.val : Int) - (j.val : Int)) (by omega) (by omega) (by omega)).symm
      · -- T0 coordinate
        by_cases htj : t.val = j.val
        · simp only [htj, ↓reduceIte]
        · simp only [htj, ↓reduceIte]
          rcases hjdvd with ⟨M, hM⟩
          have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 2) : Int) + ((t.val : Int) - (j.val : Int)) := by
            rw [Int.mul_comm]; omega
          have hdiff_ne : (t.val : Int) - (j.val : Int) ≠ 0 := by omega
          have hndvd : ¬ (QParam (k + 2) ∣ ((t.val : Int) - (j.val : Int)).natAbs) := by
            intro hd
            have hle := Nat.le_of_dvd (by omega) hd
            have hQR : RParam (k + 1) < QParam (k + 2) := RParam_lt_QParam_succ (k + 1) (by omega)
            have ht_lt := t.isLt; have hj_lt := j.isLt
            omega
          have hv_eq : vQ (y0 + (t.val : Int)) = vQ ((t.val : Int) - (j.val : Int)) := by
            rw [hy_eq]; exact vQ_add_mul_QParam (k + 2) M _ hdiff_ne hndvd
          have hv_le : vQ (y0 + (t.val : Int)) ≤ k + 1 := Decidable.byContradiction fun hgt => by
            have hle : k + 2 ≤ vQ ((t.val : Int) - (j.val : Int)) := by omega
            exact hndvd ((QParam_dvd_iff_le_vQ _ hdiff_ne (k + 2)).mpr hle)
          have hyt_ne : y0 + (t.val : Int) ≠ 0 := by
            intro h0
            have hd : (QParam (k + 2) : Int) ∣ ((t.val : Int) - (j.val : Int)) := by
              have : (t.val : Int) - (j.val : Int) = (QParam (k + 2) : Int) * (-M) := by
                rw [Int.mul_neg, Int.mul_comm]; omega
              exact ⟨-M, this⟩
            exact hndvd (Int.ofNat_dvd_left.mp hd)
          have hT0_eq_diff : T0 (x0 + (i.val : Int)) (y0 + (t.val : Int)) =
                             T0 (x0 + (i.val : Int)) ((t.val : Int) - (j.val : Int)) := by
            unfold T0; simp only [hyt_ne, hdiff_ne, hv_eq, ↓reduceIte]
          rw [hT0_eq_diff, hT0_modX_add (k + 1) x0 i.val ((t.val : Int) - (j.val : Int)) (by omega)]
    · -- No multiple of Q_{k+2} in [y0, y0 + n)
      by_cases hc3 : ∃ j : Fin n, (QParam (k + 1) : Int) ∣ (y0 + (j.val : Int))
      · -- Contains a multiple of Q_{k+1}, no multiple of Q_{k+2}
        by_cases hQn : QParam (k + 1) ≤ n
        · -- CASE 4: Q_{k+1} <= n < R_{k+1}, no multiple of Q_{k+2}
          apply List.mem_append_right
          dsimp only [L4]
          simp only [hQn, ↓reduceDIte, List.mem_map]
          -- [y0, y0 + n) lies inside a single Q_{k+2}-block M * Q_{k+2}
          let M : Int := y0 / (QParam (k + 2) : Int)
          let pos : Nat := (y0 % (QParam (k + 2) : Int)).toNat
          have hnnQ2 := Int.emod_nonneg y0 (by omega : (QParam (k + 2) : Int) ≠ 0)
          have hltQ2 := Int.emod_lt_of_pos y0 (by omega : (0 : Int) < (QParam (k + 2) : Int))
          have hpos_eq : (pos : Int) = y0 % (QParam (k + 2) : Int) := Int.toNat_of_nonneg hnnQ2
          have hy0_decomp : y0 = M * (QParam (k + 2) : Int) + (pos : Int) := by
            have hdm := Int.emod_add_mul_ediv y0 (QParam (k + 2) : Int)
            have hmul : (QParam (k + 2) : Int) * M = M * (QParam (k + 2) : Int) := Int.mul_comm _ _
            dsimp only [M] at hmul ⊢; omega
          have hpos_le : pos + n ≤ QParam (k + 2) := Decidable.byContradiction fun hgt => by
            let jVal : Nat := QParam (k + 2) - pos
            have hj_lt : jVal < n := by omega
            have hdvd : (QParam (k + 2) : Int) ∣ (y0 + (jVal : Int)) := by
              have : y0 + (jVal : Int) = (QParam (k + 2) : Int) * (M + 1) := by
                rw [Int.mul_add, Int.mul_one, Int.mul_comm (QParam (k + 2) : Int) M]; omega
              exact ⟨M + 1, this⟩
            exact hc1 ⟨⟨jVal, hj_lt⟩, hdvd⟩
          rcases Y_block_decomp (k + 2) M (by omega) with ⟨jBlk, hj1, hj2, hjBlk⟩
          have hpair_mem := (Classical.choose_spec (block_interior_pairs (k + 1) n (by omega) hQn)).2 jBlk pos hj1 hj2 hpos_le
          have hnnA := Int.emod_nonneg x0 (by omega : (aParam (k + 1) : Int) ≠ 0)
          have hltA := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (aParam (k + 1) : Int))
          let rx : Fin (aParam (k + 1)) := ⟨(x0 % (aParam (k + 1) : Int)).toNat, by omega⟩
          refine ⟨(((fun t : Fin n => W (k + 2) jBlk (pos + t.val)), pos % QParam (k + 1)), rx),
                  mem_listProd hpair_mem (mem_listOfFin (aParam (k + 1)) id rx), ?_⟩
          funext i t
          unfold patchAt T
          apply Prod.ext
          · have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 2) : Int) + ((pos + t.val : Nat) : Int) := by omega
            rw [hy_eq, hjBlk (pos + t.val) (by omega)]
          · have hyt_ndvd : ¬ ((QParam (k + 2) : Int) ∣ (y0 + (t.val : Int))) := fun hd => hc1 ⟨t, hd⟩
            have hyt_ne : y0 + (t.val : Int) ≠ 0 := fun h0 => hyt_ndvd (by rw [h0]; exact Int.dvd_zero _)
            have hv_le : vQ (y0 + (t.val : Int)) ≤ k + 1 := Decidable.byContradiction fun hgt => by
              exact hyt_ndvd (Int.ofNat_dvd_left.mpr ((QParam_dvd_iff_le_vQ _ hyt_ne (k + 2)).mpr (by omega)))
            have hmod_y : (y0 + (t.val : Int)) % (QParam (k + 1) : Int) = (((pos % QParam (k + 1) + t.val) % QParam (k + 1) : Nat) : Int) := by
              rcases QParam_dvd_succ (k + 1) with ⟨c, hc⟩
              have h1 : y0 % (QParam (k + 1) : Int) = ((pos % QParam (k + 1) : Nat) : Int) := by
                have : y0 = (M * (c : Int)) * (QParam (k + 1) : Int) + (pos : Int) := by
                  have hkc : (QParam (k + 2) : Int) = (c : Int) * (QParam (k + 1) : Int) := by
                    rw [hc, Nat.mul_comm]; exact Int.natCast_mul _ _
                  rw [hy0_decomp, hkc, Int.mul_assoc]
                rw [this, Int.mul_add_emod_self_right]; rfl
              rw [Int.add_emod, h1]
              have h2 : (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int) % (QParam (k + 1) : Int)) % (QParam (k + 1) : Int) =
                        (((pos % QParam (k + 1) + t.val % QParam (k + 1)) % QParam (k + 1) : Nat) : Int) := rfl
              rw [h2]
              have h3 : (pos % QParam (k + 1) + t.val % QParam (k + 1)) % QParam (k + 1) =
                        (pos % QParam (k + 1) + t.val) % QParam (k + 1) := by
                simp only [Nat.add_mod, Nat.mod_mod]
              rw [h3]
            by_cases hdiv : (pos % QParam (k + 1) + t.val) % QParam (k + 1) = 0
            · simp only [hdiv, ↓reduceIte]
              have hdvd1 : (QParam (k + 1) : Int) ∣ (y0 + (t.val : Int)) := by
                rw [Int.dvd_iff_emod_eq_zero, hmod_y, hdiv]; rfl
              have hv_eq : vQ (y0 + (t.val : Int)) = k + 1 := by
                have hge := (QParam_dvd_iff_le_vQ _ hyt_ne (k + 1)).mp (Int.ofNat_dvd_left.mp hdvd1)
                omega
              rw [hT0_modX_add (k + 1) x0 i.val (y0 + (t.val : Int)) hv_le]
              unfold T0
              simp only [hyt_ne, hv_eq, ↓reduceIte]
              dsimp only [rx]
              have hmod_r : (((x0 % (aParam (k + 1) : Int)).toNat : Int) + (i.val : Int)) % (aParam (k + 1) : Int) =
                            ((((x0 % (aParam (k + 1) : Int)).toNat + i.val) % aParam (k + 1) : Nat) : Int) := rfl
              rw [hmod_r]; simp only [Int.ofNat_eq_zero]
            · simp only [hdiv, ↓reduceIte]
              have hry_ne : ((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int) ≠ 0 := by
                intro h0
                have : pos % QParam (k + 1) + t.val = 0 := by omega
                rw [this] at hdiv; exact hdiv (Nat.zero_mod _)
              have hry_ndvd : ¬ (QParam (k + 1) ∣ (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int)).natAbs) := by
                intro hd
                have h1 : (pos % QParam (k + 1) + t.val) % QParam (k + 1) = 0 := by
                  have heq : (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int)).natAbs = pos % QParam (k + 1) + t.val := by omega
                  rw [heq] at hd; exact Nat.mod_eq_zero_of_dvd hd
                exact hdiv h1
              have hdiff_dvd : (QParam (k + 1) : Int) ∣ ((y0 + (t.val : Int)) - (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int))) := by
                rw [Int.dvd_iff_emod_eq_zero]
                have : (y0 + (t.val : Int)) - (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int)) =
                       y0 - ((pos % QParam (k + 1) : Nat) : Int) := by omega
                rw [this, Int.sub_emod]
                rcases QParam_dvd_succ (k + 1) with ⟨c, hc⟩
                have h1 : y0 % (QParam (k + 1) : Int) = ((pos % QParam (k + 1) : Nat) : Int) := by
                  have h2 : y0 = (M * (c : Int)) * (QParam (k + 1) : Int) + (pos : Int) := by
                    have hkc : (QParam (k + 2) : Int) = (c : Int) * (QParam (k + 1) : Int) := by
                      rw [hc, Nat.mul_comm]; exact Int.natCast_mul _ _
                    rw [hy0_decomp, hkc, Int.mul_assoc]
                  rw [h2, Int.mul_add_emod_self_right]; rfl
                have hlt_m : ((pos % QParam (k + 1) : Nat) : Int) < (QParam (k + 1) : Int) :=
                  Int.ofNat_lt.mpr (Nat.mod_lt pos hQpos_k1)
                rw [h1, Int.emod_eq_of_lt (by omega) hlt_m]
                simp
              rcases hdiff_dvd with ⟨D, hD⟩
              have hv_eq : vQ (y0 + (t.val : Int)) = vQ (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int)) := by
                have hy_rew : y0 + (t.val : Int) = D * (QParam (k + 1) : Int) + (((pos % QParam (k + 1) : Nat) : Int) + (t.val : Int)) := by
                  rw [Int.mul_comm]; omega
                rw [hy_rew]
                exact vQ_add_mul_QParam (k + 1) D _ hry_ne hry_ndvd
              rw [hT0_modX_add (k + 1) x0 i.val (y0 + (t.val : Int)) hv_le]
              unfold T0; simp only [hyt_ne, hry_ne, hv_eq, ↓reduceIte]; rfl
        · -- CASE 2: R_k <= n < Q_{k+1}, contains multiple y* of Q_{k+1}, no multiple of Q_{k+2}
          apply List.mem_append_left
          apply List.mem_append_left
          apply List.mem_append_right
          rcases hc3 with ⟨j, hjdvd⟩
          rcases hjdvd with ⟨M, hM⟩
          -- Left block is (M - 1)-th Q_{k+1}-block, right block is M-th Q_{k+1}-block
          rcases Y_block_decomp (k + 1) (M - 1) (by omega) with ⟨j1, hj1a, hj1b, hj1⟩
          rcases Y_block_decomp (k + 1) M (by omega) with ⟨j2, hj2a, hj2b, hj2⟩
          have hnnA := Int.emod_nonneg x0 (by omega : (aParam (k + 1) : Int) ≠ 0)
          have hltA := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (aParam (k + 1) : Int))
          let r : Fin (aParam (k + 1)) := ⟨(x0 % (aParam (k + 1) : Int)).toNat, by omega⟩
          dsimp only [L2]
          rw [List.mem_map]
          have hj1_mem : j1 ∈ listOfFin (mParam (k + 1)) (fun i => i.val + 1) := by
            have := mem_listOfFin (mParam (k + 1)) (fun i => i.val + 1) ⟨j1 - 1, by omega⟩
            have heq : j1 - 1 + 1 = j1 := by omega
            rwa [heq] at this
          have hj2_mem : j2 ∈ listOfFin (mParam (k + 1)) (fun i => i.val + 1) := by
            have := mem_listOfFin (mParam (k + 1)) (fun i => i.val + 1) ⟨j2 - 1, by omega⟩
            have heq : j2 - 1 + 1 = j2 := by omega
            rwa [heq] at this
          refine ⟨((j1, j2), (j, r)),
                  mem_listProd (mem_listProd hj1_mem hj2_mem) (mem_listProd (mem_listOfFin n id j) (mem_listOfFin (aParam (k + 1)) id r)),
                  ?_⟩
          funext i t
          unfold patchAt T
          apply Prod.ext
          · by_cases hlt : t.val < j.val
            · simp only [hlt, ↓reduceIte]
              have hy_eq : y0 + (t.val : Int) = (M - 1) * (QParam (k + 1) : Int) + ((QParam (k + 1) - (j.val - t.val) : Nat) : Int) := by
                rw [Int.sub_mul, Int.one_mul, Int.mul_comm M]; omega
              rw [hy_eq, hj1 _ (by omega)]
            · simp only [hlt, ↓reduceIte]
              have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 1) : Int) + ((t.val - j.val : Nat) : Int) := by
                rw [Int.mul_comm M]; omega
              rw [hy_eq, hj2 _ (by omega)]
          · have hyt_ndvd2 : ¬ ((QParam (k + 2) : Int) ∣ (y0 + (t.val : Int))) := fun hd => hc1 ⟨t, hd⟩
            have hyt_ne : y0 + (t.val : Int) ≠ 0 := fun h0 => hyt_ndvd2 (by rw [h0]; exact Int.dvd_zero _)
            have hv_le : vQ (y0 + (t.val : Int)) ≤ k + 1 := Decidable.byContradiction fun hgt => by
              exact hyt_ndvd2 (Int.ofNat_dvd_left.mpr ((QParam_dvd_iff_le_vQ _ hyt_ne (k + 2)).mpr (by omega)))
            by_cases htj : t.val = j.val
            · simp only [htj, ↓reduceIte]
              have hyj_ne : y0 + (j.val : Int) ≠ 0 := by rw [← htj]; exact hyt_ne
              have hv_le' : vQ (y0 + (j.val : Int)) ≤ k + 1 := by rw [← htj]; exact hv_le
              have hv_eq : vQ (y0 + (j.val : Int)) = k + 1 := by
                have hge := (QParam_dvd_iff_le_vQ _ hyj_ne (k + 1)).mp (Int.ofNat_dvd_left.mp ⟨M, hM⟩)
                omega
              rw [hT0_modX_add (k + 1) x0 i.val (y0 + (j.val : Int)) hv_le']
              unfold T0
              simp only [hyj_ne, hv_eq, ↓reduceIte]
              dsimp only [r]
              have hmod_r : (((x0 % (aParam (k + 1) : Int)).toNat : Int) + (i.val : Int)) % (aParam (k + 1) : Int) =
                            ((((x0 % (aParam (k + 1) : Int)).toNat + i.val) % aParam (k + 1) : Nat) : Int) := rfl
              rw [hmod_r]; simp only [Int.ofNat_eq_zero]
            · simp only [htj, ↓reduceIte]
              have hdiff_ne : (t.val : Int) - (j.val : Int) ≠ 0 := by omega
              have hndvd1 : ¬ (QParam (k + 1) ∣ ((t.val : Int) - (j.val : Int)).natAbs) := by
                intro hd
                have hle := Nat.le_of_dvd (by omega) hd
                omega
              have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 1) : Int) + ((t.val : Int) - (j.val : Int)) := by
                rw [Int.mul_comm M]; omega
              have hv_eq : vQ (y0 + (t.val : Int)) = vQ ((t.val : Int) - (j.val : Int)) := by
                rw [hy_eq]; exact vQ_add_mul_QParam (k + 1) M _ hdiff_ne hndvd1
              rw [hT0_modX_add (k + 1) x0 i.val (y0 + (t.val : Int)) hv_le]
              unfold T0; simp only [hyt_ne, hdiff_ne, hv_eq, ↓reduceIte]; rfl
      · -- CASE 3: [y0, y0 + n) contains NO multiple of Q_{k+1}
        apply List.mem_append_left
        apply List.mem_append_right
        dsimp only [L3]
        rw [List.mem_map]
        let M : Int := y0 / (QParam (k + 1) : Int)
        let pos : Nat := (y0 % (QParam (k + 1) : Int)).toNat
        have hnnQ1 := Int.emod_nonneg y0 (by omega : (QParam (k + 1) : Int) ≠ 0)
        have hltQ1 := Int.emod_lt_of_pos y0 (by omega : (0 : Int) < (QParam (k + 1) : Int))
        have hpos_eq : (pos : Int) = y0 % (QParam (k + 1) : Int) := Int.toNat_of_nonneg hnnQ1
        have hy0_decomp : y0 = M * (QParam (k + 1) : Int) + (pos : Int) := by
          have hdm := Int.emod_add_mul_ediv y0 (QParam (k + 1) : Int)
          have hmul : (QParam (k + 1) : Int) * M = M * (QParam (k + 1) : Int) := Int.mul_comm _ _
          dsimp only [M] at hmul ⊢; omega
        have hpos_le : pos + n ≤ QParam (k + 1) := Decidable.byContradiction fun hgt => by
          let jVal : Nat := QParam (k + 1) - pos
          have hj_lt : jVal < n := by omega
          have hdvd : (QParam (k + 1) : Int) ∣ (y0 + (jVal : Int)) := by
            have : y0 + (jVal : Int) = (QParam (k + 1) : Int) * (M + 1) := by
              rw [Int.mul_add, Int.mul_one, Int.mul_comm (QParam (k + 1) : Int) M]; omega
            exact ⟨M + 1, this⟩
          exact hc3 ⟨⟨jVal, hj_lt⟩, hdvd⟩
        rcases Y_block_decomp (k + 1) M (by omega) with ⟨jBlk, hj1, hj2, hjBlk⟩
        have hpair_mem := hL3_base_mem jBlk pos hj1 hj2 hpos_le
        have hnnA := Int.emod_nonneg x0 (by omega : (aParam k : Int) ≠ 0)
        have hltA := Int.emod_lt_of_pos x0 (by omega : (0 : Int) < (aParam k : Int))
        let rx : Fin (aParam k) := ⟨(x0 % (aParam k : Int)).toNat, by omega⟩
        refine ⟨(((fun t : Fin n => W (k + 1) jBlk (pos + t.val)), pos % QParam k), rx),
                mem_listProd hpair_mem (mem_listOfFin (aParam k) id rx), ?_⟩
        funext i t
        unfold patchAt T
        apply Prod.ext
        · have hy_eq : y0 + (t.val : Int) = M * (QParam (k + 1) : Int) + ((pos + t.val : Nat) : Int) := by omega
          rw [hy_eq, hjBlk (pos + t.val) (by omega)]
        · have hyt_ndvd : ¬ ((QParam (k + 1) : Int) ∣ (y0 + (t.val : Int))) := fun hd => hc3 ⟨t, hd⟩
          have hyt_ne : y0 + (t.val : Int) ≠ 0 := fun h0 => hyt_ndvd (by rw [h0]; exact Int.dvd_zero _)
          have hv_le : vQ (y0 + (t.val : Int)) ≤ k := Decidable.byContradiction fun hgt => by
            exact hyt_ndvd (Int.ofNat_dvd_left.mpr ((QParam_dvd_iff_le_vQ _ hyt_ne (k + 1)).mpr (by omega)))
          have hmod_y : (y0 + (t.val : Int)) % (QParam k : Int) = (((pos % QParam k + t.val) % QParam k : Nat) : Int) := by
            rcases QParam_dvd_succ k with ⟨c, hc⟩
            have h1 : y0 % (QParam k : Int) = ((pos % QParam k : Nat) : Int) := by
              have : y0 = (M * (c : Int)) * (QParam k : Int) + (pos : Int) := by
                have hkc : (QParam (k + 1) : Int) = (c : Int) * (QParam k : Int) := by
                  rw [hc, Nat.mul_comm]; exact Int.natCast_mul _ _
                rw [hy0_decomp, hkc, Int.mul_assoc]
              rw [this, Int.mul_add_emod_self_right]; rfl
            rw [Int.add_emod, h1]
            have h2 : (((pos % QParam k : Nat) : Int) + (t.val : Int) % (QParam k : Int)) % (QParam k : Int) =
                      (((pos % QParam k + t.val % QParam k) % QParam k : Nat) : Int) := rfl
            rw [h2]
            have h3 : (pos % QParam k + t.val % QParam k) % QParam k =
                      (pos % QParam k + t.val) % QParam k := by
              simp only [Nat.add_mod, Nat.mod_mod]
            rw [h3]
          by_cases hdiv : (pos % QParam k + t.val) % QParam k = 0
          · simp only [hdiv, ↓reduceIte]
            have hdvd0 : (QParam k : Int) ∣ (y0 + (t.val : Int)) := by
              rw [Int.dvd_iff_emod_eq_zero, hmod_y, hdiv]; rfl
            have hv_eq : vQ (y0 + (t.val : Int)) = k := by
              have hge := (QParam_dvd_iff_le_vQ _ hyt_ne k).mp (Int.ofNat_dvd_left.mp hdvd0)
              omega
            rw [hT0_modX_add k x0 i.val (y0 + (t.val : Int)) hv_le]
            unfold T0
            simp only [hyt_ne, hv_eq, ↓reduceIte]
            dsimp only [rx]
            have hmod_r : (((x0 % (aParam k : Int)).toNat : Int) + (i.val : Int)) % (aParam k : Int) =
                          ((((x0 % (aParam k : Int)).toNat + i.val) % aParam k : Nat) : Int) := rfl
            rw [hmod_r]; simp only [Int.ofNat_eq_zero]
          · simp only [hdiv, ↓reduceIte]
            have hry_ne : ((pos % QParam k : Nat) : Int) + (t.val : Int) ≠ 0 := by
              intro h0
              have : pos % QParam k + t.val = 0 := by omega
              rw [this] at hdiv; exact hdiv (Nat.zero_mod _)
            have hry_ndvd : ¬ (QParam k ∣ (((pos % QParam k : Nat) : Int) + (t.val : Int)).natAbs) := by
              intro hd
              have h1 : (pos % QParam k + t.val) % QParam k = 0 := by
                have heq : (((pos % QParam k : Nat) : Int) + (t.val : Int)).natAbs = pos % QParam k + t.val := by omega
                rw [heq] at hd; exact Nat.mod_eq_zero_of_dvd hd
              exact hdiv h1
            have hdiff_dvd : (QParam k : Int) ∣ ((y0 + (t.val : Int)) - (((pos % QParam k : Nat) : Int) + (t.val : Int))) := by
              rw [Int.dvd_iff_emod_eq_zero]
              have : (y0 + (t.val : Int)) - (((pos % QParam k : Nat) : Int) + (t.val : Int)) =
                     y0 - ((pos % QParam k : Nat) : Int) := by omega
              rw [this, Int.sub_emod]
              rcases QParam_dvd_succ k with ⟨c, hc⟩
              have h1 : y0 % (QParam k : Int) = ((pos % QParam k : Nat) : Int) := by
                have h2 : y0 = (M * (c : Int)) * (QParam k : Int) + (pos : Int) := by
                  have hkc : (QParam (k + 1) : Int) = (c : Int) * (QParam k : Int) := by
                    rw [hc, Nat.mul_comm]; exact Int.natCast_mul _ _
                  rw [hy0_decomp, hkc, Int.mul_assoc]
                rw [h2, Int.mul_add_emod_self_right]; rfl
              have hlt_m : ((pos % QParam k : Nat) : Int) < (QParam k : Int) :=
                Int.ofNat_lt.mpr (Nat.mod_lt pos hQpos_k)
              rw [h1, Int.emod_eq_of_lt (by omega) hlt_m]
              simp
            rcases hdiff_dvd with ⟨D, hD⟩
            have hv_eq : vQ (y0 + (t.val : Int)) = vQ (((pos % QParam k : Nat) : Int) + (t.val : Int)) := by
              have hy_rew : y0 + (t.val : Int) = D * (QParam k : Int) + (((pos % QParam k : Nat) : Int) + (t.val : Int)) := by
                rw [Int.mul_comm]; omega
              rw [hy_rew]
              exact vQ_add_mul_QParam k D _ hry_ne hry_ndvd
            rw [hT0_modX_add k x0 i.val (y0 + (t.val : Int)) hv_le]
            unfold T0; simp only [hyt_ne, hry_ne, hv_eq, ↓reduceIte]; rfl

/-- Corollary: quadratic complexity p_T(n) = O(n^2) holds for ALL n >= 1. -/
theorem quadratic_complexity_all :
    ∃ C : Nat, ∀ n : Nat, 1 ≤ n → ComplexityBound n (C * n * n) := by
  -- For n >= RParam 1, 8 * n * n suffices. For 1 <= n < RParam 1, list all 4^(n^2) patches.
  have hfinite : ∀ n : Nat, ∃ L : List (Fin n → Fin n → Bool × Bool),
      L.length = 4 ^ (n * n) ∧ ∀ p : Fin n → Fin n → Bool × Bool, p ∈ L := by
    -- Enumerate all functions Fin m -> Bool x Bool as a list of length 4^m
    have hfun : ∀ m : Nat, ∃ L : List (Fin m → Bool × Bool),
        L.length = 4 ^ m ∧ ∀ f : Fin m → Bool × Bool, f ∈ L := by
      intro m
      induction m with
      | zero =>
        refine ⟨[fun i => Fin.elim0 i], rfl, fun f => ?_⟩
        have : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
      | succ m ih =>
        rcases ih with ⟨L, hlen, hmem⟩
        let vals : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
        let L' : List (Fin (m + 1) → Bool × Bool) :=
          vals.flatMap (fun v => L.map (fun f i =>
            if h0 : i.val = 0 then v else f ⟨i.val - 1, by omega⟩))
        refine ⟨L', ?_, ?_⟩
        · dsimp only [L', vals]
          simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append, List.length_map, hlen, Nat.pow_succ]
          omega
        · intro f
          dsimp only [L']
          rw [List.mem_flatMap]
          have hv : f ⟨0, Nat.zero_lt_succ m⟩ ∈ vals := by
            dsimp only [vals]
            cases f ⟨0, Nat.zero_lt_succ m⟩ with
            | mk a b => cases a <;> cases b <;> simp
          refine ⟨f ⟨0, Nat.zero_lt_succ m⟩, hv, ?_⟩
          rw [List.mem_map]
          let fTail : Fin m → Bool × Bool := fun j => f ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩
          refine ⟨fTail, hmem fTail, ?_⟩
          funext i
          by_cases h0 : i.val = 0
          · simp only [h0, ↓reduceDIte]
            congr 1; exact Fin.ext h0.symm
          · simp only [h0, ↓reduceDIte]
            dsimp only [fTail]
            have hval : i.val - 1 + 1 = i.val := by omega
            congr 1; exact Fin.ext hval
    intro n
    rcases hfun (n * n) with ⟨L, hlen, hmem⟩
    let toPatch (f : Fin (n * n) → Bool × Bool) : Fin n → Fin n → Bool × Bool :=
      fun i j => f ⟨i.val * n + j.val, by
        have hi := i.isLt; have hj := j.isLt
        have : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
    refine ⟨L.map toPatch, by rw [List.length_map, hlen], fun p => ?_⟩
    rw [List.mem_map]
    by_cases hn0 : n = 0
    · subst hn0
      refine ⟨fun k => Fin.elim0 k, hmem _, ?_⟩
      funext i; exact Fin.elim0 i
    · have hn_pos : 0 < n := by omega
      let f : Fin (n * n) → Bool × Bool := fun k =>
        p ⟨k.val / n, (Nat.div_lt_iff_lt_mul hn_pos).mpr k.isLt⟩ ⟨k.val % n, Nat.mod_lt k.val hn_pos⟩
      refine ⟨f, hmem f, ?_⟩
      funext i j
      dsimp only [toPatch, f]
      have hdiv : (i.val * n + j.val) / n = i.val := by
        rw [Nat.mul_comm i.val n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (i.val * n + j.val) % n = j.val := by
        rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      congr 1
      · exact Fin.ext hdiv
      · exact Fin.ext hmod
  let C : Nat := max 8 (4 ^ (RParam 1 * RParam 1))
  refine ⟨C, fun n hn => ?_⟩
  by_cases hge : RParam 1 ≤ n
  · rcases quadratic_complexity_ge_R1 n hge with ⟨L, hlen, hmem⟩
    have h8le : 8 ≤ C := Nat.le_max_left _ _
    have hle : 8 * n * n ≤ C * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_right n h8le)
    exact ⟨L, Nat.le_trans hlen hle, hmem⟩
  · rcases hfinite n with ⟨L, hlen, hmem⟩
    have hpow_le : 4 ^ (n * n) ≤ 4 ^ (RParam 1 * RParam 1) := by
      have hnn : n * n ≤ RParam 1 * RParam 1 := Nat.mul_le_mul (by omega) (by omega)
      have hmono : ∀ a b : Nat, a ≤ b → 4 ^ a ≤ 4 ^ b := by
        intro a b hab
        have hsub : b = a + (b - a) := (Nat.add_sub_of_le hab).symm
        rw [hsub, Nat.pow_add]
        exact Nat.le_mul_of_pos_right _ (pow4_pos _)
      exact hmono _ _ hnn
    have hC1 : 4 ^ (RParam 1 * RParam 1) ≤ C := Nat.le_max_right _ _
    have hC2 : C ≤ C * n * n := by
      have h1 : 1 ≤ n * n := Nat.mul_pos hn hn
      calc C = C * 1 := (Nat.mul_one _).symm
        _ ≤ C * (n * n) := Nat.mul_le_mul_left C h1
        _ = C * n * n := (Nat.mul_assoc C n n).symm
    exact ⟨L, by omega, fun x0 y0 => hmem (patchAt n x0 y0)⟩

/-! ## Section 6: Infinite-Rank Rational Cohomology dim_Q H^2(Z^2, C_lc(X, Q)) = infinity -/

/-- Minimal exact rational number type (num / den with den > 0). -/
structure RatQ where
  num : Int
  den : Nat
  den_pos : 0 < den

namespace RatQ

def equiv (a b : RatQ) : Prop :=
  a.num * (b.den : Int) = b.num * (a.den : Int)

def ofInt (n : Int) : RatQ := ⟨n, 1, Nat.zero_lt_one⟩

def add (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) + b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def sub (a b : RatQ) : RatQ :=
  ⟨a.num * (b.den : Int) - b.num * (a.den : Int), a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def mul (a b : RatQ) : RatQ :=
  ⟨a.num * b.num, a.den * b.den, Nat.mul_pos a.den_pos b.den_pos⟩

def zero : RatQ := ofInt 0
def one : RatQ := ofInt 1

theorem equiv_refl (a : RatQ) : equiv a a := rfl

theorem equiv_symm {a b : RatQ} (h : equiv a b) : equiv b a := h.symm

theorem equiv_trans {a b c : RatQ} (h1 : equiv a b) (h2 : equiv b c) : equiv a c := by
  unfold equiv at *
  have hb : (b.den : Int) ≠ 0 := by have := b.den_pos; omega
  have hmul : a.num * (c.den : Int) * (b.den : Int) = c.num * (a.den : Int) * (b.den : Int) := by
    calc a.num * (c.den : Int) * (b.den : Int)
        = (a.num * (b.den : Int)) * (c.den : Int) := by rw [Int.mul_right_comm]
      _ = (b.num * (a.den : Int)) * (c.den : Int) := by rw [h1]
      _ = (b.num * (c.den : Int)) * (a.den : Int) := by rw [Int.mul_right_comm]
      _ = (c.num * (b.den : Int)) * (a.den : Int) := by rw [h2]
      _ = c.num * (a.den : Int) * (b.den : Int) := by rw [Int.mul_right_comm]
  exact Int.eq_of_mul_eq_mul_right hb hmul

end RatQ

/-- Two configurations agree on the square [-rad, rad] x [-rad, rad]. -/
def AgreeOn (rad : Nat) (z1 z2 : Int → Int → Bool × Bool) : Prop :=
  ∀ (x y : Int), -(rad : Int) ≤ x → x ≤ (rad : Int) → -(rad : Int) ≤ y → y ≤ (rad : Int) →
    z1 x y = z2 x y

/-- A Q-valued function on configurations is locally constant (pattern-equivariant)
    iff it depends only on a finite radius-rad patch around the origin. -/
def IsLocallyConstantQ (f : (Int → Int → Bool × Bool) → RatQ) : Prop :=
  ∃ rad : Nat, ∀ z1 z2, AgreeOn rad z1 z2 → RatQ.equiv (f z1) (f z2)

def shiftX (z : Int → Int → Bool × Bool) : Int → Int → Bool × Bool := fun x y => z (x + 1) y
def shiftY (z : Int → Int → Bool × Bool) : Int → Int → Bool × Bool := fun x y => z x (y + 1)
def shiftXY (dx dy : Int) (z : Int → Int → Bool × Bool) : Int → Int → Bool × Bool :=
  fun x y => z (x + dx) (y + dy)

/-- A locally constant function phi is a coboundary in (T1 - I) C_lc(X, Q) + (T2 - I) C_lc(X, Q)
    iff there exist locally constant f, g such that phi(z) ~ (f(shiftX z) - f(z)) + (g(shiftY z) - g(z))
    for every z in the hull X. -/
def IsCoboundaryQ (phi : (Int → Int → Bool × Bool) → RatQ) : Prop :=
  ∃ f g : (Int → Int → Bool × Bool) → RatQ,
    IsLocallyConstantQ f ∧ IsLocallyConstantQ g ∧
    ∀ z, InHull z →
      RatQ.equiv (phi z) (RatQ.add (RatQ.sub (f (shiftX z)) (f z)) (RatQ.sub (g (shiftY z)) (g z)))

/-- Sum of a finite list of RatQ values. -/
def sumRatQ : List RatQ → RatQ
  | [] => RatQ.zero
  | x :: xs => RatQ.add x (sumRatQ xs)

/-- Product of all denominators in a list of RatQ. -/
def prodDen : List RatQ → Nat
  | [] => 1
  | q :: qs => q.den * prodDen qs

/-- Maximum scaled absolute numerator in a list of RatQ. -/
def maxAbsScaled (D : Nat) : List RatQ → Nat
  | [] => 0
  | q :: qs => max (q.num * ((D / q.den : Nat) : Int)).natAbs (maxAbsScaled D qs)

/-- Every locally constant Q-valued function on configurations takes only finitely many values
    (since the set of patches on [-rad, rad]^2 is finite), hence has a single positive common
    denominator D and a uniform integer numerator bound M. -/
theorem lc_common_den_and_bound (f : (Int → Int → Bool × Bool) → RatQ) (hf : IsLocallyConstantQ f) :
    ∃ (D M : Nat) (hD : 0 < D), ∃ fInt : (Int → Int → Bool × Bool) → Int,
      (∀ z, RatQ.equiv (f z) ⟨fInt z, D, hD⟩) ∧
      (∀ z, (fInt z).natAbs ≤ M) := by
  rcases hf with ⟨rad, hrad⟩
  let side := 2 * rad + 1
  have hfin : ∃ L : List (Fin side → Fin side → Bool × Bool),
      ∀ p : Fin side → Fin side → Bool × Bool, p ∈ L := by
    have hfun : ∀ m : Nat, ∃ L : List (Fin m → Bool × Bool), ∀ g : Fin m → Bool × Bool, g ∈ L := by
      intro m
      induction m with
      | zero =>
        refine ⟨[fun i => Fin.elim0 i], fun g => ?_⟩
        have : g = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [this]; exact List.mem_cons_self
      | succ m ih =>
        rcases ih with ⟨L, hmem⟩
        let vals : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]
        refine ⟨vals.flatMap (fun v => L.map (fun g i => if h0 : i.val = 0 then v else g ⟨i.val - 1, by omega⟩)), fun g => ?_⟩
        rw [List.mem_flatMap]
        have hv : g ⟨0, Nat.zero_lt_succ m⟩ ∈ vals := by
          dsimp only [vals]; cases g ⟨0, Nat.zero_lt_succ m⟩ with
          | mk a b => cases a <;> cases b <;> simp
        refine ⟨g ⟨0, Nat.zero_lt_succ m⟩, hv, List.mem_map.mpr ⟨fun j => g ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩, hmem _, ?_⟩⟩
        funext i
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceDIte]
          have hval : i.val - 1 + 1 = i.val := by omega
          congr 1; exact Fin.ext hval
    rcases hfun (side * side) with ⟨L, hmem⟩
    have hside_pos : 0 < side := by omega
    let toPatch (g : Fin (side * side) → Bool × Bool) : Fin side → Fin side → Bool × Bool :=
      fun i j => g ⟨i.val * side + j.val, by
        have hi := i.isLt; have hj := j.isLt
        have : (i.val + 1) * side ≤ side * side := Nat.mul_le_mul_right side hi
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩
    refine ⟨L.map toPatch, fun p => List.mem_map.mpr ?_⟩
    let g : Fin (side * side) → Bool × Bool := fun k =>
      p ⟨k.val / side, (Nat.div_lt_iff_lt_mul hside_pos).mpr k.isLt⟩ ⟨k.val % side, Nat.mod_lt k.val hside_pos⟩
    refine ⟨g, hmem g, ?_⟩
    funext i j; dsimp only [toPatch, g]
    have hdiv : (i.val * side + j.val) / side = i.val := by
      rw [Nat.mul_comm i.val side, Nat.mul_add_div hside_pos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
    have hmod : (i.val * side + j.val) % side = j.val := by
      rw [Nat.mul_comm i.val side, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    congr 1 <;> exact Fin.ext (by assumption)
  rcases hfin with ⟨L, hLmem⟩
  let ext (p : Fin side → Fin side → Bool × Bool) : Int → Int → Bool × Bool :=
    fun x y =>
      if h1 : -(rad : Int) ≤ x ∧ x ≤ (rad : Int) ∧ -(rad : Int) ≤ y ∧ y ≤ (rad : Int) then
        p ⟨(x + rad).toNat, by omega⟩ ⟨(y + rad).toNat, by omega⟩
      else (false, false)
  let vals : List RatQ := L.map (fun p => f (ext p))
  have hprod_pos : ∀ xs : List RatQ, 0 < prodDen xs := by
    intro xs; induction xs with
    | nil => exact Nat.zero_lt_one
    | cons q qs ih => exact Nat.mul_pos q.den_pos ih
  have hprod_dvd : ∀ (xs : List RatQ) (q : RatQ), q ∈ xs → q.den ∣ prodDen xs := by
    intro xs q hmem
    induction xs with
    | nil => cases hmem
    | cons x qs ih =>
      cases hmem with
      | head => exact ⟨prodDen qs, rfl⟩
      | tail _ ht => exact Nat.dvd_mul_left_of_dvd (ih ht) x.den
  let D : Nat := prodDen vals
  have hDpos : 0 < D := hprod_pos vals
  let scaleVal (q : RatQ) : Int := q.num * ((D / q.den : Nat) : Int)
  have hmax_ge : ∀ (xs : List RatQ) (q : RatQ), q ∈ xs → (scaleVal q).natAbs ≤ maxAbsScaled D xs := by
    intro xs q hmem
    induction xs with
    | nil => cases hmem
    | cons x qs ih =>
      cases hmem with
      | head => exact Nat.le_max_left _ _
      | tail _ ht => exact Nat.le_trans (ih ht) (Nat.le_max_right _ _)
  let M : Nat := maxAbsScaled D vals
  let restrictZ (z : Int → Int → Bool × Bool) : Fin side → Fin side → Bool × Bool :=
    fun i j => z ((i.val : Int) - (rad : Int)) ((j.val : Int) - (rad : Int))
  let fInt (z : Int → Int → Bool × Bool) : Int := scaleVal (f (ext (restrictZ z)))
  refine ⟨D, M, hDpos, fInt, ?_, ?_⟩
  · intro z
    have hagree : AgreeOn rad z (ext (restrictZ z)) := by
      intro x y hx1 hx2 hy1 hy2
      dsimp only [ext, restrictZ]
      have hcond : -(rad : Int) ≤ x ∧ x ≤ (rad : Int) ∧ -(rad : Int) ≤ y ∧ y ≤ (rad : Int) :=
        ⟨hx1, hx2, hy1, hy2⟩
      simp only [hx1, hx2, hy1, hy2, and_self, ↓reduceDIte]
      have hx : (((x + (rad : Int)).toNat : Int) - (rad : Int)) = x := by omega
      have hy : (((y + (rad : Int)).toNat : Int) - (rad : Int)) = y := by omega
      rw [hx, hy]
    have heq1 : RatQ.equiv (f z) (f (ext (restrictZ z))) := hrad z _ hagree
    have hmem_v : f (ext (restrictZ z)) ∈ vals := List.mem_map.mpr ⟨restrictZ z, hLmem _, rfl⟩
    have hdvd : (f (ext (restrictZ z))).den ∣ D := hprod_dvd vals _ hmem_v
    have heq2 : RatQ.equiv (f (ext (restrictZ z))) ⟨fInt z, D, hDpos⟩ := by
      unfold RatQ.equiv
      dsimp only [fInt, scaleVal]
      have hmul : (f (ext (restrictZ z))).den * (D / (f (ext (restrictZ z))).den) = D :=
        Nat.mul_div_cancel' hdvd
      have hmulI : ((f (ext (restrictZ z))).den : Int) * ((D / (f (ext (restrictZ z))).den : Nat) : Int) = (D : Int) := by
        rw [← Int.natCast_mul, hmul]
      calc (f (ext (restrictZ z))).num * (D : Int)
          = (f (ext (restrictZ z))).num * (((f (ext (restrictZ z))).den : Int) * ((D / (f (ext (restrictZ z))).den : Nat) : Int)) := by
              rw [hmulI]
        _ = (f (ext (restrictZ z))).num * ((D / (f (ext (restrictZ z))).den : Nat) : Int) * ((f (ext (restrictZ z))).den : Int) := by
              rw [Int.mul_assoc, Int.mul_comm ((f (ext (restrictZ z))).den : Int), ← Int.mul_assoc]
    exact RatQ.equiv_trans heq1 heq2
  · intro z
    have hmem_v : f (ext (restrictZ z)) ∈ vals := List.mem_map.mpr ⟨restrictZ z, hLmem _, rfl⟩
    exact hmax_ge vals _ hmem_v

/-- Decidable local detector for QParam j ∤ y on row 0. -/
def hasPairAtDistB (z : Int → Int → Bool × Bool) (j : Nat) : Bool :=
  (listOfFin (aParam (j - 1)) id).any fun d =>
    (z (d.val : Int) 0).2 && (z ((d.val : Int) + (aParam (j - 1) : Int)) 0).2

theorem hasPairAtDistB_eq_true (z : Int → Int → Bool × Bool) (j : Nat) :
    hasPairAtDistB z j = true ↔ hasPairAtDist z j 0 0 := by
  unfold hasPairAtDistB hasPairAtDist
  rw [List.any_eq_true]
  constructor
  · rintro ⟨d, _, hcond⟩
    simp only [Bool.and_eq_true] at hcond
    refine ⟨d.val, d.isLt, ?_, ?_⟩
    · simpa [Int.zero_add] using hcond.1
    · simpa [Int.zero_add] using hcond.2
  · rintro ⟨d, hd, h1, h2⟩
    refine ⟨⟨d, hd⟩, mem_listOfFin (aParam (j - 1)) id ⟨d, hd⟩, ?_⟩
    simp only [Bool.and_eq_true]
    exact ⟨by simpa [Int.zero_add] using h1, by simpa [Int.zero_add] using h2⟩

/-- The j-th locally constant indicator function h_j (for j >= 2):
    returns 1 iff row 0 is divisible by QParam j AND Y[0, QParam j - 1] = W_{j, j+1}. -/
def hFuncBool (j : Nat) (z : Int → Int → Bool × Bool) : Bool :=
  (!hasPairAtDistB z j) &&
  (listOfFin (QParam j) id).all (fun r => (z 0 (r.val : Int)).1 == W j (j + 1) r.val)

def hFuncQ (j : Nat) (z : Int → Int → Bool × Bool) : RatQ :=
  if hFuncBool j z then RatQ.one else RatQ.zero

theorem hFuncQ_locally_constant (j : Nat) : IsLocallyConstantQ (hFuncQ j) := by
  let rad : Nat := max (2 * aParam (j - 1)) (QParam j)
  refine ⟨rad, fun z1 z2 hagree => ?_⟩
  have hb : hFuncBool j z1 = hFuncBool j z2 := by
    unfold hFuncBool
    have hp : hasPairAtDistB z1 j = hasPairAtDistB z2 j := by
      unfold hasPairAtDistB
      congr 1; funext d
      have h1 : z1 (d.val : Int) 0 = z2 (d.val : Int) 0 := by
        apply hagree <;> (have := d.isLt; have : 2 * aParam (j - 1) ≤ rad := Nat.le_max_left _ _; omega)
      have h2 : z1 ((d.val : Int) + (aParam (j - 1) : Int)) 0 = z2 ((d.val : Int) + (aParam (j - 1) : Int)) 0 := by
        apply hagree <;> (have := d.isLt; have : 2 * aParam (j - 1) ≤ rad := Nat.le_max_left _ _; omega)
      rw [h1, h2]
    have hw : (listOfFin (QParam j) id).all (fun r => (z1 0 (r.val : Int)).1 == W j (j + 1) r.val) =
              (listOfFin (QParam j) id).all (fun r => (z2 0 (r.val : Int)).1 == W j (j + 1) r.val) := by
      congr 1; funext r
      have h1 : z1 0 (r.val : Int) = z2 0 (r.val : Int) := by
        apply hagree <;> (have := r.isLt; have : QParam j ≤ rad := Nat.le_max_right _ _; omega)
      rw [h1]
    rw [hp, hw]
  unfold hFuncQ; rw [hb]; exact RatQ.equiv_refl _

/-- Probe position proving W k 1 ≠ W k 2 for all k >= 1, and hence W k i ≠ W k (k + 1) for all 1 <= i <= k (k >= 2). -/
def probePos : Nat → Nat
  | 0 => 0
  | 1 => 0
  | k + 2 => (rBlocks (k + 1) + mParam (k + 1)) * QParam (k + 1) + probePos (k + 1)

theorem probePos_lt (k : Nat) (hk : 1 ≤ k) : probePos k < QParam k := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => decide
    | succ k' =>
      unfold probePos
      have hprev : probePos (k' + 1) < QParam (k' + 1) := ih (by omega)
      have hQeq : QParam (k' + 2) = totalBlocks (k' + 1) * QParam (k' + 1) :=
        (totalBlocks_mul_QParam (k' + 1) (by omega)).symm
      have htb := transBlocks_lt_totalBlocks (k' + 1)
      have h1 : rBlocks (k' + 1) + mParam (k' + 1) + 1 ≤ totalBlocks (k' + 1) := by
        unfold transBlocks at htb; have := two_le_rBlocks (k' + 1); omega
      have h2 : (rBlocks (k' + 1) + mParam (k' + 1) + 1) * QParam (k' + 1) ≤ QParam (k' + 2) := by
        rw [hQeq]; exact Nat.mul_le_mul_right _ h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      have h3 : (rBlocks (k' + 1) + mParam (k' + 1)) * QParam (k' + 1) + probePos (k' + 1) <
                (rBlocks (k' + 1) + mParam (k' + 1)) * QParam (k' + 1) + QParam (k' + 1) :=
        Nat.add_lt_add_left hprev _
      exact Nat.lt_of_lt_of_le h3 h2

theorem W_probe_one_two (k : Nat) (hk : 1 ≤ k) :
    W k 1 (probePos k) = false ∧ W k 2 (probePos k) = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨rfl, rfl⟩
    | succ k' =>
      have hk1 : 1 ≤ k' + 1 := by omega
      have hprev := ih hk1
      have hplt := probePos_lt (k' + 1) hk1
      have hQpos := QParam_pos (k' + 1)
      have hdiv : probePos (k' + 2) / QParam (k' + 1) = rBlocks (k' + 1) + mParam (k' + 1) := by
        unfold probePos
        rw [Nat.mul_comm _ (QParam (k' + 1)), Nat.mul_add_div hQpos, Nat.div_eq_of_lt hplt, Nat.add_zero]
      have hrem : probePos (k' + 2) % QParam (k' + 1) = probePos (k' + 1) := by
        change ((rBlocks (k' + 1) + mParam (k' + 1)) * QParam (k' + 1) + probePos (k' + 1)) % QParam (k' + 1) = probePos (k' + 1)
        rw [Nat.mul_comm _ (QParam (k' + 1)), Nat.mul_add_mod, Nat.mod_eq_of_lt hplt]
      have hlt_tot : rBlocks (k' + 1) + mParam (k' + 1) < totalBlocks (k' + 1) - rBlocks (k' + 1) := by
        have htb := transBlocks_lt_totalBlocks (k' + 1); unfold transBlocks at htb; omega
      have hmod_tot : (rBlocks (k' + 1) + mParam (k' + 1)) % totalBlocks (k' + 1) = rBlocks (k' + 1) + mParam (k' + 1) :=
        Nat.mod_eq_of_lt (by omega)
      have hsub1 : subType (k' + 1) 1 (rBlocks (k' + 1) + mParam (k' + 1)) = 1 := by
        unfold subType
        have h1 : ¬ (rBlocks (k' + 1) + mParam (k' + 1) < rBlocks (k' + 1)) := by omega
        have h2 : ¬ (rBlocks (k' + 1) + mParam (k' + 1) < rBlocks (k' + 1) + mParam (k' + 1)) := by omega
        have h3 : 1 ≤ mParam (k' + 1) := mParam_pos _
        simp only [h1, h2, hlt_tot, h3, ↓reduceIte]
      have hsub2 : subType (k' + 1) 2 (rBlocks (k' + 1) + mParam (k' + 1)) = 2 := by
        unfold subType
        have h1 : ¬ (rBlocks (k' + 1) + mParam (k' + 1) < rBlocks (k' + 1)) := by omega
        have h2 : ¬ (rBlocks (k' + 1) + mParam (k' + 1) < rBlocks (k' + 1) + mParam (k' + 1)) := by omega
        have h3 : 2 ≤ mParam (k' + 1) := by simp [mParam]
        simp only [h1, h2, hlt_tot, h3, ↓reduceIte]
      constructor
      · rw [W_succ (k' + 1) 1 (probePos (k' + 2)) hk1, hdiv, hmod_tot, hrem, hsub1]; exact hprev.1
      · rw [W_succ (k' + 1) 2 (probePos (k' + 2)) hk1, hdiv, hmod_tot, hrem, hsub2]; exact hprev.2

/-- Key distinctness theorem: for every j >= 2 and every 1 <= i <= j, W j i ≠ W j (j + 1) on [0, QParam j). -/
theorem W_ne_new_block (j i : Nat) (hj : 2 ≤ j) (_hi1 : 1 ≤ i) (hi2 : i ≤ j) :
    ∃ r : Nat, r < QParam j ∧ W j i r ≠ W j (j + 1) r := by
  cases j with
  | zero => omega
  | succ s =>
  have hs : 1 ≤ s := by omega
  have hplt := probePos_lt s hs
  have hQpos := QParam_pos s
  have hQeq : QParam (s + 1) = totalBlocks s * QParam s := (totalBlocks_mul_QParam s hs).symm
  -- Compare at offset t = 0 (block s0 = rBlocks s + mParam s) and offset t = s (block s1 = rBlocks s + mParam s + s)
  -- Need mainBlocks s >= mParam s (true since totalBlocks s >= 400 * rBlocks s and transBlocks s <= 3 * rBlocks s)
  have hmain_ge : mParam s ≤ mainBlocks s := by
    have h1 := transBlocks_le_three_rBlocks s
    have h2 := mParam_le_rBlocks s
    have h3 : 100 * rBlocks s ≤ totalBlocks s := by
      unfold totalBlocks; apply Nat.mul_le_mul_right; exact Nat.le_mul_of_pos_right 100 (pow4_pos _)
    unfold mainBlocks; omega
  have hqRep_pos : 1 ≤ mainBlocks s / mParam s :=
    (Nat.le_div_iff_mul_le (mParam_pos s)).mpr (by rw [Nat.one_mul]; exact hmain_ge)
  have hm_le_q : mParam s ≤ (mainBlocks s / mParam s) * mParam s := by
    calc mParam s = 1 * mParam s := (Nat.one_mul _).symm
      _ ≤ (mainBlocks s / mParam s) * mParam s := Nat.mul_le_mul_right _ hqRep_pos
  have hq_le_main : (mainBlocks s / mParam s) * mParam s ≤ mainBlocks s :=
    Nat.div_mul_le_self _ _
  let b0 : Nat := rBlocks s + mParam s
  let b1 : Nat := rBlocks s + mParam s + s
  let p0 : Nat := b0 * QParam s + probePos s
  let p1 : Nat := b1 * QParam s + probePos s
  have htb_le : transBlocks s ≤ totalBlocks s := Nat.le_of_lt (transBlocks_lt_totalBlocks s)
  have hb0_hi : b0 < totalBlocks s - rBlocks s := by
    dsimp only [b0]; unfold mParam; unfold mainBlocks transBlocks mParam at hmain_ge htb_le; omega
  have hb1_hi : b1 < totalBlocks s - rBlocks s := by
    dsimp only [b1]; unfold mParam; unfold mainBlocks transBlocks mParam at hmain_ge htb_le; omega
  have hp0_lt : p0 < QParam (s + 1) := by
    have h1 : (b0 + 1) * QParam s ≤ QParam (s + 1) := by
      rw [hQeq]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hp1_lt : p1 < QParam (s + 1) := by
    have h1 : (b1 + 1) * QParam s ≤ QParam (s + 1) := by
      rw [hQeq]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hsub_i0 : subType s i b0 = i := by
    unfold subType
    have h1 : ¬ (b0 < rBlocks s) := by omega
    have h2 : ¬ (b0 < rBlocks s + mParam s) := by omega
    have h3 : i ≤ mParam s := by unfold mParam; omega
    simp only [h1, h2, hb0_hi, h3, ↓reduceIte]
  have hsub_i1 : subType s i b1 = i := by
    unfold subType
    have h1 : ¬ (b1 < rBlocks s) := by omega
    have h2 : ¬ (b1 < rBlocks s + mParam s) := by omega
    have h3 : i ≤ mParam s := by unfold mParam; omega
    simp only [h1, h2, hb1_hi, h3, ↓reduceIte]
  have hsub_new0 : subType s (s + 2) b0 = 1 := by
    unfold subType
    have h1 : ¬ (b0 < rBlocks s) := by omega
    have h2 : ¬ (b0 < rBlocks s + mParam s) := by omega
    have h3 : ¬ (s + 2 ≤ mParam s) := by unfold mParam; omega
    have h4 : b0 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s := by
      have : 0 < mParam s := mParam_pos s; omega
    have h5 : (b0 - (rBlocks s + mParam s)) % mParam s < s := by
      have : b0 - (rBlocks s + mParam s) = 0 := by omega
      rw [this, Nat.zero_mod]; exact hs
    simp only [h1, h2, hb0_hi, h3, h4, h5, ↓reduceIte]
  have hsub_new1 : subType s (s + 2) b1 = 2 := by
    unfold subType
    have h1 : ¬ (b1 < rBlocks s) := by omega
    have h2 : ¬ (b1 < rBlocks s + mParam s) := by omega
    have h3 : ¬ (s + 2 ≤ mParam s) := by unfold mParam; omega
    have h4 : b1 - (rBlocks s + mParam s) < (mainBlocks s / mParam s) * mParam s := by
      have hsub : b1 - (rBlocks s + mParam s) = s := by dsimp only [b1]; omega
      rw [hsub]
      have hlt_m : s < mParam s := by unfold mParam; omega
      exact Nat.lt_of_lt_of_le hlt_m hm_le_q
    have h5 : ¬ ((b1 - (rBlocks s + mParam s)) % mParam s < s) := by
      have hsub : b1 - (rBlocks s + mParam s) = s := by omega
      rw [hsub, Nat.mod_eq_of_lt (by unfold mParam; omega)]; omega
    simp only [h1, h2, hb1_hi, h3, h4, h5, ↓reduceIte]
  have eval_at : ∀ (jVal b : Nat), b < totalBlocks s →
      W (s + 1) jVal (b * QParam s + probePos s) = W s (subType s jVal b) (probePos s) := by
    intro jVal b hb_lt
    rw [W_succ s jVal _ hs]
    have hdiv : (b * QParam s + probePos s) / QParam s = b := by
      rw [Nat.mul_comm b (QParam s), Nat.mul_add_div hQpos, Nat.div_eq_of_lt hplt, Nat.add_zero]
    have hrem : (b * QParam s + probePos s) % QParam s = probePos s := by
      rw [Nat.mul_comm b (QParam s), Nat.mul_add_mod, Nat.mod_eq_of_lt hplt]
    rw [hdiv, Nat.mod_eq_of_lt hb_lt, hrem]
  have hWi0 : W (s + 1) i p0 = W s i (probePos s) := by
    rw [eval_at i b0 (by omega), hsub_i0]
  have hWi1 : W (s + 1) i p1 = W s i (probePos s) := by
    rw [eval_at i b1 (by omega), hsub_i1]
  have hWnew0 : W (s + 1) (s + 2) p0 = false := by
    rw [eval_at (s + 2) b0 (by omega), hsub_new0]; exact (W_probe_one_two s hs).1
  have hWnew1 : W (s + 1) (s + 2) p1 = true := by
    rw [eval_at (s + 2) b1 (by omega), hsub_new1]; exact (W_probe_one_two s hs).2
  cases hval : W s i (probePos s)
  · exact ⟨p1, hp1_lt, by rw [hWi1, hval, hWnew1]; decide⟩
  · exact ⟨p0, hp0_lt, by rw [hWi0, hval, hWnew0]; decide⟩

/-- Exact count of QParam j-blocks inside W_{k, i} that equal W_{j, j+1} (for 2 <= j <= k). -/
def sumFin (M : Nat) (f : Nat → Nat) : Nat :=
  match M with
  | 0 => 0
  | m + 1 => sumFin m f + f m

theorem sumFin_le_mul (M B : Nat) (f : Nat → Nat) (h : ∀ t < M, f t ≤ B) :
    sumFin M f ≤ M * B := by
  induction M with
  | zero => simp [sumFin]
  | succ m ih =>
    unfold sumFin
    have h1 := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have h2 := h m (Nat.lt_succ_self m)
    rw [Nat.succ_mul]; omega

theorem sumFin_split (M a : Nat) (ha : a ≤ M) (f : Nat → Nat) :
    sumFin M f = sumFin a f + sumFin (M - a) (fun t => f (a + t)) := by
  induction M with
  | zero =>
    have : a = 0 := by omega
    subst this; rfl
  | succ m ih =>
    by_cases heq : a = m + 1
    · subst heq; simp [sumFin]
    · have hle : a ≤ m := by omega
      have hsub : m + 1 - a = (m - a) + 1 := by omega
      rw [hsub]
      change sumFin m f + f m = sumFin a f + (sumFin (m - a) (fun t => f (a + t)) + f (a + (m - a)))
      rw [ih hle, Nat.add_assoc]
      congr 1; congr 1
      have : a + (m - a) = m := by omega
      rw [this]

def blockCount (j : Nat) : Nat → Nat → Nat
  | k, i =>
    if h : k ≤ j then
      if i = j + 1 then 1 else 0
    else
      sumFin (totalBlocks (k - 1)) (fun s => blockCount j (k - 1) (subType (k - 1) i s))
termination_by k _ => k

def numBlocks (j k : Nat) : Nat := QParam k / QParam j

theorem numBlocks_self (j : Nat) : numBlocks j j = 1 :=
  Nat.div_self (QParam_pos j)

theorem numBlocks_succ (j k : Nat) (hjk : j ≤ k) (hk : 1 ≤ k) :
    numBlocks j (k + 1) = totalBlocks k * numBlocks j k := by
  unfold numBlocks
  rw [← totalBlocks_mul_QParam k hk]
  rcases QParam_dvd_mono hjk with ⟨c, hc⟩
  have hpos := QParam_pos j
  rw [hc, ← Nat.mul_assoc, Nat.mul_comm (totalBlocks k) (QParam j), Nat.mul_assoc]
  rw [Nat.mul_div_cancel_left _ hpos, Nat.mul_div_cancel_left _ hpos]

theorem blockCount_le_numBlocks (j k i : Nat) (hj : 1 ≤ j) (hjk : j ≤ k) :
    blockCount j k i ≤ numBlocks j k := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hle : k + 1 ≤ j
    · have heq : k + 1 = j := by omega
      subst heq
      rw [blockCount, numBlocks_self]
      simp only [Nat.le_refl, ↓reduceDIte]
      split <;> omega
    · have hjk' : j ≤ k := by omega
      rw [blockCount]
      simp only [hle, ↓reduceDIte, Nat.add_sub_cancel]
      rw [numBlocks_succ j k hjk' (by omega)]
      exact sumFin_le_mul (totalBlocks k) (numBlocks j k) _ (fun s _ => ih _ hjk')

/-- Unified exact induction for BOTH diagonal and off-diagonal block frequencies!
    For 2 <= j <= k and 1 <= i <= mParam k:
    - If i = j + 1: 75 * 4^k * (numBlocks j k - blockCount j k (j + 1)) <= 4 * (4^(k - j) - 1) * numBlocks j k
    - If i ≠ j + 1: 75 * 4^k * blockCount j k i <= 4 * (4^(k - j) - 1) * numBlocks j k. -/
theorem blockCount_bounds (j k : Nat) (hj : 2 ≤ j) (hjk : j ≤ k) :
    75 * 4 ^ k * (numBlocks j k - blockCount j k (j + 1)) ≤ 4 * (4 ^ (k - j) - 1) * numBlocks j k ∧
    ∀ i : Nat, 1 ≤ i → i ≤ mParam k → i ≠ j + 1 →
      75 * 4 ^ k * blockCount j k i ≤ 4 * (4 ^ (k - j) - 1) * numBlocks j k := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : j = k + 1
    · rw [heq]
      have hbc : ∀ i, blockCount (k + 1) (k + 1) i = if i = k + 2 then 1 else 0 := by
        intro i; rw [blockCount]; simp only [Nat.le_refl, ↓reduceDIte]
      rw [numBlocks_self, Nat.sub_self]
      constructor
      · rw [hbc (k + 2)]; simp
      · intro i _ _ hne; rw [hbc i]; simp [hne]
    · have hjk' : j ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      rcases ih hjk' with ⟨ih_diag, ih_off⟩
      have hnb_succ : numBlocks j (k + 1) = totalBlocks k * numBlocks j k := numBlocks_succ j k hjk' hk1
      have hnot_le : ¬ (k + 1 ≤ j) := by omega
      have hbc_succ : ∀ i, blockCount j (k + 1) i =
          sumFin (totalBlocks k) (fun s => blockCount j k (subType k i s)) := by
        intro i; rw [blockCount]; simp only [hnot_le, ↓reduceDIte, Nat.add_sub_cancel]
      -- Helper arithmetic step: if err_next <= transBlocks k * numBlocks j k + totalBlocks k * err_prev
      -- and 75 * 4^k * err_prev <= 4 * (4^(k - j) - 1) * numBlocks j k,
      -- then 75 * 4^(k + 1) * err_next <= 4 * (4^(k + 1 - j) - 1) * numBlocks j (k + 1)!
      have hstep : ∀ (err_prev err_next : Nat),
          err_next ≤ transBlocks k * numBlocks j k + totalBlocks k * err_prev →
          75 * 4 ^ k * err_prev ≤ 4 * (4 ^ (k - j) - 1) * numBlocks j k →
          75 * 4 ^ (k + 1) * err_next ≤ 4 * (4 ^ (k + 1 - j) - 1) * numBlocks j (k + 1) := by
        intro err_prev err_next hrel hprev
        have heps := eps_bound k
        have h1 : 75 * 4 ^ (k + 1) * (transBlocks k * numBlocks j k) ≤ 12 * numBlocks j (k + 1) := by
          have ha : 75 * 4 ^ (k + 1) = 12 * (25 * 4 ^ k) := by
            rw [Nat.pow_succ]; omega
          rw [ha, hnb_succ]
          calc 12 * (25 * 4 ^ k) * (transBlocks k * numBlocks j k)
              = 12 * (transBlocks k * (25 * 4 ^ k)) * numBlocks j k := by
                  rw [Nat.mul_assoc 12, ← Nat.mul_assoc (25 * 4 ^ k), Nat.mul_comm (25 * 4 ^ k) (transBlocks k), ← Nat.mul_assoc 12]
            _ ≤ 12 * totalBlocks k * numBlocks j k :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 12 heps)
            _ = 12 * (totalBlocks k * numBlocks j k) := Nat.mul_assoc _ _ _
        have h2 : 75 * 4 ^ (k + 1) * (totalBlocks k * err_prev) ≤ 16 * (4 ^ (k - j) - 1) * numBlocks j (k + 1) := by
          have ha : 75 * 4 ^ (k + 1) = 4 * (75 * 4 ^ k) := by rw [Nat.pow_succ]; omega
          rw [ha, hnb_succ]
          calc 4 * (75 * 4 ^ k) * (totalBlocks k * err_prev)
              = 4 * totalBlocks k * (75 * 4 ^ k * err_prev) := by
                  rw [Nat.mul_assoc 4, Nat.mul_left_comm (75 * 4 ^ k), ← Nat.mul_assoc 4]
            _ ≤ 4 * totalBlocks k * (4 * (4 ^ (k - j) - 1) * numBlocks j k) :=
                  Nat.mul_le_mul_left _ hprev
            _ = 16 * (4 ^ (k - j) - 1) * (totalBlocks k * numBlocks j k) := by
                  have h44 : 4 * (4 * (4 ^ (k - j) - 1)) = 16 * (4 ^ (k - j) - 1) := by omega
                  calc 4 * totalBlocks k * (4 * (4 ^ (k - j) - 1) * numBlocks j k)
                      = 4 * (4 * (4 ^ (k - j) - 1)) * (totalBlocks k * numBlocks j k) := by
                          rw [Nat.mul_assoc 4, Nat.mul_left_comm (totalBlocks k), ← Nat.mul_assoc 4, ← Nat.mul_assoc _ (totalBlocks k)]
                    _ = 16 * (4 ^ (k - j) - 1) * (totalBlocks k * numBlocks j k) := by rw [h44]
        have hpow_sub : 12 + 16 * (4 ^ (k - j) - 1) = 4 * (4 ^ (k + 1 - j) - 1) := by
          have hsub : k + 1 - j = (k - j) + 1 := by omega
          have hpos := pow4_pos (k - j)
          rw [hsub, Nat.pow_succ]; omega
        calc 75 * 4 ^ (k + 1) * err_next
            ≤ 75 * 4 ^ (k + 1) * (transBlocks k * numBlocks j k + totalBlocks k * err_prev) :=
                Nat.mul_le_mul_left _ hrel
          _ = 75 * 4 ^ (k + 1) * (transBlocks k * numBlocks j k) + 75 * 4 ^ (k + 1) * (totalBlocks k * err_prev) :=
                Nat.mul_add _ _ _
          _ ≤ 12 * numBlocks j (k + 1) + 16 * (4 ^ (k - j) - 1) * numBlocks j (k + 1) :=
                Nat.add_le_add h1 h2
          _ = (12 + 16 * (4 ^ (k - j) - 1)) * numBlocks j (k + 1) := (Nat.add_mul _ _ _).symm
          _ = 4 * (4 ^ (k + 1 - j) - 1) * numBlocks j (k + 1) := by rw [hpow_sub]
      -- Helper to split sumFin (totalBlocks k) into transition (transBlocks k terms) + main body (mainBlocks k terms)
      have htb := transBlocks_lt_totalBlocks k
      have hsplit_sum : ∀ (f : Nat → Nat),
          sumFin (totalBlocks k) f =
          sumFin (rBlocks k + mParam k) f +
          sumFin (mainBlocks k) (fun t => f (rBlocks k + mParam k + t)) +
          sumFin (rBlocks k) (fun t => f (totalBlocks k - rBlocks k + t)) := by
        intro f
        have hle1 : totalBlocks k - rBlocks k ≤ totalBlocks k := Nat.sub_le _ _
        have hle2 : rBlocks k + mParam k ≤ totalBlocks k - rBlocks k := by unfold transBlocks at htb; omega
        rw [sumFin_split (totalBlocks k) (totalBlocks k - rBlocks k) hle1 f]
        have hsub1 : totalBlocks k - (totalBlocks k - rBlocks k) = rBlocks k := by unfold transBlocks at htb; omega
        rw [hsub1, sumFin_split (totalBlocks k - rBlocks k) (rBlocks k + mParam k) hle2 f]
        have hsub2 : totalBlocks k - rBlocks k - (rBlocks k + mParam k) = mainBlocks k := by
          unfold mainBlocks transBlocks at *; omega
        rw [hsub2]
      constructor
      · -- Diagonal: i = j + 1 <= mParam k
        apply hstep (numBlocks j k - blockCount j k (j + 1)) (numBlocks j (k + 1) - blockCount j (k + 1) (j + 1)) _ ih_diag
        -- Missing count in W_{k+1, j+1} is sumFin (totalBlocks k) (fun s => numBlocks j k - blockCount j k (subType k (j + 1) s))
        have hmiss_eq : numBlocks j (k + 1) - blockCount j (k + 1) (j + 1) =
            sumFin (totalBlocks k) (fun s => numBlocks j k - blockCount j k (subType k (j + 1) s)) := by
          have hsum_add : ∀ (M : Nat) (g : Nat → Nat), (∀ s < M, g s ≤ numBlocks j k) →
              sumFin M g + sumFin M (fun s => numBlocks j k - g s) = M * numBlocks j k := by
            intro M g hg
            induction M with
            | zero => simp [sumFin]
            | succ m ihm =>
              unfold sumFin
              have h1 := ihm (fun s hs => hg s (Nat.lt_succ_of_lt hs))
              have h2 := hg m (Nat.lt_succ_self m)
              rw [Nat.succ_mul]; omega
          have hadd := hsum_add (totalBlocks k) (fun s => blockCount j k (subType k (j + 1) s))
            (fun s _ => blockCount_le_numBlocks j k _ (by omega) hjk')
          rw [← hbc_succ (j + 1), ← hnb_succ] at hadd
          omega
        rw [hmiss_eq, hsplit_sum]
        have h1 : sumFin (rBlocks k + mParam k) (fun s => numBlocks j k - blockCount j k (subType k (j + 1) s)) ≤
                  (rBlocks k + mParam k) * numBlocks j k :=
          sumFin_le_mul _ _ _ (fun _ _ => Nat.sub_le _ _)
        have h3 : sumFin (rBlocks k) (fun t => numBlocks j k - blockCount j k (subType k (j + 1) (totalBlocks k - rBlocks k + t))) ≤
                  rBlocks k * numBlocks j k :=
          sumFin_le_mul _ _ _ (fun _ _ => Nat.sub_le _ _)
        have h2 : sumFin (mainBlocks k) (fun t => numBlocks j k - blockCount j k (subType k (j + 1) (rBlocks k + mParam k + t))) ≤
                  mainBlocks k * (numBlocks j k - blockCount j k (j + 1)) := by
          apply sumFin_le_mul
          intro t ht
          have hst : subType k (j + 1) (rBlocks k + mParam k + t) = j + 1 := by
            unfold subType
            have ha : ¬ (rBlocks k + mParam k + t < rBlocks k) := by omega
            have hb : ¬ (rBlocks k + mParam k + t < rBlocks k + mParam k) := by omega
            have hc : rBlocks k + mParam k + t < totalBlocks k - rBlocks k := by
              unfold mainBlocks transBlocks at *; omega
            have hd : j + 1 ≤ mParam k := by unfold mParam; omega
            simp only [ha, hb, hc, hd, ↓reduceIte]
          rw [hst]; exact Nat.le_refl _
        have hmain_le : mainBlocks k * (numBlocks j k - blockCount j k (j + 1)) ≤
                        totalBlocks k * (numBlocks j k - blockCount j k (j + 1)) :=
          Nat.mul_le_mul_right _ (Nat.sub_le _ _)
        have htrans_eq : (rBlocks k + mParam k) * numBlocks j k + rBlocks k * numBlocks j k =
                         transBlocks k * numBlocks j k := by
          rw [← Nat.add_mul]; unfold transBlocks; congr 1; omega
        omega
      · -- Off-diagonal: 1 <= i <= mParam (k + 1), i ≠ j + 1
        intro i hi1 hi2 hine
        by_cases hile : i ≤ mParam k
        · -- Existing block i <= mParam k
          apply hstep (blockCount j k i) (blockCount j (k + 1) i) _ (ih_off i hi1 hile hine)
          rw [hbc_succ i, hsplit_sum]
          have h1 : sumFin (rBlocks k + mParam k) (fun s => blockCount j k (subType k i s)) ≤
                    (rBlocks k + mParam k) * numBlocks j k :=
            sumFin_le_mul _ _ _ (fun _ _ => blockCount_le_numBlocks j k _ (by omega) hjk')
          have h3 : sumFin (rBlocks k) (fun t => blockCount j k (subType k i (totalBlocks k - rBlocks k + t))) ≤
                    rBlocks k * numBlocks j k :=
            sumFin_le_mul _ _ _ (fun _ _ => blockCount_le_numBlocks j k _ (by omega) hjk')
          have h2 : sumFin (mainBlocks k) (fun t => blockCount j k (subType k i (rBlocks k + mParam k + t))) ≤
                    mainBlocks k * blockCount j k i := by
            apply sumFin_le_mul
            intro t ht
            have hst : subType k i (rBlocks k + mParam k + t) = i := by
              unfold subType
              have ha : ¬ (rBlocks k + mParam k + t < rBlocks k) := by omega
              have hb : ¬ (rBlocks k + mParam k + t < rBlocks k + mParam k) := by omega
              have hc : rBlocks k + mParam k + t < totalBlocks k - rBlocks k := by
                unfold mainBlocks transBlocks at *; omega
              simp only [ha, hb, hc, hile, ↓reduceIte]
            rw [hst]; exact Nat.le_refl _
          have hmain_le : mainBlocks k * blockCount j k i ≤ totalBlocks k * blockCount j k i :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have htrans_eq : (rBlocks k + mParam k) * numBlocks j k + rBlocks k * numBlocks j k =
                           transBlocks k * numBlocks j k := by
            rw [← Nat.add_mul]; unfold transBlocks; congr 1; omega
          omega
        · -- New block i = k + 2: main body uses only stage-k blocks 1 and 2 (both ≠ j + 1 since j >= 2!)
          let errPrev := max (blockCount j k 1) (blockCount j k 2)
          have herrPrev_bound : 75 * 4 ^ k * errPrev ≤ 4 * (4 ^ (k - j) - 1) * numBlocks j k := by
            have h1 := ih_off 1 (Nat.le_refl 1) (by unfold mParam; omega) (by omega)
            have h2 := ih_off 2 (by omega) (by unfold mParam; omega) (by omega)
            dsimp only [errPrev]
            by_cases hcmp : blockCount j k 1 ≤ blockCount j k 2
            · rw [Nat.max_eq_right hcmp]; exact h2
            · rw [Nat.max_eq_left (by omega)]; exact h1
          apply hstep errPrev (blockCount j (k + 1) i) _ herrPrev_bound
          rw [hbc_succ i, hsplit_sum]
          have h1 : sumFin (rBlocks k + mParam k) (fun s => blockCount j k (subType k i s)) ≤
                    (rBlocks k + mParam k) * numBlocks j k :=
            sumFin_le_mul _ _ _ (fun _ _ => blockCount_le_numBlocks j k _ (by omega) hjk')
          have h3 : sumFin (rBlocks k) (fun t => blockCount j k (subType k i (totalBlocks k - rBlocks k + t))) ≤
                    rBlocks k * numBlocks j k :=
            sumFin_le_mul _ _ _ (fun _ _ => blockCount_le_numBlocks j k _ (by omega) hjk')
          have h2 : sumFin (mainBlocks k) (fun t => blockCount j k (subType k i (rBlocks k + mParam k + t))) ≤
                    mainBlocks k * errPrev := by
            apply sumFin_le_mul
            intro t ht
            have hst : subType k i (rBlocks k + mParam k + t) = 1 ∨ subType k i (rBlocks k + mParam k + t) = 2 := by
              unfold subType
              have ha : ¬ (rBlocks k + mParam k + t < rBlocks k) := by omega
              have hb : ¬ (rBlocks k + mParam k + t < rBlocks k + mParam k) := by omega
              have hc : rBlocks k + mParam k + t < totalBlocks k - rBlocks k := by
                unfold mainBlocks transBlocks at *; omega
              simp only [ha, hb, hc, hile, ↓reduceIte]
              split
              · split
                · left; rfl
                · right; rfl
              · left; rfl
            rcases hst with h1 | h2
            · rw [h1]; exact Nat.le_max_left _ _
            · rw [h2]; exact Nat.le_max_right _ _
          have hmain_le : mainBlocks k * errPrev ≤ totalBlocks k * errPrev :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have htrans_eq : (rBlocks k + mParam k) * numBlocks j k + rBlocks k * numBlocks j k =
                           transBlocks k * numBlocks j k := by
            rw [← Nat.add_mul]; unfold transBlocks; congr 1; omega
          omega

/-- Simplified corollary of blockCount_bounds:
    For 2 <= j <= k:
    - Diagonal: 75 * (numBlocks j k - blockCount j k (j + 1)) <= 4 * numBlocks j k
    - Off-diagonal (i ≠ j + 1): 75 * 4^j * blockCount j k i <= 4 * numBlocks j k. -/
theorem blockCount_diag_and_off (j k : Nat) (hj : 2 ≤ j) (hjk : j ≤ k) :
    75 * (numBlocks j k - blockCount j k (j + 1)) ≤ 4 * numBlocks j k ∧
    ∀ i : Nat, 1 ≤ i → i ≤ mParam k → i ≠ j + 1 →
      75 * 4 ^ j * blockCount j k i ≤ 4 * numBlocks j k := by
  rcases blockCount_bounds j k hj hjk with ⟨hd, ho⟩
  have hpow_split : 4 ^ k = 4 ^ j * 4 ^ (k - j) := by
    have heq : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
    have h1 := Nat.pow_add 4 j (k - j)
    rw [← heq] at h1; exact h1
  have hpos_kj : 0 < 4 ^ (k - j) := pow4_pos (k - j)
  have hpos_k : 0 < 4 ^ k := pow4_pos k
  constructor
  · have h1 : 4 * (4 ^ (k - j) - 1) * numBlocks j k ≤ 4 * 4 ^ k * numBlocks j k := by
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      have : 4 ^ (k - j) ≤ 4 ^ k := by rw [hpow_split]; exact Nat.le_mul_of_pos_left _ (pow4_pos j)
      omega
    have h2 : 75 * (numBlocks j k - blockCount j k (j + 1)) * 4 ^ k ≤ 4 * numBlocks j k * 4 ^ k := by
      have ha : 75 * (numBlocks j k - blockCount j k (j + 1)) * 4 ^ k = 75 * 4 ^ k * (numBlocks j k - blockCount j k (j + 1)) := by
        rw [Nat.mul_right_comm]
      have hb : 4 * numBlocks j k * 4 ^ k = 4 * 4 ^ k * numBlocks j k := by
        rw [Nat.mul_right_comm]
      rw [ha, hb]; exact Nat.le_trans hd h1
    exact Nat.le_of_mul_le_mul_right h2 hpos_k
  · intro i hi1 hi2 hine
    have h1 := ho i hi1 hi2 hine
    have h2 : 4 * (4 ^ (k - j) - 1) * numBlocks j k ≤ 4 * numBlocks j k * 4 ^ (k - j) := by
      have ha : 4 * numBlocks j k * 4 ^ (k - j) = 4 * 4 ^ (k - j) * numBlocks j k := by
        rw [Nat.mul_right_comm]
      rw [ha]
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_left
      omega
    have h3 : 75 * 4 ^ j * blockCount j k i * 4 ^ (k - j) ≤ 4 * numBlocks j k * 4 ^ (k - j) := by
      have ha : 75 * 4 ^ j * blockCount j k i * 4 ^ (k - j) = 75 * 4 ^ k * blockCount j k i := by
        rw [hpow_split, Nat.mul_right_comm (75 * 4 ^ j), Nat.mul_assoc 75]
      rw [ha]; exact Nat.le_trans h1 h2
    exact Nat.le_of_mul_le_mul_right h3 hpos_kj

/-- Integer sum over 0 <= t < M. -/
def sumInt (M : Nat) (f : Nat → Int) : Int :=
  match M with
  | 0 => 0
  | m + 1 => sumInt m f + f m

theorem sumInt_add (M : Nat) (f g : Nat → Int) :
    sumInt M (fun t => f t + g t) = sumInt M f + sumInt M g := by
  induction M with
  | zero => rfl
  | succ m ih => unfold sumInt; rw [ih]; omega

theorem sumInt_mul_left (M : Nat) (c : Int) (f : Nat → Int) :
    sumInt M (fun t => c * f t) = c * sumInt M f := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih => unfold sumInt; rw [ih, Int.mul_add]

theorem sumInt_telescope (M : Nat) (f : Nat → Int) :
    sumInt M (fun t => f (t + 1) - f t) = f M - f 0 := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih => unfold sumInt; rw [ih]; omega

theorem sumInt_abs_le (M B : Nat) (f : Nat → Int) (h : ∀ t < M, (f t).natAbs ≤ B) :
    (sumInt M f).natAbs ≤ M * B := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih =>
    unfold sumInt
    have h1 := ih (fun t ht => h t (Nat.lt_succ_of_lt ht))
    have h2 := h m (Nat.lt_succ_self m)
    rw [Nat.succ_mul]
    have htri : (sumInt m f + f m).natAbs ≤ (sumInt m f).natAbs + (f m).natAbs :=
      Int.natAbs_add_le _ _
    omega

theorem sumInt_const (M : Nat) (c : Int) : sumInt M (fun _ => c) = (M : Int) * c := by
  induction M with
  | zero => simp [sumInt]
  | succ m ih =>
    unfold sumInt; rw [ih]
    have : ((m + 1 : Nat) : Int) * c = (m : Int) * c + c := by
      have h1 : ((m + 1 : Nat) : Int) = (m : Int) + 1 := rfl
      rw [h1, Int.add_mul, Int.one_mul]
    omega

/-- Existence of a copy of W_{k, i} inside Y starting at a multiple of QParam k!
    Specifically, W_{k+1, 1} contains W_{k, i} at offset (rBlocks k + (i - 1)) * QParam k. -/
theorem Y_contains_W (k i : Nat) (hk : 1 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ mParam k) :
    ∃ yStart : Int, (QParam k : Int) ∣ yStart ∧
      ∀ r : Nat, r < QParam k → Y (yStart + (r : Int)) = W k i r := by
  let s : Nat := rBlocks k + (i - 1)
  let yStart : Int := (s * QParam k : Nat)
  refine ⟨yStart, ⟨(s : Int), by dsimp only [yStart]; rw [Int.natCast_mul, Int.mul_comm]⟩, fun r hr => ?_⟩
  have hlt : s * QParam k + r < QParam (k + 1) := by
    have hQeq : QParam (k + 1) = totalBlocks k * QParam k := (totalBlocks_mul_QParam k hk).symm
    have htb := transBlocks_lt_totalBlocks k
    have hs1 : s + 1 ≤ totalBlocks k := by unfold transBlocks at htb; omega
    have h1 : (s + 1) * QParam k ≤ QParam (k + 1) := by rw [hQeq]; exact Nat.mul_le_mul_right _ hs1
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hy_nn : 0 ≤ yStart + (r : Int) := by omega
  have hy_lt : yStart + (r : Int) < (QParam (k + 1) : Int) := by
    dsimp only [yStart]
    have : ((s * QParam k + r : Nat) : Int) < (QParam (k + 1) : Int) := Int.ofNat_lt.mpr hlt
    omega
  rw [Y_eq_W_nonneg (k + 1) (yStart + (r : Int)) (by omega) hy_nn hy_lt]
  have htoNat : (yStart + (r : Int)).toNat = s * QParam k + r := by dsimp only [yStart]; omega
  rw [htoNat, W_succ k 1 (s * QParam k + r) hk]
  have hQpos := QParam_pos k
  have hdiv : (s * QParam k + r) / QParam k = s := by
    rw [Nat.mul_comm s (QParam k), Nat.mul_add_div hQpos, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hrem : (s * QParam k + r) % QParam k = r := by
    rw [Nat.mul_comm s (QParam k), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  have hs_lt : s < totalBlocks k := by
    have htb := transBlocks_lt_totalBlocks k; unfold transBlocks at htb; omega
  rw [hdiv, Nat.mod_eq_of_lt hs_lt, hrem]
  have hst : subType k 1 s = i := by
    rw [subType_trans k 1 s (by omega) (by omega)]
    omega
  rw [hst]

/-- Evaluating the sum of hFuncBool j over a QParam k-block equal to W_{k, i} gives EXACTLY blockCount j k i! -/
theorem sum_hFunc_on_W (j k i : Nat) (hj : 2 ≤ j) (hjk : j ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ mParam k)
    (x0 yStart : Int) (hdvd : (QParam k : Int) ∣ yStart)
    (hY : ∀ r : Nat, r < QParam k → Y (yStart + (r : Int)) = W k i r) :
    sumInt (QParam k) (fun t => if hFuncBool j (shiftXY x0 (yStart + (t : Int)) T) then 1 else 0) =
      (blockCount j k i : Int) := by
  -- First show that for t < QParam k, hFuncBool j (shiftXY x0 (yStart + t) T) = true
  -- iff QParam j | t AND W k i (t + r) = W j (j + 1) r for all r < QParam j.
  have hpoint : ∀ (t : Nat), t < QParam k →
      (hFuncBool j (shiftXY x0 (yStart + (t : Int)) T) = true ↔
        QParam j ∣ t ∧ ∀ r : Nat, r < QParam j → W k i (t + r) = W j (j + 1) r) := by
    intro t ht
    unfold hFuncBool
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, beq_iff_eq]
    have hpair_iff : hasPairAtDistB (shiftXY x0 (yStart + (t : Int)) T) j = false ↔ QParam j ∣ t := by
      have h1 : hasPairAtDistB (shiftXY x0 (yStart + (t : Int)) T) j = true ↔ ¬ ((QParam j : Int) ∣ (yStart + (t : Int))) := by
        rw [hasPairAtDistB_eq_true]
        have heq_p : hasPairAtDist (shiftXY x0 (yStart + (t : Int)) T) j 0 0 ↔ hasPairAtDist T j x0 (yStart + (t : Int)) := by
          unfold hasPairAtDist shiftXY
          constructor <;> rintro ⟨d, hd, ha, hb⟩ <;> refine ⟨d, hd, ?_, ?_⟩
          · have hx : (0 : Int) + (d : Int) + x0 = x0 + (d : Int) := by omega
            have hy : (0 : Int) + (yStart + (t : Int)) = yStart + (t : Int) := by omega
            rwa [hx, hy] at ha
          · have hx : (0 : Int) + (d : Int) + (aParam (j - 1) : Int) + x0 = x0 + (d : Int) + (aParam (j - 1) : Int) := by omega
            have hy : (0 : Int) + (yStart + (t : Int)) = yStart + (t : Int) := by omega
            rwa [hx, hy] at hb
          · have hx : (0 : Int) + (d : Int) + x0 = x0 + (d : Int) := by omega
            have hy : (0 : Int) + (yStart + (t : Int)) = yStart + (t : Int) := by omega
            rw [hx, hy]; exact ha
          · have hx : (0 : Int) + (d : Int) + (aParam (j - 1) : Int) + x0 = x0 + (d : Int) + (aParam (j - 1) : Int) := by omega
            have hy : (0 : Int) + (yStart + (t : Int)) = yStart + (t : Int) := by omega
            rw [hx, hy]; exact hb
        rw [heq_p]
        exact hasPairAtDist_T_iff j (by omega) x0 (yStart + (t : Int))
      have hdvd_y : (QParam j : Int) ∣ yStart :=
        Int.dvd_trans (Int.ofNat_dvd.mpr (QParam_dvd_mono hjk)) hdvd
      have hdvd_iff : (QParam j : Int) ∣ (yStart + (t : Int)) ↔ QParam j ∣ t := by
        constructor
        · intro h
          have htI : (QParam j : Int) ∣ (t : Int) := by
            have : (t : Int) = (yStart + (t : Int)) - yStart := by omega
            rw [this]; exact Int.dvd_sub h hdvd_y
          exact Int.ofNat_dvd.mp htI
        · intro h; exact Int.dvd_add hdvd_y (Int.ofNat_dvd.mpr h)
      cases hb : hasPairAtDistB (shiftXY x0 (yStart + (t : Int)) T) j
      · simp only [true_iff]
        exact hdvd_iff.mp (Decidable.byContradiction fun hnd => by
          have := h1.mpr hnd; rw [hb] at this; exact Bool.false_ne_true this)
      · simp only [Bool.true_eq_false, false_iff]
        intro hdt; exact (h1.mp hb) (hdvd_iff.mpr hdt)
    rw [hpair_iff]
    constructor
    · rintro ⟨hdvd_t, hall⟩
      refine ⟨hdvd_t, fun r hr => ?_⟩
      have htr_lt : t + r < QParam k := by
        rcases hdvd_t with ⟨q, hq⟩
        rcases QParam_dvd_mono hjk with ⟨c, hc⟩
        have hqc : q < c := by rw [hq, hc] at ht; exact Nat.lt_of_mul_lt_mul_left ht
        rw [hq, hc]
        have : QParam j * q + QParam j ≤ QParam j * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqc
        omega
      have hmem := mem_listOfFin (QParam j) id ⟨r, hr⟩
      have h1 := hall ⟨r, hr⟩ hmem
      dsimp only [shiftXY, T] at h1
      have hy_eq : (r : Int) + (yStart + (t : Int)) = yStart + ((t + r : Nat) : Int) := by omega
      rw [hy_eq, hY (t + r) htr_lt] at h1
      exact h1
    · rintro ⟨hdvd_t, hall⟩
      refine ⟨hdvd_t, fun r _ => ?_⟩
      have htr_lt : t + r.val < QParam k := by
        rcases hdvd_t with ⟨q, hq⟩
        rcases QParam_dvd_mono hjk with ⟨c, hc⟩
        have hqc : q < c := by rw [hq, hc] at ht; exact Nat.lt_of_mul_lt_mul_left ht
        rw [hq, hc]
        have : QParam j * q + QParam j ≤ QParam j * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqc
        omega
      dsimp only [shiftXY, T]
      have hy_eq : (r.val : Int) + (yStart + (t : Int)) = yStart + ((t + r.val : Nat) : Int) := by omega
      rw [hy_eq, hY (t + r.val) htr_lt]
      exact hall r.val r.isLt
  -- Now prove the sum equals blockCount j k i by induction on k >= j!
  -- First rewrite sumInt (QParam k) in terms of W k i directly (independent of x0, yStart, Y!)
  have hrew : sumInt (QParam k) (fun t => if hFuncBool j (shiftXY x0 (yStart + (t : Int)) T) then 1 else 0) =
              sumInt (QParam k) (fun t => if QParam j ∣ t ∧ ∀ r : Fin (QParam j), W k i (t + r.val) = W j (j + 1) r.val then 1 else 0) := by
    have hgen : ∀ M : Nat, M ≤ QParam k →
        sumInt M (fun t => if hFuncBool j (shiftXY x0 (yStart + (t : Int)) T) then 1 else 0) =
        sumInt M (fun t => if QParam j ∣ t ∧ ∀ r : Fin (QParam j), W k i (t + r.val) = W j (j + 1) r.val then 1 else 0) := by
      intro M hM
      induction M with
      | zero => rfl
      | succ m ih =>
        unfold sumInt
        rw [ih (by omega)]
        congr 1
        have hp := hpoint m (by omega)
        by_cases hc : hFuncBool j (shiftXY x0 (yStart + (m : Int)) T) = true
        · have hr : QParam j ∣ m ∧ ∀ r : Fin (QParam j), W k i (m + r.val) = W j (j + 1) r.val :=
            ⟨(hp.mp hc).1, fun r => (hp.mp hc).2 r.val r.isLt⟩
          simp [hc, hr]
        · have hr : ¬ (QParam j ∣ m ∧ ∀ r : Fin (QParam j), W k i (m + r.val) = W j (j + 1) r.val) := by
            rintro ⟨hd, ha⟩
            exact hc (hp.mpr ⟨hd, fun r hrl => ha ⟨r, hrl⟩⟩)
          simp [hc, hr]
    exact hgen (QParam k) (Nat.le_refl _)
  rw [hrew]
  clear hrew hpoint hY hdvd x0 yStart
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases heq : j = k + 1
    · rw [heq]
      have hzero_only : ∀ M : Nat, 1 ≤ M → M ≤ QParam (k + 1) →
          sumInt M (fun t => if QParam (k + 1) ∣ t ∧ ∀ r : Fin (QParam (k + 1)), W (k + 1) i (t + r.val) = W (k + 1) (k + 2) r.val then 1 else 0) =
          if ∀ r : Fin (QParam (k + 1)), W (k + 1) i r.val = W (k + 1) (k + 2) r.val then 1 else 0 := by
        intro M hM1 hM2
        induction M with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero =>
            simp only [sumInt, Nat.dvd_zero, Nat.zero_add, true_and, Int.zero_add]
          | succ m' =>
            unfold sumInt
            rw [ihm (by omega) (by omega)]
            have hndvd : ¬ (QParam (k + 1) ∣ m' + 1) := by
              intro hd; have := Nat.le_of_dvd (by omega) hd; omega
            simp only [hndvd, false_and, ↓reduceIte, Int.add_zero]
      rw [hzero_only (QParam (k + 1)) (QParam_pos (k + 1)) (Nat.le_refl _)]
      rw [blockCount]; simp only [Nat.le_refl, ↓reduceDIte]
      by_cases hij : i = k + 2
      · subst hij; simp
      · have hne : ¬ (∀ r : Fin (QParam (k + 1)), W (k + 1) i r.val = W (k + 1) (k + 2) r.val) := by
          rcases W_ne_new_block (k + 1) i (by omega) hi1 (by unfold mParam at hi2; omega) with ⟨r, hr, hdiff⟩
          intro hall; exact hdiff (hall ⟨r, hr⟩)
        simp only [hne, hij, ↓reduceIte]; rfl
    · have hjk' : j ≤ k := by omega
      have hk1 : 1 ≤ k := by omega
      have hnot_le : ¬ (k + 1 ≤ j) := by omega
      rw [blockCount]; simp only [hnot_le, ↓reduceDIte, Nat.add_sub_cancel]
      -- Split sumInt (QParam (k + 1)) = sumInt (totalBlocks k * QParam k) into totalBlocks k blocks of length QParam k!
      have hQeq : QParam (k + 1) = totalBlocks k * QParam k := (totalBlocks_mul_QParam k hk1).symm
      have hsum_blocks : ∀ (B : Nat) (f : Nat → Int),
          sumInt (B * QParam k) f = sumInt B (fun s => sumInt (QParam k) (fun t => f (s * QParam k + t))) := by
        intro B f
        induction B with
        | zero => simp [sumInt]
        | succ b ihb =>
          rw [Nat.succ_mul]
          have hsplit : ∀ (a c : Nat), sumInt (a + c) f = sumInt a f + sumInt c (fun t => f (a + t)) := by
            intro a c; induction c with
            | zero => simp [sumInt]
            | succ c' ihc =>
              have : a + (c' + 1) = (a + c') + 1 := by omega
              rw [this]
              change sumInt (a + c') f + f (a + c') = sumInt a f + (sumInt c' (fun t => f (a + t)) + f (a + c'))
              rw [ihc, Int.add_assoc]
          rw [hsplit (b * QParam k) (QParam k), ihb]
          rfl
      rw [hQeq, hsum_blocks]
      -- Prove sumInt (totalBlocks k) (...) = (sumFin (totalBlocks k) (...) : Int)
      have hnat_int : ∀ (B : Nat) (g : Nat → Nat), sumInt B (fun s => (g s : Int)) = (sumFin B g : Int) := by
        intro B g; induction B with
        | zero => rfl
        | succ b ihb => unfold sumInt sumFin; rw [ihb]; omega
      rw [← hnat_int]
      have hgen_B : ∀ B : Nat, B ≤ totalBlocks k →
          sumInt B (fun s => sumInt (QParam k) (fun t =>
            if QParam j ∣ (s * QParam k + t) ∧ ∀ r : Fin (QParam j), W (k + 1) i (s * QParam k + t + r.val) = W j (j + 1) r.val
            then 1 else 0)) =
          sumInt B (fun s => (blockCount j k (subType k i s) : Int)) := by
        intro B hB
        induction B with
        | zero => rfl
        | succ b ihb =>
          unfold sumInt
          rw [ihb (by omega)]
          congr 1
          have hsb := subType_bounds k i b hk1 hi1
          rw [← ih (subType k i b) hjk' hsb.1 hsb.2]
          have hgen_t : ∀ M : Nat, M ≤ QParam k →
              sumInt M (fun t =>
                if QParam j ∣ (b * QParam k + t) ∧ ∀ r : Fin (QParam j), W (k + 1) i (b * QParam k + t + r.val) = W j (j + 1) r.val
                then 1 else 0) =
              sumInt M (fun t =>
                if QParam j ∣ t ∧ ∀ r : Fin (QParam j), W k (subType k i b) (t + r.val) = W j (j + 1) r.val
                then 1 else 0) := by
            intro M hM
            induction M with
            | zero => rfl
            | succ m ihm =>
              unfold sumInt; rw [ihm (by omega)]; congr 1
              have hdvd_b : QParam j ∣ b * QParam k :=
                Nat.dvd_mul_left_of_dvd (QParam_dvd_mono hjk') b
              have hdvd_iff : QParam j ∣ (b * QParam k + m) ↔ QParam j ∣ m := by
                constructor
                · intro h
                  have : m = (b * QParam k + m) - b * QParam k := by omega
                  rw [this]; exact Nat.dvd_sub h hdvd_b
                · intro h; exact Nat.dvd_add hdvd_b h
              have hiff : (QParam j ∣ (b * QParam k + m) ∧ ∀ r : Fin (QParam j), W (k + 1) i (b * QParam k + m + r.val) = W j (j + 1) r.val) ↔
                          (QParam j ∣ m ∧ ∀ r : Fin (QParam j), W k (subType k i b) (m + r.val) = W j (j + 1) r.val) := by
                rw [hdvd_iff]
                constructor <;> rintro ⟨hdm, hall⟩ <;> refine ⟨hdm, fun r => ?_⟩
                · have hmr_lt : m + r.val < QParam k := by
                    rcases hdm with ⟨q, hq⟩
                    rcases QParam_dvd_mono hjk' with ⟨c, hc⟩
                    have hqc : q < c := by rw [hq, hc] at hM; exact Nat.lt_of_mul_lt_mul_left (by omega : QParam j * q < QParam j * c)
                    rw [hq, hc]
                    have : QParam j * q + QParam j ≤ QParam j * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqc
                    have := r.isLt; omega
                  have h1 := hall r
                  rw [W_succ k i _ hk1] at h1
                  have hQpos := QParam_pos k
                  have hdiv : (b * QParam k + m + r.val) / QParam k = b := by
                    have : b * QParam k + m + r.val = QParam k * b + (m + r.val) := by rw [Nat.mul_comm]; omega
                    rw [this, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hmr_lt, Nat.add_zero]
                  have hrem : (b * QParam k + m + r.val) % QParam k = m + r.val := by
                    have : b * QParam k + m + r.val = QParam k * b + (m + r.val) := by rw [Nat.mul_comm]; omega
                    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmr_lt]
                  rw [hdiv, Nat.mod_eq_of_lt (by omega), hrem] at h1
                  exact h1
                · have hmr_lt : m + r.val < QParam k := by
                    rcases hdm with ⟨q, hq⟩
                    rcases QParam_dvd_mono hjk' with ⟨c, hc⟩
                    have hqc : q < c := by rw [hq, hc] at hM; exact Nat.lt_of_mul_lt_mul_left (by omega : QParam j * q < QParam j * c)
                    rw [hq, hc]
                    have : QParam j * q + QParam j ≤ QParam j * c := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hqc
                    have := r.isLt; omega
                  rw [W_succ k i _ hk1]
                  have hQpos := QParam_pos k
                  have hdiv : (b * QParam k + m + r.val) / QParam k = b := by
                    have : b * QParam k + m + r.val = QParam k * b + (m + r.val) := by rw [Nat.mul_comm]; omega
                    rw [this, Nat.mul_add_div hQpos, Nat.div_eq_of_lt hmr_lt, Nat.add_zero]
                  have hrem : (b * QParam k + m + r.val) % QParam k = m + r.val := by
                    have : b * QParam k + m + r.val = QParam k * b + (m + r.val) := by rw [Nat.mul_comm]; omega
                    rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hmr_lt]
                  rw [hdiv, Nat.mod_eq_of_lt (by omega), hrem]
                  exact hall r
              by_cases hc : QParam j ∣ (b * QParam k + m) ∧ ∀ r : Fin (QParam j), W (k + 1) i (b * QParam k + m + r.val) = W j (j + 1) r.val
              · have hq := hiff.mp hc; simp only [hc, hq]
              · simp only [hc, show ¬ (QParam j ∣ m ∧ ∀ r : Fin (QParam j), W k (subType k i b) (m + r.val) = W j (j + 1) r.val) from fun h => hc (hiff.mpr h), ↓reduceIte]
          exact hgen_t (QParam k) (Nat.le_refl _)
      exact hgen_B (totalBlocks k) (Nat.le_refl _)

/-- Every translate shiftXY dx dy T lies in the hull X = closure(orbit(T)). -/
theorem shiftXY_inHull (dx dy : Int) : InHull (shiftXY dx dy T) := by
  intro x0 y0 w h
  refine ⟨x0 + dx, y0 + dy, fun i j _ _ => ?_⟩
  unfold shiftXY
  have hx : x0 + (i : Int) + dx = x0 + dx + (i : Int) := by omega
  have hy : y0 + (j : Int) + dy = y0 + dy + (j : Int) := by omega
  rw [hx, hy]

/-- Product of denominators of a finite family of RatQ coefficients. -/
def prodCoeffDen : (m : Nat) → (Fin m → RatQ) → Nat
  | 0, _ => 1
  | m + 1, cs => (cs ⟨0, Nat.zero_lt_succ m⟩).den * prodCoeffDen m (fun i => cs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

theorem prodCoeffDen_pos (m : Nat) (cs : Fin m → RatQ) : 0 < prodCoeffDen m cs := by
  induction m with
  | zero => exact Nat.zero_lt_one
  | succ m ih => exact Nat.mul_pos (cs ⟨0, Nat.zero_lt_succ m⟩).den_pos (ih _)

theorem prodCoeffDen_dvd (m : Nat) (cs : Fin m → RatQ) (t : Fin m) :
    (cs t).den ∣ prodCoeffDen m cs := by
  induction m with
  | zero => exact Fin.elim0 t
  | succ m ih =>
    cases t with
    | mk val isLt =>
      cases val with
      | zero => exact ⟨prodCoeffDen m _, rfl⟩
      | succ v =>
        exact Nat.dvd_mul_left_of_dvd (ih _ ⟨v, Nat.lt_of_succ_lt_succ isLt⟩) _

theorem RatQ.add_equiv {a1 a2 b1 b2 : RatQ} (ha : RatQ.equiv a1 a2) (hb : RatQ.equiv b1 b2) :
    RatQ.equiv (RatQ.add a1 b1) (RatQ.add a2 b2) := by
  unfold RatQ.equiv RatQ.add at *
  simp only [Int.natCast_mul]
  have h1 : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int), Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have h2 : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int), Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int), Int.mul_left_comm (b1.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [Int.add_mul, Int.add_mul, h1, h2]

theorem RatQ.sub_equiv {a1 a2 b1 b2 : RatQ} (ha : RatQ.equiv a1 a2) (hb : RatQ.equiv b1 b2) :
    RatQ.equiv (RatQ.sub a1 b1) (RatQ.sub a2 b2) := by
  unfold RatQ.equiv RatQ.sub at *
  simp only [Int.natCast_mul]
  have h1 : (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (a1.num * (b1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (a1.num * (a2.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_left_comm (b1.den : Int), ← Int.mul_assoc]
      _ = (a2.num * (a1.den : Int)) * ((b1.den : Int) * (b2.den : Int)) := by rw [ha]
      _ = (a2.num * (b2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (b1.den : Int) (b2.den : Int), Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
  have h2 : (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int)) =
            (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
    calc (b1.num * (a1.den : Int)) * ((a2.den : Int) * (b2.den : Int))
        = (b1.num * (b2.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a2.den : Int) (b2.den : Int), Int.mul_left_comm (a1.den : Int), ← Int.mul_assoc]
      _ = (b2.num * (b1.den : Int)) * ((a1.den : Int) * (a2.den : Int)) := by rw [hb]
      _ = (b2.num * (a2.den : Int)) * ((a1.den : Int) * (b1.den : Int)) := by
            rw [Int.mul_assoc, Int.mul_comm (a1.den : Int) (a2.den : Int), Int.mul_left_comm (b1.den : Int), Int.mul_comm (b1.den : Int) (a1.den : Int), ← Int.mul_assoc]
  rw [Int.sub_mul, Int.sub_mul, h1, h2]

/-- Theorem 4 (Infinite-Rank Rational Cohomology):
    For EVERY N >= 1, the N locally constant classes hFuncQ 2, hFuncQ 3, ..., hFuncQ (N + 1)
    are Q-linearly independent in H^2(Z^2, C_lc(X, Q)) = C_lc(X, Q) / B_Q:
    if sum_{t=0}^{N-1} c_t * hFuncQ (t + 2) is a coboundary on X, then every c_t = 0. -/
theorem cohomology_infinite_rank (N : Nat) (coeffs : Fin N → RatQ)
    (hcob : IsCoboundaryQ (fun z => sumRatQ (listOfFin N (fun t => RatQ.mul (coeffs t) (hFuncQ (t.val + 2) z))))) :
    ∀ t : Fin N, RatQ.equiv (coeffs t) RatQ.zero := by
  rcases hcob with ⟨f, g, hf_lc, hg_lc, heq_cob⟩
  rcases lc_common_den_and_bound f hf_lc with ⟨Df, Mf, hDf_pos, fInt, hf_eq, hf_bnd⟩
  rcases lc_common_den_and_bound g hg_lc with ⟨Dg, Mg, hDg_pos, gInt, hg_eq, hg_bnd⟩
  let Dc : Nat := prodCoeffDen N coeffs
  have hDc_pos : 0 < Dc := prodCoeffDen_pos N coeffs
  let D : Nat := Df * Dg * Dc
  have hD_pos : 0 < D := Nat.mul_pos (Nat.mul_pos hDf_pos hDg_pos) hDc_pos
  -- Integer scaled coefficients C_t = (coeffs t).num * (D / (coeffs t).den)
  let C : Fin N → Int := fun t => (coeffs t).num * ((D / (coeffs t).den : Nat) : Int)
  -- Integer scaled coboundary functions F z = fInt z * (Dg * Dc), G z = gInt z * (Df * Dc)
  let F : (Int → Int → Bool × Bool) → Int := fun z => fInt z * ((Dg * Dc : Nat) : Int)
  let G : (Int → Int → Bool × Bool) → Int := fun z => gInt z * ((Df * Dc : Nat) : Int)
  let M : Nat := max (Mf * (Dg * Dc)) (Mg * (Df * Dc))
  have hF_bnd : ∀ z, (F z).natAbs ≤ M := by
    intro z; dsimp only [F]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hf_bnd z)) (Nat.le_max_left _ _)
  have hG_bnd : ∀ z, (G z).natAbs ≤ M := by
    intro z; dsimp only [G]
    rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (hg_bnd z)) (Nat.le_max_right _ _)
  -- Prove exact integer identity on the hull:
  -- sumInt N (fun t => C t * (if hFuncBool (t + 2) z then 1 else 0)) = (F (shiftX z) - F z) + (G (shiftY z) - G z)
  have hint_id : ∀ z, InHull z →
      sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (if hFuncBool (t + 2) z then 1 else 0) else 0) =
      (F (shiftX z) - F z) + (G (shiftY z) - G z) := by
    intro z hz
    -- Express both sides of heq_cob z hz as RatQ with denominator D
    have hlhs : RatQ.equiv (sumRatQ (listOfFin N (fun t => RatQ.mul (coeffs t) (hFuncQ (t.val + 2) z))))
        ⟨sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (if hFuncBool (t + 2) z then 1 else 0) else 0), D, hD_pos⟩ := by
      have hgen : ∀ (m : Nat) (cs : Fin m → RatQ) (bs : Fin m → Bool),
          (∀ t : Fin m, (cs t).den ∣ D) →
          RatQ.equiv (sumRatQ (listOfFin m (fun t => RatQ.mul (cs t) (if bs t then RatQ.one else RatQ.zero))))
            ⟨sumInt m (fun idx => if hlt : idx < m then (cs ⟨idx, hlt⟩).num * ((D / (cs ⟨idx, hlt⟩).den : Nat) : Int) * (if bs ⟨idx, hlt⟩ then 1 else 0) else 0), D, hD_pos⟩ := by
        intro m
        induction m with
        | zero =>
          intro _ _ _
          simp [sumRatQ, listOfFin, sumInt, RatQ.equiv, RatQ.zero, RatQ.ofInt]
        | succ m ih =>
          intro cs bs hdvd
          have hterm0 : RatQ.equiv (RatQ.mul (cs ⟨0, Nat.zero_lt_succ m⟩) (if bs ⟨0, Nat.zero_lt_succ m⟩ then RatQ.one else RatQ.zero))
              ⟨(cs ⟨0, Nat.zero_lt_succ m⟩).num * ((D / (cs ⟨0, Nat.zero_lt_succ m⟩).den : Nat) : Int) * (if bs ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0), D, hD_pos⟩ := by
            unfold RatQ.equiv
            have hmul : (cs ⟨0, Nat.zero_lt_succ m⟩).den * (D / (cs ⟨0, Nat.zero_lt_succ m⟩).den) = D :=
              Nat.mul_div_cancel' (hdvd ⟨0, Nat.zero_lt_succ m⟩)
            have hmulI : ((cs ⟨0, Nat.zero_lt_succ m⟩).den : Int) * ((D / (cs ⟨0, Nat.zero_lt_succ m⟩).den : Nat) : Int) = (D : Int) := by
              rw [← Int.natCast_mul, hmul]
            cases hb : bs ⟨0, Nat.zero_lt_succ m⟩
            · simp [RatQ.mul, RatQ.zero, RatQ.ofInt]
            · simp only [RatQ.mul, RatQ.one, RatQ.ofInt, Int.mul_one, Nat.mul_one, ↓reduceIte]
              rw [← hmulI, Int.mul_assoc, Int.mul_comm ((cs ⟨0, Nat.zero_lt_succ m⟩).den : Int), ← Int.mul_assoc]
          have htail := ih (fun i => cs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                           (fun i => bs ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
                           (fun i => hdvd ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
          have hcomb := RatQ.add_equiv hterm0 htail
          have hsameD : ∀ (x y : Int), RatQ.equiv (RatQ.add ⟨x, D, hD_pos⟩ ⟨y, D, hD_pos⟩) ⟨x + y, D, hD_pos⟩ := by
            intro x y; unfold RatQ.equiv RatQ.add
            simp only [Int.natCast_mul]
            rw [← Int.add_mul, Int.mul_assoc]
          have hfinal := RatQ.equiv_trans hcomb (hsameD _ _)
          have hsum_shift : ∀ (m' : Nat) (g : Nat → Int),
              g 0 + sumInt m' (fun i => g (i + 1)) = sumInt (m' + 1) g := by
            intro m' g; induction m' with
            | zero => simp [sumInt]
            | succ k ihk =>
              change g 0 + (sumInt k (fun i => g (i + 1)) + g (k + 1)) = sumInt (k + 1) g + g (k + 1)
              rw [← Int.add_assoc, ihk]
          have heq_sum :
              (cs ⟨0, Nat.zero_lt_succ m⟩).num * ((D / (cs ⟨0, Nat.zero_lt_succ m⟩).den : Nat) : Int) * (if bs ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) +
              sumInt m (fun idx => if hlt : idx < m then (cs ⟨idx + 1, Nat.succ_lt_succ hlt⟩).num * ((D / (cs ⟨idx + 1, Nat.succ_lt_succ hlt⟩).den : Nat) : Int) * (if bs ⟨idx + 1, Nat.succ_lt_succ hlt⟩ then 1 else 0) else 0) =
              sumInt (m + 1) (fun idx => if hlt : idx < m + 1 then (cs ⟨idx, hlt⟩).num * ((D / (cs ⟨idx, hlt⟩).den : Nat) : Int) * (if bs ⟨idx, hlt⟩ then 1 else 0) else 0) := by
            let g (idx : Nat) : Int := if hlt : idx < m + 1 then (cs ⟨idx, hlt⟩).num * ((D / (cs ⟨idx, hlt⟩).den : Nat) : Int) * (if bs ⟨idx, hlt⟩ then 1 else 0) else 0
            have h1 := hsum_shift m g
            have hg0 : g 0 = (cs ⟨0, Nat.zero_lt_succ m⟩).num * ((D / (cs ⟨0, Nat.zero_lt_succ m⟩).den : Nat) : Int) * (if bs ⟨0, Nat.zero_lt_succ m⟩ then 1 else 0) := by
              dsimp only [g]; simp only [Nat.zero_lt_succ, ↓reduceDIte]
            have hgt : sumInt m (fun idx => g (idx + 1)) =
                sumInt m (fun idx => if hlt : idx < m then (cs ⟨idx + 1, Nat.succ_lt_succ hlt⟩).num * ((D / (cs ⟨idx + 1, Nat.succ_lt_succ hlt⟩).den : Nat) : Int) * (if bs ⟨idx + 1, Nat.succ_lt_succ hlt⟩ then 1 else 0) else 0) := by
              congr 1; funext idx; dsimp only [g]
              by_cases hlt : idx < m
              · have hlt' : idx + 1 < m + 1 := Nat.succ_lt_succ hlt
                simp only [hlt, hlt', ↓reduceDIte]
              · have hlt' : ¬ (idx + 1 < m + 1) := by omega
                simp only [hlt, hlt', ↓reduceDIte]
            rw [← hg0, ← hgt]; exact h1
          rw [heq_sum] at hfinal
          exact hfinal
      exact hgen N coeffs (fun t => hFuncBool (t.val + 2) z) (fun t => Nat.dvd_mul_left_of_dvd (prodCoeffDen_dvd N coeffs t) (Df * Dg))
    have hrhs : RatQ.equiv (RatQ.add (RatQ.sub (f (shiftX z)) (f z)) (RatQ.sub (g (shiftY z)) (g z)))
        ⟨(F (shiftX z) - F z) + (G (shiftY z) - G z), D, hD_pos⟩ := by
      have hf1 : RatQ.equiv (f (shiftX z)) ⟨F (shiftX z), D, hD_pos⟩ := by
        apply RatQ.equiv_trans (hf_eq (shiftX z))
        unfold RatQ.equiv; dsimp only [F, D]
        simp only [Int.natCast_mul]
        rw [Int.mul_assoc (fInt (shiftX z)), Int.mul_assoc (Df : Int), Int.mul_comm (Df : Int), ← Int.mul_assoc (fInt (shiftX z))]
      have hf2 : RatQ.equiv (f z) ⟨F z, D, hD_pos⟩ := by
        apply RatQ.equiv_trans (hf_eq z)
        unfold RatQ.equiv; dsimp only [F, D]
        simp only [Int.natCast_mul]
        rw [Int.mul_assoc (fInt z), Int.mul_assoc (Df : Int), Int.mul_comm (Df : Int), ← Int.mul_assoc (fInt z)]
      have hg1 : RatQ.equiv (g (shiftY z)) ⟨G (shiftY z), D, hD_pos⟩ := by
        apply RatQ.equiv_trans (hg_eq (shiftY z))
        unfold RatQ.equiv; dsimp only [G, D]
        simp only [Int.natCast_mul]
        calc gInt (shiftY z) * ((Df : Int) * (Dg : Int) * (Dc : Int))
            = gInt (shiftY z) * ((Df : Int) * (Dc : Int) * (Dg : Int)) := by
                congr 1; rw [Int.mul_assoc (Df : Int), Int.mul_comm (Dg : Int) (Dc : Int), ← Int.mul_assoc (Df : Int)]
          _ = gInt (shiftY z) * ((Df : Int) * (Dc : Int)) * (Dg : Int) := (Int.mul_assoc _ _ _).symm
      have hg2 : RatQ.equiv (g z) ⟨G z, D, hD_pos⟩ := by
        apply RatQ.equiv_trans (hg_eq z)
        unfold RatQ.equiv; dsimp only [G, D]
        simp only [Int.natCast_mul]
        calc gInt z * ((Df : Int) * (Dg : Int) * (Dc : Int))
            = gInt z * ((Df : Int) * (Dc : Int) * (Dg : Int)) := by
                congr 1; rw [Int.mul_assoc (Df : Int), Int.mul_comm (Dg : Int) (Dc : Int), ← Int.mul_assoc (Df : Int)]
          _ = gInt z * ((Df : Int) * (Dc : Int)) * (Dg : Int) := (Int.mul_assoc _ _ _).symm
      have hsame_sub : ∀ (x y : Int), RatQ.equiv (RatQ.sub ⟨x, D, hD_pos⟩ ⟨y, D, hD_pos⟩) ⟨x - y, D, hD_pos⟩ := by
        intro x y; unfold RatQ.equiv RatQ.sub; simp only [Int.natCast_mul]; rw [← Int.sub_mul, Int.mul_assoc]
      have hsame_add : ∀ (x y : Int), RatQ.equiv (RatQ.add ⟨x, D, hD_pos⟩ ⟨y, D, hD_pos⟩) ⟨x + y, D, hD_pos⟩ := by
        intro x y; unfold RatQ.equiv RatQ.add; simp only [Int.natCast_mul]; rw [← Int.add_mul, Int.mul_assoc]
      have hs1 := RatQ.equiv_trans (RatQ.sub_equiv hf1 hf2) (hsame_sub _ _)
      have hs2 := RatQ.equiv_trans (RatQ.sub_equiv hg1 hg2) (hsame_sub _ _)
      exact RatQ.equiv_trans (RatQ.add_equiv hs1 hs2) (hsame_add _ _)
    have hboth := RatQ.equiv_trans (RatQ.equiv_symm hlhs) (RatQ.equiv_trans (heq_cob z hz) hrhs)
    unfold RatQ.equiv at hboth
    exact Int.eq_of_mul_eq_mul_right (by omega : (D : Int) ≠ 0) hboth
  -- Now prove C t = 0 for all t : Fin N by contradiction using strict diagonal dominance!
  have hC_zero : ∀ t : Fin N, C t = 0 := by
    by_cases hN0 : N = 0
    · intro t; exact Fin.elim0 (by subst hN0; exact t)
    · -- Define weight w t := (C t).natAbs * (QParam (N + 1) / QParam (t.val + 2))
      -- Notice w t = |(C t) / QParam (t.val + 2)| * QParam (N + 1)!
      let w : Fin N → Nat := fun t => (C t).natAbs * numBlocks (t.val + 2) (N + 1)
      -- Pick tMax : Fin N maximizing w t
      have hex_max : ∃ tMax : Fin N, ∀ t : Fin N, w t ≤ w tMax := by
        have hgen : ∀ (m : Nat) (hm : 0 < m) (g : Fin m → Nat), ∃ im : Fin m, ∀ i : Fin m, g i ≤ g im := by
          intro m; induction m with
          | zero => intro hm; omega
          | succ m ih =>
            intro _ g
            cases m with
            | zero => exact ⟨⟨0, Nat.zero_lt_one⟩, fun i => by have : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega); rw [this]; exact Nat.le_refl _⟩
            | succ m' =>
              rcases ih (Nat.zero_lt_succ m') (fun i => g ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) with ⟨im, him⟩
              let last : Fin (m' + 2) := ⟨m' + 1, Nat.lt_succ_self _⟩
              by_cases hcmp : g ⟨im.val, Nat.lt_succ_of_lt im.isLt⟩ ≤ g last
              · refine ⟨last, fun i => ?_⟩
                by_cases hi : i.val = m' + 1
                · have : i = last := Fin.ext hi; rw [this]; exact Nat.le_refl _
                · exact Nat.le_trans (him ⟨i.val, by omega⟩) hcmp
              · refine ⟨⟨im.val, Nat.lt_succ_of_lt im.isLt⟩, fun i => ?_⟩
                by_cases hi : i.val = m' + 1
                · have : i = last := Fin.ext hi; rw [this]; omega
                · exact him ⟨i.val, by omega⟩
        exact hgen N (by omega) w
      rcases hex_max with ⟨tMax, htMax⟩
      have hw_zero : w tMax = 0 := Decidable.byContradiction fun hne => by
        have hw_pos : 0 < w tMax := by omega
        -- Pick stage k large enough: k >= N + 1 AND QParam k > 100 * M * QParam (N + 1)
        let k : Nat := N + 1 + 100 * M * QParam (N + 1) + 1
        have hk_ge : N + 1 ≤ k := by omega
        have hQk_big : 100 * M * QParam (N + 1) < QParam k :=
          Nat.lt_trans (by omega) (QParam_ge_id k)
        -- Take a copy of W_{k, tMax.val + 3} in Y (since j* = tMax.val + 2 >= 2, block index i* = j* + 1 = tMax.val + 3 <= N + 2 <= mParam k!)
        let jStar : Nat := tMax.val + 2
        let iStar : Nat := jStar + 1
        have hjStar_ge : 2 ≤ jStar := by omega
        have hjStar_le : jStar ≤ N + 1 := by have := tMax.isLt; omega
        have hiStar_le : iStar ≤ mParam k := by unfold mParam; omega
        rcases Y_contains_W k iStar (by omega) (by omega) hiStar_le with ⟨yStart, hdvd_y, hY_W⟩
        -- Sum hint_id over the QParam k x QParam k square [0, QParam k) x [yStart, yStart + QParam k)!
        let S_lhs : Int :=
          sumInt (QParam k) (fun x =>
            sumInt (QParam k) (fun y =>
              sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (if hFuncBool (t + 2) (shiftXY (x : Int) (yStart + (y : Int)) T) then 1 else 0) else 0)))
        let S_rhs : Int :=
          sumInt (QParam k) (fun x =>
            sumInt (QParam k) (fun y =>
              (F (shiftX (shiftXY (x : Int) (yStart + (y : Int)) T)) - F (shiftXY (x : Int) (yStart + (y : Int)) T)) +
              (G (shiftY (shiftXY (x : Int) (yStart + (y : Int)) T)) - G (shiftXY (x : Int) (yStart + (y : Int)) T))))
        have hS_eq : S_lhs = S_rhs := by
          dsimp only [S_lhs, S_rhs]
          congr 1; funext x; congr 1; funext y
          exact hint_id _ (shiftXY_inHull _ _)
        -- Step A: Upper bound |S_rhs| <= 4 * M * QParam k by telescoping!
        have hS_rhs_bnd : S_rhs.natAbs ≤ 4 * M * QParam k := by
          have hswap : ∀ (A B : Nat) (h : Nat → Nat → Int),
              sumInt A (fun x => sumInt B (fun y => h x y)) = sumInt B (fun y => sumInt A (fun x => h x y)) := by
            intro A B h; induction A with
            | zero =>
              simp only [sumInt]
              induction B with
              | zero => rfl
              | succ b ihb => unfold sumInt; rw [← ihb]; omega
            | succ a iha =>
              change sumInt a (fun x => sumInt B (fun y => h x y)) + sumInt B (fun y => h a y) =
                     sumInt B (fun y => sumInt a (fun x => h x y) + h a y)
              rw [iha]
              exact (sumInt_add B (fun y => sumInt a (fun x => h x y)) (fun y => h a y)).symm
          have hsplit : S_rhs =
              sumInt (QParam k) (fun y => sumInt (QParam k) (fun x =>
                F (shiftXY ((x + 1 : Nat) : Int) (yStart + (y : Int)) T) - F (shiftXY (x : Int) (yStart + (y : Int)) T))) +
              sumInt (QParam k) (fun x => sumInt (QParam k) (fun y =>
                G (shiftXY (x : Int) (yStart + ((y + 1 : Nat) : Int)) T) - G (shiftXY (x : Int) (yStart + (y : Int)) T))) := by
            dsimp only [S_rhs]
            have h1 : ∀ x : Nat, sumInt (QParam k) (fun y =>
                (F (shiftX (shiftXY (x : Int) (yStart + (y : Int)) T)) - F (shiftXY (x : Int) (yStart + (y : Int)) T)) +
                (G (shiftY (shiftXY (x : Int) (yStart + (y : Int)) T)) - G (shiftXY (x : Int) (yStart + (y : Int)) T))) =
                sumInt (QParam k) (fun y => F (shiftXY ((x + 1 : Nat) : Int) (yStart + (y : Int)) T) - F (shiftXY (x : Int) (yStart + (y : Int)) T)) +
                sumInt (QParam k) (fun y => G (shiftXY (x : Int) (yStart + ((y + 1 : Nat) : Int)) T) - G (shiftXY (x : Int) (yStart + (y : Int)) T)) := by
              intro x
              rw [sumInt_add]
              congr 1
              · congr 1; funext y
                have hsh : shiftX (shiftXY (x : Int) (yStart + (y : Int)) T) = shiftXY ((x + 1 : Nat) : Int) (yStart + (y : Int)) T := by
                  funext u v; unfold shiftX shiftXY; congr 1; omega
                rw [hsh]
              · congr 1; funext y
                have hsh : shiftY (shiftXY (x : Int) (yStart + (y : Int)) T) = shiftXY (x : Int) (yStart + ((y + 1 : Nat) : Int)) T := by
                  funext u v; unfold shiftY shiftXY; congr 1; omega
                rw [hsh]
            simp only [h1, sumInt_add]
            rw [hswap (QParam k) (QParam k)]
          rw [hsplit]
          have hF_tel : (sumInt (QParam k) (fun y => sumInt (QParam k) (fun x =>
              F (shiftXY ((x + 1 : Nat) : Int) (yStart + (y : Int)) T) - F (shiftXY (x : Int) (yStart + (y : Int)) T)))).natAbs ≤
              QParam k * (2 * M) := by
            apply sumInt_abs_le
            intro y _
            have htel := sumInt_telescope (QParam k) (fun x => F (shiftXY (x : Int) (yStart + (y : Int)) T))
            rw [htel]
            have htri : (F (shiftXY (QParam k : Int) (yStart + (y : Int)) T) - F (shiftXY ((0 : Nat) : Int) (yStart + (y : Int)) T)).natAbs ≤
                        (F (shiftXY (QParam k : Int) (yStart + (y : Int)) T)).natAbs + (F (shiftXY ((0 : Nat) : Int) (yStart + (y : Int)) T)).natAbs :=
              Int.natAbs_sub_le _ _
            have hb1 := hF_bnd (shiftXY (QParam k : Int) (yStart + (y : Int)) T)
            have hb2 := hF_bnd (shiftXY ((0 : Nat) : Int) (yStart + (y : Int)) T)
            omega
          have hG_tel : (sumInt (QParam k) (fun x => sumInt (QParam k) (fun y =>
              G (shiftXY (x : Int) (yStart + ((y + 1 : Nat) : Int)) T) - G (shiftXY (x : Int) (yStart + (y : Int)) T)))).natAbs ≤
              QParam k * (2 * M) := by
            apply sumInt_abs_le
            intro x _
            have htel := sumInt_telescope (QParam k) (fun y => G (shiftXY (x : Int) (yStart + (y : Int)) T))
            rw [htel]
            have htri : (G (shiftXY (x : Int) (yStart + (QParam k : Int)) T) - G (shiftXY (x : Int) (yStart + ((0 : Nat) : Int)) T)).natAbs ≤
                        (G (shiftXY (x : Int) (yStart + (QParam k : Int)) T)).natAbs + (G (shiftXY (x : Int) (yStart + ((0 : Nat) : Int)) T)).natAbs :=
              Int.natAbs_sub_le _ _
            have hb1 := hG_bnd (shiftXY (x : Int) (yStart + (QParam k : Int)) T)
            have hb2 := hG_bnd (shiftXY (x : Int) (yStart + ((0 : Nat) : Int)) T)
            omega
          have htri := Int.natAbs_add_le
            (sumInt (QParam k) (fun y => sumInt (QParam k) (fun x => F (shiftXY ((x + 1 : Nat) : Int) (yStart + (y : Int)) T) - F (shiftXY (x : Int) (yStart + (y : Int)) T))))
            (sumInt (QParam k) (fun x => sumInt (QParam k) (fun y => G (shiftXY (x : Int) (yStart + ((y + 1 : Nat) : Int)) T) - G (shiftXY (x : Int) (yStart + (y : Int)) T))))
          have h4M : QParam k * (2 * M) + QParam k * (2 * M) = 4 * M * QParam k := by
            rw [← Nat.mul_add, Nat.mul_comm (QParam k)]; congr 1; omega
          omega
        -- Step B: Evaluate S_lhs exactly = QParam k * sumInt N (fun t => C t * blockCount (t + 2) k iStar)!
        have hS_lhs_eval : S_lhs = (QParam k : Int) *
            sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (blockCount (t + 2) k iStar : Int) else 0) := by
          have hswap : ∀ (A B : Nat) (h : Nat → Nat → Int),
              sumInt A (fun x => sumInt B (fun y => h x y)) = sumInt B (fun y => sumInt A (fun x => h x y)) := by
            intro A B h; induction A with
            | zero =>
              simp only [sumInt]
              induction B with
              | zero => rfl
              | succ b ihb => unfold sumInt; rw [← ihb]; omega
            | succ a iha =>
              change sumInt a (fun x => sumInt B (fun y => h x y)) + sumInt B (fun y => h a y) =
                     sumInt B (fun y => sumInt a (fun x => h x y) + h a y)
              rw [iha]
              exact (sumInt_add B (fun y => sumInt a (fun x => h x y)) (fun y => h a y)).symm
          have hinner : ∀ x : Nat,
              sumInt (QParam k) (fun y =>
                sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (if hFuncBool (t + 2) (shiftXY (x : Int) (yStart + (y : Int)) T) then 1 else 0) else 0)) =
              sumInt N (fun t => if hlt : t < N then C ⟨t, hlt⟩ * (blockCount (t + 2) k iStar : Int) else 0) := by
            intro x
            rw [hswap (QParam k) N]
            congr 1; funext t
            by_cases hlt : t < N
            · simp only [hlt, ↓reduceDIte]
              rw [sumInt_mul_left]
              congr 1
              exact sum_hFunc_on_W (t + 2) k iStar (by omega) (by omega) (by omega) hiStar_le (x : Int) yStart hdvd_y hY_W
            · simp only [hlt, ↓reduceDIte]
              rw [sumInt_const]; simp
          dsimp only [S_lhs]
          simp only [hinner]
          exact sumInt_const (QParam k) _
        -- Step C: Lower bound |sumInt N (C t * blockCount (t + 2) k iStar)| by strict diagonal dominance!
        -- Split out t = tMax from the other terms!
        let term (t : Nat) : Int := if hlt : t < N then C ⟨t, hlt⟩ * (blockCount (t + 2) k iStar : Int) else 0
        have hdiag_term : (term tMax.val).natAbs * 75 ≥ 71 * w tMax * numBlocks (N + 1) k := by
          dsimp only [term]
          simp only [tMax.isLt, ↓reduceDIte]
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          have hbd := (blockCount_diag_and_off jStar k hjStar_ge (by omega)).1
          have hbc_ge : 71 * numBlocks jStar k ≤ 75 * blockCount jStar k iStar := by
            have hle := blockCount_le_numBlocks jStar k iStar (by omega) (by omega)
            have hsub : 75 * (numBlocks jStar k - blockCount jStar k iStar) = 75 * numBlocks jStar k - 75 * blockCount jStar k iStar :=
              Nat.mul_sub_left_distrib _ _ _
            have hle75 : 75 * blockCount jStar k iStar ≤ 75 * numBlocks jStar k := Nat.mul_le_mul_left 75 hle
            dsimp only [iStar] at hle hsub hle75 ⊢
            omega
          have hnb_prod : numBlocks jStar k = numBlocks jStar (N + 1) * numBlocks (N + 1) k := by
            unfold numBlocks
            rcases QParam_dvd_mono hjStar_le with ⟨c1, hc1⟩
            rcases QParam_dvd_mono hk_ge with ⟨c2, hc2⟩
            have hpos_j := QParam_pos jStar
            have hpos_N := QParam_pos (N + 1)
            rw [hc2, Nat.mul_div_cancel_left c2 hpos_N, hc1, Nat.mul_assoc,
                Nat.mul_div_cancel_left (c1 * c2) hpos_j, Nat.mul_div_cancel_left c1 hpos_j]
          dsimp only [w, jStar] at hbc_ge hnb_prod ⊢
          calc 71 * ((C tMax).natAbs * numBlocks (tMax.val + 2) (N + 1)) * numBlocks (N + 1) k
              = (C tMax).natAbs * (71 * (numBlocks (tMax.val + 2) (N + 1) * numBlocks (N + 1) k)) := by
                  rw [Nat.mul_assoc 71, Nat.mul_assoc ((C tMax).natAbs), Nat.mul_left_comm 71 ((C tMax).natAbs)]
            _ = (C tMax).natAbs * (71 * numBlocks (tMax.val + 2) k) := by rw [← hnb_prod]
            _ ≤ (C tMax).natAbs * (75 * blockCount (tMax.val + 2) k iStar) := Nat.mul_le_mul_left _ hbc_ge
            _ = (C tMax).natAbs * blockCount (tMax.val + 2) k iStar * 75 := by
                  rw [Nat.mul_comm 75, ← Nat.mul_assoc]
        -- Off-diagonal sum: sum over t ≠ tMax of |term t| * 75 <= w tMax * numBlocks (N + 1) k!
        -- Because for t ≠ tMax, 75 * 4^(t + 2) * |term t| <= 4 * w t * numBlocks (N + 1) k <= 4 * w tMax * numBlocks (N + 1) k,
        -- and sum_{t=0}^{N-1} 4 / 4^(t + 2) = sum_{j=2}^{N+1} 4 / 4^j <= 4 / 12 = 1 / 3 < 1!
        let offSum : Int := sumInt N (fun t => if t = tMax.val then 0 else term t)
        have htotal_split : sumInt N term = term tMax.val + offSum := by
          have hgen : ∀ M : Nat, tMax.val < M →
              sumInt M term = term tMax.val + sumInt M (fun t => if t = tMax.val then 0 else term t) := by
            intro M; induction M with
            | zero => intro h; omega
            | succ m ihm =>
              intro hlt
              unfold sumInt
              by_cases heq : m = tMax.val
              · subst heq
                have hzero_rest : ∀ L : Nat, L ≤ tMax.val →
                    sumInt L (fun t => if t = tMax.val then 0 else term t) = sumInt L term := by
                  intro L hL; induction L with
                  | zero => rfl
                  | succ l ihl =>
                    unfold sumInt; rw [ihl (by omega)]
                    have hne : l ≠ tMax.val := by omega
                    simp [hne]
                rw [hzero_rest tMax.val (Nat.le_refl _)]
                simp; omega
              · rw [ihm (by omega)]
                simp [heq]; omega
          exact hgen N tMax.isLt
        have hoff_bnd : offSum.natAbs * 75 ≤ w tMax * numBlocks (N + 1) k := by
          -- Prove by induction on M <= N that 75 * 4^(M + 1) * |(sum_{t < M, t ≠ tMax} term t)| <= (4^(M + 1) - 1) * w tMax * numBlocks (N + 1) k?
          -- Even simpler: 75 * 4^(M + 1) * |sum_{t < M, t ≠ tMax} term t| <= 4^M * w tMax * numBlocks (N + 1) k!
          -- Check! Sum_{t=0}^{M-1} 4 / 4^(t + 2) = (1/4) * sum_{t=0}^{M-1} 1/4^t = (1/4) * (4/3) * (1 - 1/4^M) = (1/3) * (1 - 1/4^M) <= 1/3 < 1!
          -- Multiply by 3 * 4^(M + 1):
          -- Prove: 3 * 75 * 4 ^ (M + 1) * |sum_{t < M, t ≠ tMax} term t| <= (4 ^ (M + 1) - 4) * w tMax * numBlocks (N + 1) k!
          -- Check step M -> M + 1:
          --   At t = M (if M ≠ tMax): 3 * 75 * 4^(M + 2) * |term M| <= 3 * 4 * w tMax * numBlocks (N + 1) k = 12 * ...
          --   Prev term multiplied by 4: 4 * (4^(M + 1) - 4) = 4^(M + 2) - 16.
          --   Sum: (4^(M + 2) - 16) + 12 = 4^(M + 2) - 4! EXACT IDENTITY!!
          have hgen : ∀ M : Nat, M ≤ N →
              225 * 4 ^ (M + 1) * (sumInt M (fun t => if t = tMax.val then 0 else term t)).natAbs ≤
              (4 ^ (M + 1) - 4) * (w tMax * numBlocks (N + 1) k) := by
            intro M hMN
            induction M with
            | zero => simp [sumInt]
            | succ m ihm =>
              unfold sumInt
              have htri := Int.natAbs_add_le
                (sumInt m (fun t => if t = tMax.val then 0 else term t))
                (if m = tMax.val then 0 else term m)
              have hprev := ihm (by omega)
              have hterm_m : 225 * 4 ^ (m + 2) * (if m = tMax.val then 0 else term m).natAbs ≤
                             12 * (w tMax * numBlocks (N + 1) k) := by
                by_cases hmeq : m = tMax.val
                · simp [hmeq]
                · simp only [hmeq, ↓reduceIte]
                  have hmlt : m < N := by omega
                  dsimp only [term]
                  simp only [hmlt, ↓reduceDIte]
                  rw [Int.natAbs_mul, Int.natAbs_natCast]
                  have hbo := (blockCount_diag_and_off (m + 2) k (by omega) (by omega)).2 iStar (by omega) hiStar_le (by omega)
                  have hnb_prod : numBlocks (m + 2) k = numBlocks (m + 2) (N + 1) * numBlocks (N + 1) k := by
                    unfold numBlocks
                    rcases QParam_dvd_mono (show m + 2 ≤ N + 1 by omega) with ⟨c1, hc1⟩
                    rcases QParam_dvd_mono hk_ge with ⟨c2, hc2⟩
                    have hpos_m := QParam_pos (m + 2)
                    have hpos_N := QParam_pos (N + 1)
                    rw [hc2, Nat.mul_div_cancel_left c2 hpos_N, hc1, Nat.mul_assoc,
                        Nat.mul_div_cancel_left (c1 * c2) hpos_m, Nat.mul_div_cancel_left c1 hpos_m]
                  have hwt : w ⟨m, hmlt⟩ ≤ w tMax := htMax ⟨m, hmlt⟩
                  have h225 : 225 * 4 ^ (m + 2) = 3 * (75 * 4 ^ (m + 2)) := by omega
                  rw [h225]
                  calc 3 * (75 * 4 ^ (m + 2)) * ((C ⟨m, hmlt⟩).natAbs * blockCount (m + 2) k iStar)
                      = 3 * (C ⟨m, hmlt⟩).natAbs * (75 * 4 ^ (m + 2) * blockCount (m + 2) k iStar) := by
                          rw [Nat.mul_assoc 3, Nat.mul_left_comm (75 * 4 ^ (m + 2)), ← Nat.mul_assoc 3]
                    _ ≤ 3 * (C ⟨m, hmlt⟩).natAbs * (4 * numBlocks (m + 2) k) := Nat.mul_le_mul_left _ hbo
                    _ = 12 * (w ⟨m, hmlt⟩ * numBlocks (N + 1) k) := by
                          dsimp only [w]
                          rw [hnb_prod]
                          calc 3 * (C ⟨m, hmlt⟩).natAbs * (4 * (numBlocks (m + 2) (N + 1) * numBlocks (N + 1) k))
                              = (3 * 4) * ((C ⟨m, hmlt⟩).natAbs * (numBlocks (m + 2) (N + 1) * numBlocks (N + 1) k)) := by
                                  rw [Nat.mul_assoc 3, Nat.mul_left_comm ((C ⟨m, hmlt⟩).natAbs) 4, ← Nat.mul_assoc 3 4]
                            _ = 12 * ((C ⟨m, hmlt⟩).natAbs * numBlocks (m + 2) (N + 1) * numBlocks (N + 1) k) := by
                                  rw [Nat.mul_assoc ((C ⟨m, hmlt⟩).natAbs)]
                    _ ≤ 12 * (w tMax * numBlocks (N + 1) k) :=
                          Nat.mul_le_mul_left 12 (Nat.mul_le_mul_right _ hwt)
              have h4prev : 225 * 4 ^ (m + 2) * (sumInt m (fun t => if t = tMax.val then 0 else term t)).natAbs ≤
                            (4 ^ (m + 2) - 16) * (w tMax * numBlocks (N + 1) k) := by
                have h4p : 225 * 4 ^ (m + 2) = 4 * (225 * 4 ^ (m + 1)) := by rw [Nat.pow_succ]; omega
                have h4sub : 4 * (4 ^ (m + 1) - 4) = 4 ^ (m + 2) - 16 := by
                  have hge4 : 4 ≤ 4 ^ (m + 1) := by rw [Nat.pow_succ]; have := pow4_pos m; omega
                  rw [Nat.pow_succ]; omega
                rw [h4p, Nat.mul_assoc, ← h4sub, Nat.mul_assoc 4]
                exact Nat.mul_le_mul_left 4 hprev
              have hcomb : (4 ^ (m + 2) - 16) + 12 = 4 ^ (m + 2) - 4 := by
                have hge16 : 16 ≤ 4 ^ (m + 2) := by
                  rw [Nat.pow_succ, Nat.pow_succ]; have := pow4_pos m; omega
                omega
              calc 225 * 4 ^ (m + 2) * (sumInt m (fun t => if t = tMax.val then 0 else term t) + if m = tMax.val then 0 else term m).natAbs
                  ≤ 225 * 4 ^ (m + 2) * ((sumInt m (fun t => if t = tMax.val then 0 else term t)).natAbs + (if m = tMax.val then 0 else term m).natAbs) :=
                      Nat.mul_le_mul_left _ htri
                _ = 225 * 4 ^ (m + 2) * (sumInt m (fun t => if t = tMax.val then 0 else term t)).natAbs +
                    225 * 4 ^ (m + 2) * (if m = tMax.val then 0 else term m).natAbs := Nat.mul_add _ _ _
                _ ≤ (4 ^ (m + 2) - 16) * (w tMax * numBlocks (N + 1) k) + 12 * (w tMax * numBlocks (N + 1) k) :=
                      Nat.add_le_add h4prev hterm_m
                _ = ((4 ^ (m + 2) - 16) + 12) * (w tMax * numBlocks (N + 1) k) := (Nat.add_mul _ _ _).symm
                _ = (4 ^ (m + 2) - 4) * (w tMax * numBlocks (N + 1) k) := by rw [hcomb]
          have hN := hgen N (Nat.le_refl N)
          have hle1 : (4 ^ (N + 1) - 4) * (w tMax * numBlocks (N + 1) k) ≤ 4 ^ (N + 1) * (w tMax * numBlocks (N + 1) k) :=
            Nat.mul_le_mul_right _ (Nat.sub_le _ _)
          have hle2 : 75 * offSum.natAbs * 4 ^ (N + 1) ≤ (w tMax * numBlocks (N + 1) k) * 4 ^ (N + 1) := by
            have h1 : 75 * offSum.natAbs * 4 ^ (N + 1) ≤ 225 * 4 ^ (N + 1) * offSum.natAbs := by
              rw [Nat.mul_right_comm 75]
              exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
            have h2 : (w tMax * numBlocks (N + 1) k) * 4 ^ (N + 1) = 4 ^ (N + 1) * (w tMax * numBlocks (N + 1) k) :=
              Nat.mul_comm _ _
            rw [h2]; exact Nat.le_trans h1 (Nat.le_trans hN hle1)
          have h3 := Nat.le_of_mul_le_mul_right hle2 (pow4_pos (N + 1))
          rw [Nat.mul_comm] at h3; exact h3
        -- Reverse triangle inequality: 75 * |sumInt N term| >= 70 * w tMax * numBlocks (N + 1) k!
        have hsum_lower : 70 * w tMax * numBlocks (N + 1) k ≤ (sumInt N term).natAbs * 75 := by
          have hrev : (term tMax.val).natAbs ≤ (sumInt N term).natAbs + offSum.natAbs := by
            have heq : term tMax.val = sumInt N term + (-offSum) := by omega
            have h1 := Int.natAbs_add_le (sumInt N term) (-offSum)
            rw [← heq, Int.natAbs_neg] at h1; exact h1
          have hrev75 : (term tMax.val).natAbs * 75 ≤ (sumInt N term).natAbs * 75 + offSum.natAbs * 75 := by
            rw [← Nat.add_mul]; exact Nat.mul_le_mul_right 75 hrev
          have h70 : 70 * w tMax * numBlocks (N + 1) k + w tMax * numBlocks (N + 1) k = 71 * w tMax * numBlocks (N + 1) k := by
            rw [← Nat.add_mul]; congr 1; omega
          omega
        -- Combine with S_lhs = QParam k * sumInt N term and |S_lhs| = |S_rhs| <= 4 * M * QParam k!
        have hQ_cancel : (sumInt N term).natAbs ≤ 4 * M := by
          have h1 : S_lhs.natAbs = QParam k * (sumInt N term).natAbs := by
            rw [hS_lhs_eval, Int.natAbs_mul, Int.natAbs_natCast]
          rw [hS_eq] at h1
          have h2 : (sumInt N term).natAbs * QParam k ≤ 4 * M * QParam k := by
            rw [Nat.mul_comm, ← h1]; exact hS_rhs_bnd
          exact Nat.le_of_mul_le_mul_right h2 (QParam_pos k)
        -- Multiply by 75 and by QParam (N + 1):
        -- 70 * 1 * QParam k = 70 * numBlocks (N + 1) k * QParam (N + 1) <= 75 * 4 * M * QParam (N + 1) = 300 * M * QParam (N + 1)
        -- Contradicts QParam k > 100 * M * QParam (N + 1)!
        have hnum_mul : numBlocks (N + 1) k * QParam (N + 1) = QParam k := by
          unfold numBlocks
          rw [Nat.mul_comm]
          exact Nat.mul_div_cancel' (QParam_dvd_mono hk_ge)
        have hcontra1 : 70 * QParam k ≤ 300 * M * QParam (N + 1) := by
          have h1 : 70 * w tMax * numBlocks (N + 1) k ≤ 300 * M := by omega
          have h2 : 70 * numBlocks (N + 1) k ≤ 300 * M := by
            have h3 : 70 * numBlocks (N + 1) k ≤ 70 * w tMax * numBlocks (N + 1) k := by
              have : 70 ≤ 70 * w tMax := Nat.le_mul_of_pos_right 70 hw_pos
              exact Nat.mul_le_mul_right _ this
            exact Nat.le_trans h3 h1
          have h3 := Nat.mul_le_mul_right (QParam (N + 1)) h2
          rw [Nat.mul_assoc 70, hnum_mul] at h3
          exact h3
        have hcontra2 : 70 * (100 * M * QParam (N + 1)) < 70 * QParam k :=
          Nat.mul_lt_mul_of_pos_left hQk_big (by decide)
        have h7000 : 70 * (100 * M * QParam (N + 1)) = 7000 * (M * QParam (N + 1)) := by
          rw [Nat.mul_assoc 100, ← Nat.mul_assoc 70 100]
        have h300 : 300 * M * QParam (N + 1) = 300 * (M * QParam (N + 1)) := Nat.mul_assoc 300 _ _
        omega
      intro t
      have hwt : w t = 0 := by have := htMax t; omega
      dsimp only [w] at hwt
      have hnb_pos : 0 < numBlocks (t.val + 2) (N + 1) := by
        unfold numBlocks
        have hdvd := QParam_dvd_mono (show t.val + 2 ≤ N + 1 by have := t.isLt; omega)
        have hle := Nat.le_of_dvd (QParam_pos (N + 1)) hdvd
        exact Nat.div_pos hle (QParam_pos (t.val + 2))
      have habs : (C t).natAbs = 0 := by
        cases h : (C t).natAbs with
        | zero => rfl
        | succ a =>
          rw [h] at hwt
          have : 0 < (a + 1) * numBlocks (t.val + 2) (N + 1) := Nat.mul_pos (Nat.succ_pos a) hnb_pos
          omega
      exact Int.natAbs_eq_zero.mp habs
  intro t
  have hct := hC_zero t
  dsimp only [C] at hct
  have hd_pos : 0 < D / (coeffs t).den := by
    have hdvd : (coeffs t).den ∣ D := Nat.dvd_mul_left_of_dvd (prodCoeffDen_dvd N coeffs t) (Df * Dg)
    exact Nat.div_pos (Nat.le_of_dvd hD_pos hdvd) (coeffs t).den_pos
  have hnum0 : (coeffs t).num = 0 := by
    have h1 : (coeffs t).num * ((D / (coeffs t).den : Nat) : Int) = 0 * ((D / (coeffs t).den : Nat) : Int) := by
      rw [Int.zero_mul]; exact hct
    exact Int.eq_of_mul_eq_mul_right (by omega : ((D / (coeffs t).den : Nat) : Int) ≠ 0) h1
  unfold RatQ.equiv RatQ.zero RatQ.ofInt
  simp [hnum0]

/-! ## Section 7: Master Counterexample Theorem (Resolution of Antoine Julien's Problem 2.5.1) -/

/-- Master Theorem: The explicit 2D unit-square tiling T : Z x Z -> Bool x Bool disproves
    Antoine Julien's Open Problem 2.5.1 (arXiv:1604.06280, Section 2.5) in dimension d = 2:
    1. Every configuration in the hull X = closure(orbit(T)) is totally aperiodic.
    2. T is repetitive (its hull X is minimal).
    3. T has quadratic patch complexity p_T(n) = O(n^2) (with p_T(n) <= 8 n^2 for all n >= RParam 1).
    4. The rational cohomology H^2(Z^2, C_lc(X, Q)) = C_lc(X, Q) / ((T1 - I) C_lc(X, Q) + (T2 - I) C_lc(X, Q))
       has infinite dimension over Q (for every N >= 1, hFuncQ 2, ..., hFuncQ (N + 1) are Q-linearly independent). -/
theorem julien_problem_2_5_1_disproved :
    (∀ z, InHull z → ∀ dx dy : Int, (∀ x y : Int, z (x + dx) (y + dy) = z x y) → dx = 0 ∧ dy = 0) ∧
    (∀ n : Nat, ∀ x0 y0 : Int, ∃ L : Nat, 0 < L ∧ ∀ bx by_ : Int,
      ∃ tx ty : Int, bx ≤ tx ∧ tx < bx + (L : Int) ∧ by_ ≤ ty ∧ ty < by_ + (L : Int) ∧
        ∀ i j : Nat, i < n → j < n → T (tx + (i : Int)) (ty + (j : Int)) = T (x0 + (i : Int)) (y0 + (j : Int))) ∧
    (∃ C : Nat, ∀ n : Nat, 1 ≤ n → ComplexityBound n (C * n * n)) ∧
    (∀ N : Nat, ∀ coeffs : Fin N → RatQ,
      IsCoboundaryQ (fun z => sumRatQ (listOfFin N (fun t => RatQ.mul (coeffs t) (hFuncQ (t.val + 2) z)))) →
      ∀ t : Fin N, RatQ.equiv (coeffs t) RatQ.zero) :=
  ⟨hull_totally_aperiodic, tiling_repetitive, quadratic_complexity_all, cohomology_infinite_rank⟩

end JulienCounterexample

#print axioms JulienCounterexample.julien_problem_2_5_1_disproved

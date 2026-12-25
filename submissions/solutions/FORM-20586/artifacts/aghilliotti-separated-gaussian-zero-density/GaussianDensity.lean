import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open Filter Finset
open scoped BigOperators Topology

namespace GaussianDensity

set_option maxHeartbeats 1200000

noncomputable def coeff (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | _ + 1, 0 => 1
  | n + 1, k + 1 => coeff a n (k + 1) + a n * coeff a n k

theorem coeff_zero (a : ℕ → ℝ) (n : ℕ) : coeff a n 0 = 1 := by
  cases n <;> simp [coeff]

theorem coeff_nonneg (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (n k : ℕ) :
    0 ≤ coeff a n k := by
  induction n generalizing k with
  | zero => by_cases hk : k = 0 <;> simp [coeff, hk]
  | succ n ih =>
    cases k with
    | zero => simp [coeff]
    | succ k => exact add_nonneg (ih _) (mul_nonneg (ha _) (ih _))

theorem coeff_eq_zero (a : ℕ → ℝ) (n k : ℕ) (hk : n < k) : coeff a n k = 0 := by
  induction n generalizing k with
  | zero =>
    have : k ≠ 0 := by omega
    simp [coeff, this]
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [coeff, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

theorem coeff_mono (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (k : ℕ) :
    Monotone fun n => coeff a n k := by
  apply monotone_nat_of_le_succ
  intro n
  cases k with
  | zero => simp [coeff_zero]
  | succ k =>
    rw [coeff]
    exact le_add_of_nonneg_right <| mul_nonneg (ha n) (coeff_nonneg a ha n k)

theorem coeff_succ_sum (a : ℕ → ℝ) (n k : ℕ) :
    coeff a n (k + 1) = ∑ i ∈ range n, a i * coeff a i k := by
  induction n with
  | zero => simp [coeff]
  | succ n ih => rw [coeff, ih, sum_range_succ]

noncomputable def majorant : ℕ → ℝ
  | 0 => 1
  | k + 1 => majorant k * ((4/3) * (1/4) ^ (k+1))

theorem majorant_nonneg (k : ℕ) : 0 ≤ majorant k := by
  induction k with
  | zero => norm_num [majorant]
  | succ k ih => exact mul_nonneg ih (by positivity)

theorem geometric_tail (k : ℕ) :
    (∑' i : ℕ, ((1/4 : ℝ) ^ (i + k + 1))) = (4/3 : ℝ) * (1/4) ^ (k+1) := by
  simp_rw [show ∀ (i : ℕ), i + k + 1 = i + (k + 1) by omega, pow_add]
  rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
  norm_num

theorem coeff_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (k n : ℕ) : coeff a n k ≤ majorant k := by
  induction k generalizing n with
  | zero => simp [coeff_zero, majorant]
  | succ k ih =>
    rw [coeff_succ_sum, majorant]
    have hM := majorant_nonneg k
    let u (i : ℕ) : ℝ := if k ≤ i then (1/4 : ℝ) ^ (i+1) * majorant k else 0
    have hu (i : ℕ) : 0 ≤ u i := by
      unfold u
      split_ifs
      · exact mul_nonneg (by positivity) hM
      · rfl
    have hs : Summable u := by
      apply Summable.of_norm_bounded
        ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num)).mul_right ((1/4 : ℝ) * majorant k))
      intro i
      rw [Real.norm_eq_abs, abs_of_nonneg (hu i)]
      unfold u
      split_ifs
      · rw [pow_succ, mul_assoc]
      · exact mul_nonneg (by positivity) (mul_nonneg (by norm_num) hM)
    calc
      _ ≤ ∑ i ∈ range n, u i := by
        apply sum_le_sum
        intro i _
        unfold u
        split_ifs with h
        · exact mul_le_mul (ha i).2 (ih i) (coeff_nonneg a (fun i => (ha i).1) i k)
            (by positivity)
        · rw [coeff_eq_zero _ _ _ (by omega), mul_zero]
      _ ≤ ∑' i : ℕ, u i := hs.sum_le_tsum _ (fun i _ => hu i)
      _ = _ := by
        rw [← hs.sum_add_tsum_nat_add k]
        have hfirst : ∑ i ∈ range k, u i = 0 := by
          apply sum_eq_zero
          intro i h
          simp [u, show ¬ k ≤ i by exact not_le.mpr (mem_range.mp h)]
        rw [hfirst, zero_add]
        simp only [u, Nat.le_add_left, ite_true]
        rw [tsum_mul_right, geometric_tail]
        ring


theorem majorant_scale (k : ℕ) :
    (2 : ℝ) ^ (k*k) * majorant k = (2/3 : ℝ)^k := by
  induction k with
  | zero => norm_num [majorant]
  | succ k ih =>
    have exponent : (k+1)*(k+1) = k*k + (2*k+1) := by ring
    have ratio : (2 : ℝ)^(2*k+1) * ((4/3) * (1/4)^(k+1)) = 2/3 := by
      rw [pow_succ, pow_succ (1/4 : ℝ), pow_mul, div_pow]
      have h : (2 : ℝ)^2 = 4 := by norm_num
      rw [h, one_pow]
      field_simp
    rw [exponent, pow_add, majorant, pow_succ (2/3 : ℝ)]
    calc
      _ = ((2 : ℝ) ^ (k*k) * majorant k) *
          ((2 : ℝ)^(2*k+1) * ((4/3) * (1/4)^(k+1))) := by ring
      _ = _ := by rw [ih, ratio]

theorem finite_poly (a : ℕ → ℝ) (n : ℕ) (t : ℝ) :
    (∑ k ∈ range (n+1), (-1 : ℝ)^k * coeff a n k * t^k) =
      ∏ i ∈ range n, (1 - a i * t) := by
  induction n with
  | zero => simp [coeff]
  | succ n ih =>
    let u (k : ℕ) : ℝ := (-1 : ℝ)^k * coeff a n k * t^k
    have hs (k : ℕ) : (-1 : ℝ)^(k+1) * coeff a (n+1) (k+1) * t^(k+1) =
        u (k+1) - (a n*t)*u k := by
      simp only [u, coeff, pow_succ]
      ring
    have hshift : (∑ k ∈ range (n+1), u (k+1)) + 1 =
        ∑ k ∈ range (n+1), u k := by
      calc
        _ = ∑ k ∈ range (n+2), u k := by
          rw [sum_range_succ' u (n+1)]
          simp [u, coeff_zero]
        _ = _ := by
          rw [sum_range_succ]
          simp [u, coeff_eq_zero a n (n+1) (by omega)]
    rw [prod_range_succ, ← ih, sum_range_succ']
    simp only [hs, coeff_zero, pow_zero, mul_one, sum_sub_distrib, ← mul_sum]
    change ((∑ k ∈ range (n+1), u (k+1)) - (a n*t) *
      (∑ k ∈ range (n+1), u k)) + 1 =
      (∑ k ∈ range (n+1), u k) * (1-a n*t)
    linarith

noncomputable def gaussian (x : ℝ) : ℝ := (2 : ℝ)^(-x^2)

theorem gaussian_le_one (x : ℝ) : gaussian x ≤ 1 := by
  unfold gaussian
  convert Real.rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2 : ℝ))
    (show -x^2 ≤ 0 by nlinarith) using 1
  simp

theorem gaussian_pos (x : ℝ) : 0 < gaussian x := by
  unfold gaussian
  exact Real.rpow_pos_of_pos (by norm_num) _

theorem gaussian_factor (x : ℝ) (k : ℕ) :
    (2 : ℝ)^(k*k) * gaussian (x - k) = gaussian x * ((2 : ℝ)^(2*x))^k := by
  unfold gaussian
  rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num), ← Real.rpow_natCast (x := (2:ℝ)^(2*x)),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
  push_cast
  ring_nf

noncomputable def limitCoeff (a : ℕ → ℝ) (k : ℕ) : ℝ := ⨆ n, coeff a n k

theorem limitCoeff_tendsto (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (k : ℕ) : Tendsto (fun n => coeff a n k) atTop (𝓝 (limitCoeff a k)) :=
  tendsto_atTop_ciSup (coeff_mono a (fun i => (ha i).1) k)
    ⟨majorant k, Set.forall_mem_range.mpr (coeff_bound a ha k)⟩

noncomputable def weights (a : ℕ → ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (2 : ℝ)^(k*k) * limitCoeff a k

noncomputable def finiteWeights (a : ℕ → ℝ) (n k : ℕ) : ℝ :=
  (-1 : ℝ)^k * (2 : ℝ)^(k*k) * coeff a n k

theorem finiteWeights_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (n k : ℕ) : |finiteWeights a n k| ≤ (2/3 : ℝ)^k := by
  unfold finiteWeights
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), abs_of_nonneg (coeff_nonneg a (fun i => (ha i).1) n k),
    ← majorant_scale]
  exact mul_le_mul_of_nonneg_left (coeff_bound a ha k n) (by positivity)

theorem weights_tendsto (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (k : ℕ) : Tendsto (fun n => finiteWeights a n k) atTop (𝓝 (weights a k)) :=
  (limitCoeff_tendsto a ha k).const_mul _

theorem weights_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (k : ℕ) : |weights a k| ≤ (2/3 : ℝ)^k :=
  le_of_tendsto ((weights_tendsto a ha k).abs) (Eventually.of_forall fun n => finiteWeights_bound a ha n k)


noncomputable def series (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, weights a k * gaussian (x - k)

theorem finite_term_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (n k : ℕ) (x : ℝ) : ‖finiteWeights a n k * gaussian (x-k)‖ ≤ (2/3 : ℝ)^k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussian_pos _)]
  exact (mul_le_mul_of_nonneg_left (gaussian_le_one _) (abs_nonneg _)).trans
    (by simpa using finiteWeights_bound a ha n k)

theorem term_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (k : ℕ) (x : ℝ) : ‖weights a k * gaussian (x-k)‖ ≤ (2/3 : ℝ)^k := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussian_pos _)]
  exact (mul_le_mul_of_nonneg_left (gaussian_le_one _) (abs_nonneg _)).trans
    (by simpa using weights_bound a ha k)

theorem series_summable (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (x : ℝ) : Summable fun k : ℕ => weights a k * gaussian (x-k) :=
  Summable.of_norm_bounded (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3)
    (by norm_num)) fun k => term_bound a ha k x

theorem series_bound (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (x : ℝ) : |series a x| ≤ 3 := by
  rw [← Real.norm_eq_abs, series, show (3:ℝ) = (∑' k : ℕ, (2/3 : ℝ)^k) by
    rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)]
    norm_num]
  have hg := summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num)
  have hnorm : Summable fun k : ℕ => ‖weights a k * gaussian (x-k)‖ := by
    apply Summable.of_norm_bounded hg
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact term_bound a ha k x
  exact (norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum (fun k => term_bound a ha k x) hg)

theorem finite_series (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (∑' k : ℕ, finiteWeights a n k * gaussian (x-k)) =
      gaussian x * ∏ i ∈ range n, (1 - a i * (2 : ℝ)^(2*x)) := by
  rw [tsum_eq_sum (s := range (n+1)), ← finite_poly a n, mul_sum]
  · apply sum_congr rfl
    intro k _
    unfold finiteWeights
    calc
      _ = ((-1 : ℝ)^k * coeff a n k) * ((2 : ℝ)^(k*k) * gaussian (x-k)) := by ring
      _ = _ := by rw [gaussian_factor]; ring
  · intro k hk
    have hlt : n < k := by simpa [mem_range, Nat.not_lt, Nat.succ_le_iff] using hk
    simp [finiteWeights, coeff_eq_zero a n k hlt]

theorem products_tendsto (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (x : ℝ) :
    Tendsto (fun n => gaussian x * ∏ i ∈ range n, (1 - a i * (2 : ℝ)^(2*x)))
      atTop (𝓝 (series a x)) := by
  simp_rw [← finite_series]
  exact tendsto_tsum_of_dominated_convergence
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 2/3) (by norm_num))
    (fun k => (weights_tendsto a ha k).mul_const _)
    (Eventually.of_forall fun n k => finite_term_bound a ha n k x)

theorem series_root (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (x : ℝ) (i : ℕ) (h : a i * (2 : ℝ)^(2*x) = 1) : series a x = 0 := by
  have h0 : ∀ᶠ n : ℕ in atTop, (gaussian x * ∏ j ∈ range n, (1 - a j * (2 : ℝ)^(2*x))) = 0 := by
    filter_upwards [eventually_ge_atTop (i+1)] with n hn
    rw [Finset.prod_eq_zero (mem_range.mpr (by omega) : i ∈ range n) (sub_eq_zero.mpr h.symm), mul_zero]
  exact tendsto_nhds_unique (products_tendsto a ha x) (tendsto_const_nhds.congr' (h0.mono fun _ h => h.symm))

theorem product_ge_one_sub_sum (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1))
    (n : ℕ) :
    1 - (∑ i ∈ range n, a i) ≤ ∏ i ∈ range n, (1-a i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : a n ≤ 1 := (ha n).2.trans (pow_le_one₀ (by norm_num) (by norm_num))
    rw [sum_range_succ, prod_range_succ]
    calc
      _ ≤ (1 - ∑ i ∈ range n, a i)*(1-a n) := by
        have hz : 0 ≤ (∑ i ∈ range n, a i)*a n :=
          mul_nonneg (sum_nonneg fun i _ => (ha i).1) (ha n).1
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hb)

theorem series_nonzero (a : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i ∧ a i ≤ (1/4 : ℝ)^(i+1)) :
    (2/3 : ℝ) ≤ series a 0 := by
  apply ge_of_tendsto (products_tendsto a ha 0)
  apply Eventually.of_forall
  intro n
  have hsum : (∑ i ∈ range n, a i) ≤ (1/3 : ℝ) := by
    calc
      _ ≤ ∑ i ∈ range n, (1/4 : ℝ)^(i+1) := sum_le_sum fun i _ => (ha i).2
      _ ≤ ∑' i : ℕ, (1/4 : ℝ)^(i+1) := by
        have hs := (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4)
          (by norm_num)).mul_right (1/4 : ℝ)
        simp_rw [pow_succ]
        exact hs.sum_le_tsum _ (fun i _ => by positivity)
      _ = _ := by rw [geometric_tail 0]; norm_num
  norm_num [gaussian]
  linarith [product_ge_one_sub_sum a ha n]

def exponent (i : ℕ) : ℕ := i+1 + 2^(Nat.log2 (i+1)+1)

noncomputable def rootInverse (i : ℕ) : ℝ := (1/2 : ℝ)^(exponent i)

theorem rootInverse_bound (i : ℕ) : 0 ≤ rootInverse i ∧ rootInverse i ≤ (1/4 : ℝ)^(i+1) := by
  have h : 2*(i+1) ≤ exponent i := by
    have := Nat.lt_log2_self (n := i+1)
    unfold exponent
    omega
  constructor
  · unfold rootInverse
    positivity
  · calc
      rootInverse i ≤ (1/2 : ℝ)^(2*(i+1)) := pow_le_pow_of_le_one (by norm_num) (by norm_num) h
      _ = _ := by rw [pow_mul]; norm_num

theorem dyadic_root (L j : ℕ) (hj : j ≤ 2*L) :
    series rootInverse ((3*2^(2*L) : ℕ) + (j : ℝ)/2) = 0 := by
  let b : ℕ := 2*L
  let m : ℕ := 2^(b+1) + j
  have hpos : 0 < m := by dsimp [m]; positivity
  have hlt : j < 2^(b+1) := by
    have := Nat.lt_two_pow_self (n := b+1)
    omega
  have hm : m-1+1 = m := by omega
  have hlog : m.log2 = b+1 := by
    apply (Nat.log2_eq_iff (by omega)).2
    constructor
    · dsimp [m]; omega
    · rw [pow_succ]
      dsimp [m]
      omega
  have hexp : exponent (m-1) = 6*2^b + j := by
    unfold exponent
    rw [hm, hlog]
    dsimp [m]
    rw [pow_succ, pow_succ (2:ℕ) (b+1), pow_succ]
    omega
  apply series_root rootInverse rootInverse_bound _ (m-1)
  unfold rootInverse
  rw [hexp, show 2 * ((3*2^(2*L) : ℕ) + (j : ℝ)/2) = ((6*2^b + j : ℕ) : ℝ) by
    push_cast
    dsimp [b]
    ring, Real.rpow_natCast, ← mul_pow]
  norm_num


open scoped ENNReal

noncomputable def coefficients : ℤ → ℝ
  | .ofNat k => weights rootInverse k
  | .negSucc _ => 0

theorem coefficients_bound (k : ℤ) : |coefficients k| ≤ 1 := by
  cases k with
  | ofNat k =>
    exact (weights_bound rootInverse rootInverse_bound k).trans
      (pow_le_one₀ (by norm_num) (by norm_num))
  | negSucc k => norm_num [coefficients]

theorem integer_expansion (x : ℝ) :
    HasSum (fun k : ℤ => coefficients k * gaussian (x-k)) (series rootInverse x) := by
  let f (k : ℤ) := coefficients k * gaussian (x-k)
  have hn : HasSum (fun k : ℕ => f (k:ℤ)) (series rootInverse x) := by
    simpa only [f, coefficients, series, Int.cast_natCast] using
      (series_summable rootInverse rootInverse_bound x).hasSum
  have hz : HasSum (fun k : ℕ => f (-(↑k + 1))) 0 := by
    convert hasSum_zero (β := ℕ) (α := ℝ) using 1
    ext k
    change f (Int.negSucc k) = 0
    simp [f, coefficients]
  simpa only [add_zero] using HasSum.of_nat_of_neg_add_one hn hz

def signChanges (c : ℤ → ℝ) : Set ℤ :=
  {i | ∃ r : ℤ, 0 < r ∧ c i * c (i+r) < 0 ∧ ∀ l : ℤ, 0 < l → l < r → c (i+l) = 0}

noncomputable def countInWindow (S : Set ℝ) (L : ℕ) : ℝ≥0∞ :=
  ⨆ A : ℝ, ⨆ t : Finset ℝ, ⨆ (_ : (t : Set ℝ) ⊆ S ∩ Set.Icc A (A+L)), (t.card : ℝ≥0∞)

noncomputable def upperDensity (S : Set ℝ) : ℝ≥0∞ :=
  ⨅ N : ℕ, ⨆ (L : ℕ) (_ : N < L), countInWindow S L / (L : ℝ≥0∞)

theorem count_int_bound (s : Set ℤ) (L : ℕ) :
    countInWindow ((fun k : ℤ => (k : ℝ)) '' s) L ≤ (L+1 : ℕ) := by
  classical
  apply iSup_le
  intro A
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  let q : ℤ := ⌈A⌉
  let T : Finset ℤ := Finset.Icc q (q+(L : ℤ))
  let U : Finset ℝ := T.map ⟨fun k : ℤ => (k:ℝ), Int.cast_injective⟩
  have htU : t ⊆ U := by
    intro x hx
    have h := ht hx
    obtain ⟨z, _, rfl⟩ := h.1
    apply Finset.mem_map.mpr
    refine ⟨z, ?_, rfl⟩
    apply mem_Icc.mpr
    constructor
    · exact Int.ceil_le.mpr h.2.1
    · have hc : (z : ℝ) ≤ ((q + (L : ℤ) : ℤ) : ℝ) := by
        push_cast
        exact h.2.2.trans (by dsimp [q]; linarith [Int.le_ceil A])
      exact_mod_cast hc
  have hcard : #(U) ≤ L+1 := by
    simp [U, T, Int.card_Icc]
    omega
  exact_mod_cast (card_le_card htU).trans hcard

theorem count_zero_bound (L : ℕ) :
    (2*L+1 : ℕ) ≤ countInWindow {x | series rootInverse x = 0} L := by
  classical
  let A : ℝ := (3*2^(2*L) : ℕ)
  let embedding : ℕ ↪ ℝ := ⟨fun j => A+(j:ℝ)/2, by
    intro j k h
    apply Nat.cast_injective (R := ℝ)
    dsimp at h
    linarith⟩
  let T := (range (2*L+1)).map embedding
  have hs : (↑T : Set ℝ) ⊆ {x | series rootInverse x = 0} ∩ Set.Icc A (A+L) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hx
    have h := (Nat.lt_succ_iff.mp (mem_range.mp hj))
    constructor
    · exact dyadic_root L j h
    · have h' : (j : ℝ) ≤ 2*(L : ℝ) := by exact_mod_cast h
      change A ≤ A+(j:ℝ)/2 ∧ A+(j:ℝ)/2 ≤ A+(L:ℝ)
      constructor
      · have hj0 : (0:ℝ) ≤ j := by positivity
        linarith
      · linarith
  calc
    _ = (T.card : ℝ≥0∞) := by simp [T]
    _ ≤ _ := le_iSup_of_le A (le_iSup_of_le T (le_iSup (fun _ : (↑T : Set ℝ) ⊆ _ => (T.card : ℝ≥0∞)) hs))


theorem upperDensity_integers (s : Set ℤ) :
    upperDensity ((fun k : ℤ => (k : ℝ)) '' s) ≤ ENNReal.ofReal (3/2) := by
  apply iInf_le_of_le 1
  apply iSup_le
  intro L
  apply iSup_le
  intro hL
  have hL' : 2 ≤ (L : ℝ) := by exact_mod_cast (show 2 ≤ L by omega)
  rw [ENNReal.div_le_iff (by positivity) (by simp)]
  calc
    _ ≤ ((L+1 : ℕ) : ℝ≥0∞) := count_int_bound s L
    _ ≤ ENNReal.ofReal ((3/2)*(L:ℝ)) := by
      rw [← ENNReal.ofReal_natCast]
      apply ENNReal.ofReal_le_ofReal
      push_cast
      linarith
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast]

theorem upperDensity_zeros :
    (2 : ℝ≥0∞) ≤ upperDensity {x | series rootInverse x = 0} := by
  apply le_iInf
  intro N
  apply le_iSup_of_le (N+1)
  apply le_iSup_of_le (Nat.lt_succ_self N)
  apply (ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by simp))).2
  calc
    _ ≤ ((2*(N+1)+1 : ℕ) : ℝ≥0∞) := by
      norm_cast
      omega
    _ ≤ _ := count_zero_bound (N+1)

/-- The Gaussian case of Problem 4.12 fails for the upper Beurling density.
The source's Pólya frequency class explicitly includes this Gaussian.
There is no density convention mismatch: the zero lower bound uses integer
endpoints, and the coefficient upper bound permits all real endpoints. -/
theorem problem_4_12_counterexample :
    ∃ (c : ℤ → ℝ) (f : ℝ → ℝ),
      (∀ k, |c k| ≤ 1) ∧ (∀ x, |f x| ≤ 3) ∧ f 0 ≠ 0 ∧
      (∀ x, HasSum (fun k : ℤ => c k * gaussian (x-k)) (f x)) ∧
      upperDensity ((fun k : ℤ => (k:ℝ)) '' signChanges c) <
        upperDensity {x | f x = 0} := by
  refine ⟨coefficients, series rootInverse, coefficients_bound,
    series_bound rootInverse rootInverse_bound, ?_, integer_expansion, ?_⟩
  · have := series_nonzero rootInverse rootInverse_bound
    linarith
  · calc
      _ ≤ ENNReal.ofReal (3/2) := upperDensity_integers _
      _ < (2 : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_ofNat]
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
      _ ≤ _ := upperDensity_zeros

end GaussianDensity

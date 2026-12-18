import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic

open MeasureTheory

namespace FuzzyPartition

/-- An even continuous generating function, given in terms of distance from zero. -/
noncomputable def kernel (x : ℝ) : ℝ :=
  (3 / 4) * (max (1 - |x|) 0 + min (1 / 3) (max (2 / 3 - |x|) 0))

lemma kernel_cont : Continuous kernel := by unfold kernel; fun_prop

lemma kernel_even (x : ℝ) : kernel (-x) = kernel x := by simp [kernel]

lemma kernel_range (x : ℝ) : kernel x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_nonneg x
  unfold kernel
  constructor
  · positivity
  · have hv : max (1 - |x|) 0 ≤ 1 := max_le (by linarith) (by norm_num)
    linarith [min_le_left (1 / 3 : ℝ) (max (2 / 3 - |x|) 0)]

lemma kernel_support (x : ℝ) : 0 < kernel x ↔ |x| < 1 := by
  unfold kernel
  constructor
  · contrapose!
    intro h
    rw [max_eq_right (by linarith), max_eq_right (by linarith)]
    norm_num
  · intro h
    have hl : 0 < max (1 - |x|) 0 := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hr : 0 ≤ min (1 / 3 : ℝ) (max (2 / 3 - |x|) 0) := le_min (by norm_num) (le_max_right _ _)
    linarith

lemma kernel_zero (x : ℝ) (h : 1 ≤ |x|) : kernel x = 0 :=
  le_antisymm (le_of_not_gt (mt (kernel_support x).mp (not_lt_of_ge h))) (kernel_range x).1

lemma kernel_antitone : AntitoneOn kernel (Set.Ici 0) := by
  intro x hx y hy hxy
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  unfold kernel
  rw [abs_of_nonneg hx', abs_of_nonneg hy']
  exact mul_le_mul_of_nonneg_left
    (add_le_add (max_le_max (by linarith) le_rfl)
      (min_le_min le_rfl (max_le_max (by linarith) le_rfl))) (by norm_num)

lemma kernel_small {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1 / 3) :
    kernel x = 1 - 3 * x / 4 := by
  unfold kernel
  rw [abs_of_nonneg h0, max_eq_left (by linarith), max_eq_left (by linarith),
    min_eq_left (by linarith)]
  ring

lemma kernel_mid {x : ℝ} (h0 : 1 / 3 ≤ x) (h1 : x ≤ 2 / 3) :
    kernel x = 5 / 4 - 3 * x / 2 := by
  unfold kernel
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_left (by linarith),
    min_eq_right (by linarith)]
  ring

lemma kernel_big {x : ℝ} (h0 : 2 / 3 ≤ x) (h1 : x ≤ 1) :
    kernel x = 3 * (1 - x) / 4 := by
  unfold kernel
  rw [abs_of_nonneg (by linarith), max_eq_left (by linarith), max_eq_right (by linarith),
    min_eq_right (by norm_num)]
  ring

lemma kernel_reflect (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    kernel x + kernel (1 - x) = 1 := by
  by_cases hs : x ≤ 1 / 3
  · rw [kernel_small h0 hs, kernel_big (by linarith) (by linarith)]
    ring
  by_cases hm : x ≤ 2 / 3
  · rw [kernel_mid (by linarith) hm, kernel_mid (by linarith) (by linarith)]
    ring
  · rw [kernel_big (by linarith) h1, kernel_small (by linarith) (by linarith)]
    ring

lemma kernel_symmetry (y : ℝ) (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    (∫ x in (1 / 2 - y)..(1 / 2 + y), kernel x) = y := by
  let a := (1 / 2 : ℝ) - y
  let b := (1 / 2 : ℝ) + y
  change (∫ x in a..b, kernel x) = y
  have har : a ≤ b := by dsimp [a, b]; linarith
  have hf : Continuous (fun x : ℝ => kernel (1 - x)) :=
    kernel_cont.comp (continuous_const.sub continuous_id)
  have hsub : (∫ x in a..b, kernel (1 - x)) = ∫ x in a..b, kernel x := by
    rw [intervalIntegral.integral_comp_sub_left]
    congr 1 <;> dsimp [a, b] <;> ring
  have hadd := intervalIntegral.integral_add
    (kernel_cont.intervalIntegrable (μ := volume) a b) (hf.intervalIntegrable (μ := volume) a b)
  have heq : (∫ x in a..b, (kernel x + kernel (1 - x))) = ∫ _ in a..b, (1 : ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hs := Set.mem_Icc.mp (by simpa [Set.uIcc_of_le har] using hx : x ∈ Set.Icc a b)
    apply kernel_reflect
    · dsimp [a] at hs; linarith [hs.1]
    · dsimp [b] at hs; linarith [hs.2]
  rw [hadd, hsub] at heq
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, a, b] at heq
  linarith

lemma three_local (x : ℝ) (hx : |x| ≤ 1 / 3) :
    kernel (x + 2 / 3) + kernel x + kernel (x - 2 / 3) = 3 / 2 := by
  have local_nonneg (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 3) :
      kernel (u + 2 / 3) + kernel u + kernel (u - 2 / 3) = 3 / 2 := by
    rw [show u - 2 / 3 = -(2 / 3 - u) by ring, kernel_even]
    rw [kernel_big (by linarith) (by linarith), kernel_small hu0 hu1,
      kernel_mid (by linarith) (by linarith)]
    ring
  by_cases h0 : 0 ≤ x
  · exact local_nonneg x h0 ((abs_le.mp hx).2)
  · have he := local_nonneg (-x) (by linarith) (by linarith [(abs_le.mp hx).1])
    rw [show -x + 2 / 3 = -(x - 2 / 3) by ring,
      show -x - 2 / 3 = -(x + 2 / 3) by ring,
      kernel_even, kernel_even, kernel_even] at he
    linarith

lemma kernel_partition (x : ℝ) :
    ∑' i : ℤ, (2 / 3) * kernel (x - (i : ℝ) * (2 / 3)) = 1 := by
  let m : ℤ := ⌊x * (3 / 2) + 1 / 2⌋
  let t : ℝ := x - (m : ℝ) * (2 / 3)
  have hl : (m : ℝ) ≤ x * (3 / 2) + 1 / 2 := Int.floor_le _
  have hu : x * (3 / 2) + 1 / 2 < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have ht : |t| ≤ 1 / 3 := by
    apply abs_le.mpr
    dsimp [t]
    constructor <;> linarith
  let s : Finset ℤ := {m - 1, m, m + 1}
  rw [tsum_eq_sum (s := s)]
  · have h₁ : m - 1 ∉ ({m, m + 1} : Finset ℤ) := by simp; omega
    have h₂ : m ∉ ({m + 1} : Finset ℤ) := by simp
    simp only [s, Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton]
    rw [show x - ((m - 1 : ℤ) : ℝ) * (2 / 3) = t + 2 / 3 by
       push_cast; dsimp [t]; ring,
      show x - ((m + 1 : ℤ) : ℝ) * (2 / 3) = t - 2 / 3 by
       push_cast; dsimp [t]; ring]
    change (2 / 3) * kernel (t + 2 / 3) + ((2 / 3) * kernel t +
      (2 / 3) * kernel (t - 2 / 3)) = 1
    linarith [three_local t ht]
  · intro i hi
    have hd : i ≠ m - 1 ∧ i ≠ m ∧ i ≠ m + 1 := by simpa [s, not_or] using hi
    have hx : 1 ≤ |x - (i : ℝ) * (2 / 3)| := by
      have hv := abs_le.mp ht
      dsimp [t] at hv
      rcases (show i ≤ m - 2 ∨ m + 2 ≤ i by omega) with hi' | hi'
      · have hir : (i : ℝ) ≤ (m : ℝ) - 2 := by exact_mod_cast hi'
        exact le_trans (by linarith [hv.1]) (le_abs_self _)
      · have hir : (m : ℝ) + 2 ≤ (i : ℝ) := by exact_mod_cast hi'
        exact le_trans (by linarith [hv.2]) (neg_le_abs _)
    rw [kernel_zero _ hx, mul_zero]

/-- Full negative answer to the equivalence in Mesiar–Stupňanová Problem 7.1.
The translation is zero, bandwidth is one, and shift is two thirds. -/
theorem problem_seven_one :
    ∃ (K : ℝ → ℝ) (h r : ℝ), Continuous K ∧
      (∀ x, K x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ x, K (-x) = K x) ∧
      AntitoneOn K (Set.Ici 0) ∧ K 0 = 1 ∧
      (∀ x, 0 < K x ↔ x ∈ Set.Ioo (-1 : ℝ) 1) ∧
      (∀ y ∈ Set.Icc (0 : ℝ) (1 / 2), (∫ x in (1 / 2 - y)..(1 / 2 + y), K x) = y) ∧
      0 < h ∧ 0 < r ∧ r / h ≤ 1 ∧
      (∀ x, ∑' i : ℤ, (r / h) * K ((x - (i : ℝ) * r) / h) = 1) ∧
      (∀ n : ℕ, h / r ≠ (n : ℝ)) := by
  refine ⟨kernel, 1, 2 / 3, kernel_cont, kernel_range, kernel_even, kernel_antitone,
    ?_, ?_, ?_, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · norm_num [kernel]
  · intro x
    rw [kernel_support, abs_lt]
    rfl
  · exact fun y hy => kernel_symmetry y hy.1 hy.2
  · simpa using kernel_partition
  · intro n h
    have hn : (n : ℝ) = 3 / 2 := by norm_num at h; linarith
    have hn0 : (1 : ℝ) < (n : ℝ) := by linarith
    have hn1 : (n : ℝ) < 2 := by linarith
    norm_cast at hn0 hn1
    omega

end FuzzyPartition

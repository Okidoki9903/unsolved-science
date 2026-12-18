import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic

open scoped BigOperators ComplexConjugate Topology
open Finset Filter

noncomputable section
namespace NorlundGrid

def center (n : ℕ) : ℝ := n / 2
def offset (n j : ℕ) : ℝ := (j : ℝ) - center n
def wt (n j : ℕ) : ℝ := (-1) ^ (n-j) * (n.choose j : ℝ)

def shape (n j : ℕ) (θ : ℝ) : ℂ :=
  ((offset n j / center n * Real.cos θ : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I

def source (n p : ℕ) (t : ℝ) : ℂ :=
  ∑ j ∈ range (n+1), (wt n j : ℂ) * ((offset n j : ℂ) + (t : ℂ) * Complex.I) ^ (p+n)

def rotated (n p : ℕ) (θ : ℝ) : ℂ :=
  (-Complex.I)^p *
  ∑ j ∈ range (n+1), (wt n j : ℂ) * (shape n j θ) ^ (p+n)

theorem scaled_source (n p : ℕ) (hn : 0 < n) (θ : ℝ) (hc : Real.cos θ ≠ 0) :
    rotated n p θ = (-Complex.I)^p *
      ((Real.cos θ / center n : ℝ) : ℂ)^(p+n) * source n p (center n * Real.tan θ) := by
  have hcn : center n ≠ 0 := by unfold center; positivity
  have h (j : ℕ) : (((Real.cos θ / center n : ℝ) : ℂ) *
      ((offset n j : ℂ) + ((center n * Real.tan θ : ℝ) : ℂ) * Complex.I)) = shape n j θ := by
    unfold shape
    have h₁ : Real.cos θ / center n * offset n j = offset n j / center n * Real.cos θ := by ring
    have h₂ : Real.cos θ / center n * (center n * Real.tan θ) = Real.sin θ := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
    push_cast
    rw [mul_add, ← mul_assoc]
    norm_cast at h₁ h₂ ⊢
    grind
  simp only [rotated, source, ← h, mul_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring

theorem shape_normSq (n j : ℕ) (θ : ℝ) :
    ‖shape n j θ‖ ^ 2 =
      (offset n j / center n)^2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [shape, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one,
    mul_zero, add_zero, zero_add, sub_zero, pow_two]
  ring

theorem interior_normSq_bound {n j : ℕ} (hn : 2 ≤ n) (hj : 0 < j) (hjn : j < n) (θ : ℝ) :
    ‖shape n j θ‖ ^ 2 ≤ 1 - (n-1 : ℝ) / (center n)^2 * Real.cos θ ^ 2 := by
  have hc : 0 < center n := by unfold center; positivity
  have hnR : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hjR : 1 ≤ (j : ℝ) := by exact_mod_cast hj
  have hjnR : (j : ℝ)+1 ≤ n := by exact_mod_cast (show j+1 ≤ n by omega)
  have hL : -(center n - 1) ≤ offset n j := by unfold offset center; linarith
  have hU : offset n j ≤ center n - 1 := by unfold offset center; linarith
  have hsq : (offset n j)^2 ≤ (center n - 1)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) (by linarith : 0 ≤ center n - 1 + offset n j)]
  rw [shape_normSq, div_pow]
  have hm := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hsq (sq_nonneg (center n))) (sq_nonneg (Real.cos θ))
  have hT : (center n - 1)^2 / center n^2 =
      1 - (n-1 : ℝ) / center n^2 := by
    field_simp
    unfold center
    ring
  rw [hT] at hm
  nlinarith [Real.sin_sq_add_cos_sq θ]

def phase (n p : ℕ) (θ : ℝ) : ℝ := (p+n : ℕ) * θ - p * Real.pi / 2

def residue (n p : ℕ) (θ : ℝ) : ℂ :=
  ∑ j ∈ (range n).erase 0, (-Complex.I)^p * (wt n j : ℂ) * (shape n j θ) ^ (p+n)

private theorem shape_right {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    shape n n θ = Complex.exp ((θ : ℂ) * Complex.I) := by
  unfold shape offset center
  have h : ((n : ℝ)-n/2)/(n/2)=1 := by field_simp; ring
  rw [h, one_mul]
  exact (Complex.exp_ofReal_mul_I θ).symm

private theorem shape_left {n : ℕ} (hn : 0 < n) (θ : ℝ) :
    shape n 0 θ = -Complex.exp ((-(θ : ℂ)) * Complex.I) := by
  unfold shape offset center
  have h : ((0 : ℝ)-n/2)/(n/2)=-1 := by field_simp; ring
  simp only [Nat.cast_zero, h, neg_one_mul, Complex.ofReal_neg]
  have H := (Complex.exp_ofReal_mul_I (-θ))
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, Complex.ofReal_neg] at H
  rw [H]
  ring

private theorem endpoint_positive (n p : ℕ) (θ : ℝ) :
    (-Complex.I)^p * Complex.exp ((θ : ℂ)*Complex.I)^(p+n) =
      Complex.exp ((phase n p θ : ℂ) * Complex.I) := by
  rw [← Complex.exp_neg_pi_div_two_mul_I, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_add]
  congr 1
  push_cast [phase]
  ring

private theorem endpoint_negative (n p : ℕ) (θ : ℝ) :
    (-Complex.I)^p * (-1 : ℂ)^n * (-Complex.exp ((-(θ : ℂ))*Complex.I))^(p+n) =
      Complex.exp ((-(phase n p θ : ℂ)) * Complex.I) := by
  have hsign : (-1 : ℂ)^n * (-1 : ℂ)^(p+n) = (-1 : ℂ)^p := by
    rw [pow_add, ← mul_assoc, mul_comm ((-1 : ℂ)^n) ((-1 : ℂ)^p), mul_assoc, ← mul_pow]
    norm_num
  rw [← neg_one_mul (Complex.exp _), mul_pow]
  calc
    _ = (-Complex.I)^p * ((-1 : ℂ)^n * (-1 : ℂ)^(p+n)) *
        (Complex.exp ((-(θ : ℂ))*Complex.I))^(p+n) := by ring
    _ = Complex.I^p * (Complex.exp ((-(θ : ℂ))*Complex.I))^(p+n) := by
      rw [hsign, ← mul_pow]
      ring
    _ = _ := by
      nth_rw 1 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1
      push_cast [phase]
      ring

theorem exact_endpoint_remainder {n : ℕ} (hn : 0 < n) (p : ℕ) (θ : ℝ) :
    rotated n p θ = (2 * Real.cos (phase n p θ) : ℝ) + residue n p θ := by
  have hzero : 0 ∈ range n := mem_range.mpr hn
  unfold rotated residue
  rw [Finset.sum_range_succ, ← Finset.sum_erase_add _ _ hzero]
  have hw₀ : (wt n 0 : ℂ) = (-1 : ℂ)^n := by simp [wt]
  have hw₁ : (wt n n : ℂ) = 1 := by simp [wt]
  rw [hw₀, hw₁, shape_left hn, shape_right hn]
  simp only [mul_add, mul_sum, mul_assoc, one_mul]
  rw [← mul_assoc ((-Complex.I)^p) ((-1 : ℂ)^n), endpoint_negative, endpoint_positive]
  simp only [← mul_assoc, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Complex.ofReal_cos]
  rw [Complex.cos, neg_mul]
  ring


private theorem offset_reflect {n j : ℕ} (hj : j ≤ n) :
    offset n (n-j) = -offset n j := by
  unfold offset center
  rw [Nat.cast_sub hj]
  ring

private theorem shape_reflect {n j : ℕ} (hj : j ≤ n) (θ : ℝ) :
    (starRingEnd ℂ) (shape n j θ) = -shape n (n-j) θ := by
  simp only [shape, offset_reflect hj, neg_div, neg_mul, Complex.ofReal_neg, map_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private theorem wt_reflect {n j : ℕ} (hj : j ≤ n) :
    wt n j = (-1 : ℝ)^n * wt n (n-j) := by
  unfold wt
  rw [← Nat.choose_symm hj, Nat.sub_sub_self hj]
  have hp : (-1 : ℝ)^n * (-1 : ℝ)^j = (-1 : ℝ)^(n-j) := by
    conv_lhs => rw [← Nat.sub_add_cancel hj]
    rw [pow_add, mul_assoc, ← mul_pow]
    norm_num
  rw [← mul_assoc, hp]

private theorem rotated_conj (n p : ℕ) (θ : ℝ) :
    (starRingEnd ℂ) (rotated n p θ) = rotated n p θ := by
  unfold rotated
  simp only [map_mul, map_pow, map_neg, Complex.conj_I, neg_neg, map_sum, Complex.conj_ofReal]
  have hsign : Complex.I^p * (-1 : ℂ)^n * (-1 : ℂ)^(p+n) = (-Complex.I)^p := by
    have hh : (-1 : ℂ)^n * (-1 : ℂ)^(p+n) = (-1 : ℂ)^p := by
      rw [pow_add, ← mul_assoc, mul_comm ((-1 : ℂ)^n) ((-1 : ℂ)^p), mul_assoc, ← mul_pow]
      norm_num
    rw [mul_assoc, hh, ← mul_pow]
    ring
  simp only [mul_sum]
  rw [← Finset.sum_range_reflect (fun j => (-Complex.I)^p * ((wt n j : ℂ) * (shape n j θ)^(p+n))) (n+1)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (mem_range.1 hj)
  simp only [← mul_assoc, Nat.succ_sub_one]
  rw [shape_reflect hjn, wt_reflect hjn, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_one, ← neg_one_mul (shape n (n-j) θ), mul_pow]
  linear_combination ((wt n (n-j) : ℂ) * (shape n (n-j) θ)^(p+n)) * hsign

theorem real_rotated (n p : ℕ) (θ : ℝ) :
    (rotated n p θ).im = 0 := by
  have H := congrArg Complex.im (rotated_conj n p θ)
  simp only [Complex.conj_im] at H
  linarith

private theorem interior_weight_sum {n : ℕ} (hn : 0 < n) :
    (∑ j ∈ (range n).erase 0, (n.choose j : ℝ)) = 2^n-2 := by
  have h := Nat.sum_range_choose n
  have h' : (∑ j ∈ range (n+1), (n.choose j : ℝ)) = 2^n := by exact_mod_cast h
  rw [Finset.sum_range_succ, ← Finset.sum_erase_add _ _ (mem_range.mpr hn)] at h'
  simp only [Nat.choose_self, Nat.choose_zero_right, Nat.cast_one] at h'
  linarith

theorem remainder_bound {n : ℕ} (hn : 0 < n) (p : ℕ) (θ q : ℝ) (_hq : 0 ≤ q)
    (h : ∀ j, 0 < j → j < n → ‖shape n j θ‖ ≤ q) :
    ‖residue n p θ‖ ≤ (2^n - 2) * q^(p+n) := by
  unfold residue
  refine (norm_sum_le _ _).trans ?_
  rw [← interior_weight_sum hn, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hed := mem_erase.mp hj
  have hj₀ : 0 < j := Nat.pos_of_ne_zero hed.1
  have hjn : j < n := mem_range.1 hed.2
  have hwt : ‖(wt n j : ℂ)‖ = (n.choose j : ℝ) := by
    unfold wt
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity)]
  simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul, hwt]
  gcongr
  exact h j hj₀ hjn

def sample (n p : ℕ) (j : ℤ) : ℝ := ((j : ℝ)*Real.pi + (p : ℝ)*Real.pi/2) / (p+n : ℕ)

theorem sample_phase {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ) :
    phase n p (sample n p j) = j * Real.pi := by
  unfold phase sample
  have hm : (0 : ℝ) < (p+n : ℕ) := by exact_mod_cast (by omega : 0 < p+n)
  field_simp
  ring

theorem sample_mono {n : ℕ} (hn : 0 < n) (p : ℕ) : StrictMono (sample n p) := by
  intro j l hjl
  have hm : (0 : ℝ) < (p+n : ℕ) := by exact_mod_cast (by omega : 0 < p+n)
  unfold sample
  apply (div_lt_div_iff_of_pos_right hm).2
  linarith [mul_lt_mul_of_pos_right (show (j : ℝ) < (l : ℝ) by exact_mod_cast hjl) Real.pi_pos]

private theorem rotated_continuous (n p : ℕ) : Continuous (rotated n p) := by
  unfold rotated shape
  fun_prop

/-- Every full, consecutive phase cell with uniformly small remainder contains an actual
zero of the centered finite difference. This constitutes the disjoint-cell count in the
bulk of the zero distribution. -/
theorem root_in_phase_cell {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ)
    (ha : -(Real.pi/2) < sample n p j) (hb : sample n p (j+1) < Real.pi/2)
    (h1 : ‖residue n p (sample n p j)‖ < 1)
    (h2 : ‖residue n p (sample n p (j+1))‖ < 1) :
    ∃ θ ∈ Set.Ioo (sample n p j) (sample n p (j+1)),
      source n p (center n * Real.tan θ) = 0 := by
  let a := sample n p j
  let b := sample n p (j+1)
  let f := fun x => (rotated n p x).re
  have hab : a < b := sample_mono hn p (by omega)
  have hca : Real.cos (phase n p a) = Real.cos ((j : ℝ)*Real.pi) := by rw [sample_phase hn]
  have hcb : Real.cos (phase n p b) = -Real.cos ((j : ℝ)*Real.pi) := by
    rw [sample_phase hn]
    push_cast
    rw [add_mul, one_mul, Real.cos_add_pi]
  have hcabs : |Real.cos ((j : ℝ)*Real.pi)| = 1 := Real.abs_cos_int_mul_pi j
  have hex (θ : ℝ) : f θ = 2 * Real.cos (phase n p θ) + (residue n p θ).re := by
    unfold f
    rw [exact_endpoint_remainder hn]
    simp only [Complex.add_re, Complex.ofReal_re]
  have haB : |(residue n p a).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h1
  have hbB : |(residue n p b).re| < 1 := (Complex.abs_re_le_norm _).trans_lt h2
  have hsign : f a < 0 ∧ 0 < f b ∨ f b < 0 ∧ 0 < f a := by
    rw [hex a, hex b, hca, hcb]
    rcases (abs_eq (show (0 : ℝ) ≤ 1 by norm_num)).mp hcabs with h | h
    · right
      constructor <;> linarith [(abs_lt.mp haB).1, (abs_lt.mp hbB).2]
    · left
      constructor <;> linarith [(abs_lt.mp haB).2, (abs_lt.mp hbB).1]
  have hcont : Continuous f := Complex.continuous_re.comp (rotated_continuous n p)
  obtain ⟨θ, hθ, hf⟩ : ∃ θ ∈ Set.Icc a b, f θ = 0 := by
    rcases hsign with H | H
    · exact (intermediate_value_Icc hab.le hcont.continuousOn) ⟨H.1.le,H.2.le⟩
    · exact (intermediate_value_Icc' hab.le hcont.continuousOn) ⟨H.1.le,H.2.le⟩
  have hθ' : θ ∈ Set.Ioo a b := by
    refine ⟨lt_of_le_of_ne hθ.1 ?_, lt_of_le_of_ne hθ.2 ?_⟩
    · intro h
      rw [← h] at hf
      rcases hsign with H | H <;> linarith
    · intro h
      rw [h] at hf
      rcases hsign with H | H <;> linarith
  refine ⟨θ,hθ',?_⟩
  have hr : rotated n p θ = 0 := Complex.ext (by simpa [f] using hf)
    (by simpa using real_rotated n p θ)
  have hc : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨ha.trans hθ'.1,hθ'.2.trans hb⟩).ne'
  rw [scaled_source n p hn θ hc] at hr
  refine (mul_eq_zero.mp hr).resolve_left ?_
  have hcn : center n ≠ 0 := by unfold center; positivity
  exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero))
    (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (div_ne_zero hc hcn)))

theorem interior_dominance {n : ℕ} (hn : 0 < n) {a b : ℝ}
    (ha : -(Real.pi/2) < a) (hb : b < Real.pi/2) (hab : a ≤ b) :
    ∀ᶠ p : ℕ in atTop, ∀ θ ∈ Set.Icc a b, ‖residue n p θ‖ < 1 := by
  by_cases h : n = 1
  · subst n
    exact Eventually.of_forall fun p θ _ => by simp [residue]
  have hn₂ : 2 ≤ n := by omega
  let d := max |a| |b|
  have hd0 : 0 ≤ d := le_max_left _ _ |>.trans' (abs_nonneg a)
  have hd1 : d < Real.pi/2 := by
    dsimp [d]
    rw [max_lt_iff, abs_lt, abs_lt]
    exact ⟨⟨ha,hab.trans_lt hb⟩,⟨ha.trans_le hab,hb⟩⟩
  have hcos0 : 0 < Real.cos d := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.pi_pos],hd1⟩
  let γ : ℝ := (n-1 : ℝ) / center n^2
  have hγ0 : 0 < γ := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn₂
    dsimp [γ]
    exact div_pos (by linarith) (sq_pos_of_pos (by unfold center; positivity))
  let B := 1 - γ*Real.cos d^2
  have hBlt : B < 1 := sub_lt_self _ (mul_pos hγ0 (sq_pos_of_pos hcos0))
  have hθB (θ : ℝ) (hθ : θ ∈ Set.Icc a b) :
      ∀ j, 0 < j → j < n → ‖shape n j θ‖^2 ≤ B := by
    intro j hj hjn
    have hθd : |θ| ≤ d := by
      rw [abs_le]
      exact ⟨(neg_le_neg (le_max_left |a| |b|)).trans ((neg_abs_le a).trans hθ.1),
        hθ.2.trans ((le_abs_self b).trans (le_max_right |a| |b|))⟩
    have hcos := Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg θ, by linarith⟩
      ⟨hd0,by linarith [Real.pi_pos]⟩ hθd
    rw [Real.cos_abs] at hcos
    exact (interior_normSq_bound hn₂ hj hjn θ).trans
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hcos0.le hcos 2) hγ0.le) 1)
  have hB0 : 0 ≤ B := (sq_nonneg _).trans (hθB a ⟨le_rfl,hab⟩ 1 (by omega) (by omega))
  let q := Real.sqrt B
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    dsimp [q]
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt hB0 hBlt
  have hqθ (θ : ℝ) (hθ : θ ∈ Set.Icc a b) (j : ℕ) (hj : 0 < j) (hj' : j < n) :
      ‖shape n j θ‖ ≤ q := by
    apply le_of_sq_le_sq _ hq0
    rw [Real.sq_sqrt hB0]
    exact hθB θ hθ j hj hj'
  have hlim : Tendsto (fun p : ℕ => (2^n-2 : ℝ)*q^(p+n)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).comp (tendsto_add_atTop_nat n))
  filter_upwards [hlim.eventually_lt_const (show (0 : ℝ) < 1 by norm_num)] with p hp θ hθ
  exact (remainder_bound hn p θ q hq0 (hqθ θ hθ)).trans_lt hp

private theorem scaled_sample_lt {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ) (a : ℝ) :
    a < sample n p j ↔ phase n p a / Real.pi < j := by
  have hm : (0 : ℝ) < (p+n : ℕ) := by exact_mod_cast (by omega : 0 < p+n)
  unfold phase sample
  rw [lt_div_iff₀ hm, div_lt_iff₀ Real.pi_pos]
  constructor <;> intro h <;> nlinarith

private theorem sample_lt_scaled {n : ℕ} (hn : 0 < n) (p : ℕ) (j : ℤ) (b : ℝ) :
    sample n p j < b ↔ (j : ℝ) < phase n p b / Real.pi := by
  have hm : (0 : ℝ) < (p+n : ℕ) := by exact_mod_cast (by omega : 0 < p+n)
  unfold phase sample
  rw [div_lt_iff₀ hm, lt_div_iff₀ Real.pi_pos]
  constructor <;> intro h <;> nlinarith

/-- The exact bulk count from the alternating signs. The supplied finite set is the set of
real zeros of the source polynomial, so it can be instantiated using the published line theorem. -/
theorem finite_interval_count {n : ℕ} (hn : 0 < n) (p : ℕ) (roots : Finset ℝ)
    (hroots : ∀ t, source n p t = 0 → t ∈ roots)
    {a b : ℝ} (ha : -(Real.pi/2) < a) (hb : b < Real.pi/2) (hab : a < b)
    (hr : ∀ θ ∈ Set.Icc a b, ‖residue n p θ‖ < 1) :
    (p+n : ℕ) * (b-a) / Real.pi - 2 ≤
      ((roots.filter (fun t => center n*Real.tan a < t ∧ t < center n * Real.tan b)).card : ℝ) := by
  let x := phase n p a / Real.pi
  let y := phase n p b / Real.pi
  let lo : ℤ := Int.floor x + 1
  let hi : ℤ := Int.ceil y - 2
  let grid := Finset.Icc lo hi
  have hgrid (j : ℤ) (hj : j ∈ grid) : a < sample n p j ∧ sample n p (j+1) < b := by
    have hj' := Finset.mem_Icc.1 hj
    have hl : (lo : ℝ) ≤ j := by exact_mod_cast hj'.1
    have hh : (j : ℝ) ≤ hi := by exact_mod_cast hj'.2
    constructor
    · rw [scaled_sample_lt hn]
      have H := Int.lt_floor_add_one x
      push_cast [lo] at hl
      exact H.trans_le hl
    · rw [sample_lt_scaled hn]
      have H := Int.ceil_lt_add_one y
      push_cast [hi] at hh
      push_cast
      linarith
  have H (j : ℤ) (hj : j ∈ grid) : ∃ θ ∈ Set.Ioo (sample n p j) (sample n p (j+1)),
      source n p (center n * Real.tan θ) = 0 := by
    obtain ⟨h₁,h₂⟩ := hgrid j hj
    have hij : sample n p j < sample n p (j+1) := sample_mono hn p (by omega)
    exact root_in_phase_cell hn p j (ha.trans h₁) (h₂.trans hb)
      (hr _ ⟨h₁.le,(hij.trans h₂).le⟩) (hr _ ⟨(h₁.trans hij).le,h₂.le⟩)
  choose θ hθ hθroot using H
  let f := fun j => if h : j ∈ grid then center n * Real.tan (θ j h) else 0
  have hc : 0 < center n := by unfold center; positivity
  have hmem (j : ℤ) (hj : j ∈ grid) : θ j hj ∈ Set.Ioo a b :=
    ⟨(hgrid j hj).1.trans (hθ j hj).1, (hθ j hj).2.trans (hgrid j hj).2⟩
  have hany {t : ℝ} (ht : t ∈ Set.Icc a b) :
      t ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hm : ∀ j ∈ grid, f j ∈ roots.filter
      (fun t => center n*Real.tan a < t ∧ t < center n*Real.tan b) := by
    intro j hj
    simp only [f, dite_eq_left hj, Finset.mem_filter]
    have ht := hmem j hj
    refine ⟨hroots _ (hθroot j hj), ?_, ?_⟩
    · exact mul_lt_mul_of_pos_left (Real.strictMonoOn_tan (hany ⟨le_rfl,hab.le⟩)
        (hany ⟨ht.1.le,ht.2.le⟩) ht.1) hc
    · exact mul_lt_mul_of_pos_left (Real.strictMonoOn_tan (hany ⟨ht.1.le,ht.2.le⟩)
        (hany ⟨hab.le,le_rfl⟩) ht.2) hc
  have hstrict : StrictMonoOn f (grid : Set ℤ) := by
    intro j hj k hk hjk
    have hj' : j ∈ grid := hj
    have hk' : k ∈ grid := hk
    simp only [f, dite_eq_left hj', dite_eq_left hk']
    have hθjk : θ j hj' < θ k hk' :=
      (hθ j hj').2.trans_le ((sample_mono hn p).monotone (by omega)) |>.trans (hθ k hk').1
    apply mul_lt_mul_of_pos_left _ hc
    exact Real.strictMonoOn_tan
      (hany ⟨(hmem _ hj').1.le,(hmem _ hj').2.le⟩)
      (hany ⟨(hmem _ hk').1.le,(hmem _ hk').2.le⟩) hθjk
  have hcards := Finset.card_le_card_of_injOn f hm hstrict.injOn
  have hLo : (Int.floor x : ℝ) ≤ x := Int.floor_le _
  have hHi : y ≤ (Int.ceil y : ℝ) := Int.le_ceil _
  have hg : y-x-2 ≤ (grid.card : ℝ) := by
    unfold grid
    rw [Int.card_Icc]
    have hnat : hi+1-lo ≤ (Int.toNat (hi+1-lo) : ℤ) := by omega
    have hreal := show (↑(hi+1-lo) : ℝ) ≤ ((hi+1-lo).toNat : ℝ) by exact_mod_cast hnat
    push_cast [hi,lo] at hreal
    linarith
  have hxy : y-x = (p+n : ℕ)*(b-a)/Real.pi := by dsimp [x,y,phase]; ring
  rw [hxy] at hg
  exact hg.trans (by exact_mod_cast hcards)


/-- Pointwise convergence of the empirical CDF to the Cauchy distribution, using the
published facts that all p source roots lie on the designated line and are simple.
The hypotheses state the corresponding finite real root list and its exact count. -/
theorem angular_cauchy_cdf {n : ℕ} (hn : 0 < n) (roots : ℕ → Finset ℝ)
    (hroot : ∀ p t, source n p t = 0 → t ∈ roots p)
    (hcard : ∀ p, (roots p).card = p) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2)) :
    Tendsto (fun p : ℕ => (((roots p).filter (fun t => t ≤ center n * Real.tan θ)).card : ℝ) / p)
      atTop (𝓝 (1/2 + θ / Real.pi)) := by
  let t₀ := center n*Real.tan θ
  let count (p : ℕ) := ((roots p).filter (fun t => t ≤ t₀)).card
  let cdf (p : ℕ) := (count p : ℝ) / p
  change Tendsto cdf atTop (𝓝 (1/2+θ/Real.pi))
  have hinv : Tendsto (fun p : ℕ => (2 : ℝ)/p) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hpos : ∀ᶠ p : ℕ in atTop, 0 < p := eventually_gt_atTop 0
  have hπ := Real.pi_pos
  rw [tendsto_order]
  constructor
  · intro l hl
    have h : -(Real.pi/2) < θ - l*Real.pi := by
      have H := (lt_div_iff₀ hπ).mp (show l-1/2 < θ/Real.pi by linarith)
      nlinarith
    obtain ⟨a,ha,ha'⟩ := exists_between (lt_min hθ.1 h)
    have haθ : a < θ := ha'.trans_le (min_le_left _ _)
    have haL : l < (θ-a)/Real.pi := (lt_div_iff₀ hπ).mpr (by linarith [ha'.trans_le (min_le_right _ _)])
    have hlim : Tendsto (fun p : ℕ => (θ-a)/Real.pi - 2/p) atTop (𝓝 ((θ-a)/Real.pi)) := by
      simpa using tendsto_const_nhds.sub hinv
    filter_upwards [hlim.eventually_const_lt haL, hpos,
      interior_dominance hn ha hθ.2 haθ.le] with p hp hpp hd
    have h₁ := finite_interval_count hn p (roots p) (hroot p) ha hθ.2 haθ hd
    have h₂ : ((roots p).filter (fun t => center n * Real.tan a < t ∧ t < t₀)).card ≤ count p := by
      apply Finset.card_le_card
      intro t ht
      have H := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨H.1,H.2.2.le⟩
    have hin : (p : ℝ)*((θ-a)/Real.pi)-2 ≤ count p := by
      have h' : (p : ℝ)*((θ-a)/Real.pi) ≤ (p+n : ℕ)*((θ-a)/Real.pi) := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg (sub_nonneg.mpr haθ.le) hπ.le)
        exact_mod_cast (show p ≤ p+n by omega)
      have h₂' := show (((roots p).filter (fun t => center n * Real.tan a < t ∧ t < t₀)).card : ℝ)
          ≤ count p by exact_mod_cast h₂
      change (p+n : ℕ)*(θ-a)/Real.pi-2 ≤
        (((roots p).filter (fun t => center n * Real.tan a < t ∧ t < t₀)).card : ℝ) at h₁
      simp only [mul_div_assoc] at h₁
      exact (sub_le_sub_right h' 2).trans (h₁.trans h₂')
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp
    have hdiv : (θ-a)/Real.pi - 2/p ≤ cdf p := by
      apply (le_div_iff₀ hpR).2
      convert hin using 1
      field_simp
    exact hp.trans_le hdiv
  · intro u hu
    have h : θ+(1-u)*Real.pi < Real.pi/2 := by
      have H := (div_lt_iff₀ hπ).mp (show θ/Real.pi < u-1/2 by linarith)
      nlinarith
    obtain ⟨b,hb',hb⟩ := exists_between (max_lt hθ.2 h)
    have hθb : θ < b := (le_max_left _ _).trans_lt hb'
    have hbU : 1-(b-θ)/Real.pi < u := by
      have H := (lt_div_iff₀ hπ).2 (show (1-u)*Real.pi < b-θ by
        linarith [(le_max_right θ (θ+(1-u)*Real.pi)).trans_lt hb'])
      linarith
    have hlim : Tendsto (fun p : ℕ => 1-(b-θ)/Real.pi+2/p) atTop
        (𝓝 (1-(b-θ)/Real.pi)) := by
      simpa using tendsto_const_nhds.add hinv
    filter_upwards [hlim.eventually_lt_const hbU, hpos,
      interior_dominance hn hθ.1 hb hθb.le] with p hp hpp hd
    have h₁ := finite_interval_count hn p (roots p) (hroot p) hθ.1 hb hθb hd
    have hsplit : ((roots p).filter (fun t => t₀ < t)).card + count p = p := by
      have H := Finset.card_filter_add_card_filter_not
        (s := roots p) (p := fun t => t₀ < t)
      simpa only [not_lt, hcard, count] using H
    have h₂ : ((roots p).filter (fun t => t₀ < t ∧ t < center n * Real.tan b)).card ≤
        ((roots p).filter (fun t => t₀ < t)).card := by
      apply Finset.card_le_card
      intro t ht
      have H := Finset.mem_filter.mp ht
      exact Finset.mem_filter.mpr ⟨H.1,H.2.1⟩
    have h' : (p : ℝ)*((b-θ)/Real.pi) ≤ (p+n : ℕ)*((b-θ)/Real.pi) := by
      apply mul_le_mul_of_nonneg_right _ (div_nonneg (sub_nonneg.mpr hθb.le) hπ.le)
      exact_mod_cast (show p ≤ p+n by omega)
    have h₂' := show (((roots p).filter (fun t => t₀ < t ∧ t < center n * Real.tan b)).card : ℝ)
         ≤ ((roots p).filter (fun t => t₀ < t)).card by exact_mod_cast h₂
    have hs' : (((roots p).filter (fun t => t₀ < t)).card : ℝ) + (count p : ℝ) = p := by
      exact_mod_cast hsplit
    change (p+n : ℕ)*(b-θ)/Real.pi-2 ≤
      (((roots p).filter (fun t => t₀ < t ∧ t < center n * Real.tan b)).card : ℝ) at h₁
    simp only [mul_div_assoc] at h₁
    have hBound := (sub_le_sub_right h' 2).trans (h₁.trans h₂')
    have hNum : (count p : ℝ) ≤ p - p*((b-θ)/Real.pi) + 2 := by linarith only [hBound, hs']
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpp
    have hdiv : cdf p ≤ 1-(b-θ)/Real.pi+2/p := by
      apply (div_le_iff₀ hpR).2
      convert hNum using 1
      field_simp
    exact hdiv.trans_lt hp

/-- Cauchy CDF convergence for every real cutoff in the original vertical coordinate. -/
theorem norlund_cauchy_cdf {n : ℕ} (hn : 0 < n) (roots : ℕ → Finset ℝ)
    (hroot : ∀ p t, source n p t = 0 → t ∈ roots p) (hcard : ∀ p, (roots p).card = p) (t : ℝ) :
    Tendsto (fun p : ℕ => (((roots p).filter (fun τ => τ ≤ t)).card : ℝ) / p)
      atTop (𝓝 (1/2 + Real.arctan (t / center n) / Real.pi)) := by
  have hcen : center n ≠ 0 := by unfold center; positivity
  let θ := Real.arctan (t/center n)
  have hθ : θ ∈ Set.Ioo (-(Real.pi/2)) (Real.pi/2) :=
    ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have H := angular_cauchy_cdf hn roots hroot hcard hθ
  have ht : center n*Real.tan θ = t := by
    simp [θ, Real.tan_arctan, hcen, mul_div_cancel₀]
  simpa only [ht] using H


open Polynomial

/-- The source's centered finite difference after rotating its designated vertical line
to the real axis and multiplying by the nonzero factorial. -/
def sourcePolynomial (n p : ℕ) : Polynomial ℂ :=
  ∑ j ∈ range (n+1), C (wt n j : ℂ) *
    (C (offset n j : ℂ) + X * C Complex.I) ^ (p+n)

theorem sourcePolynomial_eval (n p : ℕ) (t : ℝ) :
    (sourcePolynomial n p).eval (t : ℂ) = source n p t := by
  simp only [sourcePolynomial, source, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]

/-- Canonical finite set derived from the complex zero multiset. The KTV theorem guarantees
that every complex root of the rotated polynomial is real and has multiplicity one. -/
def sourceRoots (n p : ℕ) : Finset ℝ :=
  ((sourcePolynomial n p).roots.map Complex.re).toFinset

theorem sourceRoots_complete {n p : ℕ} (h : sourcePolynomial n p ≠ 0) {t : ℝ}
    (ht : source n p t = 0) : t ∈ sourceRoots n p := by
  have H : (t : ℂ) ∈ (sourcePolynomial n p).roots := by
    rw [Polynomial.mem_roots h]
    exact (sourcePolynomial_eval n p t).trans ht
  apply Multiset.mem_toFinset.mpr
  exact Multiset.mem_map.mpr ⟨t,H,Complex.ofReal_re t⟩

theorem sourceRoots_card (n p : ℕ) (hdeg : (sourcePolynomial n p).natDegree = p)
    (hsimple : (sourcePolynomial n p).roots.Nodup)
    (hreal : ∀ z ∈ (sourcePolynomial n p).roots, (z : ℂ).im = 0) :
    (sourceRoots n p).card = p := by
  unfold sourceRoots
  have H := hsimple.map_on (f := Complex.re) (fun z hz w hw he =>
    Complex.ext he ((hreal z hz).trans (hreal w hw).symm))
  rw [Multiset.toFinset_card_of_nodup H, Multiset.card_map, IsAlgClosed.card_roots_eq_natDegree, hdeg]

/-- The original source polynomial's zero distribution converges to the Cauchy distribution
at every real cutoff, conditional on the established finite-difference root-location
and simplicity theorem, which also gives the exact degree. -/
theorem source_zero_cauchy_law {n : ℕ} (hn : 0 < n)
    (hnonzero : ∀ p, sourcePolynomial n p ≠ 0)
    (hdeg : ∀ p, (sourcePolynomial n p).natDegree = p)
    (hsimple : ∀ p, (sourcePolynomial n p).roots.Nodup)
    (hline : ∀ p z, z ∈ (sourcePolynomial n p).roots → (z : ℂ).im = 0) (t : ℝ) :
    Tendsto (fun p : ℕ => (((sourceRoots n p).filter (fun τ => τ ≤ t)).card : ℝ) / p)
      atTop (𝓝 (1/2 + Real.arctan (t / center n) / Real.pi)) :=
  norlund_cauchy_cdf hn (sourceRoots n)
    (fun p _ => sourceRoots_complete (hnonzero p))
    (fun p => sourceRoots_card n p (hdeg p) (hsimple p) (hline p)) t

end NorlundGrid

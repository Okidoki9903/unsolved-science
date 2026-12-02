import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic

open MeasureTheory FourierTransform Complex Filter
open scoped RealInnerProductSpace ENNReal Convolution BigOperators Topology

noncomputable section

namespace SpatialAbel

theorem damping_norm (z : ℂ) (r : ℝ) (hz : ‖z‖ ≤ 1) (h₀ : 0 ≤ r) (h₁ : r ≤ 1) :
    r * ‖1 - z‖ ≤ ‖1 - (r : ℂ) * z‖ := by
  have hre : z.re ≤ 1 := (Complex.re_le_norm z).trans hz
  have hprod : 0 ≤ 2 * r * (1-r) * (1-z.re) := by positivity
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, add_zero]
  nlinarith [sq_nonneg (1-r)]

/-- Uniform Abel multiplier bound, with the complementary binomial series
supplied in the contraction hypothesis. -/
theorem uniformly_damped_multiplier (z : ℂ) (r a : ℝ)
    (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hcontract : ‖1 - (1 - (r : ℂ) * z) ^ (a : ℂ)‖ ≤ r * ‖z‖) :
    ‖(1 - (r : ℂ) * z) ^ ((-a : ℝ) : ℂ) - 1‖ ≤ ‖z‖ * ‖1-z‖ ^ (-a) := by
  let w : ℂ := 1 - (r : ℂ) * z
  have h₀ : 0 < ‖1-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hd : r * ‖1-z‖ ≤ ‖w‖ := damping_norm z r hz hr.le hr₁
  have hw : w ≠ 0 := norm_pos_iff.mp ((mul_pos hr h₀).trans_le hd)
  have hprod : w ^ (a : ℂ) * w ^ ((-a : ℝ) : ℂ) = 1 := by
    rw [← Complex.cpow_add _ _ hw]
    simp
  have hfactor : w ^ ((-a : ℝ) : ℂ) - 1 =
      (1 - w ^ (a : ℂ)) * w ^ ((-a : ℝ) : ℂ) := by rw [sub_mul, one_mul, hprod]
  have hp : ‖w‖^(-a) ≤ (r * ‖1-z‖)^(-a) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hr h₀) hd (neg_nonpos.mpr ha₀)
  have hpow : r * r^(-a) = r^(1-a) := by
    rw [sub_eq_add_neg, Real.rpow_add hr, Real.rpow_one]
  have hc : r^(1-a) ≤ 1 :=
    Real.rpow_le_one hr.le hr₁ (sub_nonneg.mpr ha₁)
  change ‖w ^ ((-a : ℝ) : ℂ) - 1‖ ≤ _
  rw [hfactor, norm_mul, Complex.norm_cpow_real]
  calc
    ‖1 - w ^ (a : ℂ)‖ * ‖w‖^(-a) ≤ (r * ‖z‖) * ‖w‖^(-a) :=
      mul_le_mul_of_nonneg_right hcontract (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ (r * ‖z‖) * (r * ‖1-z‖)^(-a) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (r * r^(-a)) * (‖z‖ * ‖1-z‖^(-a)) := by
      rw [Real.mul_rpow hr.le h₀.le]
      ring
    _ ≤ ‖z‖ * ‖1-z‖^(-a) := by
      rw [hpow]
      exact mul_le_of_le_one_left (by positivity) hc

/-- The limit of the spatial nonnegative Abel energies equals its monotone integral.
Uniform Fourier domination gives the upper bound. Fatou gives the reverse lower bound
even without Fourier domination. -/
theorem abel_energy_bounds {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    (p : ℕ → X → ℝ≥0∞) (P : X → ℝ≥0∞)
    (q : ℕ → Y → ℝ≥0∞) (Q D : Y → ℝ≥0∞)
    (hp : ∀ n, AEMeasurable (p n) μ) (hq : ∀ n, AEMeasurable (q n) ν)
    (hmp : ∀ᵐ x ∂μ, Monotone fun n => p n x)
    (hlp : ∀ᵐ x ∂μ, Tendsto (fun n => p n x) atTop (𝓝 (P x)))
    (hlq : ∀ᵐ y ∂ν, Tendsto (fun n => q n y) atTop (𝓝 (Q y)))
    (hd : ∀ n, ∀ᵐ y ∂ν, q n y ≤ D y)
    (he : ∀ n, ∫⁻ x, p n x ∂μ = ∫⁻ y, q n y ∂ν) :
    (∫⁻ y, Q y ∂ν) ≤ (∫⁻ x, P x ∂μ) ∧ (∫⁻ x, P x ∂μ) ≤ ∫⁻ y, D y ∂ν := by
  have hp' := lintegral_tendsto_of_tendsto_of_monotone hp hmp hlp
  have hq' : Tendsto (fun n => ∫⁻ y, q n y ∂ν) atTop (𝓝 (∫⁻ x, P x ∂μ)) :=
    hp'.congr he
  constructor
  · have hFatou := lintegral_liminf_le' (u := atTop) hq
    rw [hq'.liminf_eq] at hFatou
    have heq : (fun y => liminf (fun n => q n y) atTop) =ᵐ[ν] Q :=
      hlq.mono fun y hy => hy.liminf_eq
    rwa [lintegral_congr_ae heq] at hFatou
  · exact le_of_tendsto hq' (Eventually.of_forall fun n => lintegral_mono_ae (hd n))


/-- The frequency majorant can be recovered, up to an explicit constant, from the
one-step characteristic function and the limiting fractional multiplier. -/
theorem multiplier_recovers_majorant (z : ℂ) (a : ℝ) (hz : ‖z‖ ≤ 1) (hne : z ≠ 1) :
    ‖z‖ * ‖1-z‖ ^ (-a) ≤ 2 * (‖z‖ + ‖(1-z) ^ ((-a : ℝ) : ℂ) - 1‖) := by
  let w : ℂ := 1-z
  have hw : w ≠ 0 := sub_ne_zero.mpr hne.symm
  have hpw : 0 < ‖w‖^a := Real.rpow_pos_of_pos (norm_pos_iff.mpr hw) _
  let m := ‖w ^ ((-a : ℝ) : ℂ) - 1‖
  change ‖z‖ * ‖w‖ ^ (-a) ≤ 2 * (‖z‖ + m)
  rw [Real.rpow_neg (norm_nonneg _)]
  by_cases h : ‖w‖^a ≤ 1/2
  · have hm : (‖w‖^a)⁻¹ ≤ m + 1 := by
      rw [← Real.rpow_neg (norm_nonneg _), ← Complex.norm_cpow_real]
      have htri := norm_add_le (w ^ ((-a : ℝ) : ℂ) - 1) 1
      simpa [m] using htri
    have h2 : (2 : ℝ) ≤ (‖w‖^a)⁻¹ := by rw [le_inv_comm₀ (by norm_num) hpw]; norm_num; exact h
    have h3 : (‖w‖^a)⁻¹ ≤ 2*m := by linarith
    calc
      ‖z‖ * (‖w‖^a)⁻¹ ≤ 1 * (‖w‖^a)⁻¹ :=
        mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr hpw.le)
      _ ≤ 2 * (‖z‖ + m) := by linarith [norm_nonneg z]
  · have h2 : (‖w‖^a)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ hpw (by norm_num)]
      push Not at h
      norm_num
      exact h.le
    calc
      ‖z‖ * (‖w‖^a)⁻¹ ≤ ‖z‖ * 2 := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
      _ ≤ 2 * (‖z‖ + m) := by linarith [norm_nonneg (w ^ ((-a : ℝ) : ℂ) - 1)]


variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def convolutionPowers (p : E → ℝ) : ℕ → E → ℝ
  | 0 => p
  | n+1 => convolutionPowers p n ⋆[ContinuousLinearMap.mul ℝ ℝ] p

theorem powers_integrable {p : E → ℝ} (hp : Integrable p) (n : ℕ) :
    Integrable (convolutionPowers p n) := by
  induction n with
  | zero => exact hp
  | succ n ih => exact ih.integrable_convolution _ hp

theorem powers_nonneg {p : E → ℝ} (hp : ∀ x, 0 ≤ p x) (n : ℕ) (x : E) :
    0 ≤ convolutionPowers p n x := by
  induction n generalizing x with
  | zero => exact hp x
  | succ n ih =>
    exact integral_nonneg fun y => mul_nonneg (ih y) (hp (x-y))

theorem powers_mass {p : E → ℝ} (hp : Integrable p) (hm : ∫ x, p x = 1) (n : ℕ) :
    ∫ x, convolutionPowers p n x = 1 := by
  induction n with
  | zero => exact hm
  | succ n ih =>
    rw [convolutionPowers, integral_convolution _ (powers_integrable hp n) hp, ih, hm]
    norm_num

theorem complex_convolution_coe (f g : E → ℝ) (hf : Integrable f) (hg : Integrable g) :
    (fun x => (↑((f ⋆[ContinuousLinearMap.mul ℝ ℝ] g) x) : ℂ)) =ᵐ[volume]
      ((fun x => (↑(f x) : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (↑(g x) : ℂ))) := by
  filter_upwards [hf.ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ) hg] with x hx
  rw [convolution_def, convolution_def]
  change (↑(∫ y, f y * g (x-y)) : ℂ) = ∫ y, (↑(f y) : ℂ) * ↑(g (x-y))
  simp only [← Complex.ofReal_mul]
  symm
  exact Complex.ofRealCLM.integral_comp_comm hx

theorem fourier_powers {p : E → ℝ} (hp : Integrable p) (n : ℕ) (ξ : E) :
    (𝓕 (fun x => (↑(convolutionPowers p n x) : ℂ))) ξ =
      ((𝓕 (fun x => (↑(p x) : ℂ))) ξ)^(n+1) := by
  induction n with
  | zero => simp [convolutionPowers]
  | succ n ih =>
    have hin : Integrable (fun x => (↑(convolutionPowers p n x) : ℂ)) volume :=
      Complex.ofRealCLM.integrable_comp (powers_integrable hp n)
    have hip : Integrable (fun x => (↑(p x) : ℂ)) volume := Complex.ofRealCLM.integrable_comp hp
    rw [convolutionPowers, Real.fourier_congr_ae
      (complex_convolution_coe _ _ (powers_integrable hp n) hp) ξ,
      Real.fourier_mul_convolution_eq hin hip ξ, ih]
    exact (pow_succ _ (n+1)).symm



def coeff (a : ℝ) (n : ℕ) : ℝ := Ring.choose (a + n) (n + 1)

theorem coeff_zero (a : ℝ) : coeff a 0 = a := by simp [coeff]

theorem coeff_nonneg {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : 0 ≤ coeff a n := by
  rw [coeff, Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer, Polynomial.ascPochhammer_smeval_eq_eval]
  have h : a + (n : ℝ) - ((n+1 : ℕ) : ℝ) + 1 = a := by push_cast; ring
  rw [h]
  by_cases ha' : a = 0
  · simp [ha']
  · exact mul_nonneg (by positivity) (ascPochhammer_pos _ _ (lt_of_le_of_ne ha (Ne.symm ha'))).le

theorem hasSum_multiplier (a : ℝ) (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ => (coeff a n : ℂ) * z^(n+1))
      ((1-z)^(((-a : ℝ)) : ℂ)-1) := by
  have hball : z ∈ Metric.eball (0 : ℂ) 1 := by
    simpa [Metric.mem_eball, eDist_eq_eNorm_sub, ← ofReal_norm, ENNReal.ofReal_lt_one] using hz
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (a : ℂ)).hasSum_sub hball
  simp only [sub_zero, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul,
    div_eq_mul_inv, one_mul, ← Complex.cpow_neg] at h
  rw [← hasSum_nat_add_iff' 1] at h
  simp only [Finset.sum_range_one, Ring.choose_zero_right, pow_zero, mul_one] at h
  convert h using 1
  · ext n
    simp only [coeff, Complex.ofReal_choose, Complex.ofReal_add, Complex.ofReal_natCast,
      Nat.cast_add, Nat.cast_one]
    rw [← add_assoc, add_sub_cancel_right]
  · rw [Complex.ofReal_neg]


def densitySeries (p : E → ℝ) (a r : ℝ) (x : E) : ℝ≥0∞ :=
  ∑' n : ℕ, ENNReal.ofReal ((coeff a n * r^(n+1)) * convolutionPowers p n x)

theorem densitySeries_measurable {p : E → ℝ} (hp : Integrable p) (a r : ℝ) :
    AEMeasurable (densitySeries p a r) volume := by
  apply AEMeasurable.tsum
  intro n
  exact ((powers_integrable hp n).aemeasurable.const_mul _).ennreal_ofReal

theorem damped_coeff_summable (a r : ℝ) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun n => coeff a n * r^(n+1)) := by
  have h := (hasSum_multiplier a (r : ℂ) (by simpa [abs_of_nonneg hr] using hr₁)).map
    Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
  convert h.summable using 1
  ext n
  change coeff a n * r^(n+1) = ((coeff a n : ℂ) * (r : ℂ)^(n+1)).re
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem densitySeries_lintegral {p : E → ℝ} (hp : Integrable p)
    (hm : ∫ x, p x = 1) (hn : ∀ x, 0 ≤ p x) {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) :
    ∫⁻ x, densitySeries p a r x = ∑' n : ℕ, ENNReal.ofReal (coeff a n * r^(n+1)) := by
  simp only [densitySeries]
  rw [lintegral_tsum]
  · apply tsum_congr
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal ((powers_integrable hp n).const_mul _)
      (Eventually.of_forall fun x => mul_nonneg (mul_nonneg (coeff_nonneg ha n) (pow_nonneg hr _))
        (powers_nonneg hn n x)), integral_const_mul, powers_mass hp hm, mul_one]
  · intro n
    exact ((powers_integrable hp n).aemeasurable.const_mul _).ennreal_ofReal

theorem damped_series_integrable {p : E → ℝ} (hp : Integrable p)
    (hm : ∫ x, p x = 1) (hn : ∀ x, 0 ≤ p x) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr₁ : r < 1) :
    Integrable (fun x => (densitySeries p a r x).toReal) volume ∧
      (∀ᵐ x ∂(volume : Measure E), densitySeries p a r x ≠ ∞) := by
  have hM := densitySeries_measurable hp a r
  have hf : (∫⁻ x, densitySeries p a r x) ≠ ∞ := by
    rw [densitySeries_lintegral hp hm hn ha hr, ← ENNReal.ofReal_tsum_of_nonneg
      (fun n => mul_nonneg (coeff_nonneg ha n) (pow_nonneg hr _)) (damped_coeff_summable a r hr hr₁)]
    exact ENNReal.ofReal_ne_top
  exact ⟨integrable_toReal_of_lintegral_ne_top hM hf, ae_lt_top' hM hf |>.mono fun _ h => h.ne⟩

theorem fourier_of_densitySeries {p : E → ℝ} (hp : Integrable p)
    (hm : ∫ x, p x = 1) (hn : ∀ x, 0 ≤ p x) {a r : ℝ}
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hr₁ : r < 1) (ξ : E) :
    (𝓕 (fun x => ((densitySeries p a r x).toReal : ℂ))) ξ =
      (1-(r : ℂ)*(𝓕 (fun x => (p x : ℂ))) ξ)^(((-a : ℝ)) : ℂ)-1 := by
  let c := fun n : ℕ => coeff a n * r^(n+1)
  have hc (n : ℕ) : 0 ≤ c n := mul_nonneg (coeff_nonneg ha n) (pow_nonneg hr _)
  let fn := fun n (x : E) => ((c n * convolutionPowers p n x : ℝ) : ℂ)
  have hs := damped_series_integrable hp hm hn ha hr hr₁
  have hreal : (fun x => ((densitySeries p a r x).toReal : ℂ)) =ᵐ[volume] fun x => ∑' n, fn n x := by
    filter_upwards [hs.2] with x hx
    change (((∑' n, ENNReal.ofReal (c n * convolutionPowers p n x)).toReal : ℝ) : ℂ) = _
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    simp only [ENNReal.toReal_ofReal (mul_nonneg (hc _) (powers_nonneg hn _ _))]
    exact Complex.ofReal_tsum _
  rw [Real.fourier_congr_ae hreal]
  let twist := fun x : E => Real.fourierChar (-⟪x, ξ⟫)
  have hfn (n : ℕ) : Integrable (fn n) :=
    Complex.ofRealCLM.integrable_comp ((powers_integrable hp n).const_mul (c n))
  have hTwist (n : ℕ) : Integrable (fun x => twist x • fn n x) :=
    (Real.fourierIntegral_convergent_iff ξ).2 (hfn n)
  have hMass (n : ℕ) : (∫ x, ‖twist x • fn n x‖) = c n := by
    simp only [Circle.norm_smul, fn, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (hc n) (powers_nonneg hn n _))]
    rw [integral_const_mul, powers_mass hp hm, mul_one]
  have hSumMass : Summable (fun n => ∫ x, ‖twist x • fn n x‖) := by
    simpa only [hMass] using damped_coeff_summable a r hr hr₁
  rw [Real.fourier_eq]
  simp_rw [← tsum_const_smul']
  rw [← integral_tsum_of_summable_integral_norm hTwist hSumMass]
  have hTerm (n : ℕ) : (∫ x, twist x • fn n x) =
      (coeff a n : ℂ) * ((r : ℂ)*(𝓕 (fun x => (p x : ℂ))) ξ)^(n+1) := by
    change (𝓕 (fn n)) ξ = _
    simp only [fn, Complex.ofReal_mul]
    change (𝓕 ((c n : ℂ) • (fun x => (convolutionPowers p n x : ℂ)))) ξ = _
    have hsc : (𝓕 ((c n : ℂ) • (fun x => (convolutionPowers p n x : ℂ)))) =
        (c n : ℂ) • (𝓕 (fun x => (convolutionPowers p n x : ℂ))) :=
      VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ E)
        (fun x => (convolutionPowers p n x : ℂ)) (c n : ℂ)
    rw [hsc, Pi.smul_apply, smul_eq_mul, fourier_powers hp, mul_pow]
    simp only [c, Complex.ofReal_mul, Complex.ofReal_pow, mul_assoc]
  simp_rw [hTerm]
  apply HasSum.tsum_eq
  apply hasSum_multiplier
  have hφ := (Real.norm_fourier_le_integral_norm (fun x => (p x : ℂ)) ξ)
  simp only [Complex.norm_real, Real.norm_of_nonneg (hn _), hm] at hφ
  simpa [norm_mul, abs_of_nonneg hr] using (mul_le_of_le_one_right hr hφ).trans_lt hr₁


theorem coeff_asc (a : ℝ) (n : ℕ) :
    coeff a n = ((n+1).factorial : ℝ)⁻¹ *
      (ascPochhammer ℝ (n+1)).eval a := by
  rw [coeff, Ring.choose_eq_smul, smul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
    Polynomial.ascPochhammer_smeval_eq_eval]
  congr 2
  push_cast
  ring

/-- Equality with the signed binomial coefficients in the source, at positive index n + 1. -/
theorem source_coefficient (a : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ (n+1) * Ring.choose (-a) (n+1) = coeff a n := by
  rw [Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_assoc, ← mul_pow]
  have h : a + ((n+1 : ℕ) : ℝ) - 1 = a + (n : ℝ) := by push_cast; ring
  rw [h]
  norm_num [coeff]

/-- The regular part vanishes at order zero. -/
theorem zero_order_regular_density (p : E → ℝ) (x : E) : densitySeries p 0 1 x = 0 := by
  have hc (n : ℕ) : coeff 0 n = 0 := by
    rw [coeff_asc, ascPochhammer_succ_left]
    simp
  simp [densitySeries, hc]

theorem coeff_neg_nonpos {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1) (n : ℕ) :
    coeff (-a) n ≤ 0 := by
  rw [coeff_asc, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha)
      (ascPochhammer_pos _ _ (by linarith)).le)

theorem complement_contraction {a : ℝ} (ha : 0 ≤ a) (ha₁ : a < 1)
    (z : ℂ) (hz : ‖z‖ < 1) : ‖1-(1-z)^(a : ℂ)‖ ≤ ‖z‖ := by
  let b : ℕ → ℝ := fun n => -(coeff (-a) n)
  have hb (n : ℕ) : 0 ≤ b n := neg_nonneg.mpr (coeff_neg_nonpos ha ha₁ n)
  have hs (w : ℂ) (hw : ‖w‖ < 1) :
      HasSum (fun n : ℕ => (b n : ℂ) * w^(n+1)) (1-(1-w)^(a : ℂ)) := by
    simpa [b, neg_sub, Complex.ofReal_neg] using (hasSum_multiplier (-a) w hw).neg
  let t := ‖z‖
  have ht : ‖(t : ℂ)‖ < 1 := by simpa [t] using hz
  have hpr : 0 ≤ 1-t := by linarith
  have htr : HasSum (fun n : ℕ => b n * t^(n+1)) (1-(1-t)^a) := by
    have h := (hs (t : ℂ) ht).map Complex.reCLM.toAddMonoidHom Complex.reCLM.continuous
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hpr,
      ← Complex.ofReal_sub] at h
    convert h using 1
    ext n
    change _ = ((b n : ℂ) * (t : ℂ)^(n+1)).re
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    rfl
  have hnorm (n : ℕ) : ‖(b n : ℂ) * z^(n+1)‖ = b n * t^(n+1) := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (hb n)]
  have hn : Summable (fun n : ℕ => ‖(b n : ℂ) * z^(n+1)‖) := by
    simpa only [hnorm] using htr.summable
  have hr : 1-t ≤ (1-t)^a := by
    have h := Real.rpow_le_rpow_of_exponent_ge' hpr (by dsimp [t]; linarith [norm_nonneg z])
      ha ha₁.le
    rwa [Real.rpow_one] at h
  rw [← (hs z hz).tsum_eq]
  calc
    _ ≤ _ := norm_tsum_le_tsum_norm hn
    _ = 1-(1-t)^a := by simpa only [hnorm] using htr.tsum_eq
    _ ≤ t := by linarith




variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem fourier_schwartz_pair (f : E → ℂ) (hf : Integrable f) (g : SchwartzMap E ℂ) :
    (∫ x : E, g x • (𝓕 f) x) = ∫ x : E, (𝓕 g) x • f x := by
  rw [SchwartzMap.fourier_coe]
  have ff : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) f = (𝓕 f) := rfl
  have fg : VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E) (g : E → ℂ) =
      (𝓕 (g : E → ℂ)) := rfl
  have H := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ E)
    Real.continuous_fourierChar continuous_inner hf (g.integrable (μ := volume))
  rw [flip_innerₗ, ff, fg] at H
  simp only [smul_eq_mul] at H ⊢
  calc
    _ = ∫ x : E, (𝓕 f) x * g x ∂(volume : Measure E) :=
      integral_congr_ae (Eventually.of_forall fun x => mul_comm (g x) ((𝓕 f) x))
    _ = ∫ x : E, f x * (𝓕 (g : E → ℂ)) x ∂(volume : Measure E) := by
      simpa only using H
    _ = _ := integral_congr_ae (Eventually.of_forall fun x => mul_comm (f x) ((𝓕 (g : E → ℂ)) x))

theorem fourier_locallyIntegrable (f : E → ℂ) (hf : Integrable f) :
    LocallyIntegrable (𝓕 f) volume :=
  (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ (E := E)).continuous₂ hf).locallyIntegrable

/-- Self-dual Lebesgue normalization on a finite-dimensional real inner-product space.
The classical transform of an L¹ function is in L² exactly when the function is,
and in that case the two square norms agree. -/
theorem classical_plancherel (f : E → ℂ) (hf : Integrable f) :
    (MemLp f 2 volume ↔ MemLp (𝓕 f) 2 volume) ∧
    (MemLp f 2 volume → eLpNorm (𝓕 f) 2 volume = eLpNorm f 2 volume) := by
  have fdist {u v : Lp ℂ 2 (volume : Measure E)} (h : u =ᵐ[volume] f)
      (hv : (𝓕 u : Lp ℂ 2 volume) = v) : ∀ g : SchwartzMap E ℂ,
        (∫ x, g x • (𝓕 f) x) = ∫ x, g x • v x := by
    intro g
    rw [fourier_schwartz_pair f hf g]
    have heq := congrArg (fun z : TemperedDistribution E ℂ => z g)
      (Lp.fourier_toTemperedDistribution_eq u)
    rw [hv] at heq
    have Heq : (∫ x, (𝓕 g) x • u x) = ∫ x, g x • v x := by simpa using heq
    exact (integral_congr_ae (h.mono fun x hx => by rw [hx])).symm.trans Heq
  have detect (u v : E → ℂ) (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
      (hh : ∀ g : SchwartzMap E ℂ, (∫ x, g x • u x) = ∫ x, g x • v x) :
      u =ᵐ[volume] v := by
    apply ae_eq_of_integral_contDiff_smul_eq hu hv
    intro g hg hgc
    have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
    have hg₂ := Complex.ofRealCLM.contDiff.comp hg
    have H := hh (hg₁.toSchwartzMap hg₂)
    change (∫ x, ((g x : ℝ) : ℂ) • u x) = ∫ x, ((g x : ℝ) : ℂ) • v x at H
    simpa [Complex.real_smul] using H
  have hlp (v : Lp ℂ 2 (volume : Measure E)) : LocallyIntegrable v volume :=
    (Lp.memLp v).locallyIntegrable (by norm_num)
  have hh (h : MemLp f 2 volume) : (𝓕 f) =ᵐ[volume] (𝓕 (h.toLp f) : Lp ℂ 2 volume) :=
    detect _ _ (fourier_locallyIntegrable _ hf) (hlp _) (fdist h.coeFn_toLp rfl)
  have backward (h : MemLp (𝓕 f) 2 volume) : MemLp f 2 volume := by
    let v := h.toLp (𝓕 f)
    let u : Lp ℂ 2 (volume : Measure E) := 𝓕⁻ v
    have huv : (𝓕 u : Lp ℂ 2 volume) = v := fourier_fourierInv_eq _
    have heq : ∀ g : SchwartzMap E ℂ, (∫ x, (𝓕 g) x • f x) = ∫ x, (𝓕 g) x • u x := by
      intro g
      have hdist := congrArg (fun z : TemperedDistribution E ℂ => z g)
        (Lp.fourier_toTemperedDistribution_eq u)
      rw [huv] at hdist
      have H : (∫ x, (𝓕 g) x • u x) = ∫ x, g x • v x := by simpa using hdist
      rw [H, ← fourier_schwartz_pair f hf g]
      exact integral_congr_ae (h.coeFn_toLp.symm.mono fun x hx => by
        change g x • (𝓕 f) x = g x • v x
        rw [hx])
    have heu : f =ᵐ[volume] u :=
      detect _ _ hf.locallyIntegrable (hlp _) (fun g => by
        simpa only [fourier_fourierInv_eq] using heq (𝓕⁻ g))
    exact (Lp.memLp u).ae_eq heu.symm
  refine ⟨⟨fun h => (Lp.memLp _).ae_eq (hh h).symm, backward⟩, ?_⟩
  intro h
  rw [eLpNorm_congr_ae (hh h), ← Lp.eNorm_def, ← ofReal_norm, Lp.norm_fourier_eq,
    ofReal_norm, Lp.eNorm_toLp]


private def radius (n : ℕ) : ℝ := 1 - (1/2 : ℝ)^(n+1)

private theorem radius_pos (n : ℕ) : 0 < radius n := by
  have h : (1/2 : ℝ)^(n+1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  exact sub_pos.mpr h

private theorem radius_lt (n : ℕ) : radius n < 1 :=
  sub_lt_self _ (pow_pos (by norm_num) _)

private theorem radius_mono : Monotone radius := by
  intro n m hnm
  exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) 1

private theorem radius_lim : Tendsto radius atTop (𝓝 1) := by
  unfold radius
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2 : ℝ) by norm_num)
    (show (1/2 : ℝ) < 1 by norm_num)
  simpa using tendsto_const_nhds.sub (hh.comp (tendsto_add_atTop_nat 1))

private theorem density_series_mono {p : E → ℝ} (hn : ∀ x, 0 ≤ p x)
    {a : ℝ} (ha : 0 ≤ a) (x : E) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    densitySeries p a r x ≤ densitySeries p a s x := by
  unfold densitySeries
  apply tsum_le_tsum
  intro n
  apply ENNReal.ofReal_le_ofReal
  gcongr
  · exact powers_nonneg hn n x
  · exact coeff_nonneg ha n

private theorem density_series_lim {p : E → ℝ} (hn : ∀ x, 0 ≤ p x)
    {a : ℝ} (ha : 0 ≤ a) (x : E) :
    Tendsto (fun n => densitySeries p a (radius n) x) atTop (𝓝 (densitySeries p a 1 x)) := by
  let b := fun k (n : ℕ) => ENNReal.ofReal ((coeff a n * (radius k)^(n+1)) *
    convolutionPowers p n x)
  let B := fun n : ℕ => ENNReal.ofReal ((coeff a n * (1 : ℝ)^(n+1)) *
    convolutionPowers p n x)
  have hmono : ∀ n, Monotone (fun k => b k n) := by
    intro n k l hkl
    apply ENNReal.ofReal_le_ofReal
    gcongr
    · exact powers_nonneg hn n x
    · exact coeff_nonneg ha n
    · exact (radius_pos k).le
    · exact radius_mono hkl
  have htend : ∀ n, Tendsto (fun k => b k n) atTop (𝓝 (B n)) := by
    intro n
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      ((tendsto_const_nhds.mul (radius_lim.pow _)).mul tendsto_const_nhds)
  have HH := lintegral_tendsto_of_tendsto_of_monotone
    (μ := (Measure.count : Measure ℕ)) (f := b) (F := B)
    (fun _ => (measurable_of_countable _).aemeasurable) (Eventually.of_forall hmono)
    (Eventually.of_forall htend)
  simpa only [lintegral_count, densitySeries, b, B] using HH

private theorem norm_phi_le_one {p : E → ℝ} (hm : ∫ x, p x = 1)
    (hn : ∀ x, 0 ≤ p x) (ξ : E) : ‖(𝓕 (fun x => (p x : ℂ))) ξ‖ ≤ 1 := by
  have h := Real.norm_fourier_le_integral_norm (fun x => (p x : ℂ)) ξ
  simpa only [Complex.norm_real, Real.norm_of_nonneg (hn _), hm] using h

private theorem multiplier_lim (a : ℝ) (z : ℂ) (hz : ‖z‖ ≤ 1) (h : z ≠ 1) :
    Tendsto (fun n => (1 - (radius n : ℂ) * z)^(((-a : ℝ)) : ℂ) - 1) atTop
      (𝓝 ((1-z)^(((-a : ℝ)) : ℂ)-1)) := by
  have hre : z.re < 1 := by
    refine lt_of_le_of_ne ((Complex.re_le_norm z).trans hz) ?_
    intro H
    have hsq : z.re^2 + z.im^2 ≤ 1 := by
      nlinarith [norm_nonneg z, Complex.sq_norm z, Complex.normSq_apply z]
    have him : z.im = 0 := by
      rw [H] at hsq
      nlinarith [sq_nonneg z.im]
    exact h (Complex.ext (by simpa using H) (by simpa using him))
  have hw : (1-z) ∈ Complex.slitPlane := by
    apply Or.inl
    simpa only [Complex.sub_re, Complex.one_re, sub_pos] using hre
  have hrad := Complex.continuous_ofReal.continuousAt.tendsto.comp radius_lim
  have harg : Tendsto (fun n => 1 - (radius n : ℂ) * z) atTop (𝓝 (1-z)) := by
    simpa using tendsto_const_nhds.sub (hrad.mul tendsto_const_nhds)
  exact (harg.cpow tendsto_const_nhds hw).sub tendsto_const_nhds

private theorem memLp_energy (f : E → ℂ) (hf : AEStronglyMeasurable f volume) :
    MemLp f 2 volume ↔ (∫⁻ x, ‖f x‖ₑ^2) < ∞ := by
  have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := f) (μ := volume)
    (p := 2) (by norm_num) (by norm_num) hf
  rw [MemLp, he]
  norm_num [hf, ENNReal.rpow_natCast, ENNReal.rpow_lt_top_iff_of_pos]

private theorem energy_parseval {f : E → ℂ} (hf : Integrable f)
    (h : MemLp f 2 volume) : (∫⁻ x, ‖f x‖ₑ^2) = ∫⁻ x, ‖(𝓕 f) x‖ₑ^2 := by
  have he (g : E → ℂ) (hg : AEStronglyMeasurable g volume) : eLpNorm g 2 volume = (∫⁻ x, ‖g x‖ₑ^2)^(1/2 : ℝ) := by
    simpa [ENNReal.rpow_natCast] using
      (eLpNorm_eq_lintegral_rpow_eNorm_toReal (f := g) (μ := volume) (p := 2)
        (by norm_num) (by norm_num) hg)
  have heq := (classical_plancherel f hf).2 h
  rw [he _ ((classical_plancherel f hf).1.1 h).aestronglyMeasurable,
    he _ hf.aestronglyMeasurable] at heq
  have hi := congrArg (fun x : ℝ≥0∞ => x^(2 : ℝ)) heq
  simpa only [← ENNReal.rpow_mul, show (1/2 : ℝ)*2 = 1 by norm_num, ENNReal.rpow_one] using hi.symm

private theorem le_of_sq_compare {x y : ℝ} (_hx : 0 ≤ x) (_hy : 0 ≤ y) (h : x ≤ y) :
    ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal y ^ 2 := by gcongr




private theorem null_level_of_nonzero (L : E →ₗ[ℝ] ℝ) (hL : L ≠ 0) (c : ℝ) :
    (volume : Measure E) {x | L x = c} = 0 := by
  have hK : (volume : Measure E) (LinearMap.ker L : Set E) = 0 :=
    Measure.addHaar_submodule volume _ (by
      intro h
      apply hL
      ext x
      have hx : x ∈ L.ker := by rw [h]; exact Submodule.mem_top
      simpa using hx)
  by_cases h : ∃ x : E, L x = c
  · obtain ⟨x₀,h₀⟩ := h
    have H : {x | L x = c} = (fun x => x + -x₀) ⁻¹' (LinearMap.ker L : Set E) := by
      ext x
      simp [h₀, ← sub_eq_add_neg, sub_eq_zero]
    rw [H, measure_preimage_add_right, hK]
  · have H : {x | L x = c} = (∅ : Set E) := by
      ext x
      exact iff_false_intro fun hx => h ⟨x,hx⟩
    rw [H, measure_empty]

theorem characteristic_ne_one_away_from_zero {p : E → ℝ}
    (hp : Integrable p) (hn : ∀ x, 0 ≤ p x) (hm : ∫ x, p x = 1)
    {ξ : E} (hξ : ξ ≠ 0) : (𝓕 (fun x => (p x : ℂ))) ξ ≠ 1 := by
  intro heq
  let L : E →ₗ[ℝ] ℝ := (-2 * Real.pi) • innerSL ℝ ξ
  have hLx (x : E) : L x = -2 * Real.pi * ⟪x, ξ⟫ := by simp [L, real_inner_comm]
  have hL : L ≠ 0 := by
    intro hv
    have hx := hLx ξ
    rw [hv, LinearMap.zero_apply] at hx
    have hpos : 0 < ⟪ξ, ξ⟫ := by simpa using (real_inner_self_pos.2 hξ)
    nlinarith [Real.pi_pos, mul_pos Real.pi_pos hpos]
  have hbad : (volume : Measure E) {x | Real.cos (L x) = 1} = 0 := by
    have hs : {x | Real.cos (L x) = 1} = ⋃ n : ℤ, {x | L x = n * (2 * Real.pi)} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Real.cos_eq_one_iff]
      exact exists_congr fun n => eq_comm
    rw [hs]
    exact measure_iUnion_null fun n => null_level_of_nonzero L hL _
  have ha : ∀ᵐ x ∂(volume : Measure E), Real.cos (L x) ≠ 1 := by
    rw [ae_iff]
    simpa only [not_not] using hbad
  let v (x : E) := Complex.exp ((L x : ℂ) * I) • (p x : ℂ)
  have hv : Integrable v volume := by
    have hpc : Integrable (fun x => (p x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hp
    have ht := (Real.fourierIntegral_convergent_iff ξ).2 hpc
    simpa only [v, hLx, Circle.smul_def, Real.fourierChar_apply, mul_neg, neg_mul] using ht
  have hvr (x : E) : (v x).re = p x * Real.cos (L x) := by
    simp [v, smul_eq_mul, mul_comm (Complex.exp _) _, Complex.exp_ofReal_mul_I_re]
  have hi : ∫ x, v x = 1 := by
    rw [Real.fourier_eq'] at heq
    simpa only [v, hLx] using heq
  have hR : Integrable (fun x => p x * Real.cos (L x)) volume := by
    simpa only [Function.comp_apply, Complex.reCLM_apply, hvr] using Complex.reCLM.integrable_comp hv
  have hiR : (∫ x, p x * Real.cos (L x)) = 1 := by
    have H := Complex.reCLM.integral_comp_comm hv
    simpa only [Function.comp_apply, Complex.reCLM_apply, hvr, hi, Complex.one_re] using H
  have hz : ∀ᵐ x ∂(volume : Measure E), p x - p x * Real.cos (L x) = 0 := by
    have hnn (x : E) : 0 ≤ p x - p x * Real.cos (L x) := by
      rw [← mul_one_sub]
      exact mul_nonneg (hn x) (sub_nonneg.mpr (Real.cos_le_one _))
    apply (integral_eq_zero_iff_of_nonneg hnn (hp.sub hR)).1
    rw [integral_sub hp hR, hm, hiR, sub_self]
  have hzero : p =ᵐ[volume] (fun _ => 0) := by
    filter_upwards [hz, ha] with x hx hcos
    rw [← mul_one_sub, mul_eq_zero] at hx
    exact hx.resolve_right (sub_ne_zero.mpr hcos.symm)
  have H := integral_congr_ae hzero
  simp [hm] at H


private theorem origin_null [Nontrivial E] : (volume : Measure E) ({0} : Set E) = 0 := by
  rw [← Submodule.bot_coe (R := ℝ)]
  exact Measure.addHaar_submodule volume _ bot_ne_top

/-- Inclusion of the zero-step atom prevents the full measure from having a Lebesgue density. -/
theorem identity_atom_precludes_density [Nontrivial E] (m : Measure E) :
    ¬ (Measure.dirac 0 + m ≪ (volume : Measure E)) := by
  intro h
  have H := h origin_null
  simp at H

/-- The square energy of the regular (positive-step) spatial series is finite exactly when
the weighted energy of the ordinary Euclidean Fourier transform of the step density is finite.
The identity atom is excluded by indexing the first convolution power at zero. -/
theorem euclidean_fractional_kernel_criterion [Nontrivial E] {p : E → ℝ}
    (hp : Integrable p) (hn : ∀ x, 0 ≤ p x) (hm : ∫ x, p x = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    (∫⁻ x, densitySeries p a 1 x ^ 2) < ∞ ↔
      (∫⁻ ξ, ENNReal.ofReal (‖(𝓕 (fun x => (p x : ℂ))) ξ‖ *
          ‖1 - (𝓕 (fun x => (p x : ℂ))) ξ‖ ^ (-a)) ^ 2) < ∞ := by
  let φ := (𝓕 (fun x => (p x : ℂ)))
  have hprime : ∀ᵐ ξ ∂(volume : Measure E), φ ξ ≠ 1 := by
    have hzero : (volume : Measure E) ({0} : Set E) = 0 := origin_null
    have hne : ∀ᵐ ξ ∂(volume : Measure E), ξ ≠ 0 := by
      rw [ae_iff]
      convert hzero using 2
      ext x
      simp
    exact hne.mono fun _ hx => characteristic_ne_one_away_from_zero hp hn hm hx
  let A (n : ℕ) (x : E) := densitySeries p a (radius n) x ^ 2
  let P (x : E) := densitySeries p a 1 x ^ 2
  let B (n : ℕ) (ξ : E) := ‖(1 - (radius n : ℂ) * φ ξ)^(((-a : ℝ)) : ℂ) - 1‖ₑ ^ 2
  let Q (ξ : E) := ‖(1 - φ ξ)^(((-a : ℝ)) : ℂ) - 1‖ₑ ^ 2
  let D (ξ : E) := ENNReal.ofReal (‖φ ξ‖ * ‖1 - φ ξ‖^(-a)) ^ 2
  let S (ξ : E) := ‖φ ξ‖ₑ ^ 2
  change (∫⁻ x, P x) < ∞ ↔ (∫⁻ ξ, D ξ) < ∞
  have hIp : Integrable (fun x => (p x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hp
  have hCont : Continuous φ :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := E)).continuous₂ hIp
  have hA (n : ℕ) : AEMeasurable (A n) volume := (densitySeries_measurable hp a _).pow_const _
  have hS : AEMeasurable S volume := (hCont.measurable.aemeasurable.eNorm).pow_const _
  have hMA : ∀ᵐ x ∂(volume : Measure E), Monotone fun n => A n x :=
    Eventually.of_forall fun x n m h =>
      pow_le_pow_left' (density_series_mono hn ha.le x (radius_pos n).le (radius_mono h)) 2
  have hLA : ∀ᵐ x ∂(volume : Measure E), Tendsto (fun n => A n x) atTop (𝓝 (P x)) :=
    Eventually.of_forall fun x => by
      simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
        Function.comp_def, A, P] using
        ENNReal.continuous_rpow_const (y := 2) |>.continuousAt.tendsto.comp
          (density_series_lim hn ha.le x)
  have hLB : ∀ᵐ ξ ∂(volume : Measure E), Tendsto (fun n => B n ξ) atTop (𝓝 (Q ξ)) := by
    filter_upwards [hprime] with ξ hξ
    simpa only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
      Function.comp_def, B, Q] using
      ENNReal.continuous_rpow_const (y := 2) |>.continuousAt.tendsto.comp
        (multiplier_lim a (φ ξ) (norm_phi_le_one hm hn ξ) hξ).eNorm
  have hBD (n : ℕ) : ∀ᵐ ξ ∂(volume : Measure E), B n ξ ≤ D ξ := by
    filter_upwards [hprime] with ξ hξ
    have hφ := norm_phi_le_one hm hn ξ
    have hr := (radius_pos n)
    have hw : ‖(radius n : ℂ) * φ ξ‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (mul_le_of_le_one_right hr.le hφ).trans_lt (radius_lt n)
    have hc := complement_contraction ha.le ha₁ _ hw
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le] at hc
    simpa only [B, D, ← ofReal_norm] using le_of_sq_compare
      (norm_nonneg _) (by positivity)
      (uniformly_damped_multiplier (φ ξ) (radius n) a hφ hξ hr (radius_lt n).le ha.le ha₁.le hc)
  have hDrec : ∀ᵐ ξ ∂(volume : Measure E), D ξ ≤ 8 * (S ξ + Q ξ) := by
    filter_upwards [hprime] with ξ hξ
    let u := ‖φ ξ‖
    let v := ‖(1-φ ξ)^(((-a : ℝ)) : ℂ)-1‖
    let w := ‖φ ξ‖ * ‖1-φ ξ‖^(-a)
    have hu : 0 ≤ u := norm_nonneg _
    have hv : 0 ≤ v := norm_nonneg _
    have hw : 0 ≤ w := by exact mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
    have hh : w ≤ 2*(u+v) :=
      multiplier_recovers_majorant (φ ξ) a (norm_phi_le_one hm hn ξ) hξ
    have hreal : w^2 ≤ 8*(u^2+v^2) := by
      nlinarith [sq_nonneg (u-v), mul_nonneg (sub_nonneg.mpr hh) (by linarith : 0 ≤ 2*(u+v)+w)]
    simp only [D, S, Q, ← ofReal_norm]
    change ENNReal.ofReal w ^ 2 ≤ 8 * (ENNReal.ofReal u ^ 2 + ENNReal.ofReal v ^ 2)
    rw [← ENNReal.ofReal_pow hw, ← ENNReal.ofReal_pow hu, ← ENNReal.ofReal_pow hv,
      ← ENNReal.ofReal_add (sq_nonneg u) (sq_nonneg v)]
    have h8 : (8 : ℝ≥0∞) = ENNReal.ofReal 8 := by norm_num
    rw [h8, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8)]
    exact ENNReal.ofReal_le_ofReal hreal
  let f (n : ℕ) (x : E) := ((densitySeries p a (radius n) x).toReal : ℂ)
  have hf (n : ℕ) : Integrable (f n) volume := Complex.ofRealCLM.integrable_comp
    (damped_series_integrable hp hm hn ha.le (radius_pos n).le (radius_lt n)).1
  have hφf (n : ℕ) (ξ : E) : ‖(𝓕 (f n)) ξ‖ₑ ^ 2 = B n ξ := by
    rw [fourier_of_densitySeries hp hm hn ha.le (radius_pos n).le (radius_lt n) ξ]
  have hAf (n : ℕ) : A n =ᵐ[volume] fun x => ‖f n x‖ₑ ^ 2 := by
    filter_upwards [(damped_series_integrable hp hm hn ha.le (radius_pos n).le (radius_lt n)).2]
      with x hx
    simp only [A, f, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx]
  have hBC (n : ℕ) : Continuous (𝓕 (f n)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ (E := E)).continuous₂ (hf n)
  have hB (n : ℕ) : AEMeasurable (B n) volume := by
    have heq : B n = fun ξ => ‖(𝓕 (f n)) ξ‖ₑ ^ 2 := funext fun ξ => (hφf n ξ).symm
    rw [heq]
    exact (hBC n).measurable.aemeasurable.eNorm.pow_const 2
  have hEq (n : ℕ) (h : (∫⁻ x, A n x) < ∞ ∨ (∫⁻ ξ, B n ξ) < ∞) :
      (∫⁻ x, A n x) = (∫⁻ ξ, B n ξ) := by
    rw [lintegral_congr_ae (hAf n)] at h ⊢
    simp only [← hφf] at h ⊢
    apply energy_parseval (hf n)
    rcases h with h | h
    · exact (memLp_energy _ (hf n).aestronglyMeasurable).2 h
    · exact (classical_plancherel (f n) (hf n)).1.2
        ((memLp_energy _ (hBC n).aestronglyMeasurable).2 h)
  constructor
  · intro hP
    have HS0 (x : E) : ENNReal.ofReal a * ‖(p x : ℂ)‖ₑ ≤ densitySeries p a 1 x := by
      unfold densitySeries
      have hh := le_tsum (fun n : ℕ =>
        ENNReal.ofReal ((coeff a n * (1 : ℝ)^(n+1)) * convolutionPowers p n x)) 0
      simpa only [coeff_zero, one_pow, mul_one, convolutionPowers, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (hn x), ENNReal.ofReal_mul ha.le] using hh
    have HS1 : (∫⁻ x, ‖(p x : ℂ)‖ₑ ^ 2) < ∞ := by
      have hHS := (lintegral_mono (fun x => pow_le_pow_left' (HS0 x) 2)).trans_lt hP
      simp only [mul_pow] at hHS
      rw [lintegral_const_mul' _ _ (by simp)] at hHS
      by_contra! hbad
      have ht := top_le_iff.mp hbad
      have hnz : ENNReal.ofReal a ^ 2 ≠ 0 := pow_ne_zero _ ((ENNReal.ofReal_pos.mpr ha).ne')
      rw [ht, ENNReal.mul_top hnz] at hHS
      exact lt_irrefl _ hHS
    have HS2 := (memLp_energy _ hIp.aestronglyMeasurable).2 HS1
    have hs : (∫⁻ ξ, S ξ) < ∞ := by rw [← energy_parseval hIp HS2]; exact HS1
    have he (n) : (∫⁻ x, A n x) = (∫⁻ ξ, B n ξ) := hEq n (.inl
      ((lintegral_mono fun x => pow_le_pow_left'
        (density_series_mono hn ha.le x (radius_pos n).le (radius_lt n).le) 2).trans_lt hP))
    have hQ := (abel_energy_bounds volume volume A P B Q D hA hB hMA hLA hLB hBD he).1.trans_lt hP
    apply (lintegral_mono_ae hDrec).trans_lt
    rw [lintegral_const_mul' _ _ (by norm_num), lintegral_add_left' hS]
    exact ENNReal.mul_lt_top (by norm_num) (ENNReal.add_lt_top.mpr ⟨hs, hQ⟩)
  · intro hD
    have he (n) : (∫⁻ x, A n x) = (∫⁻ ξ, B n ξ) :=
      hEq n (.inr ((lintegral_mono_ae (hBD n)).trans_lt hD))
    exact (abel_energy_bounds volume volume A P B Q D hA hB hMA hLA hLB hBD he).2.trans_lt hD

end SpatialAbel

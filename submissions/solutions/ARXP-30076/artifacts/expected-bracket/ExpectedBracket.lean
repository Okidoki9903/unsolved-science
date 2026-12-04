import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
# A counterexample to the arithmetic Poisson-bracket uncertainty bound

For Dinov, arXiv:2607.07851v1, Problem 3.12.
-/

open MeasureTheory ProbabilityTheory

namespace ExpectedBracket

noncomputable section

abbrev PhaseSpace := ℝ × ℝ

def qObservable (x : PhaseSpace) : ℝ := x.1

def pObservable (x : PhaseSpace) : ℝ := Real.exp x.1 * x.2

def poissonBracket (u v : PhaseSpace → ℝ) (x : PhaseSpace) : ℝ :=
  fderiv ℝ u x (1, 0) * fderiv ℝ v x (0, 1) -
    fderiv ℝ u x (0, 1) * fderiv ℝ v x (1, 0)

def coordinates : PhaseSpace ≃ᵐ PhaseSpace where
  toFun x := (qObservable x, pObservable x)
  invFun y := (y.1, Real.exp (-y.1) * y.2)
  left_inv x := by
    ext <;> simp [qObservable, pObservable]
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  right_inv y := by
    ext <;> simp [qObservable, pObservable]
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  measurable_toFun := by
    change Measurable (fun x : PhaseSpace => (x.1, Real.exp x.1 * x.2))
    fun_prop
  measurable_invFun := by
    change Measurable (fun y : PhaseSpace => (y.1, Real.exp (-y.1) * y.2))
    fun_prop

theorem qObservable_derivative (x : PhaseSpace) :
    HasFDerivAt qObservable (ContinuousLinearMap.fst ℝ ℝ ℝ) x :=
  hasFDerivAt_fst

theorem pObservable_derivative (x : PhaseSpace) :
    HasFDerivAt pObservable
      ((Real.exp x.1 * x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.exp x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ) x := by
  have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := x)).exp.mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  change HasFDerivAt ((fun x : PhaseSpace => Real.exp x.1) * Prod.snd) _ x
  simpa only [smul_smul, mul_comm x.2 (Real.exp x.1), add_comm] using h

theorem bracket_value (x : PhaseSpace) :
    poissonBracket qObservable pObservable x = Real.exp x.1 := by
  rw [poissonBracket, (qObservable_derivative x).fderiv, (pObservable_derivative x).fderiv]
  simp

def standardGaussian : Measure ℝ := gaussianReal 0 1

def gaussianPair : Measure PhaseSpace := standardGaussian.prod standardGaussian

def state : Measure PhaseSpace := gaussianPair.map coordinates.symm

instance : IsProbabilityMeasure standardGaussian := by
  unfold standardGaussian
  infer_instance

instance : IsProbabilityMeasure gaussianPair := by
  unfold gaussianPair
  infer_instance

instance : IsProbabilityMeasure state :=
  by unfold state; infer_instance

theorem map_coordinates : state.map coordinates = gaussianPair := by
  rw [state, Measure.map_map coordinates.measurable coordinates.symm.measurable]
  simp

theorem map_qObservable : state.map qObservable = standardGaussian := by
  change state.map (Prod.fst ∘ coordinates) = standardGaussian
  rw [← Measure.map_map measurable_fst coordinates.measurable, map_coordinates,
    gaussianPair, Measure.map_fst_prod]
  simp

theorem map_pObservable : state.map pObservable = standardGaussian := by
  change state.map (Prod.snd ∘ coordinates) = standardGaussian
  rw [← Measure.map_map measurable_snd coordinates.measurable, map_coordinates,
    gaussianPair, Measure.map_snd_prod]
  simp

theorem integrate_bracket :
    (∫ x, |poissonBracket qObservable pObservable x| ∂state) = Real.exp (1 / 2) := by
  simp_rw [bracket_value, abs_of_pos (Real.exp_pos _)]
  change (∫ x, Real.exp (qObservable x) ∂state) = _
  rw [← integral_map (by unfold qObservable; fun_prop) (by fun_prop), map_qObservable]
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (1 : ℝ)
  simpa [standardGaussian, mgf] using h

def uncertainty (observable : PhaseSpace → ℝ) : ℝ :=
  Real.sqrt (variance observable state)

theorem uncertainties :
    uncertainty qObservable = 1 ∧ uncertainty pObservable = 1 := by
  constructor
  · have h := variance_map (X := id) (Y := qObservable)
      (μ := state) (by fun_prop) (by unfold qObservable; fun_prop)
    rw [map_qObservable, Function.id_comp] at h
    rw [uncertainty, ← h]
    simp [standardGaussian]
  · have h := variance_map (X := id) (Y := pObservable)
      (μ := state) (by fun_prop) (by unfold pObservable; fun_prop)
    rw [map_pObservable, Function.id_comp] at h
    rw [uncertainty, ← h]
    simp [standardGaussian]


def coordinateDerivative (x : PhaseSpace) : PhaseSpace →L[ℝ] PhaseSpace :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((Real.exp x.1 * x.2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      Real.exp x.1 • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem coordinates_derivative (x : PhaseSpace) :
    HasFDerivAt coordinates (coordinateDerivative x) x :=
  (qObservable_derivative x).prodMk (pObservable_derivative x)

theorem coordinateDerivative_det (x : PhaseSpace) :
    (coordinateDerivative x).det = Real.exp x.1 := by
  let b : Module.Basis Unit ℝ ℝ := Module.Basis.singleton Unit ℝ
  let bp := b.prod b
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix bp]
  let point (a : ℝ) : Matrix Unit Unit ℝ := fun _ _ => a
  have hmatrix : LinearMap.toMatrix bp bp (coordinateDerivative x).toLinearMap =
      Matrix.fromBlocks (point 1) 0 (point (Real.exp x.1 * x.2)) (point (Real.exp x.1)) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> cases i <;> cases j <;>
      simp [LinearMap.toMatrix_apply, bp, b, coordinateDerivative, point, Matrix.fromBlocks, smul_eq_mul]
  rw [hmatrix, Matrix.det_fromBlocks_zero₁₂, Matrix.det_unique, Matrix.det_unique]
  simp [point]

def gaussianPairDensity (y : PhaseSpace) : ℝ :=
  gaussianPDFReal 0 1 y.1 * gaussianPDFReal 0 1 y.2

def stateDensity (x : PhaseSpace) : ℝ :=
  Real.exp x.1 * gaussianPairDensity (coordinates x)

theorem stateDensity_pos (x : PhaseSpace) : 0 < stateDensity x := by
  exact mul_pos (Real.exp_pos _) (mul_pos
    (gaussianPDFReal_pos _ _ _ one_ne_zero) (gaussianPDFReal_pos _ _ _ one_ne_zero))

theorem gaussianPair_withDensity :
    gaussianPair = (volume : Measure PhaseSpace).withDensity
      (fun y => ENNReal.ofReal (gaussianPairDensity y)) := by
  rw [gaussianPair, standardGaussian, gaussianReal_of_var_ne_zero _ one_ne_zero,
    prod_withDensity (measurable_gaussianPDF _ _) (measurable_gaussianPDF _ _)]
  change (volume : Measure PhaseSpace).withDensity
    (fun y => gaussianPDF 0 1 y.1 * gaussianPDF 0 1 y.2) = _
  congr 1
  ext y
  rw [gaussianPairDensity, ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
  rfl

theorem state_withDensity :
    state = (volume : Measure PhaseSpace).withDensity
      (fun x => ENNReal.ofReal (stateDensity x)) := by
  ext s hs
  rw [state, gaussianPair_withDensity, Measure.map_apply coordinates.symm.measurable hs,
    withDensity_apply _ (coordinates.symm.measurable hs), withDensity_apply _ hs]
  have himage : coordinates.symm ⁻¹' s = coordinates '' s := by
    ext y
    constructor
    · intro hy
      exact ⟨coordinates.symm y, hy, coordinates.apply_symm_apply y⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  rw [himage,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
      (fun x _ => (coordinates_derivative x).hasFDerivWithinAt)
      coordinates.injective.injOn]
  apply lintegral_congr
  intro x
  rw [coordinateDerivative_det, abs_of_pos (Real.exp_pos _), stateDensity, ENNReal.ofReal_mul]
  exact (Real.exp_pos _).le


theorem qObservable_measurable : Measurable qObservable := by
  unfold qObservable
  fun_prop

theorem pObservable_measurable : Measurable pObservable := by
  unfold pObservable
  fun_prop

theorem gaussian_power_integrable (n : ℕ) :
    Integrable (fun y : ℝ => y ^ n) standardGaussian := by
  apply integrable_pow_of_mem_interior_integrableExpSet (X := fun y : ℝ => y) (μ := standardGaussian)
  simp [standardGaussian]

theorem observable_power_integrable {observable : PhaseSpace → ℝ}
    (hmeas : Measurable observable) (hmap : state.map observable = standardGaussian) (n : ℕ) :
    Integrable (fun x => observable x ^ n) state := by
  apply (integrable_map_measure (g := fun y : ℝ => y ^ n) (by fun_prop) hmeas.aemeasurable).mp
  rw [hmap]
  exact gaussian_power_integrable n

theorem mean_qObservable : (∫ x, qObservable x ∂state) = 0 := by
  change (∫ x, id (qObservable x) ∂state) = 0
  rw [← integral_map (f := id) qObservable_measurable.aemeasurable (by fun_prop), map_qObservable]
  simp [standardGaussian]

theorem gaussian_second_moment :
    (∫ y, y ^ 2 ∂standardGaussian) = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (X := fun y : ℝ => y) (by fun_prop)] at h
  simpa [standardGaussian] using h

theorem observable_second_moment {observable : PhaseSpace → ℝ}
    (hmeas : Measurable observable) (hmap : state.map observable = standardGaussian) :
    (∫ x, observable x ^ 2 ∂state) = 1 := by
  rw [← integral_map (f := fun y : ℝ => y ^ 2) hmeas.aemeasurable (by fun_prop), hmap]
  exact gaussian_second_moment

theorem logGaussianPDF (y : ℝ) :
    Real.log (gaussianPDFReal 0 1 y) = -Real.log (2 * Real.pi) / 2 - y ^ 2 / 2 := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_exp]
  ring

theorem neg_log_stateDensity (x : PhaseSpace) :
    -Real.log (stateDensity x) =
      Real.log (2 * Real.pi) - qObservable x +
        qObservable x ^ 2 / 2 + pObservable x ^ 2 / 2 := by
  rw [stateDensity, Real.log_mul (Real.exp_ne_zero _) (by
        exact ne_of_gt (mul_pos (gaussianPDFReal_pos _ _ _ one_ne_zero)
          (gaussianPDFReal_pos _ _ _ one_ne_zero))), Real.log_exp, gaussianPairDensity,
    Real.log_mul (ne_of_gt (gaussianPDFReal_pos _ _ _ one_ne_zero))
      (ne_of_gt (gaussianPDFReal_pos _ _ _ one_ne_zero)), logGaussianPDF, logGaussianPDF]
  change -(qObservable x +
    (-Real.log (2 * Real.pi) / 2 - qObservable x ^ 2 / 2 +
      (-Real.log (2 * Real.pi) / 2 - pObservable x ^ 2 / 2))) = _
  ring

theorem entropy_integrable : Integrable (fun x => -Real.log (stateDensity x)) state := by
  simp_rw [neg_log_stateDensity]
  have hq : Integrable qObservable state := by
    simpa using observable_power_integrable qObservable_measurable map_qObservable 1
  have hq2 := observable_power_integrable qObservable_measurable map_qObservable 2
  have hp2 := observable_power_integrable pObservable_measurable map_pObservable 2
  exact (((integrable_const _).sub hq).add (hq2.div_const 2)).add (hp2.div_const 2)

def entropy : ℝ := ∫ x, -Real.log (stateDensity x) ∂state

theorem entropy_value : entropy = Real.log (2 * Real.pi * Real.exp 1) := by
  unfold entropy
  simp_rw [neg_log_stateDensity]
  have hq : Integrable qObservable state := by
    simpa using observable_power_integrable qObservable_measurable map_qObservable 1
  have hq2 := observable_power_integrable qObservable_measurable map_qObservable 2
  have hp2 := observable_power_integrable pObservable_measurable map_pObservable 2
  have hconst : Integrable (fun _ : PhaseSpace => Real.log (2 * Real.pi)) state :=
    integrable_const _
  have hlinear : Integrable (fun x => Real.log (2 * Real.pi) - qObservable x) state :=
    hconst.sub hq
  have hquadratic : Integrable
      (fun x => Real.log (2 * Real.pi) - qObservable x + qObservable x ^ 2 / 2) state :=
    hlinear.add (hq2.div_const 2)
  rw [integral_add hquadratic (hp2.div_const 2), integral_add hlinear (hq2.div_const 2),
    integral_sub hconst hq, mean_qObservable, integral_const,
    integral_div, integral_div, observable_second_moment qObservable_measurable map_qObservable,
    observable_second_moment pObservable_measurable map_pObservable,
    Real.log_mul (by positivity) (Real.exp_ne_zero _), Real.log_exp]
  simp
  ring

theorem arithmetic_bound_counterexample :
    uncertainty qObservable * uncertainty pObservable <
      (2 * Real.pi * Real.exp 1)⁻¹ * Real.exp entropy *
        (∫ x, |poissonBracket qObservable pObservable x| ∂state) := by
  rw [uncertainties.1, uncertainties.2, entropy_value, integrate_bracket,
    Real.exp_log (by positivity), inv_mul_cancel₀ (by positivity), one_mul, one_mul]
  simpa only [Real.exp_zero] using (Real.exp_lt_exp.mpr (by norm_num : (0 : ℝ) < 1 / 2))


theorem coordinates_contDiff : ContDiff ℝ ⊤ (coordinates : PhaseSpace → PhaseSpace) := by
  change ContDiff ℝ ⊤ (fun x : PhaseSpace => (x.1, Real.exp x.1 * x.2))
  fun_prop

theorem coordinates_symm_contDiff :
    ContDiff ℝ ⊤ (coordinates.symm : PhaseSpace → PhaseSpace) := by
  change ContDiff ℝ ⊤ (fun x : PhaseSpace => (x.1, Real.exp (-x.1) * x.2))
  fun_prop

theorem stateDensity_contDiff : ContDiff ℝ ⊤ stateDensity := by
  change ContDiff ℝ ⊤ (fun x : PhaseSpace => Real.exp x.1 *
    (gaussianPDFReal 0 1 x.1 * gaussianPDFReal 0 1 (Real.exp x.1 * x.2)))
  unfold gaussianPDFReal
  fun_prop

theorem bracket_integrable :
    Integrable (fun x => |poissonBracket qObservable pObservable x|) state := by
  simp_rw [bracket_value, abs_of_pos (Real.exp_pos _)]
  change Integrable (Real.exp ∘ qObservable) state
  apply (integrable_map_measure (g := Real.exp) (by fun_prop) qObservable_measurable.aemeasurable).mp
  rw [map_qObservable]
  simpa [standardGaussian] using (integrable_exp_mul_gaussianReal (μ := 0) (v := 1) 1)

theorem entropy_as_volume_integral :
    entropy = ∫ x, -(stateDensity x * Real.log (stateDensity x)) := by
  have hmeas : Measurable (fun x => ENNReal.ofReal (stateDensity x)) :=
    ENNReal.measurable_ofReal.comp stateDensity_contDiff.continuous.measurable
  rw [entropy, state_withDensity,
    integral_withDensity_eq_integral_toReal_smul hmeas
      (ae_of_all volume (fun _ => ENNReal.ofReal_lt_top)) (fun x => -Real.log (stateDensity x))]
  apply integral_congr_ae
  exact ae_of_all _ (fun x => by
    simp [ENNReal.toReal_ofReal (stateDensity_pos x).le, smul_eq_mul])

/-- Strict failure of the proposed bound, with entropy expressed against Liouville volume. -/
theorem arithmetic_bound_counterexample_liouville :
    uncertainty qObservable * uncertainty pObservable <
      (2 * Real.pi * Real.exp 1)⁻¹ *
        Real.exp (∫ x, -(stateDensity x * Real.log (stateDensity x))) *
        (∫ x, |poissonBracket qObservable pObservable x| ∂state) := by
  rw [← entropy_as_volume_integral]
  exact arithmetic_bound_counterexample

end

end ExpectedBracket

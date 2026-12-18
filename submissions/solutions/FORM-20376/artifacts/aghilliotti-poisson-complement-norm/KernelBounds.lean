import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Complex.Poisson
import Mathlib.Analysis.Complex.Harmonic.Poisson
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory Set
open scoped NNReal ENNReal

namespace PoissonComplement

variable {X : Type*} [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable def average (k : X × X → ℝ) (f : X → ℂ) (x : X) : ℂ :=
  ∫ y, k (x,y) • f y ∂μ

noncomputable def moment (p : ℝ) (f : X → ℂ) : ℝ :=
  ∫ x, ‖f x‖ ^ p ∂μ

omit [SecondCountableTopology X] in
private theorem continuous_average (k : X × X → ℝ) (f : X → ℂ)
    (hk : Continuous k) (hf : Continuous f) :
    Continuous (average μ k f) := by
  change Continuous (fun x => ∫ y, k (x,y) • f y ∂μ)
  simpa only [setIntegral_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun x y => k (x,y) • f y) (by fun_prop) isCompact_univ)

private theorem convex_norm_power (p : ℝ) (hp : 1 ≤ p) :
    ConvexOn ℝ (univ : Set ℂ) (fun x => ‖x‖ ^ p) := by
  have hset : (norm : ℂ → ℝ) '' (univ : Set ℂ) = Ici 0 := by
    ext x
    constructor
    · rintro ⟨z, -, rfl⟩
      exact norm_nonneg z
    · intro hx
      change 0 ≤ x at hx
      exact ⟨(x : ℂ), mem_univ _, by simpa using abs_of_nonneg hx⟩
  change ConvexOn ℝ univ ((fun t : ℝ => t ^ p) ∘ (norm : ℂ → ℝ))
  refine ConvexOn.comp (f := (norm : ℂ → ℝ)) ?_ convexOn_univ_norm ?_
  · rw [hset]
    exact convexOn_rpow hp
  · rw [hset]
    exact (Real.strictMonoOn_rpow_Ici_of_exponent_pos (lt_of_lt_of_le zero_lt_one hp)).monotoneOn

omit [CompactSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem integral_transport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (w : X → ℝ) (hw : Continuous w)
    (hwn : ∀ x, 0 ≤ w x) (g : X → E) :
    (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, w x • g x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.measurable.ennreal_ofReal
    (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards with x
  rw [ENNReal.toReal_ofReal (hwn x)]

omit [SecondCountableTopology X] [IsProbabilityMeasure μ] in
private theorem weighted_jensen (p : ℝ) (hp : 1 ≤ p)
    (w : X → ℝ) (F : X → ℂ) (hw : Continuous w) (hF : Continuous F)
    (hwn : ∀ x, 0 ≤ w x) (hmass : ∫ x, w x ∂μ = 1) :
    ‖∫ x, w x • F x ∂μ‖ ^ p ≤ ∫ x, w x * ‖F x‖ ^ p ∂μ := by
  let ρ := μ.withDensity (fun x => ENNReal.ofReal (w x))
  let : IsProbabilityMeasure ρ := by
    apply isProbabilityMeasure_iff_real.mpr
    simpa only [integral_const, smul_eq_mul, one_mul, mul_one, hmass] using
      integral_transport μ w hw hwn (fun _ => (1 : ℝ))
  have hnorm : Continuous (fun x : ℂ => ‖x‖ ^ p) := by
    exact continuous_norm.rpow_const (fun x => Or.inr (le_trans zero_le_one hp))
  have hj := (convex_norm_power p hp).map_integral_le (μ := ρ) hnorm.continuousOn
    isClosed_univ (Filter.Eventually.of_forall (fun _ => mem_univ _))
    (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hnorm.comp hF).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
  dsimp only [ρ, Function.comp_def] at hj
  rw [integral_transport μ w hw hwn, integral_transport μ w hw hwn] at hj
  simpa only [smul_eq_mul] using hj

/-- The second use of the same symmetric Markov kernel preserves the one-step
    conditional centering bound, with the precise constant. -/
theorem two_step_moment_bound
    (p D : ℝ) (hp : 1 ≤ p) (k : X × X → ℝ) (f : X → ℂ)
    (hk : Continuous k) (hf : Continuous f)
    (hkn : ∀ x, 0 ≤ k x)
    (hsym : ∀ x y, k (x,y) = k (y,x))
    (hmass : ∀ x, ∫ y, k (x,y) ∂μ = 1)
    (centered : ∀ x,
      (∫ y, k (x,y) * ‖f y - average μ k f x‖ ^ p ∂μ) ≤
      D * (∫ y, k (x,y) * ‖f y‖ ^ p ∂μ)) :
    moment μ p (fun x => f x - average μ k (average μ k f) x) ≤
      D * moment μ p f := by
  have hA := continuous_average μ k f hk hf
  have hAA := continuous_average μ k (average μ k f) hk hA
  have hpow (g : X → ℂ) (hg : Continuous g) : Continuous (fun x => ‖g x‖ ^ p) :=
    hg.norm.rpow_const (fun x => Or.inr (le_trans zero_le_one hp))
  let G : X × X → ℝ := fun q => k (q.1,q.2) * ‖f q.2 - average μ k f q.1‖ ^ p
  let F : X × X → ℝ := fun q => k (q.1,q.2) * ‖f q.2‖ ^ p
  have hG : Continuous G := hk.mul
    (((hf.comp continuous_snd).sub (hA.comp continuous_fst)).norm.rpow_const
      (fun _ => Or.inr (le_trans zero_le_one hp)))
  have hF : Continuous F := hk.mul ((hpow f hf).comp continuous_snd)
  have hIG : Integrable G (μ.prod μ) :=
    hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hIF : Integrable F (μ.prod μ) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj (y : X) : ‖f y - average μ k (average μ k f) y‖ ^ p ≤ ∫ z, G (z,y) ∂μ := by
    have hsum : (∫ z, k (y,z) • (f y - average μ k f z) ∂μ) =
        f y - average μ k (average μ k f) y := by
      simp only [smul_sub]
      rw [integral_sub, integral_smul_const, hmass, one_smul, average]
      · exact (show Continuous (fun z => k (y,z) • f y) by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      · exact (show Continuous (fun z => k (y,z) • average μ k f z) by fun_prop).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    have hjensen := weighted_jensen μ p hp (fun z => k (y,z)) (fun z => f y - average μ k f z)
        (by fun_prop) (by fun_prop) (fun _ => hkn _) (hmass y)
    rw [hsum] at hjensen
    simpa only [G, hsym y] using hjensen
  calc
    _ ≤ ∫ y, ∫ z, G (z,y) ∂μ ∂μ := integral_mono
      ((hpow _ (hf.sub hAA)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      hIG.integral_prod_right hj
    _ = ∫ z, ∫ y, G (z,y) ∂μ ∂μ := by
      rw [← integral_prod_symm G hIG, integral_prod G hIG]
    _ ≤ ∫ z, D * (∫ y, F (z,y) ∂μ) ∂μ :=
      integral_mono hIG.integral_prod_left (hIF.integral_prod_left.const_mul D) centered
    _ = D * moment μ p f := by
      rw [integral_const_mul, ← integral_prod F hIF, integral_prod_symm F hIF]
      congr 1
      apply integral_congr_ae
      filter_upwards with y
      simp_rw [F, hsym _ y, integral_mul_const, hmass, one_mul]

/-- If each conditional law is transported from the original measure by a map
    preserving the test class, the two-step bound uses the original centering
    constant. -/
theorem transport_moment_bound
    (p D : ℝ) (hp : 1 ≤ p) (k : X × X → ℝ) (f : X → ℂ)
    (hk : Continuous k) (hf : Continuous f)
    (hkn : ∀ x, 0 ≤ k x)
    (hsym : ∀ x y, k (x,y) = k (y,x))
    (hmass : ∀ x, ∫ y, k (x,y) ∂μ = 1)
    (φ : X → X → X) (hφ : ∀ x, Continuous (φ x))
    (transport : ∀ x, Measure.map (φ x) μ =
      μ.withDensity (fun y => ENNReal.ofReal (k (x,y))))
    (bound : ∀ x,
      moment μ p (fun y => f (φ x y) - ∫ z, f (φ x z) ∂μ) ≤
        D * moment μ p (fun y => f (φ x y))) :
    moment μ p (fun x => f x - average μ k (average μ k f) x) ≤
      D * moment μ p f := by
  apply two_step_moment_bound μ p D hp k f hk hf hkn hsym hmass
  intro x
  have hmassFor {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      (g : X → E) (hg : Continuous g) :
      (∫ y, g (φ x y) ∂μ) = ∫ y, k (x,y) • g y ∂μ := by
    rw [← integral_map (hφ x).measurable.aemeasurable hg.aestronglyMeasurable,
      transport x]
    exact integral_transport μ (fun y => k (x,y)) (by fun_prop) (fun _ => hkn _) g
  have hmean : (∫ z, f (φ x z) ∂μ) = average μ k f x := hmassFor f hf
  have hpow (g : X → ℂ) (hg : Continuous g) :
      Continuous (fun y => ‖g y‖ ^ p) :=
    hg.norm.rpow_const (fun _ => Or.inr (le_trans zero_le_one hp))
  have h := bound x
  rw [hmean] at h
  unfold moment at h
  rw [hmassFor (fun y => ‖f y - average μ k f x‖ ^ p) (hpow _ (hf.sub continuous_const)),
    hmassFor (fun y => ‖f y‖ ^ p) (hpow _ hf)] at h
  exact h

omit [CompactSpace X] [SecondCountableTopology X] [IsProbabilityMeasure μ] in
/-- Lower bound from a family of measure-preserving dilations. The input
    operator acts on each dilation by the correspondingly dilated comparison
    operator, whose centered moments converge to the zero-radius ones. -/
theorem dilution_moment_bound
    (p D : ℝ) (operator : (X → ℂ) → (X → ℂ)) (test : Set (X → ℂ))
    (φ : ℕ → X → X) (hφ : ∀ n, MeasurePreserving (φ n) μ μ)
    (compare : ℕ → (X → ℂ) → (X → ℂ))
    (admissible : ∀ f ∈ test, ∀ n, f ∘ φ n ∈ test)
    (regular : ∀ f ∈ test, Continuous f ∧ ∀ n, Continuous (compare n f))
    (intertwine : ∀ f ∈ test, ∀ n, operator (f ∘ φ n) = compare n f ∘ φ n)
    (lim : ∀ f ∈ test,
      Filter.Tendsto (fun n => moment μ p (f - compare n f)) Filter.atTop
        (nhds (moment μ p (fun x => f x - ∫ y, f y ∂μ))))
    (bound : ∀ f ∈ test, moment μ p (f - operator f) ≤ D * moment μ p f) :
    ∀ f ∈ test, moment μ p (fun x => f x - ∫ y, f y ∂μ) ≤ D * moment μ p f := by
  intro f hf
  have hpull (g : X → ℂ) (hg : Continuous g) (n : ℕ) :
      moment μ p (g ∘ φ n) = moment μ p g := by
    unfold moment
    change (∫ x, (fun y => ‖g y‖ ^ p) (φ n x) ∂μ) = ∫ x, ‖g x‖ ^ p ∂μ
    have hm : AEStronglyMeasurable (fun x => ‖g x‖ ^ p) μ :=
      (hg.norm.measurable.pow_const p).aestronglyMeasurable
    have hm' : AEStronglyMeasurable (fun x => ‖g x‖ ^ p) (Measure.map (φ n) μ) := by
      rwa [(hφ n).map_eq]
    rw [← integral_map (hφ n).measurable.aemeasurable hm', (hφ n).map_eq]
  apply le_of_tendsto_of_tendsto' (lim f hf) tendsto_const_nhds
  intro n
  have h := bound (f ∘ φ n) (admissible f hf n)
  rw [intertwine f hf n, hpull f (regular f hf).1 n] at h
  rw [show f ∘ φ n - compare n f ∘ φ n = (f - compare n f) ∘ φ n by rfl,
    hpull _ ((regular f hf).1.sub ((regular f hf).2 n)) n] at h
  exact h

end PoissonComplement

namespace PoissonComplement

open scoped Real ComplexConjugate
open InnerProductSpace

abbrev UnitArgument := AddCircle (2 * Real.pi)

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable abbrev arclength : Measure UnitArgument := AddCircle.haarAddCircle

noncomputable def point (x : UnitArgument) : ℂ := x.toCircle

@[simp] theorem norm_point (x : UnitArgument) : ‖point x‖ = 1 := Circle.norm_coe _

private theorem circle_average_arclength {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℂ → E) : (∫ x, f (point x) ∂arclength) = Real.circleAverage f 0 1 := by
  rw [AddCircle.integral_haarAddCircle,
    ← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0, Real.circleAverage_def]
  congr 1
  rw [zero_add]
  congr 1
  funext x
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  simp [point, AddCircle.toCircle_apply_mk, hπ, Circle.coe_exp, circleMap]

noncomputable def kernel (s : ℝ) (q : UnitArgument × UnitArgument) : ℝ :=
  poissonKernel 0 ((s : ℂ) * point q.1) (point q.2)

private theorem radius_mem (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x : UnitArgument) :
    (s : ℂ) * point x ∈ Metric.ball 0 1 := by
  rw [Metric.mem_ball, dist_zero_right, norm_mul, norm_point, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]
  exact hs'

theorem kernel_mass (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x : UnitArgument) :
    (∫ y, kernel s (x,y) ∂arclength) = 1 := by
  have hd : HarmonicOnNhd (fun _ : ℂ => (1 : ℝ)) (Metric.closedBall 0 1) :=
    harmonicOnNhd_const 1
  have hk := hd.circleAverage_poissonKernel_smul (radius_mem s hs hs' x)
  rw [← circle_average_arclength] at hk
  simpa [kernel, Pi.smul_apply, smul_eq_mul] using hk

/-- The normalized circle Poisson kernels compose at the product radius. -/
theorem kernel_square (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x y : UnitArgument) :
    (∫ z, kernel s (x,z) * kernel s (z,y) ∂arclength) =
      kernel (s * s) (x,y) := by
  let G : ℂ → ℂ := fun z => (point y + (s : ℂ) * z) / (point y - (s : ℂ) * z)
  have hG : HarmonicOnNhd (fun z => (G z).re) (Metric.closedBall 0 1) := by
    intro z hz
    have hnz : point y - (s : ℂ) * z ≠ 0 := by
      intro he
      have he' := congrArg norm (sub_eq_zero.mp he)
      rw [norm_point, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs] at he'
      have hz' : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      nlinarith [mul_nonneg hs (sub_nonneg.mpr hz')]
    apply AnalyticAt.harmonicAt_re
    unfold G
    fun_prop
  have hel := hG.circleAverage_poissonKernel_smul (radius_mem s hs hs' x)
  rw [← circle_average_arclength] at hel
  simp only [G, smul_eq_mul, Pi.mul_apply] at hel
  simp only [kernel, poissonKernel_eq_re_herglotzRieszKernel, Function.comp_apply,
    herglotzRieszKernel_def, sub_zero, Complex.ofReal_mul, mul_assoc] at *
  exact hel

theorem kernel_nonnegative (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) :
    ∀ q, 0 ≤ kernel s q := by
  rintro ⟨x,y⟩
  unfold kernel
  rw [poissonKernel_def]
  simp only [sub_zero, norm_point, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs, mul_one, one_pow]
  exact div_nonneg (by nlinarith [sq_nonneg (s - 1)]) (sq_nonneg _)

private theorem point_continuous : Continuous point :=
  continuous_subtype_val.comp AddCircle.continuous_toCircle

private theorem scaled_sub_ne_zero (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x y : UnitArgument) :
    point y - (s : ℂ) * point x ≠ 0 := by
  intro he
  have he' := congrArg norm (sub_eq_zero.mp he)
  rw [norm_point, norm_mul, norm_point, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg hs] at he'
  exact hs'.ne he'.symm

theorem kernel_continuous (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) : Continuous (kernel s) := by
  unfold kernel
  simp only [poissonKernel_def, sub_zero, norm_point, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs, mul_one, one_pow]
  have hp := point_continuous
  have hden : Continuous (fun q : UnitArgument × UnitArgument =>
      ‖point q.2 - (s : ℂ) * point q.1‖ ^ (2 : ℕ)) := by
    exact (((hp.comp continuous_snd).sub (continuous_const.mul
      (hp.comp continuous_fst))).norm).pow 2
  exact continuous_const.div hden
    (fun q => pow_ne_zero 2 (norm_ne_zero_iff.mpr (scaled_sub_ne_zero s hs hs' q.1 q.2)))

theorem kernel_symmetric (s : ℝ) (hs : 0 ≤ s) (x y : UnitArgument) :
    kernel s (x,y) = kernel s (y,x) := by
  simp only [kernel, poissonKernel_def, sub_zero, norm_point, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs, mul_one, one_pow]
  have hx : point x * conj (point x) = 1 := by
    simpa using Complex.mul_conj' (point x)
  have hy : point y * conj (point y) = 1 := by
    simpa using Complex.mul_conj' (point y)
  have he : (point x * point y) * conj (point y - (s : ℂ) * point x) =
      point x - (s : ℂ) * point y := by
    simp only [map_sub, map_mul, Complex.conj_ofReal, mul_sub]
    calc
      point x * point y * conj (point y) -
          point x * point y * ((s : ℂ) * conj (point x)) =
        point x * (point y * conj (point y)) -
          (s : ℂ) * point y * (point x * conj (point x)) := by ring
      _ = _ := by rw [hx, hy, mul_one, mul_one]
  have hn := congrArg norm he
  simp only [norm_mul, norm_point, one_mul, Complex.norm_conj] at hn
  rw [hn]

noncomputable def poisson (s : ℝ) (f : UnitArgument → ℂ) : UnitArgument → ℂ :=
  average arclength (kernel s) f

/-- Poisson convolution at radius zero is the constant arclength mean. -/
theorem poisson_zero (f : UnitArgument → ℂ) (x : UnitArgument) :
    poisson 0 f x = ∫ y, f y ∂arclength := by
  simp [poisson, average, kernel, poissonKernel_def]

theorem poisson_zero_fun (f : UnitArgument → ℂ) :
    poisson 0 f = fun _ => ∫ y, f y ∂arclength :=
  funext (poisson_zero f)

/-- Composition of two identical Poisson averages at positive radius. -/
theorem poisson_square (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (f : UnitArgument → ℂ) (hf : Continuous f) :
    poisson s (poisson s f) = poisson (s * s) f := by
  funext x
  let F : UnitArgument × UnitArgument → ℂ :=
    fun q => (kernel s (x,q.1) * kernel s (q.1,q.2)) • f q.2
  have hk := kernel_continuous s hs hs'
  have hF : Continuous F := by unfold F; fun_prop
  have iF : Integrable F (arclength.prod arclength) :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hleft (z : UnitArgument) :
      kernel s (x,z) • poisson s f z = ∫ y, F (z,y) ∂arclength := by
    change kernel s (x,z) • (∫ y, kernel s (z,y) • f y ∂arclength) = _
    rw [← integral_smul]
    simp_rw [F, mul_smul]
  have hright (y : UnitArgument) :
      (∫ z, F (z,y) ∂arclength) = kernel (s*s) (x,y) • f y := by
    change (∫ z, (kernel s (x,z) * kernel s (z,y)) • f y ∂arclength) = _
    rw [integral_smul_const, kernel_square s hs hs']
  change (∫ z, kernel s (x,z) • poisson s f z ∂arclength) =
    ∫ y, kernel (s*s) (x,y) • f y ∂arclength
  simp_rw [hleft]
  rw [← integral_prod F iF, integral_prod_symm F iF]
  simp_rw [hright]

/-- The two-step bound specializes to the actual Poisson convolution. -/
theorem poisson_upper_from_transport (s p D : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (hp : 1 ≤ p)
    (f : UnitArgument → ℂ) (hf : Continuous f)
    (φ : UnitArgument → UnitArgument → UnitArgument) (hφ : ∀ x, Continuous (φ x))
    (transport : ∀ x, Measure.map (φ x) arclength =
      arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y))))
    (bound : ∀ x, moment arclength p (fun y => f (φ x y) - ∫ z, f (φ x z) ∂arclength) ≤
      D * moment arclength p (fun y => f (φ x y))) :
    moment arclength p (fun x => f x - poisson (s*s) f x) ≤ D * moment arclength p f := by
  rw [← poisson_square s hs hs' f hf]
  exact transport_moment_bound arclength p D hp _ f (kernel_continuous s hs hs') hf
    (kernel_nonnegative s hs hs') (kernel_symmetric s hs) (kernel_mass s hs hs')
    φ hφ transport bound

theorem poisson_monomial (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (n : ℕ) (x : UnitArgument) :
    poisson s (fun y => point y ^ n) x = (s : ℂ)^n * point x ^ n := by
  have hd : DiffContOnCl ℂ (fun z : ℂ => z ^ n) (Metric.ball 0 1) :=
    (differentiable_id.pow n).diffContOnCl
  have hk := hd.circleAverage_poissonKernel_smul (radius_mem s hs hs' x)
  rw [← circle_average_arclength, mul_pow] at hk
  exact hk

noncomputable def diskMobius (a z : ℂ) : ℂ := (z + a) / (1 + conj a * z)

private theorem mobius_denominator (a z : ℂ) (ha : ‖a‖ < 1) (hz : ‖z‖ ≤ 1) :
    1 + conj a * z ≠ 0 := by
  intro h
  have he : conj a * z = (-1 : ℂ) := by linear_combination h
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_conj, norm_neg, norm_one] at hn
  nlinarith [mul_nonneg (norm_nonneg a) (sub_nonneg.mpr hz)]

private theorem mobius_norm (a : ℂ) (ha : ‖a‖ < 1) (y : UnitArgument) :
    ‖diskMobius a (point y)‖ = 1 := by
  have hunit : conj (point y) * point y = 1 := by
    simpa [mul_comm] using Complex.mul_conj' (point y)
  have he : conj (point y + a) * point y = 1 + conj a * point y := by
    simp only [map_add, add_mul, hunit]
  have hn := congrArg norm he
  simp only [norm_mul, Complex.norm_conj, norm_point, mul_one] at hn
  rw [diskMobius, norm_div, hn, div_self]
  exact norm_ne_zero_iff.mpr (mobius_denominator a (point y) ha (by simp))

private noncomputable def unitCoords : UnitArgument ≃ₜ Circle :=
  AddCircle.homeomorphCircle (by positivity)

private theorem mobius_on_circle (a : ℂ) (ha : ‖a‖ < 1) (y : UnitArgument) :
    diskMobius a (point y) ∈ Submonoid.unitSphere ℂ := by
  change diskMobius a (point y) ∈ Metric.sphere (0 : ℂ) 1
  rw [Metric.mem_sphere, dist_zero_right]
  exact mobius_norm a ha y

noncomputable def boundaryMobius (a : ℂ) (ha : ‖a‖ < 1) (y : UnitArgument) : UnitArgument :=
  unitCoords.symm ⟨diskMobius a (point y), mobius_on_circle a ha y⟩

private theorem mobius_point (a : ℂ) (ha : ‖a‖ < 1) (y : UnitArgument) :
    point (boundaryMobius a ha y) = diskMobius a (point y) := by
  have h := congrArg (fun w : Circle => (w : ℂ)) (unitCoords.apply_symm_apply
    ⟨diskMobius a (point y), mobius_on_circle a ha y⟩)
  simpa [point, boundaryMobius, unitCoords, AddCircle.homeomorphCircle_apply] using h

theorem boundaryMobius_continuous (a : ℂ) (ha : ‖a‖ < 1) : Continuous (boundaryMobius a ha) := by
  apply unitCoords.symm.continuous.comp
  apply Continuous.subtype_mk
  unfold diskMobius
  have hp := point_continuous
  exact (hp.add continuous_const).div (continuous_const.add (continuous_const.mul hp))
    (fun y => mobius_denominator a (point y) ha (by simp))

private theorem mobius_average_pow (a : ℂ) (ha : ‖a‖ < 1) (n : ℕ) :
    (∫ y, point (boundaryMobius a ha y) ^ n ∂arclength) = a ^ n := by
  simp_rw [mobius_point]
  rw [circle_average_arclength (fun z => diskMobius a z ^ n)]
  have hd : DiffContOnCl ℂ (fun z => diskMobius a z ^ n) (Metric.ball 0 |(1 : ℝ)|) := by
    apply DifferentiableOn.diffContOnCl
    rw [abs_one, closure_ball 0 one_ne_zero]
    intro z hz
    have hnz := mobius_denominator a z ha (by simpa [Metric.mem_closedBall, dist_zero_right] using hz)
    apply DifferentiableAt.differentiableWithinAt
    unfold diskMobius
    fun_prop
  simpa [diskMobius] using hd.circleAverage

private noncomputable def integralCLM (ν : Measure UnitArgument) [IsProbabilityMeasure ν] :
    C(UnitArgument, ℂ) →L[ℂ] ℂ := by
  let L : C(UnitArgument, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x ∂ν
      map_add' := fun f g => integral_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun c f => integral_smul c f }
  refine L.mkContinuous 1 (fun f => ?_)
  change ‖∫ x, f x ∂ν‖ ≤ 1 * ‖f‖
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := ‖f‖)
    (Filter.Eventually.of_forall f.norm_coe_le_norm)
  simpa only [probReal_univ, mul_one, one_mul] using h

private lemma integralCLM_apply (ν : Measure UnitArgument) [IsProbabilityMeasure ν]
    (f : C(UnitArgument, ℂ)) : integralCLM ν f = ∫ x, f x ∂ν := rfl

private theorem arclengthKernel_prob (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x : UnitArgument) :
    IsProbabilityMeasure (arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y)))) := by
  apply isProbabilityMeasure_iff_real.mpr
  have hk := kernel_continuous s hs hs'
  simpa only [integral_const, smul_eq_mul, one_mul, mul_one, kernel_mass s hs hs' x] using
    integral_transport arclength (fun y => kernel s (x,y)) (by fun_prop)
      (fun _ => kernel_nonnegative s hs hs' _) (fun _ => (1 : ℝ))

private theorem norm_radius_point (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x : UnitArgument) :
    ‖(s : ℂ) * point x‖ < 1 := by
  simpa [Metric.mem_ball, dist_zero_right] using radius_mem s hs hs' x

private theorem probability_determined_by_monomials (ν ρ : Measure UnitArgument)
    [IsProbabilityMeasure ν] [IsProbabilityMeasure ρ]
    (hpow : ∀ n : ℕ, (∫ y, point y ^ n ∂ν) = ∫ y, point y ^ n ∂ρ) : ν = ρ := by
  have hnat (n : ℕ) : (∫ y, fourier (n : ℤ) y ∂ν) = ∫ y, fourier (n : ℤ) y ∂ρ := by
    simpa only [fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, point]
      using hpow n
  have hfourier (i : ℤ) : integralCLM ν (fourier i) = integralCLM ρ (fourier i) := by
    simp only [integralCLM_apply]
    cases i with
    | ofNat n => exact hnat n
    | negSucc n =>
      change (∫ y, fourier (-(↑(n + 1) : ℤ)) y ∂ν) =
        ∫ y, fourier (-(↑(n + 1) : ℤ)) y ∂ρ
      simp_rw [fourier_neg, integral_conj, hnat]
  let Lν := integralCLM ν
  let Lρ := integralCLM ρ
  let V := Submodule.span ℂ (Set.range (fourier (T := 2 * Real.pi)))
  have hspan (f : C(UnitArgument, ℂ)) (hf : f ∈ V) : Lν f = Lρ f := by
    refine Submodule.span_induction (p := fun f _ => Lν f = Lρ f) ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, rfl⟩
      exact hfourier i
    · simp
    · intro g h _ _ hg hh
      rw [map_add, map_add, hg, hh]
    · intro c g _ hg
      rw [map_smul, map_smul, hg]
  have hdense : Dense (V : Set C(UnitArgument, ℂ)) := by
    rw [dense_iff_closure_eq, ← Submodule.topologicalClosure_coe, show V.topologicalClosure = ⊤ from
      span_fourier_closure_eq_top, Submodule.top_coe]
  have hlin : (Lν : C(UnitArgument, ℂ) → ℂ) = Lρ :=
    Lν.continuous.ext_on hdense Lρ.continuous hspan
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  have htest := congrFun hlin ⟨fun y => (f y : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hre (μ : Measure UnitArgument) [IsFiniteMeasure μ] :
      (∫ y, (f y : ℂ) ∂μ).re = ∫ y, f y ∂μ := by
    calc
      _ = ∫ y, Complex.reCLM (f y : ℂ) ∂μ :=
        (Complex.reCLM.integral_comp_comm
          ((Complex.continuous_ofReal.comp f.continuous).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))).symm
      _ = _ := by simp
  change (∫ y, (f y : ℂ) ∂ν) = ∫ y, (f y : ℂ) ∂ρ at htest
  simpa only [hre] using congrArg Complex.re htest

/-- The pushforward of normalized arclength under the boundary Möbius map
    is exactly the Poisson-kernel probability measure. -/
theorem poisson_transport (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (x : UnitArgument) :
    Measure.map (boundaryMobius ((s : ℂ) * point x) (norm_radius_point s hs hs' x)) arclength =
      arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y))) := by
  let a : ℂ := (s : ℂ) * point x
  have ha : ‖a‖ < 1 := norm_radius_point s hs hs' x
  let φ := boundaryMobius a ha
  have hφ := boundaryMobius_continuous a ha
  let ν := Measure.map φ arclength
  let ρ := arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y)))
  let : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  let : IsProbabilityMeasure ρ := arclengthKernel_prob s hs hs' x
  have hpow (n : ℕ) :
      (∫ y, point y ^ n ∂ν) = ∫ y, point y ^ n ∂ρ := by
    have hpoint := point_continuous
    have hk := kernel_continuous s hs hs'
    rw [show (∫ y, point y ^ n ∂ν) = ∫ y, point (φ y) ^ n ∂arclength from
          integral_map hφ.measurable.aemeasurable (hpoint.pow n).aestronglyMeasurable,
      mobius_average_pow a ha, integral_transport arclength (fun y => kernel s (x,y))
        (by fun_prop) (fun _ => kernel_nonnegative s hs hs' _)]
    change a ^ n = poisson s (fun y => point y ^ n) x
    rw [poisson_monomial s hs hs', show a ^ n = ((s : ℂ)^n * point x ^ n) by exact mul_pow _ _ _]
  exact probability_determined_by_monomials ν ρ hpow

#print axioms poisson_transport

/-- A constant bounding the centered p-th moment of all continuous circle
    functions also bounds their Poisson complements, with no loss. -/
theorem poisson_upper (r p D : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hp : 1 ≤ p)
    (centered : ∀ f : UnitArgument → ℂ, Continuous f →
      moment arclength p (fun x => f x - ∫ y, f y ∂arclength) ≤ D * moment arclength p f)
    (f : UnitArgument → ℂ) (hf : Continuous f) :
    moment arclength p (fun x => f x - poisson r f x) ≤ D * moment arclength p f := by
  let s := Real.sqrt r
  have hs : 0 ≤ s := Real.sqrt_nonneg r
  have hs' : s < 1 := (Real.sqrt_lt' (by positivity)).mpr (by simpa using hr')
  have he : s*s = r := Real.mul_self_sqrt hr
  rw [← he]
  let φ := fun x => boundaryMobius ((s : ℂ) * point x) (norm_radius_point s hs hs' x)
  apply poisson_upper_from_transport s p D hs hs' hp f hf φ
  · intro x
    exact boundaryMobius_continuous _ _
  · intro x
    exact poisson_transport s hs hs' x
  · intro x
    exact centered _ (hf.comp (boundaryMobius_continuous _ _))

#print axioms poisson_upper

private theorem poisson_as_integral (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (f : UnitArgument → ℂ) (x : UnitArgument) :
    poisson s f x = ∫ y, f y ∂arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y))) := by
  have hk := kernel_continuous s hs hs'
  exact (integral_transport arclength (fun y => kernel s (x,y)) (by fun_prop)
    (fun _ => kernel_nonnegative s hs hs' _) f).symm

private theorem point_nsmul (m : ℕ) (x : UnitArgument) :
    point (m • x) = point x ^ m := by simp [point, AddCircle.toCircle_nsmul]

/-- The m-fold covering of the unit circle intertwines Poisson convolution
    with the m-th power of the radius. -/
theorem poisson_dilate (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1)
    (m : ℕ) (hm : m ≠ 0) (f : UnitArgument → ℂ) (hf : Continuous f) :
    poisson s (fun y => f (m • y)) = fun x => poisson (s^m) f (m • x) := by
  funext x
  let κ := arclength.withDensity (fun y => ENNReal.ofReal (kernel s (x,y)))
  let κ' := arclength.withDensity (fun y => ENNReal.ofReal (kernel (s^m) (m • x,y)))
  have hsp : 0 ≤ s^m := pow_nonneg hs m
  have hsp' : s^m < 1 := pow_lt_one₀ hs hs' hm
  let : IsProbabilityMeasure κ := arclengthKernel_prob s hs hs' x
  let : IsProbabilityMeasure κ' := arclengthKernel_prob _ hsp hsp' _
  let φ : UnitArgument → UnitArgument := fun y => m • y
  have hφ : Continuous φ := continuous_nsmul m
  let : IsProbabilityMeasure (Measure.map φ κ) := inferInstance
  have hpush : Measure.map φ κ = κ' := by
    apply probability_determined_by_monomials
    intro j
    have hp := point_continuous
    have hJ : AEStronglyMeasurable (fun y => point y ^ j) (Measure.map φ κ) :=
      (hp.pow j).aestronglyMeasurable
    rw [integral_map hφ.measurable.aemeasurable hJ]
    simp_rw [φ, point_nsmul, ← pow_mul]
    rw [← poisson_as_integral s hs hs', ← poisson_as_integral _ hsp hsp',
      poisson_monomial s hs hs', poisson_monomial _ hsp hsp', point_nsmul]
    simp only [Complex.ofReal_pow, ← pow_mul]
  rw [poisson_as_integral s hs hs', poisson_as_integral _ hsp hsp']
  change (∫ z, f (φ z) ∂κ) = ∫ z, f z ∂κ'
  rw [← integral_map hφ.measurable.aemeasurable hf.aestronglyMeasurable, hpush]

set_option maxHeartbeats 700000 in
private theorem poisson_moment_limit (s p : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (hp : 1 ≤ p)
    (f : UnitArgument → ℂ) (hf : Continuous f) :
    Filter.Tendsto (fun n : ℕ => moment arclength p (f - poisson (s^(n+1)) f)) Filter.atTop
      (nhds (moment arclength p (fun x => f x - ∫ y, f y ∂arclength))) := by
  let R := Set.Icc (0 : ℝ) s
  let : CompactSpace R := isCompact_iff_compactSpace.mp isCompact_Icc
  let q0 : R := ⟨0, ⟨le_rfl, hs⟩⟩
  let qn (n : ℕ) : R := ⟨s^(n+1), pow_nonneg hs _, by
    rw [pow_succ]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (pow_le_one₀ hs hs'.le (n := n)) hs⟩
  let K (b : (R × UnitArgument) × UnitArgument) : ℝ :=
    kernel b.1.1.1 (b.1.2, b.2)
  have hK : Continuous K := by
    have hpnt := point_continuous
    have hc : Continuous (fun b : (R × UnitArgument) × UnitArgument => (b.1.1.1 : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_subtype_val.comp
        (continuous_fst.comp continuous_fst))
    unfold K kernel
    simp only [poissonKernel_def, sub_zero, norm_point, one_pow]
    have hn : Continuous (fun b : (R × UnitArgument) × UnitArgument =>
        1 - ‖(b.1.1.1 : ℂ) * point b.1.2‖ ^ (2 : ℕ)) :=
      continuous_const.sub ((hc.mul (hpnt.comp (continuous_snd.comp continuous_fst))).norm.pow 2)
    have hd : Continuous (fun b : (R × UnitArgument) × UnitArgument =>
        ‖point b.2 - (b.1.1.1 : ℂ) * point b.1.2‖ ^ (2 : ℕ)) :=
      (((hpnt.comp continuous_snd).sub (hc.mul
        (hpnt.comp (continuous_snd.comp continuous_fst)))).norm).pow 2
    exact hn.div hd (fun b => pow_ne_zero 2 (norm_ne_zero_iff.mpr
      (scaled_sub_ne_zero _ b.1.1.2.1 (b.1.1.2.2.trans_lt hs') _ _)))
  have hP : Continuous (fun b : R × UnitArgument => poisson b.1.1 f b.2) := by
    change Continuous (fun b : R × UnitArgument => ∫ y, K (b,y) • f y ∂arclength)
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := arclength)
        (f := fun b y => K (b,y) • f y) (by fun_prop) isCompact_univ)
  let A : R × UnitArgument → ℝ := fun b => ‖f b.2 - poisson b.1.1 f b.2‖ ^ p
  have hA : Continuous A := by
    have hF : Continuous (fun b : R × UnitArgument => f b.2) := hf.comp continuous_snd
    have hSub : Continuous (fun b : R × UnitArgument => f b.2 - poisson b.1.1 f b.2) :=
      hF.sub hP
    exact hSub.norm.rpow_const (fun _ => Or.inr (le_trans zero_le_one hp))
  have hM : Continuous (fun b : R => moment arclength p (f - poisson b.1 f)) := by
    change Continuous (fun b : R => ∫ x, A (b,x) ∂arclength)
    simpa only [setIntegral_univ] using
      (continuous_parametric_integral_of_continuous (μ := arclength)
        (f := fun b x => A (b,x)) hA isCompact_univ)
  have hq : Filter.Tendsto qn Filter.atTop (nhds q0) :=
    tendsto_subtype_rng.mpr ((tendsto_pow_atTop_nhds_zero_of_lt_one hs hs').comp
      (Filter.tendsto_add_atTop_nat 1))
  have h := (hM.tendsto q0).comp hq
  have heq : (f - (fun _ => ∫ y, f y ∂arclength)) =
      (fun x => f x - ∫ y, f y ∂arclength) := funext (fun _ => rfl)
  simpa only [Function.comp_def, qn, q0, poisson_zero_fun, heq] using h

private theorem circle_dilate_preserving (m : ℕ) (hm : m ≠ 0) :
    MeasurePreserving (fun y : UnitArgument => m • y) arclength arclength := by
  have h : (m : ℤ) ≠ 0 := by exact_mod_cast hm
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul arclength h

/-- The sets of all admissible p-th moment bounds for the mean complement
    and any fixed-radius Poisson complement are equal on continuous data. -/
theorem poisson_exact_moment_bound (r p D : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hp : 1 ≤ p) :
    (∀ f : UnitArgument → ℂ, Continuous f →
      moment arclength p (f - poisson r f) ≤ D * moment arclength p f) ↔
    (∀ f : UnitArgument → ℂ, Continuous f →
      moment arclength p (f - poisson 0 f) ≤ D * moment arclength p f) := by
  constructor
  · intro bound f hf
    rw [poisson_zero_fun]
    let test : Set (UnitArgument → ℂ) := {g | Continuous g}
    have hpull (n : ℕ) := circle_dilate_preserving (n+1) (Nat.succ_ne_zero n)
    apply dilution_moment_bound arclength p D (poisson r) test
      (fun n x => (n+1) • x) hpull (fun n => poisson (r^(n+1))) _ _ _ _ _ f hf
    · intro g hg n
      exact hg.comp (continuous_nsmul _)
    · intro g hg
      refine ⟨hg, fun n => ?_⟩
      exact continuous_average arclength _ _ (kernel_continuous _ (pow_nonneg hr _)
        (pow_lt_one₀ hr hr' (Nat.succ_ne_zero n))) hg
    · intro g hg n
      exact poisson_dilate r hr hr' (n+1) (Nat.succ_ne_zero n) g hg
    · intro g hg
      exact poisson_moment_limit r p hr hr' hp g hg
    · exact bound
  · intro bound f hf
    apply poisson_upper r p D hr hr' hp _ f hf
    intro g hg
    have heq : (g - (fun _ => ∫ y, g y ∂arclength)) =
        (fun x => g x - ∫ y, g y ∂arclength) := funext (fun _ => rfl)
    simpa only [poisson_zero_fun, heq] using bound g hg

#print axioms poisson_exact_moment_bound

section Norms

variable (p : ℝ≥0) [Fact (1 ≤ (p : ℝ≥0∞))]

noncomputable abbrev CircleLp := Lp ℂ (p : ℝ≥0∞) arclength

noncomputable abbrev testToLp : C(UnitArgument, ℂ) →L[ℂ] CircleLp p :=
  ContinuousMap.toLp (p : ℝ≥0∞) arclength ℂ

private theorem test_dense : DenseRange (testToLp p) :=
  ContinuousMap.toLp_denseRange _ arclength ℂ ENNReal.coe_ne_top

private theorem p_positive : 0 < (p : ℝ) := by
  have h : (1 : ℝ≥0∞) ≤ p := Fact.out
  exact lt_of_lt_of_le zero_lt_one (by exact_mod_cast h)

private theorem moment_eq_norm_power (f : C(UnitArgument, ℂ)) :
    moment arclength (p : ℝ) f = ‖testToLp p f‖ ^ (p : ℝ) := by
  have hp := p_positive p
  have h := ContinuousMap.coeFn_toLp (E := ℂ) arclength (p := (p : ℝ≥0∞)) (𝕜 := ℂ) f
  rw [Lp.norm_def, eLpNorm_congr_ae h, toReal_eLpNorm,
    lpNorm_nnreal_eq_integral_norm_rpow (show p ≠ 0 by exact_mod_cast hp.ne')
      f.continuous.aestronglyMeasurable,
    ← Real.rpow_mul (integral_nonneg (fun x => Real.rpow_nonneg (norm_nonneg _) _)),
    inv_mul_cancel₀ hp.ne', Real.rpow_one, moment]

noncomputable def continuousPoisson (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    C(UnitArgument, ℂ) →ₗ[ℂ] C(UnitArgument, ℂ) where
  toFun f := ⟨poisson r f, continuous_average arclength _ _ (kernel_continuous r hr hr') f.continuous⟩
  map_add' f g := by
    ext x
    change (∫ y, kernel r (x,y) • (f y + g y) ∂arclength) =
      (∫ y, kernel r (x,y) • f y ∂arclength) + ∫ y, kernel r (x,y) • g y ∂arclength
    simp only [smul_add]
    have hk := kernel_continuous r hr hr'
    rw [integral_add]
    · exact (show Continuous (fun y => kernel r (x,y) • f y) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    · exact (show Continuous (fun y => kernel r (x,y) • g y) by fun_prop).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  map_smul' c f := by
    ext x
    change (∫ y, kernel r (x,y) • (c • f y) ∂arclength) =
      c • ∫ y, kernel r (x,y) • f y ∂arclength
    simp_rw [smul_comm (kernel r (x,_)) c (f _), integral_smul]

noncomputable def testComplement (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    C(UnitArgument, ℂ) →ₗ[ℂ] CircleLp p :=
  (testToLp p).toLinearMap.comp (LinearMap.id - continuousPoisson r hr hr')

/-- On finite-measure Lp, the Poisson complement is the continuous extension
    of its convolution formula on the dense space of continuous functions. -/
noncomputable def lpPoissonComplement (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    CircleLp p →L[ℂ] CircleLp p :=
  (testComplement p r hr hr').extendOfNorm (testToLp p).toLinearMap

private theorem norm_bound_iff_moment_bound
    (r A : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hA : 0 ≤ A) :
    (∀ f, ‖testComplement p r hr hr' f‖ ≤ A * ‖testToLp p f‖) ↔
    (∀ f : UnitArgument → ℂ, Continuous f →
      moment arclength (p : ℝ) (f - poisson r f) ≤
        A ^ (p : ℝ) * moment arclength (p : ℝ) f) := by
  have hp := p_positive p
  have H (f : C(UnitArgument, ℂ)) :
      ‖testComplement p r hr hr' f‖ ≤ A * ‖testToLp p f‖ ↔
      moment arclength (p : ℝ) ((f : UnitArgument → ℂ) - poisson r f) ≤
        A ^ (p : ℝ) * moment arclength (p : ℝ) f := by
    let g : C(UnitArgument, ℂ) := f - continuousPoisson r hr hr' f
    change ‖testToLp p g‖ ≤ A * ‖testToLp p f‖ ↔
      moment arclength (p : ℝ) g ≤ A ^ (p : ℝ) * moment arclength (p : ℝ) f
    rw [moment_eq_norm_power p g, moment_eq_norm_power p f,
      ← Real.mul_rpow hA (norm_nonneg _),
      Real.rpow_le_rpow_iff (norm_nonneg _) (mul_nonneg hA (norm_nonneg _)) hp]
  constructor
  · intro h f hf
    exact (H ⟨f,hf⟩).mp (h ⟨f,hf⟩)
  · intro h f
    exact (H f).mpr (h f f.continuous)

private theorem norm_bounds_agree
    (r A : ℝ) (hr : 0 ≤ r) (hr' : r < 1) (hA : 0 ≤ A) :
    (∀ f, ‖testComplement p r hr hr' f‖ ≤ A * ‖testToLp p f‖) ↔
    (∀ f, ‖testComplement p 0 (by simp) (by norm_num) f‖ ≤ A * ‖testToLp p f‖) := by
  have h : (1 : ℝ≥0∞) ≤ p := Fact.out
  rw [norm_bound_iff_moment_bound p r A hr hr' hA,
    norm_bound_iff_moment_bound p 0 A (by simp) (by norm_num) hA]
  exact poisson_exact_moment_bound r p (A ^ (p : ℝ)) hr hr' (by exact_mod_cast h)

private theorem zero_norm_bound (f : C(UnitArgument, ℂ)) :
    ‖testComplement p 0 (by simp) (by norm_num) f‖ ≤ 2 * ‖testToLp p f‖ := by
  let C := continuousPoisson 0 (by simp) (by norm_num) f
  have hp := p_positive p
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  have hj := weighted_jensen arclength (p : ℝ) (by exact_mod_cast hp1)
    (fun _ => (1 : ℝ)) f continuous_const f.continuous (fun _ => by simp) (by simp)
  simp only [one_smul, one_mul] at hj
  have hc : moment arclength (p : ℝ) C ≤ moment arclength (p : ℝ) f := by
    change (∫ x, ‖poisson 0 f x‖ ^ (p : ℝ) ∂arclength) ≤ _
    simp only [poisson_zero, integral_const, probReal_univ, one_smul]
    exact hj
  rw [moment_eq_norm_power p C, moment_eq_norm_power p f,
    Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp] at hc
  change ‖testToLp p (f - C)‖ ≤ _
  rw [map_sub]
  exact (norm_sub_le _ _).trans (by linarith)

theorem lpPoissonComplement_apply_test (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1)
    (f : C(UnitArgument, ℂ)) :
    lpPoissonComplement p r hr hr' (testToLp p f) = testComplement p r hr hr' f :=
  LinearMap.extendOfNorm_eq (test_dense p)
    ⟨2, (norm_bounds_agree p r 2 hr hr' (by positivity)).mpr (zero_norm_bound p)⟩ f

/-- Exact finite-exponent Lp operator norm equality at every Poisson radius. -/
theorem lp_poisson_norm_eq_mean_complement (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    ‖lpPoissonComplement p r hr hr'‖ =
    ‖lpPoissonComplement p 0 (by simp) (by norm_num)‖ := by
  have htest (s : ℝ) (hs : 0 ≤ s) (hs' : s < 1) (f : C(UnitArgument, ℂ)) :
      ‖testComplement p s hs hs' f‖ ≤ ‖lpPoissonComplement p s hs hs'‖ * ‖testToLp p f‖ := by
    rw [← lpPoissonComplement_apply_test p s hs hs']
    exact (lpPoissonComplement p s hs hs').le_opNorm _
  apply le_antisymm
  · exact LinearMap.opNorm_extendOfNorm_le (test_dense p) (norm_nonneg _)
      ((norm_bounds_agree p r _ hr hr' (norm_nonneg _)).mpr (htest 0 (by simp) (by norm_num)))
  · exact LinearMap.opNorm_extendOfNorm_le (test_dense p) (norm_nonneg _)
      ((norm_bounds_agree p r _ hr hr' (norm_nonneg _)).mp (htest r hr hr'))

#print axioms lp_poisson_norm_eq_mean_complement

end Norms

end PoissonComplement

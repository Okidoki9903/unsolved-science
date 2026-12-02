import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Constructions.KolmogorovExtension
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# PHYS-20946, Problem 4 (Shaikhet, Academia Letters 1307, 2021, pages 5 to 7)

`∂²ξ/∂x∂y = u + ∂²w/∂x∂y` on `G = [0,X]×[0,Y]`, `J(u) = E[ξ²(Z) + ∬_G u²]`, `Z = (X,Y)`.

* `explicit_optimal_control`, `optimal_unique`: the unique optimal control among the square integrable
  `F_z`-adapted controls is `u₀(z) = -(c/(1+XY) + ∬_{[0,z]} dw(s,t)/(1+(X-s)(Y-t)))`, with its cost.
* `presentation_24`: `u₀(z)` equals the presentation (24) of the source at every `z ∈ G`.
* `formula_23`, `presentation_23_ne`, `presentation_23_ne'`: the presentation (23) in closed form, and
  the proof that it does not coincide with `u₀` under either reading of the conditional expectation.
* `claimed_value_lt`: the value from which (23) was derived is not attained by any admissible control.
* `canonical`: white noise in the sense of `WhiteNoise` exists.
-/

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Shaikhet

set_option linter.unusedSectionVars false

/-- Lebesgue measure on the rectangle `G = [0,X] × [0,Y]`. -/
noncomputable def lam (X Y : ℝ) : Measure (ℝ × ℝ) :=
  (volume : Measure (ℝ × ℝ)).restrict (Icc (0, 0) (X, Y))

/-- Two-parameter white noise on `G` relative to a two-parameter filtration `F`
(`ℝ × ℝ` carries the componentwise order, so `F v ≤ F z` whenever `v ≤ z`). -/
structure WhiteNoise {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (F : Filtration (ℝ × ℝ) mΩ) (X Y : ℝ) where
  /-- the Wiener integral `f ↦ ∫∫_G f dw` -/
  I : Lp ℝ 2 (lam X Y) →ₗᵢ[ℝ] Lp ℝ 2 P
  gaussian : ∀ f, P.map (I f) = gaussianReal 0 (‖f‖₊ ^ 2)
  adapted : ∀ z f, (∀ᵐ v ∂lam X Y, ¬ v ≤ z → f v = 0) → AEStronglyMeasurable[F z] (I f) P
  indep : ∀ z f, (∀ᵐ v ∂lam X Y, v ≤ z → f v = 0) →
    Indep (MeasurableSpace.comap (I f) inferInstance) (F z) P

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

/-- The Wiener integral `∫∫_G f dw`. -/
noncomputable def WhiteNoise.int (W : WhiteNoise P F X Y) (f : ℝ × ℝ → ℝ) : Ω → ℝ :=
  open Classical in if hf : MemLp f 2 (lam X Y) then W.I (hf.toLp f) else 0

/-- The two-parameter Wiener process `w(z) = ∫∫_{[0,z]} dw`. -/
noncomputable def WhiteNoise.w (W : WhiteNoise P F X Y) (z : ℝ × ℝ) : Ω → ℝ :=
  W.int ((Iic z).indicator fun _ => 1)

/-- The weight `1 / (1 + (X - s)(Y - t))`. -/
noncomputable def kap (X Y : ℝ) (v : ℝ × ℝ) : ℝ := 1 / (1 + (X - v.1) * (Y - v.2))

/-- Area of the rectangle `[v,p]`. -/
def area (p v : ℝ × ℝ) : ℝ := (p.1 - v.1) * (p.2 - v.2)

instance : IsFiniteMeasure (lam X Y) := by
  unfold lam
  exact isFiniteMeasure_restrict.2 isCompact_Icc.measure_lt_top.ne

lemma ae_mem_G : ∀ᵐ v ∂lam X Y, v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) :=
  ae_restrict_mem measurableSet_Icc

lemma memLp_of_bdd {f : ℝ × ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y), |f v| ≤ C) : MemLp f 2 (lam X Y) :=
  MemLp.of_bound hf.aestronglyMeasurable C (by
    filter_upwards [ae_mem_G] with v hv using by simpa using hC v hv)

lemma W_int_eq (W : WhiteNoise P F X Y) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) :
    W.int f = W.I (hf.toLp f) := by
  unfold WhiteNoise.int; rw [dite_eq_left hf]

lemma memLp_int (W : WhiteNoise P F X Y) (f : ℝ × ℝ → ℝ) : MemLp (W.int f) 2 P := by
  unfold WhiteNoise.int
  split_ifs with hf
  · exact Lp.memLp _
  · exact MemLp.zero

lemma sm_int (W : WhiteNoise P F X Y) (f : ℝ × ℝ → ℝ) : StronglyMeasurable (W.int f) := by
  unfold WhiteNoise.int
  split_ifs with hf
  · exact Lp.stronglyMeasurable _
  · exact stronglyMeasurable_const

lemma int_congr (W : WhiteNoise P F X Y) {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (hg : MemLp g 2 (lam X Y)) (h : f =ᵐ[lam X Y] g) : W.int f = W.int g := by
  rw [W_int_eq W hf, W_int_eq W hg, (MemLp.toLp_eq_toLp_iff hf hg).2 h]

lemma int_add (W : WhiteNoise P F X Y) {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (hg : MemLp g 2 (lam X Y)) : W.int (f + g) =ᵐ[P] W.int f + W.int g := by
  rw [W_int_eq W hf, W_int_eq W hg, W_int_eq W (hf.add hg), MemLp.toLp_add, map_add]
  exact Lp.coeFn_add _ _

lemma int_sub (W : WhiteNoise P F X Y) {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (hg : MemLp g 2 (lam X Y)) : W.int (f - g) =ᵐ[P] W.int f - W.int g := by
  rw [W_int_eq W hf, W_int_eq W hg, W_int_eq W (hf.sub hg), MemLp.toLp_sub, map_sub]
  exact Lp.coeFn_sub _ _

lemma int_smul (W : WhiteNoise P F X Y) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) (r : ℝ) :
    W.int (r • f) =ᵐ[P] r • W.int f := by
  rw [W_int_eq W hf, W_int_eq W (hf.const_smul r), MemLp.toLp_const_smul, map_smul]
  exact Lp.coeFn_smul _ _

lemma map_int (W : WhiteNoise P F X Y) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) :
    P.map (W.int f) = gaussianReal 0 (‖hf.toLp f‖₊ ^ 2) := by
  rw [W_int_eq W hf, W.gaussian]

lemma mean_int (W : WhiteNoise P F X Y) (f : ℝ × ℝ → ℝ) : ∫ ω, W.int f ω ∂P = 0 := by
  by_cases hf : MemLp f 2 (lam X Y)
  · have h := integral_map (μ := P) (φ := W.int f) (f := fun x : ℝ => x)
      (sm_int W f).measurable.aemeasurable measurable_id.aestronglyMeasurable
    rw [map_int W hf] at h
    rw [← h]; simp
  · simp [WhiteNoise.int, hf]

lemma inner_toLp' {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) (hg : MemLp g 2 (lam X Y)) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ v, f v * g v ∂lam X Y := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with ω h1 h2
  rw [h1, h2]; simp [mul_comm]

/-- Isometry: `E[∫f dw ∫g dw] = ∫∫ f g`. -/
lemma isometry_int (W : WhiteNoise P F X Y) {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (hg : MemLp g 2 (lam X Y)) :
    ∫ ω, W.int f ω * W.int g ω ∂P = ∫ v, f v * g v ∂lam X Y := by
  rw [W_int_eq W hf, W_int_eq W hg, ← inner_toLp' hf hg, ← W.I.inner_map_map, L2.inner_def]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp [mul_comm]

/-- Every `g ∈ L²(P)` is represented against Wiener integrals by a kernel. -/
lemma exists_kernel (W : WhiteNoise P F X Y) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    ∃ h : ℝ × ℝ → ℝ, Measurable h ∧ MemLp h 2 (lam X Y) ∧ ∀ f, MemLp f 2 (lam X Y) →
      ∫ ω, g ω * W.int f ω ∂P = ∫ v, h v * f v ∂lam X Y := by
  set k := (ContinuousLinearMap.adjoint W.I.toContinuousLinearMap) (hg.toLp g)
  refine ⟨k, (Lp.stronglyMeasurable k).measurable, Lp.memLp k, fun f hf => ?_⟩
  have h1 : ⟪k, hf.toLp f⟫ = ⟪hg.toLp g, W.I (hf.toLp f)⟫ :=
    ContinuousLinearMap.adjoint_inner_left _ _ _
  have h2 : ⟪k, hf.toLp f⟫ = ∫ v, k v * f v ∂lam X Y := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with v hv
    rw [hv]; simp [mul_comm]
  rw [← h2, h1, L2.inner_def, W_int_eq W hf]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with ω hω
  rw [hω]; simp [mul_comm]

/-- A Wiener integral of a kernel vanishing on `[0,z]` is orthogonal to `F_z`. -/
lemma orth (W : WhiteNoise P F X Y) {z : ℝ × ℝ} {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (h0 : ∀ v, v ≤ z → f v = 0) {U : Ω → ℝ} (hU : AEStronglyMeasurable[F z] U P) :
    ∫ ω, U ω * W.int f ω ∂P = 0 := by
  obtain ⟨V, hV, hUV⟩ := hU
  have hind : IndepFun V (W.int f) P := by
    have h := W.indep z (hf.toLp f) (by
      filter_upwards [hf.coeFn_toLp] with v hv hz
      rw [hv, h0 v hz])
    rw [W_int_eq W hf]
    have h' := indep_of_indep_of_le_right h (hV.measurable.comap_le)
    exact h'.symm
  have h1 : ∫ ω, U ω * W.int f ω ∂P = ∫ ω, V ω * W.int f ω ∂P :=
    integral_congr_ae (by filter_upwards [hUV] with ω hω using by rw [hω])
  rw [h1]
  have := hind.integral_mul_eq_mul_integral
    ((hV.mono (F.le z)).aestronglyMeasurable) (sm_int W f).aestronglyMeasurable
  simp only [Pi.mul_apply] at this
  rw [this, mean_int, mul_zero]

/-- Conditional expectation of a Wiener integral: cut the kernel at `[0,z]`. -/
lemma condExp_int (W : WhiteNoise P F X Y) (z : ℝ × ℝ) {f : ℝ × ℝ → ℝ}
    (hf : MemLp f 2 (lam X Y)) :
    P[W.int f | F z] =ᵐ[P] W.int ((Iic z).indicator f) := by
  have h1 : MemLp ((Iic z).indicator f) 2 (lam X Y) := hf.indicator (measurableSet_Iic (a := z)).nullMeasurableSet
  have h2 : MemLp ((Iic z)ᶜ.indicator f) 2 (lam X Y) := hf.indicator (measurableSet_Iic (a := z)).compl.nullMeasurableSet
  have hsplit : W.int f =ᵐ[P] W.int ((Iic z).indicator f) + W.int ((Iic z)ᶜ.indicator f) := by
    have := int_add W h1 h2
    rwa [Set.indicator_self_add_compl] at this
  have hi1 := (memLp_int W ((Iic z).indicator f)).integrable one_le_two
  have hi2 := (memLp_int W ((Iic z)ᶜ.indicator f)).integrable one_le_two
  have e1 : P[W.int ((Iic z).indicator f) | F z] =ᵐ[P] W.int ((Iic z).indicator f) := by
    refine condExp_of_aestronglyMeasurable' (F.le z) ?_ hi1
    rw [W_int_eq W h1]
    refine W.adapted z _ ?_
    filter_upwards [h1.coeFn_toLp] with v hv hz
    rw [hv, Set.indicator_of_notMem (by simpa using hz)]
  have e2 : P[W.int ((Iic z)ᶜ.indicator f) | F z] =ᵐ[P] fun _ => 0 := by
    have hind := W.indep z (h2.toLp _) (by
      filter_upwards [h2.coeFn_toLp] with v hv hz
      rw [hv, Set.indicator_of_notMem (by simpa using hz)])
    have := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap (W.I (h2.toLp _)) inferInstance)
      (m₂ := F z) (f := W.I (h2.toLp _)) (Lp.stronglyMeasurable _).measurable.comap_le (F.le z)
      (comap_measurable _).stronglyMeasurable hind
    rw [← W_int_eq W h2, mean_int] at this
    exact this
  refine (condExp_congr_ae hsplit).trans ((condExp_add hi1 hi2 _).trans ?_)
  filter_upwards [e1, e2] with ω h1 h2
  simp [h1, h2]

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

section
variable {S : Type*} {mS : MeasurableSpace S} {ν : Measure S} {f g : S → ℝ}

lemma im (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) : Integrable (fun x => f x * g x) ν :=
  hf.integrable_mul hg

lemma ia (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x => f x + g x) ν :=
  hf.add hg

lemma is (hf : Integrable f ν) (hg : Integrable g ν) : Integrable (fun x => f x - g x) ν :=
  hf.sub hg

end

/-- Kernel of the explicit control at the point `z`. -/
noncomputable def kz (X Y : ℝ) (z : ℝ × ℝ) : ℝ × ℝ → ℝ := (Iic z).indicator (kap X Y)

lemma measurable_kap : Measurable (kap X Y) := by unfold kap; fun_prop

lemma area_nonneg {p v : ℝ × ℝ} (h : v ≤ p) : 0 ≤ area p v :=
  mul_nonneg (sub_nonneg.2 h.1) (sub_nonneg.2 h.2)

lemma kap_eq (v : ℝ × ℝ) : kap X Y v = 1 / (1 + area (X, Y) v) := rfl

lemma kap_pos {v : ℝ × ℝ} (hv : v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) : 0 < kap X Y v := by
  rw [kap_eq]; have := area_nonneg hv.2; positivity

lemma kap_le {v : ℝ × ℝ} (hv : v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) : kap X Y v ≤ 1 := by
  rw [kap_eq]; have := area_nonneg hv.2
  rw [div_le_one (by positivity)]; linarith

lemma kap_mul {v : ℝ × ℝ} (hv : v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    kap X Y v * (1 + area (X, Y) v) = 1 := by
  rw [kap_eq]; have := area_nonneg hv.2
  field_simp

lemma memLp_kap : MemLp (kap X Y) 2 (lam X Y) :=
  memLp_of_bdd measurable_kap (C := 1) fun v hv => by
    rw [abs_of_pos (kap_pos hv)]; exact kap_le hv

lemma memLp_kz (z : ℝ × ℝ) : MemLp (kz X Y z) 2 (lam X Y) :=
  memLp_kap.indicator (measurableSet_Iic (a := z)).nullMeasurableSet

lemma measurable_kz_uncurry :
    Measurable fun x : (ℝ × ℝ) × (ℝ × ℝ) => kz X Y x.1 x.2 := by
  have h : (fun x : (ℝ × ℝ) × (ℝ × ℝ) => kz X Y x.1 x.2)
      = {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ≤ x.1}.indicator fun x => kap X Y x.2 := by
    ext x; by_cases hx : x.2 ≤ x.1 <;> simp [kz, hx]
  rw [h]
  exact (measurable_kap.comp measurable_snd).indicator
    (measurableSet_le measurable_snd measurable_fst)

lemma abs_kz_le {v w : ℝ × ℝ} (hw : w ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) : |kz X Y v w| ≤ 1 := by
  unfold kz
  by_cases h : w ≤ v
  · rw [indicator_of_mem (by exact h), abs_of_pos (kap_pos hw)]; exact kap_le hw
  · rw [indicator_of_notMem (by exact h)]; simp

lemma integrable_kz_prod {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (lam X Y)) (p : ℝ × ℝ) :
    Integrable (Function.uncurry fun v w => h w * kz X Y v w)
      (((lam X Y).restrict (Iic p)).prod (lam X Y)) := by
  have hi : Integrable (fun x : (ℝ × ℝ) × (ℝ × ℝ) => |h x.2|)
      (((lam X Y).restrict (Iic p)).prod (lam X Y)) :=
    ((hh.integrable one_le_two).abs).comp_snd _
  refine hi.mono' ?_ ?_
  · exact (hh.aestronglyMeasurable.comp_snd).mul measurable_kz_uncurry.aestronglyMeasurable
  · have h2 : ∀ᵐ x ∂(((lam X Y).restrict (Iic p)).prod (lam X Y)),
        x.2 ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) :=
      Measure.quasiMeasurePreserving_snd.ae ae_mem_G
    filter_upwards [h2] with x hx
    simp only [Function.uncurry, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_kz_le hx)

lemma volume_Icc_real (w p : ℝ × ℝ) :
    (volume : Measure (ℝ × ℝ)).real (Icc w p) = (Iic p).indicator (fun w => area p w) w := by
  by_cases h : w ≤ p
  · rw [indicator_of_mem (by exact h), Icc_prod_eq, Measure.volume_eq_prod, measureReal_def,
      Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 h.1), ENNReal.toReal_ofReal (sub_nonneg.2 h.2)]
    rfl
  · rw [indicator_of_notMem (by exact h), Icc_eq_empty h]; simp

lemma lam_real_univ (hX : 0 ≤ X) (hY : 0 ≤ Y) : (lam X Y).real univ = X * Y := by
  unfold lam
  rw [measureReal_restrict_apply_univ, volume_Icc_real,
    indicator_of_mem (by exact ⟨hX, hY⟩)]
  simp [area]

lemma lam_restrict_Iic : (lam X Y).restrict (Iic (X, Y)) = lam X Y :=
  Measure.restrict_eq_self_of_ae_mem (by
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv using hv.2)

lemma lam_rect {p w : ℝ × ℝ} (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y))
    (hw : w ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ((lam X Y).restrict (Iic p)).real (Ici w) = (Iic p).indicator (fun w => area p w) w := by
  rw [← volume_Icc_real, measureReal_restrict_apply measurableSet_Ici]
  unfold lam
  rw [measureReal_restrict_apply (measurableSet_Ici.inter measurableSet_Iic)]
  congr 1
  ext v
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, ⟨le_trans hw.1 h1, le_trans h2 hp.2⟩⟩

/-- Fubini: integrating the kernels `kz v` over `v ∈ [0,p]` gives the weight `kap · area(p,·)`. -/
lemma area_fubini {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 (lam X Y)) {p : ℝ × ℝ}
    (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ∫ v in Iic p, (∫ w, h w * kz X Y v w ∂lam X Y) ∂lam X Y
      = ∫ w, h w * (Iic p).indicator (fun w => kap X Y w * area p w) w ∂lam X Y := by
  rw [integral_integral_swap (integrable_kz_prod hh p)]
  refine integral_congr_ae ?_
  filter_upwards [ae_mem_G] with w hw
  have h1 : (fun v => h w * kz X Y v w) = (Ici w).indicator fun _ => h w * kap X Y w := by
    ext v; by_cases hv : w ≤ v <;> simp [kz, hv]
  rw [h1, integral_indicator_const _ measurableSet_Ici, lam_rect hp hw]
  by_cases h : w ≤ p
  · simp [h]; ring
  · simp [h]

/-- Cauchy–Schwarz on `G`. -/
lemma sq_integral_le (hX : 0 ≤ X) (hY : 0 ≤ Y) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) :
    (∫ v, f v ∂lam X Y) ^ 2 ≤ X * Y * ∫ v, f v ^ 2 ∂lam X Y := by
  have h1 : MemLp (fun _ : ℝ × ℝ => (1 : ℝ)) 2 (lam X Y) := memLp_const 1
  have h := real_inner_mul_inner_self_le (h1.toLp _) (hf.toLp f)
  rw [inner_toLp', inner_toLp', inner_toLp'] at h
  simp only [one_mul, integral_const, smul_eq_mul, mul_one, lam_real_univ hX hY] at h
  calc (∫ v, f v ∂lam X Y) ^ 2 = (∫ v, f v ∂lam X Y) * ∫ v, f v ∂lam X Y := sq _
    _ ≤ _ := h
    _ = _ := by simp only [sq]

/-- Admissible controls: jointly measurable, square integrable on `G × Ω`, and `u(z)` is
`F_z`-measurable for a.e. `z ∈ G`. -/
structure Admissible (P : Measure Ω) (F : Filtration (ℝ × ℝ) mΩ) (X Y : ℝ)
    (u : ℝ × ℝ → Ω → ℝ) : Prop where
  meas : Measurable (Function.uncurry u)
  sq : MemLp (Function.uncurry u) 2 ((lam X Y).prod P)
  adapted : ∀ᵐ z ∂lam X Y, AEStronglyMeasurable[F z] (u z) P

/-- Solution of `∂²ξ/∂x∂y = u + ∂²w/∂x∂y`, `ξ(x,0) = α x`, `ξ(0,y) = β y`. -/
noncomputable def state (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (u : ℝ × ℝ → Ω → ℝ)
    (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  α z.1 + β z.2 - α 0 + ∫ v in Iic z, u v ω ∂lam X Y + W.w z ω

/-- The cost `J(u) = E[ξ²(Z) + ∫∫_G u²]`, `Z = (X,Y)`. -/
noncomputable def cost (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (u : ℝ × ℝ → Ω → ℝ) : ℝ :=
  ∫ ω, ((state W α β u (X, Y) ω) ^ 2 + ∫ v, (u v ω) ^ 2 ∂lam X Y) ∂P

/-- `c = α(X) + β(Y) - α(0)`, the value at `Z` of the boundary data. -/
def cc (α β : ℝ → ℝ) (X Y : ℝ) : ℝ := α X + β Y - α 0

/-- The optimal value. -/
noncomputable def Jstar (α β : ℝ → ℝ) (X Y : ℝ) : ℝ :=
  cc α β X Y ^ 2 / (1 + X * Y) + ∫ v, kap X Y v ∂lam X Y

/-- The explicit optimal control (as a random variable for each fixed `z`). -/
noncomputable def ustar (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  -(cc α β X Y / (1 + X * Y) + W.int (kz X Y z) ω)

/-- Terminal state of the optimal trajectory. -/
noncomputable def Lam (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (ω : Ω) : ℝ :=
  cc α β X Y / (1 + X * Y) + W.int (kap X Y) ω

lemma memLp_Lam (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) : MemLp (Lam W α β) 2 P :=
  (memLp_const _).add (memLp_int W _)

lemma memLp_ustar (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) :
    MemLp (ustar W α β z) 2 P :=
  ((memLp_const _).add (memLp_int W _)).neg

lemma adapted_kz (W : WhiteNoise P F X Y) (z : ℝ × ℝ) :
    AEStronglyMeasurable[F z] (W.int (kz X Y z)) P := by
  rw [W_int_eq W (memLp_kz z)]
  refine W.adapted z _ ?_
  filter_upwards [(memLp_kz (X := X) (Y := Y) z).coeFn_toLp] with v hv hz
  rw [hv]; exact indicator_of_notMem (by exact hz) _

lemma adapted_ustar (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) :
    AEStronglyMeasurable[F z] (ustar W α β z) P :=
  ((aestronglyMeasurable_const).add (adapted_kz W z)).neg

/-- First-order condition: `u*(z) = - E_z[ξ*(Z)]`, tested against `F_z`-measurable variables. -/
lemma first_order (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) {z : ℝ × ℝ} {U : Ω → ℝ}
    (hU : MemLp U 2 P) (hF : AEStronglyMeasurable[F z] U P) :
    ∫ ω, U ω * ustar W α β z ω ∂P = -∫ ω, U ω * Lam W α β ω ∂P := by
  have h0 : MemLp (kap X Y - kz X Y z) 2 (lam X Y) := memLp_kap.sub (memLp_kz z)
  have h1 := orth W h0 (z := z) (fun v hv => by
    simp [kz, indicator_of_mem (show v ∈ Iic z from hv)]) hF
  have h2 : ∫ ω, U ω * (Lam W α β ω + ustar W α β z ω) ∂P = 0 := by
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [int_sub W (memLp_kap (X := X) (Y := Y)) (memLp_kz z)] with ω hω
    rw [hω]; simp only [Lam, ustar, Pi.sub_apply]; ring
  have e : ∫ ω, U ω * (Lam W α β ω + ustar W α β z ω) ∂P
      = ∫ ω, U ω * Lam W α β ω ∂P + ∫ ω, U ω * ustar W α β z ω ∂P := by
    rw [← integral_add (im hU (memLp_Lam W α β)) (im hU (memLp_ustar W α β z))]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; ring
  linarith

lemma expect_sq_affine (W : WhiteNoise P F X Y) {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y))
    (hg : MemLp g 2 (lam X Y)) (a b : ℝ) :
    ∫ ω, (a + W.int f ω) * (b + W.int g ω) ∂P = a * b + ∫ v, f v * g v ∂lam X Y := by
  have i1 := (memLp_int W f).integrable one_le_two
  have i2 := (memLp_int W g).integrable one_le_two
  have i3 : Integrable (fun ω => W.int f ω * W.int g ω) P :=
    (memLp_int W f).integrable_mul (memLp_int W g)
  have e : (fun ω => (a + W.int f ω) * (b + W.int g ω))
      = fun ω => (a * b + (a * W.int g ω + b * W.int f ω)) + W.int f ω * W.int g ω := by
    ext ω; ring
  have j1 : Integrable (fun _ : Ω => a * b) P := integrable_const _
  have j2 : Integrable (fun ω => a * W.int g ω) P := i2.const_mul a
  have j3 : Integrable (fun ω => b * W.int f ω) P := i1.const_mul b
  have k1 : ∫ ω, a * W.int g ω ∂P = 0 := by rw [integral_const_mul, mean_int, mul_zero]
  have k2 : ∫ ω, b * W.int f ω ∂P = 0 := by rw [integral_const_mul, mean_int, mul_zero]
  rw [e, integral_add (ia j1 (ia j2 j3)) i3, integral_add j1 (ia j2 j3), integral_add j2 j3,
    k1, k2, isometry_int W hf hg]
  simp

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

lemma state_Z (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (u : ℝ × ℝ → Ω → ℝ) (ω : Ω) :
    state W α β u (X, Y) ω = cc α β X Y + ∫ v, u v ω ∂lam X Y + W.int (fun _ => 1) ω := by
  have h : W.w (X, Y) = W.int (fun _ => 1) := by
    refine int_congr W ((memLp_const 1).indicator (measurableSet_Iic (a := (X, Y))).nullMeasurableSet) (memLp_const 1) ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    exact indicator_of_mem (show v ∈ Iic (X, Y) from hv.2) _
  simp only [state, lam_restrict_Iic, h, cc]

section
variable {u : ℝ × ℝ → Ω → ℝ}

lemma Admissible.int_sq (hu : Admissible P F X Y u) :
    Integrable (Function.uncurry fun v ω => u v ω ^ 2) ((lam X Y).prod P) := hu.sq.integrable_sq

lemma Admissible.memLp_slice (hu : Admissible P F X Y u) :
    ∀ᵐ v ∂lam X Y, MemLp (u v) 2 P := by
  filter_upwards [hu.int_sq.prod_right_ae] with v hv
  exact (memLp_two_iff_integrable_sq
    (hu.meas.comp measurable_prodMk_left).aestronglyMeasurable).2 hv

lemma Admissible.memLp_B (hX : 0 ≤ X) (hY : 0 ≤ Y) (hu : Admissible P F X Y u) :
    MemLp (fun ω => ∫ v, u v ω ∂lam X Y) 2 P := by
  have hm : StronglyMeasurable fun ω => ∫ v, u v ω ∂lam X Y :=
    hu.meas.stronglyMeasurable.integral_prod_left'
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  have hi : Integrable (fun ω => ∫ v, u v ω ^ 2 ∂lam X Y) P := hu.int_sq.integral_prod_right
  refine (hi.const_mul (X * Y)).mono' (hm.pow 2).aestronglyMeasurable ?_
  filter_upwards [hu.int_sq.prod_left_ae] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_integral_le hX hY ((memLp_two_iff_integrable_sq
    (hu.meas.comp measurable_prodMk_right).aestronglyMeasurable).2 hω)

/-- Fubini for `E[g ∫∫ u]`. -/
lemma Admissible.fubini (hu : Admissible P F X Y u) {g : Ω → ℝ} (hg : MemLp g 2 P) :
    Integrable (fun v => ∫ ω, u v ω * g ω ∂P) (lam X Y) ∧
    ∫ ω, (∫ v, u v ω ∂lam X Y) * g ω ∂P = ∫ v, (∫ ω, u v ω * g ω ∂P) ∂lam X Y := by
  have hi : Integrable (Function.uncurry fun v ω => u v ω * g ω) ((lam X Y).prod P) :=
    hu.sq.integrable_mul (hg.comp_snd (lam X Y))
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  simp only
  rw [integral_mul_const]

end

/-- **Completion of the square.** For every admissible control, `J(u)` equals the constant `Jstar`
plus two explicit nonnegative terms that vanish only at `ustar`. -/
lemma square (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {u : ℝ × ℝ → Ω → ℝ} (hu : Admissible P F X Y u) :
    cost W α β u = Jstar α β X Y
      + ∫ ω, (state W α β u (X, Y) ω - Lam W α β ω) ^ 2 ∂P
      + ∫ v, (∫ ω, (u v ω - ustar W α β v ω) ^ 2 ∂P) ∂lam X Y := by
  set c := cc α β X Y with hc
  set a := c / (1 + X * Y) with ha
  have hV : 0 < 1 + X * Y := by positivity
  have hca : c = a * (1 + X * Y) := by rw [ha]; field_simp
  set B : Ω → ℝ := fun ω => ∫ v, u v ω ∂lam X Y with hB
  set w : Ω → ℝ := W.int (fun _ => 1) with hw
  have mB : MemLp B 2 P := hu.memLp_B hX hY
  have mw : MemLp w 2 P := memLp_int W _
  have mL : MemLp (Lam W α β) 2 P := memLp_Lam W α β
  set S : Ω → ℝ := fun ω => c + B ω + w ω with hS
  have mS : MemLp S 2 P := ((memLp_const c).add mB).add mw
  have hstate : ∀ ω, state W α β u (X, Y) ω = S ω := fun ω => state_Z W α β u ω
  have m1 : MemLp (fun _ : ℝ × ℝ => (1:ℝ)) 2 (lam X Y) := memLp_const 1
  -- the cost
  have hcost : cost W α β u = ∫ ω, S ω ^ 2 ∂P + ∫ v, (∫ ω, u v ω ^ 2 ∂P) ∂lam X Y := by
    unfold cost
    simp only [hstate]
    have j : Integrable (fun ω => ∫ v, u v ω ^ 2 ∂lam X Y) P := hu.int_sq.integral_prod_right
    rw [integral_add mS.integrable_sq j, integral_integral_swap hu.int_sq]
  -- expansion of the terminal square
  have hSL : ∫ ω, (S ω - Lam W α β ω) ^ 2 ∂P
      = ∫ ω, S ω ^ 2 ∂P - 2 * ∫ ω, S ω * Lam W α β ω ∂P + ∫ ω, Lam W α β ω ^ 2 ∂P := by
    have i3 : Integrable (fun ω => 2 * (S ω * Lam W α β ω)) P := (im mS mL).const_mul 2
    rw [← integral_const_mul, ← integral_sub mS.integrable_sq i3,
      ← integral_add (is mS.integrable_sq i3) mL.integrable_sq]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only; ring
  have hSLm : ∫ ω, S ω * Lam W α β ω ∂P
      = c * a + ∫ v, kap X Y v ∂lam X Y + ∫ ω, B ω * Lam W α β ω ∂P := by
    have e : (fun ω => S ω * Lam W α β ω)
        = fun ω => (c + w ω) * (a + W.int (kap X Y) ω) + B ω * Lam W α β ω := by
      ext ω; simp only [hS, Lam]; rw [← hc, ← ha]; ring
    have mcw : MemLp (fun ω => c + w ω) 2 P := (memLp_const c).add mw
    have mL' : MemLp (fun ω => a + W.int (kap X Y) ω) 2 P := mL
    rw [e, integral_add (im mcw mL') (im mB mL), expect_sq_affine W m1 memLp_kap]
    simp
  have hLL : ∫ ω, Lam W α β ω ^ 2 ∂P = a * a + ∫ v, kap X Y v * kap X Y v ∂lam X Y := by
    rw [← expect_sq_affine W memLp_kap memLp_kap]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [Lam]; rw [← hc, ← ha]; ring
  -- expansion of the running square
  obtain ⟨iBL, hBL⟩ := hu.fubini mL
  have hq : ∀ v, ∫ ω, ustar W α β v ω ^ 2 ∂P
      = a * a + ∫ x, kap X Y x * kz X Y v x ∂lam X Y := by
    intro v
    have e : (fun ω => ustar W α β v ω ^ 2)
        = fun ω => (a + W.int (kz X Y v) ω) * (a + W.int (kz X Y v) ω) := by
      ext ω; simp only [ustar]; rw [← hc, ← ha]; ring
    rw [e, expect_sq_affine W (memLp_kz v) (memLp_kz v)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Iic v <;> simp [kz, hx]
  have hrun : ∀ᵐ v ∂lam X Y, ∫ ω, (u v ω - ustar W α β v ω) ^ 2 ∂P
      = ∫ ω, u v ω ^ 2 ∂P + 2 * ∫ ω, u v ω * Lam W α β ω ∂P
        + (a * a + ∫ x, kap X Y x * kz X Y v x ∂lam X Y) := by
    filter_upwards [hu.memLp_slice, hu.adapted] with v mv av
    have mp := memLp_ustar W α β v
    have i3 : Integrable (fun ω => 2 * (u v ω * ustar W α β v ω)) P := (im mv mp).const_mul 2
    have hfo := first_order W α β mv av
    rw [← hq v]
    have e : ∫ ω, (u v ω - ustar W α β v ω) ^ 2 ∂P
        = ∫ ω, u v ω ^ 2 ∂P - 2 * ∫ ω, u v ω * ustar W α β v ω ∂P
          + ∫ ω, ustar W α β v ω ^ 2 ∂P := by
      rw [← integral_const_mul, ← integral_sub mv.integrable_sq i3,
        ← integral_add (is mv.integrable_sq i3) mp.integrable_sq]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only; ring
    rw [e, hfo]; ring
  have iq : Integrable (fun v => ∫ x, kap X Y x * kz X Y v x ∂lam X Y) (lam X Y) := by
    have := (integrable_kz_prod (memLp_kap (X := X) (Y := Y)) (X, Y)).integral_prod_left
    rwa [lam_restrict_Iic] at this
  have hQ : ∫ v, (∫ x, kap X Y x * kz X Y v x ∂lam X Y) ∂lam X Y
      = ∫ x, kap X Y x * (kap X Y x * area (X, Y) x) ∂lam X Y := by
    have := area_fubini (memLp_kap (X := X) (Y := Y)) (p := (X, Y)) ⟨⟨hX, hY⟩, le_rfl⟩
    rw [lam_restrict_Iic] at this
    rw [this]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with x hx
    rw [indicator_of_mem (show x ∈ Iic (X, Y) from hx.2)]
  have hrunI : ∫ v, (∫ ω, (u v ω - ustar W α β v ω) ^ 2 ∂P) ∂lam X Y
      = ∫ v, (∫ ω, u v ω ^ 2 ∂P) ∂lam X Y + 2 * ∫ ω, B ω * Lam W α β ω ∂P
        + (a * a * (X * Y) + ∫ x, kap X Y x * (kap X Y x * area (X, Y) x) ∂lam X Y) := by
    have iu : Integrable (fun v => ∫ ω, u v ω ^ 2 ∂P) (lam X Y) := hu.int_sq.integral_prod_left
    have j2 : Integrable (fun v => 2 * ∫ ω, u v ω * Lam W α β ω ∂P) (lam X Y) := iBL.const_mul 2
    have j3 : Integrable (fun _ : ℝ × ℝ => a * a) (lam X Y) := integrable_const _
    rw [integral_congr_ae hrun, integral_add (ia iu j2) (ia j3 iq), integral_add iu j2,
      integral_const_mul, ← hBL, integral_add j3 iq, hQ, integral_const, lam_real_univ hX hY,
      smul_eq_mul]
    ring
  have hkk : ∫ v, kap X Y v * kap X Y v ∂lam X Y
      + ∫ x, kap X Y x * (kap X Y x * area (X, Y) x) ∂lam X Y = ∫ v, kap X Y v ∂lam X Y := by
    have mkA : MemLp (fun x => kap X Y x * area (X, Y) x) 2 (lam X Y) :=
      memLp_of_bdd (measurable_kap.mul (by unfold area; fun_prop)) (C := 1) fun v hv => by
        have h1 := kap_mul hv
        have h2 := kap_pos hv
        have h3 := mul_nonneg h2.le (area_nonneg hv.2)
        rw [abs_of_nonneg h3]; linarith
    rw [← integral_add (im memLp_kap memLp_kap) (im memLp_kap mkA)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with x hx
    have := kap_mul hx
    linear_combination (kap X Y x) * this
  simp only [hstate]
  rw [hcost, hSL, hrunI, hSLm, hLL]
  unfold Jstar
  rw [← hc]
  have hj : c ^ 2 / (1 + X * Y) = c * a := by rw [ha]; ring
  rw [hj]
  linear_combination a * hca - hkk

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

/-- Dyadic-type grid point below `z`. -/
noncomputable def gr (n : ℕ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((⌊z.1 * 4 ^ n⌋ : ℝ) / 4 ^ n, (⌊z.2 * 4 ^ n⌋ : ℝ) / 4 ^ n)

lemma fl_le (n : ℕ) (x : ℝ) : (⌊x * 4 ^ n⌋ : ℝ) / 4 ^ n ≤ x := by
  rw [div_le_iff₀ (by positivity)]; exact Int.floor_le _

lemma fl_ge (n : ℕ) (x : ℝ) : x - (⌊x * 4 ^ n⌋ : ℝ) / 4 ^ n ≤ (1 / 4) ^ n := by
  have h := (Int.lt_floor_add_one (x * 4 ^ n)).le
  have h4 : (0:ℝ) < 4 ^ n := by positivity
  rw [one_div, inv_pow, sub_le_iff_le_add, ← one_div, ← add_div, le_div_iff₀ h4]
  linarith

lemma fl_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (⌊x * 4 ^ n⌋ : ℝ) / 4 ^ n := by
  have : (0 : ℤ) ≤ ⌊x * 4 ^ n⌋ := Int.floor_nonneg.2 (by positivity)
  have : (0 : ℝ) ≤ (⌊x * 4 ^ n⌋ : ℝ) := by exact_mod_cast this
  positivity

lemma gr_mem (n : ℕ) {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    gr n z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) ∧ gr n z ≤ z := by
  have h : gr n z ≤ z := ⟨fl_le n z.1, fl_le n z.2⟩
  exact ⟨⟨⟨fl_nonneg n hz.1.1, fl_nonneg n hz.1.2⟩, h.trans hz.2⟩, h⟩

lemma measurable_ustar (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) :
    Measurable (ustar W α β z) := by
  have h : Measurable fun ω => -(cc α β X Y / (1 + X * Y) + W.int (kz X Y z) ω) :=
    ((sm_int W (kz X Y z)).measurable.const_add _).neg
  exact h

lemma measurable_g_aux (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (n : ℕ) :
    Measurable fun y : (ℤ × ℤ) × Ω =>
      ustar W α β ((y.1.1 : ℝ) / 4 ^ n, (y.1.2 : ℝ) / 4 ^ n) y.2 := by
  apply measurable_from_prod_countable_right
  intro k
  exact measurable_ustar W α β ((k.1 : ℝ) / 4 ^ n, (k.2 : ℝ) / 4 ^ n)

lemma measurable_fl (n : ℕ) : Measurable fun x : (ℝ × ℝ) × Ω =>
    (((⌊x.1.1 * 4 ^ n⌋, ⌊x.1.2 * 4 ^ n⌋), x.2) : (ℤ × ℤ) × Ω) := by
  have a1 : Measurable fun x : (ℝ × ℝ) × Ω => x.1.1 * (4:ℝ) ^ n := by fun_prop
  have a2 : Measurable fun x : (ℝ × ℝ) × Ω => x.1.2 * (4:ℝ) ^ n := by fun_prop
  exact ((Int.measurable_floor.comp a1).prodMk (Int.measurable_floor.comp a2)).prodMk
    measurable_snd

lemma measurable_g (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (n : ℕ) :
    Measurable fun x : (ℝ × ℝ) × Ω => ustar W α β (gr n x.1) x.2 := by
  have h := (measurable_g_aux W α β n).comp (measurable_fl (Ω := Ω) n)
  have e : (fun x : (ℝ × ℝ) × Ω => ustar W α β (gr n x.1) x.2)
      = (fun y : (ℤ × ℤ) × Ω => ustar W α β ((y.1.1 : ℝ) / 4 ^ n, (y.1.2 : ℝ) / 4 ^ n) y.2)
        ∘ fun x : (ℝ × ℝ) × Ω => (((⌊x.1.1 * 4 ^ n⌋, ⌊x.1.2 * 4 ^ n⌋), x.2) : (ℤ × ℤ) × Ω) := by
    funext x
    simp only [Function.comp, gr]
  rw [e]
  exact h

lemma integral_ind_Iic (hX : 0 ≤ X) (hY : 0 ≤ Y) {p : ℝ × ℝ}
    (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ∫ v, (Iic p).indicator (fun _ => (1:ℝ)) v ∂lam X Y = p.1 * p.2 := by
  rw [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one]
  have h := lam_rect (X := X) (Y := Y) hp (w := (0, 0)) ⟨le_rfl, ⟨hX, hY⟩⟩
  rw [indicator_of_mem (show ((0:ℝ), (0:ℝ)) ∈ Iic p from hp.1)] at h
  have h2 : ((lam X Y).restrict (Iic p)).real (Ici (0, 0)) = (lam X Y).real (Iic p) := by
    rw [measureReal_restrict_apply measurableSet_Ici]
    refine measureReal_congr ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    have : v ∈ Ici ((0:ℝ), (0:ℝ)) := hv.1
    exact ⟨fun h => h.2, fun h => ⟨this, h⟩⟩
  rw [← h2, h]; simp [area]

lemma dist_sq (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (n : ℕ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ∫ ω, (ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2 ∂P ≤ (X + Y) * (1 / 4) ^ n := by
  obtain ⟨hg, hle⟩ := gr_mem (X := X) (Y := Y) n hz
  have e1 : ∫ ω, (ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2 ∂P
      = ∫ v, (kz X Y z v - kz X Y (gr n z) v) * (kz X Y z v - kz X Y (gr n z) v) ∂lam X Y := by
    have m := (memLp_kz (X := X) (Y := Y) z).sub (memLp_kz (X := X) (Y := Y) (gr n z))
    have := isometry_int W m m
    simp only [Pi.sub_apply] at this
    rw [← this]
    refine integral_congr_ae ?_
    filter_upwards [int_sub W (memLp_kz (X := X) (Y := Y) z)
      (memLp_kz (X := X) (Y := Y) (gr n z))] with ω hω
    rw [hω]; simp only [ustar, Pi.sub_apply]; ring
  have i1 : Integrable ((Iic z).indicator fun _ => (1:ℝ)) (lam X Y) :=
    (integrable_const _).indicator measurableSet_Iic
  have i2 : Integrable ((Iic (gr n z)).indicator fun _ => (1:ℝ)) (lam X Y) :=
    (integrable_const _).indicator measurableSet_Iic
  have e2 : ∫ v, (kz X Y z v - kz X Y (gr n z) v) * (kz X Y z v - kz X Y (gr n z) v) ∂lam X Y
      ≤ ∫ v, ((Iic z).indicator (fun _ => (1:ℝ)) v
          - (Iic (gr n z)).indicator (fun _ => (1:ℝ)) v) ∂lam X Y := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun v => mul_self_nonneg _)
      (i1.sub i2) ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    have h1 := kap_pos hv
    have h2 := kap_le hv
    by_cases hv1 : v ≤ gr n z
    · have hv2 : v ≤ z := hv1.trans hle
      simp [kz, hv1, hv2]
    · by_cases hv2 : v ≤ z
      · simp only [kz, indicator_of_mem (show v ∈ Iic z from hv2),
          indicator_of_notMem (show v ∉ Iic (gr n z) from hv1), sub_zero]
        nlinarith
      · simp [kz, hv1, hv2]
  rw [integral_sub i1 i2, integral_ind_Iic hX hY hz, integral_ind_Iic hX hY hg] at e2
  rw [e1]
  refine e2.trans ?_
  have a1 := fl_ge n z.1
  have a2 := fl_ge n z.2
  have b2 : (gr n z).2 ≤ z.2 := hle.2
  have b3 : 0 ≤ (gr n z).1 := hg.1.1
  have b1 : (gr n z).1 ≤ X := hg.2.1
  have c1 : z.2 ≤ Y := hz.2.2
  have c2 : 0 ≤ z.2 := hz.1.2
  have hpow : (0:ℝ) ≤ (1 / 4) ^ n := by positivity
  have k1 : (z.1 - (gr n z).1) * z.2 ≤ (1 / 4) ^ n * Y :=
    mul_le_mul a1 c1 c2 hpow
  have k2 : (gr n z).1 * (z.2 - (gr n z).2) ≤ X * (1 / 4) ^ n :=
    mul_le_mul b1 a2 (sub_nonneg.2 b2) hX
  nlinarith

/-- The grid versions converge almost surely at every fixed point of `G`. -/
lemma tendsto_g (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => ustar W α β (gr n z) ω) atTop (𝓝 (ustar W α β z ω)) := by
  have mm : ∀ n, MemLp (fun ω => ustar W α β (gr n z) ω - ustar W α β z ω) 2 P := fun n =>
    (memLp_ustar W α β _).sub (memLp_ustar W α β _)
  have hf : ∀ n, ∫⁻ ω, ENNReal.ofReal ((ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2) ∂P
      ≤ ENNReal.ofReal ((X + Y) * (1 / 4) ^ n) := by
    intro n
    rw [← ofReal_integral_eq_lintegral_ofReal (mm n).integrable_sq
      (Eventually.of_forall fun ω => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (dist_sq hX hY W α β n hz)
  have hm : ∀ n, AEMeasurable
      (fun ω => ENNReal.ofReal ((ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2)) P := fun n =>
    ((mm n).integrable_sq.aestronglyMeasurable.aemeasurable).ennreal_ofReal
  have hsum : Summable fun n : ℕ => (X + Y) * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hlt : ∫⁻ ω, ∑' n, ENNReal.ofReal ((ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2) ∂P
      ≠ ∞ := by
    rw [lintegral_tsum hm]
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hf)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  have hts : AEMeasurable
      (fun ω => ∑' n, ENNReal.ofReal ((ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2)) P := by
    simp only [tsum_eq_iSup_sum]
    exact AEMeasurable.iSup fun s => Finset.aemeasurable_fun_sum s fun i _ => hm i
  filter_upwards [ae_lt_top' hts hlt] with ω hω
  have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  have h1 : Tendsto (fun n => (ustar W α β (gr n z) ω - ustar W α β z ω) ^ 2) atTop (𝓝 0) := by
    have := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h0
    refine this.congr fun n => ?_
    simp [ENNReal.toReal_ofReal (sq_nonneg _)]
  have h2 : Tendsto (fun n => ustar W α β (gr n z) ω - ustar W α β z ω) atTop (𝓝 0) := by
    have h3 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Real.sqrt_zero] at h3
    refine (tendsto_zero_iff_abs_tendsto_zero _).2 (h3.congr fun n => ?_)
    simp [Real.sqrt_sq_eq_abs]
  simpa using h2.add_const (ustar W α β z ω)

/-- A jointly measurable version of the explicit control. -/
noncomputable def u0 (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) (ω : Ω) : ℝ :=
  limsup (fun n => ustar W α β (gr n z) ω) atTop

lemma u0_eq (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) : u0 W α β z =ᵐ[P] ustar W α β z := by
  filter_upwards [tendsto_g hX hY W α β hz] with ω hω
  exact hω.limsup_eq

lemma measurable_u0 (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) :
    Measurable (Function.uncurry (u0 W α β)) :=
  Measurable.limsup fun n => measurable_g W α β n

lemma ustar_sq (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (z : ℝ × ℝ) :
    ∫ ω, ustar W α β z ω ^ 2 ∂P
      = (cc α β X Y / (1 + X * Y)) * (cc α β X Y / (1 + X * Y))
        + ∫ x, kap X Y x * kz X Y z x ∂lam X Y := by
  have e : (fun ω => ustar W α β z ω ^ 2)
      = fun ω => (cc α β X Y / (1 + X * Y) + W.int (kz X Y z) ω)
        * (cc α β X Y / (1 + X * Y) + W.int (kz X Y z) ω) := by
    ext ω; simp only [ustar]; ring
  rw [e, expect_sq_affine W (memLp_kz z) (memLp_kz z)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Iic z <;> simp [kz, hx]

lemma admissible_u0 (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) :
    Admissible P F X Y (u0 W α β) where
  meas := measurable_u0 W α β
  sq := by
    rw [memLp_two_iff_integrable_sq (measurable_u0 W α β).aestronglyMeasurable,
      integrable_prod_iff ((measurable_u0 W α β).pow_const 2).aestronglyMeasurable]
    constructor
    · filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
      refine (memLp_ustar W α β v).integrable_sq.congr ?_
      filter_upwards [u0_eq hX hY W α β hv] with ω hω
      simp [Function.uncurry, hω]
    · have iq : Integrable (fun v => ∫ x, kap X Y x * kz X Y v x ∂lam X Y) (lam X Y) := by
        have := (integrable_kz_prod (memLp_kap (X := X) (Y := Y)) (X, Y)).integral_prod_left
        rwa [lam_restrict_Iic] at this
      refine ((integrable_const ((cc α β X Y / (1 + X * Y)) * (cc α β X Y / (1 + X * Y)))).add
        iq).congr ?_
      filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
      simp only [Pi.add_apply]
      rw [← ustar_sq W α β v]
      refine integral_congr_ae ?_
      filter_upwards [u0_eq hX hY W α β hv] with ω hω
      simp [Function.uncurry, hω]
  adapted := by
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    exact (adapted_ustar W α β v).congr (u0_eq hX hY W α β hv).symm

/-- Restriction of a control to `[0,p]`. -/
lemma Admissible.restrict {u : ℝ × ℝ → Ω → ℝ} (hu : Admissible P F X Y u) (p : ℝ × ℝ) :
    Admissible P F X Y fun v ω => (Iic p).indicator (fun v => u v ω) v where
  meas := by
    have h : Function.uncurry (fun v ω => (Iic p).indicator (fun v => u v ω) v)
        = (Prod.fst ⁻¹' (Iic p)).indicator (Function.uncurry u) := by
      ext x; by_cases hx : x.1 ∈ Iic p
      · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' (Iic p) from hx)]
        simp only [Function.uncurry]; rw [indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' (Iic p) from hx)]
        simp only [Function.uncurry]; rw [indicator_of_notMem hx]
    rw [h]
    exact hu.meas.indicator (measurable_fst measurableSet_Iic)
  sq := by
    have h : Function.uncurry (fun v ω => (Iic p).indicator (fun v => u v ω) v)
        = (Prod.fst ⁻¹' (Iic p)).indicator (Function.uncurry u) := by
      ext x; by_cases hx : x.1 ∈ Iic p
      · rw [indicator_of_mem (show x ∈ Prod.fst ⁻¹' (Iic p) from hx)]
        simp only [Function.uncurry]; rw [indicator_of_mem hx]
      · rw [indicator_of_notMem (show x ∉ Prod.fst ⁻¹' (Iic p) from hx)]
        simp only [Function.uncurry]; rw [indicator_of_notMem hx]
    rw [h]
    exact hu.sq.indicator ((measurable_fst (measurableSet_Iic (a := p))).nullMeasurableSet)
  adapted := by
    filter_upwards [hu.adapted] with v hv
    by_cases hp : v ∈ Iic p
    · simpa [indicator_of_mem hp] using hv
    · simp only [indicator_of_notMem hp]; exact aestronglyMeasurable_const

/-- `∫∫_{[0,p]} u0` in closed form. -/
lemma int_u0 (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    (fun ω => ∫ v in Iic p, u0 W α β v ω ∂lam X Y) =ᵐ[P] fun ω =>
      -(cc α β X Y / (1 + X * Y) * (p.1 * p.2)
        + W.int ((Iic p).indicator fun v => kap X Y v * area p v) ω) := by
  set a := cc α β X Y / (1 + X * Y) with ha
  have hr := (admissible_u0 hX hY W α β).restrict p
  have mB := hr.memLp_B hX hY
  set k : ℝ × ℝ → ℝ := (Iic p).indicator fun v => kap X Y v * area p v with hk
  have mk : MemLp k 2 (lam X Y) := by
    refine memLp_of_bdd ((measurable_kap.mul (by unfold area; fun_prop)).indicator
      measurableSet_Iic) (C := X * Y) fun v hv => ?_
    by_cases h : v ≤ p
    · rw [hk, indicator_of_mem (show v ∈ Iic p from h)]
      have h0 := area_nonneg h
      rw [abs_of_nonneg (mul_nonneg (kap_pos hv).le h0)]
      have h1 : area p v ≤ X * Y := by
        unfold area
        exact mul_le_mul (by linarith [hp.2.1, hv.1.1]) (by linarith [hp.2.2, hv.1.2])
          (sub_nonneg.2 h.2) hX
      calc kap X Y v * area p v ≤ 1 * area p v := mul_le_mul_of_nonneg_right (kap_le hv) h0
        _ ≤ X * Y := by linarith
    · rw [hk, indicator_of_notMem (show v ∉ Iic p from h)]; simpa using mul_nonneg hX hY
  set R : Ω → ℝ := fun ω => -(a * (p.1 * p.2) + W.int k ω) with hR
  have mR : MemLp R 2 P := ((memLp_const _).add (memLp_int W _)).neg
  set L : Ω → ℝ := fun ω => ∫ v in Iic p, u0 W α β v ω ∂lam X Y with hL
  have hLB : L = fun ω => ∫ v, (Iic p).indicator (fun v => u0 W α β v ω) v ∂lam X Y := by
    ext ω; rw [hL, integral_indicator measurableSet_Iic]
  have mL : MemLp L 2 P := by rw [hLB]; exact mB
  set D : Ω → ℝ := fun ω => L ω - R ω with hD
  have mD : MemLp D 2 P := mL.sub mR
  -- both sides have the same inner product with every `g`, in particular with `D`
  obtain ⟨h, hhm, mh, hh⟩ := exists_kernel W mD
  have h1 : ∫ ω, L ω * D ω ∂P = ∫ ω, R ω * D ω ∂P := by
    rw [hLB, (hr.fubini mD).2]
    have hv : ∀ᵐ v ∂lam X Y, ∫ ω, (Iic p).indicator (fun v => u0 W α β v ω) v * D ω ∂P
        = (Iic p).indicator (fun v => -(a * ∫ ω, D ω ∂P + ∫ w, h w * kz X Y v w ∂lam X Y)) v := by
      filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
      by_cases hvp : v ∈ Iic p
      · simp only [indicator_of_mem hvp]
        have e : ∫ ω, u0 W α β v ω * D ω ∂P
            = ∫ ω, -(a * D ω + D ω * W.int (kz X Y v) ω) ∂P := by
          refine integral_congr_ae ?_
          filter_upwards [u0_eq hX hY W α β hv] with ω hω
          rw [hω]; simp only [ustar]; rw [← ha]; ring
        rw [e, integral_neg, integral_add ((mD.integrable one_le_two).const_mul a)
          (im mD (memLp_int W _)), integral_const_mul, hh _ (memLp_kz v)]
      · simp [indicator_of_notMem hvp]
    have j1 : Integrable (fun _ : ℝ × ℝ => a * ∫ ω, D ω ∂P) ((lam X Y).restrict (Iic p)) :=
      integrable_const _
    have j2 : Integrable (fun v => ∫ w, h w * kz X Y v w ∂lam X Y) ((lam X Y).restrict (Iic p)) :=
      (integrable_kz_prod mh p).integral_prod_left
    rw [integral_congr_ae hv, integral_indicator measurableSet_Iic, integral_neg,
      integral_add j1 j2,
      area_fubini mh hp, integral_const, measureReal_restrict_apply_univ]
    have hmeas : (lam X Y).real (Iic p) = p.1 * p.2 := by
      have := integral_ind_Iic hX hY hp
      rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at this
    have e2 : ∫ ω, R ω * D ω ∂P
        = ∫ ω, -(a * (p.1 * p.2) * D ω + D ω * W.int k ω) ∂P := by
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [hR]; ring
    rw [e2, integral_neg, integral_add ((mD.integrable one_le_two).const_mul _)
      (im mD (memLp_int W _)), integral_const_mul, hh _ mk, hmeas, smul_eq_mul]
    ring
  have h2 : ∫ ω, D ω ^ 2 ∂P = 0 := by
    have e : (fun ω => D ω ^ 2) = fun ω => L ω * D ω - R ω * D ω := by
      ext ω; simp only [hD]; ring
    rw [e, integral_sub (im mL mD) (im mR mD), h1, sub_self]
  have h3 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (D ω)) mD.integrable_sq).1 h2
  filter_upwards [h3] with ω hω
  have : D ω = 0 := by simpa using hω
  simp only [hD] at this
  linarith

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

/-- Kernel of the noise part of the optimal trajectory at the point `p`. -/
noncomputable def gk (X Y : ℝ) (p : ℝ × ℝ) : ℝ × ℝ → ℝ :=
  (Iic p).indicator fun v => 1 - kap X Y v * area p v

lemma memLp_kA (hX : 0 ≤ X) (hY : 0 ≤ Y) {p : ℝ × ℝ} (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    MemLp ((Iic p).indicator fun v => kap X Y v * area p v) 2 (lam X Y) := by
  refine memLp_of_bdd ((measurable_kap.mul (by unfold area; fun_prop)).indicator
    measurableSet_Iic) (C := X * Y) fun v hv => ?_
  by_cases h : v ≤ p
  · rw [indicator_of_mem (show v ∈ Iic p from h)]
    have h0 := area_nonneg h
    rw [abs_of_nonneg (mul_nonneg (kap_pos hv).le h0)]
    have h1 : area p v ≤ X * Y := by
      unfold area
      exact mul_le_mul (by linarith [hp.2.1, hv.1.1]) (by linarith [hp.2.2, hv.1.2])
        (sub_nonneg.2 h.2) hX
    calc kap X Y v * area p v ≤ 1 * area p v := mul_le_mul_of_nonneg_right (kap_le hv) h0
      _ ≤ X * Y := by linarith
  · rw [indicator_of_notMem (show v ∉ Iic p from h)]; simpa using mul_nonneg hX hY

lemma memLp_one_ind (p : ℝ × ℝ) : MemLp ((Iic p).indicator fun _ => (1:ℝ)) 2 (lam X Y) :=
  (memLp_const 1).indicator (measurableSet_Iic (a := p)).nullMeasurableSet

lemma gk_eq (p : ℝ × ℝ) : gk X Y p = ((Iic p).indicator fun _ => (1:ℝ))
    - (Iic p).indicator fun v => kap X Y v * area p v := by
  ext v; by_cases h : v ∈ Iic p <;> simp [gk, h]

lemma memLp_gk (hX : 0 ≤ X) (hY : 0 ≤ Y) {p : ℝ × ℝ} (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    MemLp (gk X Y p) 2 (lam X Y) := by
  rw [gk_eq]; exact (memLp_one_ind p).sub (memLp_kA hX hY hp)

/-- The optimal trajectory in closed form. -/
lemma state_u0 (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    state W α β (u0 W α β) p =ᵐ[P] fun ω =>
      (α p.1 + β p.2 - α 0 - cc α β X Y / (1 + X * Y) * (p.1 * p.2)) + W.int (gk X Y p) ω := by
  filter_upwards [int_u0 hX hY W α β hp,
    int_sub W (memLp_one_ind (X := X) (Y := Y) p) (memLp_kA hX hY hp)] with ω h1 h2
  rw [gk_eq, h2]
  simp only [state, h1, Pi.sub_apply, WhiteNoise.w]
  ring

lemma state_u0_Z (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) :
    state W α β (u0 W α β) (X, Y) =ᵐ[P] Lam W α β := by
  have hZ : (X, Y) ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) := ⟨⟨hX, hY⟩, le_rfl⟩
  have e : W.int (gk X Y (X, Y)) = W.int (kap X Y) := by
    refine int_congr W (memLp_gk hX hY hZ) memLp_kap ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    rw [gk, indicator_of_mem (show v ∈ Iic (X, Y) from hv.2)]
    linear_combination (-1 : ℝ) * kap_mul hv
  filter_upwards [state_u0 hX hY W α β hZ] with ω h1
  rw [h1, e]
  have hV : 0 < 1 + X * Y := by positivity
  simp only [Lam, cc]
  field_simp
  ring

/-- **Explicit optimal control** (second half of Problem 4: "to get the optimal control in the
explicit form"). The control
`u0(z) = -(c/(1+XY) + ∫∫_{[0,z]} dw(s,t)/(1+(X-s)(Y-t)))`
is admissible, its cost is `Jstar`, and the cost of any admissible control exceeds it by exactly
`E(ξ_u(Z)-ξ_{u0}(Z))² + ∫∫_G E(u-u0)²`. -/
theorem explicit_optimal_control (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y)
    (α β : ℝ → ℝ) :
    Admissible P F X Y (u0 W α β) ∧
    (∀ z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y), u0 W α β z =ᵐ[P] fun ω =>
      -(cc α β X Y / (1 + X * Y) + W.int ((Iic z).indicator (kap X Y)) ω)) ∧
    cost W α β (u0 W α β)
      = cc α β X Y ^ 2 / (1 + X * Y) + ∫ v, kap X Y v ∂lam X Y ∧
    ∀ u, Admissible P F X Y u → cost W α β u = cost W α β (u0 W α β)
      + ∫ ω, (state W α β u (X, Y) ω - state W α β (u0 W α β) (X, Y) ω) ^ 2 ∂P
      + ∫ v, (∫ ω, (u v ω - u0 W α β v ω) ^ 2 ∂P) ∂lam X Y := by
  have had := admissible_u0 hX hY W α β
  have hgen : ∀ u, Admissible P F X Y u → cost W α β u = Jstar α β X Y
      + ∫ ω, (state W α β u (X, Y) ω - state W α β (u0 W α β) (X, Y) ω) ^ 2 ∂P
      + ∫ v, (∫ ω, (u v ω - u0 W α β v ω) ^ 2 ∂P) ∂lam X Y := by
    intro u hu
    rw [square hX hY W α β hu]
    congr 1
    · congr 1
      refine integral_congr_ae ?_
      filter_upwards [state_u0_Z hX hY W α β] with ω hω
      rw [hω]
    · refine integral_congr_ae ?_
      filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
      refine integral_congr_ae ?_
      filter_upwards [u0_eq hX hY W α β hv] with ω hω
      rw [hω]
  have hcost : cost W α β (u0 W α β) = Jstar α β X Y := by
    rw [hgen _ had]; simp
  refine ⟨had, fun z hz => u0_eq hX hY W α β hz, hcost, fun u hu => ?_⟩
  rw [hcost]; exact hgen u hu

/-- `u0` is the unique optimal control. -/
theorem optimal_unique (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {u : ℝ × ℝ → Ω → ℝ} (hu : Admissible P F X Y u) :
    cost W α β (u0 W α β) ≤ cost W α β u ∧
    (cost W α β u = cost W α β (u0 W α β) → ∀ᵐ v ∂lam X Y, u v =ᵐ[P] u0 W α β v) := by
  obtain ⟨had, -, -, h⟩ := explicit_optimal_control hX hY W α β
  have h1 := h u hu
  have a1 : 0 ≤ ∫ ω, (state W α β u (X, Y) ω - state W α β (u0 W α β) (X, Y) ω) ^ 2 ∂P :=
    integral_nonneg fun ω => sq_nonneg _
  have a2 : 0 ≤ ∫ v, (∫ ω, (u v ω - u0 W α β v ω) ^ 2 ∂P) ∂lam X Y :=
    integral_nonneg fun v => integral_nonneg fun ω => sq_nonneg _
  refine ⟨by linarith, fun he => ?_⟩
  have h0 : ∫ v, (∫ ω, (u v ω - u0 W α β v ω) ^ 2 ∂P) ∂lam X Y = 0 := by linarith
  have hi : Integrable (Function.uncurry fun v ω => (u v ω - u0 W α β v ω) ^ 2)
      ((lam X Y).prod P) := (hu.sq.sub had.sq).integrable_sq
  have h2 := (integral_eq_zero_iff_of_nonneg
    (fun v => integral_nonneg fun ω => sq_nonneg _) hi.integral_prod_left).1 h0
  filter_upwards [h2, hi.prod_right_ae] with v hv hiv
  have h3 := (integral_eq_zero_iff_of_nonneg
    (fun ω => sq_nonneg (u v ω - u0 W α β v ω)) hiv).1 (by simpa using hv)
  filter_upwards [h3] with ω hω
  have : u v ω - u0 W α β v ω = 0 := by simpa using hω
  linarith

/-- **Presentation (24) is correct**: at every `z = (x,y) ∈ G`,
`u0(z) = (ξ(z) - E_z[ξ(X,y) + ξ(x,Y)]) / (1 + (X-x)(Y-y))`. -/
theorem presentation_24 (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    u0 W α β z =ᵐ[P] fun ω =>
      (state W α β (u0 W α β) z ω
        - (P[fun ω => state W α β (u0 W α β) (X, z.2) ω
            + state W α β (u0 W α β) (z.1, Y) ω | F z]) ω)
      / (1 + (X - z.1) * (Y - z.2)) := by
  set a := cc α β X Y / (1 + X * Y) with ha
  have hV : 0 < 1 + X * Y := by positivity
  have hca : cc α β X Y = a * (1 + X * Y) := by rw [ha]; field_simp
  have hp : (X, z.2) ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) := ⟨⟨hX, hz.1.2⟩, ⟨le_rfl, hz.2.2⟩⟩
  have hq : (z.1, Y) ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y) := ⟨⟨hz.1.1, hY⟩, ⟨hz.2.1, le_rfl⟩⟩
  have hpq : 0 ≤ (X - z.1) * (Y - z.2) :=
    mul_nonneg (sub_nonneg.2 hz.2.1) (sub_nonneg.2 hz.2.2)
  have mp := memLp_gk hX hY hp
  have mq := memLp_gk hX hY hq
  have mz := memLp_gk hX hY hz
  set bp := α X + β z.2 - α 0 - a * (X * z.2) with hbp
  set bq := α z.1 + β Y - α 0 - a * (z.1 * Y) with hbq
  -- the conditional expectation
  have hsum : (fun ω => state W α β (u0 W α β) (X, z.2) ω + state W α β (u0 W α β) (z.1, Y) ω)
      =ᵐ[P] (fun _ => bp + bq) + (W.int (gk X Y (X, z.2)) + W.int (gk X Y (z.1, Y))) := by
    filter_upwards [state_u0 hX hY W α β hp, state_u0 hX hY W α β hq] with ω h1 h2
    simp only [h1, h2, Pi.add_apply, hbp, hbq]
    ring
  have i1 := (memLp_int W (gk X Y (X, z.2))).integrable one_le_two
  have i2 := (memLp_int W (gk X Y (z.1, Y))).integrable one_le_two
  have hce : P[fun ω => state W α β (u0 W α β) (X, z.2) ω
        + state W α β (u0 W α β) (z.1, Y) ω | F z] =ᵐ[P] fun ω => (bp + bq)
        + (W.int ((Iic z).indicator (gk X Y (X, z.2))) ω
          + W.int ((Iic z).indicator (gk X Y (z.1, Y))) ω) := by
    refine (condExp_congr_ae hsum).trans ?_
    refine (condExp_add (integrable_const _) (i1.add i2) _).trans ?_
    filter_upwards [condExp_add i1 i2 (F z), condExp_int W z mp, condExp_int W z mq]
      with ω h1 h2 h3
    rw [Pi.add_apply, condExp_const (F.le z), h1, Pi.add_apply, h2, h3]
  -- kernels
  have mp' : MemLp ((Iic z).indicator (gk X Y (X, z.2))) 2 (lam X Y) :=
    mp.indicator (measurableSet_Iic (a := z)).nullMeasurableSet
  have mq' : MemLp ((Iic z).indicator (gk X Y (z.1, Y))) 2 (lam X Y) :=
    mq.indicator (measurableSet_Iic (a := z)).nullMeasurableSet
  have hker : W.int (gk X Y z - (Iic z).indicator (gk X Y (X, z.2))
        - (Iic z).indicator (gk X Y (z.1, Y)))
      = W.int ((-(1 + (X - z.1) * (Y - z.2))) • kz X Y z) := by
    refine int_congr W ((mz.sub mp').sub mq') ((memLp_kz z).const_smul _) ?_
    filter_upwards [ae_mem_G (X := X) (Y := Y)] with v hv
    by_cases hvz : v ≤ z
    · have h1 : v ∈ Iic ((X, z.2) : ℝ × ℝ) := ⟨hv.2.1, hvz.2⟩
      have h2 : v ∈ Iic ((z.1, Y) : ℝ × ℝ) := ⟨hvz.1, hv.2.2⟩
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gk, kz,
        indicator_of_mem (show v ∈ Iic z from hvz), indicator_of_mem h1, indicator_of_mem h2]
      have hk := kap_mul hv
      simp only [area] at hk ⊢
      linear_combination hk
    · simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, gk, kz,
        indicator_of_notMem (show v ∉ Iic z from hvz)]
      ring
  filter_upwards [u0_eq hX hY W α β hz, state_u0 hX hY W α β hz, hce,
    int_sub W (mz.sub mp') mq', int_sub W mz mp',
    int_smul W (memLp_kz (X := X) (Y := Y) z) (-(1 + (X - z.1) * (Y - z.2)))]
    with ω e1 e2 e3 e4 e5 e6
  rw [e1, e2, e3, eq_div_iff (by positivity)]
  rw [hker] at e4
  rw [e6] at e4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e4 e5
  simp only [ustar]
  rw [← ha]
  have hcc : α X + β Y - α 0 = a * (1 + X * Y) := hca
  simp only [hbp, hbq]
  linear_combination e4 + e5 + hcc

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

/-- `ζ = exp((I₀ - q²)/2)` (the source writes `e^{(1/2)(1-ξ²(Z))}`; the 1982 paper has the
infimum `I` in place of `1`, and the constant cancels in (23)). -/
noncomputable def zeta (I₀ q : ℝ) : ℝ := Real.exp ((I₀ - q ^ 2) / 2)

lemma hasDerivAt_zeta (I₀ q : ℝ) : HasDerivAt (zeta I₀) (-q * zeta I₀ q) q := by
  have h0 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * q) q := by simpa using hasDerivAt_pow 2 q
  have h : HasDerivAt (fun q : ℝ => (I₀ - q ^ 2) / 2) (-q) q :=
    ((h0.const_sub I₀).div_const 2).congr_deriv (by ring)
  have h2 : HasDerivAt (fun q : ℝ => Real.exp ((I₀ - q ^ 2) / 2))
      (Real.exp ((I₀ - q ^ 2) / 2) * (-q)) q := h.exp
  exact h2.congr_deriv (by unfold zeta; ring)

lemma deriv_zeta (I₀ : ℝ) : deriv (zeta I₀) = fun q => -q * zeta I₀ q :=
  funext fun q => (hasDerivAt_zeta I₀ q).deriv

lemma deriv_deriv_zeta (I₀ : ℝ) :
    deriv (deriv (zeta I₀)) = fun q => (q ^ 2 - 1) * zeta I₀ q := by
  rw [deriv_zeta]
  funext q
  have h1 : HasDerivAt (fun q : ℝ => -q) (-1) q := (hasDerivAt_id' q).neg
  have h2 : HasDerivAt (fun q => -q * zeta I₀ q)
      (-1 * zeta I₀ q + -q * (-q * zeta I₀ q)) q := h1.mul (hasDerivAt_zeta I₀ q)
  exact (h2.congr_deriv (by ring)).deriv

lemma zeta_eq (I₀ q : ℝ) : zeta I₀ q = Real.exp (I₀ / 2) * Real.exp (-q ^ 2 / 2) := by
  unfold zeta; rw [← Real.exp_add]; ring_nf

lemma exp_bound (q : ℝ) : (1 + q ^ 2 / 2) * Real.exp (-q ^ 2 / 2) ≤ 1 := by
  have h := Real.add_one_le_exp (q ^ 2 / 2)
  calc (1 + q ^ 2 / 2) * Real.exp (-q ^ 2 / 2)
      ≤ Real.exp (q ^ 2 / 2) * Real.exp (-q ^ 2 / 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add]; simp [neg_div]

/-- Normalizing constant `E exp(-(m+N)²/2)`, `N ~ N(0,v)`. -/
noncomputable def Zc (m : ℝ) (v : ℝ≥0) : ℝ :=
  Real.sqrt (1 / (1 + (v:ℝ))) * Real.exp (-m ^ 2 / (2 * (1 + (v:ℝ))))

lemma Zc_pos (m : ℝ) (v : ℝ≥0) : 0 < Zc m v := by
  have : (0:ℝ) < 1 + v := by positivity
  unfold Zc; positivity

lemma tilt (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ℝ) :
    gaussianPDFReal 0 v x * Real.exp (-(m + x) ^ 2 / 2)
      = Zc m v * gaussianPDFReal (-(m * v / (1 + v))) (v / (1 + v)) x := by
  have hv0 : (0:ℝ) < v := by exact_mod_cast pos_iff_ne_zero.2 hv
  have h1 : (0:ℝ) < 1 + v := by positivity
  simp only [gaussianPDFReal, Zc, NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
  have hs : Real.sqrt (2 * Real.pi * ((v:ℝ) / (1 + v)))
      = Real.sqrt (2 * Real.pi * v) * Real.sqrt (1 / (1 + (v:ℝ))) := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
  have hs1 : 0 < Real.sqrt (1 / (1 + (v:ℝ))) := Real.sqrt_pos.2 (by positivity)
  have hs2 : 0 < Real.sqrt (2 * Real.pi * v) := Real.sqrt_pos.2 (by positivity)
  rw [hs]
  have he : Real.exp (-(x - 0) ^ 2 / (2 * (v:ℝ))) * Real.exp (-(m + x) ^ 2 / 2)
      = Real.exp (-m ^ 2 / (2 * (1 + (v:ℝ))))
        * Real.exp (-(x - -(m * v / (1 + v))) ^ 2 / (2 * ((v:ℝ) / (1 + v)))) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp
    ring
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(x - 0) ^ 2 / (2 * (v:ℝ)))
        * Real.exp (-(m + x) ^ 2 / 2)
      = (Real.sqrt (2 * Real.pi * v))⁻¹ * (Real.exp (-(x - 0) ^ 2 / (2 * (v:ℝ)))
        * Real.exp (-(m + x) ^ 2 / 2)) := by ring
    _ = _ := by rw [he]; field_simp

lemma integral_tilt (m : ℝ) (v : ℝ≥0) (f : ℝ → ℝ) :
    ∫ x, f x * Real.exp (-(m + x) ^ 2 / 2) ∂gaussianReal 0 v
      = Zc m v * ∫ x, f x ∂gaussianReal (-(m * v / (1 + v))) (v / (1 + v)) := by
  by_cases hv : v = 0
  · subst hv
    simp [gaussianReal_zero_var, integral_dirac, Zc, mul_comm]
  · have hv' : v / (1 + v) ≠ 0 := div_ne_zero hv (by positivity)
    rw [integral_gaussianReal_eq_integral_smul hv, integral_gaussianReal_eq_integral_smul hv',
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [smul_eq_mul]
    linear_combination (f x) * tilt m hv x

lemma int_zeta' (I₀ m : ℝ) (v : ℝ≥0) :
    ∫ x, -(m + x) * zeta I₀ (m + x) ∂gaussianReal 0 v
      = -(Real.exp (I₀ / 2) * Zc m v * (m / (1 + v))) := by
  have e : (fun x => -(m + x) * zeta I₀ (m + x))
      = fun x => (-(Real.exp (I₀ / 2)) * (m + x)) * Real.exp (-(m + x) ^ 2 / 2) := by
    ext x; rw [zeta_eq]; ring
  have hi : Integrable (fun x : ℝ => x) (gaussianReal (-(m * v / (1 + v))) (v / (1 + v))) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have h1 : (0:ℝ) < 1 + v := by positivity
  have j1 : Integrable (fun _ : ℝ => m) (gaussianReal (-(m * v / (1 + v))) (v / (1 + v))) :=
    integrable_const _
  rw [e, integral_tilt, integral_const_mul, integral_add j1 hi, integral_id_gaussianReal]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  field_simp
  ring

lemma int_zeta'' (I₀ m : ℝ) (v : ℝ≥0) :
    ∫ x, ((m + x) ^ 2 - 1) * zeta I₀ (m + x) ∂gaussianReal 0 v
      = Real.exp (I₀ / 2) * Zc m v * ((m / (1 + v)) ^ 2 - 1 / (1 + v)) := by
  set μ' : ℝ := -(m * v / (1 + v)) with hμ
  set v' : ℝ≥0 := v / (1 + v) with hv'
  have e : (fun x => ((m + x) ^ 2 - 1) * zeta I₀ (m + x))
      = fun x => (Real.exp (I₀ / 2) * ((m ^ 2 - 1) + (2 * m * x + x ^ 2)))
        * Real.exp (-(m + x) ^ 2 / 2) := by
    ext x; rw [zeta_eq]; ring
  have hi : Integrable (fun x : ℝ => x) (gaussianReal μ' v') :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have m2 : MemLp (id : ℝ → ℝ) 2 (gaussianReal μ' v') := memLp_id_gaussianReal 2
  have hi2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal μ' v') := m2.integrable_sq
  have h2 : ∫ x, x ^ 2 ∂gaussianReal μ' v' = (v':ℝ) + μ' ^ 2 := by
    have := variance_eq_sub m2
    rw [variance_id_gaussianReal] at this
    simp only [Pi.pow_apply, id] at this
    rw [integral_id_gaussianReal] at this
    linarith
  have h1 : (0:ℝ) < 1 + v := by positivity
  have j1 : Integrable (fun _ : ℝ => m ^ 2 - 1) (gaussianReal μ' v') := integrable_const _
  have j2 : Integrable (fun x : ℝ => 2 * m * x) (gaussianReal μ' v') := hi.const_mul _
  rw [e, integral_tilt, integral_const_mul, integral_add j1 (ia j2 hi2), integral_add j2 hi2,
    integral_const_mul, integral_id_gaussianReal, h2]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [hμ, hv', NNReal.coe_div, NNReal.coe_add, NNReal.coe_one]
  field_simp
  ring

/-- Freezing lemma. -/
lemma condExp_freeze {Ω : Type*} {m₀ mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m₀ ≤ mΩ) {U N : Ω → ℝ}
    (hU : Measurable[m₀] U) (hN : Measurable N)
    (hind : Indep (MeasurableSpace.comap N inferInstance) m₀ P)
    {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, |g x| ≤ C) :
    P[fun ω => g (U ω + N ω) | m₀] =ᵐ[P] fun ω => ∫ x, g (U ω + x) ∂(P.map N) := by
  have hU' : Measurable U := hU.mono hm le_rfl
  have : IsProbabilityMeasure (P.map N) := inferInstance
  have hgm : Measurable fun p : ℝ × ℝ => g (p.1 + p.2) := hg.comp (measurable_fst.add measurable_snd)
  have hint : StronglyMeasurable fun u => ∫ x, g (u + x) ∂(P.map N) :=
    hgm.stronglyMeasurable.integral_prod_right'
  have hbi : ∀ u, |∫ x, g (u + x) ∂(P.map N)| ≤ C := fun u => by
    have := norm_integral_le_of_norm_le_const (μ := P.map N) (f := fun x => g (u + x))
      (Eventually.of_forall fun x => (hb (u + x)))
    simpa using this
  have hf : Integrable (fun ω => g (U ω + N ω)) P :=
    Integrable.of_bound (hg.comp (hU'.add hN)).aestronglyMeasurable C
      (Eventually.of_forall fun ω => hb _)
  have hh : Integrable (fun ω => ∫ x, g (U ω + x) ∂(P.map N)) P :=
    Integrable.of_bound (hint.measurable.comp hU').aestronglyMeasurable C
      (Eventually.of_forall fun ω => hbi _)
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hf (fun s _ _ => hh.integrableOn) ?_
    (hint.measurable.comp hU).stronglyMeasurable.aestronglyMeasurable
  intro s hs _
  -- the pair (1_s, U) is independent of N
  set T : Ω → ℝ × ℝ := fun ω => (s.indicator (fun _ => (1:ℝ)) ω, U ω) with hT
  have hTm : Measurable[m₀] T := (measurable_const.indicator hs).prodMk hU
  have hT' : Measurable T := hTm.mono hm le_rfl
  have hindF : IndepFun T N P := by
    have h' := indep_of_indep_of_le_right hind hTm.comap_le
    exact h'.symm
  have hprod := hindF.map_prod_eq_prod_map_map hT'.aemeasurable hN.aemeasurable
  have : IsProbabilityMeasure (P.map T) := inferInstance
  have hG : Measurable fun p : (ℝ × ℝ) × ℝ => p.1.1 * g (p.1.2 + p.2) := by fun_prop
  have h1T : ∀ᵐ t ∂(P.map T), |t.1| ≤ 1 := by
    rw [ae_map_iff hT'.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
    refine Eventually.of_forall fun ω => ?_
    by_cases h : ω ∈ s <;> simp [hT, h]
  have hGi : Integrable (fun p : (ℝ × ℝ) × ℝ => p.1.1 * g (p.1.2 + p.2))
      ((P.map T).prod (P.map N)) := by
    refine Integrable.of_bound hG.aestronglyMeasurable C ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1T] with p hp
    rw [Real.norm_eq_abs, abs_mul]
    calc |p.1.1| * |g (p.1.2 + p.2)| ≤ 1 * |g (p.1.2 + p.2)| :=
          mul_le_mul_of_nonneg_right hp (abs_nonneg _)
      _ ≤ C := by rw [one_mul]; exact hb _
  have l1 : ∫ ω in s, g (U ω + N ω) ∂P
      = ∫ p, p.1.1 * g (p.1.2 + p.2) ∂(P.map fun ω => (T ω, N ω)) := by
    rw [integral_map (hT'.prodMk hN).aemeasurable hG.aestronglyMeasurable,
      ← integral_indicator (hm s hs)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ s <;> simp [hT, h]
  have hG2 : Measurable fun t : ℝ × ℝ => t.1 * ∫ x, g (t.2 + x) ∂(P.map N) :=
    measurable_fst.mul (hint.measurable.comp measurable_snd)
  have l2 : ∫ ω in s, (∫ x, g (U ω + x) ∂(P.map N)) ∂P
      = ∫ t, t.1 * ∫ x, g (t.2 + x) ∂(P.map N) ∂(P.map T) := by
    rw [integral_map hT'.aemeasurable hG2.aestronglyMeasurable, ← integral_indicator (hm s hs)]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    by_cases h : ω ∈ s <;> simp [hT, h]
  rw [l1, l2, hprod, integral_prod _ hGi]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only
  rw [integral_const_mul]

lemma nnnorm_sq_toLp {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (lam X Y)) :
    ((‖hf.toLp f‖₊ ^ 2 : ℝ≥0) : ℝ) = ∫ v, f v * f v ∂lam X Y := by
  rw [← inner_toLp' hf hf, real_inner_self_eq_norm_sq, NNReal.coe_pow, coe_nnNorm]

/-- The ratio `E_z[ζ''(ξ)]/E_z[ζ'(ξ)]` for a Gaussian `ξ` whose conditional mean given `F_z` is
`r + ∫f₁dw` and whose conditional variance is `∫f₂²`. -/
lemma ratio (W : WhiteNoise P F X Y) (I₀ r : ℝ) {z : ℝ × ℝ} {f₁ f₂ : ℝ × ℝ → ℝ}
    (h₁ : MemLp f₁ 2 (lam X Y)) (h₂ : MemLp f₂ 2 (lam X Y))
    (s₁ : ∀ v, ¬ v ≤ z → f₁ v = 0) (s₂ : ∀ v, v ≤ z → f₂ v = 0) {ξ : Ω → ℝ}
    (hξ : ξ =ᵐ[P] fun ω => (r + W.int f₁ ω) + W.int f₂ ω) :
    (fun ω => (P[fun ω => deriv (deriv (zeta I₀)) (ξ ω) | F z]) ω
        / (P[fun ω => deriv (zeta I₀) (ξ ω) | F z]) ω) =ᵐ[P]
      fun ω => 1 / (r + W.int f₁ ω)
        - (r + W.int f₁ ω) / (1 + ∫ v, f₂ v * f₂ v ∂lam X Y) := by
  have had : AEStronglyMeasurable[F z] (fun ω => r + W.int f₁ ω) P := by
    have hw : AEStronglyMeasurable[F z] (W.int f₁) P := by
      rw [W_int_eq W h₁]
      refine W.adapted z _ ?_
      filter_upwards [h₁.coeFn_toLp] with v hv hz
      rw [hv, s₁ v hz]
    exact aestronglyMeasurable_const.add hw
  obtain ⟨U, hU, hUe⟩ := had
  have hN : Measurable (W.int f₂) := (sm_int W f₂).measurable
  have hind : Indep (MeasurableSpace.comap (W.int f₂) inferInstance) (F z) P := by
    rw [W_int_eq W h₂]
    refine W.indep z _ ?_
    filter_upwards [h₂.coeFn_toLp] with v hv hz
    rw [hv, s₂ v hz]
  set s : ℝ≥0 := ‖h₂.toLp f₂‖₊ ^ 2 with hs
  have hlaw : P.map (W.int f₂) = gaussianReal 0 s := map_int W h₂
  have hsr : (s:ℝ) = ∫ v, f₂ v * f₂ v ∂lam X Y := nnnorm_sq_toLp h₂
  have hξ' : ξ =ᵐ[P] fun ω => U ω + W.int f₂ ω := by
    filter_upwards [hξ, hUe] with ω h1 h2
    rw [h1, h2]
  have hzm : Measurable (zeta I₀) := by unfold zeta; fun_prop
  have m1 : Measurable fun q : ℝ => -q * zeta I₀ q := measurable_id.neg.mul hzm
  have m2 : Measurable fun q : ℝ => (q ^ 2 - 1) * zeta I₀ q :=
    ((measurable_id.pow_const 2).sub_const 1).mul hzm
  have hE : 0 < Real.exp (I₀ / 2) := Real.exp_pos _
  have b1 : ∀ q : ℝ, |-q * zeta I₀ q| ≤ Real.exp (I₀ / 2) := fun q => by
    rw [zeta_eq, abs_mul, abs_neg, abs_of_pos (mul_pos hE (Real.exp_pos _))]
    have h := exp_bound q
    have hq : |q| ≤ 1 + q ^ 2 / 2 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg (q - 1), sq_nonneg (q + 1)]
    have : |q| * Real.exp (-q ^ 2 / 2) ≤ 1 :=
      (mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le).trans h
    calc |q| * (Real.exp (I₀ / 2) * Real.exp (-q ^ 2 / 2))
        = Real.exp (I₀ / 2) * (|q| * Real.exp (-q ^ 2 / 2)) := by ring
      _ ≤ Real.exp (I₀ / 2) * 1 := mul_le_mul_of_nonneg_left this hE.le
      _ = _ := mul_one _
  have b2 : ∀ q : ℝ, |(q ^ 2 - 1) * zeta I₀ q| ≤ 2 * Real.exp (I₀ / 2) := fun q => by
    rw [zeta_eq, abs_mul, abs_of_pos (mul_pos hE (Real.exp_pos _))]
    have h := exp_bound q
    have hq : |q ^ 2 - 1| ≤ 2 * (1 + q ^ 2 / 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg q]
    have : |q ^ 2 - 1| * Real.exp (-q ^ 2 / 2) ≤ 2 := by
      calc _ ≤ 2 * (1 + q ^ 2 / 2) * Real.exp (-q ^ 2 / 2) :=
            mul_le_mul_of_nonneg_right hq (Real.exp_pos _).le
        _ = 2 * ((1 + q ^ 2 / 2) * Real.exp (-q ^ 2 / 2)) := by ring
        _ ≤ 2 := by linarith
    calc |q ^ 2 - 1| * (Real.exp (I₀ / 2) * Real.exp (-q ^ 2 / 2))
        = Real.exp (I₀ / 2) * (|q ^ 2 - 1| * Real.exp (-q ^ 2 / 2)) := by ring
      _ ≤ Real.exp (I₀ / 2) * 2 := mul_le_mul_of_nonneg_left this hE.le
      _ = _ := mul_comm _ _
  have c1 : P[fun ω => deriv (zeta I₀) (ξ ω) | F z] =ᵐ[P]
      fun ω => -(Real.exp (I₀ / 2) * Zc (U ω) s * (U ω / (1 + s))) := by
    refine (condExp_congr_ae (g := fun ω => -(U ω + W.int f₂ ω) * zeta I₀ (U ω + W.int f₂ ω))
      ?_).trans ((condExp_freeze (F.le z) hU.measurable hN hind m1 b1).trans ?_)
    · filter_upwards [hξ'] with ω h
      rw [h, deriv_zeta]
    · refine Eventually.of_forall fun ω => ?_
      simp only
      rw [hlaw]; exact int_zeta' I₀ (U ω) s
  have c2 : P[fun ω => deriv (deriv (zeta I₀)) (ξ ω) | F z] =ᵐ[P]
      fun ω => Real.exp (I₀ / 2) * Zc (U ω) s * ((U ω / (1 + s)) ^ 2 - 1 / (1 + s)) := by
    refine (condExp_congr_ae
      (g := fun ω => ((U ω + W.int f₂ ω) ^ 2 - 1) * zeta I₀ (U ω + W.int f₂ ω))
      ?_).trans ((condExp_freeze (F.le z) hU.measurable hN hind m2 b2).trans ?_)
    · filter_upwards [hξ'] with ω h
      rw [h, deriv_deriv_zeta]
    · refine Eventually.of_forall fun ω => ?_
      simp only
      rw [hlaw]; exact int_zeta'' I₀ (U ω) s
  filter_upwards [c1, c2, hUe] with ω e1 e2 e3
  rw [e1, e2, e3, ← hsr]
  have h1 : (0:ℝ) < 1 + s := by positivity
  have hZ := Zc_pos (U ω) s
  by_cases h0 : U ω = 0
  · simp [h0]
  · field_simp
    ring

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Shaikhet

set_option linter.unusedSectionVars false

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration (ℝ × ℝ) mΩ} {X Y : ℝ}

/-- The right-hand side of (23) at `z`, as a function of `m = E⁰_z[ξ(Z)]`, the conditional mean
of the terminal state under the driftless law (see `formula_23`). -/
noncomputable def phi23 (X Y : ℝ) (z : ℝ × ℝ) (m : ℝ) : ℝ :=
  1 / m - m / (1 + (X * Y - z.1 * z.2))

lemma compl_mass (hX : 0 ≤ X) (hY : 0 ≤ Y) {z : ℝ × ℝ}
    (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    ∫ v, (Iic z)ᶜ.indicator (fun _ => (1:ℝ)) v * (Iic z)ᶜ.indicator (fun _ => (1:ℝ)) v ∂lam X Y
      = X * Y - z.1 * z.2 := by
  have e : (fun v => (Iic z)ᶜ.indicator (fun _ => (1:ℝ)) v * (Iic z)ᶜ.indicator (fun _ => (1:ℝ)) v)
      = fun v => 1 - (Iic z).indicator (fun _ => (1:ℝ)) v := by
    ext v; by_cases h : v ∈ Iic z
    · simp [h]
    · simp [h]
  rw [e, integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Iic),
    integral_ind_Iic hX hY hz, integral_const, lam_real_univ hX hY]
  simp

/-- **Presentation (23) evaluated.** Under the driftless law (`u = 0`, which is the law used in
the 1982 derivation), for every constant `I₀`,
`E_z[D²ζ] / E_z[D¹ζ] = 1/m - m/(1 + XY - xy)` with `m = c + w(z)`. -/
theorem formula_23 (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) (I₀ : ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) :
    (fun ω => (P[fun ω => deriv (deriv (zeta I₀)) (state W α β (fun _ _ => 0) (X, Y) ω) | F z]) ω
        / (P[fun ω => deriv (zeta I₀) (state W α β (fun _ _ => 0) (X, Y) ω) | F z]) ω) =ᵐ[P]
      fun ω => phi23 X Y z (cc α β X Y + W.w z ω) := by
  have h₂ : MemLp ((Iic z)ᶜ.indicator fun _ => (1:ℝ)) 2 (lam X Y) :=
    (memLp_const 1).indicator (measurableSet_Iic (a := z)).compl.nullMeasurableSet
  have hst : state W α β (fun _ _ => 0) (X, Y) =ᵐ[P] fun ω =>
      (cc α β X Y + W.int ((Iic z).indicator fun _ => 1) ω)
        + W.int ((Iic z)ᶜ.indicator fun _ => 1) ω := by
    have := int_add W (memLp_one_ind (X := X) (Y := Y) z) h₂
    rw [Set.indicator_self_add_compl] at this
    filter_upwards [this] with ω hω
    rw [state_Z, hω]
    simp only [integral_zero, Pi.add_apply]
    ring
  have := ratio W I₀ (cc α β X Y) (memLp_one_ind (X := X) (Y := Y) z) h₂
    (fun v hv => indicator_of_notMem (show v ∉ Iic z from hv) _)
    (fun v hv => indicator_of_notMem (show v ∉ (Iic z)ᶜ from fun h => h hv) _) hst
  rw [compl_mass hX hY hz] at this
  exact this

lemma not_integrable_inv {μ : ℝ} {v : ℝ≥0} (hv : v ≠ 0) :
    ¬ Integrable (fun x : ℝ => x⁻¹) (gaussianReal μ v) := by
  intro h
  have hc : Continuous (gaussianPDFReal μ v) := by
    unfold gaussianPDFReal; fun_prop
  rw [gaussianReal_of_var_ne_zero μ hv] at h
  have h2 : Integrable (fun x : ℝ => gaussianPDFReal μ v x * x⁻¹) volume := by
    have := (integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF μ v)
      (Eventually.of_forall fun x => gaussianPDF_lt_top)).1 h
    simpa [toReal_gaussianPDF] using this
  have h3 : IntervalIntegrable (fun x : ℝ => gaussianPDFReal μ v x * x⁻¹) volume 0 1 :=
    h2.intervalIntegrable
  have h4 : IntervalIntegrable
      (fun x : ℝ => (gaussianPDFReal μ v x)⁻¹ * (gaussianPDFReal μ v x * x⁻¹)) volume 0 1 :=
    h3.continuousOn_mul
      ((hc.inv₀ fun x => (gaussianPDFReal_pos μ v x hv).ne').continuousOn)
  have h5 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
    refine h4.congr fun x _ => ?_
    have := (gaussianPDFReal_pos μ v x hv).ne'
    field_simp
  rw [intervalIntegrable_inv_iff] at h5
  rcases h5 with h | h
  · norm_num at h
  · exact h (by simp)

lemma gk_pos {z v : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y))
    (hv : v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) (hvz : v ≤ z) : 0 < gk X Y z v := by
  rw [gk, indicator_of_mem (show v ∈ Iic z from hvz)]
  have h1 := kap_mul hv
  have h2 := kap_pos hv
  have h3 : area z v ≤ area (X, Y) v := by
    unfold area
    exact mul_le_mul (by linarith [hz.2.1]) (by linarith [hz.2.2]) (sub_nonneg.2 hvz.2)
      (sub_nonneg.2 hv.2.1)
  have h4 := mul_le_mul_of_nonneg_left h3 h2.le
  nlinarith

lemma sq_mass_pos {f : ℝ × ℝ → ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (hf : MemLp f 2 (lam X Y))
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) (h1 : 0 < z.1) (h2 : 0 < z.2)
    (hpos : ∀ v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y), v ≤ z → 0 < f v) :
    0 < ∫ v, f v * f v ∂lam X Y := by
  rcases (integral_nonneg (μ := lam X Y) fun v => mul_self_nonneg (f v)).lt_or_eq with h | h
  · exact h
  · exfalso
    have h0 := (integral_eq_zero_iff_of_nonneg (fun v => mul_self_nonneg (f v))
      (hf.integrable_mul hf)).1 h.symm
    have hnull : lam X Y (Iic z) = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 (h0.and ae_mem_G))
      intro v hv hcon
      have := hpos v hcon.2 hv
      have h3 : f v * f v = 0 := hcon.1
      nlinarith
    have hm : (lam X Y).real (Iic z) = z.1 * z.2 := by
      have := integral_ind_Iic hX hY hz
      rwa [integral_indicator_const _ measurableSet_Iic, smul_eq_mul, mul_one] at this
    rw [measureReal_def, hnull] at hm
    have := mul_pos h1 h2
    simp at hm
    rcases hm with h | h <;> simp [h] at *

/-- **(23) is not the optimal control.** Along the optimal trajectory the right-hand side of (23),
read as the feedback functional of `m(z) = c + ξ(z) - ξ(x,0) - ξ(0,y) + ξ(0,0)`, does not coincide
with `u0(z)` at any interior point: it is not even integrable. -/
theorem presentation_23_ne (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) (h1 : 0 < z.1) (h2 : 0 < z.2) :
    ¬ (u0 W α β z =ᵐ[P] fun ω => phi23 X Y z
      (cc α β X Y + (state W α β (u0 W α β) z ω - (α z.1 + β z.2 - α 0)))) := by
  intro hcon
  set r := cc α β X Y - cc α β X Y / (1 + X * Y) * (z.1 * z.2) with hr
  have mg := memLp_gk hX hY hz
  set m : Ω → ℝ := fun ω => r + W.int (gk X Y z) ω with hm
  have mm : MemLp m 2 P := (memLp_const r).add (memLp_int W _)
  have hmm : Measurable m := measurable_const.add (sm_int W _).measurable
  have hinv : (fun ω => (m ω)⁻¹) =ᵐ[P] fun ω =>
      ustar W α β z ω + m ω / (1 + (X * Y - z.1 * z.2)) := by
    filter_upwards [hcon, u0_eq hX hY W α β hz, state_u0 hX hY W α β hz] with ω e1 e2 e3
    rw [e2, e3] at e1
    have : cc α β X Y + (α z.1 + β z.2 - α 0 - cc α β X Y / (1 + X * Y) * (z.1 * z.2)
        + W.int (gk X Y z) ω - (α z.1 + β z.2 - α 0)) = m ω := by rw [hm, hr]; ring
    rw [this, phi23] at e1
    rw [e1, one_div]; ring
  have hi : Integrable (fun ω => (m ω)⁻¹) P :=
    (((memLp_ustar W α β z).integrable one_le_two).add
      ((mm.integrable one_le_two).div_const _)).congr hinv.symm
  set s : ℝ≥0 := ‖mg.toLp (gk X Y z)‖₊ ^ 2 with hs
  have hsne : s ≠ 0 := by
    have hp := sq_mass_pos hX hY mg hz h1 h2 fun v hv hvz => gk_pos hz hv hvz
    rw [← nnnorm_sq_toLp mg] at hp
    intro h
    rw [← hs, h] at hp
    simp at hp
  have hlaw : P.map m = gaussianReal r s := by
    have e : m = (fun x => r + x) ∘ W.int (gk X Y z) := rfl
    rw [e, ← Measure.map_map (by fun_prop) (sm_int W _).measurable, map_int W mg,
      gaussianReal_map_const_add]
    simp [hs]
  have := (integrable_map_measure (μ := P) (f := m) (g := fun x : ℝ => x⁻¹)
    measurable_inv.aestronglyMeasurable hmm.aemeasurable).2 hi
  rw [hlaw] at this
  exact not_integrable_inv hsne this

/-- The other reading of (23), with `E_z` and `ξ(Z)` both taken along the optimal trajectory:
the ratio equals `1/M - M/(1+V)` with `M = -u0(z)`, and it differs from `u0(z)` almost surely. -/
theorem presentation_23_ne' (hX : 0 ≤ X) (hY : 0 ≤ Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ)
    (I₀ : ℝ) {z : ℝ × ℝ} (hz : z ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y)) (h1 : 0 < z.1) (h2 : 0 < z.2) :
    ∀ᵐ ω ∂P, u0 W α β z ω ≠
      (P[fun ω => deriv (deriv (zeta I₀)) (state W α β (u0 W α β) (X, Y) ω) | F z]) ω
        / (P[fun ω => deriv (zeta I₀) (state W α β (u0 W α β) (X, Y) ω) | F z]) ω := by
  set a := cc α β X Y / (1 + X * Y) with ha
  have h₂ : MemLp ((Iic z)ᶜ.indicator (kap X Y)) 2 (lam X Y) :=
    memLp_kap.indicator (measurableSet_Iic (a := z)).compl.nullMeasurableSet
  have hst : state W α β (u0 W α β) (X, Y) =ᵐ[P] fun ω =>
      (a + W.int (kz X Y z) ω) + W.int ((Iic z)ᶜ.indicator (kap X Y)) ω := by
    have := int_add W (memLp_kz (X := X) (Y := Y) z) h₂
    rw [kz, Set.indicator_self_add_compl] at this
    filter_upwards [this, state_u0_Z hX hY W α β] with ω h1 h2
    rw [h2, Lam, h1, ← ha]
    simp only [Pi.add_apply, kz]
    ring
  have hratio := ratio W I₀ a (memLp_kz (X := X) (Y := Y) z) h₂
    (fun v hv => indicator_of_notMem (show v ∉ Iic z from hv) _)
    (fun v hv => indicator_of_notMem (show v ∉ (Iic z)ᶜ from fun h => h hv) _) hst
  set V := ∫ v, (Iic z)ᶜ.indicator (kap X Y) v * (Iic z)ᶜ.indicator (kap X Y) v ∂lam X Y with hV
  have hV0 : 0 ≤ V := integral_nonneg fun v => mul_self_nonneg _
  -- `M ≠ 0` almost surely
  have hM : ∀ᵐ ω ∂P, a + W.int (kz X Y z) ω ≠ 0 := by
    have mk := memLp_kz (X := X) (Y := Y) z
    set s : ℝ≥0 := ‖mk.toLp (kz X Y z)‖₊ ^ 2 with hs
    have hsne : s ≠ 0 := by
      have hp := sq_mass_pos hX hY mk hz h1 h2 fun v hv hvz => by
        rw [kz, indicator_of_mem (show v ∈ Iic z from hvz)]; exact kap_pos hv
      rw [← nnnorm_sq_toLp mk] at hp
      intro h
      rw [← hs, h] at hp
      simp at hp
    have hlaw : P.map (W.int (kz X Y z)) = gaussianReal 0 s := map_int W mk
    have hnull : (gaussianReal 0 s) {-a} = 0 := by
      have := nullSingletonClass_gaussianReal (μ := 0) hsne
      exact measure_singleton _
    rw [← hlaw, Measure.map_apply (sm_int W _).measurable (measurableSet_singleton _)] at hnull
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) hnull
    simp only [ne_eq, not_not, mem_ofPred_eq] at hω
    simp only [mem_preimage, mem_singleton_iff]
    linarith
  filter_upwards [hratio, hM, u0_eq hX hY W α β hz] with ω e1 e2 e3
  rw [e1, e3]
  intro hcon
  simp only [ustar, ← ha] at hcon
  set M := a + W.int (kz X Y z) ω with hMdef
  have hVp : (0:ℝ) < 1 + V := by linarith
  have h5 : -(M * M) * (1 + V) = (1 + V) - M * M := by
    have h6 : -M * (M * (1 + V)) = (1 / M - M / (1 + V)) * (M * (1 + V)) := by rw [hcon]
    have h7 : (1 / M - M / (1 + V)) * (M * (1 + V)) = (1 + V) - M * M := by field_simp
    linarith
  nlinarith [mul_self_nonneg M, mul_nonneg (mul_self_nonneg M) hV0]

/-! ### The value claimed by the 1982 theorem -/

lemma integral_k2 (hX : 0 < X) (hY : 0 < Y) :
    ∫ v, 1 / (1 + (X - v.1) * Y) ∂lam X Y = Real.log (1 + X * Y) := by
  have e : lam X Y = ((volume : Measure ℝ).restrict (Icc 0 X)).prod
      ((volume : Measure ℝ).restrict (Icc 0 Y)) := by
    unfold lam
    rw [Icc_prod_eq, Measure.volume_eq_prod, Measure.prod_restrict]
  have e2 : (fun v : ℝ × ℝ => 1 / (1 + (X - v.1) * Y))
      = fun v : ℝ × ℝ => (fun s : ℝ => 1 / (1 + (X - s) * Y)) v.1 * (fun _ : ℝ => (1:ℝ)) v.2 := by
    ext v; simp
  have e3 := integral_prod_mul (μ := (volume : Measure ℝ).restrict (Icc 0 X))
    (ν := (volume : Measure ℝ).restrict (Icc 0 Y)) (fun s : ℝ => 1 / (1 + (X - s) * Y))
    (fun _ : ℝ => (1 : ℝ))
  rw [e, e2, e3]
  have hi : ∫ s in Icc 0 X, 1 / (1 + (X - s) * Y) = Real.log (1 + X * Y) / Y := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hX.le]
    have hpos : ∀ s ∈ uIcc 0 X, 0 < 1 + (X - s) * Y := by
      intro s hs
      rw [uIcc_of_le hX.le] at hs
      have := mul_nonneg (sub_nonneg.2 hs.2) hY.le
      linarith
    have hd : ∀ s ∈ uIcc 0 X, HasDerivAt (fun s => -(Real.log (1 + (X - s) * Y)) / Y)
        (1 / (1 + (X - s) * Y)) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => 1 + (X - s) * Y) (-Y) s := by
        have := ((((hasDerivAt_id s).const_sub X).mul_const Y).const_add 1)
        simpa using this
      have h2 := ((h1.log (hpos s hs).ne').neg).div_const Y
      convert h2 using 1
      have := (hpos s hs).ne'
      field_simp
    have hc : ContinuousOn (fun s : ℝ => 1 / (1 + (X - s) * Y)) (uIcc 0 X) :=
      continuousOn_const.div (continuous_const.add
        ((continuous_const.sub continuous_id).mul continuous_const)).continuousOn
        fun s hs => (hpos s hs).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
    simp
    ring
  rw [hi]
  simp only [integral_const, measureReal_restrict_apply_univ, Real.volume_real_Icc, sub_zero,
    max_eq_left hY.le, smul_eq_mul, mul_one]
  field_simp

lemma log_lt_integral_kap (hX : 0 < X) (hY : 0 < Y) :
    Real.log (1 + X * Y) < ∫ v, kap X Y v ∂lam X Y := by
  have hk2m : Measurable fun v : ℝ × ℝ => 1 / (1 + (X - v.1) * Y) := by fun_prop
  have hk2 : MemLp (fun v : ℝ × ℝ => 1 / (1 + (X - v.1) * Y)) 2 (lam X Y) :=
    memLp_of_bdd hk2m (C := 1) fun v hv => by
      have h := mul_nonneg (sub_nonneg.2 hv.2.1) hY.le
      rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]
      linarith
  have i1 := hk2.integrable one_le_two
  have i2 := (memLp_kap (X := X) (Y := Y)).integrable one_le_two
  have hle : ∀ v ∈ Icc ((0:ℝ), (0:ℝ)) (X, Y), 1 / (1 + (X - v.1) * Y) ≤ kap X Y v := by
    intro v hv
    have h0 := area_nonneg hv.2
    unfold kap
    unfold area at h0
    refine one_div_le_one_div_of_le (by simpa using by linarith) ?_
    have := mul_le_mul_of_nonneg_left (show Y - v.2 ≤ Y by linarith [hv.1.2])
      (sub_nonneg.2 hv.2.1)
    simpa using this
  have hmono : ∫ v, 1 / (1 + (X - v.1) * Y) ∂lam X Y ≤ ∫ v, kap X Y v ∂lam X Y :=
    integral_mono_ae i1 i2 (by filter_upwards [ae_mem_G] with v hv using hle v hv)
  rw [integral_k2 hX hY] at hmono
  refine lt_of_le_of_ne hmono fun heq => ?_
  have hz : ∫ v, (kap X Y v - 1 / (1 + (X - v.1) * Y)) ∂lam X Y = 0 := by
    rw [integral_sub i2 i1, integral_k2 hX hY, ← heq, sub_self]
  have h0 := (integral_eq_zero_iff_of_nonneg_ae (by
    filter_upwards [ae_mem_G] with v hv using sub_nonneg.2 (hle v hv)) (i2.sub i1)).1 hz
  have hnull : lam X Y (Icc (0, Y / 2) (X / 2, Y)) = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 h0)
    intro v hv hcon
    have h3 : kap X Y v - 1 / (1 + (X - v.1) * Y) = 0 := hcon
    have a1 : v.1 ≤ X / 2 := hv.2.1
    have a2 : Y / 2 ≤ v.2 := hv.1.2
    have a3 : v.2 ≤ Y := hv.2.2
    have b1 : 0 < X - v.1 := by linarith
    have b2 := mul_nonneg b1.le (sub_nonneg.2 a3)
    have h4 : 1 / (1 + (X - v.1) * Y) < kap X Y v := by
      unfold kap
      refine one_div_lt_one_div_of_lt (by linarith) ?_
      have := mul_lt_mul_of_pos_left (show Y - v.2 < Y by linarith) b1
      linarith
    linarith
  have hm : (lam X Y).real (Icc (0, Y / 2) (X / 2, Y)) = X / 2 * (Y / 2) := by
    unfold lam
    rw [measureReal_restrict_apply measurableSet_Icc, inter_eq_left.2, volume_Icc_real,
      indicator_of_mem (show ((0:ℝ), Y / 2) ∈ Iic (X / 2, Y) from ⟨by positivity, by simp; linarith⟩)]
    · unfold area; simp; left; ring
    · intro v hv
      exact ⟨⟨hv.1.1, le_trans (by positivity) hv.1.2⟩, ⟨le_trans hv.2.1 (by linarith), hv.2.2⟩⟩
  rw [measureReal_def, hnull] at hm
  have : 0 < X / 2 * (Y / 2) := by positivity
  simp at hm
  rcases hm with h | h <;> linarith

/-- **The value claimed in 1982 is not attained by any admissible control.**
`-2 ln E⁰ exp(-ξ²(Z)/2) = ln(1+XY) + c²/(1+XY)`, and every admissible control costs strictly more.
In particular the infimum is not that number and no control satisfying the 1982 equality
condition, from which (23) is derived, exists. -/
theorem claimed_value_lt (hX : 0 < X) (hY : 0 < Y) (W : WhiteNoise P F X Y) (α β : ℝ → ℝ) :
    -2 * Real.log (∫ ω, Real.exp (-(state W α β (fun _ _ => 0) (X, Y) ω) ^ 2 / 2) ∂P)
        = Real.log (1 + X * Y) + cc α β X Y ^ 2 / (1 + X * Y) ∧
    ∀ u, Admissible P F X Y u →
      Real.log (1 + X * Y) + cc α β X Y ^ 2 / (1 + X * Y) < cost W α β u := by
  constructor
  · set c := cc α β X Y with hc
    have m1 : MemLp (fun _ : ℝ × ℝ => (1:ℝ)) 2 (lam X Y) := memLp_const 1
    set s : ℝ≥0 := ‖m1.toLp _‖₊ ^ 2 with hs
    have hsr : (s:ℝ) = X * Y := by
      rw [hs, nnnorm_sq_toLp m1]
      simp [lam_real_univ hX.le hY.le]
    have e : ∫ ω, Real.exp (-(state W α β (fun _ _ => 0) (X, Y) ω) ^ 2 / 2) ∂P
        = ∫ x, 1 * Real.exp (-(c + x) ^ 2 / 2) ∂gaussianReal 0 s := by
      have hl : P.map (W.int fun _ => 1) = gaussianReal 0 s := map_int W m1
      rw [← hl, integral_map (sm_int W _).measurable.aemeasurable
        (by fun_prop)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [state_Z, integral_zero, add_zero, one_mul, ← hc]
    rw [e, integral_tilt]
    simp only [integral_const, probReal_univ, smul_eq_mul, mul_one, Zc, hsr]
    have hV : 0 < 1 + X * Y := by positivity
    rw [Real.log_mul (Real.sqrt_pos.2 (by positivity)).ne' (Real.exp_pos _).ne', Real.log_exp,
      Real.log_sqrt (by positivity), Real.log_div one_ne_zero hV.ne', Real.log_one]
    field_simp
    ring
  · intro u hu
    have h1 := (optimal_unique hX.le hY.le W α β hu).1
    have h2 := (explicit_optimal_control hX.le hY.le W α β).2.2.1
    have h3 := log_lt_integral_kap hX hY
    linarith

end Shaikhet

end

section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Shaikhet

set_option linter.unusedSectionVars false

namespace Iso

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H]

/-- Finite-dimensional laws of the isonormal process on `H`. -/
noncomputable def fam (J : Finset H) : Measure (J → ℝ) :=
  (multivariateGaussian 0 (Matrix.gram ℝ (fun f : J => (f : H)))).map
    (MeasurableEquiv.toLp 2 (J → ℝ)).symm

lemma fam_eq (J : Finset H) : fam J
    = (multivariateGaussian 0 (Matrix.gram ℝ (fun f : J => (f : H)))).map WithLp.ofLp := rfl

instance (J : Finset H) : IsProbabilityMeasure (fam J) := by
  rw [fam_eq]; infer_instance

lemma isProjective : IsProjectiveMeasureFamily (α := fun _ : H => ℝ) fam := by
  intro I J hJI
  have h2 : MeasurePreserving (EuclideanSpace.restrict₂ hJI)
      (multivariateGaussian 0 (Matrix.gram ℝ (fun f : I => (f : H))))
      (multivariateGaussian 0 (Matrix.gram ℝ (fun f : J => (f : H)))) :=
    measurePreserving_restrict₂_multivariateGaussian (Matrix.posSemidef_gram ℝ _) hJI
  have h3 : MeasurePreserving (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ))
      (multivariateGaussian 0 (Matrix.gram ℝ (fun f : J => (f : H)))) (fam J) :=
    ⟨by fun_prop, rfl⟩
  rw [fam_eq I, Measure.map_map]
  · exact (h3.comp h2).map_eq.symm
  · exact Finset.measurable_restrict₂ _
  · fun_prop

/-- The isonormal Gaussian measure on `ℝ^H`. -/
noncomputable def mu (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq H] :
    Measure (H → ℝ) := projectiveLimit fam (isProjective (H := H))

instance : IsProbabilityMeasure (mu H) := isProbabilityMeasure_projectiveLimit _

lemma map_restrict (J : Finset H) : (mu H).map J.restrict = fam J :=
  isProjectiveLimit_projectiveLimit isProjective J

instance (J : Finset H) : IsGaussian (fam J) := by
  rw [fam, show ⇑(MeasurableEquiv.toLp 2 (J → ℝ)).symm = ⇑(EuclideanSpace.equiv J ℝ) from rfl]
  infer_instance

lemma gaussianProcess : IsGaussianProcess (fun (f : H) (ω : H → ℝ) => ω f) (mu H) := by
  refine ⟨fun J => ?_⟩
  have h : HasGaussianLaw (J.restrict : (H → ℝ) → (J → ℝ)) (mu H) :=
    ⟨J.measurable_restrict.aemeasurable, by rw [map_restrict]; infer_instance⟩
  exact h

lemma integral_id_fam (J : Finset H) : ∫ x, x ∂(fam J) = 0 := by
  have h : ∫ x, x ∂(fam J) = ∫ x, WithLp.ofLp x
      ∂multivariateGaussian 0 (Matrix.gram ℝ (fun f : J => (f : H))) := by
    simp [fam, integral_map_equiv]
  rw [h, ← PiLp.coe_continuousLinearEquiv 2 ℝ, ContinuousLinearEquiv.integral_comp_id_comm,
    integral_id_multivariateGaussian, map_zero]

lemma integral_eval_fam (J : Finset H) (s : J) : ∫ x, x s ∂(fam J) = 0 := by
  conv => enter [1, 2]; change fun x ↦ ContinuousLinearMap.proj (R := ℝ) s x
  rw [ContinuousLinearMap.integral_comp_id_comm, integral_id_fam, map_zero]
  exact IsGaussian.integrable_id

lemma memLp (f : H) : MemLp (fun ω : H → ℝ => ω f) 2 (mu H) :=
  (gaussianProcess.hasGaussianLaw_eval f).memLp_two

lemma mean (f : H) : ∫ ω, ω f ∂mu H = 0 := by
  have hf : f ∈ ({f} : Finset H) := by simp
  have h := integral_eval_fam ({f} : Finset H) ⟨f, hf⟩
  have h2 := integral_map (μ := mu H)
    (φ := (({f} : Finset H).restrict : (H → ℝ) → (({f} : Finset H) → ℝ)))
    (f := fun x : ({f} : Finset H) → ℝ => x ⟨f, hf⟩)
    (Finset.measurable_restrict _).aemeasurable (measurable_pi_apply _).aestronglyMeasurable
  rw [map_restrict, h] at h2
  exact h2.symm

lemma cov (f g : H) : cov[fun ω : H → ℝ => ω f, fun ω => ω g; mu H] = ⟪f, g⟫ := by
  set J : Finset H := {f, g} with hJ
  have hf : f ∈ J := by simp [hJ]
  have hg : g ∈ J := by simp [hJ]
  have h := covariance_eval_multivariateGaussian (μ := 0)
    (Matrix.posSemidef_gram ℝ (fun f' : J => (f' : H))) ⟨f, hf⟩ ⟨g, hg⟩
  rw [Matrix.gram_apply] at h
  rw [← h]
  have e1 : cov[fun ω : H → ℝ => ω f, fun ω => ω g; mu H]
      = cov[fun x : J → ℝ => x ⟨f, hf⟩, fun x => x ⟨g, hg⟩; fam J] := by
    have := covariance_map (μ := mu H) (Z := (J.restrict : (H → ℝ) → (J → ℝ)))
      (X := fun x : J → ℝ => x ⟨f, hf⟩) (Y := fun x : J → ℝ => x ⟨g, hg⟩)
      (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
      (J.measurable_restrict).aemeasurable
    rw [map_restrict] at this
    rw [this]; rfl
  have e2 := covariance_map
    (μ := multivariateGaussian 0 (Matrix.gram ℝ (fun f' : J => (f' : H))))
    (Z := (WithLp.ofLp : EuclideanSpace ℝ J → (J → ℝ)))
    (X := fun x : J → ℝ => x ⟨f, hf⟩) (Y := fun x : J → ℝ => x ⟨g, hg⟩)
    (measurable_pi_apply _).aestronglyMeasurable (measurable_pi_apply _).aestronglyMeasurable
    (by fun_prop)
  rw [e1, fam_eq, e2]
  rfl

lemma inner_mul (f g : H) : ∫ ω, ω f * ω g ∂mu H = ⟪f, g⟫ := by
  rw [← cov f g, covariance_eq_sub (memLp f) (memLp g), mean, mean]
  simp

/-- The class of the coordinate `f` in `L²`. -/
noncomputable def X (f : H) : Lp ℝ 2 (mu H) := (memLp f).toLp _

lemma inner_X (f g : H) : ⟪X f, X g⟫ = ⟪f, g⟫ := by
  rw [L2.inner_def, ← inner_mul f g]
  refine integral_congr_ae ?_
  filter_upwards [(memLp f).coeFn_toLp, (memLp g).coeFn_toLp] with ω h1 h2
  rw [X, X, h1, h2]; simp [mul_comm]

/-- The isonormal isometry. -/
noncomputable def I : H →ₗᵢ[ℝ] Lp ℝ 2 (mu H) where
  toFun := X
  map_add' f g := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right, inner_X]
    ring
  map_smul' r f := by
    rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
    simp only [RingHom.id_apply, inner_sub_left, inner_sub_right, inner_smul_left,
      inner_smul_right, inner_X]
    simp
  norm_map' f := by
    have h1 : ‖X f‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_X]
    have := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1
    simpa using this

lemma I_ae (f : H) : (I f : (H → ℝ) → ℝ) =ᵐ[mu H] fun ω => ω f := (memLp f).coeFn_toLp

lemma law (f : H) : (mu H).map (fun ω => ω f) = gaussianReal 0 (‖f‖₊ ^ 2) := by
  rw [(gaussianProcess.hasGaussianLaw_eval f).map_eq_gaussianReal, mean,
    ← covariance_self (measurable_pi_apply f).aemeasurable, cov, real_inner_self_eq_norm_sq]
  congr 1
  ext; simp

end Iso

noncomputable instance decLp (X Y : ℝ) : DecidableEq (Lp ℝ 2 (lam X Y)) := Classical.decEq _

/-- The σ-algebra generated by the Wiener integrals of kernels living in `[0,z]`. -/
noncomputable abbrev genF (X Y : ℝ) (z : ℝ × ℝ) : MeasurableSpace (Lp ℝ 2 (lam X Y) → ℝ) :=
  ⨆ f : {f : Lp ℝ 2 (lam X Y) // ∀ᵐ v ∂lam X Y, ¬ v ≤ z → f v = 0},
    MeasurableSpace.comap (fun ω => ω f.1) inferInstance

/-- The natural two-parameter filtration of the isonormal process on `L²(G)`. -/
noncomputable def natF (X Y : ℝ) :
    Filtration (ℝ × ℝ) (inferInstance : MeasurableSpace (Lp ℝ 2 (lam X Y) → ℝ)) where
  seq := genF X Y
  mono' := by
    intro z z' hz
    refine iSup_le fun f => ?_
    refine le_iSup_of_le ⟨f.1, ?_⟩ le_rfl
    filter_upwards [f.2] with v hv hn
    exact hv fun h => hn (h.trans hz)
  le' z := iSup_le fun f => (measurable_pi_apply f.1).comap_le

/-- **Non-vacuity**: white noise on `G` in the sense of `WhiteNoise` exists for all `X`, `Y`. -/
noncomputable def canonical (X Y : ℝ) :
    WhiteNoise (Iso.mu (Lp ℝ 2 (lam X Y))) (natF X Y) X Y where
  I := Iso.I
  gaussian f := by
    rw [Measure.map_congr (Iso.I_ae f), Iso.law]
  adapted z f hf := by
    have hm : Measurable[natF X Y z] fun ω : Lp ℝ 2 (lam X Y) → ℝ => ω f :=
      (comap_measurable (fun ω : Lp ℝ 2 (lam X Y) → ℝ => ω f)).mono
        (le_iSup_of_le (⟨f, hf⟩ : {f : Lp ℝ 2 (lam X Y) // ∀ᵐ v ∂lam X Y, ¬ v ≤ z → f v = 0})
          le_rfl) le_rfl
    exact ⟨_, hm.stronglyMeasurable, Iso.I_ae f⟩
  indep z f hf := by
    set T := {g : Lp ℝ 2 (lam X Y) // ∀ᵐ v ∂lam X Y, ¬ v ≤ z → g v = 0} with hT
    have hG : IsGaussianProcess (Sum.elim (fun (_ : Unit) (ω : Lp ℝ 2 (lam X Y) → ℝ) => ω f)
        (fun (g : T) ω => ω g.1)) (Iso.mu (Lp ℝ 2 (lam X Y))) := by
      have := Iso.gaussianProcess (H := Lp ℝ 2 (lam X Y)) |>.comp_right
        (Sum.elim (fun _ : Unit => f) (fun g : T => g.1))
      convert this using 1
      ext s; cases s <;> rfl
    have h0 : IndepFun (fun (ω : Lp ℝ 2 (lam X Y) → ℝ) (_ : Unit) => ω f)
        (fun ω (g : T) => ω g.1) (Iso.mu (Lp ℝ 2 (lam X Y))) := by
      refine hG.indepFun_of_covariance_eq_zero (fun _ => (measurable_pi_apply f).aemeasurable)
        (fun g => (measurable_pi_apply g.1).aemeasurable) fun _ g => ?_
      rw [Iso.cov, L2.inner_def]
      rw [integral_congr_ae (g := fun _ => (0:ℝ)) (by
        filter_upwards [hf, g.2] with v h1 h2
        by_cases h : v ≤ z
        · simp [h1 h]
        · simp [h2 h])]
      simp
    have h1 : IndepFun (fun ω : Lp ℝ 2 (lam X Y) → ℝ => ω f) (fun ω (g : T) => ω g.1)
        (Iso.mu (Lp ℝ 2 (lam X Y))) :=
      h0.comp (φ := fun x : Unit → ℝ => x ()) (ψ := id) (by fun_prop) measurable_id
    have h2 := h1.congr (Iso.I_ae f).symm (EventuallyEq.refl _ _)
    have e : (natF X Y) z = MeasurableSpace.comap
        (fun (ω : Lp ℝ 2 (lam X Y) → ℝ) (g : T) => ω g.1) inferInstance := by
      have : (inferInstance : MeasurableSpace (T → ℝ))
          = ⨆ g : T, MeasurableSpace.comap (fun x : T → ℝ => x g) inferInstance := rfl
      rw [this, MeasurableSpace.comap_iSup]
      simp only [MeasurableSpace.comap_comp]
      rfl
    rw [e]
    exact h2

theorem whiteNoise_exists (X Y : ℝ) :
    Nonempty (WhiteNoise (Iso.mu (Lp ℝ 2 (lam X Y))) (natF X Y) X Y) := ⟨canonical X Y⟩

end Shaikhet

end

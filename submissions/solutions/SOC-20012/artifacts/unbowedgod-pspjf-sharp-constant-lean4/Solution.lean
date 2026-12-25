import Mathlib

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology ENNReal

namespace PSPJF

noncomputable section

/-! ## 1. Distribution functions of finite atomless measures -/

/-- Distribution function of a measure on the line. -/
def cdfR (M : Measure ℝ) (x : ℝ) : ℝ := M.real (Iic x)

variable {M : Measure ℝ} [IsFiniteMeasure M]

lemma cdfR_nonneg (x : ℝ) : 0 ≤ cdfR M x := measureReal_nonneg

lemma cdfR_mono : Monotone (cdfR M) := fun _ _ h =>
  measureReal_mono (Iic_subset_Iic.2 h)

lemma cdfR_le (x : ℝ) : cdfR M x ≤ M.real univ := measureReal_mono (subset_univ _)

lemma cdfR_sub {c d : ℝ} (h : c ≤ d) : M.real (Ioc c d) = cdfR M d - cdfR M c := by
  have : Iic d \ Iic c = Ioc c d := by ext x; simp [and_comm]
  rw [← this, measureReal_sdiff (Iic_subset_Iic.2 h) measurableSet_Iic]
  rfl

lemma cdfR_measurable : Measurable (cdfR M) := cdfR_mono.measurable

lemma cdfR_continuous [NullSingletonClass M] : Continuous (cdfR M) := by
  have h := intervalIntegral.continuous_primitive (μ := M) (f := fun _ => (1 : ℝ))
    (fun a b => by
      rw [intervalIntegrable_iff]
      exact integrableOn_const (measure_ne_top _ _) (by simp)) 0
  have e : (fun b => ∫ _ in (0 : ℝ)..b, (1 : ℝ) ∂M) = fun b => cdfR M b - cdfR M 0 := by
    funext b
    rcases le_total 0 b with hb | hb
    · rw [intervalIntegral.integral_of_le hb]; simp [cdfR_sub hb]
    · rw [intervalIntegral.integral_of_ge hb]; simp [cdfR_sub hb]
  rw [e] at h
  have h2 : Continuous fun b => (cdfR M b - cdfR M 0) + cdfR M 0 := h.add continuous_const
  simpa using h2

/-- Pushing an atomless measure on `(c,d]` forward by its distribution function gives Lebesgue. -/
lemma map_cdfR [NullSingletonClass M] {c d : ℝ} (hcd : c ≤ d) :
    (M.restrict (Ioc c d)).map (cdfR M) = volume.restrict (Ioc (cdfR M c) (cdfR M d)) := by
  refine Measure.ext_of_Iic _ _ fun r => ?_
  rw [Measure.map_apply cdfR_measurable measurableSet_Iic,
    Measure.restrict_apply (cdfR_measurable measurableSet_Iic),
    Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge r (cdfR M c) with h1 | h1
  · have e1 : (cdfR M) ⁻¹' Iic r ∩ Ioc c d = ∅ := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc, mem_empty_iff_false,
        iff_false]
      rintro ⟨h, h2, -⟩
      linarith [cdfR_mono (M := M) h2.le]
    have e2 : Iic r ∩ Ioc (cdfR M c) (cdfR M d) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨h, h2, -⟩; linarith
    simp [e1, e2]
  · -- the largest point of `[c,d]` at which the distribution function is `≤ r`
    have hne : (Icc c d ∩ (cdfR M) ⁻¹' Iic r).Nonempty := ⟨c, ⟨le_rfl, hcd⟩, h1⟩
    have hcomp : IsCompact (Icc c d ∩ (cdfR M) ⁻¹' Iic r) :=
      isCompact_Icc.inter_right (isClosed_Iic.preimage cdfR_continuous)
    obtain ⟨e, ⟨⟨hce, hed⟩, her⟩, hmax⟩ := hcomp.exists_isGreatest hne
    have her' : cdfR M e ≤ r := her
    have hset : (cdfR M) ⁻¹' Iic r ∩ Ioc c d = Ioc c e := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioc]
      constructor
      · rintro ⟨h, h2, h3⟩; exact ⟨h2, hmax ⟨⟨h2.le, h3⟩, h⟩⟩
      · rintro ⟨h2, h3⟩; exact ⟨(cdfR_mono h3).trans her', h2, h3.trans hed⟩
    have hval : cdfR M e = min r (cdfR M d) := by
      rcases le_or_gt (cdfR M d) r with h | h
      · have : e = d := le_antisymm hed (hmax ⟨⟨hcd, le_rfl⟩, h⟩)
        rw [this, min_eq_right h]
      · rw [min_eq_left h.le]
        refine le_antisymm her' ?_
        obtain ⟨y, hy, hyr⟩ := intermediate_value_Icc hcd
          (cdfR_continuous (M := M)).continuousOn ⟨h1, h.le⟩
        rw [← hyr]; exact cdfR_mono (hmax ⟨hy, hyr.le⟩)
    have hset2 : Iic r ∩ Ioc (cdfR M c) (cdfR M d) = Ioc (cdfR M c) (cdfR M e) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioc, hval, le_min_iff]; tauto
    rw [hset, hset2, Real.volume_Ioc, ← cdfR_sub hce, ofReal_measureReal]

/-- Change of variables `r = cdf(x)`, followed by the fundamental theorem of calculus. -/
lemma lintegral_cdfR [NullSingletonClass M] {c d : ℝ} (hcd : c ≤ d) {φ Φ : ℝ → ℝ} (hφm : Measurable φ)
    (hφ : ∀ r ∈ Icc (cdfR M c) (cdfR M d), 0 ≤ φ r)
    (hc : ContinuousOn φ (Icc (cdfR M c) (cdfR M d)))
    (hd : ∀ r ∈ Icc (cdfR M c) (cdfR M d), HasDerivAt Φ (φ r) r) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal (φ (cdfR M x)) ∂M
      = ENNReal.ofReal (Φ (cdfR M d) - Φ (cdfR M c)) := by
  have hle : cdfR M c ≤ cdfR M d := cdfR_mono hcd
  have hm : Measurable fun r => ENNReal.ofReal (φ r) := hφm.ennreal_ofReal
  have h1 : ∫⁻ x in Ioc c d, ENNReal.ofReal (φ (cdfR M x)) ∂M
      = ∫⁻ r in Ioc (cdfR M c) (cdfR M d), ENNReal.ofReal (φ r) := by
    rw [← map_cdfR hcd, lintegral_map hm cdfR_measurable]
  have hint : IntervalIntegrable φ volume (cdfR M c) (cdfR M d) :=
    ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hle])
  have hint' : IntegrableOn φ (Ioc (cdfR M c) (cdfR M d)) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hint
  rw [h1, ← ofReal_integral_eq_lintegral_ofReal hint'
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun r hr =>
      hφ r ⟨hr.1.le, hr.2⟩)), ← intervalIntegral.integral_of_le hle,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hle]) hint]

/-! ## 2. Two layer-cake identities -/

lemma lintegral_inv_sq {x : ℝ} (hx : 0 < x) :
    ∫⁻ u in Ioi x, ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (1 / x) := by
  have hi : IntegrableOn (fun u : ℝ => u ^ (-2 : ℝ)) (Ioi x) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hx
  have hv := integral_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) hx
  have e : ∀ u ∈ Ioi x, ENNReal.ofReal (1 / u ^ 2) = ENNReal.ofReal (u ^ (-2 : ℝ)) := by
    intro u hu
    have hu : 0 < u := hx.trans hu
    rw [Real.rpow_neg hu.le, one_div]; norm_cast
  rw [setLIntegral_congr_fun measurableSet_Ioi e, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu =>
      Real.rpow_nonneg (hx.trans hu).le _)), hv]
  congr 1
  norm_num
  rw [Real.rpow_neg_one]

/-- `∫ x⁻¹ h(x) dM(x) = ∫_{u>0} u⁻² ∫_{x ≤ u} h(x) dM(x) du`, on an arbitrary space with a
positive "size" function `z`. -/
lemma layer_inv {Ω : Type*} [MeasurableSpace Ω] {R : Measure Ω} [SFinite R] {z : Ω → ℝ}
    (hz : Measurable z) (hpos : ∀ᵐ p ∂R, 0 < z p) {h : Ω → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ p, ENNReal.ofReal (1 / z p) * h p ∂R
      = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) * ∫⁻ p in {p | z p ≤ u}, h p ∂R := by
  have hm : Measurable fun u : ℝ => ENNReal.ofReal (1 / u ^ 2) := by fun_prop
  have hS : MeasurableSet {q : Ω × ℝ | z q.1 < q.2} :=
    measurableSet_lt (hz.comp measurable_fst) measurable_snd
  have hleft : ∀ᵐ p ∂R, ENNReal.ofReal (1 / z p) * h p
      = ∫⁻ u in Ioi (0 : ℝ), {q : Ω × ℝ | z q.1 < q.2}.indicator
        (fun q => ENNReal.ofReal (1 / q.2 ^ 2) * h q.1) (p, u) := by
    filter_upwards [hpos] with p hp
    have e : ∀ u, {q : Ω × ℝ | z q.1 < q.2}.indicator
        (fun q => ENNReal.ofReal (1 / q.2 ^ 2) * h q.1) (p, u)
        = (Ioi (z p)).indicator (fun u => ENNReal.ofReal (1 / u ^ 2) * h p) u := by
      intro u; simp [indicator]
    simp_rw [e]
    rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi hp.le), lintegral_mul_const _ hm, lintegral_inv_sq hp]
  rw [lintegral_congr_ae hleft, lintegral_lintegral_swap]
  · -- strict versus weak inequality: for a.e. `u`, `R{z = u} = 0`; avoid this by a direct swap
    refine setLIntegral_congr_fun_ae measurableSet_Ioi ?_
    have hcount : {u : ℝ | 0 < R {p | z p = u}}.Countable :=
      Measure.countable_meas_level_set_pos hz
    have hae : ∀ᵐ u : ℝ, R {p | z p = u} = 0 := by
      have := hcount.ae_notMem volume
      filter_upwards [this] with u hu
      simpa using hu
    filter_upwards [hae] with u hu _
    have e : ∀ p, {q : Ω × ℝ | z q.1 < q.2}.indicator
        (fun q => ENNReal.ofReal (1 / q.2 ^ 2) * h q.1) (p, u)
        = {p | z p < u}.indicator (fun p => ENNReal.ofReal (1 / u ^ 2) * h p) p := by
      intro p; simp [indicator]
    simp_rw [e]
    rw [lintegral_indicator (measurableSet_lt hz measurable_const), lintegral_const_mul _ hh]
    congr 1
    refine setLIntegral_congr ?_
    have : ∀ᵐ p ∂R, z p ≠ u := by rw [ae_iff]; simpa using hu
    filter_upwards [this] with p hp
    exact ⟨fun h => le_of_lt h, fun h => lt_of_le_of_ne h hp⟩
  · exact (Measurable.indicator (by fun_prop) hS).aemeasurable

lemma ae_pos (hM : M (Iic 0) = 0) : ∀ᵐ x ∂M, 0 < x := by
  rw [ae_iff]
  have : {a : ℝ | ¬ 0 < a} = Iic 0 := by ext a; simp
  rw [this]; exact hM

lemma meas_tri' : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  exact h1.inter h2

lemma meas_tri (u : ℝ) : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u} := by
  have h1 : MeasurableSet {q : ℝ × ℝ | 0 < q.2} := measurableSet_lt measurable_const measurable_snd
  have h2 : MeasurableSet {q : ℝ × ℝ | q.2 < q.1} := measurableSet_lt measurable_snd measurable_fst
  have h3 : MeasurableSet {q : ℝ × ℝ | q.1 ≤ u} := measurableSet_le measurable_fst measurable_const
  exact h1.inter (h2.inter h3)

/-- Swapping the order of integration over a triangle. -/
lemma swap_tri {k : ℝ → ℝ → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) (u : ℝ) :
    ∫⁻ x in Iic u, (∫⁻ t in Ioo 0 x, k t x) ∂M = ∫⁻ t in Ioo 0 u, (∫⁻ x in Ioc t u, k t x ∂M) := by
  have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u} := meas_tri u
  have hL : ∫⁻ x in Iic u, (∫⁻ t in Ioo 0 x, k t x) ∂M
      = ∫⁻ x, (∫⁻ t, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u}.indicator
        (fun q => k q.2 q.1) (x, t)) ∂M := by
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun x => ?_
    by_cases hx : x ≤ u
    · have e : ∀ t, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u}.indicator
          (fun q => k q.2 q.1) (x, t) = (Ioo 0 x).indicator (fun t => k t x) t := by
        intro t; simp [indicator, hx]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Ioo, indicator_of_mem (by exact hx)]
    · have e : ∀ t, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u}.indicator
          (fun q => k q.2 q.1) (x, t) = 0 := by
        intro t; simp [indicator, hx]
      simp_rw [e]
      simp [indicator, hx]
  rw [hL, lintegral_lintegral_swap, ← lintegral_indicator measurableSet_Ioo]
  · refine lintegral_congr fun t => ?_
    by_cases ht : t ∈ Ioo 0 u
    · have e : ∀ y, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u}.indicator
          (fun q => k q.2 q.1) (y, t) = (Ioc t u).indicator (fun y => k t y) y := by
        intro y; simp [indicator, ht.1]
      simp_rw [e]
      rw [lintegral_indicator measurableSet_Ioc, indicator_of_mem ht]
    · have e : ∀ y, {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1 ∧ q.1 ≤ u}.indicator
          (fun q => k q.2 q.1) (y, t) = 0 := by
        intro y
        refine indicator_of_notMem ?_ _
        rintro ⟨h1, h2, h3⟩
        exact ht ⟨h1, lt_of_lt_of_le h2 h3⟩
      simp_rw [e]
      rw [indicator_of_notMem ht]; simp
  · exact (Measurable.indicator (hk.comp measurable_swap) hS).aemeasurable

/-- `∫_{y ≤ x} y h(y) dM(y)` as an iterated integral over thresholds `t ∈ (0,x)`. -/
lemma layer_id {h : ℝ → ℝ≥0∞} (hh : Measurable h) (x : ℝ) :
    ∫⁻ y in Iic x, ENNReal.ofReal y * h y ∂M
      = ∫⁻ t in Ioo 0 x, ∫⁻ y in Ioc t x, h y ∂M := by
  rw [← swap_tri (k := fun _ y => h y) (hh.comp measurable_snd)]
  refine lintegral_congr fun y => ?_
  rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_comm]

lemma layerT (hM : M (Iic 0) = 0) {k : ℝ → ℝ → ℝ≥0∞} (hk : Measurable (Function.uncurry k)) :
    ∫⁻ x, ENNReal.ofReal (1 / x) * (∫⁻ t in Ioo 0 x, k t x) ∂M
      = ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) *
          ∫⁻ t in Ioo 0 u, ∫⁻ x in Ioc t u, k t x ∂M := by
  have hpos : ∀ᵐ x ∂M, 0 < x := ae_pos hM
  have hmeas : Measurable fun x => ∫⁻ t in Ioo 0 x, k t x := by
    have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := meas_tri'
    have e : (fun x => ∫⁻ t in Ioo 0 x, k t x) = fun x => ∫⁻ t,
        {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator (fun q => k q.2 q.1) (x, t) := by
      funext x
      rw [← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      simp [indicator]
    rw [e]
    exact Measurable.lintegral_prod_right'
      (Measurable.indicator (hk.comp measurable_swap) hS)
  refine (layer_inv (R := M) (z := fun x => x) measurable_id hpos hmeas).trans ?_
  refine lintegral_congr fun u => ?_
  congr 1
  exact swap_tri hk u

/-! ## 3. The kernel representation of both mean response times -/

/-- `∫_{u>0} u⁻² ∫_{0<t<u} φ(q(t,u)) dt du`, with `q(t,u) = (1-ρ(u))/(1-ρ(t))`. -/
def T (M : Measure ℝ) (φ : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) *
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal (φ ((1 - cdfR M u) / (1 - cdfR M t)))

lemma one_sub_pos (hlt : M.real univ < 1) (x : ℝ) : 0 < 1 - cdfR M x := by
  linarith [cdfR_le (M := M) x]

lemma q_mem (hlt : M.real univ < 1) {t u : ℝ} (h : t ≤ u) :
    (1 - cdfR M u) / (1 - cdfR M t) ∈ Ioc (0 : ℝ) 1 := by
  have h1 := one_sub_pos (M := M) hlt u
  have h2 := one_sub_pos (M := M) hlt t
  refine ⟨div_pos h1 h2, (div_le_one h2).2 ?_⟩
  linarith [cdfR_mono (M := M) h]

lemma T_congr (hlt : M.real univ < 1) {φ ψ : ℝ → ℝ} (h : ∀ q ∈ Ioc (0 : ℝ) 1, φ q = ψ q) :
    T M φ = T M ψ := by
  refine lintegral_congr fun u => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  simp only [h _ (q_mem hlt ht.2.le)]

lemma T_mono (hlt : M.real univ < 1) {φ ψ : ℝ → ℝ} (h : ∀ q ∈ Ioc (0 : ℝ) 1, φ q ≤ ψ q) :
    T M φ ≤ T M ψ := by
  refine lintegral_mono fun u => ?_
  refine mul_le_mul_right ?_ _
  refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
  exact ENNReal.ofReal_le_ofReal (h _ (q_mem hlt ht.2.le))

lemma measurable_q : Measurable fun p : ℝ × ℝ => (1 - cdfR M p.1) / (1 - cdfR M p.2) :=
  ((measurable_const.sub (cdfR_measurable.comp measurable_fst)).div
    (measurable_const.sub (cdfR_measurable.comp measurable_snd)))

lemma measurable_inner {φ : ℝ → ℝ} (hφ : Measurable φ) : Measurable fun u : ℝ =>
    ∫⁻ t in Ioo 0 u, ENNReal.ofReal (φ ((1 - cdfR M u) / (1 - cdfR M t))) := by
  have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} := meas_tri'
  have e : (fun u : ℝ =>
      ∫⁻ t in Ioo 0 u, ENNReal.ofReal (φ ((1 - cdfR M u) / (1 - cdfR M t)))) = fun u => ∫⁻ t,
      {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator
        (fun q => ENNReal.ofReal (φ ((1 - cdfR M q.1) / (1 - cdfR M q.2)))) (u, t) := by
    funext x
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun t => ?_
    simp [indicator]
  rw [e]
  exact Measurable.lintegral_prod_right'
    (Measurable.indicator (hφ.comp measurable_q).ennreal_ofReal hS)

lemma T_add (hlt : M.real univ < 1) {φ ψ : ℝ → ℝ} (hφ : Measurable φ) (_hψ : Measurable ψ)
    (h1 : ∀ q ∈ Ioc (0 : ℝ) 1, 0 ≤ φ q) (h2 : ∀ q ∈ Ioc (0 : ℝ) 1, 0 ≤ ψ q) :
    T M φ + T M ψ = T M (fun q => φ q + ψ q) := by
  unfold T
  rw [← lintegral_add_left (by
    exact (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (1 / u ^ 2)).mul
      (measurable_inner hφ))]
  refine lintegral_congr fun u => ?_
  rw [← mul_add]
  congr 1
  rw [← lintegral_add_left (by
    exact ((hφ.comp (measurable_q.comp (measurable_const.prodMk measurable_id)))).ennreal_ofReal)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact (ENNReal.ofReal_add (h1 _ (q_mem hlt ht.2.le)) (h2 _ (q_mem hlt ht.2.le))).symm

lemma T_const_mul {φ : ℝ → ℝ} (hφ : Measurable φ) {c : ℝ} (hc : 0 ≤ c) :
    T M (fun q => c * φ q) = ENNReal.ofReal c * T M φ := by
  unfold T
  rw [← lintegral_const_mul _ (by
    exact (by fun_prop : Measurable fun u : ℝ => ENNReal.ofReal (1 / u ^ 2)).mul
      (measurable_inner hφ))]
  refine lintegral_congr fun u => ?_
  have hm : Measurable fun t => ENNReal.ofReal (φ ((1 - cdfR M u) / (1 - cdfR M t))) :=
    (hφ.comp (measurable_q.comp (measurable_const.prodMk measurable_id))).ennreal_ofReal
  simp_rw [ENNReal.ofReal_mul hc]
  rw [lintegral_const_mul _ hm]
  ring

/-- Residence part of PSJF. -/
def L (M : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (1 / (1 - cdfR M x)) ∂M
/-- Twice the waiting part of PSJF. -/
def A2 (M : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (1 / x) *
  (ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2) * ∫⁻ y in Iic x, ENNReal.ofReal y ∂M) ∂M
/-- Twice the extra waiting under SRPT caused by larger jobs. -/
def X (M : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (1 / x) *
  (∫⁻ y in Iic x, ENNReal.ofReal y * ENNReal.ofReal (1 / (1 - cdfR M y) ^ 2) ∂M) ∂M
/-- Residence part of SRPT. -/
def Res (M : Measure ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (1 / x) *
  (∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M t))) ∂M

section reps
variable [NullSingletonClass M] (hM : M (Iic 0) = 0) (hlt : M.real univ < 1)
include hM hlt

lemma icc_pos (c d : ℝ) : ∀ r ∈ Icc (cdfR M c) (cdfR M d), 0 < 1 - r := by
  intro r hr
  have := one_sub_pos (M := M) hlt d
  have := hr.2
  linarith

lemma int_inv {c d : ℝ} (h : c ≤ d) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal (1 / (1 - cdfR M x)) ∂M
      = ENNReal.ofReal (-Real.log ((1 - cdfR M d) / (1 - cdfR M c))) := by
  have h0' := icc_pos hM hlt c d
  rw [lintegral_cdfR (M := M) h (φ := fun r => 1 / (1 - r)) (Φ := fun r => -Real.log (1 - r))
    (measurable_const.div (measurable_const.sub measurable_id))
    (fun r hr => (div_pos one_pos (h0' r hr)).le)
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun r hr => (h0' r hr).ne')
    (fun r hr => ?_)]
  · have hc := one_sub_pos (M := M) hlt c
    have hd := one_sub_pos (M := M) hlt d
    rw [Real.log_div hd.ne' hc.ne']
    congr 1; ring
  · have h0 := h0' r hr
    have := (((hasDerivAt_id r).const_sub 1).log h0.ne').neg
    refine this.congr_deriv ?_
    simp [div_eq_mul_inv]

lemma int_inv_sq {c d : ℝ} (h : c ≤ d) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2) ∂M
      = ENNReal.ofReal (1 / (1 - cdfR M d) - 1 / (1 - cdfR M c)) := by
  have h0' := icc_pos hM hlt c d
  rw [lintegral_cdfR (M := M) h (φ := fun r => 1 / (1 - r) ^ 2) (Φ := fun r => 1 / (1 - r))
    (by fun_prop) (fun r hr => by positivity)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun r hr =>
      (pow_pos (h0' r hr) 2).ne')
    (fun r hr => ?_)]
  have h0 := h0' r hr
  have := ((hasDerivAt_id r).const_sub 1).inv h0.ne'
  simp only [one_div]
  refine this.congr_deriv ?_
  simp

lemma int_A {c d : ℝ} (h : c ≤ d) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal ((cdfR M x - cdfR M c) / (1 - cdfR M x) ^ 2) ∂M
      = ENNReal.ofReal (1 / ((1 - cdfR M d) / (1 - cdfR M c)) - 1
          + Real.log ((1 - cdfR M d) / (1 - cdfR M c))) := by
  have h0' := icc_pos hM hlt c d
  have hc := one_sub_pos (M := M) hlt c
  have hd := one_sub_pos (M := M) hlt d
  rw [lintegral_cdfR (M := M) h (φ := fun r => (r - cdfR M c) / (1 - r) ^ 2)
    (Φ := fun r => (1 - cdfR M c) * (1 - r)⁻¹ + Real.log (1 - r))
    ((measurable_id.sub measurable_const).div ((measurable_const.sub measurable_id).pow_const 2))
    (fun r hr => div_nonneg (sub_nonneg.2 hr.1) (sq_nonneg _))
    ((continuousOn_id.sub continuousOn_const).div
      ((continuousOn_const.sub continuousOn_id).pow 2) fun r hr => (pow_pos (h0' r hr) 2).ne')
    (fun r hr => ?_)]
  · rw [Real.log_div hd.ne' hc.ne']
    congr 1
    field_simp
    ring
  · have h0 := h0' r hr
    have h1 := (((hasDerivAt_id r).const_sub 1).inv h0.ne').const_mul (1 - cdfR M c)
    have h2 := ((hasDerivAt_id r).const_sub 1).log h0.ne'
    refine (h1.add h2).congr_deriv ?_
    simp only [id]
    field_simp
    ring

lemma int_X {c d : ℝ} (h : c ≤ d) :
    ∫⁻ x in Ioc c d, ENNReal.ofReal (1 / (1 - cdfR M x) - 1 / (1 - cdfR M c)) ∂M
      = ENNReal.ofReal (-Real.log ((1 - cdfR M d) / (1 - cdfR M c)) - 1
          + (1 - cdfR M d) / (1 - cdfR M c)) := by
  have h0' := icc_pos hM hlt c d
  have hc := one_sub_pos (M := M) hlt c
  have hd := one_sub_pos (M := M) hlt d
  rw [lintegral_cdfR (M := M) h (φ := fun r => 1 / (1 - r) - 1 / (1 - cdfR M c))
    (Φ := fun r => -Real.log (1 - r) - r * (1 - cdfR M c)⁻¹)
    ((measurable_const.div (measurable_const.sub measurable_id)).sub measurable_const)
    (fun r hr => ?_)
    ((continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun r hr =>
      (h0' r hr).ne').sub continuousOn_const)
    (fun r hr => ?_)]
  · rw [Real.log_div hd.ne' hc.ne']
    congr 1
    field_simp
    ring
  · have h0 := h0' r hr
    rw [sub_nonneg]
    exact one_div_le_one_div_of_le h0 (by linarith [hr.1])
  · have h0 := h0' r hr
    have h1 := (((hasDerivAt_id r).const_sub 1).log h0.ne').neg
    have h2 := (hasDerivAt_id r).mul_const (1 - cdfR M c)⁻¹
    refine (h1.sub h2).congr_deriv ?_
    simp [div_eq_mul_inv]

lemma L_rep : L M = T M (fun q => -Real.log q) := by
  have hpos : ∀ᵐ x ∂M, 0 < x := ae_pos hM
  have e : L M = ∫⁻ x, ENNReal.ofReal (1 / x) *
      (∫⁻ _ in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M x))) ∂M := by
    refine lintegral_congr_ae ?_
    filter_upwards [hpos] with x hx
    rw [setLIntegral_const, Real.volume_Ioo, sub_zero, mul_left_comm,
      ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hx.ne', ENNReal.ofReal_one, mul_one]
  have hk : Measurable (Function.uncurry fun (_ : ℝ) x =>
      ENNReal.ofReal (1 / (1 - cdfR M x))) :=
    (measurable_const.div (measurable_const.sub
      (cdfR_measurable.comp measurable_snd))).ennreal_ofReal
  rw [e, layerT hM hk]
  refine lintegral_congr fun u => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact int_inv hM hlt ht.2.le

lemma A2_rep : A2 M = T M (fun q => 1 / q - 1 + Real.log q) := by
  have e : A2 M = ∫⁻ x, ENNReal.ofReal (1 / x) *
      (∫⁻ t in Ioo 0 x, ENNReal.ofReal ((cdfR M x - cdfR M t) / (1 - cdfR M x) ^ 2)) ∂M := by
    refine lintegral_congr fun x => ?_
    congr 1
    have h1 := layer_id (M := M) (h := fun _ => 1) measurable_const x
    simp only [mul_one] at h1
    rw [h1, ← lintegral_const_mul]
    · refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      simp only [lintegral_one, Measure.restrict_apply MeasurableSet.univ, univ_inter]
      rw [← ofReal_measureReal, cdfR_sub ht.2.le, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; ring
    · have : Antitone fun t => ∫⁻ _ in Ioc t x, (1 : ℝ≥0∞) ∂M := fun a b hab =>
        lintegral_mono_set (Ioc_subset_Ioc_left hab)
      exact this.measurable
  have hk : Measurable (Function.uncurry fun t x =>
      ENNReal.ofReal ((cdfR M x - cdfR M t) / (1 - cdfR M x) ^ 2)) :=
    (((cdfR_measurable.comp measurable_snd).sub (cdfR_measurable.comp measurable_fst)).div
      ((measurable_const.sub (cdfR_measurable.comp measurable_snd)).pow_const 2)).ennreal_ofReal
  rw [e, layerT hM hk]
  refine lintegral_congr fun u => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact int_A hM hlt ht.2.le

lemma X_rep : X M = T M (fun q => -Real.log q - 1 + q) := by
  have e : X M = ∫⁻ x, ENNReal.ofReal (1 / x) *
      (∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M x) - 1 / (1 - cdfR M t))) ∂M := by
    refine lintegral_congr fun x => ?_
    congr 1
    rw [layer_id (M := M) (by
      exact (measurable_const.div ((measurable_const.sub
        cdfR_measurable).pow_const 2)).ennreal_ofReal) x]
    refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    exact int_inv_sq hM hlt ht.2.le
  have hk : Measurable (Function.uncurry fun t x =>
      ENNReal.ofReal (1 / (1 - cdfR M x) - 1 / (1 - cdfR M t))) :=
    ((measurable_const.div (measurable_const.sub (cdfR_measurable.comp measurable_snd))).sub
      (measurable_const.div (measurable_const.sub
        (cdfR_measurable.comp measurable_fst)))).ennreal_ofReal
  rw [e, layerT hM hk]
  refine lintegral_congr fun u => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  exact int_X hM hlt ht.2.le

lemma Res_rep : Res M = T M (fun q => 1 - q) := by
  have hk : Measurable (Function.uncurry fun t (_ : ℝ) =>
      ENNReal.ofReal (1 / (1 - cdfR M t))) :=
    (measurable_const.div (measurable_const.sub
      (cdfR_measurable.comp measurable_fst))).ennreal_ofReal
  unfold Res
  rw [layerT hM hk]
  refine lintegral_congr fun u => ?_
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
  have hc := one_sub_pos (M := M) hlt t
  simp only
  rw [setLIntegral_const, ← ofReal_measureReal, cdfR_sub ht.2.le,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

lemma log_facts {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    0 ≤ -Real.log q ∧ 0 ≤ 1 / q - 1 + Real.log q ∧ 0 ≤ -Real.log q - 1 + q := by
  have h1 := Real.log_nonpos hq.1.le hq.2
  have h2 := Real.log_le_sub_one_of_pos hq.1
  have h3 := Real.log_le_sub_one_of_pos (inv_pos.2 hq.1)
  rw [Real.log_inv] at h3
  refine ⟨by linarith, ?_, by linarith⟩
  rw [one_div]; linarith

/-- Twice the mean number of jobs under PSJF. -/
lemma psjf_rep : A2 M + 2 * L M = T M (fun q => 1 / q - 1 - Real.log q) := by
  have hm : Measurable Real.log := Real.measurable_log
  rw [A2_rep hM hlt, L_rep hM hlt, two_mul, T_add hlt (by fun_prop) (by fun_prop)
    (fun q hq => (log_facts hM hlt hq).1) (fun q hq => (log_facts hM hlt hq).1),
    T_add hlt (by fun_prop) (by fun_prop) (fun q hq => (log_facts hM hlt hq).2.1)
    (fun q hq => by have := (log_facts hM hlt hq).1; linarith)]
  exact T_congr hlt fun q _ => by ring

/-- Twice the mean number of jobs under SRPT. -/
lemma srpt_rep : A2 M + X M + 2 * Res M = T M (fun q => 1 / q - q) := by
  have hm : Measurable Real.log := Real.measurable_log
  rw [A2_rep hM hlt, X_rep hM hlt, Res_rep hM hlt, two_mul,
    T_add hlt (by fun_prop) (by fun_prop)
    (fun q hq => (log_facts hM hlt hq).2.1) (fun q hq => (log_facts hM hlt hq).2.2),
    T_add hlt (by fun_prop) (by fun_prop)
    (fun q hq => by linarith [hq.2]) (fun q hq => by linarith [hq.2]),
    T_add hlt (by fun_prop) (by fun_prop)
    (fun q hq => by have := log_facts hM hlt hq; linarith [this.2.1, this.2.2])
    (fun q hq => by linarith [hq.2])]
  exact T_congr hlt fun q _ => by ring

end reps


/-! ## 4. The M/G/1 model with bounded size estimates -/

/-- An M/G/1 workload with `(β,α)`-bounded size estimates: Poisson arrival rate `lam`, and i.i.d.
pairs (true size, estimated size) drawn from `law`, which has a joint density, as in
Scully--Grosof--Mitzenmacher, Section 2. -/
structure Workload (α β : ℝ) where
  lam : ℝ
  law : Measure (ℝ × ℝ)
  prob : IsProbabilityMeasure law
  density : law ≪ volume
  lam_pos : 0 < lam
  size_pos : ∀ᵐ p ∂law, 0 < p.1
  estimate : ∀ᵐ p ∂law, β * p.1 ≤ p.2 ∧ p.2 ≤ α * p.1
  stable : ENNReal.ofReal lam * ∫⁻ p, ENNReal.ofReal p.1 ∂law < 1

namespace Workload
variable {α β : ℝ} (W : Workload α β)

instance : IsProbabilityMeasure W.law := W.prob

/-- Load of the jobs whose key (size or estimate) is at most `x`. -/
def load (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal W.lam * ∫⁻ p in {p | f p ≤ x}, ENNReal.ofReal p.1 ∂W.law

/-- `λ E[S² ; key ≤ x]`. -/
def moment (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal W.lam * ∫⁻ p in {p | f p ≤ x}, ENNReal.ofReal (p.1 ^ 2) ∂W.law

/-- Mean response time of PSPJF (called PSJF-E by Scully--Grosof--Mitzenmacher): preemptive
priority to the job of smallest *estimated* size. -/
def meanPSPJF : ℝ≥0∞ :=
  ∫⁻ p, (W.moment Prod.snd p.2 / (2 * (1 - W.load Prod.snd p.2) ^ 2)
    + ENNReal.ofReal p.1 / (1 - W.load Prod.snd p.2)) ∂W.law

/-- Mean response time of SRPT, with true sizes known (Schrage--Miller formula). -/
def meanSRPT : ℝ≥0∞ :=
  ∫⁻ p, ((W.moment Prod.fst p.1
        + ENNReal.ofReal W.lam * (ENNReal.ofReal (p.1 ^ 2) * W.law {p' | p.1 < p'.1}))
      / (2 * (1 - W.load Prod.fst p.1) ^ 2)
    + ∫⁻ t in Ioo 0 p.1, (1 - W.load Prod.fst t)⁻¹) ∂W.law

/-- The load measure `λ s dlaw(s,z)`. -/
def R : Measure (ℝ × ℝ) :=
  W.law.withDensity fun p => ENNReal.ofReal W.lam * ENNReal.ofReal p.1

lemma dens_meas : Measurable fun p : ℝ × ℝ => ENNReal.ofReal W.lam * ENNReal.ofReal p.1 := by
  fun_prop

lemma R_univ : W.R univ < 1 := by
  unfold R
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_const_mul _ (by fun_prop)]
  exact W.stable

instance : IsFiniteMeasure W.R := ⟨W.R_univ.trans ENNReal.one_lt_top⟩

lemma R_pos : ∀ᵐ p ∂W.R, 0 < p.1 := (withDensity_absolutelyContinuous _ _) W.size_pos

lemma R_est : ∀ᵐ p ∂W.R, β * p.1 ≤ p.2 ∧ p.2 ≤ α * p.1 :=
  (withDensity_absolutelyContinuous _ _) W.estimate

/-- Law of the key under the load measure. -/
def K (f : ℝ × ℝ → ℝ) : Measure ℝ := W.R.map f

instance (f : ℝ × ℝ → ℝ) : IsFiniteMeasure (W.K f) := by unfold K; infer_instance

lemma K_univ {f : ℝ × ℝ → ℝ} (hf : Measurable f) : (W.K f).real univ = W.R.real univ := by
  unfold K; rw [map_measureReal_apply hf MeasurableSet.univ, preimage_univ]

lemma K_lt {f : ℝ × ℝ → ℝ} (hf : Measurable f) : (W.K f).real univ < 1 := by
  rw [K_univ W hf]
  have := (ENNReal.toReal_lt_toReal W.R_univ.ne_top ENNReal.one_ne_top).2 W.R_univ
  simpa [Measure.real] using this

lemma R_ac : W.R ≪ volume := (withDensity_absolutelyContinuous _ _).trans W.density

instance nsc_fst : NullSingletonClass (W.K Prod.fst) := by
  constructor
  intro x
  unfold K
  rw [Measure.map_apply measurable_fst (measurableSet_singleton x)]
  apply W.R_ac
  have : (Prod.fst ⁻¹' {x} : Set (ℝ × ℝ)) = {x} ×ˢ univ := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

instance nsc_snd : NullSingletonClass (W.K Prod.snd) := by
  constructor
  intro x
  unfold K
  rw [Measure.map_apply measurable_snd (measurableSet_singleton x)]
  apply W.R_ac
  have : (Prod.snd ⁻¹' {x} : Set (ℝ × ℝ)) = univ ×ˢ {x} := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod]
  simp

lemma K_neg {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hpos : ∀ᵐ p ∂W.R, 0 < f p) :
    W.K f (Iic 0) = 0 := by
  unfold K
  rw [Measure.map_apply hf measurableSet_Iic]
  rw [ae_iff] at hpos
  have : f ⁻¹' Iic 0 = {p | ¬ 0 < f p} := by ext p; simp
  rw [this]; exact hpos

/-- Conditional work integral `∫_{key ≤ x} s dR`. -/
def mm (f : ℝ × ℝ → ℝ) (x : ℝ) : ℝ≥0∞ := ∫⁻ p in {p | f p ≤ x}, ENNReal.ofReal p.1 ∂W.R

lemma mm_measurable (f : ℝ × ℝ → ℝ) : Measurable (W.mm f) := by
  have : Monotone (W.mm f) := fun a b h =>
    lintegral_mono_set fun p (hp : f p ≤ a) => hp.trans h
  exact this.measurable

lemma load_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    W.load f x = ENNReal.ofReal (cdfR (W.K f) x) := by
  have hs : MeasurableSet {p | f p ≤ x} := measurableSet_le hf measurable_const
  unfold cdfR
  rw [ofReal_measureReal]
  unfold K
  rw [Measure.map_apply hf measurableSet_Iic]
  change _ = W.R {p | f p ≤ x}
  unfold R load
  rw [withDensity_apply _ hs, lintegral_const_mul _ (by fun_prop)]

lemma one_sub_load {f : ℝ × ℝ → ℝ} (hf : Measurable f) (x : ℝ) :
    1 - W.load f x = ENNReal.ofReal (1 - cdfR (W.K f) x) := by
  rw [W.load_eq hf, ENNReal.ofReal_sub _ (cdfR_nonneg x), ENNReal.ofReal_one]

/-- Change from the job law to the load measure. -/
lemma to_R {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ENNReal.ofReal W.lam * ∫⁻ p, g p ∂W.law = ∫⁻ p, ENNReal.ofReal (1 / p.1) * g p ∂W.R := by
  have hm : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) * g p :=
    (measurable_const.div measurable_fst).ennreal_ofReal.mul hg
  unfold R
  rw [lintegral_withDensity_eq_lintegral_mul _ W.dens_meas hm, ← lintegral_const_mul _ hg]
  refine lintegral_congr_ae ?_
  filter_upwards [W.size_pos] with p hp
  simp only [Pi.mul_apply]
  have : ENNReal.ofReal p.1 * ENNReal.ofReal (1 / p.1) = 1 := by
    rw [← ENNReal.ofReal_mul hp.le, mul_one_div_cancel hp.ne', ENNReal.ofReal_one]
  calc ENNReal.ofReal W.lam * g p
      = ENNReal.ofReal W.lam * (ENNReal.ofReal p.1 * ENNReal.ofReal (1 / p.1)) * g p := by
        rw [this, mul_one]
    _ = _ := by ring

lemma moment_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) (x : ℝ) : W.moment f x = W.mm f x := by
  have hs : MeasurableSet {p | f p ≤ x} := measurableSet_le hf measurable_const
  unfold moment mm R
  rw [setLIntegral_withDensity_eq_setLIntegral_mul _ W.dens_meas (by fun_prop) hs,
    ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [W.size_pos] with p hp
  simp only [Pi.mul_apply]
  rw [mul_assoc, ← ENNReal.ofReal_mul hp.le, sq]

/-- Twice the mean number waiting, for priority by the key `f`. -/
def AZ (f : ℝ × ℝ → ℝ) : ℝ≥0∞ := ∫⁻ p, ENNReal.ofReal (1 / p.1) *
  (ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)) ∂W.R

lemma div_two_sq {a : ℝ} (ha : 0 < a) (x : ℝ≥0∞) :
    x / (2 * ENNReal.ofReal a ^ 2) = 2⁻¹ * (ENNReal.ofReal (1 / a ^ 2) * x) := by
  rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    ← ENNReal.ofReal_pow ha.le, ← ENNReal.ofReal_inv_of_pos (pow_pos ha 2), one_div]
  ring

lemma div_ofReal {a : ℝ} (ha : 0 < a) (x : ℝ≥0∞) :
    x / ENNReal.ofReal a = ENNReal.ofReal (1 / a) * x := by
  rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos ha, one_div, mul_comm]

lemma cdf_comp_meas {f : ℝ × ℝ → ℝ} (hf : Measurable f) (n : ℕ) :
    Measurable fun p => ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ n) :=
  (measurable_const.div ((measurable_const.sub
    (cdfR_measurable.comp hf)).pow_const n)).ennreal_ofReal

/-- `∫ s⁻¹ s /(1-ρ_f(f)) dR` is the residence part `L`. -/
lemma L_map {f : ℝ × ℝ → ℝ} (hf : Measurable f) :
    L (W.K f) = ∫⁻ p, ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p))) ∂W.R := by
  unfold L
  conv_lhs => unfold K
  rw [lintegral_map (by
    exact (measurable_const.div (measurable_const.sub cdfR_measurable)).ennreal_ofReal) hf]
  rfl

theorem pspjf_number :
    2 * (ENNReal.ofReal W.lam * W.meanPSPJF) = W.AZ Prod.snd + 2 * L (W.K Prod.snd) := by
  have hf : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have e : ∀ p : ℝ × ℝ, W.moment Prod.snd p.2 / (2 * (1 - W.load Prod.snd p.2) ^ 2)
      + ENNReal.ofReal p.1 / (1 - W.load Prod.snd p.2)
      = 2⁻¹ * (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2)
        + ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) * ENNReal.ofReal p.1 := by
    intro p
    have h0 := one_sub_pos (M := W.K Prod.snd) (W.K_lt hf) p.2
    rw [W.one_sub_load hf, W.moment_eq hf, div_two_sq h0, div_ofReal h0]
  have hmA : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2 :=
    (W.cdf_comp_meas hf 2).mul ((W.mm_measurable _).comp hf)
  have hmL : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) := by
    simpa using W.cdf_comp_meas hf 1
  have hinv : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) :=
    (measurable_const.div measurable_fst).ennreal_ofReal
  unfold meanPSPJF
  simp_rw [e]
  rw [W.to_R (g := fun p =>
      2⁻¹ * (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2)
        + ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) * ENNReal.ofReal p.1)
    ((hmA.const_mul _).add (hmL.mul measurable_fst.ennreal_ofReal))]
  have e2 : ∀ᵐ p ∂W.R, ENNReal.ofReal (1 / p.1) *
      (2⁻¹ * (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2)
        + ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) * ENNReal.ofReal p.1)
      = 2⁻¹ * (ENNReal.ofReal (1 / p.1) *
          (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2))
        + ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) := by
    filter_upwards [W.R_pos] with p hp
    have : ENNReal.ofReal (1 / p.1) * ENNReal.ofReal p.1 = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hp.ne', ENNReal.ofReal_one]
    rw [mul_add, mul_left_comm (ENNReal.ofReal (1 / p.1)) (ENNReal.ofReal (1 / (1 - _))), this,
      mul_one, mul_left_comm]
  have hI : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2) := hinv.mul hmA
  rw [lintegral_congr_ae e2, lintegral_add_left (hI.const_mul _),
    lintegral_const_mul _ hI, ← W.L_map hf, mul_add, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rfl

/-- The map to the size marginal. -/
lemma mm_fst (x : ℝ) : W.mm Prod.fst x = ∫⁻ y in Iic x, ENNReal.ofReal y ∂(W.K Prod.fst) := by
  unfold K mm
  rw [setLIntegral_map measurableSet_Iic (by fun_prop) measurable_fst]
  rfl

lemma AZ_fst : W.AZ Prod.fst = A2 (W.K Prod.fst) := by
  unfold A2 AZ
  have hm : Measurable fun x : ℝ => ENNReal.ofReal (1 / x) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.fst) x) ^ 2) *
        ∫⁻ y in Iic x, ENNReal.ofReal y ∂(W.K Prod.fst)) := by
    refine (measurable_const.div measurable_id).ennreal_ofReal.mul (Measurable.mul ?_ ?_)
    · exact (measurable_const.div ((measurable_const.sub
        cdfR_measurable).pow_const 2)).ennreal_ofReal
    · have : Monotone fun x => ∫⁻ y in Iic x, ENNReal.ofReal y ∂(W.K Prod.fst) :=
        fun a b h => lintegral_mono_set (Iic_subset_Iic.2 h)
      exact this.measurable
  have e : ∀ x, W.mm Prod.fst x = ∫⁻ y in Iic x, ENNReal.ofReal y ∂(W.K Prod.fst) := W.mm_fst
  simp_rw [e]
  have := lintegral_map (μ := W.R) hm measurable_fst
  exact this.symm

/-! ### The SRPT side -/

lemma tail_eq (x : ℝ) : ENNReal.ofReal W.lam * W.law {p' | x < p'.1}
    = ∫⁻ y in Ioi x, ENNReal.ofReal (1 / y) ∂(W.K Prod.fst) := by
  have hs : MeasurableSet {p' : ℝ × ℝ | x < p'.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h := W.to_R (g := {p' : ℝ × ℝ | x < p'.1}.indicator 1) (measurable_one.indicator hs)
  rw [lintegral_indicator_one hs] at h
  rw [h]
  unfold K
  rw [setLIntegral_map measurableSet_Ioi (by fun_prop) measurable_fst,
    ← lintegral_indicator (measurable_fst measurableSet_Ioi)]
  refine lintegral_congr fun p => ?_
  by_cases hp : x < p.1 <;> simp [indicator, hp]

end Workload

/-- Tonelli: the extra waiting of SRPT, written from the small or from the large job. -/
lemma X_swap {M : Measure ℝ} [IsFiniteMeasure M] [NullSingletonClass M] :
    ∫⁻ y, ENNReal.ofReal y * ENNReal.ofReal (1 / (1 - cdfR M y) ^ 2)
        * (∫⁻ x in Ioi y, ENNReal.ofReal (1 / x) ∂M) ∂M = X M := by
  have hS : MeasurableSet {q : ℝ × ℝ | q.1 < q.2} := measurableSet_lt measurable_fst measurable_snd
  have hg : Measurable fun y => ENNReal.ofReal y * ENNReal.ofReal (1 / (1 - cdfR M y) ^ 2) :=
    measurable_id.ennreal_ofReal.mul (measurable_const.div ((measurable_const.sub
      cdfR_measurable).pow_const 2)).ennreal_ofReal
  have hi : Measurable fun x : ℝ => ENNReal.ofReal (1 / x) :=
    (measurable_const.div measurable_id).ennreal_ofReal
  have e1 : ∀ y, ENNReal.ofReal y * ENNReal.ofReal (1 / (1 - cdfR M y) ^ 2)
        * (∫⁻ x in Ioi y, ENNReal.ofReal (1 / x) ∂M)
      = ∫⁻ x, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q => ENNReal.ofReal q.1 *
          ENNReal.ofReal (1 / (1 - cdfR M q.1) ^ 2) * ENNReal.ofReal (1 / q.2)) (y, x) ∂M := by
    intro y
    rw [← lintegral_const_mul _ hi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun x => ?_
    simp [indicator]
  simp_rw [e1]
  rw [lintegral_lintegral_swap]
  · refine lintegral_congr fun x => ?_
    have e2 : ∀ y, {q : ℝ × ℝ | q.1 < q.2}.indicator (fun q => ENNReal.ofReal q.1 *
          ENNReal.ofReal (1 / (1 - cdfR M q.1) ^ 2) * ENNReal.ofReal (1 / q.2)) (y, x)
        = (Iio x).indicator (fun y => ENNReal.ofReal (1 / x) * (ENNReal.ofReal y *
          ENNReal.ofReal (1 / (1 - cdfR M y) ^ 2))) y := by
      intro y
      by_cases h : y < x
      · simp [indicator, h, mul_comm]
      · simp [indicator, h]
    simp_rw [e2]
    rw [lintegral_indicator measurableSet_Iio, lintegral_const_mul _ hg,
      setLIntegral_congr Iio_ae_eq_Iic]
  · refine (Measurable.indicator ?_ hS).aemeasurable
    exact (hg.comp measurable_fst).mul (hi.comp measurable_snd)

namespace Workload
variable {α β : ℝ} (W : Workload α β)

theorem srpt_number : 2 * (ENNReal.ofReal W.lam * W.meanSRPT)
    = A2 (W.K Prod.fst) + X (W.K Prod.fst) + 2 * Res (W.K Prod.fst) := by
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  set M := W.K Prod.fst with hMdef
  have hlt : M.real univ < 1 := W.K_lt hf
  have hmres : Measurable fun x : ℝ => ∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M t)) := by
    have : Monotone fun x : ℝ => ∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M t)) :=
      fun a b h => lintegral_mono_set (Ioo_subset_Ioo_right h)
    exact this.measurable
  have hmm : Measurable fun x : ℝ => ∫⁻ y in Iic x, ENNReal.ofReal y ∂M := by
    have : Monotone fun x => ∫⁻ y in Iic x, ENNReal.ofReal y ∂M :=
      fun a b h => lintegral_mono_set (Iic_subset_Iic.2 h)
    exact this.measurable
  have hmt : Measurable fun x : ℝ => ∫⁻ y in Ioi x, ENNReal.ofReal (1 / y) ∂M := by
    have : Antitone fun x => ∫⁻ y in Ioi x, ENNReal.ofReal (1 / y) ∂M :=
      fun a b h => lintegral_mono_set (Ioi_subset_Ioi h)
    exact this.measurable
  have hc : Measurable fun x : ℝ => ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2) :=
    (measurable_const.div ((measurable_const.sub cdfR_measurable).pow_const 2)).ennreal_ofReal
  have hinv : Measurable fun x : ℝ => ENNReal.ofReal (1 / x) :=
    (measurable_const.div measurable_id).ennreal_ofReal
  -- per-size response time, as a function of the size only
  set g : ℝ → ℝ≥0∞ := fun x =>
    2⁻¹ * (ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2) * ((∫⁻ y in Iic x, ENNReal.ofReal y ∂M)
      + ENNReal.ofReal (x ^ 2) * ∫⁻ y in Ioi x, ENNReal.ofReal (1 / y) ∂M))
    + ∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M t)) with hg
  have hgm : Measurable g := by
    refine Measurable.add (Measurable.const_mul (hc.mul (hmm.add (Measurable.mul ?_ hmt))) _) hmres
    fun_prop
  have e : ∀ p : ℝ × ℝ, (W.moment Prod.fst p.1
        + ENNReal.ofReal W.lam * (ENNReal.ofReal (p.1 ^ 2) * W.law {p' | p.1 < p'.1}))
      / (2 * (1 - W.load Prod.fst p.1) ^ 2)
      + ∫⁻ t in Ioo 0 p.1, (1 - W.load Prod.fst t)⁻¹ = g p.1 := by
    intro p
    have h0 := one_sub_pos (M := M) hlt p.1
    rw [W.one_sub_load hf, W.moment_eq hf, div_two_sq h0, mul_left_comm (ENNReal.ofReal W.lam),
      W.tail_eq, W.mm_fst, hg]
    congr 1
    refine lintegral_congr fun t => ?_
    have h1 := one_sub_pos (M := M) hlt t
    rw [W.one_sub_load hf, ← ENNReal.ofReal_inv_of_pos h1, one_div]
  unfold meanSRPT
  simp_rw [e]
  rw [W.to_R (g := fun p => g p.1) (hgm.comp hf)]
  have hmap : ∫⁻ p, ENNReal.ofReal (1 / p.1) * g p.1 ∂W.R
      = ∫⁻ x, ENNReal.ofReal (1 / x) * g x ∂M := by
    rw [hMdef]; unfold K
    exact (lintegral_map (hinv.mul hgm) measurable_fst).symm
  have hpos : ∀ᵐ x ∂M, 0 < x := ae_pos (W.K_neg hf W.R_pos)
  have hsplit : ∀ᵐ x ∂M, ENNReal.ofReal (1 / x) * g x
      = 2⁻¹ * (ENNReal.ofReal (1 / x) * (ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2)
          * ∫⁻ y in Iic x, ENNReal.ofReal y ∂M))
        + (2⁻¹ * (ENNReal.ofReal x * ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2)
          * ∫⁻ y in Ioi x, ENNReal.ofReal (1 / y) ∂M)
        + ENNReal.ofReal (1 / x) * ∫⁻ t in Ioo 0 x, ENNReal.ofReal (1 / (1 - cdfR M t))) := by
    filter_upwards [hpos] with x hx
    have : ENNReal.ofReal (1 / x) * ENNReal.ofReal (x ^ 2) = ENNReal.ofReal x := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [← this, hg]
    ring
  rw [hmap, lintegral_congr_ae hsplit, lintegral_add_left, lintegral_add_left,
    lintegral_const_mul, lintegral_const_mul, X_swap, mul_add, mul_add, ← mul_assoc, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, one_mul, ← add_assoc]
  · rfl
  · exact ((measurable_id.ennreal_ofReal.mul hc).mul hmt)
  · exact hinv.mul (hc.mul hmm)
  · exact ((measurable_id.ennreal_ofReal.mul hc).mul hmt).const_mul _
  · exact (hinv.mul (hc.mul hmm)).const_mul _

end Workload


/-! ## 5. From estimates to true sizes (a direct proof of SGM Theorem 9.1(a)) -/

namespace Workload
variable {α β : ℝ} (W : Workload α β)

/-- `∫_{u>0} u⁻² W_f(u) du`, where `W_f(u) = m_f(u)/(1-ρ_f(u))` is twice the mean relevant work. -/
def V (f : ℝ × ℝ → ℝ) : ℝ≥0∞ := ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) *
  (ENNReal.ofReal (1 / (1 - cdfR (W.K f) u)) * W.mm f u)

lemma work_identity {f : ℝ × ℝ → ℝ} (hf : Measurable f) [NullSingletonClass (W.K f)]
    (hpos : ∀ᵐ p ∂W.R, 0 < f p) (u : ℝ) :
    ∫⁻ p in {p | f p ≤ u}, (ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)
        + ENNReal.ofReal p.1 * ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)))) ∂W.R
      = ENNReal.ofReal (1 / (1 - cdfR (W.K f) u)) * W.mm f u := by
  have hlt : (W.K f).real univ < 1 := W.K_lt hf
  have hM : W.K f (Iic 0) = 0 := W.K_neg hf hpos
  have hset : MeasurableSet {p : ℝ × ℝ | f p ≤ u} := measurableSet_le hf measurable_const
  have hc2 := W.cdf_comp_meas hf 2
  have hc1 : Measurable fun p => ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p))) := by
    simpa using W.cdf_comp_meas hf 1
  have hA : Measurable fun p =>
      ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p) :=
    hc2.mul ((W.mm_measurable f).comp hf)
  have hT : MeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | f q.2 ≤ f q.1} :=
    measurableSet_le (hf.comp measurable_snd) (hf.comp measurable_fst)
  have e1 : ∀ p, ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)
      = ∫⁻ p', {q : (ℝ × ℝ) × (ℝ × ℝ) | f q.2 ≤ f q.1}.indicator (fun q =>
        ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f q.1)) ^ 2) * ENNReal.ofReal q.2.1) (p, p') ∂W.R := by
    intro p
    unfold mm
    rw [← lintegral_const_mul _ (by fun_prop),
      ← lintegral_indicator (measurableSet_le hf measurable_const)]
    refine lintegral_congr fun p' => ?_
    simp [indicator]
  have hI : ∫⁻ p in {p | f p ≤ u},
      (ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)) ∂W.R
      = ∫⁻ p' in {p | f p ≤ u}, ENNReal.ofReal p'.1 * ENNReal.ofReal
        (1 / (1 - cdfR (W.K f) u) - 1 / (1 - cdfR (W.K f) (f p'))) ∂W.R := by
    simp_rw [e1]
    rw [lintegral_lintegral_swap, ← lintegral_indicator hset]
    · refine lintegral_congr fun p' => ?_
      by_cases hp' : f p' ≤ u
      · rw [indicator_of_mem (by exact hp')]
        have e2 : ∀ p, {q : (ℝ × ℝ) × (ℝ × ℝ) | f q.2 ≤ f q.1}.indicator (fun q =>
            ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f q.1)) ^ 2) * ENNReal.ofReal q.2.1) (p, p')
            = ENNReal.ofReal p'.1 * (Ici (f p')).indicator (fun x =>
              ENNReal.ofReal (1 / (1 - cdfR (W.K f) x) ^ 2)) (f p) := by
          intro p
          by_cases h : f p' ≤ f p <;> simp [indicator, h, mul_comm]
        simp_rw [e2]
        have hci : Measurable ((Ici (f p')).indicator (fun x =>
            ENNReal.ofReal (1 / (1 - cdfR (W.K f) x) ^ 2))) :=
          (measurable_const.div ((measurable_const.sub
            cdfR_measurable).pow_const 2)).ennreal_ofReal.indicator measurableSet_Ici
        have hcf : Measurable fun p => (Ici (f p')).indicator (fun x =>
            ENNReal.ofReal (1 / (1 - cdfR (W.K f) x) ^ 2)) (f p) := hci.comp hf
        rw [lintegral_const_mul _ hcf]
        congr 1
        have e3 : ∫⁻ p in {p | f p ≤ u}, (Ici (f p')).indicator (fun x =>
              ENNReal.ofReal (1 / (1 - cdfR (W.K f) x) ^ 2)) (f p) ∂W.R
            = ∫⁻ x in Iic u, (Ici (f p')).indicator (fun x =>
              ENNReal.ofReal (1 / (1 - cdfR (W.K f) x) ^ 2)) x ∂(W.K f) := by
          exact (setLIntegral_map (μ := W.R) measurableSet_Iic hci hf).symm
        rw [e3, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Ici_inter_Iic, ← setLIntegral_congr Ioc_ae_eq_Icc, int_inv_sq hM hlt hp']
      · rw [indicator_of_notMem (by exact hp')]
        rw [← lintegral_indicator hset, ← lintegral_zero (μ := W.R)]
        refine lintegral_congr fun p => ?_
        by_cases hp : f p ≤ u
        · have : ¬ f p' ≤ f p := fun h => hp' (h.trans hp)
          simp [indicator, this]
        · simp [indicator, hp]
    · refine (Measurable.indicator ?_ hT).aemeasurable
      exact (hc2.comp measurable_fst).mul
        (measurable_fst.comp measurable_snd).ennreal_ofReal
  rw [lintegral_add_left hA, hI, ← lintegral_add_right _ (by
    exact measurable_fst.ennreal_ofReal.mul hc1)]
  unfold mm
  rw [← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun hset fun p hp => ?_
  have h1 := one_sub_pos (M := W.K f) hlt u
  have h2 := one_sub_pos (M := W.K f) hlt (f p)
  have h3 : cdfR (W.K f) (f p) ≤ cdfR (W.K f) u := cdfR_mono hp
  have h4 : 1 / (1 - cdfR (W.K f) (f p)) ≤ 1 / (1 - cdfR (W.K f) u) :=
    one_div_le_one_div_of_le h1 (by linarith)
  rw [← mul_add, ← ENNReal.ofReal_add (by linarith) (by positivity), sub_add_cancel, mul_comm]

lemma V_eq {f : ℝ × ℝ → ℝ} (hf : Measurable f) [NullSingletonClass (W.K f)]
    (hpos : ∀ᵐ p ∂W.R, 0 < f p) :
    ∫⁻ p, ENNReal.ofReal (1 / f p) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)
        + ENNReal.ofReal p.1 * ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)))) ∂W.R = W.V f := by
  have hc1 : Measurable fun p => ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p))) := by
    simpa using W.cdf_comp_meas hf 1
  have hG : Measurable fun p => ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p)) ^ 2) * W.mm f (f p)
        + ENNReal.ofReal p.1 * ENNReal.ofReal (1 / (1 - cdfR (W.K f) (f p))) :=
    ((W.cdf_comp_meas hf 2).mul ((W.mm_measurable f).comp hf)).add
      (measurable_fst.ennreal_ofReal.mul hc1)
  rw [layer_inv hf hpos hG]
  unfold V
  refine lintegral_congr fun u => ?_
  rw [W.work_identity hf hpos u]

lemma V_fst : W.V Prod.fst = W.AZ Prod.fst + L (W.K Prod.fst) := by
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hinv : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) :=
    (measurable_const.div measurable_fst).ennreal_ofReal
  rw [← W.V_eq hf W.R_pos, W.L_map hf]
  unfold AZ
  have hI : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.fst) p.1) ^ 2) * W.mm Prod.fst p.1) :=
    hinv.mul ((W.cdf_comp_meas hf 2).mul ((W.mm_measurable _).comp hf))
  rw [← lintegral_add_left hI]
  refine lintegral_congr_ae ?_
  filter_upwards [W.R_pos] with p hp
  have : ENNReal.ofReal (1 / p.1) * ENNReal.ofReal p.1 = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hp.ne', ENNReal.ofReal_one]
  rw [mul_add, ← mul_assoc (ENNReal.ofReal (1 / p.1)) (ENNReal.ofReal p.1), this, one_mul]

variable (hβ : 0 < β) (hαβ : β ≤ α)
include hβ

lemma est_pos : ∀ᵐ p ∂W.R, 0 < p.2 := by
  filter_upwards [W.R_pos, W.R_est] with p h1 h2
  exact (mul_pos hβ h1).trans_le h2.1

include hαβ

lemma AZ_snd_le : W.AZ Prod.snd + L (W.K Prod.snd) ≤ ENNReal.ofReal α * W.V Prod.snd := by
  have hα : 0 < α := hβ.trans_le hαβ
  have hf : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hinv : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) :=
    (measurable_const.div measurable_fst).ennreal_ofReal
  have hc1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) := by
    simpa using W.cdf_comp_meas hf 1
  have hA : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2 :=
    (W.cdf_comp_meas hf 2).mul ((W.mm_measurable Prod.snd).comp hf)
  have hinv2 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2) :=
    (measurable_const.div measurable_snd).ennreal_ofReal
  rw [← W.V_eq hf (W.est_pos hβ), W.L_map hf]
  unfold AZ
  have hI : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.1) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2) := hinv.mul hA
  have hJ : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2) *
      (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2
        + ENNReal.ofReal p.1 * ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2))) :=
    hinv2.mul (hA.add (measurable_fst.ennreal_ofReal.mul hc1))
  rw [← lintegral_add_left hI, ← lintegral_const_mul _ hJ]
  refine lintegral_mono_ae ?_
  filter_upwards [W.R_pos, W.R_est, W.est_pos hβ] with p h1 h2 h3
  have k1 : ENNReal.ofReal (1 / p.1) ≤ ENNReal.ofReal α * ENNReal.ofReal (1 / p.2) := by
    rw [← ENNReal.ofReal_mul hα.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_one_div, div_le_div_iff₀ h1 h3]
    linarith [h2.2]
  have k2 : 1 ≤ ENNReal.ofReal α * ENNReal.ofReal (1 / p.2) * ENNReal.ofReal p.1 := by
    have : ENNReal.ofReal (1 / p.1) * ENNReal.ofReal p.1 = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel h1.ne', ENNReal.ofReal_one]
    rw [← this]
    gcongr
  calc _ ≤ ENNReal.ofReal α * ENNReal.ofReal (1 / p.2) *
          (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2) ^ 2) * W.mm Prod.snd p.2)
        + ENNReal.ofReal α * ENNReal.ofReal (1 / p.2) * ENNReal.ofReal p.1 *
          ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) := by
        refine add_le_add (mul_le_mul_left k1 _) ?_
        calc ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2))
            = 1 * ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.snd) p.2)) := (one_mul _).symm
          _ ≤ _ := mul_le_mul_left k2 _
    _ = _ := by ring

lemma V_snd_le : W.V Prod.snd ≤ ENNReal.ofReal (1 / β) * W.V Prod.fst := by
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hs : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hmono : ∀ u : ℝ, W.R {p | p.2 ≤ u} ≤ W.R {p | p.1 ≤ u / β} := by
    intro u
    refine measure_mono_ae ?_
    filter_upwards [W.R_est] with p hp h
    have h' : p.2 ≤ u := h
    change p.1 ≤ u / β
    rw [le_div_iff₀ hβ]; linarith [hp.1]
  have hcdf : ∀ u, cdfR (W.K Prod.snd) u ≤ cdfR (W.K Prod.fst) (u / β) := by
    intro u
    unfold cdfR K
    rw [map_measureReal_apply hs measurableSet_Iic, map_measureReal_apply hf measurableSet_Iic]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (hmono u)
  have hmm : ∀ u, W.mm Prod.snd u ≤ W.mm Prod.fst (u / β) := by
    intro u
    unfold mm
    refine lintegral_mono' (Measure.restrict_mono_ae ?_) le_rfl
    filter_upwards [W.R_est] with p hp h
    have h' : p.2 ≤ u := h
    change p.1 ≤ u / β
    rw [le_div_iff₀ hβ]; linarith [hp.1]
  set F : ℝ → ℝ≥0∞ := fun x => ENNReal.ofReal (1 / x ^ 2) *
    (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.fst) x)) * W.mm Prod.fst x) with hF
  have hFm : Measurable F := by
    refine Measurable.mul (by fun_prop) (Measurable.mul ?_ (W.mm_measurable _))
    exact (measurable_const.div (measurable_const.sub cdfR_measurable)).ennreal_ofReal
  have step : W.V Prod.snd ≤ ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (1 / β ^ 2) * F (u / β) := by
    unfold V
    refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
    have hu : 0 < u := hu
    have e : ENNReal.ofReal (1 / β ^ 2) * F (u / β) = ENNReal.ofReal (1 / u ^ 2) *
        (ENNReal.ofReal (1 / (1 - cdfR (W.K Prod.fst) (u / β))) * W.mm Prod.fst (u / β)) := by
      rw [hF]
      simp only
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    rw [e]
    gcongr
    · exact one_sub_pos (M := W.K Prod.fst) (W.K_lt hf) (u / β)
    · exact hcdf u
    · exact hmm u
  refine step.trans (le_of_eq ?_)
  have hFc : Measurable fun u => F (u / β) := hFm.comp (measurable_id.div_const β)
  rw [lintegral_const_mul _ hFc,
    ← lintegral_indicator measurableSet_Ioi]
  have e : ∀ u, (Ioi (0 : ℝ)).indicator (fun u => F (u / β)) u
      = ((Ioi (0 : ℝ)).indicator F) (β⁻¹ * u) := by
    intro u
    have : (0 < β⁻¹ * u) ↔ 0 < u := by
      rw [mul_pos_iff_of_pos_left (inv_pos.2 hβ)]
    by_cases h : 0 < u
    · simp [indicator, h, hβ, div_eq_inv_mul]
    · have h2 : ¬ 0 < β⁻¹ * u := fun h3 => h (this.1 h3)
      rw [indicator_of_notMem (by exact h), indicator_of_notMem (by exact h2)]
  simp_rw [e]
  have hmapv := Real.map_volume_mul_left (a := β⁻¹) (inv_pos.2 hβ).ne'
  have hint : ∫⁻ u, ((Ioi (0 : ℝ)).indicator F) (β⁻¹ * u)
      = ENNReal.ofReal β * ∫⁻ x, (Ioi (0 : ℝ)).indicator F x := by
    rw [← lintegral_map (hFm.indicator measurableSet_Ioi) (measurable_const_mul β⁻¹), hmapv,
      lintegral_smul_measure, inv_inv, abs_of_pos hβ, smul_eq_mul]
  rw [hint, lintegral_indicator measurableSet_Ioi, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  field_simp

end Workload

/-- The PSJF residence part depends only on the total load. -/
lemma L_total {M : Measure ℝ} [IsFiniteMeasure M] [NullSingletonClass M] (hM : M (Iic 0) = 0)
    (hlt : M.real univ < 1) : L M = ENNReal.ofReal (-Real.log (1 - M.real univ)) := by
  have hm : Measurable fun x => ENNReal.ofReal (1 / (1 - cdfR M x)) :=
    (measurable_const.div (measurable_const.sub cdfR_measurable)).ennreal_ofReal
  have hcov : AECover M atTop fun n : ℕ => Ioc (0 : ℝ) n := by
    constructor
    · filter_upwards [ae_pos hM] with x hx
      obtain ⟨N, hN⟩ := exists_nat_ge x
      filter_upwards [eventually_ge_atTop N] with n hn
      exact ⟨hx, hN.trans (by exact_mod_cast hn)⟩
    · exact fun n => measurableSet_Ioc
  have h1 := hcov.lintegral_tendsto_of_nat (f := fun x => ENNReal.ofReal (1 / (1 - cdfR M x)))
    hm.aemeasurable
  have hG0 : cdfR M 0 = 0 := by unfold cdfR; simp [Measure.real, hM]
  have e : ∀ n : ℕ, ∫⁻ x in Ioc (0 : ℝ) n, ENNReal.ofReal (1 / (1 - cdfR M x)) ∂M
      = ENNReal.ofReal (-Real.log (1 - cdfR M n)) := by
    intro n
    rw [int_inv hM hlt (Nat.cast_nonneg n), hG0, sub_zero, div_one]
  simp_rw [e] at h1
  have hG : Tendsto (fun n : ℕ => cdfR M n) atTop (𝓝 (M.real univ)) := by
    have := (tendsto_measure_Iic_atTop M).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (ENNReal.tendsto_toReal (measure_ne_top M univ)).comp this
  have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (-Real.log (1 - cdfR M n))) atTop
      (𝓝 (ENNReal.ofReal (-Real.log (1 - M.real univ)))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.neg ?_)
    have hne : (1 - M.real univ) ≠ 0 := by
      have : 0 < 1 - M.real univ := by linarith
      exact this.ne'
    exact (Real.continuousAt_log hne).tendsto.comp (tendsto_const_nhds.sub hG)
  exact tendsto_nhds_unique h1 h2


/-! ## 6. The sharp constant and its numerical value -/

/-- `κ(ρ) = (ρ + (1-ρ) ln(1/(1-ρ))) / (ρ(2-ρ))`. -/
def kappa (r : ℝ) : ℝ := (r - (1 - r) * Real.log (1 - r)) / (r * (2 - r))

/-- The sharp constant `C* = sup_{0<ρ<1} κ(ρ) = 1.1699...`. -/
def Cstar : ℝ := sSup (kappa '' Ioo 0 1)

lemma log_ge_pade {y : ℝ} (hy : 1 ≤ y) : 2 * (y - 1) / (y + 1) ≤ Real.log y := by
  have hmono : MonotoneOn (fun y : ℝ => Real.log y - 2 * (y - 1) / (y + 1)) (Ici 1) := by
    have hder : ∀ x : ℝ, 1 ≤ x → HasDerivAt (fun y : ℝ => Real.log y - 2 * (y - 1) / (y + 1))
        (x⁻¹ - (2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2) x := by
      intro x hx
      have h1 : HasDerivAt (fun y : ℝ => 2 * (y - 1)) 2 x := by
        simpa using ((hasDerivAt_id x).sub_const 1).const_mul 2
      exact (Real.hasDerivAt_log (by linarith)).sub
        (h1.div ((hasDerivAt_id x).add_const 1) (by simp; linarith))
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx1 : 1 ≤ x := interior_subset hx
    rw [(hder x hx1).deriv]
    have : x⁻¹ - (2 * (x + 1) - 2 * (x - 1) * 1) / (x + 1) ^ 2 = (x - 1) ^ 2 / (x * (x + 1) ^ 2) := by
      field_simp; ring
    rw [this]; positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [sub_self, mul_zero, zero_div, Real.log_one] at this
  linarith

lemma log_le_half {y : ℝ} (hy : 1 ≤ y) : Real.log y ≤ (y - 1 / y) / 2 := by
  have hmono : MonotoneOn (fun y : ℝ => (y - y⁻¹) / 2 - Real.log y) (Ici 1) := by
    have hder : ∀ x : ℝ, 1 ≤ x → HasDerivAt (fun y : ℝ => (y - y⁻¹) / 2 - Real.log y)
        ((1 - -(x ^ 2)⁻¹) / 2 - x⁻¹) x := by
      intro x hx
      exact (((hasDerivAt_id x).sub (hasDerivAt_inv (by linarith))).div_const 2).sub
        (Real.hasDerivAt_log (by linarith))
    refine monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hder x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx1 : 1 ≤ x := interior_subset hx
    rw [(hder x hx1).deriv]
    have : (1 - -(x ^ 2)⁻¹) / 2 - x⁻¹ = (x - 1) ^ 2 / (2 * x ^ 2) := by
      field_simp; ring
    rw [this]; positivity
  have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 hy) hy
  simp only [inv_one, sub_self, zero_div, Real.log_one] at this
  rw [one_div]; linarith

/-- Rational bounds for `ln(15/64)`. -/
lemma log_anchor : -1.45088 ≤ Real.log (15 / 64) ∧ Real.log (15 / 64) ≤ -1.4508 := by
  have e : Real.log (15 / 64) = -Real.log (16 / 15) - 2 * Real.log 2 := by
    have : (15 / 64 : ℝ) = (16 / 15)⁻¹ * ((2 : ℝ) ^ 2)⁻¹ := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_inv, Real.log_inv, Real.log_pow]
    push_cast; ring
  have h1 := log_le_half (y := 16 / 15) (by norm_num)
  have h2 := log_ge_pade (y := 16 / 15) (by norm_num)
  have h3 := Real.log_two_gt_d9
  have h4 := Real.log_two_lt_d9
  norm_num at h1 h2
  rw [e]
  constructor <;> norm_num <;> linarith

lemma g_nonneg {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    0 ≤ 1.17 * (1 - t ^ 2) - (1 - t) + t * Real.log t := by
  have hl := log_anchor.1
  rcases le_or_gt t (15 / 64) with ha | ha
  · -- `t ≤ 15/64`
    have hy : 1 ≤ (15 / 64) / t := by rw [le_div_iff₀ h0]; linarith
    have h2 := log_le_half hy
    rw [Real.log_div (by norm_num) h0.ne', one_div_div] at h2
    have h3 : t * (((15 / 64) / t - t / (15 / 64)) / 2) = (15 / 64 - t ^ 2 * (64 / 15)) / 2 := by
      field_simp
    have h4 : t * (Real.log (15 / 64) - Real.log t) ≤ (15 / 64 - t ^ 2 * (64 / 15)) / 2 := by
      rw [← h3]; exact mul_le_mul_of_nonneg_left h2 h0.le
    nlinarith [sq_nonneg (t - 0.234), mul_le_mul_of_nonneg_left hl h0.le]
  · rcases le_or_gt t (1 / 2) with hb | hb
    · have hy : 1 ≤ t / (15 / 64) := by rw [le_div_iff₀ (by norm_num)]; linarith
      have h2 := log_ge_pade hy
      rw [Real.log_div h0.ne' (by norm_num)] at h2
      have h3 : 2 * (t / (15 / 64) - 1) / (t / (15 / 64) + 1)
          = 2 * (t - 15 / 64) / (t + 15 / 64) := by
        field_simp
      rw [h3, div_le_iff₀ (by linarith)] at h2
      have hv : 0 < t - 15 / 64 := by linarith
      have key : 0 ≤ (1.17 * (1 - t ^ 2) - (1 - t) + t * Real.log t) * (t + 15 / 64) := by
        have hts : 0 < t + 15 / 64 := by linarith
        have k1 := mul_le_mul_of_nonneg_left h2 h0.le
        have k2 := mul_le_mul_of_nonneg_left hl (mul_pos h0 hts).le
        have k3 : 0 ≤ (t - 15 / 64) ^ 2 * (1 / 2 - t) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith [sq_nonneg (t - 15 / 64)]
      exact nonneg_of_mul_nonneg_left key (by linarith)
    · rcases le_or_gt t 0.72 with hc | hc
      · have hy : 1 ≤ t / (1 / 2) := by rw [le_div_iff₀ (by norm_num)]; linarith
        have h2 := log_ge_pade hy
        have hlog2 : Real.log (1 / 2) = -Real.log 2 := by rw [one_div, Real.log_inv]
        rw [Real.log_div h0.ne' (by norm_num), hlog2] at h2
        have h3 : 2 * (t / (1 / 2) - 1) / (t / (1 / 2) + 1) = 2 * (t - 1 / 2) / (t + 1 / 2) := by
          field_simp
        rw [h3, div_le_iff₀ (by linarith)] at h2
        have h4 := Real.log_two_lt_d9
        have key : 0 ≤ (1.17 * (1 - t ^ 2) - (1 - t) + t * Real.log t) * (t + 1 / 2) := by
          have hts : 0 < t + 1 / 2 := by linarith
          have k1 := mul_le_mul_of_nonneg_left h2 h0.le
          have k2 := mul_le_mul_of_nonneg_left h4.le (mul_pos h0 hts).le
          nlinarith [mul_nonneg (sub_nonneg.2 hb.le) (sub_nonneg.2 hc),
            mul_nonneg (mul_nonneg (sub_nonneg.2 hb.le) (sub_nonneg.2 hc)) h0.le]
        exact nonneg_of_mul_nonneg_left key (by linarith)
      · have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 h0)
        rw [Real.log_inv] at h2
        have h3 : t * (-Real.log t) ≤ t * (t⁻¹ - 1) := mul_le_mul_of_nonneg_left h2 h0.le
        rw [mul_sub, mul_inv_cancel₀ h0.ne', mul_one] at h3
        nlinarith [mul_pos (sub_pos.2 h1) (sub_pos.2 hc)]

lemma kappa_le {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) : kappa r ≤ 1.17 := by
  have hd : 0 < r * (2 - r) := mul_pos hr.1 (by linarith [hr.2])
  unfold kappa
  rw [div_le_iff₀ hd]
  have := g_nonneg (t := 1 - r) (by linarith [hr.2]) (by linarith [hr.1])
  nlinarith

lemma bdd : BddAbove (kappa '' Ioo (0 : ℝ) 1) :=
  ⟨1.17, by rintro _ ⟨r, hr, rfl⟩; exact kappa_le hr⟩

/-- Certified value: `1.1699 < C* ≤ 1.17`. -/
theorem Cstar_bounds : 1.1699 < Cstar ∧ Cstar ≤ 1.17 := by
  constructor
  · refine lt_of_lt_of_le ?_ (le_csSup bdd ⟨49 / 64, by norm_num, rfl⟩)
    have h := log_anchor.2
    unfold kappa
    rw [lt_div_iff₀ (by norm_num)]
    have e : (1 - 49 / 64 : ℝ) = 15 / 64 := by norm_num
    rw [e]
    norm_num at h ⊢
    linarith
  · refine csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_
    rintro _ ⟨r, hr, rfl⟩
    exact kappa_le hr

lemma Cstar_pos : 0 < Cstar := by linarith [Cstar_bounds.1]

/-- Pointwise comparison of the PSJF and SRPT kernels. -/
lemma kernel_le : ∀ q ∈ Ioc (0 : ℝ) 1, 1 / q - 1 - Real.log q ≤ Cstar * (1 / q - q) := by
  rintro q ⟨h0, h1⟩
  rcases eq_or_lt_of_le h1 with rfl | h1
  · simp
  · have h := le_csSup bdd ⟨1 - q, ⟨by linarith, by linarith⟩, rfl⟩
    change kappa (1 - q) ≤ Cstar at h
    unfold kappa at h
    have hd : 0 < (1 - q) * (2 - (1 - q)) := mul_pos (by linarith) (by linarith)
    rw [div_le_iff₀ hd] at h
    have e0 : (1 : ℝ) - (1 - q) = q := by ring
    rw [e0] at h
    have e1 : 1 / q - 1 - Real.log q = (1 - q - q * Real.log q) / q := by field_simp
    have e2 : Cstar * (1 / q - q) = (Cstar * ((1 - q) * (2 - (1 - q)))) / q := by
      field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right h h0.le

/-! ## 7. The upper bound -/

namespace Workload
variable {α β : ℝ} (W : Workload α β)

/-- **Sharpened graceful degradation of PSPJF**: the constant `1.5` of
Scully--Grosof--Mitzenmacher (Theorem 9.1(b)) can be replaced by `C* ≤ 1.17`. -/
theorem pspjf_le (hβ : 0 < β) (hαβ : β ≤ α) :
    W.meanPSPJF ≤ ENNReal.ofReal (Cstar * (α / β)) * W.meanSRPT := by
  have hα : 0 < α := hβ.trans_le hαβ
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hs : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hM1 := W.K_neg hf W.R_pos
  have hM2 := W.K_neg hs (W.est_pos hβ)
  have hLL : L (W.K Prod.snd) = L (W.K Prod.fst) := by
    rw [L_total hM1 (W.K_lt hf), L_total hM2 (W.K_lt hs), W.K_univ hf, W.K_univ hs]
  have hr1 : 1 ≤ ENNReal.ofReal (α / β) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div hβ).2 hαβ)
  have h1 : W.AZ Prod.snd + L (W.K Prod.snd)
      ≤ ENNReal.ofReal (α / β) * (A2 (W.K Prod.fst) + L (W.K Prod.fst)) := by
    refine (W.AZ_snd_le hβ hαβ).trans ?_
    refine (mul_le_mul_right (W.V_snd_le hβ hαβ) _).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hα.le, mul_one_div, W.V_fst, W.AZ_fst]
  have h2 : W.AZ Prod.snd + 2 * L (W.K Prod.snd)
      ≤ ENNReal.ofReal (α / β) * (A2 (W.K Prod.fst) + 2 * L (W.K Prod.fst)) := by
    calc W.AZ Prod.snd + 2 * L (W.K Prod.snd)
        = (W.AZ Prod.snd + L (W.K Prod.snd)) + 1 * L (W.K Prod.fst) := by
          rw [two_mul, ← add_assoc, one_mul, hLL]
      _ ≤ ENNReal.ofReal (α / β) * (A2 (W.K Prod.fst) + L (W.K Prod.fst))
          + ENNReal.ofReal (α / β) * L (W.K Prod.fst) :=
          add_le_add h1 (mul_le_mul_left hr1 _)
      _ = _ := by ring
  have hm : Measurable Real.log := Real.measurable_log
  have h3 : A2 (W.K Prod.fst) + 2 * L (W.K Prod.fst)
      ≤ ENNReal.ofReal Cstar *
        (A2 (W.K Prod.fst) + X (W.K Prod.fst) + 2 * Res (W.K Prod.fst)) := by
    rw [psjf_rep hM1 (W.K_lt hf), srpt_rep hM1 (W.K_lt hf),
      ← T_const_mul (by fun_prop) Cstar_pos.le]
    exact T_mono (W.K_lt hf) kernel_le
  have h4 : 2 * (ENNReal.ofReal W.lam * W.meanPSPJF)
      ≤ 2 * (ENNReal.ofReal W.lam * (ENNReal.ofReal (Cstar * (α / β)) * W.meanSRPT)) := by
    calc 2 * (ENNReal.ofReal W.lam * W.meanPSPJF)
        ≤ ENNReal.ofReal (α / β) * (ENNReal.ofReal Cstar *
            (2 * (ENNReal.ofReal W.lam * W.meanSRPT))) := by
          rw [W.pspjf_number, W.srpt_number]
          exact h2.trans (mul_le_mul_right h3 _)
      _ = _ := by
          rw [ENNReal.ofReal_mul Cstar_pos.le]; ring
  have h5 := (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h4
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.2 W.lam_pos).ne' ENNReal.ofReal_ne_top).1 h5

/-- The bound is never vacuous: the mean response time under SRPT is finite. -/
theorem meanSRPT_lt_top : W.meanSRPT < ⊤ := by
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hM := W.K_neg hf W.R_pos
  have hlt := W.K_lt hf
  set M := W.K Prod.fst with hMdef
  have hm : Measurable Real.log := Real.measurable_log
  have hL : L M < ⊤ := by rw [L_total hM hlt]; exact ENNReal.ofReal_lt_top
  have hX : X M ≤ L M := by
    rw [X_rep hM hlt, L_rep hM hlt]
    exact T_mono hlt fun q hq => by linarith [hq.2]
  have hR : Res M ≤ L M := by
    rw [Res_rep hM hlt, L_rep hM hlt]
    exact T_mono hlt fun q hq => by linarith [Real.log_le_sub_one_of_pos hq.1]
  have hA : A2 M < ⊤ := by
    have hb : A2 M ≤ ∫⁻ _, ENNReal.ofReal (1 / (1 - M.real univ) ^ 2) * M univ ∂M := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_pos hM] with x hx
      have h1 : ∫⁻ y in Iic x, ENNReal.ofReal y ∂M ≤ ENNReal.ofReal x * M univ := by
        calc ∫⁻ y in Iic x, ENNReal.ofReal y ∂M ≤ ∫⁻ _ in Iic x, ENNReal.ofReal x ∂M :=
              setLIntegral_mono' measurableSet_Iic fun y hy => ENNReal.ofReal_le_ofReal hy
          _ = ENNReal.ofReal x * M (Iic x) := by rw [setLIntegral_const]
          _ ≤ _ := mul_le_mul_right (measure_mono (subset_univ _)) _
      have h2 : ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2)
          ≤ ENNReal.ofReal (1 / (1 - M.real univ) ^ 2) := by
        refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le ?_ ?_)
        · have : 0 < 1 - M.real univ := by linarith
          positivity
        · have := cdfR_le (M := M) x
          have h0 : 0 < 1 - M.real univ := by linarith
          gcongr
      calc ENNReal.ofReal (1 / x) * (ENNReal.ofReal (1 / (1 - cdfR M x) ^ 2)
            * ∫⁻ y in Iic x, ENNReal.ofReal y ∂M)
          ≤ ENNReal.ofReal (1 / x) * (ENNReal.ofReal (1 / (1 - M.real univ) ^ 2)
            * (ENNReal.ofReal x * M univ)) := by gcongr
        _ = ENNReal.ofReal (1 / x) * ENNReal.ofReal x *
            (ENNReal.ofReal (1 / (1 - M.real univ) ^ 2) * M univ) := by ring
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hx.ne',
              ENNReal.ofReal_one, one_mul]
    refine hb.trans_lt ?_
    rw [lintegral_const]
    exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
      (measure_lt_top _ _)
  have h := W.srpt_number
  have hfin : 2 * (ENNReal.ofReal W.lam * W.meanSRPT) < ⊤ := by
    rw [h]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨hA, hX.trans_lt hL⟩, ?_⟩
    exact ENNReal.mul_lt_top (by norm_num) (hR.trans_lt hL)
  by_contra hc
  rw [not_lt_top_iff] at hc
  rw [hc, ENNReal.mul_top (ENNReal.ofReal_pos.2 W.lam_pos).ne', ENNReal.mul_top (by norm_num)]
    at hfin
  exact lt_irrefl _ hfin

/-! ## 8. Sharpness -/

section sharp
variable {e r : ℝ} (U : Workload (1 + e) (1 / (1 + e))) (he : 0 < e) (hr : r ∈ Ioo (0 : ℝ) 1)
  (hsupp : ∀ᵐ p ∂U.law, p.1 ∈ Icc 1 (1 + e) ∧ p.2 ∈ Icc 1 (1 + e)) (htot : U.R.real univ = r)
include he hr hsupp htot

lemma R_supp : ∀ᵐ p ∂U.R, p.1 ∈ Icc 1 (1 + e) ∧ p.2 ∈ Icc 1 (1 + e) :=
  (withDensity_absolutelyContinuous _ _) hsupp

lemma cdf_low {f : ℝ × ℝ → ℝ} (hf : Measurable f) [NullSingletonClass (U.K f)]
    (hfs : ∀ᵐ p ∂U.R, f p ∈ Icc 1 (1 + e)) {x : ℝ} (hx : x ≤ 1) : cdfR (U.K f) x = 0 := by
  have h1 : U.K f (Iio 1) = 0 := by
    unfold K
    rw [Measure.map_apply hf measurableSet_Iio]
    rw [ae_iff] at hfs
    refine measure_mono_null (fun p hp => ?_) hfs
    exact fun h => absurd h.1 (not_le.2 hp)
  have h2 : U.K f (Iic x) ≤ U.K f (Iio 1) := by
    rw [measure_congr (Iio_ae_eq_Iic (μ := U.K f) (a := 1))]
    exact measure_mono (Iic_subset_Iic.2 hx)
  unfold cdfR Measure.real
  rw [le_antisymm (h2.trans h1.le) bot_le]; rfl

lemma cdf_high {f : ℝ × ℝ → ℝ} (hf : Measurable f)
    (hfs : ∀ᵐ p ∂U.R, f p ∈ Icc 1 (1 + e)) {x : ℝ} (hx : 1 + e ≤ x) : cdfR (U.K f) x = r := by
  have h1 : U.K f (Iic x) = U.R univ := by
    unfold K
    rw [Measure.map_apply hf measurableSet_Iic]
    refine measure_congr ?_
    filter_upwards [hfs] with p hp
    exact ⟨fun _ => trivial, fun _ => (show f p ≤ x from hp.2.trans hx)⟩
  unfold cdfR Measure.real
  rw [h1]; exact htot

lemma srpt_upper : 2 * (ENNReal.ofReal U.lam * U.meanSRPT)
    ≤ ENNReal.ofReal ((1 + e) * (1 / (1 - r) - (1 - r))) := by
  have hf : Measurable (Prod.fst : ℝ × ℝ → ℝ) := measurable_fst
  have hfs : ∀ᵐ p ∂U.R, (Prod.fst p : ℝ) ∈ Icc 1 (1 + e) :=
    (U.R_supp he hr hsupp htot).mono fun p h => h.1
  have hM := U.K_neg hf U.R_pos
  have hlt := U.K_lt hf
  have hd : (0 : ℝ) < 1 - r := by linarith [hr.2]
  rw [U.srpt_number, srpt_rep hM hlt]
  have hq : ∀ t u, 1 - r ≤ (1 - cdfR (U.K Prod.fst) u) / (1 - cdfR (U.K Prod.fst) t) := by
    intro t u
    have h1 := one_sub_pos (M := U.K Prod.fst) hlt t
    have h2 := cdfR_nonneg (M := U.K Prod.fst) t
    have h3 : cdfR (U.K Prod.fst) u ≤ r := by
      rw [← htot, ← U.K_univ hf]; exact cdfR_le u
    rw [le_div_iff₀ h1]
    nlinarith
  set c := 1 / (1 - r) - (1 - r) with hc
  have hc0 : 0 ≤ c := by
    have : 1 ≤ 1 / (1 - r) := by rw [le_div_iff₀ hd]; linarith [hr.1]
    rw [hc]; linarith [hr.1]
  have hb : ∀ u ∈ Ioi (0 : ℝ), ENNReal.ofReal (1 / u ^ 2) *
      ∫⁻ t in Ioo 0 u, ENNReal.ofReal
        (1 / ((1 - cdfR (U.K Prod.fst) u) / (1 - cdfR (U.K Prod.fst) t))
          - (1 - cdfR (U.K Prod.fst) u) / (1 - cdfR (U.K Prod.fst) t))
      ≤ (Ioi (1 : ℝ)).indicator
        (fun u => ENNReal.ofReal (1 / u ^ 2) * ENNReal.ofReal ((1 + e) * c)) u := by
    intro u hu
    by_cases h1 : 1 < u
    · rw [indicator_of_mem (by exact h1)]
      refine mul_le_mul_right ?_ _
      calc ∫⁻ t in Ioo 0 u, ENNReal.ofReal
            (1 / ((1 - cdfR (U.K Prod.fst) u) / (1 - cdfR (U.K Prod.fst) t))
              - (1 - cdfR (U.K Prod.fst) u) / (1 - cdfR (U.K Prod.fst) t))
          ≤ ∫⁻ t in Ioo 0 u, (Ioo 0 (1 + e)).indicator (fun _ => ENNReal.ofReal c) t := by
            refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
            by_cases h2 : t < 1 + e
            · rw [indicator_of_mem (by exact ⟨ht.1, h2⟩)]
              refine ENNReal.ofReal_le_ofReal ?_
              have := one_div_le_one_div_of_le hd (hq t u)
              rw [hc]; linarith [hq t u]
            · have h3 : 1 + e ≤ t := not_lt.1 h2
              rw [U.cdf_high he hr hsupp htot hf hfs h3,
                U.cdf_high he hr hsupp htot hf hfs (h3.trans ht.2.le), div_self hd.ne']
              simp
        _ ≤ ∫⁻ t, (Ioo 0 (1 + e)).indicator (fun _ => ENNReal.ofReal c) t :=
            setLIntegral_le_lintegral _ _
        _ = ENNReal.ofReal ((1 + e) * c) := by
            rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo,
              sub_zero, ← ENNReal.ofReal_mul hc0, mul_comm]
    · have h1 : u ≤ 1 := not_lt.1 h1
      rw [indicator_of_notMem (by exact fun h => absurd h (not_lt.2 h1))]
      refine le_of_eq ?_
      rw [setLIntegral_congr_fun measurableSet_Ioo (g := fun _ => 0)]
      · simp
      · intro t ht
        simp only
        rw [U.cdf_low he hr hsupp htot hf hfs h1,
          U.cdf_low he hr hsupp htot hf hfs (ht.2.le.trans h1)]
        simp
  unfold T
  refine (setLIntegral_mono' measurableSet_Ioi hb).trans ?_
  rw [lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.2 (Ioi_subset_Ioi zero_le_one), lintegral_mul_const _ (by fun_prop),
    lintegral_inv_sq one_pos, div_one, ENNReal.ofReal_one, one_mul]

lemma pspjf_lower : ENNReal.ofReal ((1 / (1 + e)) ^ 3 * (1 / (1 - r) - 1 - Real.log (1 - r)))
    ≤ 2 * (ENNReal.ofReal U.lam * U.meanPSPJF) := by
  have hs : Measurable (Prod.snd : ℝ × ℝ → ℝ) := measurable_snd
  have hfs : ∀ᵐ p ∂U.R, (Prod.snd p : ℝ) ∈ Icc 1 (1 + e) :=
    (U.R_supp he hr hsupp htot).mono fun p h => h.2
  have he1 : 0 < 1 + e := by linarith
  have hM := U.K_neg hs (U.est_pos (by positivity))
  have hlt := U.K_lt hs
  have hd : (0 : ℝ) < 1 - r := by linarith [hr.2]
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 1 / (1 + e) := ⟨_, rfl⟩
  have hgoal : (1 / (1 + e)) ^ 3 * (1 / (1 - r) - 1 - Real.log (1 - r))
      = b ^ 3 * (1 / (1 - r) - 1 - Real.log (1 - r)) := by rw [hb]
  rw [hgoal]
  have hb0 : 0 < b := by rw [hb]; positivity
  have hb1 : b ≤ 1 := by rw [hb, div_le_one he1]; linarith
  set c := 1 / (1 - r) - 1 - Real.log (1 - r) with hc
  have hc0 : 0 ≤ c := by
    have h1 : 1 ≤ 1 / (1 - r) := by rw [le_div_iff₀ hd]; linarith [hr.1]
    have h2 := Real.log_nonpos hd.le (by linarith [hr.1])
    rw [hc]; linarith
  -- compare with the PSJF quantities of the estimate marginal
  have hmm : ∀ x, ENNReal.ofReal b * ∫⁻ y in Iic x, ENNReal.ofReal y ∂(U.K Prod.snd)
      ≤ U.mm Prod.snd x := by
    intro x
    unfold mm K
    rw [setLIntegral_map measurableSet_Iic (by fun_prop) hs, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [U.R_supp he hr hsupp htot] with p hp
    rw [← ENNReal.ofReal_mul hb0.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hb, one_div_mul_eq_div, div_le_iff₀ he1]
    nlinarith [hp.1.1, hp.2.2]
  have hmK : Measurable fun x => ∫⁻ y in Iic x, ENNReal.ofReal y ∂(U.K Prod.snd) := by
    have : Monotone fun x => ∫⁻ y in Iic x, ENNReal.ofReal y ∂(U.K Prod.snd) :=
      fun a b h => lintegral_mono_set (Iic_subset_Iic.2 h)
    exact this.measurable
  have hmc : Measurable fun x => ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) x) ^ 2) :=
    (measurable_const.div ((measurable_const.sub cdfR_measurable).pow_const 2)).ennreal_ofReal
  have hmi : Measurable fun x : ℝ => ENNReal.ofReal (1 / x) :=
    (measurable_const.div measurable_id).ennreal_ofReal
  have hint : Measurable fun x => ENNReal.ofReal (1 / x) *
      (ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) x) ^ 2) *
        ∫⁻ y in Iic x, ENNReal.ofReal y ∂(U.K Prod.snd)) := hmi.mul (hmc.mul hmK)
  have hA : ENNReal.ofReal (b ^ 2) * A2 (U.K Prod.snd) ≤ U.AZ Prod.snd := by
    have hA2 : A2 (U.K Prod.snd) = ∫⁻ p, ENNReal.ofReal (1 / p.2) *
        (ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) p.2) ^ 2) *
          ∫⁻ y in Iic p.2, ENNReal.ofReal y ∂(U.K Prod.snd)) ∂U.R :=
      lintegral_map (μ := U.R) hint hs
    have hintc : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (1 / p.2) *
        (ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) p.2) ^ 2) *
          ∫⁻ y in Iic p.2, ENNReal.ofReal y ∂(U.K Prod.snd)) := hint.comp hs
    rw [hA2, ← lintegral_const_mul _ hintc]
    unfold AZ
    refine lintegral_mono_ae ?_
    filter_upwards [U.R_supp he hr hsupp htot] with p hp
    have k1 : ENNReal.ofReal b * ENNReal.ofReal (1 / p.2) ≤ ENNReal.ofReal (1 / p.1) := by
      rw [← ENNReal.ofReal_mul hb0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < p.1 := by linarith [hp.1.1]
      have h2 : 0 < p.2 := by linarith [hp.2.1]
      rw [hb, one_div_mul_one_div, one_div_le_one_div (mul_pos he1 h2) h1]
      nlinarith [hp.1.2, hp.2.1]
    calc ENNReal.ofReal (b ^ 2) * (ENNReal.ofReal (1 / p.2) *
          (ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) p.2) ^ 2) *
            ∫⁻ y in Iic p.2, ENNReal.ofReal y ∂(U.K Prod.snd)))
        = (ENNReal.ofReal b * ENNReal.ofReal (1 / p.2)) *
          (ENNReal.ofReal (1 / (1 - cdfR (U.K Prod.snd) p.2) ^ 2) *
            (ENNReal.ofReal b * ∫⁻ y in Iic p.2, ENNReal.ofReal y ∂(U.K Prod.snd))) := by
          rw [sq, ENNReal.ofReal_mul hb0.le]; ring
      _ ≤ _ := mul_le_mul' k1 (mul_le_mul_right (hmm p.2) _)
  have hsum : ENNReal.ofReal (b ^ 2) * T (U.K Prod.snd) (fun q => 1 / q - 1 - Real.log q)
      ≤ 2 * (ENNReal.ofReal U.lam * U.meanPSPJF) := by
    rw [U.pspjf_number, ← psjf_rep hM hlt, mul_add]
    refine add_le_add hA ?_
    calc ENNReal.ofReal (b ^ 2) * (2 * L (U.K Prod.snd)) ≤ 1 * (2 * L (U.K Prod.snd)) := by
          refine mul_le_mul_left ?_ _
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (pow_le_one₀ hb0.le hb1)
      _ = _ := one_mul _
  refine le_trans ?_ hsum
  have hT : ENNReal.ofReal b * ENNReal.ofReal c
      ≤ T (U.K Prod.snd) (fun q => 1 / q - 1 - Real.log q) := by
    rw [hb, ← lintegral_inv_sq he1, ← lintegral_mul_const _ (by fun_prop)]
    unfold T
    refine le_trans ?_ (lintegral_mono_set (Ioi_subset_Ioi he1.le))
    refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
    have hu : 1 + e < u := hu
    refine mul_le_mul_right ?_ _
    calc ENNReal.ofReal c = ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal c := by
          rw [setLIntegral_const, Real.volume_Ioo]; simp
      _ = ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal
          (1 / ((1 - cdfR (U.K Prod.snd) u) / (1 - cdfR (U.K Prod.snd) t)) - 1
            - Real.log ((1 - cdfR (U.K Prod.snd) u) / (1 - cdfR (U.K Prod.snd) t))) := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
          rw [U.cdf_low he hr hsupp htot hs hfs ht.2.le,
            U.cdf_high he hr hsupp htot hs hfs hu.le, sub_zero, div_one]
      _ ≤ _ := lintegral_mono_set (Ioo_subset_Ioo_right (by linarith))
  calc ENNReal.ofReal (b ^ 3 * c) = ENNReal.ofReal (b ^ 2) * (ENNReal.ofReal b * ENNReal.ofReal c) := by
        rw [← ENNReal.ofReal_mul hb0.le, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ _ := mul_le_mul_right hT _

end sharp

end Workload

/-- The witness: sizes and estimates independent and uniform on `[1,1+e]`, total load `r`. -/
lemma exists_workload {e r : ℝ} (he : 0 < e) (hr : r ∈ Ioo (0 : ℝ) 1) :
    ∃ U : Workload (1 + e) (1 / (1 + e)),
      (∀ᵐ p ∂U.law, p.1 ∈ Icc 1 (1 + e) ∧ p.2 ∈ Icc 1 (1 + e)) ∧ U.R.real univ = r := by
  set B : Set (ℝ × ℝ) := Icc 1 (1 + e) ×ˢ Icc 1 (1 + e) with hB
  have hBm : MeasurableSet B := measurableSet_Icc.prod measurableSet_Icc
  have hvol : volume B = ENNReal.ofReal e * ENNReal.ofReal e := by
    rw [hB, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    simp
  have hv0 : volume B ≠ 0 := by
    rw [hvol]; exact mul_ne_zero (ENNReal.ofReal_pos.2 he).ne' (ENNReal.ofReal_pos.2 he).ne'
  have hvT : volume B ≠ ⊤ := by
    rw [hvol]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  set law : Measure (ℝ × ℝ) := (volume B)⁻¹ • volume.restrict B with hlaw
  have hprob : IsProbabilityMeasure law := by
    constructor
    rw [hlaw, smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
      smul_eq_mul, ENNReal.inv_mul_cancel hv0 hvT]
  have hac : law ≪ volume :=
    Measure.smul_absolutelyContinuous.trans Measure.restrict_le_self.absolutelyContinuous
  have hsupp : ∀ᵐ p ∂law, p.1 ∈ Icc 1 (1 + e) ∧ p.2 ∈ Icc 1 (1 + e) := by
    refine Measure.smul_absolutelyContinuous ?_
    filter_upwards [ae_restrict_mem hBm] with p hp
    exact hp
  set m := ∫⁻ p, ENNReal.ofReal p.1 ∂law with hm
  have hm1 : 1 ≤ m := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂law := by simp
      _ ≤ m := lintegral_mono_ae (by
        filter_upwards [hsupp] with p hp
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp.1.1)
  have hm2 : m ≤ ENNReal.ofReal (1 + e) := by
    calc m ≤ ∫⁻ _, ENNReal.ofReal (1 + e) ∂law := lintegral_mono_ae (by
            filter_upwards [hsupp] with p hp
            exact ENNReal.ofReal_le_ofReal hp.1.2)
      _ = _ := by simp
  have hmT : m ≠ ⊤ := (hm2.trans_lt ENNReal.ofReal_lt_top).ne
  have hm0 : 0 < m.toReal := ENNReal.toReal_pos (lt_of_lt_of_le one_pos hm1).ne' hmT
  have hload : ENNReal.ofReal (r / m.toReal) * m = ENNReal.ofReal r := by
    calc ENNReal.ofReal (r / m.toReal) * m
        = ENNReal.ofReal (r / m.toReal) * ENNReal.ofReal m.toReal := by
          rw [ENNReal.ofReal_toReal hmT]
      _ = ENNReal.ofReal r := by
          rw [← ENNReal.ofReal_mul (div_nonneg hr.1.le hm0.le), div_mul_cancel₀ _ hm0.ne']
  have he1 : 0 < 1 + e := by linarith
  refine ⟨⟨r / m.toReal, law, hprob, hac, div_pos hr.1 hm0, ?_, ?_, ?_⟩, hsupp, ?_⟩
  · filter_upwards [hsupp] with p hp
    linarith [hp.1.1]
  · filter_upwards [hsupp] with p hp
    constructor
    · rw [one_div_mul_eq_div, div_le_iff₀ he1]
      nlinarith [hp.1.2, hp.2.1]
    · nlinarith [hp.1.1, hp.2.2]
  · rw [← hm, hload, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hr.2
  · unfold Measure.real Workload.R
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_const_mul _ (by fun_prop)]
    change (ENNReal.ofReal (r / m.toReal) * m).toReal = r
    rw [hload, ENNReal.toReal_ofReal hr.1.le]

/-- `C` is a valid graceful-degradation constant for PSPJF. -/
def IsGracefulConstant (C : ℝ) : Prop :=
  ∀ α β : ℝ, 0 < β → β ≤ α → ∀ W : Workload α β,
    W.meanPSPJF ≤ ENNReal.ofReal (C * (α / β)) * W.meanSRPT

theorem sharp {C : ℝ} (hC : IsGracefulConstant C) : Cstar ≤ C := by
  refine csSup_le ⟨_, ⟨1 / 2, by norm_num, rfl⟩⟩ ?_
  rintro _ ⟨r, hr, rfl⟩
  have hd : (0 : ℝ) < 1 - r := by linarith [hr.2]
  set P := 1 / (1 - r) - 1 - Real.log (1 - r) with hP
  set Q := 1 / (1 - r) - (1 - r) with hQ
  have h1r : 1 < 1 / (1 - r) := by rw [lt_div_iff₀ hd]; linarith [hr.1]
  have hP0 : 0 < P := by
    have h2 := Real.log_nonpos hd.le (by linarith [hr.1])
    rw [hP]; linarith
  have hQ0 : 0 < Q := by rw [hQ]; linarith [hr.1]
  have key : ∀ e : ℝ, 0 < e → P ≤ C * (1 + e) ^ 6 * Q := by
    intro e he
    have he1 : 0 < 1 + e := by linarith
    obtain ⟨U, hsupp, htot⟩ := exists_workload he hr
    have h1 := U.pspjf_lower he hr hsupp htot
    have h2 := U.srpt_upper he hr hsupp htot
    have h3 := hC (1 + e) (1 / (1 + e)) (by positivity) (by
      rw [div_le_iff₀ he1]; nlinarith) U
    have hab : (1 + e) / (1 / (1 + e)) = (1 + e) ^ 2 := by field_simp
    rw [hab] at h3
    have h4 : ENNReal.ofReal ((1 / (1 + e)) ^ 3 * P)
        ≤ ENNReal.ofReal (C * (1 + e) ^ 2 * ((1 + e) * Q)) := by
      calc ENNReal.ofReal ((1 / (1 + e)) ^ 3 * P)
          ≤ 2 * (ENNReal.ofReal U.lam * U.meanPSPJF) := h1
        _ ≤ 2 * (ENNReal.ofReal U.lam * (ENNReal.ofReal (C * (1 + e) ^ 2) * U.meanSRPT)) := by
            gcongr
        _ = ENNReal.ofReal (C * (1 + e) ^ 2) * (2 * (ENNReal.ofReal U.lam * U.meanSRPT)) := by
            ring
        _ ≤ ENNReal.ofReal (C * (1 + e) ^ 2) * ENNReal.ofReal ((1 + e) * Q) := by gcongr
        _ = _ := by rw [← ENNReal.ofReal_mul' (by positivity)]
    have hl : 0 < (1 / (1 + e)) ^ 3 * P := by positivity
    have h5 : (1 / (1 + e)) ^ 3 * P ≤ C * (1 + e) ^ 2 * ((1 + e) * Q) := by
      rcases ENNReal.ofReal_le_ofReal_iff'.1 h4 with h | h
      · exact h
      · linarith
    have h6 := mul_le_mul_of_nonneg_left h5 (pow_pos he1 3).le
    have e1 : (1 + e) ^ 3 * ((1 / (1 + e)) ^ 3 * P) = P := by field_simp
    rw [e1] at h6
    calc P ≤ _ := h6
      _ = C * (1 + e) ^ 6 * Q := by ring
  have hlim : Tendsto (fun e : ℝ => C * (1 + e) ^ 6 * Q) (𝓝[>] 0) (𝓝 (C * (1 + 0) ^ 6 * Q)) := by
    have : Continuous fun e : ℝ => C * (1 + e) ^ 6 * Q := by fun_prop
    exact (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h7 : P ≤ C * (1 + 0) ^ 6 * Q :=
    ge_of_tendsto hlim (by
      filter_upwards [self_mem_nhdsWithin] with e he
      exact key e he)
  have h8 : P ≤ C * Q := by simpa using h7
  have hk : kappa r = P / Q := by
    unfold kappa
    rw [hP, hQ]
    have h2r : (2 - r) ≠ 0 := by linarith [hr.2]
    have hd' := hd.ne'
    have hr' := hr.1.ne'
    have e1 : 1 / (1 - r) - 1 - Real.log (1 - r) = (r - (1 - r) * Real.log (1 - r)) / (1 - r) := by
      field_simp; ring
    have e2 : 1 / (1 - r) - (1 - r) = (r * (2 - r)) / (1 - r) := by field_simp; ring
    rw [e1, e2, div_div_div_cancel_right₀ hd']
  rw [hk, div_le_iff₀ hQ0]
  exact h8

/-- **Main theorem.** The best possible graceful-degradation constant of PSPJF over all M/G/1
queues with bounded size estimates is exactly `C* = sup_{0<ρ<1} κ(ρ)`, and
`1.1699 < C* ≤ 1.17`.  In particular the constant `1.5` of Scully--Grosof--Mitzenmacher,
Theorem 9.1(b), is not tight and is replaced here by the sharp value. -/
theorem main : IsLeast {C : ℝ | IsGracefulConstant C} Cstar ∧ 1.1699 < Cstar ∧ Cstar ≤ 1.17 :=
  ⟨⟨fun _ _ hβ hαβ W => W.pspjf_le hβ hαβ, fun _ hC => sharp hC⟩, Cstar_bounds⟩

end
end PSPJF

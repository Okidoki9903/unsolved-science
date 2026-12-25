import Mathlib

/-!
# BS-compact operators: definition trap and failure of domination at the first power (FORM-21930)

The source (Hajji, doi:10.1007/s13370-025-01300-1) answers positively an open problem of the paper that introduced
almost BS-compact operators (doi:10.1007/s00009-021-01890-7). The abstract of the latter defines: `T` is
BS-compact if it "sends Banach-Saks subsets of X onto norm compact sets of Y".

* `literal_iff_zero`: with "norm compact" read literally, only `T = 0` is BS-compact, so every domination statement
  is vacuous. The meaningful definition asks for relatively compact images (`BSCompact`).
* `domination_fails`: with the meaningful definition, on a Banach lattice `E` (the product of a real `L²` space and
  `ℓ^∞`) there are `0 ≤ R ≤ T` with `T` of rank one, hence BS-compact, and `R` not BS-compact, while `R ∘ R = 0`. So
  for BS-compact operators the first-power and the second-power questions have different answers.

The construction (cosines in `L²`, a rank one majorant) is a variant of the standard Aliprantis-Burkinshaw example and
is not claimed as new. Nothing is proved here about the class of almost BS-compact operators, whose definition
is not in the freely accessible text.
-/

open Set Filter MeasureTheory Topology
open scoped BoundedContinuousFunction InnerProductSpace ENNReal

namespace BSDomination

section Defs

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Cesàro means. -/
noncomputable def cesaro (x : ℕ → X) (N : ℕ) : X := (N : ℝ)⁻¹ • ∑ i ∈ Finset.range N, x i

/-- A bounded set in which every sequence has a Cesàro convergent subsequence. -/
def IsBanachSaks (A : Set X) : Prop :=
  Bornology.IsBounded A ∧ ∀ x : ℕ → X, (∀ k, x k ∈ A) →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ l, Tendsto (cesaro (x ∘ φ)) atTop (𝓝 l)

/-- Literal reading: images of Banach-Saks sets are norm compact. -/
def BSCompactLiteral (T : X →L[ℝ] Y) : Prop := ∀ A, IsBanachSaks A → IsCompact (T '' A)

/-- Usual reading: images of Banach-Saks sets are relatively norm compact. -/
def BSCompact (T : X →L[ℝ] Y) : Prop := ∀ A, IsBanachSaks A → IsCompact (closure (T '' A))

lemma isBanachSaks_of_subset_compact {A K : Set X} (hK : IsCompact K) (hAK : A ⊆ K) : IsBanachSaks A := by
  refine ⟨hK.isBounded.subset hAK, fun x hx => ?_⟩
  obtain ⟨l, _, φ, hφ, hl⟩ := hK.tendsto_subseq (fun k => hAK (hx k))
  exact ⟨φ, hφ, l, hl.cesaro_smul⟩

/-- **Definition trap.** Read literally, the only BS-compact operator is zero. -/
theorem literal_iff_zero (T : X →L[ℝ] Y) : BSCompactLiteral T ↔ T = 0 := by
  constructor
  · intro h
    ext x
    have hA : IsBanachSaks ((fun t : ℝ => t • x) '' Ioo 0 1) := by
      refine isBanachSaks_of_subset_compact (K := (fun t : ℝ => t • x) '' Icc 0 1) ?_ (image_mono Ioo_subset_Icc_self)
      exact isCompact_Icc.image (by fun_prop)
    have hcl := (h _ hA).isClosed
    have hmem : (0 : Y) ∈ T '' ((fun t : ℝ => t • x) '' Ioo 0 1) := by
      have hseq : Tendsto (fun k : ℕ => T ((1 / ((k : ℝ) + 2)) • x)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ => (1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
          have h2 : Tendsto (fun k : ℕ => (k : ℝ) + 2) atTop atTop :=
            tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
          simp_rw [one_div]
          exact h2.inv_tendsto_atTop
        have h3 := (h1.smul_const x)
        rw [zero_smul] at h3
        have h4 := (T.continuous.tendsto 0).comp h3
        rw [map_zero] at h4
        exact h4
      refine hcl.mem_of_tendsto hseq (Eventually.of_forall fun k => ⟨_, ⟨1 / ((k : ℝ) + 2), ⟨by positivity, ?_⟩, rfl⟩, rfl⟩)
      rw [div_lt_one (by positivity)]
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
    obtain ⟨_, ⟨t, ht, rfl⟩, h0⟩ := hmem
    have h0' : t • T x = 0 := by rw [← map_smul]; exact h0
    rcases smul_eq_zero.mp h0' with h | h
    · exact absurd h ht.1.ne'
    · simpa using h
  · rintro rfl A _
    rcases A.eq_empty_or_nonempty with rfl | hne
    · simp
    · have : (⇑(0 : X →L[ℝ] Y)) '' A = {0} := by
        ext y; constructor
        · rintro ⟨_, _, rfl⟩; simp
        · rintro rfl; obtain ⟨a, ha⟩ := hne; exact ⟨a, ha, by simp⟩
      rw [this]; exact isCompact_singleton

/-- Operators with values in a line are BS-compact. -/
lemma bsCompact_of_line (T : X →L[ℝ] Y) (v : Y) (hT : ∀ x, ∃ t : ℝ, T x = t • v) : BSCompact T := by
  intro A hA
  by_cases hv : v = 0
  · refine (isCompact_singleton (x := (0 : Y))).closure_of_subset ?_
    rintro _ ⟨a, _, rfl⟩
    obtain ⟨t, ht⟩ := hT a
    rw [ht, hv, smul_zero]; rfl
  · obtain ⟨C, hC⟩ := hA.1.exists_norm_le
    have hK : IsCompact ((fun t : ℝ => t • v) '' Icc (-(‖T‖ * C / ‖v‖)) (‖T‖ * C / ‖v‖)) :=
      isCompact_Icc.image (by fun_prop)
    refine hK.closure_of_subset ?_
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, ht⟩ := hT a
    refine ⟨t, abs_le.mp ?_, ht.symm⟩
    rw [le_div_iff₀ (norm_pos_iff.mpr hv), ← Real.norm_eq_abs, ← norm_smul, ← ht]
    exact (T.le_opNorm a).trans (mul_le_mul_of_nonneg_left (hC a ha) (norm_nonneg _))

end Defs

/-! ## An orthogonal sequence is a Banach-Saks set -/

section Orthogonal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

lemma norm_cesaro_sq {c : ℕ → H} {s : ℝ} (hn : ∀ i, ⟪c i, c i⟫_ℝ = s) (ho : ∀ i j, i ≠ j → ⟪c i, c j⟫_ℝ = 0)
    (N : ℕ) : ‖cesaro c N‖ ^ 2 = s * (N : ℝ)⁻¹ := by
  have h : ⟪∑ i ∈ Finset.range N, c i, ∑ i ∈ Finset.range N, c i⟫_ℝ = N * s := by
    rw [sum_inner]
    have : ∀ i ∈ Finset.range N, ⟪c i, ∑ j ∈ Finset.range N, c j⟫_ℝ = s := by
      intro i hi
      rw [inner_sum, Finset.sum_eq_single_of_mem i hi (fun j _ hj => ho i j hj.symm), hn]
    rw [Finset.sum_congr rfl this]; simp
  unfold cesaro
  rw [norm_smul, mul_pow, ← real_inner_self_eq_norm_sq (∑ i ∈ Finset.range N, c i), h, Real.norm_eq_abs, sq_abs]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have : (N : ℝ) ≠ 0 := by positivity
    field_simp

lemma orthogonal_isBanachSaks {c : ℕ → H} {s : ℝ} (hn : ∀ i, ⟪c i, c i⟫_ℝ = s)
    (ho : ∀ i j, i ≠ j → ⟪c i, c j⟫_ℝ = 0) : IsBanachSaks (range c) := by
  constructor
  · rw [isBounded_iff_forall_norm_le]
    refine ⟨Real.sqrt s, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [norm_eq_sqrt_real_inner, hn]
  · intro x hx
    choose f hf using hx
    obtain ⟨g, hg⟩ := exists_increasing_or_nonincreasing_subseq (· = ·) f
    refine ⟨g, g.strictMono, ?_⟩
    rcases hg with hg | hg
    · refine ⟨c (f (g 0)), ?_⟩
      have : (x ∘ g) = fun _ => c (f (g 0)) := by
        funext k
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · exact (hf _).symm
        · rw [Function.comp_apply, ← hf, ← hg 0 k hk]
      rw [this]
      exact tendsto_const_nhds.cesaro_smul
    · refine ⟨0, ?_⟩
      have hfun : (x ∘ g) = fun k => c (f (g k)) := funext fun k => (hf _).symm
      rw [hfun]
      have hsq : ∀ N, ‖cesaro (fun k => c (f (g k))) N‖ ^ 2 = s * (N : ℝ)⁻¹ :=
        norm_cesaro_sq (fun i => hn _) fun i j hij => ho _ _ (by
          rcases lt_or_gt_of_ne hij with h | h
          · exact hg i j h
          · exact fun e => hg j i h e.symm)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hlim : Tendsto (fun N : ℕ => Real.sqrt (s * (N : ℝ)⁻¹)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ => s * (N : ℝ)⁻¹) atTop (𝓝 (s * 0)) :=
          tendsto_inv_atTop_nhds_zero_nat.const_mul s
        rw [mul_zero] at h1
        have := (Real.continuous_sqrt.tendsto 0).comp h1
        rwa [Real.sqrt_zero] at this
      refine hlim.congr fun N => ?_
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

end Orthogonal

/-! ## The spaces -/

/-- Lebesgue measure on `(0, 2π]`. -/
noncomputable def mu : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))

instance : IsFiniteMeasure mu := by unfold mu; infer_instance

/-- The Hilbert lattice `L²(0, 2π)`. -/
noncomputable abbrev E := Lp ℝ 2 mu

/-- `ℓ^∞`. -/
abbrev F := ℕ →ᵇ ℝ

lemma memLp_of {u : ℝ → ℝ} (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) : MemLp u 2 mu :=
  MemLp.of_bound hu.aestronglyMeasurable 1 (ae_of_all _ hb)

/-- The class of a bounded continuous function. -/
noncomputable def cls (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) : E := (memLp_of hu hb).toLp u

lemma inner_cls (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) (f : E) :
    ⟪cls u hu hb, f⟫_ℝ = ∫ t, f t * u t ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of hu hb).coeFn_toLp] with t ht
  change ⟪(cls u hu hb : ℝ → ℝ) t, f t⟫_ℝ = _
  unfold cls
  rw [ht]
  simp

lemma inner_cls_cls (u v : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) (hv : Continuous v)
    (hb' : ∀ t, ‖v t‖ ≤ 1) : ⟪cls u hu hb, cls v hv hb'⟫_ℝ = ∫ t in (0)..(2 * Real.pi), v t * u t := by
  rw [inner_cls, intervalIntegral.integral_of_le (by positivity)]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_of hv hb').coeFn_toLp] with t ht
  unfold cls
  rw [ht]

/-- `cos((n+1)t)`. -/
noncomputable def cosf (n : ℕ) (t : ℝ) : ℝ := Real.cos (((n : ℝ) + 1) * t)

/-- The weight `(1 + cos((n+1)t))/2`, with values in `[0,1]`. -/
noncomputable def wt (n : ℕ) (t : ℝ) : ℝ := (1 + cosf n t) / 2

lemma cosf_cont (n : ℕ) : Continuous (cosf n) := by unfold cosf; fun_prop

lemma cosf_bd (n : ℕ) (t : ℝ) : ‖cosf n t‖ ≤ 1 := Real.abs_cos_le_one _

lemma wt_cont (n : ℕ) : Continuous (wt n) := by unfold wt; have := cosf_cont n; fun_prop

lemma wt_nonneg (n : ℕ) (t : ℝ) : 0 ≤ wt n t := by
  unfold wt cosf; linarith [Real.neg_one_le_cos (((n : ℝ) + 1) * t)]

lemma wt_le_one (n : ℕ) (t : ℝ) : wt n t ≤ 1 := by
  unfold wt cosf; linarith [Real.cos_le_one (((n : ℝ) + 1) * t)]

lemma wt_bd (n : ℕ) (t : ℝ) : ‖wt n t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (wt_nonneg n t)]; exact wt_le_one n t

lemma integral_cos_int (m : ℤ) (hm : m ≠ 0) : ∫ t in (0)..(2 * Real.pi), Real.cos ((m : ℝ) * t) = 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) hm', integral_cos]
  have : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (m * 2)
    push_cast at this
    rw [← this]; ring_nf
  rw [this]; simp

lemma integral_cosf (n : ℕ) : ∫ t in (0)..(2 * Real.pi), cosf n t = 0 := by
  have := integral_cos_int ((n : ℤ) + 1) (by omega)
  push_cast at this
  exact this

lemma integral_cosf_mul (m n : ℕ) : ∫ t in (0)..(2 * Real.pi), cosf m t * cosf n t
    = if m = n then Real.pi else 0 := by
  have hexp : ∀ t, cosf m t * cosf n t
      = (Real.cos ((((m : ℤ) - n : ℤ) : ℝ) * t) + Real.cos ((((m : ℤ) + n + 2 : ℤ) : ℝ) * t)) / 2 := by
    intro t
    unfold cosf
    push_cast
    rw [show ((m : ℝ) - n) * t = ((m : ℝ) + 1) * t - ((n : ℝ) + 1) * t by ring,
      show ((m : ℝ) + n + 2) * t = ((m : ℝ) + 1) * t + ((n : ℝ) + 1) * t by ring, Real.cos_sub, Real.cos_add]
    ring
  have hplus := integral_cos_int ((m : ℤ) + n + 2) (by omega)
  simp_rw [hexp]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _), hplus]
  split_ifs with h
  · subst h; simp
  · rw [integral_cos_int ((m : ℤ) - n) (by omega)]; simp

/-- `cos((n+1)·)` in `L²`. -/
noncomputable def c (n : ℕ) : E := cls (cosf n) (cosf_cont n) (cosf_bd n)

lemma c_self (n : ℕ) : ⟪c n, c n⟫_ℝ = Real.pi := by
  unfold c; rw [inner_cls_cls, integral_cosf_mul, ite_eq_left rfl]

lemma c_orth (m n : ℕ) (h : m ≠ n) : ⟪c m, c n⟫_ℝ = 0 := by
  unfold c; rw [inner_cls_cls, integral_cosf_mul, ite_eq_right h.symm]

/-- The set of cosines is Banach-Saks. -/
theorem cosines_isBanachSaks : IsBanachSaks (range c) := orthogonal_isBanachSaks c_self c_orth

/-! ## The operators `L² → ℓ^∞` -/

lemma cls_norm (u : ℝ → ℝ) (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) : ‖cls u hu hb‖ ≤ Real.sqrt (2 * Real.pi) := by
  rw [norm_eq_sqrt_real_inner, inner_cls_cls]
  apply Real.sqrt_le_sqrt
  have : ∫ t in (0)..(2 * Real.pi), u t * u t ≤ ∫ _t in (0)..(2 * Real.pi), (1 : ℝ) := by
    apply intervalIntegral.integral_mono_on (by positivity)
      (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    have := hb t
    rw [Real.norm_eq_abs] at this
    have h2 := abs_le.mp this
    nlinarith
  simpa using this

lemma op_bound {w : ℕ → E} {K : ℝ} (hw : ∀ n, ‖w n‖ ≤ K) (f : E) (n : ℕ) : ‖⟪w n, f⟫_ℝ‖ ≤ K * ‖f‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _))

/-- Operator `f ↦ (⟪w n, f⟫)_n` with uniformly bounded weights. -/
noncomputable def op (w : ℕ → E) (K : ℝ) (hw : ∀ n, ‖w n‖ ≤ K) : E →L[ℝ] F :=
  LinearMap.mkContinuous
    { toFun := fun f => BoundedContinuousFunction.ofNormedAddCommGroup (fun n => ⟪w n, f⟫_ℝ)
        continuous_of_discreteTopology (K * ‖f‖) (op_bound hw f)
      map_add' := fun f g => by ext n; simp [inner_add_right]
      map_smul' := fun r f => by ext n; simp [inner_smul_right] }
    K (fun f => BoundedContinuousFunction.norm_ofNormedAddCommGroup_le continuous_of_discreteTopology
      (mul_nonneg ((norm_nonneg _).trans (hw 0)) (norm_nonneg _)) (op_bound hw f))

lemma op_apply (w : ℕ → E) (K : ℝ) (hw : ∀ n, ‖w n‖ ≤ K) (f : E) (n : ℕ) : op w K hw f n = ⟪w n, f⟫_ℝ := rfl

/-- `R₀ f = (∫ f (1 + cos((n+1)t))/2)_n`. -/
noncomputable def R₀ : E →L[ℝ] F :=
  op (fun n => cls (wt n) (wt_cont n) (wt_bd n)) _ (fun n => cls_norm _ _ _)

/-- `T₀ f = (∫ f)_n`, of rank one. -/
noncomputable def T₀ : E →L[ℝ] F :=
  op (fun _ => cls (fun _ => 1) continuous_const (by simp)) _ fun _ => cls_norm _ _ _

lemma integrable_mul (f : E) {u : ℝ → ℝ} (hu : Continuous u) (hb : ∀ t, ‖u t‖ ≤ 1) :
    Integrable (fun t => f t * u t) mu :=
  ((Lp.memLp f).integrable (by norm_num)).mul_bdd (c := 1) hu.aestronglyMeasurable (ae_of_all _ hb)

lemma R₀_nonneg (f : E) (hf : 0 ≤ f) : 0 ≤ R₀ f := by
  intro n
  change (0 : ℝ) ≤ R₀ f n
  unfold R₀
  rw [op_apply, inner_cls]
  refine integral_nonneg_of_ae ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf] with t ht
  exact mul_nonneg ht (wt_nonneg n t)

lemma R₀_le_T₀ (f : E) (hf : 0 ≤ f) : R₀ f ≤ T₀ f := by
  intro n
  change R₀ f n ≤ T₀ f n
  unfold R₀ T₀
  rw [op_apply, op_apply, inner_cls, inner_cls]
  refine integral_mono_ae (integrable_mul f (wt_cont n) (wt_bd n)) (integrable_mul f continuous_const (by simp)) ?_
  filter_upwards [(Lp.coeFn_nonneg f).mpr hf] with t ht
  exact mul_le_mul_of_nonneg_left (wt_le_one n t) ht

lemma T₀_line (f : E) : ∃ t : ℝ, T₀ f = t • (BoundedContinuousFunction.const ℕ (1 : ℝ)) := by
  refine ⟨⟪cls (fun _ => 1) continuous_const (by simp), f⟫_ℝ, ?_⟩
  apply BoundedContinuousFunction.ext; intro n
  unfold T₀
  rw [op_apply]
  simp

lemma R₀_c (m n : ℕ) : R₀ (c m) n = if m = n then Real.pi / 2 else 0 := by
  unfold R₀ c
  rw [op_apply, inner_cls_cls]
  have : ∀ t, cosf m t * wt n t = cosf m t / 2 + (cosf m t * cosf n t) / 2 := by
    intro t; unfold wt; ring
  simp_rw [this]
  have hm := cosf_cont m
  have hn := cosf_cont n
  have i1 : IntervalIntegrable (fun t => cosf m t / 2) volume 0 (2 * Real.pi) :=
    (hm.div_const 2).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => cosf m t * cosf n t / 2) volume 0 (2 * Real.pi) :=
    ((hm.mul hn).div_const 2).intervalIntegrable _ _
  rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_div, intervalIntegral.integral_div,
    integral_cosf, integral_cosf_mul]
  split_ifs <;> simp

lemma R₀_separated (m n : ℕ) (h : m ≠ n) : Real.pi / 2 ≤ dist (R₀ (c m)) (R₀ (c n)) := by
  refine le_trans ?_ (BoundedContinuousFunction.dist_coe_le_dist m)
  rw [R₀_c, R₀_c, ite_eq_left rfl, ite_eq_right h.symm, Real.dist_eq, sub_zero]
  exact le_abs_self _

lemma no_compact {Y : Type*} [PseudoMetricSpace Y] {y : ℕ → Y} {d : ℝ} (hd : 0 < d)
    (hy : ∀ m n, m ≠ n → d ≤ dist (y m) (y n)) {K : Set Y} (hK : IsCompact K) (hmem : ∀ n, y n ∈ K) : False := by
  obtain ⟨l, _, φ, hφ, hl⟩ := hK.tendsto_subseq hmem
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hl.cauchySeq d hd
  exact absurd (hN N le_rfl (N + 1) (Nat.le_succ N)) (not_lt.mpr (hy _ _ (hφ (Nat.lt_succ_self N)).ne))

/-! ## The endomorphisms of the Banach lattice `E × F` -/

/-- Off-diagonal extension of an operator `E → F` to `E × F`. -/
noncomputable def ext (S : E →L[ℝ] F) : (E × F) →L[ℝ] (E × F) :=
  (ContinuousLinearMap.inr ℝ E F).comp (S.comp (ContinuousLinearMap.fst ℝ E F))

lemma ext_apply (S : E →L[ℝ] F) (z : E × F) : ext S z = (0, S z.1) := rfl

/-- **Domination fails at the first power for BS-compact operators**: on the Banach lattice `E × F`, `0 ≤ R ≤ T`,
`T` has rank at most one and is BS-compact, `R` is not BS-compact, and `R ∘ R = 0`. -/
theorem domination_fails : ∃ R T : (E × F) →L[ℝ] (E × F),
    (∀ z, 0 ≤ z → 0 ≤ R z ∧ R z ≤ T z) ∧ (∃ v, ∀ z, ∃ t : ℝ, T z = t • v) ∧
    BSCompact T ∧ ¬ BSCompact R ∧ R.comp R = 0 ∧ BSCompact (R.comp R) := by
  have hline : ∀ z : E × F, ∃ t : ℝ, ext T₀ z = t • ((0 : E), BoundedContinuousFunction.const ℕ (1 : ℝ)) := by
    intro z
    obtain ⟨t, ht⟩ := T₀_line z.1
    exact ⟨t, by rw [ext_apply, ht, Prod.smul_mk, smul_zero]⟩
  have hsq : (ext R₀).comp (ext R₀) = 0 := by
    refine ContinuousLinearMap.ext fun z => ?_
    rw [ContinuousLinearMap.comp_apply, ext_apply, ext_apply]
    simp
  refine ⟨ext R₀, ext T₀, fun z hz => ⟨?_, ?_⟩, ⟨_, hline⟩, bsCompact_of_line _ _ hline, ?_, hsq, ?_⟩
  · exact ⟨le_refl (0 : E), R₀_nonneg z.1 hz.1⟩
  · exact ⟨le_refl (0 : E), R₀_le_T₀ z.1 hz.1⟩
  · intro hR
    have hA : IsBanachSaks ((fun f : E => (f, (0 : F))) '' range c) := by
      obtain ⟨hb, hs⟩ := cosines_isBanachSaks
      constructor
      · rw [isBounded_iff_forall_norm_le] at hb ⊢
        obtain ⟨C, hC⟩ := hb
        refine ⟨C, ?_⟩
        rintro _ ⟨f, hf, rfl⟩
        rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]
        exact hC f hf
      · intro x hx
        choose f hf hfx using hx
        obtain ⟨φ, hφ, l, hl⟩ := hs f hf
        refine ⟨φ, hφ, (l, 0), ?_⟩
        have : cesaro (x ∘ φ) = fun N => (cesaro (f ∘ φ) N, (0 : F)) := by
          funext N
          have hx' : (x ∘ φ) = fun k => ContinuousLinearMap.inl ℝ E F ((f ∘ φ) k) := funext fun k => (hfx _).symm
          unfold cesaro
          rw [hx', ← map_sum, ← map_smul]
          rfl
        rw [this]
        exact hl.prodMk_nhds tendsto_const_nhds
    have hK := hR _ hA
    refine no_compact (y := fun n => ext R₀ (c n, 0)) (d := Real.pi / 2) (by positivity) ?_ hK
      (fun n => subset_closure ⟨_, ⟨c n, ⟨n, rfl⟩, rfl⟩, rfl⟩)
    intro m n hmn
    refine (R₀_separated m n hmn).trans ?_
    rw [ext_apply, ext_apply, Prod.dist_eq]
    exact le_max_right _ _
  · rw [hsq]
    exact bsCompact_of_line _ 0 fun z => ⟨0, by simp⟩

end BSDomination

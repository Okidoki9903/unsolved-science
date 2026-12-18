import Mathlib

/-!
# Recognizing constant functions: Ignat's Open Question 2 has a positive answer

Source: R. Ignat, *On an open problem about how to recognize constant functions*, Houston J. Math. 31
(2005), 285-304 (catalog id FORM-20279). Let `W` be the class of continuous `ω : [0,∞) → [0,∞)` with
`ω(0) = 0` and `ω(t) > 0` for `t > 0`, and let `Ω ⊆ ℝᴺ` be a domain. Consider

  (2)   `∬_{Ω×Ω} ω(|f(x)-f(y)| / |x-y|) dx dy / |x-y|ᴺ < ∞`.

> Open question 2. Let `ω ∈ W` be such that `∫_1^∞ ω(t)/t² dt = +∞`. Suppose `f` is continuous (or
> even `C^{0,α}_loc` for some `0 < α < 1`) and satisfies (2). Is `f` constant?

**Yes** (`ignat_open_question_two`). In fact continuity can be replaced by `f ∈ L¹_loc(Ω)`
(`constant_of_locallyIntegrable`), which also settles the `L^∞` and `L¹` cases that Gobbino and Picenni
(Commun. Contemp. Math., 2022, arXiv:2004.00608) list as open. The sole summability assumption cannot be
dropped entirely: their counterexample is a measurable function outside every `L^α`, `α > 0`.

Outline. In dimension one let `λ` be the distribution of the difference quotients of `f` under
`dx dy / |x-y|`. If `f` is not a.e. constant, then for all large `μ` the function `g(x) = μx - f(x)` maps
a set `A` into an interval that is shorter than `μ|A|` by a fixed amount `d` (`slope_density`).
Cauchy-Schwarz for the level sets of `g` gives many pairs with `|g(x)-g(y)| < ε` (`pairs_lower`), more
than the nearly diagonal pairs can account for, so there are many pairs with slope very close to `μ` at
*every* small scale `ε` (`key_eps`). Averaging over the scale with weight `dε/ε³` (`key_log`) shows that
the density of `λ` at `μ` is at least `d/(8μ²)`. Hence `∫ ω dλ = ∞` (`oneD`). No differentiability of `f`
is used. The case of `ℝᴺ` reduces to lines (`J_total`, `local_const`, `global_const`).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace IgnatConstant

/-! ### Elementary one-dimensional integrals -/

lemma lint_tent (ε k : ℝ) (hε : 0 < ε) (hk : 0 < k) (x : ℝ) :
    ∫⁻ y, ENNReal.ofReal (ε - k * |x - y|) ≤ ENNReal.ofReal (ε ^ 2 / k) := by
  have h1 : ∫⁻ y, ENNReal.ofReal (ε - k * |x - y|) = ∫⁻ y, ENNReal.ofReal (ε - k * |y|) := by
    rw [← lintegral_sub_left_eq_self (fun y => ENNReal.ofReal (ε - k * |y|)) x]
  rw [h1]
  set r := ε / k with hr
  have hr0 : 0 < r := by positivity
  have hkr : k * r = ε := by rw [hr]; field_simp
  have h2 : ∀ y : ℝ, ENNReal.ofReal (ε - k * |y|)
      = (Icc (-r) r).indicator (fun y => ENNReal.ofReal (ε - k * |y|)) y := by
    intro y
    by_cases hy : y ∈ Icc (-r) r
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy, ENNReal.ofReal_eq_zero]
      have : r < |y| := by
        rw [lt_abs]
        simp only [mem_Icc, not_and_or, not_le] at hy
        rcases hy with hy | hy
        · right; linarith
        · left; exact hy
      nlinarith
  rw [lintegral_congr h2, lintegral_indicator measurableSet_Icc]
  rw [← ofReal_integral_eq_lintegral_ofReal (Continuous.integrableOn_Icc (by fun_prop))]
  · apply ENNReal.ofReal_le_ofReal
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => ε - k * |y|) volume a b := fun a b =>
      (by fun_prop : Continuous fun y : ℝ => ε - k * |y|).intervalIntegrable a b
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-r) 0) (hi 0 r)]
    have e1 : ∫ y in (-r)..0, (ε - k * |y|) = ∫ y in (-r)..0, (ε + k * y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le (by linarith)] at hy
      simp only [abs_of_nonpos hy.2]; ring
    have e2 : ∫ y in (0:ℝ)..r, (ε - k * |y|) = ∫ y in (0:ℝ)..r, (ε - k * y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hr0.le] at hy
      simp only [abs_of_nonneg hy.1]
    have hc : ∀ a b : ℝ, IntervalIntegrable (fun _ : ℝ => ε) volume a b := fun a b =>
      continuous_const.intervalIntegrable a b
    have hl : ∀ a b : ℝ, IntervalIntegrable (fun y : ℝ => k * y) volume a b := fun a b =>
      (continuous_const.mul continuous_id).intervalIntegrable a b
    rw [e1, e2, intervalIntegral.integral_add (hc _ _) (hl _ _),
      intervalIntegral.integral_sub (hc _ _) (hl _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const,
      intervalIntegral.integral_const, integral_id]
    simp only [smul_eq_mul]
    have : ε ^ 2 / k = ε * r := by rw [hr]; ring
    rw [this]
    nlinarith
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    have : |y| ≤ r := abs_le.2 hy
    simp only [Pi.zero_apply]
    nlinarith

lemma lint_inv_sq (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (1 / t ^ 2) = ENNReal.ofReal (1 / a - 1 / b) := by
  have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Icc a b) := by
    intro t ht
    have : t ≠ 0 := (ha.trans_le ht.1).ne'
    exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 this)).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · congr 1
    rw [← intervalIntegral.integral_of_le hab]
    have hd : ∀ t ∈ uIcc a b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / t ^ 2) t := by
      intro t ht
      rw [uIcc_of_le hab] at ht
      have h0 : t ≠ 0 := (ha.trans_le ht.1).ne'
      have : HasDerivAt (fun t : ℝ => -(t⁻¹)) _ t := (hasDerivAt_inv h0).neg
      simpa [one_div] using this
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le hab])]
    ring
  · exact ae_of_all _ fun t => by positivity

lemma lint_inv (a b : ℝ) (ha : 0 < a) (hab : a ≤ b) (c : ℝ) (hc : 0 ≤ c) :
    ∫⁻ t in Ioc a b, ENNReal.ofReal (c / t) = ENNReal.ofReal (c * Real.log (b / a)) := by
  have hcont : ContinuousOn (fun t : ℝ => c / t) (Icc a b) := by
    intro t ht
    have : t ≠ 0 := (ha.trans_le ht.1).ne'
    exact (continuousAt_const.div continuousAt_id this).continuousWithinAt
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
  · congr 1
    rw [← intervalIntegral.integral_of_le hab]
    simp_rw [div_eq_mul_inv c]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha (ha.trans_le hab)]
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have : 0 < t := ha.trans ht.1
    simp only [Pi.zero_apply]; positivity

/-! ### The tangent form of Cauchy-Schwarz for level sets -/

/-- Pairs of points of `A` on which `g` differs by less than `ε`, with a tent weight. -/
noncomputable def pairs (A : Set ℝ) (g : ℝ → ℝ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in A, ∫⁻ y in A, ENNReal.ofReal (ε - |g x - g y|)

lemma two_mul_le (a b : ℝ≥0∞) (hb : b ≠ ∞) : 2 * b * a ≤ a ^ 2 + b ^ 2 := by
  by_cases ha : a = ∞
  · subst ha; simp
  · lift a to ℝ≥0 using ha
    lift b to ℝ≥0 using hb
    norm_cast
    have := two_mul_le_add_sq (a : ℝ) b
    rw [← NNReal.coe_le_coe]
    push_cast
    linarith

lemma pairs_lower (A : Set ℝ) (hA : MeasurableSet A) (g : ℝ → ℝ) (hg : Measurable g)
    (p q : ℝ) (hgJ : ∀ x ∈ A, g x ∈ Icc p q) (ε s : ℝ) (hs : 0 ≤ s) :
    ENNReal.ofReal (2 * s * ε) * volume A
      ≤ pairs A g ε + ENNReal.ofReal (s ^ 2 * (q - p + ε)) := by
  set h : ℝ → ℝ≥0∞ := fun t => ∫⁻ x in A, (Ioc (g x - ε) (g x)).indicator 1 t with hh
  have hjoint : Measurable fun z : ℝ × ℝ => (Ioc (g z.1 - ε) (g z.1)).indicator (1 : ℝ → ℝ≥0∞) z.2 := by
    have hset : MeasurableSet {z : ℝ × ℝ | g z.1 - ε < z.2 ∧ z.2 ≤ g z.1} :=
      (measurableSet_lt ((hg.comp measurable_fst).sub_const ε) measurable_snd).inter
        (measurableSet_le measurable_snd (hg.comp measurable_fst))
    have := (measurable_one (α := ℝ≥0∞) (β := ℝ × ℝ)).indicator hset
    exact this
  have hjoint' : Measurable fun z : ℝ × ℝ => (Ioc (g z.2 - ε) (g z.2)).indicator (1 : ℝ → ℝ≥0∞) z.1 :=
    hjoint.comp measurable_swap
  have hhm : Measurable h := hjoint'.lintegral_prod_right'
  -- total mass
  have h1 : ∫⁻ t in Icc (p - ε) q, h t = ENNReal.ofReal ε * volume A := by
    rw [hh, lintegral_lintegral_swap hjoint'.aemeasurable]
    have : ∀ x ∈ A, ∫⁻ t in Icc (p - ε) q, (Ioc (g x - ε) (g x)).indicator (1 : ℝ → ℝ≥0∞) t
        = ENNReal.ofReal ε := by
      intro x hx
      rw [lintegral_indicator_one measurableSet_Ioc, Measure.restrict_apply measurableSet_Ioc]
      rw [inter_eq_left.2, Real.volume_Ioc]
      · congr 1; ring
      · intro t ht
        have := hgJ x hx
        exact ⟨by linarith [ht.1, this.1], ht.2.trans this.2⟩
    rw [setLIntegral_congr_fun hA this, setLIntegral_const]
  -- second moment
  have h2 : ∫⁻ t, h t ^ 2 = pairs A g ε := by
    have e1 : ∀ t, h t ^ 2 = ∫⁻ x in A, ∫⁻ y in A, (Ioc (g x - ε) (g x)).indicator 1 t *
        (Ioc (g y - ε) (g y)).indicator 1 t := by
      intro t
      have hm : Measurable fun x => (Ioc (g x - ε) (g x)).indicator (1 : ℝ → ℝ≥0∞) t :=
        hjoint.comp (by fun_prop : Measurable fun x : ℝ => (x, t))
      simp_rw [lintegral_const_mul _ hm]
      rw [lintegral_mul_const _ hm, sq]
    have hm3 : Measurable fun z : ℝ × (ℝ × ℝ) => (Ioc (g z.2.1 - ε) (g z.2.1)).indicator (1 : ℝ → ℝ≥0∞) z.1 *
        (Ioc (g z.2.2 - ε) (g z.2.2)).indicator 1 z.1 :=
      (hjoint.comp (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => (z.2.1, z.1))).mul
        (hjoint.comp (by fun_prop : Measurable fun z : ℝ × (ℝ × ℝ) => (z.2.2, z.1)))
    have e2 : ∀ t, h t ^ 2 = ∫⁻ z, (Ioc (g z.1 - ε) (g z.1)).indicator (1 : ℝ → ℝ≥0∞) t *
        (Ioc (g z.2 - ε) (g z.2)).indicator 1 t ∂((volume.restrict A).prod (volume.restrict A)) := by
      intro t
      rw [e1, lintegral_prod]
      exact (hm3.comp (by fun_prop : Measurable fun z : ℝ × ℝ => (t, z))).aemeasurable
    simp_rw [e2]
    rw [lintegral_lintegral_swap hm3.aemeasurable]
    have e3 : ∀ z : ℝ × ℝ, ∫⁻ t, (Ioc (g z.1 - ε) (g z.1)).indicator (1 : ℝ → ℝ≥0∞) t *
        (Ioc (g z.2 - ε) (g z.2)).indicator 1 t = ENNReal.ofReal (ε - |g z.1 - g z.2|) := by
      intro z
      have : ∀ t, (Ioc (g z.1 - ε) (g z.1)).indicator (1 : ℝ → ℝ≥0∞) t *
          (Ioc (g z.2 - ε) (g z.2)).indicator 1 t
          = (Ioc (max (g z.1 - ε) (g z.2 - ε)) (min (g z.1) (g z.2))).indicator 1 t := by
        intro t
        rw [← Ioc_inter_Ioc, inter_indicator_one]
        rfl
      rw [lintegral_congr this, lintegral_indicator_one measurableSet_Ioc, Real.volume_Ioc]
      congr 1
      rw [max_sub_sub_right]
      have := max_sub_min_eq_abs (g z.1) (g z.2)
      rw [abs_sub_comm] at this
      linarith
    simp_rw [e3]
    unfold pairs
    rw [lintegral_prod]
    fun_prop
  have hvol : volume (Icc (p - ε) q) = ENNReal.ofReal (q - p + ε) := by
    rw [Real.volume_Icc]; congr 1; ring
  calc ENNReal.ofReal (2 * s * ε) * volume A
      = 2 * ENNReal.ofReal s * ∫⁻ t in Icc (p - ε) q, h t := by
        rw [h1, ← mul_assoc, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = ∫⁻ t in Icc (p - ε) q, 2 * ENNReal.ofReal s * h t := by
        rw [lintegral_const_mul _ hhm]
    _ ≤ ∫⁻ t in Icc (p - ε) q, (h t ^ 2 + ENNReal.ofReal s ^ 2) :=
        lintegral_mono fun t => two_mul_le _ _ ENNReal.ofReal_ne_top
    _ = (∫⁻ t in Icc (p - ε) q, h t ^ 2) + ENNReal.ofReal s ^ 2 * volume (Icc (p - ε) q) := by
        rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ (∫⁻ t, h t ^ 2) + ENNReal.ofReal s ^ 2 * volume (Icc (p - ε) q) := by
        gcongr
        exact Measure.restrict_le_self
    _ = _ := by
        rw [h2, hvol, ← ENNReal.ofReal_pow hs, ← ENNReal.ofReal_mul (by positivity)]

/-! ### Difference quotients and the measure of pairs with a given slope -/

/-- Lebesgue measure on the pairs of points of `(0, 1)`. -/
noncomputable def P : Measure (ℝ × ℝ) :=
  (volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioo (0 : ℝ) 1))

/-- The difference quotient of `f`. -/
noncomputable def dq (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := (f z.2 - f z.1) / (z.2 - z.1)

/-- The measure `dx dy / |x - y|` on pairs of points of `(0, 1)`. -/
noncomputable def Φ : Measure (ℝ × ℝ) := P.withDensity fun z => ENNReal.ofReal (1 / |z.2 - z.1|)

/-- The distribution of the difference quotients of `f` with respect to `dx dy / |x - y|`. -/
noncomputable def lam (f : ℝ → ℝ) : Measure ℝ := Φ.map (dq f)

instance : SFinite P := by unfold P; infer_instance
instance : SFinite Φ := by unfold Φ; infer_instance
instance (f : ℝ → ℝ) : SFinite (lam f) := by unfold lam; infer_instance

lemma measurable_dq {f : ℝ → ℝ} (hf : Measurable f) : Measurable (dq f) :=
  ((hf.comp measurable_snd).sub (hf.comp measurable_fst)).div (measurable_snd.sub measurable_fst)

lemma measurable_w : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / |z.2 - z.1|) := by fun_prop

lemma lint_Φ (F : ℝ × ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ z, F z ∂Φ = ∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) * F z ∂P := by
  unfold Φ
  rw [lintegral_withDensity_eq_lintegral_mul _ measurable_w hF]
  rfl

lemma ae_P : ∀ᵐ z ∂P, z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2 ∈ Ioo (0 : ℝ) 1 := by
  have : P = (volume.prod volume).restrict (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := by
    unfold P; rw [Measure.prod_restrict]
  rw [this]
  filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with z hz
  exact hz

/-- `g x = μ x - f x` satisfies `|g x - g y| = |dq f - μ| |x - y|`. -/
lemma abs_g (f : ℝ → ℝ) (μ : ℝ) (z : ℝ × ℝ) (hz : z.1 ≠ z.2) :
    |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)| = |dq f z - μ| * |z.2 - z.1| := by
  have h : z.2 - z.1 ≠ 0 := sub_ne_zero.2 hz.symm
  rw [← abs_mul]
  congr 1
  unfold dq
  field_simp
  ring

/-- Pairs whose difference quotient is within `δ` of `μ`. -/
def Q (f : ℝ → ℝ) (μ δ : ℝ) : Set (ℝ × ℝ) := {z | z.1 ≠ z.2 ∧ |dq f z - μ| ≤ δ}

lemma measurableSet_Q {f : ℝ → ℝ} (hf : Measurable f) (μ δ : ℝ) : MeasurableSet (Q f μ δ) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | z.1 ≠ z.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have h2 : MeasurableSet {z : ℝ × ℝ | |dq f z - μ| ≤ δ} :=
    measurableSet_le ((measurable_dq hf).sub_const μ).abs measurable_const
  exact h1.inter h2

/-- Short pairs whose difference quotient lies in `[η, 2μ]`. -/
def Tset (f : ℝ → ℝ) (η μ r : ℝ) : Set (ℝ × ℝ) :=
  {z | dq f z ∈ Icc η (2 * μ) ∧ |z.2 - z.1| < r}

lemma measurableSet_Tset {f : ℝ → ℝ} (hf : Measurable f) (η μ r : ℝ) :
    MeasurableSet (Tset f η μ r) := by
  have h1 : MeasurableSet {z : ℝ × ℝ | dq f z ∈ Icc η (2 * μ)} := measurable_dq hf measurableSet_Icc
  have h2 : MeasurableSet {z : ℝ × ℝ | |z.2 - z.1| < r} :=
    measurableSet_lt (measurable_snd.sub measurable_fst).abs measurable_const
  exact h1.inter h2

/-- Pointwise splitting of the pairs into nearly vertical, short, and slope-`μ` pairs. -/
lemma pointwise_split (f : ℝ → ℝ) (μ η δ ε : ℝ) (hη : 0 < η) (hδ : 0 < δ) (hε : 0 < ε) (z : ℝ × ℝ) :
    ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)
      ≤ ENNReal.ofReal (ε - (μ - η) * |z.1 - z.2|)
        + (ENNReal.ofReal (ε ^ 2 / δ) * (Tset f η μ (ε / δ)).indicator
            (fun z => ENNReal.ofReal (1 / |z.2 - z.1|)) z
        + (Q f μ δ).indicator
            (fun z => ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)) z) := by
  by_cases hz : z.1 = z.2
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [hz]; simp
  have hρ : 0 < |z.2 - z.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hz))
  rw [abs_g f μ z hz]
  have hsymm : |z.1 - z.2| = |z.2 - z.1| := abs_sub_comm _ _
  by_cases h1 : μ - η ≤ |dq f z - μ|
  · refine le_add_right (ENNReal.ofReal_le_ofReal ?_)
    rw [hsymm]
    have := mul_le_mul_of_nonneg_right h1 hρ.le
    linarith
  push Not at h1
  by_cases h2 : |dq f z - μ| ≤ δ
  · refine le_add_left (le_add_left ?_)
    have hQ : z ∈ Q f μ δ := ⟨hz, h2⟩
    rw [indicator_of_mem hQ, abs_g f μ z hz]
  push Not at h2
  by_cases h3 : |dq f z - μ| * |z.2 - z.1| < ε
  · refine le_add_left (le_add_right ?_)
    have hlt : |z.2 - z.1| < ε / δ := by
      rw [lt_div_iff₀ hδ]
      nlinarith
    have habs := abs_lt.1 h1
    have hT : z ∈ Tset f η μ (ε / δ) := ⟨⟨by linarith [habs.1], by linarith [habs.2]⟩, hlt⟩
    rw [indicator_of_mem hT, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : ε ≤ ε ^ 2 / δ * (1 / |z.2 - z.1|) := by
      rw [mul_one_div, le_div_iff₀ hρ, le_div_iff₀ hδ]
      rw [lt_div_iff₀ hδ] at hlt
      nlinarith
    have hnn : 0 ≤ |dq f z - μ| * |z.2 - z.1| := by positivity
    linarith
  · push Not at h3
    rw [ENNReal.ofReal_eq_zero.2 (by linarith)]
    exact zero_le

/-- **Key estimate**: many pairs have a slope very close to `μ`, at every small scale `ε`. -/
lemma key_eps (f : ℝ → ℝ) (hf : Measurable f) (A : Set ℝ) (hA : MeasurableSet A)
    (hAI : A ⊆ Ioo 0 1) (μ d δ p q : ℝ) (hpq : p ≤ q) (hd : 0 < d) (hdμ : d ≤ μ) (hδ : 0 < δ)
    (hg : ∀ x ∈ A, μ * x - f x ∈ Icc p q)
    (hbig : q - p + 3 * d / 4 ≤ μ * (volume A).toReal)
    (hfin : Φ (dq f ⁻¹' Icc (d / 8) (2 * μ)) ≠ ∞) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ENNReal.ofReal (d / (4 * μ ^ 2) * ε ^ 2)
      ≤ ∫⁻ z in Q f μ δ, ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|) ∂P := by
  have hμ : 0 < μ := hd.trans_le hdμ
  set η := d / 8 with hη
  have hη0 : 0 < η := by positivity
  -- short pairs have small mass
  have hlim : Tendsto (fun n : ℕ => Φ (Tset f η μ (1 / ((n : ℝ) + 1)))) atTop (𝓝 0) := by
    have hempty : ⋂ n : ℕ, Tset f η μ (1 / ((n : ℝ) + 1)) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      rw [mem_iInter] at hz
      have h0 := (hz 0).1.1
      have hne : z.1 ≠ z.2 := by
        intro h
        have : dq f z = 0 := by unfold dq; rw [h]; simp
        rw [this] at h0; linarith
      have hρ : 0 < |z.2 - z.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hne))
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hρ
      exact absurd (hz n).2 (not_lt.2 hn.le)
    have h := tendsto_measure_iInter_atTop (μ := Φ) (s := fun n : ℕ => Tset f η μ (1 / ((n : ℝ) + 1)))
      (fun n => (measurableSet_Tset hf η μ _).nullMeasurableSet) (by
        intro m n hmn z hz
        refine ⟨hz.1, hz.2.trans_le ?_⟩
        apply one_div_le_one_div_of_le (by positivity)
        have : (m : ℝ) ≤ n := by exact_mod_cast hmn
        linarith)
      ⟨0, ne_top_of_le_ne_top hfin (measure_mono fun z hz => hz.1)⟩
    rwa [hempty, measure_empty] at h
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (δ * d / (8 * μ ^ 2)) :=
    ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  refine ⟨min (d / 8) (δ / ((n : ℝ) + 1)), by positivity, fun ε hε hεle => ?_⟩
  have hε1 : ε ≤ d / 8 := hεle.trans (min_le_left _ _)
  have hε2 : ε / δ ≤ 1 / ((n : ℝ) + 1) := by
    have := hεle.trans (min_le_right _ _)
    rw [div_le_iff₀ hδ]
    calc ε ≤ δ / ((n : ℝ) + 1) := this
      _ = 1 / ((n : ℝ) + 1) * δ := by ring
  set g : ℝ → ℝ := fun x => μ * x - f x with hgdef
  have hgm : Measurable g := (measurable_const.mul measurable_id).sub hf
  have hk : 0 < μ - η := by rw [hη]; linarith
  set NQ := ∫⁻ z in Q f μ δ, ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|) ∂P with hNQ
  have hvA : volume A ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono hAI)
    simp
  -- upper bound for the pair integral
  have hFm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|) :=
    (measurable_const.sub ((hgm.comp measurable_fst).sub (hgm.comp measurable_snd)).abs).ennreal_ofReal
  have hAP : (volume.restrict A).prod (volume.restrict A) ≤ P := by
    unfold P
    exact Measure.prod_mono (Measure.restrict_mono hAI le_rfl) (Measure.restrict_mono hAI le_rfl)
  have hN : pairs A g ε ≤ ENNReal.ofReal (ε ^ 2 / (μ - η)) * volume A
      + (ENNReal.ofReal (ε ^ 2 / δ) * Φ (Tset f η μ (ε / δ)) + NQ) := by
    unfold pairs
    rw [← lintegral_prod (fun z : ℝ × ℝ => ENNReal.ofReal (ε - |g z.1 - g z.2|)) hFm.aemeasurable]
    have hm1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ε - (μ - η) * |z.1 - z.2|) := by fun_prop
    have hm2 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ε ^ 2 / δ) *
        (Tset f η μ (ε / δ)).indicator (fun z => ENNReal.ofReal (1 / |z.2 - z.1|)) z :=
      (measurable_w.indicator (measurableSet_Tset hf _ _ _)).const_mul _
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal (ε - (μ - η) * |z.1 - z.2|)
        + (ENNReal.ofReal (ε ^ 2 / δ) * (Tset f η μ (ε / δ)).indicator
            (fun z => ENNReal.ofReal (1 / |z.2 - z.1|)) z
        + (Q f μ δ).indicator
            (fun z => ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)) z))
            ∂((volume.restrict A).prod (volume.restrict A)) :=
          lintegral_mono fun z => pointwise_split f μ η δ ε hη0 hδ hε z
      _ = (∫⁻ z, ENNReal.ofReal (ε - (μ - η) * |z.1 - z.2|) ∂((volume.restrict A).prod (volume.restrict A)))
          + ((∫⁻ z, ENNReal.ofReal (ε ^ 2 / δ) * (Tset f η μ (ε / δ)).indicator
            (fun z => ENNReal.ofReal (1 / |z.2 - z.1|)) z ∂((volume.restrict A).prod (volume.restrict A)))
          + ∫⁻ z, (Q f μ δ).indicator
            (fun z => ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)) z
            ∂((volume.restrict A).prod (volume.restrict A))) := by
          rw [lintegral_add_left hm1, lintegral_add_left hm2]
      _ ≤ _ := by
          refine add_le_add ?_ (add_le_add ?_ ?_)
          · rw [lintegral_prod _ hm1.aemeasurable]
            calc _ ≤ ∫⁻ _ in A, ENNReal.ofReal (ε ^ 2 / (μ - η)) := by
                  refine lintegral_mono fun x => ?_
                  refine (lintegral_mono' Measure.restrict_le_self le_rfl).trans ?_
                  exact lint_tent ε (μ - η) hε hk x
              _ = _ := by rw [setLIntegral_const]
          · refine (lintegral_mono' hAP le_rfl).trans ?_
            rw [lintegral_const_mul _ (measurable_w.indicator (measurableSet_Tset hf _ _ _)),
              lintegral_indicator (measurableSet_Tset hf _ _ _)]
            unfold Φ
            rw [withDensity_apply _ (measurableSet_Tset hf _ _ _)]
          · refine (lintegral_mono' hAP le_rfl).trans ?_
            rw [lintegral_indicator (measurableSet_Q hf _ _)]
  have hT : Φ (Tset f η μ (ε / δ)) ≤ ENNReal.ofReal (δ * d / (8 * μ ^ 2)) :=
    (measure_mono (show Tset f η μ (ε / δ) ⊆ Tset f η μ (1 / ((n : ℝ) + 1)) from
      fun z hz => ⟨hz.1, lt_of_lt_of_le hz.2 hε2⟩)).trans hn.le
  have hlow := pairs_lower A hA g hgm p q hg ε (ε / μ) (by positivity)
  by_contra hcon
  push Not at hcon
  have hNQtop : NQ ≠ ∞ := ne_top_of_lt hcon
  set a := (volume A).toReal with ha
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hva : volume A = ENNReal.ofReal a := (ENNReal.ofReal_toReal hvA).symm
  have ha1 : a ≤ 1 := by
    have h1 : volume A ≤ 1 := (measure_mono hAI).trans (by simp)
    rw [ha]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  set nq := NQ.toReal with hnq
  have hnq0 : 0 ≤ nq := ENNReal.toReal_nonneg
  have hNQe : NQ = ENNReal.ofReal nq := (ENNReal.ofReal_toReal hNQtop).symm
  have hnqlt : nq < d / (4 * μ ^ 2) * ε ^ 2 := by
    rw [hNQe] at hcon
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hcon
  have hcombined : ENNReal.ofReal (2 * (ε / μ) * ε * a)
      ≤ ENNReal.ofReal (ε ^ 2 / (μ - η) * a + (ε ^ 2 / δ * (δ * d / (8 * μ ^ 2)) + nq)
        + max 0 ((ε / μ) ^ 2 * (q - p + ε))) := by
    rw [ENNReal.ofReal_add (by positivity) (le_max_left _ _), ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) hnq0, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (p := ε ^ 2 / (μ - η)) (by positivity), ENNReal.ofReal_mul (p := ε ^ 2 / δ) (by positivity),
      ← hva, ← hNQe]
    refine hlow.trans (add_le_add (hN.trans ?_) (ENNReal.ofReal_le_ofReal (le_max_right _ _)))
    gcongr
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at hcombined
  -- real arithmetic
  have hqp : (ε / μ) ^ 2 * (q - p + ε) ≤ (ε / μ) ^ 2 * (μ * a - 5 * d / 8) := by
    gcongr; linarith
  have hmax : max 0 ((ε / μ) ^ 2 * (q - p + ε)) ≤ max 0 ((ε / μ) ^ 2 * (μ * a - 5 * d / 8)) :=
    max_le_max le_rfl hqp
  have hsgn : 0 ≤ μ * a - 5 * d / 8 := by linarith
  rw [max_eq_right (by positivity : (0:ℝ) ≤ (ε / μ) ^ 2 * (μ * a - 5 * d / 8))] at hmax
  have e1 : ε ^ 2 / δ * (δ * d / (8 * μ ^ 2)) = ε ^ 2 * d / (8 * μ ^ 2) := by field_simp
  have e2 : 1 / (μ - η) ≤ 1 / μ + 2 * η / μ ^ 2 := by
    rw [div_add_div _ _ hμ.ne' (by positivity), div_le_div_iff₀ hk (by positivity)]
    have : 2 * η ≤ μ := by rw [hη]; linarith
    nlinarith [mul_pos hμ hη0, mul_pos hμ hμ, mul_nonneg (mul_pos hμ hη0).le (sub_nonneg.2 this)]
  have e3 : ε ^ 2 / (μ - η) * a ≤ ε ^ 2 * a / μ + ε ^ 2 * (d / (4 * μ ^ 2)) := by
    have h1 : ε ^ 2 / (μ - η) * a = ε ^ 2 * a * (1 / (μ - η)) := by ring
    have h2 : ε ^ 2 * a * (1 / (μ - η)) ≤ ε ^ 2 * a * (1 / μ + 2 * η / μ ^ 2) := by gcongr
    have h3 : ε ^ 2 * a * (2 * η / μ ^ 2) ≤ ε ^ 2 * 1 * (2 * η / μ ^ 2) := by gcongr
    have h4 : ε ^ 2 * 1 * (2 * η / μ ^ 2) = ε ^ 2 * (d / (4 * μ ^ 2)) := by rw [hη]; field_simp; ring
    have h5 : ε ^ 2 * a * (1 / μ + 2 * η / μ ^ 2) = ε ^ 2 * a / μ + ε ^ 2 * a * (2 * η / μ ^ 2) := by ring
    linarith
  have e4 : (ε / μ) ^ 2 * (μ * a - 5 * d / 8) = ε ^ 2 * a / μ - ε ^ 2 * (5 * d / (8 * μ ^ 2)) := by
    field_simp
  have e5 : 2 * (ε / μ) * ε * a = 2 * (ε ^ 2 * a / μ) := by ring
  have e6 : ε ^ 2 * d / (8 * μ ^ 2) + ε ^ 2 * (d / (4 * μ ^ 2)) + d / (4 * μ ^ 2) * ε ^ 2
      = ε ^ 2 * (5 * d / (8 * μ ^ 2)) := by field_simp; ring
  linarith

/-! ### Logarithmic averaging over the scale -/

lemma inner_log (ε₁ ε₀ ρ τ : ℝ) (h1 : 0 < ε₁) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 ≤ τ) :
    ∫⁻ ε in Ioc ε₁ ε₀, ENNReal.ofReal (1 / ε ^ 3) * ENNReal.ofReal (ε - τ * ρ)
      ≤ ENNReal.ofReal (1 / ρ) * ENNReal.ofReal (1 / max τ ε₁) := by
  set m := max ε₁ (τ * ρ) with hm
  have hm0 : 0 < m := lt_of_lt_of_le h1 (le_max_left _ _)
  have hb : ∀ ε ∈ Ioc ε₁ ε₀, ENNReal.ofReal (1 / ε ^ 3) * ENNReal.ofReal (ε - τ * ρ)
      ≤ (Ioc m ε₀).indicator (fun ε => ENNReal.ofReal (1 / ε ^ 2)) ε := by
    intro ε hε
    have hε0 : 0 < ε := h1.trans hε.1
    by_cases h : ε ∈ Ioc m ε₀
    · rw [indicator_of_mem h, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have : 1 / ε ^ 3 * (ε - τ * ρ) ≤ 1 / ε ^ 3 * ε := by
        gcongr
        have : 0 ≤ τ * ρ := by positivity
        linarith
      refine this.trans (le_of_eq ?_)
      field_simp
    · rw [indicator_of_notMem h]
      have hle : ε ≤ τ * ρ := by
        by_contra hcon
        push Not at hcon
        exact h ⟨max_lt hε.1 hcon, hε.2⟩
      rw [ENNReal.ofReal_eq_zero.2 (by linarith : ε - τ * ρ ≤ 0), mul_zero]
  have hmax : 1 / m ≤ 1 / ρ * (1 / max τ ε₁) := by
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le
    · exact mul_pos hρ (lt_of_lt_of_le h1 (le_max_right _ _))
    · rw [mul_max_of_nonneg _ _ hρ.le]
      apply max_le
      · rw [mul_comm]; exact le_max_right _ _
      · refine le_trans ?_ (le_max_left _ _)
        nlinarith
  calc _ ≤ ∫⁻ ε in Ioc ε₁ ε₀, (Ioc m ε₀).indicator (fun ε => ENNReal.ofReal (1 / ε ^ 2)) ε :=
        setLIntegral_mono' measurableSet_Ioc hb
    _ ≤ ∫⁻ ε, (Ioc m ε₀).indicator (fun ε => ENNReal.ofReal (1 / ε ^ 2)) ε :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ ε in Ioc m ε₀, ENNReal.ofReal (1 / ε ^ 2) := lintegral_indicator measurableSet_Ioc _
    _ ≤ ENNReal.ofReal (1 / m) := by
        rcases le_or_gt m ε₀ with h | h
        · rw [lint_inv_sq m ε₀ hm0 h]
          apply ENNReal.ofReal_le_ofReal
          have : 0 ≤ 1 / ε₀ := by have := hm0.trans_le h; positivity
          linarith
        · rw [Ioc_eq_empty (by simpa using h.le)]; simp
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal hmax

lemma layer (μ δ ε₁ q : ℝ) (h1 : 0 < ε₁) (hδ : ε₁ ≤ δ) (hq : |q - μ| ≤ δ) :
    ENNReal.ofReal (1 / max |q - μ| ε₁)
      ≤ ENNReal.ofReal (1 / δ) + ∫⁻ t in Ioc ε₁ δ, ENNReal.ofReal (1 / t ^ 2) *
          (Icc (μ - t) (μ + t)).indicator 1 q := by
  set m := max |q - μ| ε₁ with hm
  have hm0 : 0 < m := lt_of_lt_of_le h1 (le_max_right _ _)
  have hmδ : m ≤ δ := max_le hq hδ
  have hδ0 : 0 < δ := hm0.trans_le hmδ
  have key : ENNReal.ofReal (1 / m - 1 / δ) ≤ ∫⁻ t in Ioc ε₁ δ, ENNReal.ofReal (1 / t ^ 2) *
      (Icc (μ - t) (μ + t)).indicator 1 q := by
    rw [← lint_inv_sq m δ hm0 hmδ]
    calc ∫⁻ t in Ioc m δ, ENNReal.ofReal (1 / t ^ 2)
        ≤ ∫⁻ t in Ioc m δ, ENNReal.ofReal (1 / t ^ 2) * (Icc (μ - t) (μ + t)).indicator 1 q := by
          refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
          have hmem : q ∈ Icc (μ - t) (μ + t) := by
            have : |q - μ| ≤ t := (le_max_left _ _).trans ht.1.le
            rw [abs_le] at this
            exact ⟨by linarith [this.1], by linarith [this.2]⟩
          rw [indicator_of_mem hmem]; simp
      _ ≤ _ := lintegral_mono_set (Ioc_subset_Ioc_left (le_max_right _ _))
  calc ENNReal.ofReal (1 / m) = ENNReal.ofReal (1 / δ) + ENNReal.ofReal (1 / m - 1 / δ) := by
        rw [← ENNReal.ofReal_add (by positivity)
          (sub_nonneg.2 (one_div_le_one_div_of_le hm0 hmδ))]
        congr 1; ring
    _ ≤ _ := by gcongr

/-- If many pairs have slope close to `μ` at every small scale, then the distribution of the slopes
has large density at `μ`. -/
lemma key_log (f : ℝ → ℝ) (hf : Measurable f) (μ κ D δ ε₀ : ℝ) (hδ : 0 < δ) (hε₀ : 0 < ε₀)
    (hκ : 0 ≤ κ) (hD : 0 ≤ D)
    (hlow : ∀ ε, 0 < ε → ε ≤ ε₀ → ENNReal.ofReal (κ * ε ^ 2)
      ≤ ∫⁻ z in Q f μ δ, ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|) ∂P)
    (hup : ∀ r, 0 < r → r ≤ δ → lam f (Icc (μ - r) (μ + r)) ≤ ENNReal.ofReal (D * r)) :
    κ ≤ D := by
  have hQm := measurableSet_Q hf μ δ
  have hdm := measurable_dq hf
  have hgm : Measurable fun x : ℝ => μ * x - f x := (measurable_const.mul measurable_id).sub hf
  have main : ∀ ε₁, 0 < ε₁ → ε₁ ≤ ε₀ → ε₁ ≤ δ →
      κ * Real.log (ε₀ / ε₁) ≤ D + D * Real.log (δ / ε₁) := by
    intro ε₁ h1 h0 h2
    have hlogδ : 0 ≤ Real.log (δ / ε₁) := Real.log_nonneg ((one_le_div h1).2 h2)
    have hJ : Measurable fun y : ℝ × (ℝ × ℝ) => ENNReal.ofReal (1 / y.1 ^ 3) *
        ENNReal.ofReal (y.1 - |(μ * y.2.1 - f y.2.1) - (μ * y.2.2 - f y.2.2)|) := by
      refine (by fun_prop : Measurable fun y : ℝ × (ℝ × ℝ) => ENNReal.ofReal (1 / y.1 ^ 3)).mul ?_
      exact (measurable_fst.sub ((hgm.comp (measurable_fst.comp measurable_snd)).sub
        (hgm.comp (measurable_snd.comp measurable_snd))).abs).ennreal_ofReal
    have hΨ : Measurable fun q : ℝ => ENNReal.ofReal (1 / max |q - μ| ε₁) := by fun_prop
    have step1 : ENNReal.ofReal (κ * Real.log (ε₀ / ε₁))
        ≤ ∫⁻ z in Q f μ δ, (∫⁻ ε in Ioc ε₁ ε₀, ENNReal.ofReal (1 / ε ^ 3) *
          ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)) ∂P := by
      rw [← lint_inv ε₁ ε₀ h1 h0 κ hκ, ← lintegral_lintegral_swap hJ.aemeasurable]
      refine setLIntegral_mono' measurableSet_Ioc fun ε hε => ?_
      have hε0 : 0 < ε := h1.trans hε.1
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine le_trans (le_of_eq ?_) (mul_le_mul_right (hlow ε hε0 hε.2) _)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    have step2 : ∫⁻ z in Q f μ δ, (∫⁻ ε in Ioc ε₁ ε₀, ENNReal.ofReal (1 / ε ^ 3) *
          ENNReal.ofReal (ε - |(μ * z.1 - f z.1) - (μ * z.2 - f z.2)|)) ∂P
        ≤ ∫⁻ z in Q f μ δ, ENNReal.ofReal (1 / |z.2 - z.1|) *
            ENNReal.ofReal (1 / max |dq f z - μ| ε₁) ∂P := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem hQm, ae_restrict_of_ae ae_P] with z hz hzI
      have hρ : 0 < |z.2 - z.1| := abs_pos.2 (sub_ne_zero.2 (Ne.symm hz.1))
      have hρ1 : |z.2 - z.1| ≤ 1 := by
        rw [abs_le]
        constructor <;> linarith [hzI.1.1, hzI.1.2, hzI.2.1, hzI.2.2]
      have := inner_log ε₁ ε₀ |z.2 - z.1| |dq f z - μ| h1 hρ hρ1 (abs_nonneg _)
      rw [abs_g f μ z hz.1]
      exact this
    have step3 : ∫⁻ z in Q f μ δ, ENNReal.ofReal (1 / |z.2 - z.1|) *
            ENNReal.ofReal (1 / max |dq f z - μ| ε₁) ∂P
        ≤ ∫⁻ q in Icc (μ - δ) (μ + δ), ENNReal.ofReal (1 / max |q - μ| ε₁) ∂(lam f) := by
      unfold lam
      rw [setLIntegral_map measurableSet_Icc hΨ hdm]
      have hΨd : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / max |dq f z - μ| ε₁) := hΨ.comp hdm
      unfold Φ
      rw [setLIntegral_withDensity_eq_setLIntegral_mul _ measurable_w hΨd
        (hdm measurableSet_Icc)]
      refine lintegral_mono_set fun z hz => ?_
      have := abs_le.1 hz.2
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    have step4 : ∫⁻ q in Icc (μ - δ) (μ + δ), ENNReal.ofReal (1 / max |q - μ| ε₁) ∂(lam f)
        ≤ ENNReal.ofReal (D + D * Real.log (δ / ε₁)) := by
      have hind : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (1 / y.2 ^ 2) *
          (Icc (μ - y.2) (μ + y.2)).indicator (1 : ℝ → ℝ≥0∞) y.1 := by
        refine (by fun_prop : Measurable fun y : ℝ × ℝ => ENNReal.ofReal (1 / y.2 ^ 2)).mul ?_
        have hset : MeasurableSet {y : ℝ × ℝ | μ - y.2 ≤ y.1 ∧ y.1 ≤ μ + y.2} :=
          (measurableSet_le (measurable_const.sub measurable_snd) measurable_fst).inter
            (measurableSet_le measurable_fst (measurable_const.add measurable_snd))
        have := (measurable_one (α := ℝ≥0∞) (β := ℝ × ℝ)).indicator hset
        exact this
      calc _ ≤ ∫⁻ q in Icc (μ - δ) (μ + δ), (ENNReal.ofReal (1 / δ) +
            ∫⁻ t in Ioc ε₁ δ, (ENNReal.ofReal (1 / t ^ 2) * (Icc (μ - t) (μ + t)).indicator 1 q)) ∂(lam f) := by
            refine setLIntegral_mono' measurableSet_Icc fun q hq => ?_
            exact layer μ δ ε₁ q h1 h2 (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩)
        _ = ENNReal.ofReal (1 / δ) * lam f (Icc (μ - δ) (μ + δ)) +
            ∫⁻ t in Ioc ε₁ δ, ∫⁻ q in Icc (μ - δ) (μ + δ), ENNReal.ofReal (1 / t ^ 2) *
              (Icc (μ - t) (μ + t)).indicator 1 q ∂(lam f) := by
            rw [lintegral_add_left measurable_const, setLIntegral_const,
              lintegral_lintegral_swap hind.aemeasurable]
        _ ≤ ENNReal.ofReal (1 / δ) * ENNReal.ofReal (D * δ) +
            ∫⁻ t in Ioc ε₁ δ, ENNReal.ofReal (D / t) := by
            refine add_le_add (mul_le_mul_right (hup δ hδ le_rfl) _) ?_
            refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
            have ht0 : 0 < t := h1.trans ht.1
            calc _ ≤ ∫⁻ q, ENNReal.ofReal (1 / t ^ 2) *
                  (Icc (μ - t) (μ + t)).indicator 1 q ∂(lam f) :=
                  lintegral_mono' Measure.restrict_le_self le_rfl
              _ = ENNReal.ofReal (1 / t ^ 2) * lam f (Icc (μ - t) (μ + t)) := by
                  rw [lintegral_const_mul _ (measurable_one.indicator measurableSet_Icc),
                    lintegral_indicator_one measurableSet_Icc]
              _ ≤ ENNReal.ofReal (1 / t ^ 2) * ENNReal.ofReal (D * t) :=
                  mul_le_mul_right (hup t ht0 ht.2) _
              _ = _ := by
                  rw [← ENNReal.ofReal_mul (by positivity)]
                  congr 1
                  field_simp
        _ = _ := by
            rw [lint_inv ε₁ δ h1 h2 D hD, ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            field_simp
    have hfin := step1.trans (step2.trans (step3.trans step4))
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hfin
  by_contra hcon
  push Not at hcon
  -- choose `ε₁ = exp (-L)` with `L` large
  set C := D + D * Real.log δ - κ * Real.log ε₀ with hC
  obtain ⟨L, hL⟩ := exists_gt (max (C / (κ - D)) (max (-Real.log ε₀) (-Real.log δ)))
  have hL1 : C / (κ - D) < L := (le_max_left _ _).trans_lt hL
  have hL2 : -Real.log ε₀ < L := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hL
  have hL3 : -Real.log δ < L := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hL
  have hm := main (Real.exp (-L)) (Real.exp_pos _)
    (by rw [← Real.exp_log hε₀]; exact Real.exp_le_exp.2 (by linarith))
    (by rw [← Real.exp_log hδ]; exact Real.exp_le_exp.2 (by linarith))
  rw [Real.log_div hε₀.ne' (Real.exp_pos _).ne', Real.log_div hδ.ne' (Real.exp_pos _).ne',
    Real.log_exp] at hm
  rw [div_lt_iff₀ (by linarith)] at hL1
  nlinarith

/-! ### The distribution of slopes is finite on compact subsets of `(0, ∞)` -/

lemma lam_bound (ω : ℝ → ℝ) (hc : Continuous ω) (f : ℝ → ℝ) (hf : Measurable f) (s : Set ℝ)
    (hs : MeasurableSet s) (hs0 : s ⊆ Ioi 0) :
    ∫⁻ q in s, ENNReal.ofReal (ω q) ∂(lam f) ≤ ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ := by
  have hdm := measurable_dq hf
  unfold lam
  rw [setLIntegral_map hs (by fun_prop) hdm]
  calc ∫⁻ z in dq f ⁻¹' s, ENNReal.ofReal (ω (dq f z)) ∂Φ
      = ∫⁻ z in dq f ⁻¹' s, ENNReal.ofReal (ω |dq f z|) ∂Φ := by
        refine setLIntegral_congr_fun (hdm hs) fun z hz => ?_
        have : 0 < dq f z := hs0 hz
        simp only [abs_of_pos this]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl

lemma lam_fin (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t) (f : ℝ → ℝ)
    (hf : Measurable f) (hF : ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ ≠ ∞) (a b : ℝ) (ha : 0 < a) :
    lam f (Icc a b) ≠ ∞ := by
  rcases (Icc a b).eq_empty_or_nonempty with h | h
  · rw [h]; simp
  obtain ⟨m, hm, hmin⟩ := isCompact_Icc.exists_isMinOn h hc.continuousOn
  have hωm : 0 < ω m := hpos m (ha.trans_le hm.1)
  have h1 : ENNReal.ofReal (ω m) * lam f (Icc a b) ≤ ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ := by
    refine le_trans ?_ (lam_bound ω hc f hf (Icc a b) measurableSet_Icc fun t ht => ha.trans_le ht.1)
    rw [← setLIntegral_const]
    exact setLIntegral_mono' measurableSet_Icc fun q hq => ENNReal.ofReal_le_ofReal (hmin hq)
  intro htop
  rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 hωm).ne'] at h1
  exact hF (top_le_iff.1 h1)

/-! ### Choice of the two base points -/

lemma measurable_ballmeas (u : ℝ → ℝ) (hu : Measurable u) (M : ℝ) :
    MeasurableSet {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M} :=
  measurableSet_lt (measurable_fst.sub measurable_snd).abs ((hu.comp measurable_fst).div_const M)

lemma slice_eq (u : ℝ → ℝ) (M x : ℝ) : {s : ℝ | |x - s| < u x / M} = Metric.ball x (u x / M) := by
  ext s
  rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm]; rfl

lemma density_tendsto (S : Set ℝ) (hS : MeasurableSet S) (u : ℝ → ℝ) (hu : Measurable u)
    (hui : IntegrableOn u (Ioo 0 1)) (hSu : ∀ x ∈ S, u x ≤ 0) :
    Tendsto (fun M : ℝ => ∫⁻ x in Ioo (0 : ℝ) 1,
      ENNReal.ofReal M * volume (S ∩ {s : ℝ | |x - s| < u x / M})) atTop (𝓝 0) := by
  have hmeas : ∀ M : ℝ, Measurable fun x => ENNReal.ofReal M * volume (S ∩ {s : ℝ | |x - s| < u x / M}) := by
    intro M
    refine Measurable.const_mul ?_ _
    have hset : MeasurableSet {z : ℝ × ℝ | z.2 ∈ S ∧ |z.1 - z.2| < u z.1 / M} :=
      (measurable_snd hS).inter (measurable_ballmeas u hu M)
    exact measurable_measure_prodMk_left hset
  have hbound : ∀ M : ℝ, 0 < M → ∀ x, ENNReal.ofReal M * volume (S ∩ {s : ℝ | |x - s| < u x / M})
      ≤ ENNReal.ofReal (2 * |u x|) := by
    intro M hM x
    calc _ ≤ ENNReal.ofReal M * volume (Metric.ball x (u x / M)) := by
          rw [slice_eq]; gcongr; exact inter_subset_right
      _ = ENNReal.ofReal (2 * u x) := by
          rw [Real.volume_ball, ← ENNReal.ofReal_mul hM.le]
          congr 1; field_simp
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (u x)])
  have h0 : (0 : ℝ≥0∞) = ∫⁻ _ in Ioo (0 : ℝ) 1, 0 := by simp
  rw [h0]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun x => ENNReal.ofReal (2 * |u x|))
    (Eventually.of_forall fun M => hmeas M) ?_ ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    exact ae_of_all _ fun x => hbound M hM x
  · have : IntegrableOn (fun x => 2 * |u x|) (Ioo 0 1) := (hui.abs).const_mul 2
    exact this.lintegral_lt_top.ne
  · have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet (volume : Measure ℝ) hS
    refine ae_restrict_of_ae ?_
    filter_upwards [hd] with x hx
    rcases le_or_gt (u x) 0 with hux | hux
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      rw [slice_eq, Metric.ball_eq_empty.2 (div_nonpos_of_nonpos_of_nonneg hux hM.le)]
      simp
    · have hxS : x ∉ S := fun h => absurd (hSu x h) (not_le.2 hux)
      rw [indicator_of_notMem hxS] at hx
      have hr : Tendsto (fun M : ℝ => u x / M) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨tendsto_const_nhds.div_atTop tendsto_id, ?_⟩
        filter_upwards [eventually_gt_atTop 0] with M hM
        exact div_pos hux hM
      have h1 := hx.comp hr
      have h2 : Tendsto (fun M : ℝ => ENNReal.ofReal (2 * u x) *
          (volume (S ∩ Metric.closedBall x (u x / M)) / volume (Metric.closedBall x (u x / M)))) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (2 * u x)) h1 (Or.inr ENNReal.ofReal_ne_top)
        simpa using this
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2
        (Eventually.of_forall fun _ => zero_le) ?_
      filter_upwards [eventually_gt_atTop 0] with M hM
      rw [Real.volume_closedBall]
      have hrM : 0 < u x / M := div_pos hux hM
      have e1 : ENNReal.ofReal (2 * u x) = ENNReal.ofReal M * ENNReal.ofReal (2 * (u x / M)) := by
        rw [← ENNReal.ofReal_mul hM.le]; congr 1; field_simp
      rw [e1, mul_assoc, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top]
      rw [slice_eq]
      gcongr
      exact Metric.ball_subset_closedBall

lemma choose_point (S : Set ℝ) (hS : MeasurableSet S) (hS0 : volume S ≠ 0) (u : ℝ → ℝ) (hu : Measurable u)
    (hui : IntegrableOn u (Ioo 0 1)) (hSu : ∀ x ∈ S, u x ≤ 0) (θ : ℝ) (hθ : 0 < θ) :
    ∀ᶠ M : ℝ in atTop, ∃ s ∈ S,
      volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - s| < u x / M}) ≤ ENNReal.ofReal (θ / M) := by
  have ht := density_tendsto S hS u hu hui hSu
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal θ * volume S :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.2 hθ).ne' hS0
  filter_upwards [ht.eventually (gt_mem_nhds hpos), eventually_gt_atTop 0] with M hM hM0
  by_contra hcon
  push Not at hcon
  have hB := measurable_ballmeas u hu M
  have hset : MeasurableSet {z : ℝ × ℝ | z.2 ∈ S ∧ |z.1 - z.2| < u z.1 / M} :=
    (measurable_snd hS).inter hB
  have hswap : ∫⁻ x in Ioo (0 : ℝ) 1, volume (S ∩ {s : ℝ | |x - s| < u x / M})
      = ∫⁻ s in S, volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - s| < u x / M}) := by
    have hi : Measurable fun z : ℝ × ℝ =>
        {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M}.indicator (1 : ℝ × ℝ → ℝ≥0∞) z :=
      measurable_one.indicator hB
    have e1 : ∀ x, volume (S ∩ {s : ℝ | |x - s| < u x / M})
        = ∫⁻ s in S, {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M}.indicator 1 (x, s) := by
      intro x
      have hm : MeasurableSet {s : ℝ | |x - s| < u x / M} := by rw [slice_eq]; exact measurableSet_ball
      have : ∀ s, {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, s)
          = {s : ℝ | |x - s| < u x / M}.indicator 1 s := fun s => rfl
      simp_rw [this]
      rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]
    have e2 : ∀ s, volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - s| < u x / M})
        = ∫⁻ x in Ioo (0 : ℝ) 1, {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M}.indicator 1 (x, s) := by
      intro s
      have hm : MeasurableSet {x : ℝ | |x - s| < u x / M} :=
        measurableSet_lt (measurable_id.sub_const s).abs (hu.div_const M)
      have : ∀ x, {z : ℝ × ℝ | |z.1 - z.2| < u z.1 / M}.indicator (1 : ℝ × ℝ → ℝ≥0∞) (x, s)
          = {x : ℝ | |x - s| < u x / M}.indicator 1 x := fun x => rfl
      simp_rw [this]
      rw [lintegral_indicator_one hm, Measure.restrict_apply hm, inter_comm]
    simp_rw [e1, e2]
    exact lintegral_lintegral_swap hi.aemeasurable
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap] at hM
  have hlow : ENNReal.ofReal (θ / M) * volume S
      ≤ ∫⁻ s in S, volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - s| < u x / M}) := by
    rw [← setLIntegral_const]
    exact setLIntegral_mono' hS fun s hs => (hcon s hs).le
  have : ENNReal.ofReal θ * volume S ≤ ENNReal.ofReal M *
      ∫⁻ s in S, volume (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - s| < u x / M}) := by
    calc ENNReal.ofReal θ * volume S = ENNReal.ofReal M * (ENNReal.ofReal (θ / M) * volume S) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hM0.le]
          congr 2; field_simp
      _ ≤ _ := by gcongr
  exact absurd hM (not_lt.2 this)

/-- Two sets of positive measure can be separated by a gap, in one order or the other. -/
lemma exists_gap (A B : Set ℝ) (hA : volume A ≠ 0) (hB : volume B ≠ 0) :
    ∃ c₁ c₂ : ℝ, c₁ < c₂ ∧ ((volume (A ∩ Iio c₁) ≠ 0 ∧ volume (B ∩ Ioi c₂) ≠ 0) ∨
      (volume (B ∩ Iio c₁) ≠ 0 ∧ volume (A ∩ Ioi c₂) ≠ 0)) := by
  obtain ⟨a, haA, ha⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hA
  have hB' : volume (B \ {a}) ≠ 0 := by
    rwa [measure_sdiff_null (by simp)]
  obtain ⟨b, hbB, hb⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure hB'
  have hab : a ≠ b := fun h => hbB.2 (by simp [h])
  have hlt : ∀ c, b < c → volume (B ∩ Iio c) ≠ 0 := fun c hc =>
    ((hb _ (inter_mem_nhdsWithin _ (Iio_mem_nhds hc))).trans_le
      (measure_mono (inter_subset_inter_left _ sdiff_subset))).ne'
  have hgt : ∀ c, c < b → volume (B ∩ Ioi c) ≠ 0 := fun c hc =>
    ((hb _ (inter_mem_nhdsWithin _ (Ioi_mem_nhds hc))).trans_le
      (measure_mono (inter_subset_inter_left _ sdiff_subset))).ne'
  have halt : ∀ c, a < c → volume (A ∩ Iio c) ≠ 0 := fun c hc =>
    (ha _ (inter_mem_nhdsWithin _ (Iio_mem_nhds hc))).ne'
  have hagt : ∀ c, c < a → volume (A ∩ Ioi c) ≠ 0 := fun c hc =>
    (ha _ (inter_mem_nhdsWithin _ (Ioi_mem_nhds hc))).ne'
  rcases lt_or_gt_of_ne hab with h | h
  · obtain ⟨c₁, h1, h2⟩ := exists_between h
    obtain ⟨c₂, h3, h4⟩ := exists_between h2
    exact ⟨c₁, c₂, h3, Or.inl ⟨halt _ h1, hgt _ h4⟩⟩
  · obtain ⟨c₁, h1, h2⟩ := exists_between h
    obtain ⟨c₂, h3, h4⟩ := exists_between h2
    exact ⟨c₁, c₂, h3, Or.inr ⟨hlt _ h1, hagt _ h4⟩⟩

/-! ### Lower bound for the density of the slope distribution -/

/-- If `f` is below `α` on a set left of `c₁` and above `β > α` on a set right of `c₂ > c₁`, then for
all large `μ` any linear bound `lam f [μ - r, μ + r] ≤ D r` for small `r` forces `D ≥ (β-α)/(4μ²)`. -/
lemma slope_density (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t) (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : IntegrableOn f (Ioo 0 1))
    (hF : ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ ≠ ∞) (α β c₁ c₂ : ℝ) (hαβ : α < β) (hc12 : c₁ < c₂)
    (hS₁ : volume ((Ioo 0 1 ∩ {x | f x < α}) ∩ Iio c₁) ≠ 0)
    (hS₂ : volume ((Ioo 0 1 ∩ {x | β < f x}) ∩ Ioi c₂) ≠ 0) :
    ∀ᶠ μ : ℝ in atTop, ∀ δ D : ℝ, 0 < δ → 0 ≤ D →
      (∀ r, 0 < r → r ≤ δ → lam f (Icc (μ - r) (μ + r)) ≤ ENNReal.ofReal (D * r)) →
        (β - α) / (4 * μ ^ 2) ≤ D := by
  set d := β - α with hd
  have hd0 : 0 < d := sub_pos.2 hαβ
  have hm1 : MeasurableSet ((Ioo 0 1 ∩ {x | f x < α}) ∩ Iio c₁) :=
    (measurableSet_Ioo.inter (measurableSet_lt hf measurable_const)).inter measurableSet_Iio
  have hm2 : MeasurableSet ((Ioo 0 1 ∩ {x | β < f x}) ∩ Ioi c₂) :=
    (measurableSet_Ioo.inter (measurableSet_lt measurable_const hf)).inter measurableSet_Ioi
  have hcon : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Ioo (0 : ℝ) 1) := fun c =>
    integrableOn_const (by simp)
  have h1 := choose_point _ hm1 hS₁ (fun x => f x - α) (hf.sub_const α) (hfi.sub (hcon α))
    (fun x hx => by
      have : f x < α := hx.1.2
      linarith) (d / 8) (by positivity)
  have h2 := choose_point _ hm2 hS₂ (fun x => β - f x) (measurable_const.sub hf) ((hcon β).sub hfi)
    (fun x hx => by
      have : β < f x := hx.1.2
      linarith) (d / 8) (by positivity)
  filter_upwards [h1, h2, eventually_ge_atTop d, eventually_ge_atTop (d / (c₂ - c₁)), eventually_gt_atTop 0]
    with μ hx₁ hx₂ hμd hμc hμ0 δ D hδ hD hup
  obtain ⟨x₁, hx₁S, hx₁b⟩ := hx₁
  obtain ⟨x₂, hx₂S, hx₂b⟩ := hx₂
  have hx1I : x₁ ∈ Ioo (0 : ℝ) 1 := hx₁S.1.1
  have hx2I : x₂ ∈ Ioo (0 : ℝ) 1 := hx₂S.1.1
  have hx1c : x₁ < c₁ := hx₁S.2
  have hx2c : c₂ < x₂ := hx₂S.2
  have hℓ : c₂ - c₁ ≤ x₂ - x₁ := by linarith
  have hgap : 0 < c₂ - c₁ := sub_pos.2 hc12
  set p := μ * x₁ - α with hp
  set q := μ * x₂ - β with hq
  have hdμ : d ≤ μ * (c₂ - c₁) := by rwa [div_le_iff₀ hgap] at hμc
  have hpq : p ≤ q := by
    have : μ * (c₂ - c₁) ≤ μ * (x₂ - x₁) := by gcongr
    rw [hp, hq]; nlinarith
  set A : Set ℝ := Ioo x₁ x₂ ∩ {x | μ * x - f x ∈ Icc p q} with hA
  have hgm : Measurable fun x : ℝ => μ * x - f x := (measurable_const.mul measurable_id).sub hf
  have hAm : MeasurableSet A := measurableSet_Ioo.inter (hgm measurableSet_Icc)
  have hAI : A ⊆ Ioo 0 1 := fun x hx => ⟨hx1I.1.trans hx.1.1, hx.1.2.trans hx2I.2⟩
  have hvA : volume A ≠ ∞ := ne_top_of_le_ne_top (by simp) (measure_mono hAI)
  have hcover : Ioo x₁ x₂ ⊆ (A ∪ (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - x₁| < (f x - α) / μ})) ∪
      (Ioo (0 : ℝ) 1 ∩ {x : ℝ | |x - x₂| < (β - f x) / μ}) := by
    intro x hx
    have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨hx1I.1.trans hx.1, hx.2.trans hx2I.2⟩
    by_cases h1 : μ * x - f x < p
    · refine Or.inl (Or.inr ⟨hxI, ?_⟩)
      have : |x - x₁| < (f x - α) / μ := by
        rw [abs_of_pos (sub_pos.2 hx.1), lt_div_iff₀ hμ0]
        rw [hp] at h1; linarith
      exact this
    by_cases h2 : q < μ * x - f x
    · refine Or.inr ⟨hxI, ?_⟩
      have : |x - x₂| < (β - f x) / μ := by
        rw [abs_of_neg (sub_neg.2 hx.2), lt_div_iff₀ hμ0]
        rw [hq] at h2; linarith
      exact this
    push Not at h1 h2
    exact Or.inl (Or.inl ⟨hx, h1, h2⟩)
  have hbig : q - p + 3 * d / 4 ≤ μ * (volume A).toReal := by
    have hv : volume (Ioo x₁ x₂) ≤ volume A + ENNReal.ofReal (d / 8 / μ) + ENNReal.ofReal (d / 8 / μ) := by
      refine (measure_mono hcover).trans ((measure_union_le _ _).trans ?_)
      exact add_le_add ((measure_union_le _ _).trans (by gcongr)) hx₂b
    rw [Real.volume_Ioo, ← ENNReal.ofReal_toReal hvA, ← ENNReal.ofReal_add ENNReal.toReal_nonneg (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at hv
    have h3 : μ * (x₂ - x₁) ≤ μ * ((volume A).toReal + d / 8 / μ + d / 8 / μ) := by gcongr
    have h4 : μ * ((volume A).toReal + d / 8 / μ + d / 8 / μ) = μ * (volume A).toReal + d / 4 := by
      field_simp; ring
    rw [hp, hq]
    linarith
  have hfin : Φ (dq f ⁻¹' Icc (d / 8) (2 * μ)) ≠ ∞ := by
    have := lam_fin ω hc hpos f hf hF (d / 8) (2 * μ) (by positivity)
    unfold lam at this
    rwa [Measure.map_apply (measurable_dq hf) measurableSet_Icc] at this
  obtain ⟨ε₀, hε₀, hlow⟩ := key_eps f hf A hAm hAI μ d δ p q hpq hd0 hμd hδ (fun x hx => hx.2) hbig hfin
  exact key_log f hf μ _ D δ ε₀ hδ hε₀ (by positivity) hD hlow hup

/-- The contradiction in the one-dimensional case. -/
lemma oneD_contra (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t)
    (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞) (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : IntegrableOn f (Ioo 0 1))
    (hF : ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ ≠ ∞) (α β c₁ c₂ : ℝ) (hαβ : α < β) (hc12 : c₁ < c₂)
    (hS₁ : volume ((Ioo 0 1 ∩ {x | f x < α}) ∩ Iio c₁) ≠ 0)
    (hS₂ : volume ((Ioo 0 1 ∩ {x | β < f x}) ∩ Ioi c₂) ≠ 0) : False := by
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1
    (slope_density ω hc hpos f hf hfi hF α β c₁ c₂ hαβ hc12 hS₁ hS₂)
  set d := β - α with hd
  have hd0 : 0 < d := sub_pos.2 hαβ
  set M := max M₀ 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  set F := ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ with hFdef
  -- local bound on every bounded interval of slopes
  have hloc : ∀ n : ℕ, ∫⁻ μ in Ioo M (M + n), ENNReal.ofReal (ω μ) * ENNReal.ofReal (d / (8 * μ ^ 2)) ≤ F := by
    intro n
    set ρ := (lam f).restrict (Icc (M / 2) (M + n + 1)) with hρ
    have hρf : IsFiniteMeasure ρ := by
      refine ⟨?_⟩
      rw [hρ, Measure.restrict_apply_univ]
      exact (lam_fin ω hc hpos f hf hF _ _ (by positivity)).lt_top
    have hae := Besicovitch.ae_tendsto_rnDeriv ρ (volume : Measure ℝ)
    have hden : ∀ᵐ μ ∂(volume.restrict (Ioo M (M + n))),
        ENNReal.ofReal (ω μ) * ENNReal.ofReal (d / (8 * μ ^ 2)) ≤ ENNReal.ofReal (ω μ) * ρ.rnDeriv volume μ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae hae] with μ hμ ht
      gcongr
      have hμ0 : 0 < μ := lt_of_lt_of_le (by linarith) hμ.1.le
      by_contra hlt
      push Not at hlt
      obtain ⟨L, hL1, hL2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hlt
      have hev := ht.eventually (gt_mem_nhds hL1)
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
      obtain ⟨r₀, hr₀, hr⟩ := hev
      have hδ : 0 < min (r₀ / 2) (min (M / 2) 1) := by positivity
      have hcl := hM₀ μ ((le_max_left _ _).trans hμ.1.le) (min (r₀ / 2) (min (M / 2) 1)) (2 * L) hδ
        (by positivity) (by
          intro r hr0 hrδ
          have hr1 : r ≤ r₀ / 2 := hrδ.trans (min_le_left _ _)
          have hr2 : r ≤ M / 2 := hrδ.trans ((min_le_right _ _).trans (min_le_left _ _))
          have hr3 : r ≤ 1 := hrδ.trans ((min_le_right _ _).trans (min_le_right _ _))
          have h := hr (show dist r 0 < r₀ by rw [Real.dist_eq, sub_zero, abs_of_pos hr0]; linarith) hr0
          have hsub : Icc (μ - r) (μ + r) ⊆ Icc (M / 2) (M + n + 1) := by
            intro t ht
            exact ⟨by linarith [ht.1, hμ.1], by linarith [ht.2, hμ.2]⟩
          have hρeq : ρ (Metric.closedBall μ r) = lam f (Icc (μ - r) (μ + r)) := by
            rw [Real.closedBall_eq_Icc, hρ, Measure.restrict_apply measurableSet_Icc, inter_eq_left.2 hsub]
          rw [hρeq, Real.volume_closedBall,
            ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 (by positivity)).ne') (Or.inl ENNReal.ofReal_ne_top)] at h
          refine h.le.trans (le_of_eq ?_)
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul L.coe_nonneg]
          congr 1; ring)
      rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hL2
      have : d / (4 * μ ^ 2) = 2 * (d / (8 * μ ^ 2)) := by field_simp; ring
      linarith
    calc _ ≤ ∫⁻ μ in Ioo M (M + n), ENNReal.ofReal (ω μ) * ρ.rnDeriv volume μ := lintegral_mono_ae hden
      _ ≤ ∫⁻ μ, ENNReal.ofReal (ω μ) * ρ.rnDeriv volume μ := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ μ, ENNReal.ofReal (ω μ) ∂(volume.withDensity (ρ.rnDeriv volume)) := by
          rw [lintegral_withDensity_eq_lintegral_mul _ (Measure.measurable_rnDeriv _ _) (by fun_prop)]
          refine lintegral_congr fun μ => ?_
          simp only [Pi.mul_apply, mul_comm]
      _ ≤ ∫⁻ μ, ENNReal.ofReal (ω μ) ∂ρ := lintegral_mono' (Measure.withDensity_rnDeriv_le _ _) le_rfl
      _ ≤ F := by
          rw [hρ]
          exact lam_bound ω hc f hf _ measurableSet_Icc fun t ht => lt_of_lt_of_le (by positivity) ht.1
  -- pass to the limit
  have hlim : ∫⁻ μ in Ioi M, ENNReal.ofReal (ω μ) * ENNReal.ofReal (d / (8 * μ ^ 2)) ≤ F := by
    have hU : Ioi M = ⋃ n : ℕ, Ioo M (M + n) := by
      ext t
      simp only [mem_Ioi, mem_iUnion, mem_Ioo]
      constructor
      · intro h
        obtain ⟨n, hn⟩ := exists_nat_gt (t - M)
        exact ⟨n, h, by linarith⟩
      · rintro ⟨n, h, -⟩; exact h
    rw [hU, setLIntegral_iUnion_of_directed]
    · exact iSup_le hloc
    · refine directed_of_isDirected_le fun m n hmn => ?_
      refine Ioo_subset_Ioo_right ?_
      have : (m : ℝ) ≤ n := by exact_mod_cast hmn
      linarith
  -- contradiction with the divergence of `∫ ω / t²`
  have h8 : ∫⁻ t in Ioi M, ENNReal.ofReal (ω t / t ^ 2) ≤ ENNReal.ofReal (8 / d) * F := by
    calc _ = ∫⁻ t in Ioi M, ENNReal.ofReal (8 / d) *
          (ENNReal.ofReal (ω t) * ENNReal.ofReal (d / (8 * t ^ 2))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          have ht0 : 0 < t := (lt_of_lt_of_le one_pos hM1).trans ht
          have hω : 0 < ω t := hpos t ht0
          rw [← ENNReal.ofReal_mul hω.le, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp
      _ = ENNReal.ofReal (8 / d) * ∫⁻ t in Ioi M,
          (ENNReal.ofReal (ω t) * ENNReal.ofReal (d / (8 * t ^ 2))) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := by gcongr
  have hsplit : Ioi (1 : ℝ) = Ioc 1 M ∪ Ioi M := (Ioc_union_Ioi_eq_Ioi hM1).symm
  have hcont : ContinuousOn (fun t : ℝ => ω t / t ^ 2) (Icc 1 M) := by
    refine hc.continuousOn.div (continuousOn_id.pow 2) fun t ht => ?_
    have : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
    exact pow_ne_zero 2 this.ne'
  have hfin1 : ∫⁻ t in Ioc 1 M, ENNReal.ofReal (ω t / t ^ 2) ≠ ∞ :=
    ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).lintegral_lt_top.ne
  rw [hsplit, lintegral_union measurableSet_Ioi (by
    rw [Set.disjoint_left]; intro t ht ht'; exact absurd ht.2 (not_le.2 ht'))] at hdiv
  exact ENNReal.add_ne_top.2 ⟨hfin1, ne_top_of_le_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hF) h8⟩ hdiv

lemma dq_neg (f : ℝ → ℝ) (z : ℝ × ℝ) : |dq (fun x => -f x) z| = |dq f z| := by
  unfold dq
  rw [← abs_neg ((f z.2 - f z.1) / (z.2 - z.1))]
  congr 1
  ring

/-- **The one-dimensional theorem.** -/
theorem oneD (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t)
    (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞) (f : ℝ → ℝ)
    (hf : Measurable f) (hfi : IntegrableOn f (Ioo 0 1))
    (hF : ∫⁻ z, ENNReal.ofReal (ω |dq f z|) ∂Φ ≠ ∞) :
    ∃ c, ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), f x = c := by
  set m := ∫ x in Ioo (0 : ℝ) 1, f x with hm
  by_contra hne
  have hne' : ¬ ∀ᵐ x ∂(volume.restrict (Ioo (0 : ℝ) 1)), f x = m := fun h => hne ⟨m, h⟩
  have hcon : ∀ c : ℝ, IntegrableOn (fun _ : ℝ => c) (Ioo (0 : ℝ) 1) := fun c =>
    integrableOn_const (by simp)
  have hintm : ∫ x in Ioo (0 : ℝ) 1, (f x - m) = 0 := by
    rw [integral_sub hfi (hcon m), setIntegral_const]
    simp [hm]
  -- `f` takes values below its mean
  have hbelow : volume (Ioo (0 : ℝ) 1 ∩ {x | f x < m}) ≠ 0 := by
    intro h0
    apply hne'
    have hge : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x => f x - m := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo, ae_iff]
      refine measure_mono_null (fun x hx => ?_) h0
      have hx' : ¬ (x ∈ Ioo (0 : ℝ) 1 → (0 : ℝ → ℝ) x ≤ f x - m) := hx
      push Not at hx'
      refine ⟨hx'.1, ?_⟩
      have := hx'.2
      simp only [Pi.zero_apply] at this
      exact show f x < m by linarith
    have := (integral_eq_zero_iff_of_nonneg_ae hge (hfi.sub (hcon m))).1 hintm
    filter_upwards [this] with x hx
    have hx' : f x - m = 0 := hx
    linarith
  have habove : volume (Ioo (0 : ℝ) 1 ∩ {x | m < f x}) ≠ 0 := by
    intro h0
    apply hne'
    have hge : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] fun x => m - f x := by
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioo, ae_iff]
      refine measure_mono_null (fun x hx => ?_) h0
      have hx' : ¬ (x ∈ Ioo (0 : ℝ) 1 → (0 : ℝ → ℝ) x ≤ m - f x) := hx
      push Not at hx'
      refine ⟨hx'.1, ?_⟩
      have := hx'.2
      simp only [Pi.zero_apply] at this
      exact show m < f x by linarith
    have hint : ∫ x in Ioo (0 : ℝ) 1, (m - f x) = 0 := by
      have : ∀ x, m - f x = -(f x - m) := fun x => by ring
      simp_rw [this]
      rw [integral_neg, hintm, neg_zero]
    have := (integral_eq_zero_iff_of_nonneg_ae hge ((hcon m).sub hfi)).1 hint
    filter_upwards [this] with x hx
    have hx' : m - f x = 0 := hx
    linarith
  -- a level strictly below the mean
  obtain ⟨α, hαm, hα⟩ : ∃ α, α < m ∧ volume (Ioo (0 : ℝ) 1 ∩ {x | f x < α}) ≠ 0 := by
    by_contra hcon2
    push Not at hcon2
    apply hbelow
    have hU : Ioo (0 : ℝ) 1 ∩ {x | f x < m} ⊆ ⋃ n : ℕ, Ioo (0 : ℝ) 1 ∩ {x | f x < m - 1 / ((n : ℝ) + 1)} := by
      intro x hx
      have hxm : f x < m := hx.2
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hxm)
      refine mem_iUnion.2 ⟨n, hx.1, ?_⟩
      exact show f x < m - 1 / ((n : ℝ) + 1) by linarith
    refine measure_mono_null hU (measure_iUnion_null fun n => hcon2 _ ?_)
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  obtain ⟨c₁, c₂, hc12, h | h⟩ := exists_gap _ _ hα habove
  · exact oneD_contra ω hc hpos hdiv f hf hfi hF α m c₁ c₂ hαm hc12 h.1 h.2
  · refine oneD_contra ω hc hpos hdiv (fun x => -f x) hf.neg hfi.neg ?_ (-m) (-α) c₁ c₂
      (by linarith) hc12 ?_ ?_
    · simp_rw [dq_neg]; exact hF
    · refine fun h0 => h.1 (measure_mono_null ?_ h0)
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      refine ⟨⟨hx1, ?_⟩, hx3⟩
      have : m < f x := hx2
      exact show -f x < -m by linarith
    · refine fun h0 => h.2 (measure_mono_null ?_ h0)
      rintro x ⟨⟨hx1, hx2⟩, hx3⟩
      refine ⟨⟨hx1, ?_⟩, hx3⟩
      have : f x < α := hx2
      exact show -α < -f x by linarith

/-! ### Reduction of the `N`-dimensional case to lines -/

/-- The functional `∬_{Ω×Ω} ω(|f(x)-f(y)|/|x-y|) dx dy / |x-y|ᴺ`. -/
noncomputable def functional {V : Type*} [NormedAddCommGroup V] [MeasureSpace V]
    (N : ℕ) (ω : ℝ → ℝ) (Ω : Set V) (f : V → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (ω (|f x - f y| / ‖x - y‖) / ‖x - y‖ ^ N)

/-- The divergence condition does not see a rescaling of the variable. -/
lemma div_scale (ω : ℝ → ℝ) (hc : Continuous ω) (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞)
    (k : ℝ) (hk : 0 < k) : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω (t / k) / t ^ 2) = ∞ := by
  have hm : Measurable fun t : ℝ => ENNReal.ofReal (ω t / t ^ 2) := by fun_prop
  have hchange : ∫⁻ s in Ioi (1 / k), ENNReal.ofReal (ω s / s ^ 2)
      = ENNReal.ofReal k * ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω (t / k) / t ^ 2) := by
    have h := Real.smul_map_volume_mul_left (a := 1 / k) (by positivity)
    conv_lhs => rw [← h]
    rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map measurableSet_Ioi hm (by fun_prop)]
    have hpre : (fun t : ℝ => 1 / k * t) ⁻¹' Ioi (1 / k) = Ioi 1 := by
      ext t
      simp only [mem_preimage, mem_Ioi]
      constructor
      · intro h; by_contra hcon; push Not at hcon
        have : 1 / k * t ≤ 1 / k * 1 := by gcongr
        linarith
      · intro h
        have : 1 / k * 1 < 1 / k * t := by gcongr
        linarith
    rw [hpre, abs_of_pos (by positivity), smul_eq_mul]
    have e : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (ω (1 / k * t) / (1 / k * t) ^ 2)
        = ENNReal.ofReal (k ^ 2) * ENNReal.ofReal (ω (t / k) / t ^ 2) := by
      intro t ht
      have ht0 : 0 < t := one_pos.trans ht
      rw [← ENNReal.ofReal_mul (by positivity)]
      have : 1 / k * t = t / k := by ring
      rw [this]
      congr 1
      field_simp
    rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  by_contra hne
  have hfin : ∫⁻ s in Ioi (1 / k), ENNReal.ofReal (ω s / s ^ 2) ≠ ∞ := by
    rw [hchange]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne
  have hcont : ContinuousOn (fun t : ℝ => ω t / t ^ 2) (Icc 1 (max 1 (1 / k))) := by
    refine hc.continuousOn.div (continuousOn_id.pow 2) fun t ht => ?_
    have : (0 : ℝ) < t := lt_of_lt_of_le one_pos ht.1
    exact pow_ne_zero 2 this.ne'
  have hfin1 : ∫⁻ t in Ioc 1 (max 1 (1 / k)), ENNReal.ofReal (ω t / t ^ 2) ≠ ∞ :=
    ((hcont.integrableOn_Icc).mono_set Ioc_subset_Icc_self).lintegral_lt_top.ne
  have hsub : Ioi (1 : ℝ) ⊆ Ioc 1 (max 1 (1 / k)) ∪ Ioi (1 / k) := by
    intro t ht
    rcases le_or_gt t (1 / k) with h | h
    · exact Or.inl ⟨ht, h.trans (le_max_right _ _)⟩
    · exact Or.inr h
  have := (lintegral_mono_set (μ := volume) hsub).trans (lintegral_union_le (μ := volume) (fun t : ℝ => ENNReal.ofReal (ω t / t ^ 2)) _ _)
  rw [hdiv, top_le_iff] at this
  exact ENNReal.add_ne_top.2 ⟨hfin1, hfin⟩ this

/-- Tail of `1/|u|^(N+1)`. -/
lemma lint_tail (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    ∫⁻ u in {u : ℝ | a < |u|}, ENNReal.ofReal (1 / |u| ^ (N + 1)) ≤ ENNReal.ofReal (2 / a ^ N) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hIoi : ∫⁻ u in Ioi a, ENNReal.ofReal (1 / |u| ^ (N + 1)) ≤ ENNReal.ofReal (1 / a ^ N) := by
    have hlt : -((N : ℝ) + 1) < -1 := by linarith
    have hint := integrableOn_Ioi_rpow_of_lt hlt ha
    calc _ = ∫⁻ u in Ioi a, ENNReal.ofReal (u ^ (-((N : ℝ) + 1))) := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
          have hu0 : 0 < u := ha.trans hu
          rw [abs_of_pos hu0, Real.rpow_neg hu0.le, one_div]
          congr 2
          rw [← Nat.cast_add_one, Real.rpow_natCast]
      _ = ENNReal.ofReal (∫ u in Ioi a, u ^ (-((N : ℝ) + 1))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
          exact Real.rpow_nonneg (ha.trans hu).le _
      _ ≤ _ := by
          rw [integral_Ioi_rpow_of_lt hlt ha]
          apply ENNReal.ofReal_le_ofReal
          have e1 : -((N : ℝ) + 1) + 1 = -(N : ℝ) := by ring
          rw [e1, Real.rpow_neg ha.le, Real.rpow_natCast, neg_div_neg_eq, one_div]
          have : 1 ≤ (N : ℝ) := by exact_mod_cast hN
          exact div_le_self (by positivity) this
  have hIio : ∫⁻ u in Iio (-a), ENNReal.ofReal (1 / |u| ^ (N + 1)) ≤ ENNReal.ofReal (1 / a ^ N) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ))
    have hm : Measurable fun u : ℝ => ENNReal.ofReal (1 / |u| ^ (N + 1)) := by fun_prop
    have := hmp.setLIntegral_comp_preimage (s := Iio (-a)) measurableSet_Iio hm
    rw [← this]
    have hpre : (fun u : ℝ => -u) ⁻¹' Iio (-a) = Ioi a := by
      ext u; simp
    have hpre' : (Neg.neg : ℝ → ℝ) ⁻¹' Iio (-a) = Ioi a := hpre
    rw [hpre']
    simpa only [abs_neg] using hIoi
  have hsub : {u : ℝ | a < |u|} ⊆ Ioi a ∪ Iio (-a) := by
    intro u hu
    have hu' : a < |u| := hu
    rcases lt_abs.1 hu' with h | h
    · exact Or.inl h
    · exact Or.inr (show u < -a by linarith)
  calc _ ≤ _ := lintegral_mono_set hsub
    _ ≤ _ := lintegral_union_le _ _ _
    _ ≤ ENNReal.ofReal (1 / a ^ N) + ENNReal.ofReal (1 / a ^ N) := add_le_add hIoi hIio
    _ = _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- The inner integral in the passage from lines to the full functional. -/
lemma inner_tail (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    ∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) * (ENNReal.ofReal (1 / |z.2 - z.1| ^ N) *
      {z : ℝ × ℝ | a < |z.2 - z.1|}.indicator 1 z) ∂P ≤ ENNReal.ofReal (2 / a ^ N) := by
  have hset : MeasurableSet {z : ℝ × ℝ | a < |z.2 - z.1|} :=
    measurableSet_lt measurable_const (measurable_snd.sub measurable_fst).abs
  have hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / |z.2 - z.1|) * (ENNReal.ofReal (1 / |z.2 - z.1| ^ N) *
      {z : ℝ × ℝ | a < |z.2 - z.1|}.indicator (1 : ℝ × ℝ → ℝ≥0∞) z) :=
    measurable_w.mul ((by fun_prop : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / |z.2 - z.1| ^ N)).mul
      (measurable_one.indicator hset))
  unfold P
  rw [lintegral_prod _ hm.aemeasurable]
  have hx : ∀ x : ℝ, ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (1 / |y - x|) * (ENNReal.ofReal (1 / |y - x| ^ N) *
      {z : ℝ × ℝ | a < |z.2 - z.1|}.indicator 1 (x, y)) ≤ ENNReal.ofReal (2 / a ^ N) := by
    intro x
    calc _ ≤ ∫⁻ y, ENNReal.ofReal (1 / |y - x|) * (ENNReal.ofReal (1 / |y - x| ^ N) *
            {z : ℝ × ℝ | a < |z.2 - z.1|}.indicator 1 (x, y)) := lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ∫⁻ y, {u : ℝ | a < |u|}.indicator (fun u => ENNReal.ofReal (1 / |u| ^ (N + 1))) (y - x) := by
          refine lintegral_congr fun y => ?_
          by_cases h : a < |y - x|
          · have h1 : (x, y) ∈ {z : ℝ × ℝ | a < |z.2 - z.1|} := h
            have h2 : y - x ∈ {u : ℝ | a < |u|} := h
            rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply, mul_one,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1
            rw [one_div_mul_one_div, pow_succ']
          · have h1 : (x, y) ∉ {z : ℝ × ℝ | a < |z.2 - z.1|} := h
            have h2 : y - x ∉ {u : ℝ | a < |u|} := h
            rw [indicator_of_notMem h1, indicator_of_notMem h2, mul_zero, mul_zero]
      _ = ∫⁻ u, {u : ℝ | a < |u|}.indicator (fun u => ENNReal.ofReal (1 / |u| ^ (N + 1))) u :=
          lintegral_sub_right_eq_self _ x
      _ = ∫⁻ u in {u : ℝ | a < |u|}, ENNReal.ofReal (1 / |u| ^ (N + 1)) :=
          lintegral_indicator (measurableSet_lt measurable_const measurable_id.abs) _
      _ ≤ _ := lint_tail N hN a ha
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 / a ^ N) := lintegral_mono fun x => hx x
    _ = _ := by rw [setLIntegral_const]; simp

section reduction_B7a

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "dimV" => Module.finrank ℝ V

/-- The part of the functional over a ball, in the variables `y` and `h = x - y`. -/
noncomputable def Gk (ω : ℝ → ℝ) (f : V → ℝ) (p : V) (r : ℝ) (y h : V) : ℝ≥0∞ :=
  (Metric.ball p (2 * r)).indicator 1 y * ((Metric.ball p (2 * r)).indicator 1 (y + h) *
    ENNReal.ofReal (ω (|f (y + h) - f y| / ‖h‖)))

noncomputable def K (ω : ℝ → ℝ) (f : V → ℝ) (p : V) (r : ℝ) (h : V) : ℝ≥0∞ :=
  ∫⁻ y, Gk ω f p r y h

lemma measurable_Gk (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ) :
    Measurable fun z : V × V => Gk ω f p r z.1 z.2 := by
  unfold Gk
  have h1 : Measurable ((Metric.ball p (2 * r)).indicator (1 : V → ℝ≥0∞)) :=
    measurable_one.indicator measurableSet_ball
  refine (h1.comp measurable_fst).mul ((h1.comp (measurable_fst.add measurable_snd)).mul ?_)
  exact (hc.measurable.comp (((hf.comp (measurable_fst.add measurable_snd)).sub
    (hf.comp measurable_fst)).abs.div measurable_snd.norm)).ennreal_ofReal

lemma measurable_K (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ) :
    Measurable (K ω f p r) :=
  (measurable_Gk ω hc f hf p r).lintegral_prod_left'

lemma K_total (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ)
    (Ω : Set (V)) (hΩ : Metric.ball p (2 * r) ⊆ Ω) :
    ∫⁻ h, K ω f p r h * ENNReal.ofReal (1 / ‖h‖ ^ dimV) ≤ functional dimV ω Ω f := by
  have hG := measurable_Gk ω hc f hf p r
  have hm : Measurable fun z : V × V => Gk ω f p r z.2 z.1 * ENNReal.ofReal (1 / ‖z.1‖ ^ dimV) :=
    (hG.comp measurable_swap).mul (by fun_prop)
  have hslice : ∀ h : V, Measurable fun y => Gk ω f p r y h := fun h =>
    hG.comp (by fun_prop : Measurable fun y : V => (y, h))
  calc ∫⁻ h, K ω f p r h * ENNReal.ofReal (1 / ‖h‖ ^ dimV)
      = ∫⁻ h, ∫⁻ y, Gk ω f p r y h * ENNReal.ofReal (1 / ‖h‖ ^ dimV) := by
        refine lintegral_congr fun h => ?_
        rw [lintegral_mul_const _ (hslice h)]
        rfl
    _ = ∫⁻ y, ∫⁻ h, Gk ω f p r y h * ENNReal.ofReal (1 / ‖h‖ ^ dimV) :=
        lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ y, (Metric.ball p (2 * r)).indicator (fun y => ∫⁻ x in Metric.ball p (2 * r),
          ENNReal.ofReal (ω (|f y - f x| / ‖y - x‖) / ‖y - x‖ ^ dimV)) y := by
        refine lintegral_mono fun y => ?_
        by_cases hy : y ∈ Metric.ball p (2 * r)
        · rw [indicator_of_mem hy, ← lintegral_indicator measurableSet_ball,
            ← lintegral_sub_right_eq_self (fun h => Gk ω f p r y h * ENNReal.ofReal (1 / ‖h‖ ^ dimV)) y]
          refine lintegral_mono fun x => ?_
          have hxy : y + (x - y) = x := by abel
          simp only [Gk, hxy]
          by_cases hx : x ∈ Metric.ball p (2 * r)
          · rw [indicator_of_mem hy, indicator_of_mem hx, indicator_of_mem hx]
            simp only [Pi.one_apply, one_mul]
            rw [← ENNReal.ofReal_mul' (by positivity), abs_sub_comm (f x), norm_sub_rev x, mul_one_div]
          · rw [indicator_of_notMem hx]
            simp
        · simp [Gk, indicator_of_notMem hy]
    _ = ∫⁻ y in Metric.ball p (2 * r), ∫⁻ x in Metric.ball p (2 * r),
          ENNReal.ofReal (ω (|f y - f x| / ‖y - x‖) / ‖y - x‖ ^ dimV) :=
        lintegral_indicator measurableSet_ball _
    _ ≤ functional dimV ω Ω f := by
        unfold functional
        exact lintegral_mono' (Measure.restrict_mono hΩ le_rfl)
          fun y => lintegral_mono' (Measure.restrict_mono hΩ le_rfl) le_rfl

/-- The one-dimensional functional of `t ↦ f (x + t v)`. -/
noncomputable def J (ω : ℝ → ℝ) (f : V → ℝ) (v x : V) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖)) ∂Φ

lemma measurable_J0 (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) :
    Measurable fun y : (ℝ × ℝ) × (V × V) =>
      ENNReal.ofReal (ω (|dq (fun t => f (y.2.2 + t • y.2.1)) y.1| / ‖y.2.1‖)) := by
  have h2 : Measurable fun y : (ℝ × ℝ) × (V × V) => f (y.2.2 + y.1.2 • y.2.1) :=
    hf.comp (by fun_prop)
  have h1 : Measurable fun y : (ℝ × ℝ) × (V × V) => f (y.2.2 + y.1.1 • y.2.1) :=
    hf.comp (by fun_prop)
  have hd : Measurable fun y : (ℝ × ℝ) × (V × V) => y.1.2 - y.1.1 := by fun_prop
  have hn : Measurable fun y : (ℝ × ℝ) × (V × V) => ‖y.2.1‖ := by fun_prop
  exact (hc.measurable.comp ((((h2.sub h1).div hd).abs).div hn)).ennreal_ofReal

lemma measurable_J (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) :
    Measurable fun y : V × V => J ω f y.1 y.2 :=
  (measurable_J0 ω hc f hf).lintegral_prod_left'

/-- For a fixed pair of parameters, the integral over all lines is controlled by `K`. -/
lemma slice_bound (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ)
    (z : ℝ × ℝ) (hz1 : z.1 ∈ Ioo (0 : ℝ) 1) (hz2 : z.2 ∈ Ioo (0 : ℝ) 1) (hne : z.1 ≠ z.2) :
    ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r,
        ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))
      ≤ ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV) *
        ∫⁻ h, {h : V | ‖h‖ / r < |z.2 - z.1|}.indicator (K ω f p r) h := by
  set k := z.2 - z.1 with hk
  have hk0 : k ≠ 0 := sub_ne_zero.2 hne.symm
  have hka : 0 < |k| := abs_pos.2 hk0
  rcases le_or_gt r 0 with hr | hr
  · rw [Metric.ball_eq_empty.2 hr]; simp
  have hset : MeasurableSet {h : V | ‖h‖ / r < |k|} :=
    measurableSet_lt (by fun_prop) measurable_const
  have hKm := measurable_K ω hc f hf p r
  have hmg : Measurable ({h : V | ‖h‖ / r < |k|}.indicator (K ω f p r)) := hKm.indicator hset
  have hstep : ∀ v ∈ Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r,
      ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))
      ≤ {h : V | ‖h‖ / r < |k|}.indicator (K ω f p r) (k • v) := by
    intro v hv
    have hv' : ‖v‖ < r := by simpa using hv
    have hmem : k • v ∈ {h : V | ‖h‖ / r < |k|} := by
      have : ‖k • v‖ / r < |k| := by
        rw [norm_smul, Real.norm_eq_abs, div_lt_iff₀ hr]
        exact mul_lt_mul_of_pos_left hv' hka
      exact this
    rw [indicator_of_mem hmem]
    unfold K
    rw [← lintegral_add_right_eq_self (fun y => Gk ω f p r y (k • v)) (z.1 • v)]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_le_self (s := Metric.ball p r)) le_rfl)
    refine setLIntegral_mono' measurableSet_ball fun x hx => ?_
    have hx' : dist x p < r := hx
    have hball : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • v ∈ Metric.ball p (2 * r) := by
      intro t ht
      have : dist (x + t • v) p ≤ dist x p + ‖t • v‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖x + t • v - p‖ = ‖(x - p) + t • v‖ := by congr 1; abel
          _ ≤ _ := norm_add_le _ _
      have h2 : ‖t • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
      rw [Metric.mem_ball]; linarith
    have hend : x + z.1 • v + k • v = x + z.2 • v := by
      rw [add_assoc, ← add_smul, hk]; congr 2; ring
    simp only [Gk, hend]
    rw [indicator_of_mem (hball _ hz1), indicator_of_mem (hball _ hz2)]
    simp only [Pi.one_apply, one_mul]
    refine le_of_eq ?_
    congr 2
    unfold dq
    rw [norm_smul, Real.norm_eq_abs, abs_div, div_div]
  calc _ ≤ ∫⁻ v in Metric.ball (0 : V) r, {h : V | ‖h‖ / r < |k|}.indicator (K ω f p r) (k • v) :=
        setLIntegral_mono' measurableSet_ball hstep
    _ ≤ ∫⁻ v, {h : V | ‖h‖ / r < |k|}.indicator (K ω f p r) (k • v) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ∫⁻ h, {h : V | ‖h‖ / r < |k|}.indicator (K ω f p r) h ∂(Measure.map (k • ·) (volume : Measure (V))) := by
        rw [lintegral_map hmg (by fun_prop)]
    _ = _ := by
        rw [Measure.map_addHaar_smul _ hk0, lintegral_smul_measure, smul_eq_mul]
        congr 2
        rw [abs_inv, abs_pow, one_div]

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
/-- Tonelli, rearranged for later use. -/
lemma tonelli3 {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) (ν : Measure Y) (π : Measure Z) [SFinite μ] [SFinite ν] [SFinite π]
    (w : Z → ℝ≥0∞) (hw : Measurable w) (hwt : ∀ z, w z ≠ ∞) (F : Z → X → Y → ℝ≥0∞)
    (hF : Measurable fun q : Z × (X × Y) => F q.1 q.2.1 q.2.2) :
    ∫⁻ x, ∫⁻ y, ∫⁻ z, w z * F z x y ∂π ∂ν ∂μ = ∫⁻ z, w z * ∫⁻ x, ∫⁻ y, F z x y ∂ν ∂μ ∂π := by
  have hG : Measurable fun q : Z × (X × Y) => w q.1 * F q.1 q.2.1 q.2.2 := (hw.comp measurable_fst).mul hF
  have h1 : ∫⁻ x, ∫⁻ y, ∫⁻ z, w z * F z x y ∂π ∂ν ∂μ
      = ∫⁻ q : X × Y, ∫⁻ z, w z * F z q.1 q.2 ∂π ∂(μ.prod ν) :=
    (lintegral_prod (fun q : X × Y => ∫⁻ z, w z * F z q.1 q.2 ∂π) (hG.lintegral_prod_left').aemeasurable).symm
  have h2 : ∫⁻ q : X × Y, ∫⁻ z, w z * F z q.1 q.2 ∂π ∂(μ.prod ν)
      = ∫⁻ z, ∫⁻ q : X × Y, w z * F z q.1 q.2 ∂(μ.prod ν) ∂π :=
    lintegral_lintegral_swap (hG.comp measurable_swap).aemeasurable
  rw [h1, h2]
  refine lintegral_congr fun z => ?_
  rw [lintegral_const_mul' _ _ (hwt z)]
  congr 1
  exact lintegral_prod (fun q : X × Y => F z q.1 q.2)
    (hF.comp (measurable_const.prodMk measurable_id)).aemeasurable

end reduction_B7a

section reduction_B7b

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "dimV" => Module.finrank ℝ V

lemma measurable_J1 (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (v x : V) :
    Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖)) := by
  have hφ : Measurable fun t : ℝ => f (x + t • v) := hf.comp (by fun_prop)
  exact (hc.measurable.comp ((measurable_dq hφ).abs.div_const _)).ennreal_ofReal

lemma J_unfold (ω : ℝ → ℝ) (f : V → ℝ) (v x : V)
    (hm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))) :
    J ω f v x = ∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) *
      ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖)) ∂P := by
  have h := lint_Φ (fun z : ℝ × ℝ => ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))) hm
  exact h

lemma J_rewrite (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ) :
    ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, J ω f v x
      = ∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) *
        (∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r,
          ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))) ∂P := by
  have hJ0 := measurable_J0 ω hc f hf
  have h1 : ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, J ω f v x
      = ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, (∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) *
      ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖)) ∂P) :=
    lintegral_congr fun v => lintegral_congr fun x => J_unfold ω f v x (measurable_J1 ω hc f hf v x)
  rw [h1]
  have h2 := tonelli3 (volume.restrict (Metric.ball (0 : V) r)) (volume.restrict (Metric.ball p r)) P
    (fun z : ℝ × ℝ => ENNReal.ofReal (1 / |z.2 - z.1|)) measurable_w
    (fun _ => ENNReal.ofReal_ne_top)
    (fun (z : ℝ × ℝ) (v x : V) => ENNReal.ofReal (ω (|dq (fun t => f (x + t • v)) z| / ‖v‖))) hJ0
  exact h2

lemma J_total (hN : 1 ≤ dimV) (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ)
    (hr : 0 < r) :
    ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, J ω f v x
      ≤ ENNReal.ofReal (2 * r ^ dimV) * ∫⁻ h, K ω f p r h * ENNReal.ofReal (1 / ‖h‖ ^ dimV) := by
  have hKm := measurable_K ω hc f hf p r
  have hset : MeasurableSet {y : (ℝ × ℝ) × V | ‖y.2‖ / r < |y.1.2 - y.1.1|} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [J_rewrite ω hc f hf p r]
  have hdiag : ∀ᵐ z ∂P, z.1 ≠ z.2 := by
    have hd : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
    rw [ae_iff]
    have hs : {z : ℝ × ℝ | ¬ z.1 ≠ z.2} = {z : ℝ × ℝ | z.1 = z.2} := by ext z; simp
    rw [hs]
    unfold P
    rw [Measure.measure_prod_null hd]
    refine ae_of_all _ fun x => ?_
    have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} ⊆ {x} := by
      intro y hy
      have : x = y := hy
      simp [this]
    exact measure_mono_null this (by simp)
  calc _ ≤ ∫⁻ z, ENNReal.ofReal (1 / |z.2 - z.1|) * (ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV) *
        ∫⁻ h, {h : V | ‖h‖ / r < |z.2 - z.1|}.indicator (K ω f p r) h) ∂P := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_P, hdiag] with z hz hne
        gcongr
        exact slice_bound ω hc f hf p r z hz.1 hz.2 hne
    _ = ∫⁻ z, (∫⁻ h, K ω f p r h * (ENNReal.ofReal (1 / |z.2 - z.1|) * (ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV) *
        {z : ℝ × ℝ | ‖h‖ / r < |z.2 - z.1|}.indicator 1 z))) ∂P := by
        refine lintegral_congr fun z => ?_
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun h => ?_
        by_cases hh : ‖h‖ / r < |z.2 - z.1|
        · have h1 : h ∈ {h : V | ‖h‖ / r < |z.2 - z.1|} := hh
          have h2 : z ∈ {z : ℝ × ℝ | ‖h‖ / r < |z.2 - z.1|} := hh
          rw [indicator_of_mem h1, indicator_of_mem h2, Pi.one_apply]
          ring
        · have h1 : h ∉ {h : V | ‖h‖ / r < |z.2 - z.1|} := hh
          have h2 : z ∉ {z : ℝ × ℝ | ‖h‖ / r < |z.2 - z.1|} := hh
          rw [indicator_of_notMem h1, indicator_of_notMem h2]
          ring
    _ = ∫⁻ h, ∫⁻ z, K ω f p r h * (ENNReal.ofReal (1 / |z.2 - z.1|) * (ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV) *
        {z : ℝ × ℝ | ‖h‖ / r < |z.2 - z.1|}.indicator 1 z)) ∂P := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        refine (hKm.comp measurable_snd).mul ((measurable_w.comp measurable_fst).mul
          ((by fun_prop : Measurable fun y : (ℝ × ℝ) × V => ENNReal.ofReal (1 / |y.1.2 - y.1.1| ^ dimV)).mul ?_))
        exact (measurable_one (α := ℝ≥0∞)).indicator hset
    _ ≤ ∫⁻ h, ENNReal.ofReal (2 * r ^ dimV) * (K ω f p r h * ENNReal.ofReal (1 / ‖h‖ ^ dimV)) := by
        refine lintegral_mono_ae ?_
        have hne : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
        have h0 : ∀ᵐ h : V, h ≠ 0 := by
          rw [ae_iff]; simp
        filter_upwards [h0] with h hh
        have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
        have hsm : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (1 / |z.2 - z.1|) *
            (ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV) *
              {z : ℝ × ℝ | ‖h‖ / r < |z.2 - z.1|}.indicator (1 : ℝ × ℝ → ℝ≥0∞) z) := by
          refine measurable_w.mul ((by fun_prop : Measurable fun z : ℝ × ℝ =>
            ENNReal.ofReal (1 / |z.2 - z.1| ^ dimV)).mul (measurable_one.indicator ?_))
          exact measurableSet_lt measurable_const (measurable_snd.sub measurable_fst).abs
        rw [lintegral_const_mul _ hsm]
        calc _ ≤ K ω f p r h * ENNReal.ofReal (2 / (‖h‖ / r) ^ dimV) := by
              gcongr
              exact inner_tail _ hN (‖h‖ / r) (by positivity)
          _ = _ := by
              have : 2 / (‖h‖ / r) ^ dimV = 2 * r ^ dimV * (1 / ‖h‖ ^ dimV) := by
                rw [div_pow]; field_simp
              rw [this, ENNReal.ofReal_mul (by positivity)]
              ring
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end reduction_B7b

instance : IsProbabilityMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩

instance : IsProbabilityMeasure P := by unfold P; infer_instance

lemma ae_P_ne : ∀ᵐ z ∂P, z.1 ≠ z.2 := by
  have hd : MeasurableSet {z : ℝ × ℝ | z.1 = z.2} := measurableSet_eq_fun measurable_fst measurable_snd
  rw [ae_iff]
  have hs : {z : ℝ × ℝ | ¬ z.1 ≠ z.2} = {z : ℝ × ℝ | z.1 = z.2} := by ext z; simp
  rw [hs]
  unfold P
  rw [Measure.measure_prod_null hd]
  refine ae_of_all _ fun x => ?_
  have : Prod.mk x ⁻¹' {z : ℝ × ℝ | z.1 = z.2} ⊆ {x} := by
    intro y hy
    have : x = y := hy
    simp [this]
  exact measure_mono_null this (by simp)

section reduction_B8

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

local notation "dimV" => Module.finrank ℝ V

lemma measurable_J_left (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ) :
    Measurable fun v : V => ∫⁻ x in Metric.ball p r, J ω f v x :=
  (measurable_J ω hc f hf).lintegral_prod_right'

lemma measurable_J_right (ω : ℝ → ℝ) (hc : Continuous ω) (f : V → ℝ) (hf : Measurable f) (v : V) :
    Measurable fun x : V => J ω f v x :=
  (measurable_J ω hc f hf).of_uncurry_left

lemma measurable_seg (f : V → ℝ) (hf : Measurable f) (v : V) :
    Measurable fun y : V × ℝ => ‖f (y.1 + y.2 • v)‖ₑ :=
  (hf.comp (by fun_prop : Measurable fun y : V × ℝ => y.1 + y.2 • v)).eNorm

lemma seg_integrable (f : V → ℝ) (hf : Measurable f) (p : V) (r : ℝ) (v : V) (hv : ‖v‖ < r) :
    ∫⁻ x in Metric.ball p r, ∫⁻ t in Ioo (0 : ℝ) 1, ‖f (x + t • v)‖ₑ
      ≤ ∫⁻ y in Metric.ball p (2 * r), ‖f y‖ₑ := by
  rw [lintegral_lintegral_swap (measurable_seg f hf v).aemeasurable]
  have hb : ∀ t ∈ Ioo (0 : ℝ) 1, ∫⁻ x in Metric.ball p r, ‖f (x + t • v)‖ₑ
      ≤ ∫⁻ y in Metric.ball p (2 * r), ‖f y‖ₑ := by
    intro t ht
    rw [← lintegral_indicator (measurableSet_ball (x := p) (ε := 2 * r)),
      ← lintegral_add_right_eq_self (μ := (volume : Measure V))
        ((Metric.ball p (2 * r)).indicator fun y => ‖f y‖ₑ) (t • v),
      ← lintegral_indicator measurableSet_ball]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ Metric.ball p r
    · have hmem : x + t • v ∈ Metric.ball p (2 * r) := by
        have hx' : dist x p < r := hx
        have h1 : dist (x + t • v) p ≤ dist x p + ‖t • v‖ := by
          rw [dist_eq_norm, dist_eq_norm]
          calc ‖x + t • v - p‖ = ‖(x - p) + t • v‖ := by congr 1; abel
            _ ≤ _ := norm_add_le _ _
        have h2 : ‖t • v‖ ≤ ‖v‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
          exact mul_le_of_le_one_left (norm_nonneg v) ht.2.le
        rw [Metric.mem_ball]; linarith
      rw [indicator_of_mem hx, indicator_of_mem hmem]
    · rw [indicator_of_notMem hx]; exact zero_le
  calc _ ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ∫⁻ y in Metric.ball p (2 * r), ‖f y‖ₑ :=
        setLIntegral_mono' measurableSet_Ioo hb
    _ = _ := by rw [setLIntegral_const]; simp

lemma seg_const (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t)
    (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞) (f : V → ℝ) (hf : Measurable f)
    (v x : V) (hv : 0 < ‖v‖) (hx1 : J ω f v x ≠ ∞)
    (hx2 : ∫⁻ t in Ioo (0 : ℝ) 1, ‖f (x + t • v)‖ₑ < ∞) :
    ∃ c, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), f (x + t • v) = c := by
  have hφ : Measurable fun t : ℝ => f (x + t • v) := hf.comp (by fun_prop)
  have hint : IntegrableOn (fun t : ℝ => f (x + t • v)) (Ioo 0 1) := ⟨hφ.aestronglyMeasurable, hx2⟩
  have hc' : Continuous fun u : ℝ => ω (u / ‖v‖) := hc.comp (by fun_prop)
  have hpos' : ∀ t : ℝ, 0 < t → 0 < ω (t / ‖v‖) := fun t ht => hpos _ (by positivity)
  unfold J at hx1
  exact oneD (fun u => ω (u / ‖v‖)) hc' hpos' (div_scale ω hc hdiv ‖v‖ hv) (fun t => f (x + t • v)) hφ hint hx1

/-- On almost every segment `f` is almost everywhere constant. -/
lemma ae_segment (hN : 1 ≤ dimV) (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t)
    (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞) (f : V → ℝ) (hf : Measurable f)
    (p : V) (r : ℝ) (hr : 0 < r) (Ω : Set V) (hΩ : Metric.ball p (2 * r) ⊆ Ω)
    (hint : IntegrableOn f (Metric.ball p (2 * r))) (hfin : functional dimV ω Ω f ≠ ∞) :
    ∀ᵐ v ∂((volume : Measure V).restrict (Metric.ball 0 r)),
      ∀ᵐ x ∂((volume : Measure V).restrict (Metric.ball p r)),
        ∃ c, ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)), f (x + t • v) = c := by
  have hJfin : ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, J ω f v x ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (J_total hN ω hc f hf p r hr)
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hfin (K_total ω hc f hf p r Ω hΩ))
  have hne : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have h0 : ∀ᵐ v : V, v ≠ 0 := by
    rw [ae_iff]; simp
  have h1 := ae_lt_top (measurable_J_left ω hc f hf p r) hJfin
  have h2 : ∀ᵐ v ∂((volume : Measure V).restrict (Metric.ball 0 r)), v ∈ Metric.ball (0 : V) r :=
    ae_restrict_mem measurableSet_ball
  have h3 : ∀ᵐ v ∂((volume : Measure V).restrict (Metric.ball 0 r)), v ≠ 0 := ae_restrict_of_ae h0
  filter_upwards [h1, h2, h3] with v hv hvr hv0
  have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hvr' : ‖v‖ < r := by simpa using hvr
  have hI : ∫⁻ x in Metric.ball p r, ∫⁻ t in Ioo (0 : ℝ) 1, ‖f (x + t • v)‖ₑ ≠ ∞ :=
    ne_top_of_le_ne_top hint.2.ne (seg_integrable f hf p r v hvr')
  have h4 := ae_lt_top (measurable_J_right ω hc f hf v) hv.ne
  have h5 := ae_lt_top ((measurable_seg f hf v).lintegral_prod_right'
    (ν := volume.restrict (Ioo (0 : ℝ) 1))) hI
  filter_upwards [h4, h5] with x hx1 hx2
  exact seg_const ω hc hpos hdiv f hf v x hvn hx1.ne hx2

/-- `f` is almost everywhere constant near `p`. -/
lemma local_const (hN : 1 ≤ dimV) (ω : ℝ → ℝ) (hc : Continuous ω) (hpos : ∀ t, 0 < t → 0 < ω t)
    (hdiv : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞) (f : V → ℝ) (hf : Measurable f)
    (p : V) (r : ℝ) (hr : 0 < r) (Ω : Set V) (hΩ : Metric.ball p (2 * r) ⊆ Ω)
    (hint : IntegrableOn f (Metric.ball p (2 * r))) (hfin : functional dimV ω Ω f ≠ ∞) :
    ∃ c ρ : ℝ, 0 < ρ ∧ ρ ≤ r ∧ volume (Metric.ball p ρ ∩ {x | f x ≠ c}) = 0 := by
  have hseg := ae_segment hN ω hc hpos hdiv f hf p r hr Ω hΩ hint hfin
  have hbadm : MeasurableSet {q : (ℝ × ℝ) × (V × V) | f (q.2.2 + q.1.1 • q.2.1) ≠ f (q.2.2 + q.1.2 • q.2.1)} := by
    have h1 : Measurable fun q : (ℝ × ℝ) × (V × V) => f (q.2.2 + q.1.1 • q.2.1) := hf.comp (by fun_prop)
    have h2 : Measurable fun q : (ℝ × ℝ) × (V × V) => f (q.2.2 + q.1.2 • q.2.1) := hf.comp (by fun_prop)
    exact (measurableSet_eq_fun h1 h2).compl
  set bad : ℝ × ℝ → V → V → ℝ≥0∞ := fun z v x =>
    {q : (ℝ × ℝ) × (V × V) | f (q.2.2 + q.1.1 • q.2.1) ≠ f (q.2.2 + q.1.2 • q.2.1)}.indicator 1 (z, (v, x)) with hbad
  have hbm : Measurable fun q : (ℝ × ℝ) × (V × V) => bad q.1 q.2.1 q.2.2 :=
    (measurable_one (α := ℝ≥0∞)).indicator hbadm
  have hzero : ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, (∫⁻ z, 1 * bad z v x ∂P) = 0 := by
    rw [← lintegral_zero (μ := (volume : Measure V).restrict (Metric.ball 0 r))]
    refine lintegral_congr_ae ?_
    filter_upwards [hseg] with v hv
    rw [← lintegral_zero (μ := (volume : Measure V).restrict (Metric.ball p r))]
    refine lintegral_congr_ae ?_
    filter_upwards [hv] with x hx
    obtain ⟨c, hcx⟩ := hx
    rw [← lintegral_zero (μ := P)]
    refine lintegral_congr_ae ?_
    have h1 : ∀ᵐ z ∂P, f (x + z.1 • v) = c := by
      unfold P
      exact Measure.quasiMeasurePreserving_fst.ae hcx
    have h2 : ∀ᵐ z ∂P, f (x + z.2 • v) = c := by
      unfold P
      exact Measure.quasiMeasurePreserving_snd.ae hcx
    filter_upwards [h1, h2] with z hz1 hz2
    rw [one_mul]
    have : ((z, (v, x)) : (ℝ × ℝ) × (V × V)) ∉
        {q : (ℝ × ℝ) × (V × V) | f (q.2.2 + q.1.1 • q.2.1) ≠ f (q.2.2 + q.1.2 • q.2.1)} := by
      intro h
      exact h (hz1.trans hz2.symm)
    exact indicator_of_notMem this _
  have hT := tonelli3 ((volume : Measure V).restrict (Metric.ball 0 r))
    ((volume : Measure V).restrict (Metric.ball p r)) P (fun _ => 1) measurable_const
    (fun _ => ENNReal.one_ne_top) bad hbm
  rw [hzero] at hT
  have hm2 : Measurable fun z : ℝ × ℝ => 1 * ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, bad z v x := by
    refine measurable_const.mul ?_
    have h3 : Measurable fun q : (ℝ × ℝ) × V => ∫⁻ x in Metric.ball p r, bad q.1 q.2 x := by
      have : Measurable fun q : ((ℝ × ℝ) × V) × V => bad q.1.1 q.1.2 q.2 :=
        hbm.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
      exact this.lintegral_prod_right'
    exact h3.lintegral_prod_right'
  have hae := (lintegral_eq_zero_iff hm2).1 hT.symm
  obtain ⟨z, hz, hzne, hzI⟩ := (hae.and (ae_P_ne.and ae_P)).exists
  set s := z.1 with hs
  set t := z.2 with ht
  set k := t - s with hk
  have hk0 : k ≠ 0 := sub_ne_zero.2 hzne.symm
  have hka : 0 < |k| := abs_pos.2 hk0
  have hk1 : |k| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hzI.1.1, hzI.1.2, hzI.2.1, hzI.2.2]
  have hz' : ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, bad z v x = 0 := by
    have : 1 * ∫⁻ v in Metric.ball (0 : V) r, ∫⁻ x in Metric.ball p r, bad z v x = 0 := hz
    rwa [one_mul] at this
  have hbz : Measurable fun q : V × V => bad z q.1 q.2 := hbm.comp (measurable_const.prodMk measurable_id)
  have hv1 := (lintegral_eq_zero_iff hbz.lintegral_prod_right').1 hz'
  -- pass to the variables `y = x + s v` and `v`
  have hstep : ∀ᵐ v ∂((volume : Measure V).restrict (Metric.ball 0 (r / 2))),
      ∀ᵐ y ∂((volume : Measure V).restrict (Metric.ball p (r / 2))), f y = f (y + k • v) := by
    have hsub : Metric.ball (0 : V) (r / 2) ⊆ Metric.ball 0 r := Metric.ball_subset_ball (by linarith)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hv1, ae_restrict_mem measurableSet_ball] with v hv hvr
    have hvr' : ‖v‖ < r / 2 := by simpa using hvr
    have hx := (lintegral_eq_zero_iff (hbz.comp (measurable_const.prodMk measurable_id))).1 hv
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball] at hx
    rw [ae_restrict_iff' measurableSet_ball]
    have hq := (measurePreserving_sub_right (volume : Measure V) (s • v)).quasiMeasurePreserving
    filter_upwards [hq.ae hx] with y hy hyb
    have hyb' : dist y p < r / 2 := hyb
    have hmem : y - s • v ∈ Metric.ball p r := by
      have h1 : dist (y - s • v) p ≤ dist y p + ‖s • v‖ := by
        rw [dist_eq_norm, dist_eq_norm]
        calc ‖y - s • v - p‖ = ‖(y - p) - s • v‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have h2 : ‖s • v‖ ≤ ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hzI.1.1]
        exact mul_le_of_le_one_left (norm_nonneg v) hzI.1.2.le
      rw [Metric.mem_ball]; linarith
    have h3 := hy hmem
    by_contra hcon
    have hin : ((z, (v, y - s • v)) : (ℝ × ℝ) × (V × V)) ∈
        {q : (ℝ × ℝ) × (V × V) | f (q.2.2 + q.1.1 • q.2.1) ≠ f (q.2.2 + q.1.2 • q.2.1)} := by
      have e1 : y - s • v + s • v = y := by abel
      have e2 : y - s • v + t • v = y + k • v := by rw [hk, sub_smul]; abel
      have : f (y - s • v + s • v) ≠ f (y - s • v + t • v) := by rw [e1, e2]; exact hcon
      exact this
    have h4 : bad z v (y - s • v) = 1 := by
      rw [hbad]
      exact indicator_of_mem hin _
    have h5 : bad z v (y - s • v) = 0 := h3
    rw [h4] at h5
    exact one_ne_zero h5
  have hcommset : MeasurableSet {q : V × V | f q.2 = f (q.2 + k • q.1)} :=
    measurableSet_eq_fun (hf.comp measurable_snd) (hf.comp (by fun_prop))
  have hcomm := (Measure.ae_ae_comm (μ := (volume : Measure V).restrict (Metric.ball 0 (r / 2)))
    (ν := (volume : Measure V).restrict (Metric.ball p (r / 2))) (p := fun v y => f y = f (y + k • v)) hcommset).1 hstep
  set ρ := |k| * r / 4 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρr : ρ ≤ r / 4 := by rw [hρ]; nlinarith
  have hsubρ : Metric.ball p ρ ⊆ Metric.ball p (r / 2) := Metric.ball_subset_ball (by linarith)
  have hne0 : (volume : Measure V).restrict (Metric.ball p ρ) ≠ 0 := by
    rw [Ne, Measure.restrict_eq_zero]
    exact (Metric.measure_ball_pos volume p hρ0).ne'
  have hnb : NeBot (ae ((volume : Measure V).restrict (Metric.ball p ρ))) := ae_neBot.2 hne0
  obtain ⟨y₀, hy₀, hy₀b⟩ := ((ae_restrict_of_ae_restrict_of_subset hsubρ hcomm).and
    (ae_restrict_mem measurableSet_ball)).exists
  have hy₀' : dist y₀ p < ρ := hy₀b
  refine ⟨f y₀, ρ, hρ0, by linarith, ?_⟩
  rw [ae_restrict_iff' measurableSet_ball, ae_iff] at hy₀
  have hnull1 := Measure.addHaar_preimage_smul (volume : Measure V) (inv_ne_zero hk0)
    {v | ¬ (v ∈ Metric.ball (0 : V) (r / 2) → f y₀ = f (y₀ + k • v))}
  rw [hy₀, mul_zero] at hnull1
  have hnull2 := (measurePreserving_sub_right (volume : Measure V) y₀).quasiMeasurePreserving.preimage_null hnull1
  refine measure_mono_null ?_ hnull2
  rintro x ⟨hxb, hxc⟩
  have hxb' : dist x p < ρ := hxb
  have hxc' : f x ≠ f y₀ := hxc
  have hgoal : ¬ (k⁻¹ • (x - y₀) ∈ Metric.ball (0 : V) (r / 2) → f y₀ = f (y₀ + k • (k⁻¹ • (x - y₀)))) := by
    intro h
    have hmem : k⁻¹ • (x - y₀) ∈ Metric.ball (0 : V) (r / 2) := by
      rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_eq_abs, inv_mul_lt_iff₀ hka, ← dist_eq_norm]
      have := dist_triangle_right x y₀ p
      have h4 : |k| * (r / 2) = 2 * ρ := by rw [hρ]; ring
      rw [h4]; linarith
    have h5 := h hmem
    rw [smul_inv_smul₀ hk0] at h5
    have e : y₀ + (x - y₀) = x := by abel
    rw [e] at h5
    exact hxc' h5.symm
  exact hgoal

/-- Local constancy on a connected open set gives constancy. -/
lemma global_const (f : V → ℝ) (Ω : Set V) (hconn : IsPreconnected Ω)
    (hloc : ∀ p ∈ Ω, ∃ c ρ : ℝ, 0 < ρ ∧ Metric.ball p ρ ⊆ Ω ∧ volume (Metric.ball p ρ ∩ {x | f x ≠ c}) = 0) :
    ∃ c, volume (Ω ∩ {x | f x ≠ c}) = 0 := by
  rcases Ω.eq_empty_or_nonempty with hE | ⟨p₀, hp₀⟩
  · exact ⟨0, by rw [hE]; simp⟩
  obtain ⟨c, ρ₀, hρ₀, hsub₀, h₀⟩ := hloc p₀ hp₀
  set A : Set V := {p | ∃ ρ : ℝ, 0 < ρ ∧ volume (Metric.ball p ρ ∩ {x | f x ≠ c}) = 0} with hA
  set B : Set V := {p | ∃ c' ρ : ℝ, c' ≠ c ∧ 0 < ρ ∧ volume (Metric.ball p ρ ∩ {x | f x ≠ c'}) = 0} with hB
  have hshrink : ∀ (p q : V) (ρ c' : ℝ), dist q p < ρ / 2 → volume (Metric.ball p ρ ∩ {x | f x ≠ c'}) = 0 →
      volume (Metric.ball q (ρ / 2) ∩ {x | f x ≠ c'}) = 0 := by
    intro p q ρ c' hq h
    refine measure_mono_null (inter_subset_inter_left _ (Metric.ball_subset_ball' ?_)) h
    linarith
  have hAo : IsOpen A := by
    rw [Metric.isOpen_iff]
    rintro p ⟨ρ, hρ, h⟩
    exact ⟨ρ / 2, by positivity, fun q hq => ⟨ρ / 2, by positivity, hshrink p q ρ c hq h⟩⟩
  have hBo : IsOpen B := by
    rw [Metric.isOpen_iff]
    rintro p ⟨c', ρ, hc', hρ, h⟩
    exact ⟨ρ / 2, by positivity, fun q hq => ⟨c', ρ / 2, hc', by positivity, hshrink p q ρ c' hq h⟩⟩
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro p ⟨ρ, hρ, h⟩ ⟨c', ρ', hc', hρ', h'⟩
    have hpos := Metric.measure_ball_pos (volume : Measure V) p (lt_min hρ hρ')
    refine hpos.ne' (measure_mono_null ?_ (measure_union_null h h'))
    intro x hx
    have hx1 : x ∈ Metric.ball p ρ := Metric.ball_subset_ball (min_le_left _ _) hx
    have hx2 : x ∈ Metric.ball p ρ' := Metric.ball_subset_ball (min_le_right _ _) hx
    by_cases hfx : f x = c
    · exact Or.inr ⟨hx2, fun h => hc' (h.symm.trans hfx)⟩
    · exact Or.inl ⟨hx1, hfx⟩
  have hcov : Ω ⊆ A ∪ B := by
    intro p hp
    obtain ⟨c', ρ, hρ, -, h⟩ := hloc p hp
    by_cases hcc : c' = c
    · exact Or.inl ⟨ρ, hρ, hcc ▸ h⟩
    · exact Or.inr ⟨c', ρ, hcc, hρ, h⟩
  have hΩA : Ω ⊆ A := hconn.subset_left_of_subset_union hAo hBo hdisj hcov ⟨p₀, hp₀, ρ₀, hρ₀, h₀⟩
  refine ⟨c, measure_null_of_locally_null _ fun p hp => ?_⟩
  obtain ⟨ρ, hρ, h⟩ := hΩA hp.1
  refine ⟨Metric.ball p ρ ∩ (Ω ∩ {x | f x ≠ c}), ?_, measure_mono_null ?_ h⟩
  · exact inter_mem (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hρ)) self_mem_nhdsWithin
  · exact fun x hx => ⟨hx.1, hx.2.2⟩

end reduction_B8

/-- The class `W` of the source: continuous `ω : [0, ∞) → [0, ∞)` with `ω(0) = 0` and `ω(t) > 0` for
`t > 0`. (Values at negative arguments are irrelevant.) -/
structure IsW (ω : ℝ → ℝ) : Prop where
  cont : ContinuousOn ω (Ici 0)
  zero : ω 0 = 0
  pos : ∀ t, 0 < t → 0 < ω t

/-- The condition `∫_1^∞ ω(t)/t² dt = +∞`. -/
def Diverges (ω : ℝ → ℝ) : Prop := ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (ω t / t ^ 2) = ∞

/-- `ℝᴺ` with its Euclidean norm and Lebesgue measure. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

section abstract_space

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

lemma functional_congr_ω (N : ℕ) (ω ω' : ℝ → ℝ) (h : ∀ t, 0 ≤ t → ω t = ω' t) (Ω : Set V) (f : V → ℝ) :
    functional N ω Ω f = functional N ω' Ω f := by
  unfold functional
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  rw [h _ (by positivity)]

lemma functional_congr_f (N : ℕ) (ω : ℝ → ℝ) (Ω : Set V) (f f' : V → ℝ)
    (h : f =ᵐ[volume.restrict Ω] f') : functional N ω Ω f = functional N ω Ω f' := by
  unfold functional
  refine lintegral_congr_ae ?_
  filter_upwards [h] with x hx
  refine lintegral_congr_ae ?_
  filter_upwards [h] with y hy
  rw [hx, hy]

theorem main_measurable (hN : 1 ≤ Module.finrank ℝ V) (ω : ℝ → ℝ) (hc : Continuous ω)
    (hpos : ∀ t, 0 < t → 0 < ω t) (hdiv : Diverges ω) (Ω : Set V) (hconn : IsPreconnected Ω)
    (f : V → ℝ) (hf : Measurable f)
    (hloc : ∀ p ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball p (2 * r) ⊆ Ω ∧ IntegrableOn f (Metric.ball p (2 * r)))
    (hfin : functional (Module.finrank ℝ V) ω Ω f ≠ ∞) : ∃ c, volume (Ω ∩ {x | f x ≠ c}) = 0 := by
  refine global_const f Ω hconn fun p hp => ?_
  obtain ⟨r, hr, hsub, hint⟩ := hloc p hp
  obtain ⟨c, ρ, hρ, hρr, h⟩ := local_const hN ω hc hpos hdiv f hf p r hr Ω hsub hint hfin
  exact ⟨c, ρ, hρ, (Metric.ball_subset_ball (by linarith)).trans hsub, h⟩

theorem main_locallyIntegrable (ω : ℝ → ℝ) (hω : IsW ω) (hdiv : Diverges ω) (Ω : Set V) (hΩ : IsOpen Ω)
    (hconn : IsPreconnected Ω) (f : V → ℝ) (hf : LocallyIntegrableOn f Ω)
    (hfin : functional (Module.finrank ℝ V) ω Ω f < ∞) : ∃ c, ∀ᵐ x ∂(volume.restrict Ω), f x = c := by
  rcases Nat.eq_zero_or_pos (Module.finrank ℝ V) with h0 | hpos
  · have : Subsingleton V := Module.finrank_zero_iff.1 h0
    exact ⟨f 0, ae_of_all _ fun x => by rw [Subsingleton.elim x 0]⟩
  -- extend `ω` to a continuous function on the line
  set ω' : ℝ → ℝ := fun t => ω (max t 0) with hω'
  have hext : ∀ t, 0 ≤ t → ω t = ω' t := fun t ht => by rw [hω']; simp only [max_eq_left ht]
  have hc' : Continuous ω' := hω.cont.comp_continuous (by fun_prop) fun t => le_max_right t 0
  have hpos' : ∀ t, 0 < t → 0 < ω' t := fun t ht => by rw [← hext t ht.le]; exact hω.pos t ht
  have hdiv' : Diverges ω' := by
    unfold Diverges at hdiv ⊢
    rw [← hdiv]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [hext t (zero_le_one.trans (le_of_lt ht))]
  -- replace `f` by a measurable representative
  have hae : AEStronglyMeasurable f (volume.restrict Ω) := hf.aestronglyMeasurable
  set f' := hae.mk f with hf'
  have hff' : f =ᵐ[volume.restrict Ω] f' := hae.ae_eq_mk
  have hfin' : functional (Module.finrank ℝ V) ω' Ω f' ≠ ∞ := by
    rw [← functional_congr_f _ ω' Ω f f' hff', ← functional_congr_ω _ ω ω' hext]
    exact hfin.ne
  have hloc : ∀ p ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball p (2 * r) ⊆ Ω ∧ IntegrableOn f' (Metric.ball p (2 * r)) := by
    intro p hp
    obtain ⟨s, hs, hsi⟩ := hf p hp
    rw [hΩ.nhdsWithin_eq hp] at hs
    obtain ⟨R, hR, hRs⟩ := Metric.mem_nhds_iff.1 (inter_mem hs (hΩ.mem_nhds hp))
    have h2 : 2 * (R / 2) = R := by ring
    refine ⟨R / 2, by positivity, ?_, ?_⟩
    · rw [h2]; exact hRs.trans inter_subset_right
    · rw [h2]
      exact (hsi.mono_set (hRs.trans inter_subset_left)).congr
        (ae_restrict_of_ae_restrict_of_subset (hRs.trans inter_subset_right) hff')
  obtain ⟨c, hcz⟩ := main_measurable hpos ω' hc' hpos' hdiv' Ω hconn f'
    hae.stronglyMeasurable_mk.measurable hloc hfin'
  refine ⟨c, ?_⟩
  have h1 : ∀ᵐ x ∂(volume.restrict Ω), f' x = c := by
    rw [ae_restrict_iff' hΩ.measurableSet, ae_iff]
    refine measure_mono_null (fun x hx => ?_) hcz
    have hx' : ¬ (x ∈ Ω → f' x = c) := hx
    push Not at hx'
    exact ⟨hx'.1, hx'.2⟩
  filter_upwards [hff', h1] with x hx1 hx2
  rw [hx1, hx2]

end abstract_space

/-! ### The published statements -/

/-- **Positive answer to Ignat's Problem 1 criterion in `L¹_loc`.** Let `Ω ⊆ ℝᴺ` be open and connected,
`ω ∈ W` with `∫_1^∞ ω(t)/t² dt = ∞` and `f ∈ L¹_loc(Ω)`. If
`∬_{Ω×Ω} ω(|f(x)-f(y)|/|x-y|) |x-y|^{-N} dx dy < ∞` then `f` is constant a.e. in `Ω`. -/
theorem constant_of_locallyIntegrable (N : ℕ) (Ω : Set (E N)) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (ω : ℝ → ℝ) (hω : IsW ω) (hdiv : Diverges ω) (f : E N → ℝ) (hf : LocallyIntegrableOn f Ω)
    (hfin : functional N ω Ω f < ∞) : ∃ c, ∀ᵐ x ∂(volume.restrict Ω), f x = c := by
  have hd : Module.finrank ℝ (E N) = N := finrank_euclideanSpace_fin
  refine main_locallyIntegrable ω hω hdiv Ω hΩ hconn f hf ?_
  rw [hd]
  exact hfin

/-- **Open question 2 of R. Ignat** (Houston J. Math. 31 (2005)): let `ω ∈ W` with
`∫_1^∞ ω(t)/t² dt = +∞`, and suppose that `f` is continuous and satisfies (2). Is `f` constant?
Yes. -/
theorem ignat_open_question_two (N : ℕ) (Ω : Set (E N)) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (ω : ℝ → ℝ) (hω : IsW ω) (hdiv : Diverges ω) (f : E N → ℝ) (hf : ContinuousOn f Ω)
    (hfin : functional N ω Ω f < ∞) : ∃ c, ∀ x ∈ Ω, f x = c := by
  obtain ⟨c, hc⟩ := constant_of_locallyIntegrable N Ω hΩ hconn ω hω hdiv f
    (hf.locallyIntegrableOn hΩ.measurableSet) hfin
  have h : f =ᵐ[volume.restrict Ω] fun _ => c := hc
  exact ⟨c, Measure.eqOn_open_of_ae_eq h hΩ hf continuousOn_const⟩

/-- Essentially bounded functions: the case marked open in Table 1 of Gobbino and Picenni (2022). -/
theorem constant_of_essBounded (N : ℕ) (Ω : Set (E N)) (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω)
    (ω : ℝ → ℝ) (hω : IsW ω) (hdiv : Diverges ω) (f : E N → ℝ)
    (hfm : AEStronglyMeasurable f (volume.restrict Ω)) (M : ℝ)
    (hM : ∀ᵐ x ∂(volume.restrict Ω), |f x| ≤ M)
    (hfin : functional N ω Ω f < ∞) : ∃ c, ∀ᵐ x ∂(volume.restrict Ω), f x = c := by
  refine constant_of_locallyIntegrable N Ω hΩ hconn ω hω hdiv f ?_ hfin
  intro p hp
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.1 (hΩ.mem_nhds hp)
  refine ⟨Metric.ball p R, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds p hR), ?_⟩
  refine IntegrableOn.of_bound measure_ball_lt_top
    (hfm.mono_measure (Measure.restrict_mono hsub le_rfl)) M ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hM] with x hx
  exact hx

/-- Conversely, the functional vanishes on constants. -/
theorem functional_const (N : ℕ) (Ω : Set (E N)) (ω : ℝ → ℝ) (hω : IsW ω) (c : ℝ) :
    functional N ω Ω (fun _ => c) = 0 := by
  unfold functional
  simp [hω.zero]

end IgnatConstant

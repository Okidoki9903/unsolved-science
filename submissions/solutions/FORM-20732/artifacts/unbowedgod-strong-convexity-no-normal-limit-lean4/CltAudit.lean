import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-
FORM-20732: specification audit.

The source (Jalilzadeh, Lei, Shanbhag, Stochastic Systems 9 (2019) 299–302) asks for limiting statements
for estimators of `min f(x) = E[F(x, ξ)]`, "where f(x) is a strongly convex function", with the central
limit theorem and its normal limit as the model.  Strong convexity of `f` (even of every `F(·, ξ)`) is not
enough for a normal limit.

Example: `F(x, ξ) = x²/2 + |x| - ξ x` with `ξ ~ N(1, 1)`.  Then `f(x) = x²/2 + |x| - x` is strongly convex
with minimiser `0`.  The proximal gradient step of length `1` with a batch of `N` samples returns the
soft threshold of the batch mean, for every current iterate, and this is also the minimiser of the sample
average.  The batch mean has law `N(1, 1/N)`, and the normalised error `√N (x_N - x*)` has no Gaussian weak
limit of any mean and any variance (including zero).
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace CLTAudit

/-- Soft thresholding at level one: the proximal map of `|·|`. -/
noncomputable def soft (z : ℝ) : ℝ := if 1 < z then z - 1 else if z < -1 then z + 1 else 0

/-- The random integrand. -/
noncomputable def F (x ξ : ℝ) : ℝ := x ^ 2 / 2 + |x| - ξ * x

/-- `soft z` is the unique minimiser of `F(·, z)`, with quadratic growth. -/
theorem soft_min (z x : ℝ) : F (soft z) z + (x - soft z) ^ 2 / 2 ≤ F x z := by
  unfold F soft
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith : (0 : ℝ) < z - 1)]
    have := le_abs_self x
    nlinarith
  · rw [abs_of_neg (by linarith : z + 1 < 0)]
    have := neg_abs_le x
    nlinarith
  · push Not at h1 h2
    rw [abs_zero]
    have h3 : z * x ≤ |x| := by
      calc z * x ≤ |z * x| := le_abs_self _
        _ = |z| * |x| := abs_mul _ _
        _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (abs_le.2 ⟨h2, h1⟩) (abs_nonneg _)
        _ = |x| := one_mul _
    nlinarith

/-- Every `F(·, ξ)` is strongly convex. -/
theorem strongConvexOn_F (ξ : ℝ) : StrongConvexOn Set.univ 1 fun x : ℝ => F x ξ := by
  rw [strongConvexOn_iff_convex]
  have e : (fun x : ℝ => F x ξ - 1 / (2 : ℝ) * ‖x‖ ^ 2) = fun x => |x| + (-ξ) * x := by
    funext x
    unfold F
    rw [Real.norm_eq_abs, sq_abs]
    ring
  rw [e]
  have h1 : ConvexOn ℝ Set.univ fun x : ℝ => |x| := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ => ?_⟩
    simp only [smul_eq_mul]
    calc |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
      _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have h2 : ConvexOn ℝ Set.univ fun x : ℝ => (-ξ) * x :=
    ⟨convex_univ, fun x _ y _ a b _ _ _ => le_of_eq (by simp only [smul_eq_mul]; ring)⟩
  exact h1.add h2

/-- The objective is the expectation of the integrand: `E[F(x, ξ)] = F(x, 1)` for `ξ ~ N(1, 1)`. -/
theorem expectation_F (x : ℝ) : ∫ ξ, F x ξ ∂(gaussianReal 1 1) = F x 1 := by
  unfold F
  have hint : Integrable (fun ξ : ℝ => ξ) (gaussianReal 1 1) :=
    (memLp_id_gaussianReal (μ := 1) (v := 1) 1).integrable (by norm_num)
  rw [integral_sub (integrable_const _) (hint.mul_const x), integral_mul_const,
    integral_id_gaussianReal]
  simp

/-- The minimiser of the objective is `0`. -/
theorem soft_one : soft 1 = 0 := by unfold soft; norm_num

theorem objective_min (x : ℝ) : F 0 1 + x ^ 2 / 2 ≤ F x 1 := by
  have := soft_min 1 x
  rwa [soft_one, sub_zero] at this

/-- The proximal gradient step of length `1` for the smooth part `x²/2 - ξ̄ x` and the nonsmooth part
`|x|` does not depend on the current iterate: it equals `soft ξ̄`. -/
theorem prox_step (x ξbar : ℝ) : soft (x - 1 * (x - ξbar)) = soft ξbar := by
  congr 1; ring

/-- Normalised error of the batch-`N` estimator, as a function of `Z = √N (ξ̄ - 1)`. -/
noncomputable def err (N : ℕ) (z : ℝ) : ℝ := Real.sqrt N * soft (1 + z / Real.sqrt N)

theorem measurable_soft : Measurable soft := by
  unfold soft
  refine Measurable.ite measurableSet_Ioi (measurable_id.sub_const 1) ?_
  exact Measurable.ite measurableSet_Iio (measurable_id.add_const 1) measurable_const

theorem measurable_err (N : ℕ) : Measurable (err N) :=
  (measurable_soft.comp ((measurable_id.div_const _).const_add 1)).const_mul _

theorem err_pos {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (hz : 0 < z) : err N z = z := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  unfold err soft
  have : 0 < z / Real.sqrt N := div_pos hz hs
  rw [if_pos (by linarith)]
  field_simp
  ring

theorem err_zero {N : ℕ} (hN : 1 ≤ N) {z : ℝ} (h1 : -2 ≤ z) (h2 : z ≤ 0) : err N z = 0 := by
  have hs : 1 ≤ Real.sqrt N := by
    rw [Real.one_le_sqrt]; exact_mod_cast hN
  have hs0 : 0 < Real.sqrt N := by linarith
  unfold err soft
  have h3 : z / Real.sqrt N ≤ 0 := div_nonpos_of_nonpos_of_nonneg h2 hs0.le
  have h4 : -2 ≤ z / Real.sqrt N := by
    rw [le_div_iff₀ hs0]; linarith
  rw [if_neg (by linarith), if_neg (by linarith), mul_zero]

/-- The batch mean of `N` samples has law `N(1, 1/N)`; the batch mean is `1 + Z/√N` with `Z ~ N(0,1)`. -/
theorem batch_mean_law {N : ℕ} (hN : 1 ≤ N) :
    (gaussianReal 0 1).map (fun z => 1 + z / Real.sqrt N) = gaussianReal 1 (1 / N) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have e : (fun z : ℝ => 1 + z / Real.sqrt N) = (fun y => 1 + y) ∘ fun z => z / Real.sqrt N := rfl
  have m1 : Measurable fun y : ℝ => 1 + y := measurable_id.const_add 1
  have m2 : Measurable fun z : ℝ => z / Real.sqrt N := measurable_id.div_const _
  rw [e, ← Measure.map_map m1 m2, gaussianReal_map_div_const, gaussianReal_map_const_add]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt (Nat.cast_nonneg N)]

/-- Law of the normalised error. -/
noncomputable def law (N : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(gaussianReal 0 1).map (err N),
    (Measure.isProbabilityMeasure_map_iff (measurable_err N).aemeasurable).2 inferInstance⟩

/-- The normalised error is exactly zero with a fixed positive probability. -/
theorem law_zero {N : ℕ} (hN : 1 ≤ N) :
    gaussianReal 0 1 (Set.Icc (-2) 0) ≤ (law N : Measure ℝ) {0} := by
  show _ ≤ (gaussianReal 0 1).map (err N) {0}
  rw [Measure.map_apply (measurable_err N) (measurableSet_singleton 0)]
  exact measure_mono fun z hz => err_zero hN hz.1 hz.2

theorem law_Ici {N : ℕ} (hN : 1 ≤ N) :
    gaussianReal 0 1 (Set.Ici 1) ≤ (law N : Measure ℝ) (Set.Ici 1) := by
  show _ ≤ (gaussianReal 0 1).map (err N) (Set.Ici 1)
  rw [Measure.map_apply (measurable_err N) measurableSet_Ici]
  refine measure_mono fun z hz => ?_
  rw [Set.mem_preimage, err_pos hN (lt_of_lt_of_le one_pos hz)]
  exact hz

theorem gaussian_pos {s : Set ℝ} (hs : 0 < volume s) : 0 < gaussianReal 0 1 s := by
  rw [pos_iff_ne_zero]
  intro h
  exact hs.ne' ((gaussianReal_absolutelyContinuous' 0 one_ne_zero) h)

section Samples

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → ℝ}

/-- The sum of `N` independent `N(1,1)` samples has law `N(N, N)`. -/
theorem sum_law (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = gaussianReal 1 1) (N : ℕ) :
    P.map (fun ω => ∑ i ∈ Finset.range N, X i ω) = gaussianReal N N := by
  induction N with
  | zero => simp [gaussianReal_zero_var]
  | succ N ih =>
    have hm : Measurable fun ω => ∑ i ∈ Finset.range N, X i ω :=
      Finset.measurable_sum _ fun i _ => hX i
    have hi : IndepFun (fun ω => ∑ i ∈ Finset.range N, X i ω) (X N) P := by
      have := hind.indepFun_finsetSum_of_notMem hX (s := Finset.range N) (i := N) (by simp)
      convert this using 1
      funext ω
      simp
    have e : (fun ω => ∑ i ∈ Finset.range (N + 1), X i ω) =
        (fun ω => ∑ i ∈ Finset.range N, X i ω) + X N := by
      funext ω; simp [Finset.sum_range_succ]
    rw [e, gaussianReal_add_gaussianReal_of_indepFun hi ⟨hm.aemeasurable, ih⟩
      ⟨(hX N).aemeasurable, hlaw N⟩]
    push_cast
    rfl

/-- For `N ≥ 1` independent `N(1,1)` samples, the normalised error `√N (soft(mean) - 0)` of the batch
estimator has exactly the law `law N`. -/
theorem estimator_law (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P)
    (hlaw : ∀ i, P.map (X i) = gaussianReal 1 1) {N : ℕ} (hN : 1 ≤ N) :
    P.map (fun ω => Real.sqrt N * (soft ((∑ i ∈ Finset.range N, X i ω) / N) - soft 1)) =
      (law N : Measure ℝ) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hm : Measurable fun ω => ∑ i ∈ Finset.range N, X i ω :=
    Finset.measurable_sum _ fun i _ => hX i
  have m1 : Measurable fun y : ℝ => y / (N : ℝ) := measurable_id.div_const _
  have m2 : Measurable fun y : ℝ => Real.sqrt N * soft y := measurable_soft.const_mul _
  have m3 : Measurable fun z : ℝ => 1 + z / Real.sqrt N := (measurable_id.div_const _).const_add 1
  have hmean : (P.map fun ω => ∑ i ∈ Finset.range N, X i ω).map (fun y : ℝ => y / (N : ℝ)) =
      (gaussianReal 0 1).map fun z => 1 + z / Real.sqrt N := by
    rw [sum_law hX hind hlaw, gaussianReal_map_div_const, batch_mean_law hN]
    congr 1
    · field_simp
    · ext
      push_cast
      field_simp
  have e1 : (fun ω => Real.sqrt N * (soft ((∑ i ∈ Finset.range N, X i ω) / N) - soft 1)) =
      (fun y => Real.sqrt N * soft y) ∘ (fun y => y / (N : ℝ)) ∘
        fun ω => ∑ i ∈ Finset.range N, X i ω := by
    funext ω; simp [soft_one]
  have e2 : err N = (fun y => Real.sqrt N * soft y) ∘ fun z => 1 + z / Real.sqrt N := rfl
  rw [e1, ← Measure.map_map m2 (m1.comp hm), ← Measure.map_map m1 hm, hmean,
    Measure.map_map m2 m3, ← e2]
  rfl

end Samples

/-- **No Gaussian limit.** The normalised errors of the batch-`N` estimator do not converge weakly to
any Gaussian law, degenerate or not. -/
theorem no_gaussian_limit (m : ℝ) (v : ℝ≥0) :
    ¬ Tendsto law atTop (𝓝 (⟨gaussianReal m v, inferInstance⟩ : ProbabilityMeasure ℝ)) := by
  intro h
  have hclosed : ∀ {s : Set ℝ} {c : ℝ≥0∞}, IsClosed s → 0 < c →
      (∀ N : ℕ, 1 ≤ N → c ≤ (law N : Measure ℝ) s) → 0 < gaussianReal m v s := by
    intro s c hs hc hN
    have h1 := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hs
    have h2 : c ≤ limsup (fun N => (law N : Measure ℝ) s) atTop := by
      refine le_limsup_of_frequently_le' ?_
      exact (eventually_atTop.2 ⟨1, hN⟩).frequently
    exact lt_of_lt_of_le hc (h2.trans h1)
  have hzero := hclosed isClosed_singleton
    (gaussian_pos (s := Set.Icc (-2) 0) (by rw [Real.volume_Icc]; norm_num)) fun N hN => law_zero hN
  have hone := hclosed isClosed_Ici
    (gaussian_pos (s := Set.Ici 1) (by rw [Real.volume_Ici]; exact ENNReal.zero_lt_top))
    fun N hN => law_Ici hN
  by_cases hv : v = 0
  · subst hv
    rw [gaussianReal_zero_var] at hzero hone
    rw [Measure.dirac_apply' _ (measurableSet_singleton 0)] at hzero
    rw [Measure.dirac_apply' _ measurableSet_Ici] at hone
    have hm0 : m = 0 := by
      by_contra hne
      rw [Set.indicator_of_notMem (by simpa using hne)] at hzero
      exact lt_irrefl _ hzero
    rw [hm0, Set.indicator_of_notMem (by norm_num)] at hone
    exact lt_irrefl _ hone
  · have := nullSingletonClass_gaussianReal (μ := m) hv
    rw [measure_singleton] at hzero
    exact lt_irrefl _ hzero

end CLTAudit

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Piecewise
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace Form21572

/-- The quadratic form of the normalized matrix with entries `1`, `c`, `d`. -/
def quad (c d x y : ℝ) : ℝ := x^2 + 2*c*x*y + d*y^2

theorem quad_eq_squares (c d x y : ℝ) :
    quad c d x y = (x + c*y)^2 + (d - c^2)*y^2 := by
  unfold quad
  ring

theorem quad_nonneg {c d : ℝ} (hd : c^2 ≤ d) (x y : ℝ) : 0 ≤ quad c d x y := by
  rw [quad_eq_squares]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))

theorem projection_sq_le_quad {c d : ℝ} (hd : c^2 < d) (x y : ℝ) :
    x^2 ≤ (d / (d - c^2)) * quad c d x y := by
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hd)]
  calc
    x^2 * (d - c^2) ≤ x^2 * (d - c^2) + (c*x + d*y)^2 :=
      le_add_of_nonneg_right (sq_nonneg _)
    _ = d * quad c d x y := by unfold quad; ring

def oldRate (a0 a1 b σ h : ℝ) : ℝ := (|a0| + |a1| + |b| *h)^2 + σ^2

def oldRegion (a0 a1 b σ h : ℝ) : Prop := oldRate a0 a1 b σ h < 1

structure QuadraticCertificate (a0 a1 b σ h : ℝ) where
  c : ℝ
  d : ℝ
  ell : ℝ
  pos : c^2 < d
  ell_pos : 0 < ell
  ell_lt : ell < 1
  matrix : ∀ x y : ℝ, quad c d (a0*x + a1*y) x + σ^2*x^2 ≤ ell^2*quad c d x y
  contraction : ell + |b| *h*Real.sqrt (d / (d - c^2)) < 1

private theorem form_nonneg_of_det {a c d : ℝ} (ha : 0 < a) (hdet : c^2 ≤ a*d)
    (x y : ℝ) : 0 ≤ a*x^2 + 2*c*x*y + d*y^2 := by
  apply nonneg_of_mul_nonneg_right _ ha
  calc
    0 ≤ (a*x + c*y)^2 + (a*d - c^2)*y^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hdet) (sq_nonneg _))
    _ = a * (a*x^2 + 2*c*x*y + d*y^2) := by ring

theorem positiveWitness_contraction_bound :
    (199 / 200 : ℝ) + |(1 / 1000 : ℝ)| * 1 *
      Real.sqrt ((1 / 14) / ((1 / 14) - (1 / 12)^2)) < 9961 / 10000 := by
  have ratio : (1 / 14 : ℝ) / ((1 / 14) - (1 / 12)^2) = 72 / 65 := by norm_num
  have bound : Real.sqrt (72 / 65) < (11 / 10 : ℝ) :=
    (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  rw [ratio, abs_of_nonneg (show (0 : ℝ) ≤ 1 / 1000 by norm_num)]
  linarith

noncomputable def positiveWitness :
    QuadraticCertificate (1 / 4) (1 / 4) (1 / 1000) (9 / 10) 1 where
  c := 1 / 12
  d := 1 / 14
  ell := 199 / 200
  pos := by norm_num
  ell_pos := by norm_num
  ell_lt := by norm_num
  matrix := by
    intro x y
    have margin_nonneg :
        0 ≤ (3721 / 840000 : ℝ)*x^2 + 2*(-133 / 160000 : ℝ)*x*y +
          (4601 / 560000 : ℝ)*y^2 :=
      form_nonneg_of_det (by norm_num) (by norm_num) x y
    apply sub_nonneg.mp
    calc
      0 ≤ (3721 / 840000 : ℝ)*x^2 + 2*(-133 / 160000 : ℝ)*x*y +
          (4601 / 560000 : ℝ)*y^2 := margin_nonneg
      _ = _ := by unfold quad; ring
  contraction := positiveWitness_contraction_bound.trans (by norm_num)

theorem positiveWitness_oldRate :
    oldRate (1 / 4) (1 / 4) (1 / 1000) (9 / 10) 1 = 1061001 / 1000000 := by
  norm_num [oldRate]

theorem positiveWitness_not_oldRegion :
    ¬ oldRegion (1 / 4) (1 / 4) (1 / 1000) (9 / 10) 1 := by
  rw [oldRegion, positiveWitness_oldRate]
  norm_num

end Form21572

namespace Form21572

/-- A bound on the history and a strict contraction over each delay window imply a
pointwise exponential bound. The constants depend only on the delay and contraction. -/
theorem uniform_exponential_comparison (h q : ℝ)
    (hh : 0 < h) (_hq0 : 0 ≤ q) (hq : q < 1) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ (B : ℝ) (Y : ℝ → ℝ), 0 ≤ B →
      (∀ s ∈ Set.Icc (-h) h, Y s ≤ B) →
      (∀ (u M : ℝ), h < u →
        (∀ s ∈ Set.Icc (u - 2 * h) (u - h), Y s ≤ M) → Y u ≤ q * M) →
      ∀ u, 0 ≤ u → Y u ≤ C * B * Real.exp (-γ * u) := by
  let γ : ℝ := (1 - q) / (2 * h)
  have hden : 0 < 2 * h := mul_pos two_pos hh
  have hγ : 0 < γ := div_pos (sub_pos.mpr hq) hden
  have hq_exp : q ≤ Real.exp (-γ * (2 * h)) := by
    calc
      q = 1 - γ * (2 * h) := by
        dsimp [γ]
        rw [div_mul_cancel₀ _ (ne_of_gt hden)]
        ring
      _ ≤ Real.exp (-γ * (2 * h)) := by
        simpa [neg_mul] using Real.one_sub_le_exp_neg (γ * (2 * h))
  refine ⟨Real.exp (γ * h), γ, Real.exp_pos _, hγ, ?_⟩
  intro B Y hB initial step
  let P (t : ℝ) : ℝ := Real.exp (γ * h) * B * Real.exp (-γ * t)
  have hP_nonneg (t : ℝ) : 0 ≤ P t := by
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hB) (Real.exp_pos _).le
  have hP_anti : Antitone P := by
    intro a b hab
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le hB)
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr hγ.le)
  have hP_initial (t : ℝ) (ht : t ∈ Set.Icc (-h) h) : Y t ≤ P t := by
    apply (initial t ht).trans
    dsimp [P]
    calc
      B = B * 1 := (mul_one B).symm
      _ ≤ B * Real.exp (γ * h + -γ * t) := by
        apply mul_le_mul_of_nonneg_left _ hB
        apply Real.one_le_exp_iff.mpr
        calc
          0 ≤ γ * (h - t) := mul_nonneg hγ.le (sub_nonneg.mpr ht.2)
          _ = γ * h + -γ * t := by ring
      _ = Real.exp (γ * h) * B * Real.exp (-γ * t) := by
        rw [Real.exp_add]
        ring
  have hP_delay (t : ℝ) : q * P (t - 2 * h) ≤ P t := by
    calc
      q * P (t - 2 * h) ≤ Real.exp (-γ * (2 * h)) * P (t - 2 * h) :=
        mul_le_mul_of_nonneg_right hq_exp (hP_nonneg _)
      _ = P t := by
        dsimp [P]
        calc
          _ = Real.exp (γ * h) * B *
                (Real.exp (-γ * (2 * h)) * Real.exp (-γ * (t - 2 * h))) := by ring
          _ = _ := by
            rw [← Real.exp_add]
            congr 2
            ring
  have bound (n : ℕ) : ∀ s ∈ Set.Icc (-h) ((n : ℝ) * h + h), Y s ≤ P s := by
    induction n with
    | zero =>
      simpa using hP_initial
    | succ n ih =>
      intro t ht
      by_cases ht_initial : t ≤ h
      · exact hP_initial t ⟨ht.1, ht_initial⟩
      · have ht_late : h < t := lt_of_not_ge ht_initial
        have ht_end := ht.2
        rw [Nat.cast_succ] at ht_end
        refine (step t (P (t - 2 * h)) ht_late ?_).trans (hP_delay t)
        intro s hs
        have hs_hist : s ∈ Set.Icc (-h) ((n : ℝ) * h + h) :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        exact (ih s hs_hist).trans (hP_anti hs.1)
  intro u hu
  obtain ⟨n, hn⟩ := exists_nat_ge (u / h)
  have hn' := (div_le_iff₀ hh).mp hn
  exact bound n u ⟨by linarith, by linarith⟩

theorem exponential_comparison (h q B : ℝ) (Y : ℝ → ℝ)
    (hh : 0 < h) (hq0 : 0 ≤ q) (hq : q < 1) (hB : 0 ≤ B)
    (initial : ∀ s ∈ Set.Icc (-h) h, Y s ≤ B)
    (step : ∀ (u M : ℝ), h < u →
      (∀ s ∈ Set.Icc (u - 2 * h) (u - h), Y s ≤ M) → Y u ≤ q * M) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∀ u, 0 ≤ u → Y u ≤ C * B * Real.exp (-γ * u) := by
  obtain ⟨C, γ, hC, hγ, compare⟩ := uniform_exponential_comparison h q hh hq0 hq
  exact ⟨C, γ, hC, hγ, compare B Y hB initial step⟩

end Form21572

open MeasureTheory
open scoped ENNReal

namespace Form21572

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- The state averaged in the distributed term is integrated against Lebesgue measure. -/
noncomputable def distributed (h u : ℝ) (x : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ s in Set.Icc (u - 2*h) (u-h), x s ω

/-- All four terms of the continuous-time difference equation, at the new time `u`. -/
noncomputable def update (a0 a1 b σ h : ℝ) (ξ x : ℝ → Ω → ℝ) (u : ℝ) (ω : Ω) : ℝ :=
  (a0 * x (u-h) ω + a1 * x (u-2*h) ω + b * distributed h u x ω) +
    (σ * x (u-h) ω) * ξ u ω

/-- The new coefficient is centred and has unit second moment given the past one lag away. -/
structure LaggedNoise (μ : Measure Ω) (F : Filtration ℝ mΩ) (h : ℝ)
    (ξ : ℝ → Ω → ℝ) : Prop where
  joint : Measurable (Function.uncurry ξ)
  adapted : ∀ u, 0 < u → Measurable[F u] (ξ u)
  memLp : ∀ u, 0 < u → MemLp (ξ u) 2 μ
  mean : ∀ u, 0 < u → μ[ξ u | F (u-h)] =ᵐ[μ] fun _ => (0 : ℝ)
  second : ∀ u, 0 < u → μ[(fun ω => (ξ u ω)^2) | F (u-h)] =ᵐ[μ] fun _ => (1 : ℝ)

/-- A solution is represented at each time by a jointly measurable adapted process.
The equation is an almost-sure identity for each deterministic positive time. -/
structure Solution (μ : Measure Ω) (F : Filtration ℝ mΩ) (a0 a1 b σ h : ℝ)
    (ξ x : ℝ → Ω → ℝ) : Prop where
  joint : Measurable (Function.uncurry x)
  adapted : ∀ t, Measurable[F t] (x t)
  memLp : ∀ t, MemLp (x t) 2 μ
  equation : ∀ u, 0 < u → x u =ᵐ[μ] update a0 a1 b σ h ξ x u

end Form21572

open MeasureTheory
open scoped ENNReal

namespace Form21572

variable {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a b ξ : Ω → ℝ}

/-- Weighting the probability measure by the squared noise preserves its restriction
to the past sigma-algebra. This also handles unbounded past-measurable factors. -/
private theorem trim_sq_noise (hm : m ≤ m0) (hξ : MemLp ξ 2 μ)
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (μ.withDensity (fun ω => ENNReal.ofReal (ξ ω ^ 2))).trim hm = μ.trim hm := by
  apply @Measure.ext Ω m
  intro s hs
  rw [trim_measurableSet_eq hm hs, trim_measurableSet_eq hm hs, withDensity_apply _ (hm s hs)]
  rw [← ofReal_integral_eq_lintegral_ofReal hξ.integrable_sq.integrableOn
    (Filter.Eventually.of_forall fun ω => sq_nonneg (ξ ω))]
  rw [← setIntegral_condExp hm hξ.integrable_sq hs, integral_congr_ae (ae_restrict_of_ae h1)]
  simp [measureReal_def]

private theorem weighted_sq_lintegral (hm : m ≤ m0) (hb : Measurable[m] b)
    (hξ : MemLp ξ 2 μ) (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫⁻ ω, ‖(b ω * ξ ω)^2‖ₑ ∂μ) = ∫⁻ ω, ‖b ω ^ 2‖ₑ ∂μ := by
  let w := fun ω => ENNReal.ofReal (ξ ω ^ 2)
  let v := fun ω => ‖b ω ^ 2‖ₑ
  have hw : AEMeasurable w μ := hξ.integrable_sq.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hv : Measurable[m] v := by
    let _ : MeasurableSpace Ω := m
    exact (hb.pow_const (2 : ℕ)).eNorm
  calc
    _ = ∫⁻ ω, (w * v) ω ∂μ := by
      apply lintegral_congr
      intro ω
      simp [v, w, mul_pow, eNorm_mul, Real.eNorm_eq_ofReal (sq_nonneg (ξ ω)), mul_comm]
    _ = ∫⁻ ω, v ω ∂μ.withDensity w :=
      (lintegral_withDensity_eq_lintegral_mul₀ hw (hv.mono hm le_rfl).aemeasurable).symm
    _ = ∫⁻ ω, v ω ∂(μ.withDensity w).trim hm := (lintegral_trim hm hv).symm
    _ = ∫⁻ ω, v ω ∂μ.trim hm := by rw [trim_sq_noise hm hξ h1]
    _ = _ := lintegral_trim hm hv

/-- A square-integrable past multiplier remains square-integrable after multiplication
by noise of conditional second moment one. -/
theorem memLp_mul_noise (hm : m ≤ m0) (hb : Measurable[m] b)
    (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    MemLp (fun ω => b ω * ξ ω) 2 μ := by
  have hmeas := hb2.aestronglyMeasurable.mul hξ.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hmeas).2
  refine ⟨hmeas.pow 2, ?_⟩
  change (∫⁻ ω, ‖(b ω * ξ ω)^2‖ₑ ∂μ) < ∞
  rw [weighted_sq_lintegral hm hb hξ h1]
  exact hb2.integrable_sq.2

theorem integral_sq_mul_noise (hm : m ≤ m0) (hb : Measurable[m] b)
    (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫ ω, (b ω * ξ ω)^2 ∂μ) = ∫ ω, b ω ^ 2 ∂μ := by
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      (memLp_mul_noise hm hb hb2 hξ h1).integrable_sq.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg _)
      hb2.integrable_sq.aestronglyMeasurable]
  simpa only [Real.eNorm_eq_ofReal (sq_nonneg _)] using
    congrArg ENNReal.toReal (weighted_sq_lintegral hm hb hξ h1)

theorem integral_mul_mul_noise_ae (hm : m ≤ m0) (ha : AEStronglyMeasurable[m] a μ)
    (hb : Measurable[m] b) (ha2 : MemLp a 2 μ) (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h0 : μ[ξ | m] =ᵐ[μ] fun _ => (0 : ℝ))
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫ ω, a ω * (b ω * ξ ω) ∂μ) = 0 := by
  let s (n : ℕ) := {ω | ‖b ω‖ ≤ (n : ℝ)}
  have hs (n : ℕ) : MeasurableSet[m] (s n) := by
    let _ : MeasurableSpace Ω := m
    exact measurableSet_le hb.norm measurable_const
  have hu : (⋃ n, s n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro ω
    exact Set.mem_iUnion.mpr (exists_nat_ge ‖b ω‖)
  have hmono : Monotone s := by
    intro i j hij ω hω
    change ‖b ω‖ ≤ (i : ℝ) at hω
    change ‖b ω‖ ≤ (j : ℝ)
    exact hω.trans (Nat.cast_le.mpr hij)
  have hInt : Integrable (fun ω => a ω * (b ω * ξ ω)) μ :=
    ha2.integrable_mul (memLp_mul_noise hm hb hb2 hξ h1)
  have hlim := tendsto_setIntegral_of_monotone (fun n => hm _ (hs n)) hmono hInt.integrableOn
  have horth (y : Ω → ℝ) (hy : AEStronglyMeasurable[m] y μ) (hy2 : MemLp y 2 μ) :
      ∫ ω, y ω * ξ ω ∂μ = 0 := by
    have hym := hy.congr hy2.coeFn_toLp.symm
    have hz : (condExpL2 ℝ ℝ hm (hξ.toLp ξ) : Ω → ℝ) =ᵐ[μ] 0 :=
      (hξ.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm).trans h0
    have hi := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm (hξ.toLp ξ) (hy2.toLp y) hym
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at hi
    calc
      _ = ∫ ω, hy2.toLp y ω * hξ.toLp ξ ω ∂μ :=
        integral_congr_ae (hy2.coeFn_toLp.symm.mul hξ.coeFn_toLp.symm)
      _ = _ := hi.symm.trans <| (integral_congr_ae
        ((Filter.EventuallyEq.rfl (f := (hy2.toLp y : Ω → ℝ))).mul hz)).trans (by simp)
  have hzero (n : ℕ) : (∫ ω in s n, a ω * (b ω * ξ ω) ∂μ) = 0 := by
    let bn := (s n).indicator b
    have hbm : Measurable[m] bn := by
      let _ : MeasurableSpace Ω := m
      exact hb.indicator (hs n)
    have hbt : MemLp bn ∞ μ := by
      apply memLp_top_of_bound (hbm.mono hm le_rfl).aestronglyMeasurable (n : ℝ)
      filter_upwards with ω
      by_cases hw : ω ∈ s n
      · rw [show bn ω = b ω from Set.indicator_of_mem hw b]
        exact (show ‖b ω‖ ≤ (n : ℝ) from hw)
      · simp [bn, Set.indicator_of_notMem hw]
    rw [← integral_indicator (hm _ (hs n))]
    have h2 : MemLp (a * bn) 2 μ := ha2.mul hbt
    apply Eq.trans _ (horth (a * bn) (ha.mul hbm.stronglyMeasurable.aestronglyMeasurable) h2)
    apply integral_congr_ae
    filter_upwards with ω
    by_cases hw : ω ∈ s n <;> simp [bn, hw, mul_assoc]
  simp only [hu, setIntegral_univ, hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- Second-moment identity for a step with two square-integrable past coefficients. -/
theorem integral_sq_add_mul_noise_ae (hm : m ≤ m0) (ha : AEStronglyMeasurable[m] a μ)
    (hb : Measurable[m] b) (ha2 : MemLp a 2 μ) (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h0 : μ[ξ | m] =ᵐ[μ] fun _ => (0 : ℝ))
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫ ω, (a ω + b ω * ξ ω)^2 ∂μ) = (∫ ω, a ω^2 ∂μ) + ∫ ω, b ω^2 ∂μ := by
  have hbx := memLp_mul_noise hm hb hb2 hξ h1
  have hab : Integrable (fun ω => a ω * (b ω * ξ ω)) μ := ha2.integrable_mul hbx
  calc
    _ = ∫ ω, (a ω ^ 2 + 2 * (a ω * (b ω * ξ ω))) + (b ω * ξ ω) ^ 2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = _ := by
      rw [integral_add (f := fun ω => a ω ^ 2 + 2 * (a ω * (b ω * ξ ω)))
          (ha2.integrable_sq.add (hab.const_mul 2)) hbx.integrable_sq,
        integral_add ha2.integrable_sq (hab.const_mul 2), integral_const_mul,
        integral_mul_mul_noise_ae hm ha hb ha2 hb2 hξ h0 h1, integral_sq_mul_noise hm hb hb2 hξ h1]
      ring

theorem integral_mul_mul_noise (hm : m ≤ m0) (ha : Measurable[m] a)
    (hb : Measurable[m] b) (ha2 : MemLp a 2 μ) (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h0 : μ[ξ | m] =ᵐ[μ] fun _ => (0 : ℝ))
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫ ω, a ω * (b ω * ξ ω) ∂μ) = 0 :=
  integral_mul_mul_noise_ae hm ha.stronglyMeasurable.aestronglyMeasurable hb ha2 hb2 hξ h0 h1

theorem integral_sq_add_mul_noise (hm : m ≤ m0) (ha : Measurable[m] a)
    (hb : Measurable[m] b) (ha2 : MemLp a 2 μ) (hb2 : MemLp b 2 μ) (hξ : MemLp ξ 2 μ)
    (h0 : μ[ξ | m] =ᵐ[μ] fun _ => (0 : ℝ))
    (h1 : μ[fun ω => ξ ω ^ 2 | m] =ᵐ[μ] fun _ => (1 : ℝ)) :
    (∫ ω, (a ω + b ω * ξ ω)^2 ∂μ) = (∫ ω, a ω^2 ∂μ) + ∫ ω, b ω^2 ∂μ :=
  integral_sq_add_mul_noise_ae hm ha.stronglyMeasurable.aestronglyMeasurable hb ha2 hb2 hξ h0 h1

end Form21572

open MeasureTheory
open scoped ENNReal

namespace Form21572

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Root mean square with respect to the given measure. -/
noncomputable def rms (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ω, f ω ^ 2 ∂μ)

/-- Root mean square for the quadratic form with entries `1`, `c`, `d`. -/
noncomputable def qrms (μ : Measure Ω) (c d : ℝ) (f g : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (f ω)^2 + 2*c*f ω*g ω + d*(g ω)^2 ∂μ)

variable {μ : Measure Ω} {c d : ℝ} {f f' g g' w : Ω → ℝ}

theorem rms_nonneg (μ : Measure Ω) (f : Ω → ℝ) : 0 ≤ rms μ f :=
  Real.sqrt_nonneg _

theorem rms_sq (μ : Measure Ω) (f : Ω → ℝ) :
    (rms μ f)^2 = ∫ ω, f ω ^ 2 ∂μ :=
  Real.sq_sqrt (integral_nonneg fun ω => sq_nonneg (f ω))

theorem rms_congr (h : f =ᵐ[μ] g) : rms μ f = rms μ g := by
  unfold rms
  congr 1
  apply integral_congr_ae
  filter_upwards [h] with ω hω
  rw [hω]

theorem rms_mul_const (a : ℝ) (f : Ω → ℝ) :
    rms μ (fun ω => a * f ω) = |a| * rms μ f := by
  simp only [rms, mul_pow, integral_const_mul, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq_eq_abs]

private theorem rms_eq_eLpNorm (hf : MemLp f 2 μ) : rms μ f = (eLpNorm f 2 μ).toReal := by
  have h : (∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℝ) ∂μ) = ∫⁻ ω, ENNReal.ofReal (f ω ^ 2) ∂μ := by
    apply lintegral_congr
    intro ω
    rw [ENNReal.rpow_two, ← eNorm_pow, Real.eNorm_of_nonneg (sq_nonneg _)]
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by simp) hf.aestronglyMeasurable,
    ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat, h, rms, Real.sqrt_eq_rpow,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun ω => sq_nonneg (f ω))
      hf.integrable_sq.aestronglyMeasurable]

theorem rms_add (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    rms μ (fun ω => f ω + g ω) ≤ rms μ f + rms μ g := by
  change rms μ (f + g) ≤ rms μ f + rms μ g
  rw [rms_eq_eLpNorm (hf.add hg), rms_eq_eLpNorm hf, rms_eq_eLpNorm hg,
    ← ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    (eLpNorm_add_le (by norm_num))

theorem qrms_nonneg (μ : Measure Ω) (c d : ℝ) (f g : Ω → ℝ) :
    0 ≤ qrms μ c d f g := Real.sqrt_nonneg _

theorem qrms_congr (hf : f =ᵐ[μ] f') (hg : g =ᵐ[μ] g') :
    qrms μ c d f g = qrms μ c d f' g' := by
  unfold qrms
  congr 1
  apply integral_congr_ae
  filter_upwards [hf, hg] with ω hfω hgω
  rw [hfω, hgω]

theorem qrms_sq (hc : c^2 < d) (f g : Ω → ℝ) :
    (qrms μ c d f g)^2 = ∫ ω, (f ω)^2 + 2*c*f ω*g ω + d*(g ω)^2 ∂μ := by
  apply Real.sq_sqrt
  apply integral_nonneg
  intro ω
  have hd : 0 ≤ d - c^2 := sub_nonneg.mpr hc.le
  calc
    0 ≤ (f ω + c * g ω)^2 + (d - c^2) * (g ω)^2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hd (sq_nonneg _))
    _ = _ := by ring

private theorem qrms_sq_completed (hc : c^2 < d) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (qrms μ c d f g)^2 = (rms μ (fun ω => f ω + c * g ω))^2 +
      (d - c^2) * (rms μ g)^2 := by
  have hfg : MemLp (fun ω => f ω + c * g ω) 2 μ := hf.add (hg.const_mul c)
  rw [qrms_sq hc, rms_sq, rms_sq]
  calc
    _ = ∫ ω, (f ω + c * g ω)^2 + (d - c^2) * (g ω)^2 ∂μ := by
      apply integral_congr_ae
      filter_upwards with ω
      ring
    _ = _ := by
      rw [integral_add hfg.integrable_sq (hg.integrable_sq.const_mul (d - c^2)),
        integral_const_mul]

theorem qrms_add_left (hc : c^2 < d) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (hw : MemLp w 2 μ) :
    qrms μ c d (fun ω => f ω + w ω) g ≤ qrms μ c d f g + rms μ w := by
  have hfg : MemLp (fun ω => f ω + c * g ω) 2 μ := hf.add (hg.const_mul c)
  have hfw : MemLp (fun ω => f ω + w ω) 2 μ := hf.add hw
  have hbase := qrms_sq_completed hc hf hg
  have hperturbed := qrms_sq_completed hc hfw hg
  have hxz : rms μ (fun ω => f ω + c * g ω) ≤ qrms μ c d f g := by
    apply (sq_le_sq₀ (rms_nonneg _ _) (qrms_nonneg _ _ _ _ _)).mp
    rw [hbase]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hc.le) (sq_nonneg _))
  have hsum : rms μ (fun ω => (f ω + w ω) + c * g ω) ≤
      rms μ (fun ω => f ω + c * g ω) + rms μ w := by
    simpa only [add_right_comm (f _) (c * g _) (w _)] using rms_add hfg hw
  have hsq := (sq_le_sq₀ (rms_nonneg _ _) (add_nonneg (rms_nonneg _ _) (rms_nonneg _ _))).mpr hsum
  have hmul := mul_le_mul_of_nonneg_right hxz (rms_nonneg μ w)
  apply (sq_le_sq₀ (qrms_nonneg _ _ _ _ _) (add_nonneg (qrms_nonneg _ _ _ _ _) (rms_nonneg _ _))).mp
  nlinarith only [hbase, hperturbed, hsq, hmul]

theorem qrms_le (hc : c^2 < d) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    qrms μ c d f g ≤ rms μ f + Real.sqrt d * rms μ g := by
  have hd : 0 ≤ d := (sq_nonneg c).trans hc.le
  have hzero : qrms μ c d (fun _ => 0) g = Real.sqrt d * rms μ g := by
    simp only [qrms, rms, zero_pow (show (2 : ℕ) ≠ 0 by decide), mul_zero, zero_mul, zero_add,
      integral_const_mul, Real.sqrt_mul hd]
  simpa only [zero_add, hzero, add_comm (Real.sqrt d * rms μ g)] using
    qrms_add_left (f := fun _ : Ω => (0 : ℝ)) hc MemLp.zero hg hf

end Form21572

open MeasureTheory Set Function Filter
open scoped ENNReal MeasureTheory

namespace Form21572

private theorem integral_sq_le_mass_mul {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsFiniteMeasure ν] {f : α → ℝ} (hf : MemLp f 2 ν) :
    (∫ s, f s ∂ν)^2 ≤ ν.real univ * ∫ s, f s ^ 2 ∂ν := by
  have hc := integral_mul_norm_le_Lp_mul_Lq (μ := ν) (f := f) (g := fun _ => (1 : ℝ))
    Real.HolderConjugate.two_two (by simpa using hf) (memLp_const 1)
  simp only [Real.norm_eq_abs, abs_one, mul_one, one_pow, integral_const, smul_eq_mul,
    Real.rpow_two, sq_abs, ← Real.sqrt_eq_rpow] at hc
  have hn := norm_integral_le_integral_norm (μ := ν) f
  simp only [Real.norm_eq_abs] at hn
  have h := hn.trans hc
  have hp := mul_self_le_mul_self (abs_nonneg _) h
  rw [← sq, sq_abs, ← sq, mul_pow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),
    Real.sq_sqrt measureReal_nonneg, mul_comm] at hp
  exact hp

private theorem delay_square_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {x : ℝ → Ω → ℝ} {l r M : ℝ}
    (hx : Measurable (uncurry x)) (hLp : ∀ s ∈ Icc l r, MemLp (x s) 2 μ)
    (hM : ∀ s ∈ Icc l r, Real.sqrt (∫ ω, (x s ω)^2 ∂μ) ≤ M) :
    Integrable (fun p : ℝ × Ω => (x p.1 p.2)^2) ((volume.restrict (Icc l r)).prod μ) := by
  let ν := (volume : Measure ℝ).restrict (Icc l r)
  have hae : ∀ᵐ s ∂ν, s ∈ Icc l r := ae_restrict_mem measurableSet_Icc
  have hm : Measurable (fun p : ℝ × Ω => (x p.1 p.2)^2) := hx.pow_const 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).2
  refine ⟨hae.mono (fun s hs => (hLp s hs).integrable_sq), ?_⟩
  apply (integrable_const (μ := ν) (M^2)).mono'
    (hm.stronglyMeasurable.norm.integral_prod_right' (ν := μ)).aestronglyMeasurable
  filter_upwards [hae] with s hs
  simp only [Real.norm_eq_abs, abs_pow, sq_abs]
  rw [abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (Real.sqrt_le_iff.mp (hM s hs)).2

/-- A Lebesgue integral of uniformly square-integrable sections over a closed interval. -/
theorem delay_memLp_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {x : ℝ → Ω → ℝ} {l r M : ℝ} (hlr : l ≤ r) (hx : Measurable (uncurry x))
    (hLp : ∀ s ∈ Icc l r, MemLp (x s) 2 μ)
    (hM : ∀ s ∈ Icc l r, Real.sqrt (∫ ω, (x s ω)^2 ∂μ) ≤ M) :
    MemLp (fun ω => ∫ s in Icc l r, x s ω) 2 μ ∧
    Real.sqrt (∫ ω, (∫ s in Icc l r, x s ω)^2 ∂μ) ≤ (r-l)*M := by
  let ν := (volume : Measure ℝ).restrict (Icc l r)
  have hmass : ν.real univ = r-l := by
    simp [ν, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hlr)]
  have hM0 : 0 ≤ M := (Real.sqrt_nonneg _).trans (hM l ⟨le_rfl, hlr⟩)
  have hsq := delay_square_integrable μ hx hLp hM
  have hd := hx.stronglyMeasurable.integral_prod_left (μ := ν)
  have hpoint : ∀ᵐ ω ∂μ, (∫ s, x s ω ∂ν)^2 ≤
      (r-l) * ∫ s, (x s ω)^2 ∂ν := by
    filter_upwards [hsq.prod_left_ae] with ω hω
    rw [← hmass]
    apply integral_sq_le_mass_mul
    apply (memLp_two_iff_integrable_sq _).2 hω
    exact (hx.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  have hCd : Integrable (fun ω => (r-l) * ∫ s, (x s ω)^2 ∂ν) μ :=
    hsq.integral_prod_right.const_mul _
  have hId : Integrable (fun ω => (∫ s, x s ω ∂ν)^2) μ := by
    apply hCd.mono' (hd.measurable.pow_const 2).aestronglyMeasurable
    simpa only [Real.norm_eq_abs, abs_pow, sq_abs] using hpoint
  refine ⟨(memLp_two_iff_integrable_sq hd.aestronglyMeasurable).2 hId, ?_⟩
  apply Real.sqrt_le_iff.mpr ⟨mul_nonneg (sub_nonneg.mpr hlr) hM0, ?_⟩
  have hE := integral_mono_ae hId hCd hpoint
  rw [integral_const_mul, ← integral_integral_swap (f := fun s ω => (x s ω)^2) hsq] at hE
  have hi : ∫ s, (∫ ω, (x s ω)^2 ∂μ) ∂ν ≤ ∫ _s, M^2 ∂ν := by
    apply integral_mono_ae hsq.integral_prod_left (integrable_const _)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := r))] with s hs
    exact (Real.sqrt_le_iff.mp (hM s hs)).2
  rw [integral_const, smul_eq_mul, hmass] at hi
  exact hE.trans ((mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr hlr)).trans_eq (by ring))

/-- The integral admits a past-measurable version when all its sections do.
The integrand needs joint measurability only for the ambient sigma-algebra. -/
theorem delay_aestronglyMeasurable {Ω : Type*} {m : MeasurableSpace Ω} [m0 : MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {x : ℝ → Ω → ℝ} {l r M : ℝ} (hlr : l ≤ r)
    (hx : Measurable (uncurry x)) (hLp : ∀ s ∈ Icc l r, MemLp (x s) 2 μ)
    (hM : ∀ s ∈ Icc l r, Real.sqrt (∫ ω, (x s ω)^2 ∂μ) ≤ M)
    (hm : m ≤ m0)
    (hadapt : ∀ s ∈ Icc l r, AEStronglyMeasurable[m] (x s) μ) :
    AEStronglyMeasurable[m] (fun ω => ∫ s in Icc l r, x s ω) μ := by
  let ν := (volume : Measure ℝ).restrict (Icc l r)
  let d := fun ω => ∫ s, x s ω ∂ν
  let c := μ[d | m]
  let z := d - c
  have hd : MemLp d 2 μ := (delay_memLp_bound μ hlr hx hLp hM).1
  have hc : MemLp c 2 μ := hd.condExp (by norm_num)
  have hz : MemLp z 2 μ := hd.sub hc
  have hcm : StronglyMeasurable[m] c := stronglyMeasurable_condExp
  have hzero : μ[z | m] =ᵐ[μ] 0 := by
    have hh := condExp_sub (hd.integrable (by norm_num)) (hc.integrable (by norm_num)) m
    rw [condExp_of_stronglyMeasurable hm hcm (hc.integrable (by norm_num))] at hh
    simpa [z, c] using hh
  have horth (y : Ω → ℝ) (hy : AEStronglyMeasurable[m] y μ) (hy2 : MemLp y 2 μ) :
      ∫ ω, y ω * z ω ∂μ = 0 := by
    have hy' := hy.congr hy2.coeFn_toLp.symm
    have hz' := (hz.condExpL2_ae_eq_condExp (𝕜 := ℝ) hm).trans hzero
    have hi := inner_condExpL2_eq_inner_fun (𝕜 := ℝ) hm (hz.toLp z) (hy2.toLp y) hy'
    simp only [L2.inner_def, RCLike.inner_apply, conj_trivial] at hi
    calc
      _ = ∫ ω, hy2.toLp y ω * hz.toLp z ω ∂μ := by
        exact integral_congr_ae (hy2.coeFn_toLp.symm.mul hz.coeFn_toLp.symm)
      _ = _ := hi.symm.trans <| (integral_congr_ae ((EventuallyEq.rfl (f := (hy2.toLp y : Ω → ℝ))).mul hz')).trans (by simp)
  have hxprod : MemLp (uncurry x) 2 (ν.prod μ) :=
    (memLp_two_iff_integrable_sq hx.aestronglyMeasurable).2 (delay_square_integrable μ hx hLp hM)
  have hprod : Integrable (uncurry (fun s ω => x s ω * z ω)) (ν.prod μ) :=
    hxprod.integrable_mul (hz.comp_snd ν)
  have hdz : ∫ ω, d ω * z ω ∂μ = 0 := by
    simp only [d, ← integral_mul_const, ← integral_integral_swap hprod]
    apply (integral_congr_ae (g := fun _s => (0 : ℝ)) ?_).trans (integral_zero _ _)
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := l) (b := r))] with s hs
    exact horth _ (hadapt s hs) (hLp s hs)
  have hzsq : ∫ ω, z ω ^ 2 ∂μ = 0 := by
    calc
      _ = ∫ ω, (d*z) ω - (c*z) ω ∂μ := by
        apply integral_congr_ae (Eventually.of_forall _)
        intro ω
        simp only [Pi.mul_apply, z, Pi.sub_apply]
        ring
      _ = _ := by
        rw [integral_sub (hd.integrable_mul hz) (hc.integrable_mul hz)]
        simpa [Pi.mul_apply] using sub_eq_zero.mpr (hdz.trans (horth _ hcm.aestronglyMeasurable hc).symm)
  have hz0 := (integral_eq_zero_iff_of_nonneg (fun ω => sq_nonneg (z ω)) hz.integrable_sq).1 hzsq
  apply hcm.aestronglyMeasurable.congr
  filter_upwards [hz0] with ω hω
  change (d ω - c ω)^2 = 0 at hω
  exact ((sub_eq_zero.mp (sq_eq_zero_iff.mp hω))).symm

end Form21572

open MeasureTheory
open scoped ENNReal

namespace Form21572

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω}
variable {F : Filtration ℝ mΩ} {ξ x : ℝ → Ω → ℝ}
variable {a0 a1 b σ h : ℝ}

private theorem quad_integrable {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (c d : ℝ) : Integrable (fun ω => quad c d (f ω) (g ω)) μ := by
  have h := (hf.add (hg.const_mul c)).integrable_sq.add
    (hg.integrable_sq.const_mul (d-c^2))
  exact h.congr (Filter.Eventually.of_forall fun ω => (quad_eq_squares c d (f ω) (g ω)).symm)

private theorem integral_quad_eq {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    (c d : ℝ) : (∫ ω, quad c d (f ω) (g ω) ∂μ) =
      (∫ ω, (f ω+c*g ω)^2 ∂μ) + (d-c^2)*(∫ ω, (g ω)^2 ∂μ) := by
  simp_rw [quad_eq_squares]
  have hfg : MemLp (fun ω => f ω+c*g ω) 2 μ := hf.add (hg.const_mul c)
  rw [integral_add hfg.integrable_sq
      (hg.integrable_sq.const_mul (d-c^2)), integral_const_mul]

private theorem qrms_sq_eq_quad (c d : ℝ) (hd : c^2 < d) (f g : Ω → ℝ) :
    qrms μ c d f g ^ 2 = ∫ ω, quad c d (f ω) (g ω) ∂μ := by
  change (Real.sqrt (∫ ω, quad c d (f ω) (g ω) ∂μ)) ^ 2 = _
  exact Real.sq_sqrt (integral_nonneg fun ω => quad_nonneg hd.le (f ω) (g ω))

private theorem rms_le_qrms {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {c d : ℝ} (hd : c^2 < d) :
    rms μ f ≤ Real.sqrt (d/(d-c^2)) * qrms μ c d f g := by
  have hk : 0 ≤ d/(d-c^2) := div_nonneg (le_trans (sq_nonneg c) hd.le) (by linarith)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (qrms_nonneg μ c d f g))
  rw [rms_sq, mul_pow, Real.sq_sqrt hk, qrms_sq_eq_quad c d hd, ← integral_const_mul]
  exact integral_mono hf.integrable_sq ((quad_integrable hf hg c d).const_mul _) fun ω =>
    projection_sq_le_quad hd (f ω) (g ω)

variable [IsProbabilityMeasure μ]

private theorem noise_qrms (noise : LaggedNoise μ F h ξ)
    (sol : Solution μ F a0 a1 b σ h ξ x) (Q : QuadraticCertificate a0 a1 b σ h)
    {u : ℝ} (hu : 0 < u) (hh : 0 < h) :
    qrms μ Q.c Q.d
      (fun ω => a0*x (u-h) ω + a1*x (u-2*h) ω+(σ*x (u-h) ω)*ξ u ω) (x (u-h)) ≤
      Q.ell * qrms μ Q.c Q.d (x (u-h)) (x (u-2*h)) := by
  let X := x (u-h)
  let Z := x (u-2*h)
  let w : Ω → ℝ := fun ω => a0*X ω+a1*Z ω
  let v : Ω → ℝ := fun ω => σ*X ω
  let N : Ω → ℝ := fun ω => w ω+v ω*ξ u ω
  change qrms μ Q.c Q.d N X ≤ Q.ell * qrms μ Q.c Q.d X Z
  have hX : MemLp X 2 μ := sol.memLp _
  have hZ : MemLp Z 2 μ := sol.memLp _
  have hw : MemLp w 2 μ := (hX.const_mul a0).add (hZ.const_mul a1)
  have hv : MemLp v 2 μ := hX.const_mul σ
  have hmX : Measurable[F (u-h)] X := sol.adapted _
  have hmZ : Measurable[F (u-h)] Z := (sol.adapted (u-2*h)).mono (F.mono (by linarith)) le_rfl
  have hmw : Measurable[F (u-h)] w := (measurable_const.mul hmX).add (measurable_const.mul hmZ)
  have hmv : Measurable[F (u-h)] v := measurable_const.mul hmX
  have hN : MemLp N 2 μ := hw.add
    (memLp_mul_noise (F.le (u-h)) hmv hv (noise.memLp _ hu) (noise.second _ hu))
  have hWm : Measurable[F (u-h)] (fun ω => w ω+Q.c*X ω) := hmw.add (measurable_const.mul hmX)
  have hWlp : MemLp (fun ω => w ω+Q.c*X ω) 2 μ := hw.add (hX.const_mul Q.c)
  have E := integral_sq_add_mul_noise (F.le (u-h)) hWm hmv hWlp hv
    (noise.memLp _ hu) (noise.mean _ hu) (noise.second _ hu)
  have hE : (∫ ω, (N ω+Q.c*X ω)^2 ∂μ) =
      (∫ ω, (w ω+Q.c*X ω)^2 ∂μ)+(∫ ω, (v ω)^2 ∂μ) := by
    rw [← E]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by dsimp [N]; ring
  have hEv : (∫ ω, (v ω)^2 ∂μ) = ∫ ω, σ^2*(X ω)^2 ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun ω => by dsimp [v]; ring
  apply le_of_sq_le_sq _ (mul_nonneg Q.ell_pos.le (qrms_nonneg μ Q.c Q.d X Z))
  rw [mul_pow, qrms_sq_eq_quad Q.c Q.d Q.pos, qrms_sq_eq_quad Q.c Q.d Q.pos,
      integral_quad_eq hN hX, hE, hEv]
  rw [add_right_comm, ← integral_quad_eq hw hX, ← integral_add
    (quad_integrable hw hX Q.c Q.d) (hX.integrable_sq.const_mul (σ^2)), ← integral_const_mul]
  exact integral_mono ((quad_integrable hw hX Q.c Q.d).add (hX.integrable_sq.const_mul (σ^2)))
    ((quad_integrable hX hZ Q.c Q.d).const_mul (Q.ell^2)) fun ω => Q.matrix (X ω) (Z ω)

private theorem quad_step (noise : LaggedNoise μ F h ξ)
    (sol : Solution μ F a0 a1 b σ h ξ x) (Q : QuadraticCertificate a0 a1 b σ h)
    (hh : 0 < h) {u M : ℝ} (hu : 0 < u)
    (past : ∀ s ∈ Set.Icc (u-2*h) (u-h), qrms μ Q.c Q.d (x s) (x (s-h)) ≤ M) :
    qrms μ Q.c Q.d (x u) (x (u-h)) ≤
      (Q.ell + |b| *h*Real.sqrt (Q.d/(Q.d-Q.c^2))) * M := by
  let c := Q.c
  let d := Q.d
  let k := Real.sqrt (d/(d-c^2))
  let N : Ω → ℝ := fun ω => a0*x (u-h) ω+a1*x (u-2*h) ω+(σ*x (u-h) ω)*ξ u ω
  have hist : u-h ∈ Set.Icc (u-2*h) (u-h) := ⟨by linarith, le_rfl⟩
  have hcurrent : qrms μ c d (x (u-h)) (x (u-2*h)) ≤ M := by
    have ht : u-h-h = u-2*h := by ring
    simpa only [ht] using past (u-h) hist
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hd := delay_memLp_bound μ (show u-2*h ≤ u-h by linarith) sol.joint
    (fun s _ => sol.memLp s) (M := k*M) (fun s hs =>
      (rms_le_qrms (sol.memLp s) (sol.memLp (s-h)) Q.pos).trans
        (mul_le_mul_of_nonneg_left (past s hs) hk))
  have hd' : MemLp (distributed h u x) 2 μ := hd.1
  have hD : rms μ (distributed h u x) ≤ h*(k*M) := by
    have he : u-h-(u-2*h) = h := by ring
    simpa only [rms, distributed, he] using hd.2
  have hX : MemLp (x (u-h)) 2 μ := sol.memLp _
  have hz : MemLp (x (u-2*h)) 2 μ := sol.memLp _
  have hσ : Measurable[F (u-h)] (fun ω => σ*x (u-h) ω) :=
    measurable_const.mul (sol.adapted _)
  have hN : MemLp N 2 μ := ((hX.const_mul a0).add (hz.const_mul a1)).add
    (memLp_mul_noise (F.le (u-h)) hσ (hX.const_mul σ) (noise.memLp _ hu) (noise.second _ hu))
  rw [qrms_congr (sol.equation u hu) Filter.EventuallyEq.rfl]
  change qrms μ c d (update a0 a1 b σ h ξ x u) (x (u-h)) ≤ (Q.ell+|b| *h*k)*M
  have heq : update a0 a1 b σ h ξ x u = fun ω => N ω + b*distributed h u x ω := by
    funext ω
    dsimp [update, N]
    ring
  rw [heq]
  calc
    _ ≤ qrms μ c d N (x (u-h)) + rms μ (fun ω => b*distributed h u x ω) :=
      qrms_add_left Q.pos hN hX (hd'.const_mul b)
    _ ≤ Q.ell*M+|b| *(h*(k*M)) := by
      apply add_le_add
      · exact (noise_qrms noise sol Q hu hh).trans (mul_le_mul_of_nonneg_left hcurrent Q.ell_pos.le)
      · rw [rms_mul_const]
        exact mul_le_mul_of_nonneg_left hD (abs_nonneg _)
    _ = _ := by ring

private theorem old_rate_nonneg : 0 ≤ oldRate a0 a1 b σ h :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

private theorem scalar_step (noise : LaggedNoise μ F h ξ)
    (sol : Solution μ F a0 a1 b σ h ξ x) (hh : 0 < h) {u M : ℝ} (hu : 0 < u)
    (past : ∀ s ∈ Set.Icc (u-2*h) (u-h), rms μ (x s) ≤ M) :
    rms μ (x u) ≤ Real.sqrt (oldRate a0 a1 b σ h)*M := by
  let X := x (u-h)
  let Z := x (u-2*h)
  let U := distributed h u x
  let v : Ω → ℝ := fun ω => σ*X ω
  let D : Ω → ℝ := fun ω => a0*X ω+a1*Z ω+b*U ω
  let S := |a0| + |a1| + |b| *h
  have hLR : u-2*h ≤ u-h := by linarith
  have hXM : rms μ X ≤ M := past _ ⟨hLR, le_rfl⟩
  have hZM : rms μ Z ≤ M := past _ ⟨le_rfl, hLR⟩
  have hM : 0 ≤ M := (rms_nonneg μ X).trans hXM
  have hX : MemLp X 2 μ := sol.memLp _
  have hZ : MemLp Z 2 μ := sol.memLp _
  have hDelay := delay_memLp_bound μ hLR sol.joint (fun s _ => sol.memLp s) past
  have hU : MemLp U 2 μ := hDelay.1
  have hUM : rms μ U ≤ h*M := by
    have he : u-h-(u-2*h) = h := by ring
    simpa only [rms, U, distributed, he] using hDelay.2
  have hD : MemLp D 2 μ := ((hX.const_mul a0).add (hZ.const_mul a1)).add (hU.const_mul b)
  have hv : MemLp v 2 μ := hX.const_mul σ
  have hmX : Measurable[F (u-h)] X := sol.adapted _
  have hmZ : Measurable[F (u-h)] Z := (sol.adapted (u-2*h)).mono (F.mono hLR) le_rfl
  have hmv : Measurable[F (u-h)] v := measurable_const.mul hmX
  have hadapt : ∀ s ∈ Set.Icc (u-2*h) (u-h), AEStronglyMeasurable[F (u-h)] (x s) μ := by
    intro s hs
    exact ((sol.adapted s).mono (F.mono hs.2) le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hUae : AEStronglyMeasurable[F (u-h)] U μ :=
    delay_aestronglyMeasurable μ hLR sol.joint (fun s _ => sol.memLp s) past (F.le (u-h)) hadapt
  have hDae : AEStronglyMeasurable[F (u-h)] D μ :=
    ((measurable_const.mul hmX).add (measurable_const.mul hmZ)).stronglyMeasurable.aestronglyMeasurable.add
      (hUae.const_smul b)
  have ha0X : MemLp (fun ω => a0*X ω) 2 μ := hX.const_mul a0
  have ha1Z : MemLp (fun ω => a1*Z ω) 2 μ := hZ.const_mul a1
  have hbU : MemLp (fun ω => b*U ω) 2 μ := hU.const_mul b
  have hp := rms_add ha0X ha1Z
  have hDM : rms μ D ≤ S*M := by
    calc
      _ ≤ rms μ (fun ω => a0*X ω+a1*Z ω) + rms μ (fun ω => b*U ω) :=
        rms_add (ha0X.add ha1Z) hbU
      _ ≤ (rms μ (fun ω => a0*X ω)+rms μ (fun ω => a1*Z ω)) + rms μ (fun ω => b*U ω) :=
        add_le_add hp le_rfl
      _ ≤ (|a0| *M+|a1| *M)+|b| *(h*M) := by
        simp only [rms_mul_const]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hXM (abs_nonneg _))
          (mul_le_mul_of_nonneg_left hZM (abs_nonneg _)))
          (mul_le_mul_of_nonneg_left hUM (abs_nonneg _))
      _ = S*M := by dsimp [S]; ring
  have hvM : rms μ v ≤ |σ| *M := by
    change rms μ (fun ω => σ*X ω) ≤ _
    rw [rms_mul_const]
    exact mul_le_mul_of_nonneg_left hXM (abs_nonneg _)
  have hE := integral_sq_add_mul_noise_ae (F.le (u-h)) hDae hmv hD hv
    (noise.memLp _ hu) (noise.mean _ hu) (noise.second _ hu)
  rw [rms_congr (sol.equation u hu)]
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) hM)
  rw [rms_sq, mul_pow, Real.sq_sqrt old_rate_nonneg]
  change (∫ ω, (D ω+v ω*ξ u ω)^2 ∂μ) ≤ _
  rw [hE, ← rms_sq μ D, ← rms_sq μ v]
  have hS : 0 ≤ S := add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) hh.le)
  calc
    _ ≤ (S*M)^2+(|σ| *M)^2 := add_le_add
      ((sq_le_sq₀ (rms_nonneg μ D) (mul_nonneg hS hM)).mpr hDM)
      ((sq_le_sq₀ (rms_nonneg μ v) (mul_nonneg (abs_nonneg _) hM)).mpr hvM)
    _ = _ := by unfold oldRate; dsimp [S]; rw [mul_pow, mul_pow, sq_abs]; ring

/-- The constants are chosen before the probability space, law, solution, and initial bound. -/
def UniformStable.{u} (a0 a1 b σ h : ℝ) : Prop :=
  ∃ (C γ : ℝ), 0 < C ∧ 0 < γ ∧
    ∀ (Ω : Type u) [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (F : Filtration ℝ mΩ) (ξ x : ℝ → Ω → ℝ),
      LaggedNoise μ F h ξ → Solution μ F a0 a1 b σ h ξ x →
      ∀ H : ℝ, 0 ≤ H → (∀ t ∈ Set.Icc (-2*h) 0, rms μ (x t) ≤ H) →
        ∀ t, 0 ≤ t → (∫ ω, (x t ω)^2 ∂μ) ≤ C*H^2*Real.exp (-γ*t)

omit [IsProbabilityMeasure μ] in
private theorem square_exponential_bound {f : Ω → ℝ} (C B γ t : ℝ)
    (hC : 0 ≤ C) (hB : 0 ≤ B)
    (h : rms μ f ≤ C*B*Real.exp (-γ*t)) :
    (∫ ω, (f ω)^2 ∂μ) ≤ C^2*B^2*Real.exp (-(2*γ)*t) := by
  rw [← rms_sq μ f]
  calc
    _ ≤ (C*B*Real.exp (-γ*t))^2 :=
      (sq_le_sq₀ (rms_nonneg μ f) (mul_nonneg (mul_nonneg hC hB) (Real.exp_pos _).le)).mpr h
    _ = _ := by
      rw [mul_pow, mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      congr 2
      ring

/-- The original sufficient region remains valid under the conditional noise hypotheses. -/
theorem uniform_stable_of_old (hh : 0 < h) (ho : oldRegion a0 a1 b σ h) :
    UniformStable a0 a1 b σ h := by
  let q := Real.sqrt (oldRate a0 a1 b σ h)
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq : q < 1 := by
    change oldRate a0 a1 b σ h < 1 at ho
    simpa [q] using Real.sqrt_lt_sqrt (old_rate_nonneg (a0 := a0) (a1 := a1)
      (b := b) (σ := σ) (h := h)) ho
  obtain ⟨C, γ, hC, hγ, compare⟩ := uniform_exponential_comparison h q hh hq0 hq
  refine ⟨C^2, 2*γ, sq_pos_of_pos hC, mul_pos two_pos hγ, ?_⟩
  intro Ω mΩ μ inst F ξ x noise sol H hH hist t ht
  have init : ∀ s ∈ Set.Icc (-h) h, rms μ (x s) ≤ H := by
    intro s hs
    by_cases h0 : s ≤ 0
    · exact hist s ⟨by linarith [hs.1], h0⟩
    · have hstep := scalar_step noise sol hh (lt_of_not_ge h0) (M := H) fun r hr =>
        hist r ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩
      exact hstep.trans (mul_le_of_le_one_left hH hq.le)
  have bound := compare H (fun s => rms μ (x s)) hH init
    (fun u M hu past => scalar_step noise sol hh (hh.trans hu) past) t ht
  exact square_exponential_bound C H γ t hC.le hH bound

/-- The quadratic certificate gives an exponential estimate for every allowed solution. -/
theorem uniform_stable_of_quadratic (hh : 0 < h) (Q : QuadraticCertificate a0 a1 b σ h) :
    UniformStable a0 a1 b σ h := by
  let k := Real.sqrt (Q.d/(Q.d-Q.c^2))
  let L := Real.sqrt (oldRate a0 a1 b σ h)
  let A := max 1 L + Real.sqrt Q.d
  let q := Q.ell+|b| *h*k
  have hk : 0 < k := by
    apply Real.sqrt_pos.2
    exact div_pos ((sq_nonneg Q.c).trans_lt Q.pos) (sub_pos.2 Q.pos)
  have hA : 0 < A := add_pos_of_pos_of_nonneg (zero_lt_one.trans_le (le_max_left _ _))
    (Real.sqrt_nonneg _)
  have hq0 : 0 ≤ q := add_nonneg Q.ell_pos.le <|
    mul_nonneg (mul_nonneg (abs_nonneg _) hh.le) hk.le
  obtain ⟨C, γ, hC, hγ, compare⟩ := uniform_exponential_comparison h q hh hq0 Q.contraction
  have hK : 0 < k*C*A := mul_pos (mul_pos hk hC) hA
  refine ⟨(k*C*A)^2, 2*γ, sq_pos_of_pos hK, mul_pos two_pos hγ, ?_⟩
  intro Ω mΩ μ inst F ξ x noise sol H hH hist t ht
  let Y : ℝ → ℝ := fun s => qrms μ Q.c Q.d (x s) (x (s-h))
  have init : ∀ s ∈ Set.Icc (-h) h, Y s ≤ A*H := by
    intro s hs
    have hp : rms μ (x (s-h)) ≤ H := hist _ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hx : rms μ (x s) ≤ max 1 L*H := by
      by_cases h0 : s ≤ 0
      · exact (hist s ⟨by linarith [hs.1], h0⟩).trans (by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_max_left 1 L) hH)
      · exact (scalar_step noise sol hh (lt_of_not_ge h0) (M := H) fun r hr =>
          hist r ⟨by linarith [hr.1], by linarith [hr.2, hs.2]⟩).trans
          (mul_le_mul_of_nonneg_right (le_max_right 1 L) hH)
    exact (qrms_le Q.pos (sol.memLp s) (sol.memLp (s-h))).trans <| by
      rw [show A*H = max 1 L*H+Real.sqrt Q.d*H by dsimp [A]; ring]
      exact add_le_add hx (mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _))
  have bound := compare (A*H) Y (mul_nonneg hA.le hH) init
    (fun u M hu past => quad_step noise sol Q hh (hh.trans hu) past) t ht
  have hR : rms μ (x t) ≤ (k*C*A)*H*Real.exp (-γ*t) := by
    calc
      _ ≤ k*Y t := rms_le_qrms (sol.memLp t) (sol.memLp (t-h)) Q.pos
      _ ≤ k*(C*(A*H)*Real.exp (-γ*t)) := mul_le_mul_of_nonneg_left bound hk.le
      _ = _ := by ring
  exact square_exponential_bound (k*C*A) H γ t hK.le hH hR

/-- The old and the quadratic regions are interpreted in exactly the same model. -/
theorem uniform_stable_of_union (hh : 0 < h)
    (H : oldRegion a0 a1 b σ h ∨ Nonempty (QuadraticCertificate a0 a1 b σ h)) :
    UniformStable a0 a1 b σ h := by
  rcases H with ho | hQ
  · exact uniform_stable_of_old hh ho
  · obtain ⟨Q⟩ := hQ
    exact uniform_stable_of_quadratic hh Q

/-- A stable coefficient tuple in the quadratic region lies strictly outside (2.5). -/
theorem strictly_beyond_old :
    UniformStable (1/4) (1/4) (1/1000) (9/10) 1 ∧
      ¬ oldRegion (1/4) (1/4) (1/1000) (9/10) 1 :=
  ⟨uniform_stable_of_quadratic (by norm_num) positiveWitness, positiveWitness_not_oldRegion⟩

/-- Parameters in the source equation, including the length of the delay window. -/
structure Parameters where
  a0 : ℝ
  a1 : ℝ
  b : ℝ
  σ : ℝ
  h : ℝ

def shaikhetRegion : Set Parameters :=
  {p | 0 < p.h ∧ oldRegion p.a0 p.a1 p.b p.σ p.h}

def sufficientRegion : Set Parameters :=
  shaikhetRegion ∪ {p | 0 < p.h ∧ Nonempty (QuadraticCertificate p.a0 p.a1 p.b p.σ p.h)}

theorem sufficientRegion_stable {p : Parameters} (hp : p ∈ sufficientRegion) :
    UniformStable p.a0 p.a1 p.b p.σ p.h := by
  change (0 < p.h ∧ oldRegion p.a0 p.a1 p.b p.σ p.h) ∨
    (0 < p.h ∧ Nonempty (QuadraticCertificate p.a0 p.a1 p.b p.σ p.h)) at hp
  rcases hp with ⟨hh, ho⟩ | ⟨hh, hQ⟩
  · exact uniform_stable_of_old hh ho
  · obtain ⟨Q⟩ := hQ
    exact uniform_stable_of_quadratic hh Q

/-- The sufficient union strictly enlarges region (2.5), with the same model on each side. -/
theorem shaikhetRegion_ssubset : shaikhetRegion ⊂ sufficientRegion := by
  apply Set.ssubset_iff_subset_ne.mpr
  refine ⟨Set.subset_union_left, ?_⟩
  intro heq
  let w : Parameters := ⟨1/4, 1/4, 1/1000, 9/10, 1⟩
  have hw : w ∈ sufficientRegion := Or.inr ⟨by norm_num [w], ⟨positiveWitness⟩⟩
  have ho : w ∈ shaikhetRegion := by rw [heq]; exact hw
  exact positiveWitness_not_oldRegion ho.2

end Form21572

namespace Form21572

variable {β : Type*}

/-- Stage `n` has been constructed through time `n * h`. The update uses the
preceding stage on the new left-open, right-closed interval. -/
noncomputable def stepStage (h : ℝ) (φ : ℝ → β) (U : (ℝ → β) → ℝ → β) :
    ℕ → ℝ → β
  | 0 => φ
  | n + 1 => fun u =>
      if u ≤ (n : ℝ) * h then stepStage h φ U n u
      else if u ≤ ((n + 1 : ℕ) : ℝ) * h then U (stepStage h φ U n) u
      else φ u

variable {h : ℝ} {φ : ℝ → β} {U : (ℝ → β) → ℝ → β}

@[simp] theorem stepStage_zero : stepStage h φ U 0 = φ := by
  simp only [stepStage]

theorem stepStage_succ_of_le {n : ℕ} {u : ℝ} (hu : u ≤ (n : ℝ) * h) :
    stepStage h φ U (n + 1) u = stepStage h φ U n u := by
  simp only [stepStage, ite_eq_left hu]

theorem stepStage_succ_of_mem {n : ℕ} {u : ℝ}
    (hu : u ∈ Set.Ioc ((n : ℝ) * h) (((n + 1 : ℕ) : ℝ) * h)) :
    stepStage h φ U (n + 1) u = U (stepStage h φ U n) u := by
  simp only [stepStage, ite_eq_right (not_le.mpr hu.1), ite_eq_left hu.2]

theorem stepStage_succ_of_lt (hh : 0 ≤ h) {n : ℕ} {u : ℝ}
    (hu : ((n + 1 : ℕ) : ℝ) * h < u) : stepStage h φ U (n + 1) u = φ u := by
  have hcut : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_succ n)) hh
  simp only [stepStage, ite_eq_right (not_le.mpr (hcut.trans_lt hu)),
    ite_eq_right (not_le.mpr hu)]

theorem stepStage_stable (hh : 0 ≤ h) {n m : ℕ} (hnm : n ≤ m) {u : ℝ}
    (hu : u ≤ (n : ℝ) * h) : stepStage h φ U m u = stepStage h φ U n u := by
  induction hnm with
  | refl => rfl
  | @step m hnm ih =>
      rw [stepStage_succ_of_le (hu.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hnm) hh)), ih]

/-- Read the solution at the first stage containing the time in question. -/
noncomputable def stepSolution (h : ℝ) (φ : ℝ → β) (U : (ℝ → β) → ℝ → β) (u : ℝ) : β :=
  stepStage h φ U (Nat.ceil (u / h)) u

theorem stepSolution_eq_stage (hh : 0 < h) {n : ℕ} {u : ℝ}
    (hu : u ≤ (n : ℝ) * h) : stepSolution h φ U u = stepStage h φ U n u := by
  have hceil : Nat.ceil (u / h) ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr hu)
  have hbound : u ≤ (Nat.ceil (u / h) : ℝ) * h :=
    (div_le_iff₀ hh).mp (Nat.le_ceil (u / h))
  exact (stepStage_stable hh.le hceil hbound).symm

theorem stepSolution_history (hh : 0 < h) {u : ℝ} (hu : u ≤ 0) :
    stepSolution h φ U u = φ u := by
  simpa using (stepSolution_eq_stage (φ := φ) (U := U) hh (n := 0)
    (u := u) (by simpa using hu))

theorem stepSolution_eventually_stage (hh : 0 < h) (u : ℝ) :
    ∀ᶠ n in Filter.atTop, stepStage h φ U n u = stepSolution h φ U u := by
  refine Filter.eventually_atTop.mpr ⟨Nat.ceil (u / h), fun n hn => ?_⟩
  exact (stepSolution_eq_stage hh ((div_le_iff₀ hh).mp (Nat.ceil_le.mp hn))).symm

theorem stepSolution_eq_update (hh : 0 < h)
    (hU : ∀ (x y : ℝ → β) (u : ℝ), 0 < u →
      Set.EqOn x y (Set.Icc (u - 2 * h) (u - h)) → U x u = U y u)
    {u : ℝ} (hu : 0 < u) : stepSolution h φ U u = U (stepSolution h φ U) u := by
  have hpos : 0 < Nat.ceil (u / h) := Nat.ceil_pos.mpr (div_pos hu hh)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
  have hleft : (n : ℝ) * h < u := (lt_div_iff₀ hh).mp
    (Nat.lt_ceil.mp (by rw [hn]; exact Nat.lt_succ_self n))
  have hright : u ≤ ((n + 1 : ℕ) : ℝ) * h :=
    (div_le_iff₀ hh).mp (Nat.ceil_le.mp hn.le)
  rw [stepSolution_eq_stage hh hright, stepStage_succ_of_mem ⟨hleft, hright⟩]
  apply hU _ _ u hu
  intro s hs
  have hdelay : u - h ≤ (n : ℝ) * h := sub_le_iff_le_add.mpr (by
    simpa only [Nat.cast_succ, add_mul, one_mul] using hright)
  exact (stepSolution_eq_stage hh (hs.2.trans hdelay)).symm

theorem exists_stepSolution (hh : 0 < h)
    (hU : ∀ (x y : ℝ → β) (u : ℝ), 0 < u →
      Set.EqOn x y (Set.Icc (u - 2 * h) (u - h)) → U x u = U y u) :
    ∃ x : ℝ → β, (∀ u ≤ 0, x u = φ u) ∧ (∀ u, 0 < u → x u = U x u) :=
  ⟨stepSolution h φ U, fun _ => stepSolution_history hh, fun _ => stepSolution_eq_update hh hU⟩

end Form21572

namespace Form21572

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {h : ℝ} {φ : ℝ → Ω → E} {U : (ℝ → Ω → E) → ℝ → Ω → E}

/-- Joint measurability on each stage passes to the solution on their countable cover. -/
theorem measurable_stepSolution (hh : 0 < h)
    (hstage : ∀ n, Measurable (Function.uncurry (stepStage h φ U n))) :
    Measurable (Function.uncurry (stepSolution h φ U)) := by
  intro A hA
  have hpreimage : Function.uncurry (stepSolution h φ U) ⁻¹' A =
      ⋃ n : ℕ, (Prod.fst ⁻¹' Set.Iic ((n : ℝ) * h)) ∩
        (Function.uncurry (stepStage h φ U n) ⁻¹' A) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Iic,
      Function.uncurry]
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := exists_nat_ge (p.1 / h)
      have hcut : p.1 ≤ (n : ℝ) * h := (div_le_iff₀ hh).mp hn
      exact ⟨n, hcut, by rwa [← stepSolution_eq_stage hh hcut]⟩
    · rintro ⟨n, hcut, hp⟩
      rwa [stepSolution_eq_stage hh hcut]
  rw [hpreimage]
  exact MeasurableSet.iUnion fun n =>
    (measurable_fst measurableSet_Iic).inter (hstage n hA)

end Form21572

open MeasureTheory
open scoped ENNReal

namespace Form21572

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
variable {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {F : Filtration ℝ mΩ} {ξ : ℝ → Ω → ℝ}
variable {a0 a1 b σ h : ℝ}

private theorem distributed_joint {x : ℝ → Ω → ℝ}
    (hx : Measurable (Function.uncurry x)) : Measurable (Function.uncurry (distributed h · x)) := by
  let S : Set ((ℝ × Ω) × ℝ) := {p | p.1.1 - 2*h ≤ p.2 ∧ p.2 ≤ p.1.1-h}
  have hS : MeasurableSet S :=
    (measurableSet_le (measurable_fst.fst.sub measurable_const) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.fst.sub measurable_const))
  let g : (ℝ × Ω) × ℝ → ℝ := fun p => x p.2 p.1.2
  have hg : Measurable g := hx.comp (measurable_snd.prodMk measurable_fst.snd)
  have hIntegral := (hg.indicator hS).stronglyMeasurable.integral_prod_right' (ν := volume)
  have heq : (fun p : ℝ × Ω => ∫ s, S.indicator g (p, s)) =
      Function.uncurry (distributed h · x) := by
    funext p
    change (∫ s, S.indicator g (p, s)) = ∫ s in Set.Icc (p.1-2*h) (p.1-h), x s p.2
    rw [← integral_indicator measurableSet_Icc]; rfl
  rw [← heq]
  exact hIntegral.measurable

private theorem update_joint {x : ℝ → Ω → ℝ}
    (hx : Measurable (Function.uncurry x)) (hξ : Measurable (Function.uncurry ξ)) :
    Measurable (Function.uncurry (update a0 a1 b σ h ξ x)) := by
  have hx₀ : Measurable (fun p : ℝ × Ω => x (p.1-h) p.2) :=
    hx.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have hx₁ : Measurable (fun p : ℝ × Ω => x (p.1-2*h) p.2) :=
    hx.comp ((measurable_fst.sub measurable_const).prodMk measurable_snd)
  have hd : Measurable (fun p : ℝ × Ω => distributed h p.1 x p.2) := distributed_joint hx
  unfold update Function.uncurry
  exact (((measurable_const.mul hx₀).add (measurable_const.mul hx₁)).add
    (measurable_const.mul hd)).add ((measurable_const.mul hx₀).mul hξ)

omit mΩ in
private theorem update_local {x y : ℝ → Ω → ℝ} {u : ℝ} (hh : 0 < h)
    (eq : Set.EqOn x y (Set.Icc (u-2*h) (u-h))) :
    update a0 a1 b σ h ξ x u = update a0 a1 b σ h ξ y u := by
  have hLR : u-2*h ≤ u-h := by linarith
  have h0 := eq ⟨hLR, le_rfl⟩
  have h1 := eq ⟨le_rfl, hLR⟩
  funext ω
  have hD : distributed h u x ω = distributed h u y ω :=
    setIntegral_congr_fun measurableSet_Icc fun s hs => congrFun (eq hs) ω
  simp only [update, h0, h1, hD]

/-- Completeness here is relative to all ambient null sets of the probability law. -/
def CompleteFiltration (μ : Measure Ω) (F : Filtration ℝ mΩ) : Prop :=
  ∀ t (s : Set Ω), μ s = 0 → MeasurableSet[F t] s

omit [IsProbabilityMeasure μ] in
private theorem measurable_of_complete {m : MeasurableSpace Ω} {f : Ω → ℝ}
    (hcomplete : ∀ s : Set Ω, μ s = 0 → MeasurableSet[m] s)
    (hf : AEStronglyMeasurable[m] f μ) : Measurable[m] f := by
  let g := hf.mk f
  let n : Set Ω := {ω | f ω ≠ g ω}
  have hn : μ n = 0 := (ae_iff.mp hf.ae_eq_mk)
  have hnM : MeasurableSet[m] n := hcomplete n hn
  have hg : Measurable[m] g := hf.stronglyMeasurable_mk.measurable
  intro s hs
  have E : f ⁻¹' s = (g ⁻¹' s ∩ nᶜ) ∪ (f ⁻¹' s ∩ n) := by
    ext ω
    by_cases hw : f ω = g ω <;> simp [n, hw]
  rw [E]
  exact ((hg hs).inter hnM.compl).union
    (hcomplete _ (measure_mono_null Set.inter_subset_right hn))

private theorem update_controls {x : ℝ → Ω → ℝ} (hh : 0 < h)
    (noise : LaggedNoise μ F h ξ) (hcomp : CompleteFiltration μ F)
    (joint : Measurable (Function.uncurry x)) (past : ∀ t, Measurable[F t] (x t))
    (mom : ∀ t, MemLp (x t) 2 μ) {B : ℝ} (bound : ∀ t, rms μ (x t) ≤ B)
    {u : ℝ} (hu : 0 < u) :
    Measurable[F u] (update a0 a1 b σ h ξ x u) ∧
      MemLp (update a0 a1 b σ h ξ x u) 2 μ ∧
      rms μ (update a0 a1 b σ h ξ x u) ≤ (|a0| +|a1| +|b| *h+|σ|)*B := by
  let X := x (u-h)
  let Z := x (u-2*h)
  let D := distributed h u x
  let v : Ω → ℝ := fun ω => σ*X ω
  let n : Ω → ℝ := fun ω => v ω*ξ u ω
  let d : Ω → ℝ := fun ω => a0*X ω+a1*Z ω+b*D ω
  have hLR : u-2*h ≤ u-h := by linarith
  have hx : MemLp X 2 μ := mom _
  have hz : MemLp Z 2 μ := mom _
  have hmX : Measurable[F (u-h)] X := past _
  have hmZ : Measurable[F (u-h)] Z := (past (u-2*h)).mono (F.mono hLR) le_rfl
  have hmV : Measurable[F (u-h)] v := measurable_const.mul hmX
  have hv : MemLp v 2 μ := hx.const_mul σ
  have hn : MemLp n 2 μ :=
    memLp_mul_noise (F.le (u-h)) hmV hv (noise.memLp _ hu) (noise.second _ hu)
  have hdb : MemLp D 2 μ ∧ rms μ D ≤ (u-h-(u-2*h))*B :=
    delay_memLp_bound μ hLR joint (fun s _ => mom s) fun s _ => bound s
  have hdm : MemLp D 2 μ := hdb.1
  have hdB : rms μ D ≤ h*B := by
    have E : u-h-(u-2*h) = h := by ring
    simpa only [E] using hdb.2
  have hDa : Measurable[F (u-h)] D := by
    apply measurable_of_complete (hcomp (u-h))
    exact delay_aestronglyMeasurable μ hLR joint (fun s _ => mom s)
      (M := B) (fun s _ => bound s) (F.le (u-h)) fun s hs =>
        ((past s).mono (F.mono hs.2) le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hF : F (u-h) ≤ F u := F.mono (by linarith)
  have hDa' : Measurable[F (u-h)] d :=
    ((measurable_const.mul hmX).add (measurable_const.mul hmZ)).add (measurable_const.mul hDa)
  have hNa : Measurable[F u] n :=
    (hmV.mono hF le_rfl).mul (noise.adapted u hu)
  have hXZ : MemLp (fun ω => a0*X ω+a1*Z ω) 2 μ :=
    (hx.const_mul a0).add (hz.const_mul a1)
  have hdet : MemLp d 2 μ := hXZ.add (hdm.const_mul b)
  change Measurable[F u] (fun ω => d ω+n ω) ∧ MemLp (fun ω => d ω+n ω) 2 μ ∧ _
  refine ⟨(hDa'.mono hF le_rfl).add hNa, hdet.add hn, ?_⟩
  have hnr : rms μ n = |σ| *rms μ X := by
    have E := integral_sq_mul_noise (F.le (u-h)) hmV hv (noise.memLp _ hu) (noise.second _ hu)
    change Real.sqrt (∫ ω, (v ω*ξ u ω)^2 ∂μ) = _
    rw [E]
    exact rms_mul_const σ X
  calc
    _ ≤ rms μ d + rms μ n := rms_add hdet hn
    _ ≤ rms μ (fun ω => a0*X ω+a1*Z ω) + rms μ (fun ω => b*D ω) + rms μ n :=
      add_le_add (rms_add hXZ (hdm.const_mul b)) le_rfl
    _ ≤ rms μ (fun ω => a0*X ω)+rms μ (fun ω => a1*Z ω)+
        rms μ (fun ω => b*D ω) + rms μ n :=
      add_le_add (add_le_add (rms_add (hx.const_mul a0) (hz.const_mul a1)) le_rfl) le_rfl
    _ ≤ ((|a0| *B+|a1| *B)+|b| *(h*B))+|σ| *B := by
      simp only [rms_mul_const, hnr]
      exact add_le_add (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hdB (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left (bound _) (abs_nonneg _))
    _ = _ := by ring

/-- Construction on successive time intervals. The initial function is represented on
all times, with values outside `[-2*h,0]` chosen as zero if only a history is supplied. -/
theorem exists_solution_of_history (hh : 0 < h) (noise : LaggedNoise μ F h ξ)
    (hcomp : CompleteFiltration μ F) (φ : ℝ → Ω → ℝ)
    (hjoint : Measurable (Function.uncurry φ)) (hadapt : ∀ t, Measurable[F t] (φ t))
    (hmom : ∀ t, MemLp (φ t) 2 μ) {H : ℝ} (hbound : ∀ t, rms μ (φ t) ≤ H) :
    ∃ x : ℝ → Ω → ℝ, Solution μ F a0 a1 b σ h ξ x ∧ ∀ t ≤ 0, x t = φ t := by
  let U := update a0 a1 b σ h ξ
  let y := stepStage h φ U
  let K := |a0| +|a1| +|b| *h+|σ|
  have stage (n : ℕ) : Measurable (Function.uncurry (y n)) ∧
      (∀ t, Measurable[F t] (y n t)) ∧ (∀ t, MemLp (y n t) 2 μ) ∧
      ∃ B, H ≤ B ∧ ∀ t, rms μ (y n t) ≤ B := by
    induction n with
    | zero => exact ⟨hjoint, hadapt, hmom, H, le_rfl, hbound⟩
    | succ n ih =>
      obtain ⟨hJ, hA, hLp, B, hHB, hB⟩ := ih
      have hU := update_joint (a0 := a0) (a1 := a1) (b := b) (σ := σ) (h := h) hJ noise.joint
      have hJ' : Measurable (Function.uncurry (y (n+1))) := by
        change Measurable (fun p : ℝ × Ω => stepStage h φ U (n+1) p.1 p.2)
        simp only [stepStage, ite_apply]
        exact Measurable.ite (measurableSet_le measurable_fst measurable_const) hJ <|
          Measurable.ite (measurableSet_le measurable_fst measurable_const) hU hjoint
      have next (t : ℝ) : Measurable[F t] (y (n+1) t) ∧ MemLp (y (n+1) t) 2 μ ∧
          rms μ (y (n+1) t) ≤ max B (K*B) := by
        change Measurable[F t] (stepStage h φ U (n+1) t) ∧
          MemLp (stepStage h φ U (n+1) t) 2 μ ∧
          rms μ (stepStage h φ U (n+1) t) ≤ max B (K*B)
        by_cases ht : t ≤ (n : ℝ)*h
        · rw [stepStage_succ_of_le ht]
          exact ⟨hA t, hLp t, (hB t).trans (le_max_left _ _)⟩
        · by_cases ht' : t ≤ ((n+1 : ℕ) : ℝ)*h
          · rw [stepStage_succ_of_mem ⟨lt_of_not_ge ht, ht'⟩]
            have ht0 : 0 < t := (mul_nonneg (Nat.cast_nonneg n) hh.le).trans_lt (lt_of_not_ge ht)
            obtain ⟨hm, hp, hb⟩ := update_controls (a0 := a0) (a1 := a1) (b := b) (σ := σ)
              hh noise hcomp hJ hA hLp hB ht0
            exact ⟨hm, hp, hb.trans (le_max_right _ _)⟩
          · rw [stepStage_succ_of_lt hh.le (lt_of_not_ge ht')]
            exact ⟨hadapt _, hmom _, ((hbound _).trans hHB).trans (le_max_left _ _)⟩
      exact ⟨hJ', fun t => (next t).1, fun t => (next t).2.1, max B (K*B),
        hHB.trans (le_max_left _ _), fun t => (next t).2.2⟩
  refine ⟨stepSolution h φ U, ⟨measurable_stepSolution hh (fun n => (stage n).1), ?_, ?_, ?_⟩,
    fun _ => stepSolution_history hh⟩
  · intro t
    let n := Nat.ceil (t/h)
    have he := stepSolution_eq_stage (φ := φ) (U := U) hh (n := n)
      (show t ≤ (n : ℝ)*h from (div_le_iff₀ hh).mp (Nat.le_ceil _))
    rw [he]
    exact (stage n).2.1 t
  · intro t
    let n := Nat.ceil (t/h)
    have he := stepSolution_eq_stage (φ := φ) (U := U) hh (n := n)
      (show t ≤ (n : ℝ)*h from (div_le_iff₀ hh).mp (Nat.le_ceil _))
    rw [he]
    exact (stage n).2.2.1 t
  · intro u hu
    exact Filter.EventuallyEq.of_eq (stepSolution_eq_update hh (fun _ _ _ _ => update_local hh) hu)

/-- A history given only on the delay interval suffices. Extend it by zero to apply
the construction on the whole time axis. -/
theorem exists_solution_of_interval_history (hh : 0 < h) (noise : LaggedNoise μ F h ξ)
    (hcomp : CompleteFiltration μ F) (φ : Set.Icc (-(2*h)) 0 → Ω → ℝ)
    (hjoint : Measurable (Function.uncurry φ))
    (hadapt : ∀ t : Set.Icc (-(2*h)) 0, Measurable[F (t : ℝ)] (φ t))
    (hmom : ∀ t, MemLp (φ t) 2 μ) {H : ℝ} (hbound : ∀ t, rms μ (φ t) ≤ H) :
    ∃ x : ℝ → Ω → ℝ, Solution μ F a0 a1 b σ h ξ x ∧
      ∀ t : Set.Icc (-(2*h)) 0, x t = φ t := by
  classical
  let I := Set.Icc (-(2*h)) 0
  let S : Set (ℝ × Ω) := Prod.fst ⁻¹' I
  let g : ℝ × Ω → ℝ := fun p => if hp : p ∈ S then φ ⟨p.1, hp⟩ p.2 else 0
  let ψ : ℝ → Ω → ℝ := Function.curry g
  have hS : MeasurableSet S := measurable_fst measurableSet_Icc
  have hψJ : Measurable (Function.uncurry ψ) := by
    change Measurable g
    let T : S → I × Ω := fun p => (⟨p.val.1, p.property⟩, p.val.2)
    have hfst : Measurable (fun p : S => p.val.1) :=
      measurable_fst.comp measurable_subtype_coe
    have hsnd : Measurable (fun p : S => p.val.2) :=
      measurable_snd.comp measurable_subtype_coe
    have hT : Measurable T := (hfst.subtype_mk (h := fun p => p.property)).prodMk hsnd
    exact (hjoint.comp hT).dite (g := fun _ => 0) measurable_const hS
  have on_I (t : I) : ψ t.1 = φ t := by
    funext ω
    have ht : (t.1, ω) ∈ S := t.property
    exact dite_eq_left ht
  let t₀ : I := ⟨0, ⟨by linarith, le_rfl⟩⟩
  have hH : 0 ≤ H := (rms_nonneg μ (φ t₀)).trans (hbound t₀)
  have hψ (t : ℝ) : Measurable[F t] (ψ t) ∧ MemLp (ψ t) 2 μ ∧ rms μ (ψ t) ≤ H := by
    by_cases ht : t ∈ I
    · have hEq : ψ t = φ ⟨t, ht⟩ := on_I ⟨t, ht⟩
      rw [hEq]
      exact ⟨hadapt ⟨t, ht⟩, hmom ⟨t, ht⟩, hbound ⟨t, ht⟩⟩
    · have hEq : ψ t = fun _ => 0 := by
        funext ω
        have hω : (t, ω) ∉ S := ht
        exact dite_eq_right hω
      rw [hEq]
      exact ⟨measurable_const, MemLp.zero, by simpa [rms] using hH⟩
  obtain ⟨x, hx, hxψ⟩ := exists_solution_of_history
    (a0 := a0) (a1 := a1) (b := b) (σ := σ) hh noise hcomp ψ hψJ
    (fun t => (hψ t).1) (fun t => (hψ t).2.1) (fun t => (hψ t).2.2)
  exact ⟨x, hx, fun t => (hxψ t.1 t.property.2).trans (on_I t)⟩

end Form21572

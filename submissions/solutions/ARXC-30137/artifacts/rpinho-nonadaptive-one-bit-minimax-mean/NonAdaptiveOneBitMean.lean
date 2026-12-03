import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Order-Optimal Non-Adaptive 1-Bit Mean Estimation (`ARXC-30137`)

Formal resolution of Open Problem 1 of Ivan Lau and Jonathan Scarlett,
*"Open Problem: Is Interaction Necessary for Order-Optimal 1-bit Mean Estimation?"*
(`arXiv:2607.02896v1`, COLT 2026).
-/

open MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace NonAdaptiveOneBitMean

noncomputable section

/-! ## 1. Exact Problem Specification (`arXiv:2607.02896v1`, Section 2) -/

/-- Population mean `μ(D) = 𝔼_{X ~ D}[X]` of a Borel measure `D` on `ℝ`. -/
noncomputable def meanOf (D : Measure ℝ) : ℝ := ∫ x, x ∂D

/-- Nonparametric finite-moment distribution class `𝒟(k, λ, σ)` (`arXiv:2607.02896v1`, Sec. 2). -/
structure InMomentClass (k lam sigma : ℝ) (D : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure D
  mean_mem : meanOf D ∈ Set.Icc (-lam) lam
  central_lintegral_le :
    (∫⁻ x, ENNReal.ofReal (|x - meanOf D| ^ k) ∂D) ≤ ENNReal.ofReal (sigma ^ k)

/-- Classical Boolean membership indicator `1{x ∈ s}` as a `Bool`. -/
noncomputable def memBool (s : Set ℝ) (x : ℝ) : Bool := by
  classical exact if x ∈ s then true else false

@[simp] lemma memBool_eq_true {s : Set ℝ} {x : ℝ} : memBool s x = true ↔ x ∈ s := by
  classical simp [memBool]

@[simp] lemma memBool_eq_false {s : Set ℝ} {x : ℝ} : memBool s x = false ↔ x ∉ s := by
  classical simp [memBool]

lemma measurable_memBool {s : Set ℝ} (hs : MeasurableSet s) : Measurable (memBool s) := by
  classical
  unfold memBool
  exact Measurable.ite hs measurable_const measurable_const

/-- A fully non-adaptive 1-bit communication protocol (`arXiv:2607.02896v1`, Sec. 2). -/
structure NonAdaptiveOneBitProtocol (n : ℕ) where
  Ω : Type
  instMeas : MeasurableSpace Ω
  P : Measure Ω
  isProb : IsProbabilityMeasure P
  query : Ω → Fin n → Set ℝ
  measurable_query_set : ∀ ω t, MeasurableSet (query ω t)
  measurable_bit :
    ∀ t, @Measurable (Ω × ℝ) Bool (@Prod.instMeasurableSpace Ω ℝ instMeas inferInstance)
      inferInstance (fun p => memBool (query p.1 t) p.2)
  decode : Ω → (Fin n → Bool) → ℝ
  measurable_decode :
    @Measurable (Ω × (Fin n → Bool)) ℝ (@Prod.instMeasurableSpace Ω (Fin n → Bool) instMeas
      inferInstance) inferInstance (fun p => decode p.1 p.2)

/-- The `n`-bit transcript `Y_t = 1{X_t ∈ A_t}` observed by `proto`. -/
noncomputable def NonAdaptiveOneBitProtocol.transcript {n : ℕ}
    (proto : NonAdaptiveOneBitProtocol n) (ω : proto.Ω) (x : Fin n → ℝ) : Fin n → Bool :=
  fun t => memBool (proto.query ω t) (x t)

/-- The protocol's mean estimate `μ̂` given internal randomness `ω` and samples `x_1, ..., x_n`. -/
noncomputable def NonAdaptiveOneBitProtocol.estimate {n : ℕ}
    (proto : NonAdaptiveOneBitProtocol n) (ω : proto.Ω) (x : Fin n → ℝ) : ℝ :=
  proto.decode ω (proto.transcript ω x)

lemma NonAdaptiveOneBitProtocol.measurable_estimate {n : ℕ} (proto : NonAdaptiveOneBitProtocol n) :
    letI : MeasurableSpace proto.Ω := proto.instMeas
    Measurable (fun p : proto.Ω × (Fin n → ℝ) => proto.estimate p.1 p.2) := by
  letI : MeasurableSpace proto.Ω := proto.instMeas
  have htr : Measurable (fun p : proto.Ω × (Fin n → ℝ) => proto.transcript p.1 p.2) := by
    rw [measurable_pi_iff]
    intro t
    exact (proto.measurable_bit t).comp
      (measurable_fst.prodMk ((measurable_pi_apply t).comp measurable_snd))
  exact proto.measurable_decode.comp (measurable_fst.prodMk htr)

/-- `(ε, δ)`-accuracy over `𝒟(k, λ, σ)` (`arXiv:2607.02896v1`, Sec. 2). -/
def IsAccurate (k lam sigma eps delta : ℝ) {n : ℕ} (proto : NonAdaptiveOneBitProtocol n) : Prop :=
  ∀ D : Measure ℝ, InMomentClass k lam sigma D →
    letI : MeasurableSpace proto.Ω := proto.instMeas
    (proto.P.prod (Measure.pi fun _ : Fin n => D))
      {p : proto.Ω × (Fin n → ℝ) | eps < |proto.estimate p.1 p.2 - meanOf D|} ≤
        ENNReal.ofReal delta

/-- Order-optimal 1-bit minimax rate `r_k(λ, σ, ε, δ)` (`arXiv:2607.02896v1`, Eq. (1)). -/
noncomputable def minimaxRate (k lam sigma eps delta : ℝ) : ℝ :=
  Real.log (lam / sigma) +
    if 2 < k then
      (sigma ^ 2 / eps ^ 2) * Real.log (1 / delta)
    else if k = 2 then
      (sigma ^ 2 / eps ^ 2) * Real.log (sigma / eps) * Real.log (1 / delta)
    else
      (sigma / eps) ^ (k / (k - 1)) * Real.log (1 / delta)

/-! ## 2. Integrability, Markov Tail, and Truncation Bias for `𝒟(k, λ, σ)` -/

lemma self_le_one_add_rpow {u k : ℝ} (hu : 0 ≤ u) (hk : 1 < k) : u ≤ 1 + u ^ k := by
  by_cases h1 : u ≤ 1
  · have hk0 : 0 ≤ u ^ k := rpow_nonneg hu k
    linarith
  · push_neg at h1
    have hpow : u ^ (1 : ℝ) ≤ u ^ k := rpow_le_rpow_of_exponent_le h1.le hk.le
    rw [rpow_one] at hpow
    linarith

lemma measurable_abs_sub_rpow {k : ℝ} (hk : 0 ≤ k) (c : ℝ) :
    Measurable (fun x : ℝ => |x - c| ^ k) :=
  ((continuous_id.sub continuous_const).abs.rpow_const fun _ => Or.inr hk).measurable

lemma InMomentClass.integrable_central_rpow {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hD : InMomentClass k lam sigma D) :
    Integrable (fun x : ℝ => |x - meanOf D| ^ k) D := by
  haveI := hD.isProb
  refine ⟨(measurable_abs_sub_rpow (by linarith) (meanOf D)).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => rpow_nonneg (abs_nonneg _) k)]
  exact lt_of_le_of_lt hD.central_lintegral_le ENNReal.ofReal_lt_top

lemma InMomentClass.integral_central_rpow_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D) :
    (∫ x, |x - meanOf D| ^ k ∂D) ≤ sigma ^ k := by
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => rpow_nonneg (abs_nonneg _) k)
    (measurable_abs_sub_rpow (by linarith) (meanOf D)).aestronglyMeasurable]
  calc
    (∫⁻ x, ENNReal.ofReal (|x - meanOf D| ^ k) ∂D).toReal
        ≤ (ENNReal.ofReal (sigma ^ k)).toReal :=
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hD.central_lintegral_le
    _ = sigma ^ k := ENNReal.toReal_ofReal (rpow_nonneg hsigma.le k)

lemma InMomentClass.integrable_id {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hD : InMomentClass k lam sigma D) :
    Integrable (fun x : ℝ => x) D := by
  haveI := hD.isProb
  have hdom : Integrable (fun x : ℝ => (1 + |meanOf D|) + |x - meanOf D| ^ k) D :=
    (integrable_const _).add (hD.integrable_central_rpow hk)
  refine hdom.mono' measurable_id.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  have htri : |x| ≤ |x - meanOf D| + |meanOf D| := by
    have := abs_add_le (x - meanOf D) (meanOf D)
    simpa using this
  have hpow := self_le_one_add_rpow (abs_nonneg (x - meanOf D)) hk
  linarith

lemma InMomentClass.measureReal_abs_sub_ge_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D) {t : ℝ} (ht : 0 < t) :
    D.real {x : ℝ | t ≤ |x - meanOf D|} ≤ (sigma / t) ^ k := by
  haveI := hD.isProb
  have hsub : {x : ℝ | t ≤ |x - meanOf D|} ⊆ {x : ℝ | t ^ k ≤ |x - meanOf D| ^ k} := by
    intro x hx
    exact rpow_le_rpow ht.le hx (by linarith)
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all D fun x => rpow_nonneg (abs_nonneg (x - meanOf D)) k)
    (hD.integrable_central_rpow hk) (t ^ k)
  have hle1 : t ^ k * D.real {x : ℝ | t ≤ |x - meanOf D|} ≤ sigma ^ k := by
    calc
      t ^ k * D.real {x : ℝ | t ≤ |x - meanOf D|}
          ≤ t ^ k * D.real {x : ℝ | t ^ k ≤ |x - meanOf D| ^ k} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top D _))
              (rpow_nonneg ht.le k)
      _ ≤ ∫ x, |x - meanOf D| ^ k ∂D := hmarkov
      _ ≤ sigma ^ k := hD.integral_central_rpow_le hk hsigma
  have htk : 0 < t ^ k := rpow_pos_of_pos ht k
  rw [div_rpow hsigma.le ht.le, le_div_iff₀ htk, mul_comm]
  exact hle1

lemma InMomentClass.measureReal_abs_sub_gt_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D) {t : ℝ} (ht : 0 < t) :
    D.real {x : ℝ | t < |x - meanOf D|} ≤ (sigma / t) ^ k := by
  haveI := hD.isProb
  have hsub : {x : ℝ | t < |x - meanOf D|} ⊆ {x : ℝ | t ≤ |x - meanOf D|} :=
    fun _ (hx : t < _) => hx.le
  exact (measureReal_mono hsub (measure_ne_top D _)).trans
    (hD.measureReal_abs_sub_ge_le hk hsigma ht)

/-- Pointwise bound controlling the truncation residual `(x - g₀) * 1{|x - g₀| > 2 B}`. -/
lemma abs_trunc_residual_le {k μ g₀ B x : ℝ} (hk : 1 < k) (hB : 0 < B)
    (hdist : |μ - g₀| ≤ 3 * B / 4) (hx : x ∉ Set.Icc (g₀ - 2 * B) (g₀ + 2 * B)) :
    |x - g₀| ≤ (2 / B ^ (k - 1)) * |x - μ| ^ k := by
  have hgt : 2 * B < |x - g₀| := by
    rw [Set.mem_Icc, not_and_or] at hx
    rcases hx with h1 | h2
    · push_neg at h1
      rw [abs_of_neg (by linarith)]
      linarith
    · push_neg at h2
      rw [abs_of_pos (by linarith)]
      linarith
  have htri1 : |x - g₀| ≤ |x - μ| + |μ - g₀| := by
    have := abs_add_le (x - μ) (μ - g₀)
    simpa [sub_add_sub_cancel] using this
  have hxm : B < |x - μ| := by linarith
  have hxm_pos : 0 < |x - μ| := by linarith
  have hle2 : |x - g₀| ≤ 2 * |x - μ| := by linarith
  have hk1 : 0 < k - 1 := by linarith
  have hpow : B ^ (k - 1) ≤ |x - μ| ^ (k - 1) := rpow_le_rpow hB.le hxm.le hk1.le
  have hBK : 0 < B ^ (k - 1) := rpow_pos_of_pos hB (k - 1)
  rw [div_mul_eq_mul_div, le_div_iff₀ hBK]
  calc
    |x - g₀| * B ^ (k - 1) ≤ (2 * |x - μ|) * |x - μ| ^ (k - 1) :=
      mul_le_mul hle2 hpow hBK.le (by positivity)
    _ = 2 * (|x - μ| ^ (1 : ℝ) * |x - μ| ^ (k - 1)) := by rw [rpow_one, mul_assoc]
    _ = 2 * |x - μ| ^ k := by
      rw [← rpow_add hxm_pos]
      ring_nf

/-- Truncation bias bound for `g₀ + 𝔼[(X - g₀) * 1_{X ∈ [g₀ - 2B, g₀ + 2B]}]` relative to `μ(D)`. -/
lemma InMomentClass.abs_trunc_bias_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D)
    {g₀ B : ℝ} (hB : 0 < B) (hdist : |meanOf D - g₀| ≤ 3 * B / 4) :
    |(g₀ + ∫ x, Set.indicator (Set.Icc (g₀ - 2 * B) (g₀ + 2 * B)) (fun x => x - g₀) x ∂D)
      - meanOf D| ≤ 2 * sigma ^ k / B ^ (k - 1) := by
  haveI := hD.isProb
  let S := Set.Icc (g₀ - 2 * B) (g₀ + 2 * B)
  have hS : MeasurableSet S := measurableSet_Icc
  have hint_sub : Integrable (fun x : ℝ => x - g₀) D :=
    (hD.integrable_id hk).sub (integrable_const g₀)
  have hint_S : Integrable (Set.indicator S (fun x : ℝ => x - g₀)) D :=
    hint_sub.indicator hS
  have hint_Sc : Integrable (Set.indicator Sᶜ (fun x : ℝ => x - g₀)) D :=
    hint_sub.indicator hS.compl
  have hmean : meanOf D = g₀ + ∫ x, (x - g₀) ∂D := by
    unfold meanOf
    rw [integral_sub (hD.integrable_id hk) (integrable_const g₀), integral_const]
    simp
  have hsplit : (∫ x, (x - g₀) ∂D) =
      (∫ x, Set.indicator S (fun x => x - g₀) x ∂D) +
      (∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D) := by
    rw [← integral_add hint_S hint_Sc]
    refine integral_congr_ae (ae_of_all D fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have hdiff :
      (g₀ + ∫ x, Set.indicator S (fun x => x - g₀) x ∂D) - meanOf D =
        - ∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D := by
    linarith
  rw [hdiff, abs_neg]
  calc
    |∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D|
        ≤ ∫ x, |Set.indicator Sᶜ (fun x => x - g₀) x| ∂D := abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 / B ^ (k - 1)) * |x - meanOf D| ^ k ∂D := by
      refine integral_mono hint_Sc.abs ((hD.integrable_central_rpow hk).const_mul _) (fun x => ?_)
      by_cases hx : x ∈ S
      · simp [hx]
        positivity
      · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
        exact abs_trunc_residual_le hk hB hdist hx
    _ = (2 / B ^ (k - 1)) * ∫ x, |x - meanOf D| ^ k ∂D := integral_const_mul _ _
    _ ≤ (2 / B ^ (k - 1)) * sigma ^ k := by
      gcongr
      exact hD.integral_central_rpow_le hk hsigma
    _ = 2 * sigma ^ k / B ^ (k - 1) := by ring

/-! ## 3. Uniform Measure on Nonempty Finite Discrete Types -/

/-- Uniform probability measure on a finite discrete measurable space `α`. -/
noncomputable def unifMeasure (α : Type) [Fintype α] [MeasurableSpace α] : Measure α :=
  ((Fintype.card α : ℝ≥0∞)⁻¹) • Measure.count

lemma isProbabilityMeasure_unifMeasure (α : Type) [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure (unifMeasure α) := by
  constructor
  simp only [unifMeasure, Measure.smul_apply, smul_eq_mul]
  rw [← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)

lemma integral_unifMeasure {α : Type} [Fintype α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (f : α → ℝ) :
    (∫ a, f a ∂unifMeasure α) = (Fintype.card α : ℝ)⁻¹ * ∑ a : α, f a := by
  simp [unifMeasure, ENNReal.toReal_inv]

lemma integrable_unifMeasure_prod_of_bounded {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {D : Measure ℝ} [IsProbabilityMeasure D]
    {g : α × ℝ → ℝ} (hg_meas : ∀ a, Measurable (fun x => g (a, x)))
    {M : ℝ} (hg_bdd : ∀ a x, |g (a, x)| ≤ M) :
    Integrable g ((unifMeasure α).prod D) := by
  haveI := isProbabilityMeasure_unifMeasure α
  have hmeas_g : Measurable g := by
    intro s hs
    have : g ⁻¹' s = ⋃ a : α, ({a} : Set α) ×ˢ ((fun x => g (a, x)) ⁻¹' s) := by
      ext ⟨a, x⟩
      simp
    rw [this]
    exact MeasurableSet.iUnion fun a => (MeasurableSet.singleton a).prod (hg_meas a hs)
  refine (integrable_const (max M 0)).mono' hmeas_g.aestronglyMeasurable (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact (hg_bdd p.1 p.2).trans (le_max_left M 0)

lemma integral_unifMeasure_prod {α : Type} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [DiscreteMeasurableSpace α] {D : Measure ℝ} [IsProbabilityMeasure D]
    {g : α × ℝ → ℝ} (hg_meas : ∀ a, Measurable (fun x => g (a, x)))
    {M : ℝ} (hg_bdd : ∀ a x, |g (a, x)| ≤ M) :
    (∫ p, g p ∂(unifMeasure α).prod D) =
      ∫ x, ((Fintype.card α : ℝ)⁻¹ * ∑ a : α, g (a, x)) ∂D := by
  haveI := isProbabilityMeasure_unifMeasure α
  rw [integral_prod_symm g (integrable_unifMeasure_prod_of_bounded hg_meas hg_bdd)]
  congr 1 with x
  exact integral_unifMeasure (fun a => g (a, x))

/-! ## 4. Hoeffding, Chebyshev, and Median-of-Means on `Measure.pi` -/

lemma integral_eval_pi {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)] (i : ι)
    {f : α i → ℝ} (hf : Measurable f) :
    (∫ z, f (z i) ∂Measure.pi μ) = ∫ a, f a ∂μ i := by
  have hm := measurePreserving_eval μ i
  calc
    (∫ z, f (z i) ∂Measure.pi μ)
        = ∫ a, f a ∂Measure.map (Function.eval i) (Measure.pi μ) :=
          (integral_map (measurable_pi_apply i).aemeasurable
            (by rw [hm.map_eq]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ a, f a ∂μ i := by rw [hm.map_eq]

/-- Upper-tail Hoeffding bound for `[0, 1]`-valued coordinate functions on `Measure.pi`. -/
lemma pi_hoeffding_upper {m : ℕ} (hm : 0 < m) {α : Type} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : Fin m → α → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_mem : ∀ i a, f i a ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => μ).real
      {z : Fin m → α | (∑ i : Fin m, ∫ a, f i a ∂μ) + t ≤ ∑ i : Fin m, f i (z i)}
        ≤ Real.exp (- 2 * t ^ 2 / m) := by
  let P := Measure.pi fun _ : Fin m => μ
  let X : Fin m → (Fin m → α) → ℝ := fun i z => f i (z i) - ∫ a, f i a ∂μ
  have hind : iIndepFun X P :=
    iIndepFun_pi (μ := fun _ : Fin m => μ) (X := fun i a => f i a - ∫ b, f i b ∂μ)
      (fun i => ((hf_meas i).sub_const _).aemeasurable)
  let c : ℝ≥0 := (‖(1 : ℝ) - 0‖₊ / 2) ^ 2
  have hsubG : ∀ i ∈ (Finset.univ : Finset (Fin m)), HasSubgaussianMGF (X i) c P := by
    intro i _
    have h1 := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := fun z : Fin m → α => f i (z i))
      (a := 0) (b := 1) (((hf_meas i).comp (measurable_pi_apply i)).aemeasurable)
      (ae_of_all P fun z => hf_mem i (z i))
    have heq : (fun z : Fin m → α => f i (z i) - ∫ w, f i (w i) ∂P) = X i := by
      funext z
      simp only [X]
      rw [integral_eval_pi (fun _ : Fin m => μ) i (hf_meas i)]
    rwa [heq] at h1
  have hbound := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsubG ht
  have hset : {z : Fin m → α | (∑ i : Fin m, ∫ a, f i a ∂μ) + t ≤ ∑ i : Fin m, f i (z i)} =
      {z : Fin m → α | t ≤ ∑ i ∈ (Finset.univ : Finset (Fin m)), X i z} := by
    ext z
    simp only [Set.mem_setOf_eq, X, Finset.sum_sub_distrib]
    constructor <;> intro h <;> linarith
  have hc_val : (c : ℝ) = 1 / 4 := by
    simp [c]
    norm_num
  have hexp_eq : -t ^ 2 / (2 * ↑(∑ _i ∈ (Finset.univ : Finset (Fin m)), c)) =
      -2 * t ^ 2 / (m : ℝ) := by
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_natCast, hc_val]
    field_simp
    ring
  rw [hset]
  exact hbound.trans_eq (congrArg Real.exp hexp_eq)

/-- Lower-tail Hoeffding bound for `[0, 1]`-valued coordinate functions on `Measure.pi`. -/
lemma pi_hoeffding_lower {m : ℕ} (hm : 0 < m) {α : Type} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : Fin m → α → ℝ}
    (hf_meas : ∀ i, Measurable (f i))
    (hf_mem : ∀ i a, f i a ∈ Set.Icc (0 : ℝ) 1) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : Fin m => μ).real
      {z : Fin m → α | ∑ i : Fin m, f i (z i) ≤ (∑ i : Fin m, ∫ a, f i a ∂μ) - t}
        ≤ Real.exp (- 2 * t ^ 2 / m) := by
  let g : Fin m → α → ℝ := fun i a => 1 - f i a
  have hg_meas : ∀ i, Measurable (g i) := fun i => measurable_const.sub (hf_meas i)
  have hg_mem : ∀ i a, g i a ∈ Set.Icc (0 : ℝ) 1 := by
    intro i a
    have h := hf_mem i a
    exact ⟨by linarith [h.2], by linarith [h.1]⟩
  have hint : ∀ i, Integrable (f i) μ := fun i =>
    Integrable.of_mem_Icc 0 1 (hf_meas i).aemeasurable (ae_of_all μ fun a => hf_mem i a)
  have hg_int_eq : ∀ i, (∫ a, g i a ∂μ) = 1 - ∫ a, f i a ∂μ := by
    intro i
    simp only [g]
    rw [integral_sub (integrable_const 1) (hint i), integral_const]
    simp
  have hset : {z : Fin m → α | ∑ i : Fin m, f i (z i) ≤ (∑ i : Fin m, ∫ a, f i a ∂μ) - t} =
      {z : Fin m → α | (∑ i : Fin m, ∫ a, g i a ∂μ) + t ≤ ∑ i : Fin m, g i (z i)} := by
    ext z
    simp only [Set.mem_setOf_eq, hg_int_eq, g, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    constructor <;> intro h <;> linarith
  rw [hset]
  exact pi_hoeffding_upper hm hg_meas hg_mem ht

/-- Chebyshev bound for a sum of independent bounded coordinate random variables on `Measure.pi`. -/
lemma pi_chebyshev_sum {ι : Type} [Fintype ι] {α : ι → Type} [∀ i, MeasurableSpace (α i)]
    (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {X : ∀ i, α i → ℝ} (hX_meas : ∀ i, Measurable (X i))
    {M : ι → ℝ} (hM : ∀ i, 0 ≤ M i) (hX_bdd : ∀ i a, |X i a| ≤ M i)
    {c : ℝ} (hc : 0 < c) :
    (Measure.pi μ) {z : ∀ i, α i | c ≤ |(∑ i : ι, X i (z i)) - ∑ i : ι, ∫ a, X i a ∂μ i|}
      ≤ ENNReal.ofReal ((∑ i : ι, ∫ a, (X i a) ^ 2 ∂μ i) / c ^ 2) := by
  let P := Measure.pi μ
  have hMem : ∀ i, MemLp (X i) 2 (μ i) := by
    intro i
    refine memLp_of_bounded (a := -M i) (b := M i) (ae_of_all (μ i) fun a => ?_)
      (hX_meas i).aestronglyMeasurable 2
    exact abs_le.mp (hX_bdd i a)
  have hMem_sum : MemLp (∑ i : ι, fun z : ∀ j, α j => X i (z i)) 2 P := by
    have hmeas_sum : AEStronglyMeasurable (∑ i : ι, fun z : ∀ j, α j => X i (z i)) P := by
      have hm : Measurable (fun z : ∀ j, α j => ∑ i : ι, X i (z i)) :=
        Finset.measurable_sum Finset.univ fun i _ => (hX_meas i).comp (measurable_pi_apply i)
      have heq : (∑ i : ι, fun z : ∀ j, α j => X i (z i)) = fun z => ∑ i : ι, X i (z i) := by
        ext z; simp
      rw [heq]
      exact hm.aestronglyMeasurable
    refine memLp_of_bounded (a := -∑ i : ι, M i) (b := ∑ i : ι, M i)
      (ae_of_all P fun z => ?_) hmeas_sum 2
    simp only [Finset.sum_apply, Set.mem_Icc]
    have habs : |∑ i : ι, X i (z i)| ≤ ∑ i : ι, M i :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => hX_bdd i (z i))
    exact abs_le.mp habs
  have hint_sum : (∫ z, (∑ i : ι, fun w : ∀ j, α j => X i (w i)) z ∂P) =
      ∑ i : ι, ∫ a, X i a ∂μ i := by
    have heq : (fun z : ∀ j, α j => (∑ i : ι, fun w : ∀ j, α j => X i (w i)) z) =
        fun z => ∑ i ∈ (Finset.univ : Finset ι), X i (z i) := by
      funext z; simp
    rw [heq, integral_finsetSum Finset.univ (f := fun i (z : ∀ j, α j) => X i (z i))
      (fun i _ => ((hMem i).comp_measurePreserving (measurePreserving_eval μ i)).integrable
        one_le_two)]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact integral_eval_pi μ i (hX_meas i)
  have hvar_eq := variance_sum_pi (μ := μ) hMem
  have hvar_le : Var[∑ i : ι, fun z : ∀ j, α j => X i (z i); P] ≤
      ∑ i : ι, ∫ a, (X i a) ^ 2 ∂μ i := by
    rw [hvar_eq]
    refine Finset.sum_le_sum fun i _ => ?_
    exact variance_le_expectation_sq (hX_meas i).aestronglyMeasurable
  have hcheb := meas_ge_le_variance_div_sq (μ := P) hMem_sum hc
  have hset : {z : ∀ i, α i | c ≤ |(∑ i : ι, X i (z i)) - ∑ i : ι, ∫ a, X i a ∂μ i|} =
      {z : ∀ i, α i | c ≤ |(∑ i : ι, fun w : ∀ j, α j => X i (w i)) z -
        ∫ w, (∑ i : ι, fun u : ∀ j, α j => X i (u i)) w ∂P|} := by
    ext z
    simp only [Set.mem_setOf_eq]
    rw [hint_sum, Finset.sum_apply]
  rw [hset]
  refine hcheb.trans (ENNReal.ofReal_le_ofReal ?_)
  exact div_le_div_of_nonneg_right hvar_le (sq_nonneg c)

lemma measurable_finset_sup' {ι β : Type} [DecidableEq ι] [MeasurableSpace β]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → β → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun b => s.sup' hs (fun i => f i b)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have h_eq : (fun b => Finset.sup' (insert a (∅ : Finset ι)) hs (fun i => f i b)) = f a := by
        funext b
        exact Finset.sup'_singleton (f := fun i => f i b)
      rw [h_eq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have h_eq : (fun b => (insert a t).sup' hs (fun i => f i b)) =
          fun b => max (f a b) (t.sup' ht (fun i => f i b)) := by
        funext b
        exact Finset.sup'_insert ht (fun i => f i b)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).max
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma measurable_finset_inf' {ι β : Type} [DecidableEq ι] [MeasurableSpace β]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → β → ℝ} (hf : ∀ i ∈ s, Measurable (f i)) :
    Measurable (fun b => s.inf' hs (fun i => f i b)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert a t hat ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · have h_eq : (fun b => Finset.inf' (insert a (∅ : Finset ι)) hs (fun i => f i b)) = f a := by
        funext b
        exact Finset.inf'_singleton (f := fun i => f i b)
      rw [h_eq]
      exact hf a (Finset.mem_insert_self a ∅)
    · have h_eq : (fun b => (insert a t).inf' hs (fun i => f i b)) =
          fun b => min (f a b) (t.inf' ht (fun i => f i b)) := by
        funext b
        exact Finset.inf'_insert ht (fun i => f i b)
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a t)).min
        (ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Subsets of `Fin (2 * H + 1)` of cardinality `H + 1`, used to define the sample median. -/
def subsHalf (H : ℕ) : Finset (Finset (Fin (2 * H + 1))) :=
  Finset.univ.filter (fun S => S.card = H + 1)

lemma subsHalf_nonempty (H : ℕ) : (subsHalf H).Nonempty := by
  have hle : H + 1 ≤ (Finset.univ : Finset (Fin (2 * H + 1))).card := by
    simp; omega
  obtain ⟨S, _, hcard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hcard⟩⟩

lemma mem_subsHalf_nonempty {H : ℕ} {S : Finset (Fin (2 * H + 1))} (hS : S ∈ subsHalf H) :
    S.Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := (Finset.mem_filter.mp hS).2
  rw [hemp] at hcard
  simp at hcard

/-- Exact minimax characterization of the median of `2 * H + 1` real numbers. -/
noncomputable def medianVec {H : ℕ} (v : Fin (2 * H + 1) → ℝ) : ℝ :=
  (subsHalf H).attach.inf' (Finset.attach_nonempty_iff.mpr (subsHalf_nonempty H))
    (fun S => S.1.sup' (mem_subsHalf_nonempty S.2) v)

lemma measurable_medianVec {H : ℕ} : Measurable (@medianVec H) := by
  unfold medianVec
  refine measurable_finset_inf' _ fun S _ => ?_
  exact measurable_finset_sup' _ fun i _ => measurable_pi_apply i

/-- Deterministic median guarantee: if at most `H` of `2 * H + 1` entries deviate from `μ` by more
than `ε`, then `|medianVec v - μ| ≤ ε`. -/
lemma abs_medianVec_sub_le_of_bad_le {H : ℕ} {v : Fin (2 * H + 1) → ℝ} {μ eps : ℝ}
    (hbad : (Finset.univ.filter (fun g : Fin (2 * H + 1) => eps < |v g - μ|)).card ≤ H) :
    |medianVec v - μ| ≤ eps := by
  classical
  let Good := Finset.univ.filter (fun g : Fin (2 * H + 1) => |v g - μ| ≤ eps)
  let Bad := Finset.univ.filter (fun g : Fin (2 * H + 1) => eps < |v g - μ|)
  have hbad' : Bad.card ≤ H := hbad
  have hpart : Good.card + Bad.card = 2 * H + 1 := by
    have hunion : Good ∪ Bad = Finset.univ := by
      ext g
      dsimp only [Good, Bad]
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rcases le_or_gt |v g - μ| eps with h | h
      · exact Or.inl h
      · exact Or.inr h
    have hdisj : Disjoint Good Bad := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      simp only [Good, Bad, Finset.mem_filter] at hg1 hg2
      linarith [hg1.2, hg2.2]
    have hcard := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.symm
  have hgood_card : H + 1 ≤ Good.card := by omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hgood_card
  have hS₀_mem : S₀ ∈ subsHalf H := Finset.mem_filter.mpr ⟨Finset.mem_univ S₀, hS₀_card⟩
  have hupper : medianVec v ≤ μ + eps := by
    unfold medianVec
    have hinf := Finset.inf'_le
      (fun S : {S // S ∈ subsHalf H} => S.1.sup' (mem_subsHalf_nonempty S.2) v)
      (Finset.mem_attach (subsHalf H) ⟨S₀, hS₀_mem⟩)
    refine hinf.trans ?_
    rw [Finset.sup'_le_iff]
    intro g hg
    have hg_good : g ∈ Good := hS₀_sub hg
    have habs : |v g - μ| ≤ eps := (Finset.mem_filter.mp hg_good).2
    linarith [(abs_le.mp habs).2]
  have hlower : μ - eps ≤ medianVec v := by
    unfold medianVec
    rw [Finset.le_inf'_iff]
    rintro ⟨S, hS⟩ _
    have hS_card : S.card = H + 1 := (Finset.mem_filter.mp hS).2
    have hnot_disj : ¬ Disjoint S Good := by
      intro hdisj
      have hunion_le : (S ∪ Good).card ≤ 2 * H + 1 := by
        calc
          (S ∪ Good).card ≤ (Finset.univ : Finset (Fin (2 * H + 1))).card := Finset.card_le_univ _
          _ = 2 * H + 1 := by simp
      have hunion_eq := Finset.card_union_of_disjoint hdisj
      omega
    rw [Finset.not_disjoint_iff] at hnot_disj
    obtain ⟨g, hgS, hgGood⟩ := hnot_disj
    have habs : |v g - μ| ≤ eps := (Finset.mem_filter.mp hgGood).2
    have h1 : μ - eps ≤ v g := by linarith [(abs_le.mp habs).1]
    exact h1.trans (Finset.le_sup' v hgS)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Median-of-Means concentration on `Measure.pi`: if each of `2 * H + 1` i.i.d. group estimates has
error probability `≤ 1 / 4`, then their median has error probability `≤ exp (- (2 * H + 1) / 8)`. -/
lemma pi_median_of_means {H : ℕ} {α : Type} [MeasurableSpace α] {μ_grp : Measure α}
    [IsProbabilityMeasure μ_grp] {est : α → ℝ} (hest : Measurable est)
    {target eps : ℝ} (hp : μ_grp.real {a : α | eps < |est a - target|} ≤ 1 / 4) :
    (Measure.pi fun _ : Fin (2 * H + 1) => μ_grp).real
      {z : Fin (2 * H + 1) → α | eps < |medianVec (fun g => est (z g)) - target|}
        ≤ Real.exp (- (2 * H + 1 : ℝ) / 8) := by
  classical
  let G := 2 * H + 1
  have hG_pos : 0 < G := by omega
  let P := Measure.pi fun _ : Fin G => μ_grp
  let badSet : Set α := {a : α | eps < |est a - target|}
  have hbad_meas : MeasurableSet badSet :=
    measurableSet_lt measurable_const ((hest.sub_const target).norm)
  let ind : Fin G → α → ℝ := fun _ a => Set.indicator badSet (fun _ => (1 : ℝ)) a
  have hind_meas : ∀ g, Measurable (ind g) := fun _ => measurable_const.indicator hbad_meas
  have hind_mem : ∀ g a, ind g a ∈ Set.Icc (0 : ℝ) 1 := by
    intro g a
    by_cases ha : a ∈ badSet <;> simp [ind, ha]
  have hind_int : ∀ g, (∫ a, ind g a ∂μ_grp) = μ_grp.real badSet := by
    intro g
    dsimp [ind]
    rw [integral_indicator_const 1 hbad_meas, smul_eq_mul, mul_one]
  have hsum_int_le : (∑ g : Fin G, ∫ a, ind g a ∂μ_grp) ≤ (G : ℝ) / 4 := by
    simp only [hind_int, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hG_nonneg : (0 : ℝ) ≤ G := Nat.cast_nonneg G
    have hp' : μ_grp.real badSet ≤ 1 / 4 := hp
    nlinarith
  let t : ℝ := (G : ℝ) / 4
  have ht_def : t = (G : ℝ) / 4 := rfl
  have ht : 0 ≤ t := by positivity
  have hsub : {z : Fin G → α | eps < |medianVec (fun g => est (z g)) - target|} ⊆
      {z : Fin G → α | (∑ g : Fin G, ∫ a, ind g a ∂μ_grp) + t ≤ ∑ g : Fin G, ind g (z g)} := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz ⊢
    have hnot_le : ¬ ((Finset.univ.filter (fun g : Fin G => eps < |est (z g) - target|)).card ≤ H) := by
      intro hle
      have habs := abs_medianVec_sub_le_of_bad_le hle
      linarith
    push_neg at hnot_le
    have hcard_ge : H + 1 ≤ (Finset.univ.filter (fun g : Fin G => eps < |est (z g) - target|)).card :=
      hnot_le
    have hsum_eq : (∑ g : Fin G, ind g (z g)) =
        ((Finset.univ.filter (fun g : Fin G => eps < |est (z g) - target|)).card : ℝ) := by
      simp only [ind, badSet, Set.indicator_apply, Set.mem_setOf_eq]
      rw [Finset.sum_boole]
    have hH_cast : (H : ℝ) + 1 ≤ ∑ g : Fin G, ind g (z g) := by
      rw [hsum_eq]
      exact_mod_cast hcard_ge
    have hG_def : (G : ℝ) = 2 * (H : ℝ) + 1 := by dsimp [G]; push_cast; ring
    linarith
  calc
    P.real {z : Fin G → α | eps < |medianVec (fun g => est (z g)) - target|}
        ≤ P.real {z : Fin G → α | (∑ g : Fin G, ∫ a, ind g a ∂μ_grp) + t ≤
            ∑ g : Fin G, ind g (z g)} := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ Real.exp (- 2 * t ^ 2 / G) := pi_hoeffding_upper hG_pos hind_meas hind_mem ht
    _ = Real.exp (- (2 * (H : ℝ) + 1) / 8) := by
      congr 1
      have hG_ne : (G : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hG_pos.ne'
      have hG_def : (G : ℝ) = 2 * (H : ℝ) + 1 := by dsimp [G]; push_cast; ring
      rw [ht_def, hG_def] at *
      field_simp [hG_ne]
      ring

/-! ## 5. Unified Per-Sample Randomness & Involution Identities -/

/-- Unified finite per-sample randomness space shared across localization and refinement queries:
* `ω.1 : Fin numBins → Bool` supplies independent random code bits for Stage 1 localization;
* `ω.2.1 : Fin (2 * R_max + 1) → Bool` supplies independent Rademacher cell-gating bits;
* `ω.2.2 : Fin K_grid` supplies a discretized uniform dithering threshold. -/
abbrev StepRand (numBins R_max K_grid : ℕ) : Type :=
  (Fin numBins → Bool) × (Fin (2 * R_max + 1) → Bool) × Fin K_grid

/-- Rademacher sign `+1 / -1` associated with a `Bool`. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by
  cases b <;> norm_num [boolSign]

@[simp] lemma abs_boolSign (b : Bool) : |boolSign b| = 1 := by
  cases b <;> norm_num [boolSign]

/-- Involution flipping code bit `b` of `StepRand`. -/
def flipCode {numBins R_max K_grid : ℕ} (b : Fin numBins)
    (ω : StepRand numBins R_max K_grid) : StepRand numBins R_max K_grid :=
  (Function.update ω.1 b (!ω.1 b), ω.2)

lemma flipCode_involutive {numBins R_max K_grid : ℕ} (b : Fin numBins) :
    Function.Involutive (@flipCode numBins R_max K_grid b) := by
  intro ω
  rcases ω with ⟨c, s, u⟩
  simp only [flipCode, Prod.mk.injEq, and_true]
  ext j
  by_cases hj : j = b
  · subst hj; simp
  · simp [hj]

/-- Involution flipping cell-gating bit `i` of `StepRand`. -/
def flipSign {numBins R_max K_grid : ℕ} (i : Fin (2 * R_max + 1))
    (ω : StepRand numBins R_max K_grid) : StepRand numBins R_max K_grid :=
  (ω.1, Function.update ω.2.1 i (!ω.2.1 i), ω.2.2)

lemma flipSign_involutive {numBins R_max K_grid : ℕ} (i : Fin (2 * R_max + 1)) :
    Function.Involutive (@flipSign numBins R_max K_grid i) := by
  intro ω
  rcases ω with ⟨c, s, u⟩
  simp only [flipSign, Prod.mk.injEq, true_and, and_true]
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Symmetry cancellation: any function invariant under `flipSign i` is orthogonal to
`boolSign (ω.2.1 i)` over `StepRand`. -/
lemma sum_stepRand_boolSign_zero {numBins R_max K_grid : ℕ} (i : Fin (2 * R_max + 1))
    {F : StepRand numBins R_max K_grid → ℝ}
    (hinv : ∀ ω, F (flipSign i ω) = F ω) :
    (∑ ω : StepRand numBins R_max K_grid, boolSign (ω.2.1 i) * F ω) = 0 := by
  have heq : (∑ ω : StepRand numBins R_max K_grid, boolSign (ω.2.1 i) * F ω) =
      ∑ ω : StepRand numBins R_max K_grid,
        boolSign ((flipSign i ω).2.1 i) * F (flipSign i ω) :=
    (Equiv.sum_comp (flipSign_involutive i).toPerm
      (fun ω => boolSign (ω.2.1 i) * F ω)).symm
  have hneg : (∑ ω : StepRand numBins R_max K_grid,
        boolSign ((flipSign i ω).2.1 i) * F (flipSign i ω)) =
      -(∑ ω : StepRand numBins R_max K_grid, boolSign (ω.2.1 i) * F ω) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [hinv ω]
    simp [flipSign]
  linarith

/-- Exact marginal expectation of a cell-gated dithered observable `if ω.2.1 i then 2 * g ω.2.2`
under the uniform measure on `StepRand`. -/
lemma avg_stepRand_true_u {numBins R_max K_grid : ℕ} (hK : 0 < K_grid)
    (i : Fin (2 * R_max + 1)) (g : Fin K_grid → ℝ) :
    (Fintype.card (StepRand numBins R_max K_grid) : ℝ)⁻¹ *
      (∑ ω : StepRand numBins R_max K_grid, if ω.2.1 i = true then 2 * g ω.2.2 else 0) =
        (K_grid : ℝ)⁻¹ * ∑ u : Fin K_grid, g u := by
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  let S_true := ∑ ω : StepRand numBins R_max K_grid, if ω.2.1 i = true then g ω.2.2 else 0
  let S_false := ∑ ω : StepRand numBins R_max K_grid, if ω.2.1 i = false then g ω.2.2 else 0
  have hS_eq : S_true = S_false := by
    dsimp [S_true, S_false]
    rw [← Equiv.sum_comp (flipSign_involutive i).toPerm
      (fun ω : StepRand numBins R_max K_grid => if ω.2.1 i = true then g ω.2.2 else 0)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    simp only [Function.Involutive.coe_toPerm, flipSign, Function.update_self]
    cases ω.2.1 i <;> simp
  have hS_sum : S_true + S_false = ∑ ω : StepRand numBins R_max K_grid, g ω.2.2 := by
    dsimp [S_true, S_false]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ => ?_
    cases ω.2.1 i <;> simp
  have h2S : (∑ ω : StepRand numBins R_max K_grid, if ω.2.1 i = true then 2 * g ω.2.2 else 0) =
      ∑ ω : StepRand numBins R_max K_grid, g ω.2.2 := by
    have hmul : (∑ ω : StepRand numBins R_max K_grid, if ω.2.1 i = true then 2 * g ω.2.2 else 0) =
        2 * S_true := by
      dsimp [S_true]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> ring
    linarith
  have hprod_sum : (∑ ω : StepRand numBins R_max K_grid, g ω.2.2) =
      (Fintype.card (Fin numBins → Bool) : ℝ) *
        (Fintype.card (Fin (2 * R_max + 1) → Bool) : ℝ) * ∑ u : Fin K_grid, g u := by
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  have hcard : (Fintype.card (StepRand numBins R_max K_grid) : ℝ) =
      (Fintype.card (Fin numBins → Bool) : ℝ) *
        (Fintype.card (Fin (2 * R_max + 1) → Bool) : ℝ) * (K_grid : ℝ) := by
    simp [StepRand, Fintype.card_prod, mul_assoc]
  have hA_ne : (Fintype.card (Fin numBins → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hB_ne : (Fintype.card (Fin (2 * R_max + 1) → Bool) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hK_ne : (K_grid : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [h2S, hprod_sum, hcard]
  field_simp

/-- Involution identity for Stage 1 wrong-bin disagreement: if `pred` does not depend on `ω.1 b`,
then `pred ω != ω.1 b` holds on exactly half of `StepRand`. -/
lemma avg_stepRand_code_mismatch {numBins R_max K_grid : ℕ} (hK : 0 < K_grid)
    (b : Fin numBins) {pred : StepRand numBins R_max K_grid → Bool}
    (hinv : ∀ ω, pred (flipCode b ω) = pred ω) :
    (Fintype.card (StepRand numBins R_max K_grid) : ℝ)⁻¹ *
      (∑ ω : StepRand numBins R_max K_grid, if (pred ω != ω.1 b) = true then (1 : ℝ) else 0) =
        1 / 2 := by
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  let T := ∑ ω : StepRand numBins R_max K_grid, if (pred ω != ω.1 b) = true then (1 : ℝ) else 0
  have hT_flip : T = ∑ ω : StepRand numBins R_max K_grid,
      if (pred ω != !ω.1 b) = true then (1 : ℝ) else 0 := by
    dsimp [T]
    rw [← Equiv.sum_comp (flipCode_involutive b).toPerm
      (fun ω : StepRand numBins R_max K_grid => if (pred ω != ω.1 b) = true then (1 : ℝ) else 0)]
    refine Finset.sum_congr rfl fun ω _ => ?_
    change (if (pred (flipCode b ω) != (flipCode b ω).1 b) = true then (1 : ℝ) else 0) = _
    rw [hinv ω]
    simp [flipCode]
  have h2T : 2 * T = (Fintype.card (StepRand numBins R_max K_grid) : ℝ) := by
    have hsum : T + T = ∑ _ω : StepRand numBins R_max K_grid, (1 : ℝ) := by
      nth_rw 2 [hT_flip]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ω _ => ?_
      cases pred ω <;> cases ω.1 b <;> norm_num
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
    linarith
  have hcard_ne : (Fintype.card (StepRand numBins R_max K_grid) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change (Fintype.card (StepRand numBins R_max K_grid) : ℝ)⁻¹ * T = 1 / 2
  rw [← h2T]
  field_simp [show T ≠ 0 from fun h0 => by rw [h0, mul_zero] at h2T; exact hcard_ne h2T.symm]

/-- Midpoint-grid dithering approximation: for `v ∈ [0, 1]`, averaging `1{(u + 1/2)/K ≤ v}` over
`u ∈ Fin K` approximates `v` within `1 / K`. -/
lemma abs_grid_approx_le {K : ℕ} (hK : 0 < K) {v : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    |(K : ℝ)⁻¹ * (∑ u : Fin K, if ((u : ℝ) + 1 / 2) / K ≤ v then (1 : ℝ) else 0) - v| ≤
      1 / (K : ℝ) := by
  have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hK_ne : (K : ℝ) ≠ 0 := hK_pos.ne'
  by_cases hv1 : v = 1
  · subst hv1
    have hall : ∀ u : Fin K, ((u : ℝ) + 1 / 2) / K ≤ 1 := by
      intro u
      rw [div_le_one hK_pos]
      have hu : (u : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast Nat.succ_le_of_lt u.2
      linarith
    simp only [hall, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, inv_mul_cancel₀ hK_ne, sub_self, abs_zero]
    positivity
  · have hv_lt1 : v < 1 := lt_of_le_of_ne hv.2 hv1
    let n : ℕ := ⌊v * K + 1 / 2⌋₊
    have hvK_nonneg : 0 ≤ v * K + 1 / 2 := by nlinarith [hv.1]
    have hn_le_real : (n : ℝ) ≤ v * K + 1 / 2 := Nat.floor_le hvK_nonneg
    have hlt_n_succ : v * K + 1 / 2 < (n : ℝ) + 1 := Nat.lt_floor_add_one (v * K + 1 / 2)
    have hn_le_K : n ≤ K := by
      have hlt : (n : ℝ) < (K : ℝ) + 1 := by nlinarith
      have hlt_nat : n < K + 1 := by exact_mod_cast hlt
      omega
    have hfilter_card :
        (Finset.univ.filter (fun u : Fin K => ((u : ℝ) + 1 / 2) / K ≤ v)).card = n := by
      have hiff : ∀ u : Fin K, (((u : ℝ) + 1 / 2) / K ≤ v) ↔ u.1 < n := by
        intro u
        rw [div_le_iff₀ hK_pos]
        constructor
        · intro hle
          have h1 : (u.1 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast h1
        · intro hlt
          have h1 : (u.1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          linarith
      simp_rw [hiff]
      have hcard_eq : (Finset.univ : Finset (Fin n)).card =
          (Finset.univ.filter (fun u : Fin K => u.1 < n)).card := by
        refine Finset.card_nbij (fun i : Fin n => (⟨i.1, lt_of_lt_of_le i.2 hn_le_K⟩ : Fin K))
          ?_ ?_ ?_
        · intro i _
          simp [i.2]
        · intro i₁ _ i₂ _ h
          have hv : i₁.1 = i₂.1 := by simpa using congrArg Fin.val h
          exact Fin.ext hv
        · intro u hu
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hu
          exact ⟨⟨u.1, hu⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by ext; rfl⟩
      simpa using hcard_eq.symm
    have hsum_eq : (∑ u : Fin K, if ((u : ℝ) + 1 / 2) / K ≤ v then (1 : ℝ) else 0) = (n : ℝ) := by
      rw [Finset.sum_boole, hfilter_card]
    rw [hsum_eq]
    have hdiff_lo : -1 ≤ (n : ℝ) - v * K := by linarith
    have hdiff_hi : (n : ℝ) - v * K ≤ 1 := by linarith
    have hdiv_eq : (K : ℝ)⁻¹ * (n : ℝ) - v = ((n : ℝ) - v * K) / K := by field_simp
    rw [hdiv_eq, abs_div, abs_of_pos hK_pos]
    exact div_le_div_of_nonneg_right (abs_le.mpr ⟨hdiff_lo, hdiff_hi⟩) hK_pos.le

/-! ## 6. Stage 1: Non-Adaptive Coding-Based Coarse Localization -/

/-- Shifted coarse bin `B_{g, b}` of width `48 σ` for grid `g ∈ {0, 1, 2}` and bin `b`. -/
def locBin (sigma : ℝ) (M_half : ℕ) (g : Fin 3) (b : Fin (2 * M_half + 1)) : Set ℝ :=
  let left := (g : ℝ) * (16 * sigma) + ((b : ℤ) - (M_half : ℤ) : ℝ) * (48 * sigma)
  Set.Ico left (left + 48 * sigma)

/-- Midpoint of coarse bin `B_{g, b}`. -/
def locBinCenter (sigma : ℝ) (M_half : ℕ) (g : Fin 3) (b : Fin (2 * M_half + 1)) : ℝ :=
  (g : ℝ) * (16 * sigma) + (((b : ℤ) - (M_half : ℤ) : ℝ) + 1 / 2) * (48 * sigma)

lemma locBin_measurableSet (sigma : ℝ) (M_half : ℕ) (g : Fin 3) (b : Fin (2 * M_half + 1)) :
    MeasurableSet (locBin sigma M_half g b) :=
  measurableSet_Ico

lemma locBin_disjoint {sigma : ℝ} (hsigma : 0 < sigma) (M_half : ℕ) (g : Fin 3)
    {b₁ b₂ : Fin (2 * M_half + 1)} (hne : b₁ ≠ b₂) :
    Disjoint (locBin sigma M_half g b₁) (locBin sigma M_half g b₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [locBin, Set.mem_Ico] at hx1 hx2
  have hval_ne : b₁.1 ≠ b₂.1 := fun h => hne (Fin.ext h)
  rcases lt_trichotomy b₁.1 b₂.1 with hlt | heq | hgt
  · have hle : ((b₁ : ℤ) - (M_half : ℤ) : ℝ) + 1 ≤ ((b₂ : ℤ) - (M_half : ℤ) : ℝ) := by
      have : (b₁.1 : ℤ) + 1 ≤ (b₂.1 : ℤ) := by omega
      exact_mod_cast (by omega : (b₁ : ℤ) - (M_half : ℤ) + 1 ≤ (b₂ : ℤ) - (M_half : ℤ))
    nlinarith
  · exact absurd heq hval_ne
  · have hle : ((b₂ : ℤ) - (M_half : ℤ) : ℝ) + 1 ≤ ((b₁ : ℤ) - (M_half : ℤ) : ℝ) := by
      exact_mod_cast (by omega : (b₂ : ℤ) - (M_half : ℤ) + 1 ≤ (b₁ : ℤ) - (M_half : ℤ))
    nlinarith

lemma abs_locBinCenter_sub_le {sigma μ : ℝ} (hsigma : 0 < sigma) {M_half : ℕ} {g : Fin 3}
    {b : Fin (2 * M_half + 1)} (hsub : Set.Icc (μ - 8 * sigma) (μ + 8 * sigma) ⊆
      locBin sigma M_half g b) :
    |locBinCenter sigma M_half g b - μ| ≤ 24 * sigma := by
  have hmem : μ ∈ locBin sigma M_half g b := hsub ⟨by linarith, by linarith⟩
  simp only [locBin, locBinCenter, Set.mem_Ico] at hmem ⊢
  rw [abs_le]
  exact ⟨by linarith [hmem.2], by linarith [hmem.1]⟩

lemma abs_locBinCenter_le {lam sigma : ℝ} (hsigma : 0 < sigma) {M_half : ℕ}
    (hM : M_half = Nat.ceil (lam / (48 * sigma)) + 1) (hlam : 0 ≤ lam)
    (g : Fin 3) (b : Fin (2 * M_half + 1)) :
    |locBinCenter sigma M_half g b| ≤ lam + 152 * sigma := by
  have hg : (0 : ℝ) ≤ (g : ℝ) ∧ (g : ℝ) ≤ 2 := ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.le_of_lt_succ g.2⟩
  have hb1 : -(M_half : ℝ) ≤ ((b : ℤ) - (M_half : ℤ) : ℝ) := by
    exact_mod_cast (by omega : -(M_half : ℤ) ≤ (b : ℤ) - (M_half : ℤ))
  have hb2 : ((b : ℤ) - (M_half : ℤ) : ℝ) ≤ (M_half : ℝ) := by
    have := b.2
    exact_mod_cast (by omega : (b : ℤ) - (M_half : ℤ) ≤ (M_half : ℤ))
  have hceil : (Nat.ceil (lam / (48 * sigma)) : ℝ) < lam / (48 * sigma) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlam (by positivity))
  have hM_real : (M_half : ℝ) < lam / (48 * sigma) + 2 := by
    rw [hM]; push_cast; linarith
  have hM_mul : (M_half : ℝ) * (48 * sigma) < lam + 96 * sigma := by
    have := mul_lt_mul_of_pos_right hM_real (by positivity : 0 < 48 * sigma)
    field_simp at this
    linarith
  unfold locBinCenter
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

/-- Helper constructing a valid bin index in `Fin (2 * M_half + 1)` from an integer bin `m` whose
`8 σ`-interior contains `μ ∈ [-λ, λ]`. -/
lemma exists_locBin_of_int {lam sigma μ : ℝ} (hsigma : 0 < sigma)
    (hμ : μ ∈ Set.Icc (-lam) lam) {M_half : ℕ}
    (hM : M_half = Nat.ceil (lam / (48 * sigma)) + 1) (g : Fin 3) (m : ℤ)
    (hleft : (g : ℝ) * (16 * sigma) + (m : ℝ) * (48 * sigma) + 8 * sigma ≤ μ)
    (hright : μ < (g : ℝ) * (16 * sigma) + ((m : ℝ) + 1) * (48 * sigma) - 8 * sigma) :
    ∃ b : Fin (2 * M_half + 1),
      Set.Icc (μ - 8 * sigma) (μ + 8 * sigma) ⊆ locBin sigma M_half g b := by
  have hg0 : (0 : ℝ) ≤ (g : ℝ) := Nat.cast_nonneg _
  have hg2 : (g : ℝ) ≤ 2 := by exact_mod_cast Nat.le_of_lt_succ g.2
  have hlam0 : 0 ≤ lam := by linarith [hμ.1, hμ.2]
  have hM_ge : lam / (48 * sigma) + 1 ≤ (M_half : ℝ) := by
    rw [hM]; push_cast
    linarith [Nat.le_ceil (lam / (48 * sigma))]
  have hM_mul : lam + 48 * sigma ≤ (M_half : ℝ) * (48 * sigma) := by
    have := mul_le_mul_of_nonneg_right hM_ge (by positivity : 0 ≤ 48 * sigma)
    field_simp at this
    linarith
  have hm_upper_real : (m : ℝ) < (M_half : ℝ) + 1 := by
    have : (m : ℝ) * (48 * sigma) < (M_half : ℝ) * (48 * sigma) + 48 * sigma := by
      nlinarith [hμ.2]
    nlinarith
  have hm_lower_real : -((M_half : ℝ) + 1) < (m : ℝ) := by
    have : -((M_half : ℝ) * (48 * sigma) + 48 * sigma) < (m : ℝ) * (48 * sigma) := by
      nlinarith [hμ.1]
    nlinarith
  have hm_up : m ≤ (M_half : ℤ) := by
    have : m < (M_half : ℤ) + 1 := by exact_mod_cast hm_upper_real
    omega
  have hm_lo : -(M_half : ℤ) ≤ m := by
    have : -((M_half : ℤ) + 1) < m := by exact_mod_cast hm_lower_real
    omega
  let idx : ℕ := (m + (M_half : ℤ)).toNat
  have hidx_lt : idx < 2 * M_half + 1 := by omega
  refine ⟨⟨idx, hidx_lt⟩, ?_⟩
  have hcast : (((⟨idx, hidx_lt⟩ : Fin (2 * M_half + 1)) : ℤ) - (M_half : ℤ)) = m := by
    simp [idx]; omega
  intro x hx
  simp only [locBin, Set.mem_Ico]
  rw [show (((⟨idx, hidx_lt⟩ : Fin (2 * M_half + 1)) : ℤ) - (M_half : ℤ) : ℝ) = (m : ℝ) from by
    exact_mod_cast hcast]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Three-shift disjoint boundary lemma: for EVERY `μ ∈ [-λ, λ]`, at least two of the three shifted
grids `g ∈ {0, 1, 2}` contain `[μ - 8σ, μ + 8σ]` inside a single bin. -/
lemma exists_two_good_locBins {lam sigma μ : ℝ} (hsigma : 0 < sigma)
    (hμ : μ ∈ Set.Icc (-lam) lam) {M_half : ℕ}
    (hM : M_half = Nat.ceil (lam / (48 * sigma)) + 1) :
    ∃ (g₁ g₂ : Fin 3) (b₁ b₂ : Fin (2 * M_half + 1)),
      g₁ ≠ g₂ ∧
      Set.Icc (μ - 8 * sigma) (μ + 8 * sigma) ⊆ locBin sigma M_half g₁ b₁ ∧
      Set.Icc (μ - 8 * sigma) (μ + 8 * sigma) ⊆ locBin sigma M_half g₂ b₂ := by
  let m₀ : ℤ := ⌊μ / (48 * sigma)⌋
  have hm₀_lo : (m₀ : ℝ) * (48 * sigma) ≤ μ := by
    have := Int.floor_le (μ / (48 * sigma))
    exact (le_div_iff₀ (by positivity)).mp this
  have hm₀_hi : μ < ((m₀ : ℝ) + 1) * (48 * sigma) := by
    have := Int.lt_floor_add_one (μ / (48 * sigma))
    exact (div_lt_iff₀ (by positivity)).mp this
  let r₀ : ℝ := μ - (m₀ : ℝ) * (48 * sigma)
  have hr₀_def : r₀ = μ - (m₀ : ℝ) * (48 * sigma) := rfl
  have hc0 : ((0 : Fin 3) : ℝ) = 0 := by norm_num
  have hc1 : ((1 : Fin 3) : ℝ) = 1 := by norm_num
  have hc2 : ((2 : Fin 3) : ℝ) = 2 := by norm_num
  by_cases h1 : r₀ < 8 * sigma
  · obtain ⟨b₁, hb₁⟩ := exists_locBin_of_int hsigma hμ hM 1 (m₀ - 1)
      (by rw [hc1]; push_cast; linarith) (by rw [hc1]; push_cast; linarith)
    obtain ⟨b₂, hb₂⟩ := exists_locBin_of_int hsigma hμ hM 2 (m₀ - 1)
      (by rw [hc2]; push_cast; linarith) (by rw [hc2]; push_cast; linarith)
    exact ⟨1, 2, b₁, b₂, by decide, hb₁, hb₂⟩
  · push_neg at h1
    by_cases h2 : r₀ < 24 * sigma
    · obtain ⟨b₀, hb₀⟩ := exists_locBin_of_int hsigma hμ hM 0 m₀
        (by rw [hc0]; push_cast; linarith) (by rw [hc0]; push_cast; linarith)
      obtain ⟨b₂, hb₂⟩ := exists_locBin_of_int hsigma hμ hM 2 (m₀ - 1)
        (by rw [hc2]; push_cast; linarith) (by rw [hc2]; push_cast; linarith)
      exact ⟨0, 2, b₀, b₂, by decide, hb₀, hb₂⟩
    · push_neg at h2
      by_cases h3 : r₀ < 40 * sigma
      · obtain ⟨b₀, hb₀⟩ := exists_locBin_of_int hsigma hμ hM 0 m₀
          (by rw [hc0]; push_cast; linarith) (by rw [hc0]; push_cast; linarith)
        obtain ⟨b₁, hb₁⟩ := exists_locBin_of_int hsigma hμ hM 1 m₀
          (by rw [hc1]; push_cast; linarith) (by rw [hc1]; push_cast; linarith)
        exact ⟨0, 1, b₀, b₁, by decide, hb₀, hb₁⟩
      · push_neg at h3
        obtain ⟨b₁, hb₁⟩ := exists_locBin_of_int hsigma hμ hM 1 m₀
          (by rw [hc1]; push_cast; linarith) (by rw [hc1]; push_cast; linarith)
        obtain ⟨b₂, hb₂⟩ := exists_locBin_of_int hsigma hμ hM 2 m₀
          (by rw [hc2]; push_cast; linarith) (by rw [hc2]; push_cast; linarith)
        exact ⟨1, 2, b₁, b₂, by decide, hb₁, hb₂⟩

/-! ## 7. Universal Hashed-Cell Query Primitive -/

/-- Super-cell `S_r = [off + r P - P/2, off + r P + P/2)` of period `P > 0` for `r : ℤ`. -/
def superCell (P off : ℝ) (r : ℤ) : Set ℝ :=
  Set.Ico (off + (r : ℝ) * P - P / 2) (off + (r : ℝ) * P + P / 2)

lemma superCell_measurableSet (P off : ℝ) (r : ℤ) : MeasurableSet (superCell P off r) :=
  measurableSet_Ico

lemma superCell_disjoint {P : ℝ} (hP : 0 < P) (off : ℝ) {r₁ r₂ : ℤ} (hne : r₁ ≠ r₂) :
    Disjoint (superCell P off r₁) (superCell P off r₂) := by
  rw [Set.disjoint_left]
  intro x hx1 hx2
  simp only [superCell, Set.mem_Ico] at hx1 hx2
  rcases lt_trichotomy r₁ r₂ with hlt | heq | hgt
  · have : (r₁ : ℝ) + 1 ≤ (r₂ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    nlinarith
  · exact absurd heq hne
  · have : (r₂ : ℝ) + 1 ≤ (r₁ : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    nlinarith

/-- Universal hashed-cell 1-bit query set parameterized by step-randomness `ω`, super-cell period `P`,
offset `off`, and measurable local profile `prof : ℝ → ℝ` with values in `[0, 1]`. -/
def hashedCellQuery {numBins R_max K_grid : ℕ} (P off : ℝ) (prof : ℝ → ℝ)
    (ω : StepRand numBins R_max K_grid) : Set ℝ :=
  ⋃ i : Fin (2 * R_max + 1),
    if ω.2.1 i = true then
      superCell P off ((i : ℤ) - (R_max : ℤ)) ∩
        {x : ℝ | ((ω.2.2 : ℝ) + 1 / 2) / (K_grid : ℝ) ≤
          prof (x - (off + ((i : ℤ) - (R_max : ℤ) : ℝ) * P))}
    else ∅

lemma hashedCellQuery_measurableSet {numBins R_max K_grid : ℕ} (P off : ℝ)
    {prof : ℝ → ℝ} (hprof : Measurable prof) (ω : StepRand numBins R_max K_grid) :
    MeasurableSet (hashedCellQuery P off prof ω) := by
  unfold hashedCellQuery
  refine MeasurableSet.iUnion fun i => ?_
  split_ifs
  · exact (superCell_measurableSet P off _).inter
      (measurableSet_le measurable_const (hprof.comp (measurable_id.sub_const _)))
  · exact MeasurableSet.empty

/-- Single-sample decoded observable `W(ω, y) = 2 * boolSign(ω.sign i*) * 1{y = true} ∈ {-2, 0, 2}`. -/
def decodeHashedBit {numBins R_max K_grid : ℕ} (i_star : Fin (2 * R_max + 1))
    (ω : StepRand numBins R_max K_grid) (y : Bool) : ℝ :=
  if y = true then 2 * boolSign (ω.2.1 i_star) else 0

/-- Exact unbiasedness (up to `1 / K_grid` dithering discretization) and **zero far-tail aliasing**
of `decodeHashedBit` across all super-cells `i ≠ i_star` and all `x` outside the super-cell grid. -/
lemma abs_integral_hashedCellQuery_sub_le {numBins R_max K_grid : ℕ}
    (hK : 0 < K_grid) {P : ℝ} (hP : 0 < P) (off : ℝ)
    {prof : ℝ → ℝ} (hprof_meas : Measurable prof)
    (hprof_mem : ∀ z, prof z ∈ Set.Icc (0 : ℝ) 1)
    (i_star : Fin (2 * R_max + 1)) {D : Measure ℝ} [IsProbabilityMeasure D] :
    |(∫ p, decodeHashedBit i_star p.1 (memBool (hashedCellQuery P off prof p.1) p.2)
        ∂(unifMeasure (StepRand numBins R_max K_grid)).prod D) -
      ∫ x, Set.indicator (superCell P off ((i_star : ℤ) - (R_max : ℤ)))
        (fun x => prof (x - (off + ((i_star : ℤ) - (R_max : ℤ) : ℝ) * P))) x ∂D| ≤
        1 / (K_grid : ℝ) := by
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  let r_star : ℤ := (i_star : ℤ) - (R_max : ℤ)
  let c_star : ℝ := off + ((i_star : ℤ) - (R_max : ℤ) : ℝ) * P
  let g : StepRand numBins R_max K_grid × ℝ → ℝ := fun p =>
    decodeHashedBit i_star p.1 (memBool (hashedCellQuery P off prof p.1) p.2)
  have hg_meas : ∀ ω : StepRand numBins R_max K_grid, Measurable (fun x => g (ω, x)) := by
    intro ω
    dsimp [g, decodeHashedBit]
    exact Measurable.ite
      ((measurable_memBool (hashedCellQuery_measurableSet P off hprof_meas ω))
        (MeasurableSet.singleton true))
      measurable_const measurable_const
  have hg_bdd : ∀ (ω : StepRand numBins R_max K_grid) (x : ℝ), |g (ω, x)| ≤ 2 := by
    intro ω x
    dsimp [g, decodeHashedBit]
    split_ifs
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_boolSign, mul_one]
    · norm_num
  rw [integral_unifMeasure_prod hg_meas hg_bdd]
  -- Pointwise inner expectation over `ω`:
  have hpoint : ∀ x : ℝ,
      ((Fintype.card (StepRand numBins R_max K_grid) : ℝ)⁻¹ *
        ∑ ω : StepRand numBins R_max K_grid, g (ω, x)) =
        Set.indicator (superCell P off r_star)
          (fun x => (K_grid : ℝ)⁻¹ * ∑ u : Fin K_grid,
            if ((u : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0) x := by
    intro x
    by_cases hx_star : x ∈ superCell P off r_star
    · simp only [hx_star, Set.indicator_of_mem]
      -- When `x ∈ superCell i_star`, membership in `hashedCellQuery` reduces to the `i_star` slice:
      have hmem_iff : ∀ ω : StepRand numBins R_max K_grid, x ∈ hashedCellQuery P off prof ω ↔
          (ω.2.1 i_star = true ∧
            ((ω.2.2 : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star)) := by
        intro ω
        unfold hashedCellQuery
        rw [Set.mem_iUnion]
        constructor
        · rintro ⟨i, hi⟩
          by_cases h_eq : i = i_star
          · subst h_eq
            split_ifs at hi with hs
            · exact ⟨hs, hi.2⟩
            · cases hi
          · split_ifs at hi with hs
            · exfalso
              have hne_r : ((i : ℤ) - (R_max : ℤ)) ≠ r_star := by
                intro hr
                apply h_eq
                ext
                have : (i : ℤ) = (i_star : ℤ) := by omega
                exact_mod_cast this
              exact Set.disjoint_left.mp (superCell_disjoint hP off hne_r) hi.1 hx_star
            · cases hi
        · rintro ⟨hs, hle⟩
          refine ⟨i_star, ?_⟩
          rw [if_pos hs]
          exact ⟨hx_star, hle⟩
      have hterm_eq : ∀ ω : StepRand numBins R_max K_grid, g (ω, x) =
          if ω.2.1 i_star = true then
            2 * (if ((ω.2.2 : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0)
          else 0 := by
        intro ω
        change decodeHashedBit i_star ω (memBool (hashedCellQuery P off prof ω) x) = _
        unfold decodeHashedBit
        by_cases hmem : memBool (hashedCellQuery P off prof ω) x = true
        · have hmem' := (hmem_iff ω).mp (memBool_eq_true.mp hmem)
          rw [if_pos hmem, if_pos hmem'.1, if_pos hmem'.2]
          simp [hmem'.1, boolSign]
        · have hnot : ¬ (ω.2.1 i_star = true ∧
              ((ω.2.2 : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star)) := by
            intro hand
            exact hmem (memBool_eq_true.mpr ((hmem_iff ω).mpr hand))
          rw [if_neg hmem]
          by_cases hs : ω.2.1 i_star = true
          · have hnot2 : ¬ (((ω.2.2 : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star)) :=
              fun h2 => hnot ⟨hs, h2⟩
            rw [if_pos hs, if_neg hnot2, mul_zero]
          · rw [if_neg hs]
      simp_rw [hterm_eq]
      exact avg_stepRand_true_u hK i_star
        (fun u => if ((u : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0)
    · simp only [hx_star, not_false_eq_true, Set.indicator_of_notMem]
      let F : StepRand numBins R_max K_grid → ℝ := fun ω =>
        if memBool (hashedCellQuery P off prof ω) x = true then (2 : ℝ) else 0
      have hF_inv : ∀ ω : StepRand numBins R_max K_grid, F (flipSign i_star ω) = F ω := by
        intro ω
        suffices hiff : x ∈ hashedCellQuery P off prof (flipSign i_star ω) ↔
            x ∈ hashedCellQuery P off prof ω by
          dsimp [F]
          by_cases hx_in : x ∈ hashedCellQuery P off prof ω
          · have hx_in' : x ∈ hashedCellQuery P off prof (flipSign i_star ω) := hiff.mpr hx_in
            rw [if_pos (memBool_eq_true.mpr hx_in'), if_pos (memBool_eq_true.mpr hx_in)]
          · have hx_in' : x ∉ hashedCellQuery P off prof (flipSign i_star ω) :=
              fun h => hx_in (hiff.mp h)
            have hnb1 : memBool (hashedCellQuery P off prof (flipSign i_star ω)) x ≠ true :=
              fun h => hx_in' (memBool_eq_true.mp h)
            have hnb2 : memBool (hashedCellQuery P off prof ω) x ≠ true :=
              fun h => hx_in (memBool_eq_true.mp h)
            rw [if_neg hnb1, if_neg hnb2]
        unfold hashedCellQuery
        simp only [Set.mem_iUnion]
        refine exists_congr fun i => ?_
        by_cases hi : i = i_star
        · subst hi
          constructor
          · intro h
            split_ifs at h
            · exact absurd h.1 hx_star
            · cases h
          · intro h
            split_ifs at h
            · exact absurd h.1 hx_star
            · cases h
        · have hsign_eq : (flipSign i_star ω).2.1 i = ω.2.1 i := by
            simp [flipSign, hi]
          have hu_eq : (flipSign i_star ω).2.2 = ω.2.2 := rfl
          rw [hsign_eq, hu_eq]
      have hg_eq : ∀ ω : StepRand numBins R_max K_grid, g (ω, x) = boolSign (ω.2.1 i_star) * F ω := by
        intro ω
        change decodeHashedBit i_star ω (memBool (hashedCellQuery P off prof ω) x) = _
        dsimp [decodeHashedBit, F]
        split_ifs <;> ring
      simp_rw [hg_eq]
      rw [sum_stepRand_boolSign_zero i_star hF_inv, mul_zero]
  simp_rw [hpoint]
  have hint1 : Integrable (Set.indicator (superCell P off r_star)
      (fun x => (K_grid : ℝ)⁻¹ * ∑ u : Fin K_grid,
        if ((u : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0)) D := by
    refine (Integrable.of_mem_Icc 0 1 ?_ ?_).indicator (superCell_measurableSet P off r_star)
    · have hm_sum : Measurable (fun x : ℝ => ∑ u : Fin K_grid,
          if ((u : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0) :=
        Finset.measurable_sum Finset.univ fun u _ =>
          Measurable.ite
            (measurableSet_le measurable_const (hprof_meas.comp (measurable_id.sub_const _)))
            measurable_const measurable_const
      exact (hm_sum.const_mul (K_grid : ℝ)⁻¹).aemeasurable
    · refine ae_of_all D fun x => ⟨by positivity, ?_⟩
      have hle : (∑ u : Fin K_grid,
          if ((u : ℝ) + 1 / 2) / K_grid ≤ prof (x - c_star) then (1 : ℝ) else 0) ≤ (K_grid : ℝ) := by
        calc
          _ ≤ ∑ _u : Fin K_grid, (1 : ℝ) := Finset.sum_le_sum fun u _ => by split_ifs <;> norm_num
          _ = (K_grid : ℝ) := by simp
      have hK_pos : (0 : ℝ) < K_grid := Nat.cast_pos.mpr hK
      rw [inv_mul_le_iff₀ hK_pos, mul_one]
      exact hle
  have hint2 : Integrable (Set.indicator (superCell P off r_star)
      (fun x => prof (x - c_star))) D := by
    refine (Integrable.of_mem_Icc 0 1
      (hprof_meas.comp (measurable_id.sub_const _)).aemeasurable
      (ae_of_all D fun x => hprof_mem _)).indicator (superCell_measurableSet P off r_star)
  rw [← integral_sub hint1 hint2]
  calc
    |∫ x, (Set.indicator (superCell P off r_star) _ x -
        Set.indicator (superCell P off r_star) (fun x => prof (x - c_star)) x) ∂D|
        ≤ ∫ x, |Set.indicator (superCell P off r_star) _ x -
            Set.indicator (superCell P off r_star) (fun x => prof (x - c_star)) x| ∂D :=
      abs_integral_le_integral_abs
    _ ≤ ∫ _x, (1 / (K_grid : ℝ)) ∂D := by
      refine integral_mono (hint1.sub hint2).abs (integrable_const _) fun x => ?_
      by_cases hx : x ∈ superCell P off r_star
      · simp only [hx, Set.indicator_of_mem]
        exact abs_grid_approx_le hK (hprof_mem (x - c_star))
      · simp only [hx, not_false_eq_true, Set.indicator_of_notMem, sub_self, abs_zero]
        positivity
    _ = 1 / (K_grid : ℝ) := by simp

/-- Second-moment tail control for `decodeHashedBit`: if `prof` vanishes near the local center so
that every active point across ALL super-cells satisfies `R_cut < |x - μ|`, then `𝔼[W^2] ≤ 4 * ℙ(|X - μ| > R_cut)`. -/
lemma integral_sq_hashedCellQuery_le {numBins R_max K_grid : ℕ}
    (hK : 0 < K_grid) (P off : ℝ) {prof : ℝ → ℝ} (hprof_meas : Measurable prof)
    (i_star : Fin (2 * R_max + 1)) {D : Measure ℝ} [IsProbabilityMeasure D]
    {μ R_cut : ℝ}
    (hsupport : ∀ (i : Fin (2 * R_max + 1)) (x : ℝ),
      x ∈ superCell P off ((i : ℤ) - (R_max : ℤ)) →
      0 < prof (x - (off + ((i : ℤ) - (R_max : ℤ) : ℝ) * P)) →
      R_cut < |x - μ|) :
    (∫ p, (decodeHashedBit i_star p.1 (memBool (hashedCellQuery P off prof p.1) p.2)) ^ 2
      ∂(unifMeasure (StepRand numBins R_max K_grid)).prod D) ≤
        4 * D.real {x : ℝ | R_cut < |x - μ|} := by
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  let g2 : StepRand numBins R_max K_grid × ℝ → ℝ := fun p =>
    (decodeHashedBit i_star p.1 (memBool (hashedCellQuery P off prof p.1) p.2)) ^ 2
  have hg2_meas : ∀ ω : StepRand numBins R_max K_grid, Measurable (fun x => g2 (ω, x)) := by
    intro ω
    dsimp [g2, decodeHashedBit]
    exact (Measurable.ite
      ((measurable_memBool (hashedCellQuery_measurableSet P off hprof_meas ω))
        (MeasurableSet.singleton true))
      measurable_const measurable_const).pow_const 2
  have hg2_bdd : ∀ (ω : StepRand numBins R_max K_grid) (x : ℝ), |g2 (ω, x)| ≤ 4 := by
    intro ω x
    dsimp [g2, decodeHashedBit]
    split_ifs
    · have : (2 * boolSign (ω.2.1 i_star)) ^ 2 = 4 := by
        cases ω.2.1 i_star <;> norm_num [boolSign]
      rw [this]; norm_num
    · norm_num
  rw [integral_unifMeasure_prod hg2_meas hg2_bdd]
  let tailSet : Set ℝ := {x : ℝ | R_cut < |x - μ|}
  have htail_meas : MeasurableSet tailSet :=
    measurableSet_lt measurable_const ((measurable_id.sub_const μ).norm)
  calc
    (∫ x, ((Fintype.card (StepRand numBins R_max K_grid) : ℝ)⁻¹ *
        ∑ ω : StepRand numBins R_max K_grid, g2 (ω, x)) ∂D)
        ≤ ∫ x, Set.indicator tailSet (fun _ => (4 : ℝ)) x ∂D := by
          refine integral_mono ?_ ((integrable_const 4).indicator htail_meas) fun x => ?_
          · refine Integrable.of_mem_Icc 0 4 ?_ (ae_of_all D fun x => ?_)
            · exact ((Finset.measurable_sum Finset.univ fun ω _ =>
                hg2_meas ω).const_mul _).aemeasurable
            · refine ⟨by positivity, ?_⟩
              have hle : (∑ ω : StepRand numBins R_max K_grid, g2 (ω, x)) ≤
                  (Fintype.card (StepRand numBins R_max K_grid) : ℝ) * 4 := by
                calc
                  (∑ ω : StepRand numBins R_max K_grid, g2 (ω, x)) ≤
                      ∑ _ω : StepRand numBins R_max K_grid, (4 : ℝ) :=
                    Finset.sum_le_sum fun ω _ => (le_abs_self _).trans (hg2_bdd ω x)
                  _ = (Fintype.card (StepRand numBins R_max K_grid) : ℝ) * 4 := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hc_pos : (0 : ℝ) < Fintype.card (StepRand numBins R_max K_grid) :=
                Nat.cast_pos.mpr Fintype.card_pos
              rwa [inv_mul_le_iff₀ hc_pos]
          · by_cases hxt : x ∈ tailSet
            · simp only [hxt, Set.indicator_of_mem]
              have hle : (∑ ω : StepRand numBins R_max K_grid, g2 (ω, x)) ≤
                  (Fintype.card (StepRand numBins R_max K_grid) : ℝ) * 4 := by
                calc
                  (∑ ω : StepRand numBins R_max K_grid, g2 (ω, x)) ≤
                      ∑ _ω : StepRand numBins R_max K_grid, (4 : ℝ) :=
                    Finset.sum_le_sum fun ω _ => (le_abs_self _).trans (hg2_bdd ω x)
                  _ = (Fintype.card (StepRand numBins R_max K_grid) : ℝ) * 4 := by
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
              have hc_pos : (0 : ℝ) < Fintype.card (StepRand numBins R_max K_grid) :=
                Nat.cast_pos.mpr Fintype.card_pos
              rwa [inv_mul_le_iff₀ hc_pos]
            · simp only [hxt, not_false_eq_true, Set.indicator_of_notMem]
              suffices hall0 : ∀ ω : StepRand numBins R_max K_grid, g2 (ω, x) = 0 by
                simp_rw [hall0]
                simp
              intro ω
              change (decodeHashedBit i_star ω (memBool (hashedCellQuery P off prof ω) x)) ^ 2 = 0
              unfold decodeHashedBit
              split_ifs with hmem
              · exfalso
                rw [memBool_eq_true] at hmem
                unfold hashedCellQuery at hmem
                rw [Set.mem_iUnion] at hmem
                obtain ⟨i, hi⟩ := hmem
                split_ifs at hi with hs
                · have hpos_u : (0 : ℝ) < ((ω.2.2 : ℝ) + 1 / 2) / (K_grid : ℝ) := by
                    have hK_pos : (0 : ℝ) < K_grid := Nat.cast_pos.mpr hK
                    have hu0 : (0 : ℝ) ≤ (ω.2.2 : ℝ) := Nat.cast_nonneg _
                    positivity
                  have hpos_prof : 0 < prof (x - (off + ((i : ℤ) - (R_max : ℤ) : ℝ) * P)) :=
                    lt_of_lt_of_le hpos_u hi.2
                  exact hxt (hsupport i x hi.1 hpos_prof)
                · cases hi
              · norm_num
    _ = 4 * D.real tailSet := by
      rw [integral_indicator_const 4 htail_meas, smul_eq_mul, mul_comm]


/-! ## 8. Product Currying & Stage 1 Localization Concentration -/

/-- Measurable currying equivalence `(α × β → γ) ≃ᵐ (α → β → γ)`. -/
def piCurryEquiv (α β γ : Type) [MeasurableSpace γ] : (α × β → γ) ≃ᵐ (α → β → γ) where
  toEquiv :=
    { toFun := fun z a b => z (a, b)
      invFun := fun w p => w p.1 p.2
      left_inv := fun z => by ext ⟨a, b⟩; rfl
      right_inv := fun _ => rfl }
  measurable_toFun := by
    rw [measurable_pi_iff]; intro a; rw [measurable_pi_iff]; intro b
    exact measurable_pi_apply (a, b)
  measurable_invFun := by
    rw [measurable_pi_iff]; rintro ⟨a, b⟩
    exact (measurable_pi_apply b).comp (measurable_pi_apply a)

@[simp] lemma piCurryEquiv_symm_apply {α β γ : Type} [MeasurableSpace γ]
    (w : α → β → γ) (p : α × β) : (piCurryEquiv α β γ).symm w p = w p.1 p.2 := rfl

lemma measurePreserving_piCurry (α β γ : Type) [Fintype α] [Fintype β] [MeasurableSpace γ]
    (ν : Measure γ) [IsProbabilityMeasure ν] :
    MeasurePreserving (piCurryEquiv α β γ)
      (Measure.pi fun _ : α × β => ν)
      (Measure.pi fun _ : α => Measure.pi fun _ : β => ν) := by
  suffices hsymm : MeasurePreserving (piCurryEquiv α β γ).symm
      (Measure.pi fun _ : α => Measure.pi fun _ : β => ν)
      (Measure.pi fun _ : α × β => ν) from hsymm.symm
  refine ⟨(piCurryEquiv α β γ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have hpre : (piCurryEquiv α β γ).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun a : α => Set.univ.pi (fun b : β => s (a, b))) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
      piCurryEquiv_symm_apply]
    exact ⟨fun h a b => h (a, b), fun h p => h p.1 p.2⟩
  rw [hpre, Measure.pi_pi]
  simp_rw [Measure.pi_pi]
  exact (Fintype.prod_prod_type (fun p : α × β => ν (s p))).symm

lemma measureReal_iUnion_fintype_le {ι α : Type} [Fintype ι] [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (s : ι → Set α) :
    μ.real (⋃ i : ι, s i) ≤ ∑ i : ι, μ.real (s i) := by
  simp only [measureReal_def]
  have h1 : μ (⋃ i : ι, s i) ≤ ∑ i : ι, μ (s i) := measure_iUnion_fintype_le μ s
  have hfin : (∑ i : ι, μ (s i)) ≠ ∞ :=
    ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ (s i)
  calc
    (μ (⋃ i : ι, s i)).toReal ≤ (∑ i : ι, μ (s i)).toReal := ENNReal.toReal_mono hfin h1
    _ = ∑ i : ι, (μ (s i)).toReal :=
      ENNReal.toReal_sum fun i _ => measure_ne_top μ (s i)

lemma measureReal_union_le {α : Type} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (A B : Set α) : μ.real (A ∪ B) ≤ μ.real A + μ.real B := by
  simp only [measureReal_def]
  have h1 : μ (A ∪ B) ≤ μ A + μ B := measure_union_le A B
  have hfin : μ A + μ B ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ A, measure_ne_top μ B⟩
  calc
    (μ (A ∪ B)).toReal ≤ (μ A + μ B).toReal := ENNReal.toReal_mono hfin h1
    _ = (μ A).toReal + (μ B).toReal := ENNReal.toReal_add (measure_ne_top μ A) (measure_ne_top μ B)

/-- Deterministic minimizer of `score : Fin N → ℕ` for `0 < N`. -/
noncomputable def argminFin {N : ℕ} (hN : 0 < N) (score : Fin N → ℕ) : Fin N :=
  Classical.choose
    (Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, hN⟩, Finset.mem_univ _⟩ score)

lemma argminFin_le {N : ℕ} (hN : 0 < N) (score : Fin N → ℕ) (b : Fin N) :
    score (argminFin hN score) ≤ score b := by
  have hspec := Classical.choose_spec
    (Finset.exists_mem_eq_inf' (s := Finset.univ) ⟨⟨0, hN⟩, Finset.mem_univ _⟩ score)
  unfold argminFin
  rw [← hspec.2]
  exact Finset.inf'_le score (Finset.mem_univ b)

lemma argminFin_eq_of_strict {N : ℕ} (hN : 0 < N) (score : Fin N → ℕ) (b_star : Fin N)
    (hstrict : ∀ b : Fin N, b ≠ b_star → score b_star < score b) :
    argminFin hN score = b_star := by
  by_contra hne
  have hlt := hstrict (argminFin hN score) hne
  have hle := argminFin_le hN score b_star
  omega

/-- Stage 1 coding-based 1-bit query set for grid `g ∈ {0, 1, 2}`. -/
def locQuerySet (sigma : ℝ) (M_half : ℕ) {R_max K_grid : ℕ} (g : Fin 3)
    (ω : StepRand (2 * M_half + 1) R_max K_grid) : Set ℝ :=
  ⋃ b : Fin (2 * M_half + 1), if ω.1 b = true then locBin sigma M_half g b else ∅

lemma locQuerySet_measurableSet (sigma : ℝ) (M_half : ℕ) {R_max K_grid : ℕ} (g : Fin 3)
    (ω : StepRand (2 * M_half + 1) R_max K_grid) :
    MeasurableSet (locQuerySet sigma M_half g ω) := by
  unfold locQuerySet
  refine MeasurableSet.iUnion fun b => ?_
  split_ifs
  · exact locBin_measurableSet sigma M_half g b
  · exact MeasurableSet.empty

/-- Hamming disagreement count between observed bits `ys` and code column `b`. -/
def locDisagreeCount {M_half R_max K_grid L : ℕ}
    (ωs : Fin L → StepRand (2 * M_half + 1) R_max K_grid)
    (ys : Fin L → Bool) (b : Fin (2 * M_half + 1)) : ℕ :=
  (Finset.univ.filter (fun ℓ : Fin L => (ys ℓ != (ωs ℓ).1 b) = true)).card

/-- Nearest-neighbor bin decoder for grid `g`. -/
def locDecodeGrid {M_half R_max K_grid L : ℕ}
    (ωs : Fin L → StepRand (2 * M_half + 1) R_max K_grid) (ys : Fin L → Bool) :
    Fin (2 * M_half + 1) :=
  argminFin (by omega) (locDisagreeCount ωs ys)

/-- Generic measurability of any transcript-based map on a finite sample product. -/
lemma measurable_of_stepRand_transcript {ι : Type} [Fintype ι] {numBins R_max K_grid : ℕ}
    {q : ι → StepRand numBins R_max K_grid → Set ℝ}
    (hq : ∀ i ω, MeasurableSet (q i ω)) {β : Type} [MeasurableSpace β]
    (dec : (ι → StepRand numBins R_max K_grid) → (ι → Bool) → β) :
    Measurable (fun z : ι → StepRand numBins R_max K_grid × ℝ =>
      dec (fun i => (z i).1) (fun i => memBool (q i (z i).1) (z i).2)) := by
  have hm_pair : Measurable (fun z : ι → StepRand numBins R_max K_grid × ℝ =>
      ((fun i => (z i).1), (fun i => memBool (q i (z i).1) (z i).2))) := by
    refine Measurable.prodMk ?_ ?_
    · rw [measurable_pi_iff]
      intro i
      exact measurable_fst.comp (measurable_pi_apply i)
    · rw [measurable_pi_iff]
      intro i
      have hm_single : Measurable (fun p : StepRand numBins R_max K_grid × ℝ =>
          memBool (q i p.1) p.2) := by
        intro s hs
        have : (fun p : StepRand numBins R_max K_grid × ℝ => memBool (q i p.1) p.2) ⁻¹' s =
            ⋃ ω : StepRand numBins R_max K_grid,
              ({ω} : Set (StepRand numBins R_max K_grid)) ×ˢ
                (memBool (q i ω) ⁻¹' s) := by
          ext ⟨ω, x⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun ω =>
          (MeasurableSet.singleton ω).prod (measurable_memBool (hq i ω) hs)
      exact hm_single.comp (measurable_pi_apply i)
  exact (Measurable.of_discrete (f := fun p :
    (ι → StepRand numBins R_max K_grid) × (ι → Bool) => dec p.1 p.2)).comp hm_pair

/-- Single-grid Stage 1 failure probability: if `[μ(D) - 8σ, μ(D) + 8σ] ⊆ B_{g, b*}`, then
`locDecodeGrid` recovers `b*` except with probability `≤ (2 * M_half + 1) * exp (- L / 32)`. -/
lemma locGrid_fail_prob_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D)
    {M_half R_max K_grid L : ℕ} (hK : 0 < K_grid) (hL : 0 < L)
    (g : Fin 3) (b_star : Fin (2 * M_half + 1))
    (hgood : Set.Icc (meanOf D - 8 * sigma) (meanOf D + 8 * sigma) ⊆
      locBin sigma M_half g b_star) :
    (Measure.pi fun _ : Fin L =>
      (unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)).prod D).real
      {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
        locDecodeGrid (fun ℓ => (z ℓ).1)
          (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) ≠ b_star} ≤
      ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) := by
  haveI := hD.isProb
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)
  let ν := (unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)).prod D
  let P_L := Measure.pi fun _ : Fin L => ν
  have hcompl_le : D.real (locBin sigma M_half g b_star)ᶜ ≤ 1 / 8 := by
    have hsub : (locBin sigma M_half g b_star)ᶜ ⊆ {x : ℝ | 8 * sigma < |x - meanOf D|} := by
      intro x hx
      by_contra hle
      simp only [Set.mem_setOf_eq, not_lt] at hle
      have habs := abs_le.mp hle
      exact hx (hgood ⟨by linarith [habs.1], by linarith [habs.2]⟩)
    calc
      D.real (locBin sigma M_half g b_star)ᶜ
          ≤ D.real {x : ℝ | 8 * sigma < |x - meanOf D|} :=
            measureReal_mono hsub (measure_ne_top D _)
      _ ≤ (sigma / (8 * sigma)) ^ k :=
            hD.measureReal_abs_sub_gt_le hk hsigma (by positivity)
      _ = (1 / 8 : ℝ) ^ k := by
            congr 1
            field_simp [hsigma.ne']
      _ ≤ (1 / 8 : ℝ) ^ (1 : ℝ) :=
            rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hk.le
      _ = 1 / 8 := rpow_one _
  have hbin_ge : 7 / 8 ≤ D.real (locBin sigma M_half g b_star) := by
    have hcompl_eq := probReal_compl_eq_one_sub (μ := D) (locBin_measurableSet sigma M_half g b_star)
    linarith
  let f : Fin (2 * M_half + 1) → StepRand (2 * M_half + 1) R_max K_grid × ℝ → ℝ := fun b p =>
    if (memBool (locQuerySet sigma M_half g p.1) p.2 != p.1.1 b) = true then 1 else 0
  have hf_meas_slice : ∀ (b : Fin (2 * M_half + 1))
      (ω : StepRand (2 * M_half + 1) R_max K_grid), Measurable (fun x : ℝ => f b (ω, x)) := by
    intro b ω
    dsimp [f]
    exact Measurable.ite
      (((Measurable.of_discrete (f := fun y : Bool => (y != ω.1 b))).comp
        (measurable_memBool (locQuerySet_measurableSet sigma M_half g ω)))
        (MeasurableSet.singleton true))
      measurable_const measurable_const
  have hf_meas : ∀ b : Fin (2 * M_half + 1), Measurable (f b) := by
    intro b s hs
    have : f b ⁻¹' s = ⋃ ω : StepRand (2 * M_half + 1) R_max K_grid,
        ({ω} : Set (StepRand (2 * M_half + 1) R_max K_grid)) ×ˢ ((fun x => f b (ω, x)) ⁻¹' s) := by
      ext ⟨ω, x⟩; simp
    rw [this]
    exact MeasurableSet.iUnion fun ω => (MeasurableSet.singleton ω).prod (hf_meas_slice b ω hs)
  have hf_mem : ∀ (b : Fin (2 * M_half + 1))
      (p : StepRand (2 * M_half + 1) R_max K_grid × ℝ), f b p ∈ Set.Icc (0 : ℝ) 1 := by
    intro b p; dsimp [f]; split_ifs <;> simp
  have hf_bdd : ∀ (b : Fin (2 * M_half + 1))
      (ω : StepRand (2 * M_half + 1) R_max K_grid) (x : ℝ), |f b (ω, x)| ≤ 1 := by
    intro b ω x; dsimp [f]; split_ifs <;> norm_num
  let Bad : Fin (2 * M_half + 1) → Set (Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ) :=
    fun b =>
      if b = b_star then
        {z | (L : ℝ) / 4 ≤ ∑ ℓ : Fin L, f b_star (z ℓ)}
      else
        {z | ∑ ℓ : Fin L, f b (z ℓ) ≤ (L : ℝ) / 4}
  have hBad_le : ∀ b : Fin (2 * M_half + 1), P_L.real (Bad b) ≤ Real.exp (- (L : ℝ) / 32) := by
    intro b
    have hL_ne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
    have hexp_eq : Real.exp (- 2 * ((L : ℝ) / 8) ^ 2 / L) = Real.exp (- (L : ℝ) / 32) := by
      congr 1; field_simp [hL_ne]; ring
    by_cases hb : b = b_star
    · rw [hb]
      simp only [Bad, ↓reduceIte]
      have hint_bstar : (∫ p, f b_star p ∂ν) ≤ 1 / 8 := by
        rw [integral_unifMeasure_prod (hf_meas_slice b_star) (hf_bdd b_star)]
        have hpoint_le : ∀ x : ℝ,
            ((Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ)⁻¹ *
              ∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b_star (ω, x)) ≤
              Set.indicator (locBin sigma M_half g b_star)ᶜ (fun _ => (1 : ℝ)) x := by
          intro x
          by_cases hx : x ∈ locBin sigma M_half g b_star
          · have hx_not_compl : x ∉ (locBin sigma M_half g b_star)ᶜ := by simp [hx]
            rw [Set.indicator_of_notMem hx_not_compl]
            suffices hall0 : ∀ ω : StepRand (2 * M_half + 1) R_max K_grid, f b_star (ω, x) = 0 by
              simp_rw [hall0]; simp
            intro ω
            have hmem_iff : x ∈ locQuerySet sigma M_half g ω ↔ ω.1 b_star = true := by
              unfold locQuerySet
              rw [Set.mem_iUnion]
              constructor
              · rintro ⟨b', hb'⟩
                by_cases hbb : b' = b_star
                · rw [hbb] at hb'
                  split_ifs at hb' with hc
                  · exact hc
                  · cases hb'
                · split_ifs at hb' with hc
                  · exact False.elim (Set.disjoint_left.mp
                      (locBin_disjoint hsigma M_half g hbb) hb' hx)
                  · cases hb'
              · intro hc
                exact ⟨b_star, by rw [if_pos hc]; exact hx⟩
            change (if (memBool (locQuerySet sigma M_half g ω) x != ω.1 b_star) = true then (1 : ℝ) else 0) = 0
            by_cases hc : ω.1 b_star = true
            · have hm : memBool (locQuerySet sigma M_half g ω) x = true :=
                memBool_eq_true.mpr (hmem_iff.mpr hc)
              simp [hm, hc]
            · have hm : memBool (locQuerySet sigma M_half g ω) x = false :=
                memBool_eq_false.mpr (fun h => hc (hmem_iff.mp h))
              have hc' : ω.1 b_star = false := Bool.eq_false_iff.mpr hc
              simp [hm, hc']
          · have hx_compl : x ∈ (locBin sigma M_half g b_star)ᶜ := hx
            rw [Set.indicator_of_mem hx_compl]
            have hle : (∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b_star (ω, x)) ≤
                (Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ) := by
              calc
                _ ≤ ∑ _ω : StepRand (2 * M_half + 1) R_max K_grid, (1 : ℝ) :=
                  Finset.sum_le_sum fun ω _ => (hf_mem b_star (ω, x)).2
                _ = (Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ) := by
                  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
            have hc_pos : (0 : ℝ) < Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) :=
              Nat.cast_pos.mpr Fintype.card_pos
            rw [inv_mul_le_iff₀ hc_pos, mul_one]
            exact hle
        calc
          (∫ x, ((Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ)⁻¹ *
              ∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b_star (ω, x)) ∂D)
              ≤ ∫ x, Set.indicator (locBin sigma M_half g b_star)ᶜ (fun _ => (1 : ℝ)) x ∂D := by
                refine integral_mono ?_
                  ((integrable_const 1).indicator (locBin_measurableSet sigma M_half g b_star).compl)
                  hpoint_le
                refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all D fun x => ⟨by positivity, ?_⟩)
                · exact ((Finset.measurable_sum Finset.univ fun ω _ =>
                    hf_meas_slice b_star ω).const_mul _).aemeasurable
                · exact (hpoint_le x).trans (by by_cases h : x ∈ (locBin sigma M_half g b_star)ᶜ <;> simp [h])
          _ = D.real (locBin sigma M_half g b_star)ᶜ := by
                rw [integral_indicator_const 1 (locBin_measurableSet sigma M_half g b_star).compl,
                  smul_eq_mul, mul_one]
          _ ≤ 1 / 8 := hcompl_le
      have hsub_u :
          {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
            (L : ℝ) / 4 ≤ ∑ ℓ : Fin L, f b_star (z ℓ)} ⊆
          {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
            (∑ _ℓ : Fin L, ∫ p, f b_star p ∂ν) + (L : ℝ) / 8 ≤ ∑ ℓ : Fin L, f b_star (z ℓ)} := by
        intro z hz
        simp only [Set.mem_setOf_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hz ⊢
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith
      calc
        P_L.real {z | (L : ℝ) / 4 ≤ ∑ ℓ : Fin L, f b_star (z ℓ)}
            ≤ P_L.real {z | (∑ _ℓ : Fin L, ∫ p, f b_star p ∂ν) + (L : ℝ) / 8 ≤
                ∑ ℓ : Fin L, f b_star (z ℓ)} := measureReal_mono hsub_u (measure_ne_top P_L _)
        _ ≤ Real.exp (- 2 * ((L : ℝ) / 8) ^ 2 / L) :=
              pi_hoeffding_upper hL (fun _ => hf_meas b_star) (fun _ => hf_mem b_star) (by positivity)
        _ = Real.exp (- (L : ℝ) / 32) := hexp_eq
    · simp only [Bad, if_neg hb]
      have hint_b : 7 / 16 ≤ ∫ p, f b p ∂ν := by
        rw [integral_unifMeasure_prod (hf_meas_slice b) (hf_bdd b)]
        have hpoint_ge : ∀ x : ℝ,
            Set.indicator (locBin sigma M_half g b_star) (fun _ => (1 / 2 : ℝ)) x ≤
              ((Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ)⁻¹ *
                ∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b (ω, x)) := by
          intro x
          by_cases hx : x ∈ locBin sigma M_half g b_star
          · rw [Set.indicator_of_mem hx]
            have hx_not_b : x ∉ locBin sigma M_half g b :=
              Set.disjoint_left.mp (locBin_disjoint hsigma M_half g (Ne.symm hb)) hx
            have hpred_inv : ∀ ω : StepRand (2 * M_half + 1) R_max K_grid,
                memBool (locQuerySet sigma M_half g (flipCode b ω)) x =
                  memBool (locQuerySet sigma M_half g ω) x := by
              intro ω
              suffices hiff : x ∈ locQuerySet sigma M_half g (flipCode b ω) ↔
                  x ∈ locQuerySet sigma M_half g ω by
                by_cases h1 : x ∈ locQuerySet sigma M_half g ω
                · rw [memBool_eq_true.mpr (hiff.mpr h1), memBool_eq_true.mpr h1]
                · rw [memBool_eq_false.mpr (fun h => h1 (hiff.mp h)), memBool_eq_false.mpr h1]
              unfold locQuerySet
              simp only [Set.mem_iUnion]
              refine exists_congr fun b' => ?_
              by_cases hbb : b' = b
              · rw [hbb]
                constructor
                · intro h
                  split_ifs at h
                  · exact absurd h hx_not_b
                  · cases h
                · intro h
                  split_ifs at h
                  · exact absurd h hx_not_b
                  · cases h
              · have hc_eq : (flipCode b ω).1 b' = ω.1 b' := by simp [flipCode, hbb]
                rw [hc_eq]
            have heq := avg_stepRand_code_mismatch (R_max := R_max)
              (pred := fun ω => memBool (locQuerySet sigma M_half g ω) x) hK b hpred_inv
            exact heq.ge
          · rw [Set.indicator_of_notMem hx]
            have : 0 ≤ ∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b (ω, x) :=
              Finset.sum_nonneg fun ω _ => (hf_mem b (ω, x)).1
            positivity
        calc
          (7 / 16 : ℝ) ≤ (1 / 2) * D.real (locBin sigma M_half g b_star) := by linarith
          _ = ∫ x, Set.indicator (locBin sigma M_half g b_star) (fun _ => (1 / 2 : ℝ)) x ∂D := by
                rw [integral_indicator_const (1 / 2 : ℝ) (locBin_measurableSet sigma M_half g b_star),
                  smul_eq_mul, mul_comm]
          _ ≤ ∫ x, ((Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ)⁻¹ *
                ∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b (ω, x)) ∂D := by
                refine integral_mono
                  ((integrable_const _).indicator (locBin_measurableSet sigma M_half g b_star))
                  ?_ hpoint_ge
                refine Integrable.of_mem_Icc 0 1 ?_ (ae_of_all D fun x => ⟨by positivity, ?_⟩)
                · exact ((Finset.measurable_sum Finset.univ fun ω _ =>
                    hf_meas_slice b ω).const_mul _).aemeasurable
                · have hle : (∑ ω : StepRand (2 * M_half + 1) R_max K_grid, f b (ω, x)) ≤
                      (Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ) := by
                    calc
                      _ ≤ ∑ _ω : StepRand (2 * M_half + 1) R_max K_grid, (1 : ℝ) :=
                        Finset.sum_le_sum fun ω _ => (hf_mem b (ω, x)).2
                      _ = (Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) : ℝ) := by
                        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
                  have hc_pos : (0 : ℝ) < Fintype.card (StepRand (2 * M_half + 1) R_max K_grid) :=
                    Nat.cast_pos.mpr Fintype.card_pos
                  rw [inv_mul_le_iff₀ hc_pos, mul_one]
                  exact hle
      have hsub_l :
          {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
            ∑ ℓ : Fin L, f b (z ℓ) ≤ (L : ℝ) / 4} ⊆
          {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
            ∑ ℓ : Fin L, f b (z ℓ) ≤ (∑ _ℓ : Fin L, ∫ p, f b p ∂ν) - (L : ℝ) / 8} := by
        intro z hz
        simp only [Set.mem_setOf_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hz ⊢
        have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
        nlinarith
      calc
        P_L.real {z | ∑ ℓ : Fin L, f b (z ℓ) ≤ (L : ℝ) / 4}
            ≤ P_L.real {z | ∑ ℓ : Fin L, f b (z ℓ) ≤
                (∑ _ℓ : Fin L, ∫ p, f b p ∂ν) - (L : ℝ) / 8} :=
              measureReal_mono hsub_l (measure_ne_top P_L _)
        _ ≤ Real.exp (- 2 * ((L : ℝ) / 8) ^ 2 / L) :=
              pi_hoeffding_lower hL (fun _ => hf_meas b) (fun _ => hf_mem b) (by positivity)
        _ = Real.exp (- (L : ℝ) / 32) := hexp_eq
  have hsub_union :
      {z : Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
        locDecodeGrid (fun ℓ => (z ℓ).1)
          (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) ≠ b_star} ⊆
        ⋃ b : Fin (2 * M_half + 1), Bad b := by
    intro z hz
    simp only [Set.mem_setOf_eq] at hz
    by_contra hnot
    rw [Set.mem_iUnion, not_exists] at hnot
    apply hz
    refine argminFin_eq_of_strict (by omega) _ b_star fun b hne => ?_
    have hnb_star : z ∉ Bad b_star := hnot b_star
    have hnb : z ∉ Bad b := hnot b
    simp only [Bad, ↓reduceIte, if_neg hne, Set.mem_setOf_eq, not_le] at hnb_star hnb
    have hsum_eq : ∀ b' : Fin (2 * M_half + 1), (∑ ℓ : Fin L, f b' (z ℓ)) =
        (locDisagreeCount (fun ℓ => (z ℓ).1)
          (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) b' : ℝ) := by
      intro b'
      dsimp [f, locDisagreeCount]
      rw [Finset.sum_boole]
    rw [hsum_eq b_star] at hnb_star
    rw [hsum_eq b] at hnb
    have hlt_real : (locDisagreeCount (fun ℓ => (z ℓ).1)
        (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) b_star : ℝ) <
      (locDisagreeCount (fun ℓ => (z ℓ).1)
        (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) b : ℝ) := by
      linarith
    exact_mod_cast hlt_real
  calc
    P_L.real {z | locDecodeGrid (fun ℓ => (z ℓ).1)
        (fun ℓ => memBool (locQuerySet sigma M_half g (z ℓ).1) (z ℓ).2) ≠ b_star}
        ≤ P_L.real (⋃ b : Fin (2 * M_half + 1), Bad b) :=
          measureReal_mono hsub_union (measure_ne_top P_L _)
    _ ≤ ∑ b : Fin (2 * M_half + 1), P_L.real (Bad b) := measureReal_iUnion_fintype_le P_L Bad
    _ ≤ ∑ _b : Fin (2 * M_half + 1), Real.exp (- (L : ℝ) / 32) :=
          Finset.sum_le_sum fun b _ => hBad_le b
    _ = ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Combined 3-grid Stage 1 coarse decoder: median of the 3 decoded bin centers. -/
def locDecodeAll (sigma : ℝ) (M_half : ℕ) {R_max K_grid L : ℕ}
    (ωs : Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid)
    (ys : Fin 3 × Fin L → Bool) : ℝ :=
  medianVec (H := 1) (fun g : Fin 3 =>
    locBinCenter sigma M_half g
      (locDecodeGrid (fun ℓ => ωs (g, ℓ)) (fun ℓ => ys (g, ℓ))))

lemma abs_locDecodeAll_le {lam sigma : ℝ} (hsigma : 0 < sigma) {M_half R_max K_grid L : ℕ}
    (hM : M_half = Nat.ceil (lam / (48 * sigma)) + 1) (hlam : 0 ≤ lam)
    (ωs : Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid)
    (ys : Fin 3 × Fin L → Bool) :
    |locDecodeAll sigma M_half ωs ys| ≤ lam + 152 * sigma := by
  have hcard : (Finset.univ.filter (fun g : Fin 3 =>
      lam + 152 * sigma < |locBinCenter sigma M_half g
        (locDecodeGrid (fun ℓ => ωs (g, ℓ)) (fun ℓ => ys (g, ℓ))) - 0|)).card ≤ 1 := by
    have hemp : Finset.univ.filter (fun g : Fin 3 =>
        lam + 152 * sigma < |locBinCenter sigma M_half g
          (locDecodeGrid (fun ℓ => ωs (g, ℓ)) (fun ℓ => ys (g, ℓ))) - 0|) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro g _
      rw [sub_zero, not_lt]
      exact abs_locBinCenter_le hsigma hM hlam g _
    rw [hemp]; simp
  simpa [locDecodeAll] using abs_medianVec_sub_le_of_bad_le (H := 1) hcard

/-- Full Stage 1 localization guarantee across all 3 grids: `locDecodeAll` lands within `24 σ` of
`μ(D)` except with probability `≤ 2 * (2 * M_half + 1) * exp (- L / 32)`. -/
lemma locStage_fail_prob_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D)
    {M_half R_max K_grid L : ℕ} (hM : M_half = Nat.ceil (lam / (48 * sigma)) + 1)
    (hK : 0 < K_grid) (hL : 0 < L) :
    (Measure.pi fun _ : Fin 3 × Fin L =>
      (unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)).prod D).real
      {z : Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
        24 * sigma < |locDecodeAll sigma M_half
          (fun p => (z p).1)
          (fun p => memBool (locQuerySet sigma M_half p.1 (z p).1) (z p).2) - meanOf D|} ≤
      2 * ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) := by
  haveI := hD.isProb
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)
  let ν := (unifMeasure (StepRand (2 * M_half + 1) R_max K_grid)).prod D
  let P_L := Measure.pi fun _ : Fin L => ν
  let P_3L := Measure.pi fun _ : Fin 3 × Fin L => ν
  have mp_curry := measurePreserving_piCurry (Fin 3) (Fin L) _ ν
  obtain ⟨g₁, g₂, b₁, b₂, hne, hb₁, hb₂⟩ := exists_two_good_locBins hsigma hD.mean_mem hM
  let sliceFail : Fin 3 → Fin (2 * M_half + 1) → Set (Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ) :=
    fun g b => {z | locDecodeGrid (fun ℓ => (z (g, ℓ)).1)
      (fun ℓ => memBool (locQuerySet sigma M_half g (z (g, ℓ)).1) (z (g, ℓ)).2) ≠ b}
  have hslice_prob : ∀ (g : Fin 3) (b : Fin (2 * M_half + 1)),
      Set.Icc (meanOf D - 8 * sigma) (meanOf D + 8 * sigma) ⊆ locBin sigma M_half g b →
      P_3L.real (sliceFail g b) ≤ ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) := by
    intro g b hgb
    have mp_proj : MeasurePreserving
        (fun (z : Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ) (ℓ : Fin L) => z (g, ℓ))
        P_3L P_L :=
      (measurePreserving_eval (fun _ : Fin 3 => P_L) g).comp mp_curry
    let E_L : Set (Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ) :=
      {w | locDecodeGrid (fun ℓ => (w ℓ).1)
        (fun ℓ => memBool (locQuerySet sigma M_half g (w ℓ).1) (w ℓ).2) ≠ b}
    have hE_meas : MeasurableSet E_L := by
      have hm := measurable_of_stepRand_transcript (ι := Fin L) (R_max := R_max) (K_grid := K_grid)
        (q := fun _ ω => locQuerySet sigma M_half g ω)
        (fun _ ω => locQuerySet_measurableSet sigma M_half g ω)
        (fun ωs ys => locDecodeGrid ωs ys)
      exact hm (MeasurableSet.singleton b).compl
    have heq_m : P_3L (sliceFail g b) = P_L E_L :=
      mp_proj.measure_preimage hE_meas.nullMeasurableSet
    have heq_r : P_3L.real (sliceFail g b) = P_L.real E_L := by
      simp only [measureReal_def, heq_m]
    rw [heq_r]
    exact locGrid_fail_prob_le hk hsigma hD hK hL g b hgb
  have hsub :
      {z : Fin 3 × Fin L → StepRand (2 * M_half + 1) R_max K_grid × ℝ |
        24 * sigma < |locDecodeAll sigma M_half
          (fun p => (z p).1)
          (fun p => memBool (locQuerySet sigma M_half p.1 (z p).1) (z p).2) - meanOf D|} ⊆
        sliceFail g₁ b₁ ∪ sliceFail g₂ b₂ := by
    intro z hz
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨h1, h2⟩
    simp only [sliceFail, Set.mem_setOf_eq, not_not] at h1 h2
    simp only [Set.mem_setOf_eq] at hz
    let v : Fin 3 → ℝ := fun g =>
      locBinCenter sigma M_half g
        (locDecodeGrid (fun ℓ => (z (g, ℓ)).1)
          (fun ℓ => memBool (locQuerySet sigma M_half g (z (g, ℓ)).1) (z (g, ℓ)).2))
    have hv1 : |v g₁ - meanOf D| ≤ 24 * sigma := by
      dsimp [v]; rw [h1]; exact abs_locBinCenter_sub_le hsigma hb₁
    have hv2 : |v g₂ - meanOf D| ≤ 24 * sigma := by
      dsimp [v]; rw [h2]; exact abs_locBinCenter_sub_le hsigma hb₂
    have hbad_le : (Finset.univ.filter (fun g : Fin 3 => 24 * sigma < |v g - meanOf D|)).card ≤ 1 := by
      have hsub_compl : Finset.univ.filter (fun g : Fin 3 => 24 * sigma < |v g - meanOf D|) ⊆
          Finset.univ \ {g₁, g₂} := by
        intro g hg
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨Finset.mem_univ g, ?_⟩
        rintro (rfl | rfl) <;> linarith
      have hcard_sdiff : (Finset.univ \ ({g₁, g₂} : Finset (Fin 3))).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hne]
      exact (Finset.card_le_card hsub_compl).trans_eq hcard_sdiff
    have hmed := abs_medianVec_sub_le_of_bad_le (H := 1) hbad_le
    change 24 * sigma < |medianVec (H := 1) v - meanOf D| at hz
    linarith
  calc
    P_3L.real _ ≤ P_3L.real (sliceFail g₁ b₁ ∪ sliceFail g₂ b₂) :=
      measureReal_mono hsub (measure_ne_top P_3L _)
    _ ≤ P_3L.real (sliceFail g₁ b₁) + P_3L.real (sliceFail g₂ b₂) :=
      measureReal_union_le P_3L _ _
    _ ≤ ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) +
          ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) :=
      add_le_add (hslice_prob g₁ b₁ hb₁) (hslice_prob g₂ b₂ hb₂)
    _ = 2 * ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) := by ring

/-! ## 9. Stage 2: Universal Non-Adaptive Hashed-Cell Dyadic Refinement -/

/-- Dyadic scale `R_j = 96 σ · 2^j` for `j : ℕ`. -/
def R_scale (sigma : ℝ) (j : ℕ) : ℝ := 96 * sigma * (2 : ℝ) ^ j

lemma R_scale_pos {sigma : ℝ} (hsigma : 0 < sigma) (j : ℕ) : 0 < R_scale sigma j := by
  unfold R_scale; positivity

lemma R_scale_zero (sigma : ℝ) : R_scale sigma 0 = 96 * sigma := by
  unfold R_scale; ring

lemma R_scale_succ (sigma : ℝ) (j : ℕ) : R_scale sigma (j + 1) = 2 * R_scale sigma j := by
  unfold R_scale; ring

lemma R_scale_ge_zero {sigma : ℝ} (hsigma : 0 < sigma) (j : ℕ) :
    96 * sigma ≤ R_scale sigma j := by
  unfold R_scale
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
  nlinarith

lemma R_scale_mono {sigma : ℝ} (hsigma : 0 < sigma) {i j : ℕ} (hij : i ≤ j) :
    R_scale sigma i ≤ R_scale sigma j := by
  unfold R_scale
  have hpow : (2 : ℝ) ^ i ≤ (2 : ℝ) ^ j :=
    pow_le_pow_right₀ (by norm_num) hij
  nlinarith

/-- Closest grid multiple index `⌊c₀ / R_j + 1/2⌋` at scale `j`. -/
def gIdx (sigma c₀ : ℝ) (j : ℕ) : ℤ := ⌊c₀ / R_scale sigma j + 1 / 2⌋

/-- Grid center `g_j = gIdx(j) · R_j` closest to `c₀` at scale `j`. -/
def gCenter (sigma c₀ : ℝ) (j : ℕ) : ℝ := (gIdx sigma c₀ j : ℝ) * R_scale sigma j

/-- Truncation box `I_j = [g_j - 2 R_j, g_j + 2 R_j]` at scale `j`. -/
def cellBox (sigma c₀ : ℝ) (j : ℕ) : Set ℝ :=
  Set.Icc (gCenter sigma c₀ j - 2 * R_scale sigma j) (gCenter sigma c₀ j + 2 * R_scale sigma j)

lemma cellBox_measurableSet (sigma c₀ : ℝ) (j : ℕ) : MeasurableSet (cellBox sigma c₀ j) :=
  measurableSet_Icc

lemma abs_gCenter_sub_le {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) :
    |gCenter sigma c₀ j - c₀| ≤ R_scale sigma j / 2 := by
  have hR := R_scale_pos hsigma j
  have hlo : (gIdx sigma c₀ j : ℝ) ≤ c₀ / R_scale sigma j + 1 / 2 := Int.floor_le _
  have hhi : c₀ / R_scale sigma j + 1 / 2 < (gIdx sigma c₀ j : ℝ) + 1 := Int.lt_floor_add_one _
  have hm1 := mul_le_mul_of_nonneg_right hlo hR.le
  have hm2 := mul_lt_mul_of_pos_right hhi hR
  have heq1 : (c₀ / R_scale sigma j + 1 / 2) * R_scale sigma j = c₀ + R_scale sigma j / 2 := by
    field_simp [hR.ne']
  rw [heq1] at hm1 hm2
  unfold gCenter
  rw [abs_le]
  exact ⟨by nlinarith, by nlinarith⟩

lemma abs_mean_sub_gCenter_le {sigma μ c₀ : ℝ} (hsigma : 0 < sigma)
    (hc₀ : |c₀ - μ| ≤ 24 * sigma) (j : ℕ) :
    |μ - gCenter sigma c₀ j| ≤ 3 * R_scale sigma j / 4 := by
  have hR0 := R_scale_ge_zero hsigma j
  have hg := abs_gCenter_sub_le hsigma c₀ j
  have htri : |μ - gCenter sigma c₀ j| ≤ |c₀ - μ| + |gCenter sigma c₀ j - c₀| := by
    rw [abs_sub_comm μ (gCenter sigma c₀ j)]
    exact (abs_sub_le (gCenter sigma c₀ j) c₀ μ).trans_eq (add_comm _ _)
  linarith

lemma abs_gCenter_shift_weight_le {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) :
    |gCenter sigma c₀ (j + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j| ≤
      8 * R_scale sigma j := by
  have hg1 := abs_gCenter_sub_le hsigma c₀ (j + 1)
  have hg0 := abs_gCenter_sub_le hsigma c₀ 0
  have hR_le : R_scale sigma 0 ≤ R_scale sigma j := R_scale_mono hsigma (Nat.zero_le j)
  have hR_succ := R_scale_succ sigma j
  have hRj := R_scale_pos hsigma j
  have htri : |gCenter sigma c₀ (j + 1) - gCenter sigma c₀ 0| ≤
      |gCenter sigma c₀ (j + 1) - c₀| + |gCenter sigma c₀ 0 - c₀| := by
    have := abs_sub_le (gCenter sigma c₀ (j + 1)) c₀ (gCenter sigma c₀ 0)
    rwa [abs_sub_comm c₀ (gCenter sigma c₀ 0)] at this
  have htri2 : |gCenter sigma c₀ (j + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j| ≤
      |gCenter sigma c₀ (j + 1) - gCenter sigma c₀ 0| + |4 * R_scale sigma j| :=
    abs_sub _ _
  rw [abs_of_pos (mul_pos (by norm_num) hRj)] at htri2
  linarith

/-- Adjacent dyadic grid centers differ by `-R_j`, `0`, or `+R_j`. -/
lemma gIdx_step_diff {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) :
    -1 ≤ gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) ∧
      gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) ≤ 1 := by
  let d : ℤ := gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1)
  have hR := R_scale_pos hsigma j
  have hd_real : (d : ℝ) * R_scale sigma j = gCenter sigma c₀ j - gCenter sigma c₀ (j + 1) := by
    dsimp [d, gCenter]
    rw [R_scale_succ]
    push_cast
    ring
  have hg0 := abs_gCenter_sub_le hsigma c₀ j
  have hg1 := abs_gCenter_sub_le hsigma c₀ (j + 1)
  rw [R_scale_succ] at hg1
  have habs_diff : |gCenter sigma c₀ j - gCenter sigma c₀ (j + 1)| ≤ 3 * R_scale sigma j / 2 := by
    have htri := abs_sub_le (gCenter sigma c₀ j) c₀ (gCenter sigma c₀ (j + 1))
    rw [abs_sub_comm c₀ (gCenter sigma c₀ (j + 1))] at htri
    linarith
  rw [← hd_real, abs_mul, abs_of_pos hR] at habs_diff
  have hd_abs : |(d : ℝ)| < 2 := by nlinarith
  have hd_bounds := abs_lt.mp hd_abs
  have hlo : (-2 : ℤ) < d := by exact_mod_cast hd_bounds.1
  have hhi : d < (2 : ℤ) := by exact_mod_cast hd_bounds.2
  exact ⟨by omega, by omega⟩

lemma cellBox_subset_succ {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) :
    cellBox sigma c₀ j ⊆ cellBox sigma c₀ (j + 1) := by
  intro x hx
  simp only [cellBox, Set.mem_Icc] at hx ⊢
  have hg0 := abs_gCenter_sub_le hsigma c₀ j
  have hg1 := abs_gCenter_sub_le hsigma c₀ (j + 1)
  rw [R_scale_succ] at hg1 ⊢
  have h1 := abs_le.mp hg0
  have h2 := abs_le.mp hg1
  have hR := R_scale_pos hsigma j
  exact ⟨by linarith, by linarith⟩

/-- Exact telescoping of `(x - g₀)` across nested boxes `I₀ ⊆ I₁ ⊆ ⋯ ⊆ I_J`. -/
lemma telescoping_cellBox_indicator {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (J : ℕ) (x : ℝ) :
    Set.indicator (cellBox sigma c₀ 0) (fun y => y - gCenter sigma c₀ 0) x +
      (∑ j : Fin J, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
        (fun y => y - gCenter sigma c₀ 0) x) =
      Set.indicator (cellBox sigma c₀ J) (fun y => y - gCenter sigma c₀ 0) x := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← add_assoc, ih]
    have hsub := cellBox_subset_succ hsigma c₀ J
    by_cases hxJ : x ∈ cellBox sigma c₀ J
    · have hxJ1 : x ∈ cellBox sigma c₀ (J + 1) := hsub hxJ
      simp [hxJ, hxJ1]
    · by_cases hxJ1 : x ∈ cellBox sigma c₀ (J + 1)
      · simp [hxJ, hxJ1]
      · simp [hxJ, hxJ1]

/-- Truncation bias bound for `g₀ + ∫_{cellBox J} (x - g₀) dD` relative to `meanOf D`. -/
lemma abs_cellBox_trunc_bias_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D)
    {c₀ : ℝ} (hc₀ : |c₀ - meanOf D| ≤ 24 * sigma) (J : ℕ) :
    |(gCenter sigma c₀ 0 +
        ∫ x, Set.indicator (cellBox sigma c₀ J) (fun x => x - gCenter sigma c₀ 0) x ∂D) -
      meanOf D| ≤ 2 * sigma ^ k / (R_scale sigma J) ^ (k - 1) := by
  haveI := hD.isProb
  let g₀ := gCenter sigma c₀ 0
  let B := R_scale sigma J
  have hB : 0 < B := R_scale_pos hsigma J
  let S := cellBox sigma c₀ J
  have hS : MeasurableSet S := cellBox_measurableSet sigma c₀ J
  have hint_sub : Integrable (fun x : ℝ => x - g₀) D :=
    (hD.integrable_id hk).sub (integrable_const g₀)
  have hint_S : Integrable (Set.indicator S (fun x : ℝ => x - g₀)) D := hint_sub.indicator hS
  have hint_Sc : Integrable (Set.indicator Sᶜ (fun x : ℝ => x - g₀)) D :=
    hint_sub.indicator hS.compl
  have hmean : meanOf D = g₀ + ∫ x, (x - g₀) ∂D := by
    unfold meanOf
    rw [integral_sub (hD.integrable_id hk) (integrable_const g₀), integral_const]
    simp
  have hsplit : (∫ x, (x - g₀) ∂D) =
      (∫ x, Set.indicator S (fun x => x - g₀) x ∂D) +
      (∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D) := by
    rw [← integral_add hint_S hint_Sc]
    refine integral_congr_ae (ae_of_all D fun x => ?_)
    by_cases hx : x ∈ S <;> simp [hx]
  have hdiff : (g₀ + ∫ x, Set.indicator S (fun x => x - g₀) x ∂D) - meanOf D =
      - ∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D := by linarith
  rw [hdiff, abs_neg]
  have hpoint : ∀ x ∉ S, |x - g₀| ≤ (2 / B ^ (k - 1)) * |x - meanOf D| ^ k := by
    intro x hx
    have hgtJ : 2 * B < |x - gCenter sigma c₀ J| := by
      simp only [S, cellBox, Set.mem_Icc, not_and_or] at hx
      rcases hx with h1 | h2
      · push_neg at h1; rw [abs_of_neg (by linarith)]; linarith
      · push_neg at h2; rw [abs_of_pos (by linarith)]; linarith
    have hmJ := abs_mean_sub_gCenter_le hsigma hc₀ J
    have hm0 := abs_mean_sub_gCenter_le hsigma hc₀ 0
    have hR0J : R_scale sigma 0 ≤ B := R_scale_mono hsigma (Nat.zero_le J)
    have htriJ : |x - gCenter sigma c₀ J| ≤ |x - meanOf D| + |meanOf D - gCenter sigma c₀ J| :=
      abs_sub_le x (meanOf D) (gCenter sigma c₀ J)
    have hxm : B < |x - meanOf D| := by linarith
    have hxm_pos : 0 < |x - meanOf D| := by linarith
    have htri0 : |x - g₀| ≤ |x - meanOf D| + |meanOf D - g₀| :=
      abs_sub_le x (meanOf D) g₀
    have hle2 : |x - g₀| ≤ 2 * |x - meanOf D| := by linarith
    have hk1 : 0 < k - 1 := by linarith
    have hpow : B ^ (k - 1) ≤ |x - meanOf D| ^ (k - 1) := rpow_le_rpow hB.le hxm.le hk1.le
    have hBK : 0 < B ^ (k - 1) := rpow_pos_of_pos hB (k - 1)
    rw [div_mul_eq_mul_div, le_div_iff₀ hBK]
    calc
      |x - g₀| * B ^ (k - 1) ≤ (2 * |x - meanOf D|) * |x - meanOf D| ^ (k - 1) :=
        mul_le_mul hle2 hpow hBK.le (by positivity)
      _ = 2 * (|x - meanOf D| ^ (1 : ℝ) * |x - meanOf D| ^ (k - 1)) := by
        rw [rpow_one, mul_assoc]
      _ = 2 * |x - meanOf D| ^ k := by
        rw [← rpow_add hxm_pos]; ring_nf
  calc
    |∫ x, Set.indicator Sᶜ (fun x => x - g₀) x ∂D|
        ≤ ∫ x, |Set.indicator Sᶜ (fun x => x - g₀) x| ∂D := abs_integral_le_integral_abs
    _ ≤ ∫ x, (2 / B ^ (k - 1)) * |x - meanOf D| ^ k ∂D := by
          refine integral_mono hint_Sc.abs ((hD.integrable_central_rpow hk).const_mul _) fun x => ?_
          by_cases hx : x ∈ S
          · simp [hx]; positivity
          · simp only [Set.mem_compl_iff, hx, not_false_eq_true, Set.indicator_of_mem]
            exact hpoint x hx
    _ = (2 / B ^ (k - 1)) * ∫ x, |x - meanOf D| ^ k ∂D := integral_const_mul _ _
    _ ≤ (2 / B ^ (k - 1)) * sigma ^ k := by
          gcongr
          exact hD.integral_central_rpow_le hk hsigma
    _ = 2 * sigma ^ k / B ^ (k - 1) := by ring

/-- Super-cell period `8 R_j` and shift `s · R_j` (`s ∈ Fin 8`) at scale `j`. -/
def P_grid (sigma : ℝ) (j : ℕ) : ℝ := 8 * R_scale sigma j

def off_grid (sigma : ℝ) (j : ℕ) (s : Fin 8) : ℝ := (s : ℝ) * R_scale sigma j

/-- Active shift `s_j = gIdx(j) % 8 ∈ Fin 8`. -/
def sGrid (sigma c₀ : ℝ) (j : ℕ) : Fin 8 :=
  ⟨(gIdx sigma c₀ j % 8).toNat, by
    have h0 : 0 ≤ gIdx sigma c₀ j % 8 := Int.emod_nonneg _ (by omega)
    have h8 : gIdx sigma c₀ j % 8 < 8 := Int.emod_lt_of_pos _ (by omega)
    omega⟩

/-- Active super-cell index `i_j ∈ Fin (2 * R_max + 1)` representing `r_j = gIdx(j) / 8`. -/
def iGrid (R_max : ℕ) (sigma c₀ : ℝ) (j : ℕ) : Fin (2 * R_max + 1) :=
  let raw : ℤ := gIdx sigma c₀ j / 8 + (R_max : ℤ)
  if h : 0 ≤ raw ∧ raw < (2 * R_max + 1 : ℤ) then
    ⟨raw.toNat, by omega⟩
  else
    ⟨0, by omega⟩

lemma iGrid_sub_eq_ediv {lam sigma c₀ : ℝ} (hsigma : 0 < sigma)
    (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) {R_max : ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4) (j : ℕ) :
    ((iGrid R_max sigma c₀ j : ℤ) - (R_max : ℤ)) = gIdx sigma c₀ j / 8 := by
  have hR_pos := R_scale_pos hsigma j
  have hR_ge := R_scale_ge_zero hsigma j
  have hlam_pos : 0 ≤ lam + 152 * sigma := (abs_nonneg c₀).trans hc₀_bdd
  have hdiv_bdd : |c₀ / R_scale sigma j| ≤ (lam + 152 * sigma) / (96 * sigma) := by
    rw [abs_div, abs_of_pos hR_pos]
    exact div_le_div₀ hlam_pos hc₀_bdd (by positivity) hR_ge
  let C : ℕ := Nat.ceil ((lam + 152 * sigma) / (96 * sigma))
  have hceil : (lam + 152 * sigma) / (96 * sigma) ≤ (C : ℝ) := Nat.le_ceil _
  have hc_abs := abs_le.mp hdiv_bdd
  have hg_hi : (gIdx sigma c₀ j : ℝ) ≤ (C : ℝ) + 1 := by
    unfold gIdx
    have hfl := Int.floor_le (c₀ / R_scale sigma j + 1 / 2)
    linarith only [hfl, hc_abs.2, hceil]
  have hg_lo : -((C : ℝ) + 2) < (gIdx sigma c₀ j : ℝ) := by
    unfold gIdx
    have hfl := Int.lt_floor_add_one (c₀ / R_scale sigma j + 1 / 2)
    linarith only [hfl, hc_abs.1, hceil]
  have hg_hi_z : gIdx sigma c₀ j ≤ (C : ℤ) + 1 := by exact_mod_cast hg_hi
  have hg_lo_z : -((C : ℤ) + 2) < gIdx sigma c₀ j := by exact_mod_cast hg_lo
  have hRmax_z : (R_max : ℤ) = (C : ℤ) + 4 := by rw [hRmax]; omega
  have hraw : 0 ≤ gIdx sigma c₀ j / 8 + (R_max : ℤ) ∧
      gIdx sigma c₀ j / 8 + (R_max : ℤ) < (2 * R_max + 1 : ℤ) := by omega
  unfold iGrid
  simp only [hraw, and_self, ↓reduceDIte]
  omega

lemma grid_superCell_center_eq {lam sigma c₀ : ℝ} (hsigma : 0 < sigma)
    (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) {R_max : ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4) (j : ℕ) :
    off_grid sigma j (sGrid sigma c₀ j) +
      ((iGrid R_max sigma c₀ j : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma j =
        gCenter sigma c₀ j := by
  have hi_z := iGrid_sub_eq_ediv hsigma hc₀_bdd hRmax j
  have hi_r : (((iGrid R_max sigma c₀ j : ℤ) : ℝ) - ((R_max : ℤ) : ℝ)) =
      ((gIdx sigma c₀ j / 8 : ℤ) : ℝ) := by exact_mod_cast hi_z
  change off_grid sigma j (sGrid sigma c₀ j) +
    (((iGrid R_max sigma c₀ j : ℤ) : ℝ) - ((R_max : ℤ) : ℝ)) * P_grid sigma j = _
  rw [hi_r]
  have hs_cast : ((sGrid sigma c₀ j : ℕ) : ℤ) = gIdx sigma c₀ j % 8 := by
    unfold sGrid
    have h0 : 0 ≤ gIdx sigma c₀ j % 8 := Int.emod_nonneg _ (by omega)
    exact Int.toNat_of_nonneg h0
  have hs_real : ((sGrid sigma c₀ j : ℝ)) = ((gIdx sigma c₀ j % 8 : ℤ) : ℝ) := by
    exact_mod_cast hs_cast
  have hediv : 8 * (gIdx sigma c₀ j / 8) + gIdx sigma c₀ j % 8 = gIdx sigma c₀ j := by
    omega
  have hediv_r : 8 * ((gIdx sigma c₀ j / 8 : ℤ) : ℝ) + ((gIdx sigma c₀ j % 8 : ℤ) : ℝ) =
      (gIdx sigma c₀ j : ℝ) := by exact_mod_cast hediv
  unfold off_grid P_grid gCenter
  rw [hs_real]
  calc
    ((gIdx sigma c₀ j % 8 : ℤ) : ℝ) * R_scale sigma j +
        ((gIdx sigma c₀ j / 8 : ℤ) : ℝ) * (8 * R_scale sigma j)
        = (8 * ((gIdx sigma c₀ j / 8 : ℤ) : ℝ) + ((gIdx sigma c₀ j % 8 : ℤ) : ℝ)) *
            R_scale sigma j := by ring
    _ = (gIdx sigma c₀ j : ℝ) * R_scale sigma j := by rw [hediv_r]

lemma cellBox_subset_grid_superCell {lam sigma c₀ : ℝ} (hsigma : 0 < sigma)
    (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) {R_max : ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4) (j : ℕ) :
    cellBox sigma c₀ j ⊆
      superCell (P_grid sigma j) (off_grid sigma j (sGrid sigma c₀ j))
        ((iGrid R_max sigma c₀ j : ℤ) - (R_max : ℤ)) := by
  intro x hx
  have hcenter := grid_superCell_center_eq hsigma hc₀_bdd hRmax j
  have hR := R_scale_pos hsigma j
  simp only [cellBox, superCell, Set.mem_Icc, Set.mem_Ico] at hx ⊢
  rw [Int.cast_sub]
  change off_grid sigma j (sGrid sigma c₀ j) +
      ((iGrid R_max sigma c₀ j : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma j - P_grid sigma j / 2 ≤ x ∧
    x < off_grid sigma j (sGrid sigma c₀ j) +
      ((iGrid R_max sigma c₀ j : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma j + P_grid sigma j / 2
  rw [hcenter]
  unfold P_grid
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- Relative step index `m* ∈ Fin 3` encoding `gIdx(j) - 2 · gIdx(j+1) ∈ {-1, 0, 1}`. -/
def mDiff (sigma c₀ : ℝ) (j : ℕ) : Fin 3 :=
  let raw : ℤ := gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) + 1
  if h : 0 ≤ raw ∧ raw < 3 then ⟨raw.toNat, by omega⟩ else ⟨1, by omega⟩

lemma mDiff_offset_eq {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) :
    (((mDiff sigma c₀ j : ℤ) - 1 : ℝ) * R_scale sigma j) =
      gCenter sigma c₀ j - gCenter sigma c₀ (j + 1) := by
  have hdiff := gIdx_step_diff hsigma c₀ j
  have hraw : 0 ≤ gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) + 1 ∧
      gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) + 1 < 3 := by omega
  have hm_z : ((mDiff sigma c₀ j : ℤ) - 1) = gIdx sigma c₀ j - 2 * gIdx sigma c₀ (j + 1) := by
    unfold mDiff
    simp only [hraw, and_self, ↓reduceDIte]
    omega
  have hm_r : (((mDiff sigma c₀ j : ℤ) - 1 : ℝ)) =
      (gIdx sigma c₀ j : ℝ) - 2 * (gIdx sigma c₀ (j + 1) : ℝ) := by exact_mod_cast hm_z
  rw [hm_r]
  unfold gCenter
  rw [R_scale_succ]
  ring

/-- Local `[0, 1]`-valued query profiles for base (`j = 0`) and shell (`j < J`) estimation. -/
def profBaseDither (sigma : ℝ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0))
    (fun y => (y + 2 * R_scale sigma 0) / (4 * R_scale sigma 0)) z

def profBaseInd (sigma : ℝ) (z : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0)) (fun _ => (1 : ℝ)) z

def shellLocalSet (sigma : ℝ) (j : ℕ) (m : Fin 3) : Set ℝ :=
  let R := R_scale sigma j
  let dm := ((m : ℤ) - 1 : ℝ) * R
  Set.Icc (-4 * R) (4 * R) \ Set.Icc (dm - 2 * R) (dm + 2 * R)

def profShellDither (sigma : ℝ) (j : ℕ) (m : Fin 3) (z : ℝ) : ℝ :=
  Set.indicator (shellLocalSet sigma j m)
    (fun y => (y + 4 * R_scale sigma j) / (8 * R_scale sigma j)) z

def profShellInd (sigma : ℝ) (j : ℕ) (m : Fin 3) (z : ℝ) : ℝ :=
  Set.indicator (shellLocalSet sigma j m) (fun _ => (1 : ℝ)) z

lemma measurable_profBaseDither (sigma : ℝ) : Measurable (profBaseDither sigma) :=
  (((measurable_id.add_const _).div_const _)).indicator measurableSet_Icc

lemma measurable_profBaseInd (sigma : ℝ) : Measurable (profBaseInd sigma) :=
  measurable_const.indicator measurableSet_Icc

lemma shellLocalSet_measurableSet (sigma : ℝ) (j : ℕ) (m : Fin 3) :
    MeasurableSet (shellLocalSet sigma j m) :=
  measurableSet_Icc.diff measurableSet_Icc

lemma measurable_profShellDither (sigma : ℝ) (j : ℕ) (m : Fin 3) :
    Measurable (profShellDither sigma j m) :=
  (((measurable_id.add_const _).div_const _)).indicator (shellLocalSet_measurableSet sigma j m)

lemma measurable_profShellInd (sigma : ℝ) (j : ℕ) (m : Fin 3) :
    Measurable (profShellInd sigma j m) :=
  measurable_const.indicator (shellLocalSet_measurableSet sigma j m)

lemma profBaseDither_mem {sigma : ℝ} (hsigma : 0 < sigma) (z : ℝ) :
    profBaseDither sigma z ∈ Set.Icc (0 : ℝ) 1 := by
  have hR := R_scale_pos hsigma 0
  unfold profBaseDither
  by_cases hz : z ∈ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0)
  · rw [Set.indicator_of_mem hz]
    exact ⟨div_nonneg (by linarith [hz.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [hz.2])⟩
  · rw [Set.indicator_of_notMem hz]
    exact ⟨le_rfl, zero_le_one⟩

lemma profBaseInd_mem (sigma : ℝ) (z : ℝ) :
    profBaseInd sigma z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold profBaseInd
  by_cases hz : z ∈ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0)
  · rw [Set.indicator_of_mem hz]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩

lemma profShellDither_mem {sigma : ℝ} (hsigma : 0 < sigma) (j : ℕ) (m : Fin 3) (z : ℝ) :
    profShellDither sigma j m z ∈ Set.Icc (0 : ℝ) 1 := by
  have hR := R_scale_pos hsigma j
  unfold profShellDither
  by_cases hz : z ∈ shellLocalSet sigma j m
  · rw [Set.indicator_of_mem hz]
    exact ⟨div_nonneg (by linarith [hz.1.1]) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith [hz.1.2])⟩
  · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩

lemma profShellInd_mem (sigma : ℝ) (j : ℕ) (m : Fin 3) (z : ℝ) :
    profShellInd sigma j m z ∈ Set.Icc (0 : ℝ) 1 := by
  unfold profShellInd
  by_cases hz : z ∈ shellLocalSet sigma j m
  · rw [Set.indicator_of_mem hz]; exact ⟨zero_le_one, le_rfl⟩
  · rw [Set.indicator_of_notMem hz]; exact ⟨le_rfl, zero_le_one⟩

lemma base_profiles_combo {sigma : ℝ} (hsigma : 0 < sigma) (c₀ x : ℝ) :
    (4 * R_scale sigma 0) * profBaseDither sigma (x - gCenter sigma c₀ 0) +
      (-2 * R_scale sigma 0) * profBaseInd sigma (x - gCenter sigma c₀ 0) =
      Set.indicator (cellBox sigma c₀ 0) (fun y => y - gCenter sigma c₀ 0) x := by
  have hR := R_scale_pos hsigma 0
  have hmem : (x - gCenter sigma c₀ 0 ∈ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0)) ↔
      x ∈ cellBox sigma c₀ 0 := by
    simp only [cellBox, Set.mem_Icc]
    constructor <;> intro h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩
  unfold profBaseDither profBaseInd
  by_cases hx : x ∈ cellBox sigma c₀ 0
  · have hx' := hmem.mpr hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    field_simp [hR.ne']
    ring
  · have hx' : x - gCenter sigma c₀ 0 ∉ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0) :=
      fun h => hx (hmem.mp h)
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    ring

lemma shellLocalSet_iff_cellBox_diff {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) (x : ℝ) :
    (x - gCenter sigma c₀ (j + 1) ∈ shellLocalSet sigma j (mDiff sigma c₀ j)) ↔
      x ∈ cellBox sigma c₀ (j + 1) \ cellBox sigma c₀ j := by
  have hdm := mDiff_offset_eq hsigma c₀ j
  have hR_succ := R_scale_succ sigma j
  simp only [shellLocalSet, cellBox, Set.mem_diff, Set.mem_Icc]
  rw [hdm, hR_succ]
  constructor
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨by linarith, by linarith⟩, fun ⟨h3, h4⟩ => hnot ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, hnot⟩
    refine ⟨⟨by linarith, by linarith⟩, fun ⟨h3, h4⟩ => hnot ⟨by linarith, by linarith⟩⟩

lemma shell_profiles_combo {sigma : ℝ} (hsigma : 0 < sigma) (c₀ : ℝ) (j : ℕ) (x : ℝ) :
    (8 * R_scale sigma j) * profShellDither sigma j (mDiff sigma c₀ j)
        (x - gCenter sigma c₀ (j + 1)) +
      (gCenter sigma c₀ (j + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j) *
        profShellInd sigma j (mDiff sigma c₀ j) (x - gCenter sigma c₀ (j + 1)) =
      Set.indicator (cellBox sigma c₀ (j + 1) \ cellBox sigma c₀ j)
        (fun y => y - gCenter sigma c₀ 0) x := by
  have hR := R_scale_pos hsigma j
  have hiff := shellLocalSet_iff_cellBox_diff hsigma c₀ j x
  unfold profShellDither profShellInd
  by_cases hx : x ∈ cellBox sigma c₀ (j + 1) \ cellBox sigma c₀ j
  · have hx' := hiff.mpr hx
    rw [Set.indicator_of_mem hx', Set.indicator_of_mem hx', Set.indicator_of_mem hx]
    field_simp [hR.ne']
    ring
  · have hx' : x - gCenter sigma c₀ (j + 1) ∉ shellLocalSet sigma j (mDiff sigma c₀ j) :=
      fun h => hx (hiff.mp h)
    rw [Set.indicator_of_notMem hx', Set.indicator_of_notMem hx', Set.indicator_of_notMem hx]
    ring

/-- Support tail lemma: across EVERY super-cell `i ∈ Fin (2 * R_max + 1)` (both `i = i_star` and
`i ≠ i_star`), any `x` where `shellLocalSet` is active satisfies `R_scale sigma j < |x - μ|`. -/
lemma shellLocalSet_support_tail {lam sigma μ c₀ : ℝ} (hsigma : 0 < sigma)
    (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) (hc₀ : |c₀ - μ| ≤ 24 * sigma)
    {R_max : ℕ} (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (j : ℕ) (i : Fin (2 * R_max + 1)) (x : ℝ)
    (hz : x - (off_grid sigma (j + 1) (sGrid sigma c₀ (j + 1)) +
        ((i : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j + 1)) ∈
      shellLocalSet sigma j (mDiff sigma c₀ j)) :
    R_scale sigma j < |x - μ| := by
  let i_star := iGrid R_max sigma c₀ (j + 1)
  have hcenter := grid_superCell_center_eq hsigma hc₀_bdd hRmax (j + 1)
  have hR := R_scale_pos hsigma j
  by_cases hi : i = i_star
  · rw [hi] at hz
    change x - (off_grid sigma (j + 1) (sGrid sigma c₀ (j + 1)) +
      ((i_star : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j + 1)) ∈ _ at hz
    rw [hcenter] at hz
    have hx_diff := (shellLocalSet_iff_cellBox_diff hsigma c₀ j x).mp hz
    have hx_not : x ∉ cellBox sigma c₀ j := hx_diff.2
    have hgt : 2 * R_scale sigma j < |x - gCenter sigma c₀ j| := by
      simp only [cellBox, Set.mem_Icc, not_and_or] at hx_not
      rcases hx_not with h1 | h2
      · push_neg at h1; rw [abs_of_neg (by linarith)]; linarith
      · push_neg at h2; rw [abs_of_pos (by linarith)]; linarith
    have hm := abs_mean_sub_gCenter_le hsigma hc₀ j
    have htri := abs_sub_le x μ (gCenter sigma c₀ j)
    linarith
  · let ci := off_grid sigma (j + 1) (sGrid sigma c₀ (j + 1)) +
      ((i : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j + 1)
    have hci_diff : ci - gCenter sigma c₀ (j + 1) =
        (((i : ℤ) - (i_star : ℤ) : ℤ) : ℝ) * P_grid sigma (j + 1) := by
      dsimp [ci]
      rw [← hcenter]
      push_cast
      ring
    have hne_z : (i : ℤ) - (i_star : ℤ) ≠ 0 := by
      intro h0
      apply hi
      ext
      omega
    have habs_z : (1 : ℝ) ≤ |(((i : ℤ) - (i_star : ℤ) : ℤ) : ℝ)| := by
      have : (1 : ℤ) ≤ |(i : ℤ) - (i_star : ℤ)| := Int.one_le_abs hne_z
      exact_mod_cast this
    have hP_eq : P_grid sigma (j + 1) = 16 * R_scale sigma j := by
      unfold P_grid; rw [R_scale_succ]; ring
    have hci_ge : 16 * R_scale sigma j ≤ |ci - gCenter sigma c₀ (j + 1)| := by
      rw [hci_diff, abs_mul, hP_eq, abs_of_pos (mul_pos (by norm_num) hR)]
      nlinarith
    have hzx : |x - ci| ≤ 4 * R_scale sigma j :=
      abs_le.mpr ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
    have hm1 := abs_mean_sub_gCenter_le hsigma hc₀ (j + 1)
    rw [R_scale_succ] at hm1
    have htri1 := abs_sub_le ci x (gCenter sigma c₀ (j + 1))
    rw [abs_sub_comm ci x] at htri1
    have htri2 := abs_sub_le x μ (gCenter sigma c₀ (j + 1))
    linarith

/-- Semantic sample index for a single Median-of-Means refinement group. -/
abbrev GrpIdx (J m_base : ℕ) (m_shell : Fin J → ℕ) : Type :=
  (Fin 8 × Bool × Fin m_base) ⊕ (Σ j : Fin J, (Fin 8 × Fin 3) × Bool × Fin (m_shell j))

/-- Universal non-adaptive 1-bit query set for coordinate `idx : GrpIdx J m_base m_shell`
(completely independent of the Stage 1 coarse center `c₀`). -/
def grpQuerySet {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ} (sigma : ℝ)
    (idx : GrpIdx J m_base m_shell) (ω : StepRand numBins R_max K_grid) : Set ℝ :=
  match idx with
  | Sum.inl (s, b, _) =>
      hashedCellQuery (P_grid sigma 0) (off_grid sigma 0 s)
        (if b then profBaseInd sigma else profBaseDither sigma) ω
  | Sum.inr ⟨j, ((s, m), b, _)⟩ =>
      hashedCellQuery (P_grid sigma (j.1 + 1)) (off_grid sigma (j.1 + 1) s)
        (if b then profShellInd sigma j.1 m else profShellDither sigma j.1 m) ω

lemma grpQuerySet_measurableSet {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (sigma : ℝ) (idx : GrpIdx J m_base m_shell) (ω : StepRand numBins R_max K_grid) :
    MeasurableSet (grpQuerySet sigma idx ω) := by
  rcases idx with ⟨s, b, _⟩ | ⟨j, ⟨⟨s, m⟩, b, _⟩⟩
  · unfold grpQuerySet
    refine hashedCellQuery_measurableSet _ _ ?_ ω
    cases b
    · exact measurable_profBaseDither sigma
    · exact measurable_profBaseInd sigma
  · unfold grpQuerySet
    refine hashedCellQuery_measurableSet _ _ ?_ ω
    cases b
    · exact measurable_profShellDither sigma j.1 m
    · exact measurable_profShellInd sigma j.1 m

/-- Weighted single-coordinate contribution inside `grpDecode` for coarse center `c₀`. -/
def grpCoord {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (sigma c₀ : ℝ) (idx : GrpIdx J m_base m_shell)
    (ω : StepRand numBins R_max K_grid) (y : Bool) : ℝ :=
  match idx with
  | Sum.inl (s, b, _) =>
      if s = sGrid sigma c₀ 0 then
        let w := if b then (-2 * R_scale sigma 0) else (4 * R_scale sigma 0)
        (w / (m_base : ℝ)) * decodeHashedBit (iGrid R_max sigma c₀ 0) ω y
      else 0
  | Sum.inr ⟨j, (sm, b, _)⟩ =>
      if sm = (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1) then
        let w := if b then
            (gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1)
          else
            (8 * R_scale sigma j.1)
        (w / (m_shell j : ℝ)) * decodeHashedBit (iGrid R_max sigma c₀ (j.1 + 1)) ω y
      else 0

/-- Single-coordinate random variable on `StepRand × ℝ`. -/
noncomputable def grpCoordRV {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (sigma c₀ : ℝ) (idx : GrpIdx J m_base m_shell)
    (p : StepRand numBins R_max K_grid × ℝ) : ℝ :=
  grpCoord sigma c₀ idx p.1 (memBool (grpQuerySet sigma idx p.1) p.2)

/-- Single-group Stage 2 mean estimator `grpDecode`. -/
def grpDecode {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (sigma c₀ : ℝ) (ωs : GrpIdx J m_base m_shell → StepRand numBins R_max K_grid)
    (ys : GrpIdx J m_base m_shell → Bool) : ℝ :=
  gCenter sigma c₀ 0 + ∑ idx : GrpIdx J m_base m_shell, grpCoord sigma c₀ idx (ωs idx) (ys idx)

lemma measurable_grpCoordRV {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (sigma c₀ : ℝ) (idx : GrpIdx J m_base m_shell) :
    Measurable (grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
      (m_base := m_base) (m_shell := m_shell) sigma c₀ idx) := by
  intro s hs
  have : grpCoordRV sigma c₀ idx ⁻¹' s = ⋃ ω : StepRand numBins R_max K_grid,
      ({ω} : Set (StepRand numBins R_max K_grid)) ×ˢ
        ((fun x => grpCoordRV sigma c₀ idx (ω, x)) ⁻¹' s) := by
    ext ⟨ω, x⟩; simp
  rw [this]
  refine MeasurableSet.iUnion fun ω => (MeasurableSet.singleton ω).prod ?_
  have hm_y : Measurable (fun x : ℝ => memBool (grpQuerySet sigma idx ω) x) :=
    measurable_memBool (grpQuerySet_measurableSet sigma idx ω)
  exact ((Measurable.of_discrete (f := fun y : Bool => grpCoord sigma c₀ idx ω y)).comp hm_y) hs

lemma abs_grpCoordRV_le {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    {sigma : ℝ} (hsigma : 0 < sigma) (hm_base_pos : 0 < m_base)
    (hm_shell_pos : ∀ j : Fin J, 0 < m_shell j)
    (c₀ : ℝ) (idx : GrpIdx J m_base m_shell) (p : StepRand numBins R_max K_grid × ℝ) :
    |grpCoordRV sigma c₀ idx p| ≤ 16 * R_scale sigma J + 1 := by
  have hRJ := R_scale_pos hsigma J
  have hdec_bdd : ∀ i_s, |decodeHashedBit i_s p.1 (memBool (grpQuerySet sigma idx p.1) p.2)| ≤ 2 := by
    intro i_s
    unfold decodeHashedBit
    split_ifs
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_boolSign, mul_one]
    · norm_num
  rcases idx with ⟨s, b, r⟩ | ⟨j, ⟨sm, b, r⟩⟩
  · dsimp only [grpCoordRV, grpCoord]
    by_cases hs : s = sGrid sigma c₀ 0
    · rw [if_pos hs, abs_mul]
      have hm1 : (1 : ℝ) ≤ (m_base : ℝ) := by exact_mod_cast hm_base_pos
      have hm_pos : (0 : ℝ) < (m_base : ℝ) := by exact_mod_cast hm_base_pos
      have hR0J : R_scale sigma 0 ≤ R_scale sigma J := R_scale_mono hsigma (Nat.zero_le J)
      have hR0 := R_scale_pos hsigma 0
      have hw : |(if b then -2 * R_scale sigma 0 else 4 * R_scale sigma 0) / (m_base : ℝ)| ≤
          4 * R_scale sigma J := by
        rw [abs_div, abs_of_pos hm_pos]
        refine (div_le_self (abs_nonneg _) hm1).trans ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte,
            abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hR0)]
          linarith
        · simp only [↓reduceIte]
          rw [show -2 * R_scale sigma 0 = -(2 * R_scale sigma 0) by ring, abs_neg,
            abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 2) hR0)]
          linarith
      calc
        _ ≤ (4 * R_scale sigma J) * 2 :=
            mul_le_mul hw (hdec_bdd _) (abs_nonneg _) (by positivity)
        _ ≤ 16 * R_scale sigma J + 1 := by linarith
    · rw [if_neg hs, abs_zero]; positivity
  · dsimp only [grpCoordRV, grpCoord]
    by_cases hsm : sm = (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1)
    · rw [if_pos hsm, abs_mul]
      have hm1 : (1 : ℝ) ≤ (m_shell j : ℝ) := by exact_mod_cast hm_shell_pos j
      have hm_pos : (0 : ℝ) < (m_shell j : ℝ) := by exact_mod_cast hm_shell_pos j
      have hRjJ : R_scale sigma j.1 ≤ R_scale sigma J := R_scale_mono hsigma j.2.le
      have hRj := R_scale_pos hsigma j.1
      have hw : |(if b then gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1
          else 8 * R_scale sigma j.1) / (m_shell j : ℝ)| ≤ 8 * R_scale sigma J := by
        rw [abs_div, abs_of_pos hm_pos]
        refine (div_le_self (abs_nonneg _) hm1).trans ?_
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte,
            abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hRj)]
          linarith
        · simp only [↓reduceIte]
          exact (abs_gCenter_shift_weight_le hsigma c₀ j.1).trans (by linarith)
      calc
        _ ≤ (8 * R_scale sigma J) * 2 :=
            mul_le_mul hw (hdec_bdd _) (abs_nonneg _) (by positivity)
        _ ≤ 16 * R_scale sigma J + 1 := by linarith
    · rw [if_neg hsm, abs_zero]; positivity

/-- Base-scale expectation discretization bound inside `grpDecode`. -/
lemma grpCoordRV_base_exp_diff {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    {lam sigma c₀ : ℝ} {D : Measure ℝ} [IsProbabilityMeasure D]
    (hsigma : 0 < sigma) (hc₀_bdd : |c₀| ≤ lam + 152 * sigma)
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (hK : 0 < K_grid) (hm_base_pos : 0 < m_base) :
    |(∑ a : Fin 8 × Bool × Fin m_base,
        ∫ p, grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
          (m_base := m_base) (m_shell := m_shell) sigma c₀ (.inl a) p
          ∂(unifMeasure (StepRand numBins R_max K_grid)).prod D) -
      ∫ x, Set.indicator (cellBox sigma c₀ 0) (fun y => y - gCenter sigma c₀ 0) x ∂D| ≤
      6 * R_scale sigma 0 / (K_grid : ℝ) := by
  let ν := (unifMeasure (StepRand numBins R_max K_grid)).prod D
  have hsum_a : (∑ a : Fin 8 × Bool × Fin m_base,
      ∫ p, grpCoordRV (m_shell := m_shell) sigma c₀ (.inl a) p ∂ν) =
      ∑ b : Bool, (if b then -2 * R_scale sigma 0 else 4 * R_scale sigma 0) *
        ∫ p, decodeHashedBit (iGrid R_max sigma c₀ 0) p.1
          (memBool (hashedCellQuery (P_grid sigma 0) (off_grid sigma 0 (sGrid sigma c₀ 0))
            (if b then profBaseInd sigma else profBaseDither sigma) p.1) p.2) ∂ν := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (sGrid sigma c₀ 0)]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hconst : ∀ r : Fin m_base,
          (∫ p, grpCoordRV (m_shell := m_shell) sigma c₀ (.inl (sGrid sigma c₀ 0, b, r)) p ∂ν) =
          ((if b then -2 * R_scale sigma 0 else 4 * R_scale sigma 0) / (m_base : ℝ)) *
            ∫ p, decodeHashedBit (iGrid R_max sigma c₀ 0) p.1
              (memBool (hashedCellQuery (P_grid sigma 0) (off_grid sigma 0 (sGrid sigma c₀ 0))
                (if b then profBaseInd sigma else profBaseDither sigma) p.1) p.2) ∂ν := by
        intro r
        dsimp only [grpCoordRV, grpCoord, grpQuerySet]
        simp only [↓reduceIte]
        exact integral_const_mul _ _
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m_base : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm_base_pos.ne'
      field_simp [hm_ne]
    · intro s hs
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      dsimp only [grpCoordRV, grpCoord]
      simp only [hs, ↓reduceIte, integral_zero]
  rw [hsum_a, Fintype.sum_bool]
  have hP0 : 0 < P_grid sigma 0 := by unfold P_grid; have := R_scale_pos hsigma 0; positivity
  have hcenter0 := grid_superCell_center_eq hsigma hc₀_bdd hRmax 0
  have hsub0 := cellBox_subset_grid_superCell hsigma hc₀_bdd hRmax 0
  let S0 := superCell (P_grid sigma 0) (off_grid sigma 0 (sGrid sigma c₀ 0))
    ((iGrid R_max sigma c₀ 0 : ℤ) - (R_max : ℤ))
  have hb_true := abs_integral_hashedCellQuery_sub_le (numBins := numBins) hK hP0
    (off_grid sigma 0 (sGrid sigma c₀ 0)) (measurable_profBaseInd sigma)
    (profBaseInd_mem sigma) (iGrid R_max sigma c₀ 0) (D := D)
  have hb_false := abs_integral_hashedCellQuery_sub_le (numBins := numBins) hK hP0
    (off_grid sigma 0 (sGrid sigma c₀ 0)) (measurable_profBaseDither sigma)
    (profBaseDither_mem hsigma) (iGrid R_max sigma c₀ 0) (D := D)
  have hind_true_eq : Set.indicator S0
      (fun x => profBaseInd sigma (x - (off_grid sigma 0 (sGrid sigma c₀ 0) +
        ((iGrid R_max sigma c₀ 0 : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma 0))) =
      (fun x => profBaseInd sigma (x - gCenter sigma c₀ 0)) := by
    ext x; rw [hcenter0]
    by_cases hxS : x ∈ S0
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      have hx_not_box : x ∉ cellBox sigma c₀ 0 := fun hb => hxS (hsub0 hb)
      have hz_not : x - gCenter sigma c₀ 0 ∉ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0) := by
        intro hz; apply hx_not_box; simp only [cellBox, Set.mem_Icc] at hz ⊢
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      unfold profBaseInd
      rw [Set.indicator_of_notMem hz_not]
  have hind_false_eq : Set.indicator S0
      (fun x => profBaseDither sigma (x - (off_grid sigma 0 (sGrid sigma c₀ 0) +
        ((iGrid R_max sigma c₀ 0 : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma 0))) =
      (fun x => profBaseDither sigma (x - gCenter sigma c₀ 0)) := by
    ext x; rw [hcenter0]
    by_cases hxS : x ∈ S0
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      have hx_not_box : x ∉ cellBox sigma c₀ 0 := fun hb => hxS (hsub0 hb)
      have hz_not : x - gCenter sigma c₀ 0 ∉ Set.Icc (-2 * R_scale sigma 0) (2 * R_scale sigma 0) := by
        intro hz; apply hx_not_box; simp only [cellBox, Set.mem_Icc] at hz ⊢
        exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
      unfold profBaseDither
      rw [Set.indicator_of_notMem hz_not]
  rw [hind_true_eq] at hb_true
  rw [hind_false_eq] at hb_false
  have hint_t : Integrable (fun x => profBaseInd sigma (x - gCenter sigma c₀ 0)) D :=
    Integrable.of_mem_Icc 0 1
      ((measurable_profBaseInd sigma).comp (measurable_id.sub_const _)).aemeasurable
      (ae_of_all D fun x => profBaseInd_mem sigma _)
  have hint_f : Integrable (fun x => profBaseDither sigma (x - gCenter sigma c₀ 0)) D :=
    Integrable.of_mem_Icc 0 1
      ((measurable_profBaseDither sigma).comp (measurable_id.sub_const _)).aemeasurable
      (ae_of_all D fun x => profBaseDither_mem hsigma _)
  have htarget_eq :
      (-2 * R_scale sigma 0) * (∫ x, profBaseInd sigma (x - gCenter sigma c₀ 0) ∂D) +
      (4 * R_scale sigma 0) * (∫ x, profBaseDither sigma (x - gCenter sigma c₀ 0) ∂D) =
      ∫ x, Set.indicator (cellBox sigma c₀ 0) (fun y => y - gCenter sigma c₀ 0) x ∂D := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_t.const_mul _) (hint_f.const_mul _)]
    refine integral_congr_ae (ae_of_all D fun x => ?_)
    linarith [base_profiles_combo hsigma c₀ x]
  rw [← htarget_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hR0 := R_scale_pos hsigma 0
  have hsplit_diff : ∀ a1 a2 b1 b2 : ℝ, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) :=
    fun _ _ _ _ => by ring
  rw [hsplit_diff, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  have hw_t : |-2 * R_scale sigma 0| = 2 * R_scale sigma 0 := by
    rw [show -2 * R_scale sigma 0 = -(2 * R_scale sigma 0) by ring, abs_neg,
      abs_of_pos (mul_pos (by norm_num) hR0)]
  have hw_f : |4 * R_scale sigma 0| = 4 * R_scale sigma 0 :=
    abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 4) hR0)
  rw [abs_mul (-2 * R_scale sigma 0), abs_mul (4 * R_scale sigma 0), hw_t, hw_f]
  have hm_t := mul_le_mul_of_nonneg_left hb_true (mul_pos (by norm_num : (0 : ℝ) < 2) hR0).le
  have hm_f := mul_le_mul_of_nonneg_left hb_false (mul_pos (by norm_num : (0 : ℝ) < 4) hR0).le
  have heq_alg : 2 * R_scale sigma 0 * (1 / (K_grid : ℝ)) +
      4 * R_scale sigma 0 * (1 / (K_grid : ℝ)) = 6 * R_scale sigma 0 / (K_grid : ℝ) := by ring
  linarith only [hm_t, hm_f, heq_alg]

/-- Shell-scale expectation discretization bound inside `grpDecode`. -/
lemma grpCoordRV_shell_exp_diff {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    {lam sigma c₀ : ℝ} {D : Measure ℝ} [IsProbabilityMeasure D]
    (hsigma : 0 < sigma) (hc₀_bdd : |c₀| ≤ lam + 152 * sigma)
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (hK : 0 < K_grid) (hm_shell_pos : ∀ j : Fin J, 0 < m_shell j) (j : Fin J) :
    |(∑ y : (Fin 8 × Fin 3) × Bool × Fin (m_shell j),
        ∫ p, grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
          (m_base := m_base) (m_shell := m_shell) sigma c₀ (.inr ⟨j, y⟩) p
          ∂(unifMeasure (StepRand numBins R_max K_grid)).prod D) -
      ∫ x, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
        (fun y => y - gCenter sigma c₀ 0) x ∂D| ≤
      16 * R_scale sigma j.1 / (K_grid : ℝ) := by
  let ν := (unifMeasure (StepRand numBins R_max K_grid)).prod D
  let sm_star : Fin 8 × Fin 3 := (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1)
  have hsum_y : (∑ y : (Fin 8 × Fin 3) × Bool × Fin (m_shell j),
      ∫ p, grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, y⟩) p ∂ν) =
      ∑ b : Bool,
        (if b then gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1
          else 8 * R_scale sigma j.1) *
        ∫ p, decodeHashedBit (iGrid R_max sigma c₀ (j.1 + 1)) p.1
          (memBool (hashedCellQuery (P_grid sigma (j.1 + 1))
            (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
            (if b then profShellInd sigma j.1 (mDiff sigma c₀ j.1)
              else profShellDither sigma j.1 (mDiff sigma c₀ j.1)) p.1) p.2) ∂ν := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single sm_star]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      have hconst : ∀ r : Fin (m_shell j),
          (∫ p, grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, (sm_star, b, r)⟩) p ∂ν) =
          ((if b then gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1
            else 8 * R_scale sigma j.1) / (m_shell j : ℝ)) *
          ∫ p, decodeHashedBit (iGrid R_max sigma c₀ (j.1 + 1)) p.1
            (memBool (hashedCellQuery (P_grid sigma (j.1 + 1))
              (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
              (if b then profShellInd sigma j.1 (mDiff sigma c₀ j.1)
                else profShellDither sigma j.1 (mDiff sigma c₀ j.1)) p.1) p.2) ∂ν := by
        intro r
        dsimp only [grpCoordRV, grpCoord, grpQuerySet, sm_star]
        simp only [↓reduceIte]
        exact integral_const_mul _ _
      simp_rw [hconst]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hm_ne : (m_shell j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hm_shell_pos j).ne'
      field_simp [hm_ne]
    · intro sm hsm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      dsimp only [grpCoordRV, grpCoord]
      have hne : ¬ (sm = (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1)) := hsm
      simp only [hne, ↓reduceIte, integral_zero]
  rw [hsum_y, Fintype.sum_bool]
  have hPj : 0 < P_grid sigma (j.1 + 1) := by
    unfold P_grid; have := R_scale_pos hsigma (j.1 + 1); positivity
  have hcenterj := grid_superCell_center_eq hsigma hc₀_bdd hRmax (j.1 + 1)
  have hsubj := cellBox_subset_grid_superCell hsigma hc₀_bdd hRmax (j.1 + 1)
  let Sj := superCell (P_grid sigma (j.1 + 1)) (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
    ((iGrid R_max sigma c₀ (j.1 + 1) : ℤ) - (R_max : ℤ))
  have hs_true := abs_integral_hashedCellQuery_sub_le (numBins := numBins) hK hPj
    (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
    (measurable_profShellInd sigma j.1 (mDiff sigma c₀ j.1))
    (profShellInd_mem sigma j.1 (mDiff sigma c₀ j.1))
    (iGrid R_max sigma c₀ (j.1 + 1)) (D := D)
  have hs_false := abs_integral_hashedCellQuery_sub_le (numBins := numBins) hK hPj
    (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
    (measurable_profShellDither sigma j.1 (mDiff sigma c₀ j.1))
    (profShellDither_mem hsigma j.1 (mDiff sigma c₀ j.1))
    (iGrid R_max sigma c₀ (j.1 + 1)) (D := D)
  have hind_true_eq : Set.indicator Sj
      (fun x => profShellInd sigma j.1 (mDiff sigma c₀ j.1)
        (x - (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)) +
          ((iGrid R_max sigma c₀ (j.1 + 1) : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j.1 + 1)))) =
      (fun x => profShellInd sigma j.1 (mDiff sigma c₀ j.1) (x - gCenter sigma c₀ (j.1 + 1))) := by
    ext x; rw [hcenterj]
    by_cases hxS : x ∈ Sj
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      have hz_not : x - gCenter sigma c₀ (j.1 + 1) ∉ shellLocalSet sigma j.1 (mDiff sigma c₀ j.1) := by
        intro hz
        have hx_diff := (shellLocalSet_iff_cellBox_diff hsigma c₀ j.1 x).mp hz
        exact hxS (hsubj hx_diff.1)
      unfold profShellInd
      rw [Set.indicator_of_notMem hz_not]
  have hind_false_eq : Set.indicator Sj
      (fun x => profShellDither sigma j.1 (mDiff sigma c₀ j.1)
        (x - (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)) +
          ((iGrid R_max sigma c₀ (j.1 + 1) : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j.1 + 1)))) =
      (fun x => profShellDither sigma j.1 (mDiff sigma c₀ j.1) (x - gCenter sigma c₀ (j.1 + 1))) := by
    ext x; rw [hcenterj]
    by_cases hxS : x ∈ Sj
    · rw [Set.indicator_of_mem hxS]
    · rw [Set.indicator_of_notMem hxS]
      have hz_not : x - gCenter sigma c₀ (j.1 + 1) ∉ shellLocalSet sigma j.1 (mDiff sigma c₀ j.1) := by
        intro hz
        have hx_diff := (shellLocalSet_iff_cellBox_diff hsigma c₀ j.1 x).mp hz
        exact hxS (hsubj hx_diff.1)
      unfold profShellDither
      rw [Set.indicator_of_notMem hz_not]
  rw [hind_true_eq] at hs_true
  rw [hind_false_eq] at hs_false
  have hint_t : Integrable (fun x => profShellInd sigma j.1 (mDiff sigma c₀ j.1)
      (x - gCenter sigma c₀ (j.1 + 1))) D :=
    Integrable.of_mem_Icc 0 1
      ((measurable_profShellInd sigma j.1 _).comp (measurable_id.sub_const _)).aemeasurable
      (ae_of_all D fun x => profShellInd_mem sigma j.1 _ _)
  have hint_f : Integrable (fun x => profShellDither sigma j.1 (mDiff sigma c₀ j.1)
      (x - gCenter sigma c₀ (j.1 + 1))) D :=
    Integrable.of_mem_Icc 0 1
      ((measurable_profShellDither sigma j.1 _).comp (measurable_id.sub_const _)).aemeasurable
      (ae_of_all D fun x => profShellDither_mem hsigma j.1 _ _)
  have htarget_eq :
      (gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1) *
        (∫ x, profShellInd sigma j.1 (mDiff sigma c₀ j.1) (x - gCenter sigma c₀ (j.1 + 1)) ∂D) +
      (8 * R_scale sigma j.1) *
        (∫ x, profShellDither sigma j.1 (mDiff sigma c₀ j.1) (x - gCenter sigma c₀ (j.1 + 1)) ∂D) =
      ∫ x, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
        (fun y => y - gCenter sigma c₀ 0) x ∂D := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hint_t.const_mul _) (hint_f.const_mul _)]
    refine integral_congr_ae (ae_of_all D fun x => ?_)
    linarith [shell_profiles_combo hsigma c₀ j.1 x]
  rw [← htarget_eq]
  simp only [↓reduceIte, Bool.false_eq_true]
  have hRj := R_scale_pos hsigma j.1
  have hw_t := abs_gCenter_shift_weight_le hsigma c₀ j.1
  have hsplit_diff : ∀ a1 a2 b1 b2 : ℝ, (a1 + a2) - (b1 + b2) = (a1 - b1) + (a2 - b2) :=
    fun _ _ _ _ => by ring
  rw [hsplit_diff, ← mul_sub, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hRj)]
  have hm_t := mul_le_mul hw_t hs_true (abs_nonneg _) (mul_pos (by norm_num) hRj).le
  have hm_f := mul_le_mul_of_nonneg_left hs_false (mul_pos (by norm_num : (0 : ℝ) < 8) hRj).le
  have heq_alg : (8 * R_scale sigma j.1) * (1 / (K_grid : ℝ)) +
      (8 * R_scale sigma j.1) * (1 / (K_grid : ℝ)) = 16 * R_scale sigma j.1 / (K_grid : ℝ) := by ring
  linarith only [hm_t, hm_f, heq_alg]

/-- Second-moment sum bound `∑ idx, ∫ (grpCoordRV idx)^2 ≤ eps^2 / 16`. -/
lemma grpCoordRV_sum_sq_le {k lam sigma eps : ℝ} {D : Measure ℝ}
    (hsigma : 0 < sigma) (heps : 0 < eps) (hD : InMomentClass k lam sigma D)
    {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (hK : 0 < K_grid) (hm_base_pos : 0 < m_base)
    (hm_base_ge : 23592960 * sigma ^ 2 / eps ^ 2 ≤ (m_base : ℝ))
    (hm_shell_pos : ∀ j : Fin J, 0 < m_shell j)
    (hshell_var :
      (∑ j : Fin J, (512 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
        D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) ≤ eps ^ 2 / 32)
    {c₀ : ℝ} (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) (hc₀_acc : |c₀ - meanOf D| ≤ 24 * sigma) :
    (∑ idx : GrpIdx J m_base m_shell,
      ∫ p, (grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
        (m_base := m_base) (m_shell := m_shell) sigma c₀ idx p) ^ 2
        ∂(unifMeasure (StepRand numBins R_max K_grid)).prod D) ≤ eps ^ 2 / 16 := by
  haveI := hD.isProb
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  let ν := (unifMeasure (StepRand numBins R_max K_grid)).prod D
  let M_bound : ℝ := 16 * R_scale sigma J + 1
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  have hbase_sq :
      (∑ a : Fin 8 × Bool × Fin m_base,
        ∫ p, (grpCoordRV (m_shell := m_shell) sigma c₀ (.inl a) p) ^ 2 ∂ν) ≤ eps ^ 2 / 32 := by
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single (sGrid sigma c₀ 0)]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hm_pos_r : (0 : ℝ) < m_base := Nat.cast_pos.mpr hm_base_pos
      have hterm_b : ∀ b : Bool,
          (∑ r : Fin m_base,
            ∫ p, (grpCoordRV (m_shell := m_shell) sigma c₀ (.inl (sGrid sigma c₀ 0, b, r)) p) ^ 2 ∂ν) ≤
            (if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) := by
        intro b
        have hr_le : ∀ r : Fin m_base,
            (∫ p, (grpCoordRV (m_shell := m_shell) sigma c₀ (.inl (sGrid sigma c₀ 0, b, r)) p) ^ 2 ∂ν) ≤
              (if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) ^ 2 := by
          intro r
          have hpoint : ∀ p : StepRand numBins R_max K_grid × ℝ,
              (grpCoordRV (m_shell := m_shell) sigma c₀ (.inl (sGrid sigma c₀ 0, b, r)) p) ^ 2 ≤
                (if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) ^ 2 := by
            intro p
            dsimp only [grpCoordRV, grpCoord]
            rw [if_pos rfl, mul_pow]
            have hdec2 : (decodeHashedBit (iGrid R_max sigma c₀ 0) p.1
                (memBool (grpQuerySet (m_shell := m_shell) sigma
                  (.inl (sGrid sigma c₀ 0, b, r)) p.1) p.2)) ^ 2 ≤ 4 := by
              unfold decodeHashedBit
              split_ifs
              · cases p.1.2.1 (iGrid R_max sigma c₀ 0) <;> norm_num [boolSign]
              · norm_num
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte, div_pow]
              exact (mul_le_mul_of_nonneg_left hdec2 (by positivity)).trans_eq (by ring)
            · simp only [↓reduceIte, div_pow]
              exact (mul_le_mul_of_nonneg_left hdec2 (by positivity)).trans_eq (by ring)
          calc
            (∫ p, (grpCoordRV (m_shell := m_shell) sigma c₀ (.inl (sGrid sigma c₀ 0, b, r)) p) ^ 2 ∂ν)
                ≤ ∫ _p, ((if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) ^ 2) ∂ν := by
                  refine integral_mono ?_ (integrable_const _) hpoint
                  refine Integrable.of_mem_Icc 0 (M_bound ^ 2)
                    ((measurable_grpCoordRV (m_shell := m_shell) sigma c₀
                      (.inl (sGrid sigma c₀ 0, b, r))).pow_const 2).aemeasurable
                    (ae_of_all ν fun p => ⟨sq_nonneg _, ?_⟩)
                  exact sq_le_sq.mpr
                    ((abs_grpCoordRV_le (m_shell := m_shell) hsigma hm_base_pos hm_shell_pos c₀
                      (.inl (sGrid sigma c₀ 0, b, r)) p).trans
                      (le_abs_self M_bound))
            _ = (if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) ^ 2 := by simp
        calc
          _ ≤ ∑ _r : Fin m_base, ((if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) ^ 2) :=
              Finset.sum_le_sum fun r _ => hr_le r
          _ = (if b then 16 else 64) * (R_scale sigma 0) ^ 2 / (m_base : ℝ) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_pos_r.ne']
      calc
        _ ≤ (16 * (R_scale sigma 0) ^ 2 / (m_base : ℝ)) +
            (64 * (R_scale sigma 0) ^ 2 / (m_base : ℝ)) :=
            add_le_add (hterm_b true) (hterm_b false)
        _ = 737280 * sigma ^ 2 / (m_base : ℝ) := by rw [R_scale_zero]; ring
        _ ≤ eps ^ 2 / 32 := by
            rw [div_le_iff₀ hm_pos_r]
            have hmul := (div_le_iff₀ (sq_pos_of_pos heps)).mp hm_base_ge
            nlinarith only [hmul]
    · intro s hs
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      dsimp only [grpCoordRV, grpCoord]
      simp [hs]
  have hshell_sq :
      (∑ j : Fin J, ∑ y : (Fin 8 × Fin 3) × Bool × Fin (m_shell j),
        ∫ p, (grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, y⟩) p) ^ 2 ∂ν) ≤ eps ^ 2 / 32 := by
    refine (Finset.sum_le_sum fun j _ => ?_).trans hshell_var
    let sm_star : Fin 8 × Fin 3 := (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1)
    rw [Fintype.sum_prod_type]
    rw [Fintype.sum_eq_single sm_star]
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      have hm_pos_r : (0 : ℝ) < m_shell j := Nat.cast_pos.mpr (hm_shell_pos j)
      have hterm_b : ∀ b : Bool,
          (∑ r : Fin (m_shell j),
            ∫ p, (grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, (sm_star, b, r)⟩) p) ^ 2 ∂ν) ≤
            (256 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
              D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} := by
        intro b
        let prof_b : ℝ → ℝ := if b then profShellInd sigma j.1 (mDiff sigma c₀ j.1)
          else profShellDither sigma j.1 (mDiff sigma c₀ j.1)
        have hprof_meas : Measurable prof_b := by
          cases b
          · exact measurable_profShellDither sigma j.1 _
          · exact measurable_profShellInd sigma j.1 _
        have hsupp : ∀ (i : Fin (2 * R_max + 1)) (x : ℝ),
            x ∈ superCell (P_grid sigma (j.1 + 1))
              (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1))) ((i : ℤ) - (R_max : ℤ)) →
            0 < prof_b (x - (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)) +
              ((i : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j.1 + 1))) →
            R_scale sigma j.1 < |x - meanOf D| := by
          intro i x _ hpos
          have hz_in : x - (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)) +
              ((i : ℤ) - (R_max : ℤ) : ℝ) * P_grid sigma (j.1 + 1)) ∈
              shellLocalSet sigma j.1 (mDiff sigma c₀ j.1) := by
            by_contra hnot
            cases b
            · dsimp [prof_b] at hpos; unfold profShellDither at hpos
              rw [Set.indicator_of_notMem hnot] at hpos; linarith
            · dsimp [prof_b] at hpos; unfold profShellInd at hpos
              rw [Set.indicator_of_notMem hnot] at hpos; linarith
          exact shellLocalSet_support_tail hsigma hc₀_bdd hc₀_acc hRmax j.1 i x hz_in
        have htail_sq := integral_sq_hashedCellQuery_le (numBins := numBins) (D := D) hK
          (P_grid sigma (j.1 + 1)) (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1)))
          hprof_meas (iGrid R_max sigma c₀ (j.1 + 1)) hsupp
        have hw_sq : ((if b then gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1
            else 8 * R_scale sigma j.1) / (m_shell j : ℝ)) ^ 2 ≤
            64 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ) ^ 2 := by
          rw [div_pow]
          refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]; ring_nf; rfl
          · simp only [↓reduceIte]
            have hw := abs_gCenter_shift_weight_le hsigma c₀ j.1
            have hRj := R_scale_pos hsigma j.1
            have hsq : (gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1) ^ 2 ≤
                (8 * R_scale sigma j.1) ^ 2 :=
              sq_le_sq.mpr (by rwa [abs_of_pos (mul_pos (by norm_num) hRj)])
            linarith [show (8 * R_scale sigma j.1) ^ 2 = 64 * (R_scale sigma j.1) ^ 2 by ring]
        have hr_le : ∀ r : Fin (m_shell j),
            (∫ p, (grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, (sm_star, b, r)⟩) p) ^ 2 ∂ν) ≤
              (64 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ) ^ 2) *
                (4 * D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) := by
          intro r
          have heq_fn : (fun p : StepRand numBins R_max K_grid × ℝ =>
              (grpCoordRV (m_base := m_base) sigma c₀ (.inr ⟨j, (sm_star, b, r)⟩) p) ^ 2) =
              fun p => ((if b then gCenter sigma c₀ (j.1 + 1) - gCenter sigma c₀ 0 - 4 * R_scale sigma j.1
                else 8 * R_scale sigma j.1) / (m_shell j : ℝ)) ^ 2 *
                (decodeHashedBit (iGrid R_max sigma c₀ (j.1 + 1)) p.1
                  (memBool (hashedCellQuery (P_grid sigma (j.1 + 1))
                    (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1))) prof_b p.1) p.2)) ^ 2 := by
            funext p
            dsimp only [grpCoordRV, grpCoord, grpQuerySet, sm_star, prof_b]
            rw [if_pos rfl, mul_pow]
          rw [heq_fn, integral_const_mul]
          have hint_nonneg : 0 ≤ ∫ p, (decodeHashedBit (iGrid R_max sigma c₀ (j.1 + 1)) p.1
              (memBool (hashedCellQuery (P_grid sigma (j.1 + 1))
                (off_grid sigma (j.1 + 1) (sGrid sigma c₀ (j.1 + 1))) prof_b p.1) p.2)) ^ 2 ∂ν :=
            integral_nonneg fun _ => sq_nonneg _
          exact mul_le_mul hw_sq htail_sq hint_nonneg (by positivity)
        calc
          _ ≤ ∑ _r : Fin (m_shell j),
              ((64 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ) ^ 2) *
                (4 * D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|})) :=
              Finset.sum_le_sum fun r _ => hr_le r
          _ = (256 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
                D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hm_pos_r.ne']
              ring
      calc
        _ ≤ (256 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
              D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} +
            (256 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
              D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} :=
            add_le_add (hterm_b true) (hterm_b false)
        _ = (512 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
              D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} := by ring
    · intro sm hsm
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun r _ => ?_
      dsimp only [grpCoordRV, grpCoord]
      have hne : ¬ (sm = (sGrid sigma c₀ (j.1 + 1), mDiff sigma c₀ j.1)) := hsm
      simp [hne]
  linarith only [hbase_sq, hshell_sq]

/-- Single-group Chebyshev error bound: under discretization, truncation, base-count, and shell-variance
conditions, `grpDecode` deviates from `meanOf D` by more than `eps` with probability `≤ 1 / 4`. -/
lemma grpDecode_fail_prob_le {k lam sigma eps : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (heps : 0 < eps) (hD : InMomentClass k lam sigma D)
    {numBins R_max K_grid J m_base : ℕ} {m_shell : Fin J → ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (hK : 0 < K_grid)
    (hK_ge : 64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps ≤ (K_grid : ℝ))
    (hJ_ge : (8 * sigma / eps) ^ (1 / (k - 1)) ≤ (2 : ℝ) ^ J)
    (hm_base_pos : 0 < m_base)
    (hm_base_ge : 23592960 * sigma ^ 2 / eps ^ 2 ≤ (m_base : ℝ))
    (hm_shell_pos : ∀ j : Fin J, 0 < m_shell j)
    (hshell_var :
      (∑ j : Fin J, (512 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
        D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) ≤ eps ^ 2 / 32)
    {c₀ : ℝ} (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) (hc₀_acc : |c₀ - meanOf D| ≤ 24 * sigma) :
    (Measure.pi fun _ : GrpIdx J m_base m_shell =>
      (unifMeasure (StepRand numBins R_max K_grid)).prod D).real
      {z : GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ |
        eps < |grpDecode sigma c₀ (fun idx => (z idx).1)
          (fun idx => memBool (grpQuerySet sigma idx (z idx).1) (z idx).2) - meanOf D|} ≤
      1 / 4 := by
  haveI := hD.isProb
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  let ν := (unifMeasure (StepRand numBins R_max K_grid)).prod D
  let P_grp := Measure.pi fun _ : GrpIdx J m_base m_shell => ν
  have hM_nonneg : 0 ≤ 16 * R_scale sigma J + 1 := by
    have := R_scale_pos hsigma J; positivity
  have hbase_exp_diff := grpCoordRV_base_exp_diff (numBins := numBins) (m_shell := m_shell)
    (D := D) hsigma hc₀_bdd hRmax hK hm_base_pos
  have hshell_exp_diff := grpCoordRV_shell_exp_diff (numBins := numBins) (m_base := m_base)
    (D := D) hsigma hc₀_bdd hRmax hK hm_shell_pos
  have htele_int :
      (∫ x, Set.indicator (cellBox sigma c₀ 0) (fun y => y - gCenter sigma c₀ 0) x ∂D) +
      (∑ j : Fin J, ∫ x, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
        (fun y => y - gCenter sigma c₀ 0) x ∂D) =
      ∫ x, Set.indicator (cellBox sigma c₀ J) (fun y => y - gCenter sigma c₀ 0) x ∂D := by
    have hint_sub : Integrable (fun x : ℝ => x - gCenter sigma c₀ 0) D :=
      (hD.integrable_id hk).sub (integrable_const _)
    rw [← integral_finsetSum Finset.univ (fun j _ =>
      hint_sub.indicator ((cellBox_measurableSet sigma c₀ (j.1 + 1)).diff
        (cellBox_measurableSet sigma c₀ j.1)))]
    rw [← integral_add (hint_sub.indicator (cellBox_measurableSet sigma c₀ 0))
      (integrable_finsetSum Finset.univ fun j _ =>
        hint_sub.indicator ((cellBox_measurableSet sigma c₀ (j.1 + 1)).diff
          (cellBox_measurableSet sigma c₀ j.1)))]
    refine integral_congr_ae (ae_of_all D fun x => ?_)
    exact telescoping_cellBox_indicator hsigma c₀ J x
  have hdisc_err :
      |(gCenter sigma c₀ 0 +
          ∑ idx : GrpIdx J m_base m_shell,
            ∫ p, grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
              sigma c₀ idx p ∂ν) -
        (gCenter sigma c₀ 0 +
          ∫ x, Set.indicator (cellBox sigma c₀ J) (fun y => y - gCenter sigma c₀ 0) x ∂D)| ≤
      eps / 4 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sigma, ← htele_int]
    have hrew : ∀ g0 a b c d : ℝ, (g0 + (a + b)) - (g0 + (c + d)) = (a - c) + (b - d) :=
      fun _ _ _ _ _ => by ring
    rw [hrew, ← Finset.sum_sub_distrib]
    have hK_pos : (0 : ℝ) < K_grid := Nat.cast_pos.mpr hK
    have hsum_shells :
        |∑ j : Fin J, ((∑ y : (Fin 8 × Fin 3) × Bool × Fin (m_shell j),
            ∫ p, grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
              (m_base := m_base) sigma c₀ (.inr ⟨j, y⟩) p ∂ν) -
          ∫ x, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
            (fun y => y - gCenter sigma c₀ 0) x ∂D)| ≤
        ((J : ℝ) * (16 * R_scale sigma J)) / (K_grid : ℝ) := by
      calc
        _ ≤ ∑ j : Fin J,
            |(∑ y : (Fin 8 × Fin 3) × Bool × Fin (m_shell j),
                ∫ p, grpCoordRV (numBins := numBins) (R_max := R_max) (K_grid := K_grid)
                  (m_base := m_base) sigma c₀ (.inr ⟨j, y⟩) p ∂ν) -
              ∫ x, Set.indicator (cellBox sigma c₀ (j.1 + 1) \ cellBox sigma c₀ j.1)
                (fun y => y - gCenter sigma c₀ 0) x ∂D| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin J, (16 * R_scale sigma j.1 / (K_grid : ℝ)) :=
            Finset.sum_le_sum fun j _ => hshell_exp_diff j
        _ ≤ ∑ _j : Fin J, (16 * R_scale sigma J / (K_grid : ℝ)) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hleR := R_scale_mono hsigma j.2.le
            exact div_le_div_of_nonneg_right (by linarith only [hleR]) hK_pos.le
        _ = ((J : ℝ) * (16 * R_scale sigma J)) / (K_grid : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hR0J : R_scale sigma 0 ≤ R_scale sigma J := R_scale_mono hsigma (Nat.zero_le J)
    have hR0_pos := R_scale_pos hsigma 0
    have hbase_le : 6 * R_scale sigma 0 / (K_grid : ℝ) ≤ 16 * R_scale sigma J / (K_grid : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hR0J, hR0_pos]) hK_pos.le
    have hsum_le1 : 6 * R_scale sigma 0 / (K_grid : ℝ) +
        ((J : ℝ) * (16 * R_scale sigma J)) / (K_grid : ℝ) ≤
        (16 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J) / (K_grid : ℝ) := by
      have heq_alg : 16 * R_scale sigma J / (K_grid : ℝ) +
          ((J : ℝ) * (16 * R_scale sigma J)) / (K_grid : ℝ) =
          (16 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J) / (K_grid : ℝ) := by push_cast; ring
      linarith only [hbase_le, heq_alg]
    have hsum_le2 : (16 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J) / (K_grid : ℝ) ≤ eps / 4 := by
      rw [div_le_iff₀ hK_pos]
      have hmul := (div_le_iff₀ heps).mp hK_ge
      nlinarith only [hmul]
    refine (abs_add_le _ _).trans ?_
    linarith only [hbase_exp_diff, hsum_shells, hsum_le1, hsum_le2]
  have htrunc_err :
      |(gCenter sigma c₀ 0 +
          ∫ x, Set.indicator (cellBox sigma c₀ J) (fun y => y - gCenter sigma c₀ 0) x ∂D) -
        meanOf D| ≤ eps / 4 := by
    refine (abs_cellBox_trunc_bias_le hk hsigma hD hc₀_acc J).trans ?_
    have hk1 : 0 < k - 1 := by linarith
    have hRJ_pos := R_scale_pos hsigma J
    have hRJ_ge : sigma * (2 : ℝ) ^ J ≤ R_scale sigma J := by
      unfold R_scale; have : (0 : ℝ) < (2 : ℝ) ^ J := by positivity
      nlinarith
    have hpow1 : (sigma * (2 : ℝ) ^ J) ^ (k - 1) ≤ (R_scale sigma J) ^ (k - 1) :=
      rpow_le_rpow (by positivity) hRJ_ge hk1.le
    have hpow2 : 8 * sigma ^ k / eps ≤ (sigma * (2 : ℝ) ^ J) ^ (k - 1) := by
      rw [mul_rpow hsigma.le (by positivity)]
      have h2J : 8 * sigma / eps ≤ ((2 : ℝ) ^ J) ^ (k - 1) := by
        have hp := rpow_le_rpow (by positivity) hJ_ge hk1.le
        rw [← rpow_mul (by positivity), one_div_mul_cancel hk1.ne', rpow_one] at hp
        exact hp
      calc
        8 * sigma ^ k / eps = sigma ^ (k - 1) * (8 * sigma / eps) := by
          have : sigma ^ k = sigma ^ (k - 1) * sigma ^ (1 : ℝ) := by
            rw [← rpow_add hsigma]; ring_nf
          rw [this, rpow_one]; ring
        _ ≤ sigma ^ (k - 1) * ((2 : ℝ) ^ J) ^ (k - 1) :=
          mul_le_mul_of_nonneg_left h2J (rpow_nonneg hsigma.le _)
    have hBK_pos : 0 < (R_scale sigma J) ^ (k - 1) := rpow_pos_of_pos hRJ_pos _
    rw [div_le_iff₀ hBK_pos]
    have hge : 8 * sigma ^ k / eps ≤ (R_scale sigma J) ^ (k - 1) := hpow2.trans hpow1
    have hmul := (div_le_iff₀ heps).mp hge
    nlinarith only [hmul]
  have htotal_bias :
      |(gCenter sigma c₀ 0 +
          ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν) - meanOf D| ≤
      eps / 2 := by
    have htri := abs_sub_le
      (gCenter sigma c₀ 0 + ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν)
      (gCenter sigma c₀ 0 +
        ∫ x, Set.indicator (cellBox sigma c₀ J) (fun y => y - gCenter sigma c₀ 0) x ∂D)
      (meanOf D)
    linarith only [htri, hdisc_err, htrunc_err]
  have hsum_sq_le := grpCoordRV_sum_sq_le (numBins := numBins) hsigma heps hD hRmax hK
    hm_base_pos hm_base_ge hm_shell_pos hshell_var hc₀_bdd hc₀_acc
  have hsub_cheb :
      {z : GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ |
        eps < |grpDecode sigma c₀ (fun idx => (z idx).1)
          (fun idx => memBool (grpQuerySet sigma idx (z idx).1) (z idx).2) - meanOf D|} ⊆
      {z : GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ |
        eps / 2 ≤ |(∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
          ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν|} := by
    intro z hz
    simp only [Set.mem_setOf_eq, grpDecode] at hz ⊢
    change eps < |(gCenter sigma c₀ 0 +
      ∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) - meanOf D| at hz
    have htri := abs_sub_le
      (gCenter sigma c₀ 0 + ∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx))
      (gCenter sigma c₀ 0 + ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν)
      (meanOf D)
    have hrew : (gCenter sigma c₀ 0 +
        ∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
        (gCenter sigma c₀ 0 +
          ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν) =
        (∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
          ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν := by ring
    rw [hrew] at htri
    linarith only [hz, htri, htotal_bias]
  have hcheb_enn := pi_chebyshev_sum (fun _ : GrpIdx J m_base m_shell => ν)
    (measurable_grpCoordRV sigma c₀) (fun _ => hM_nonneg)
    (abs_grpCoordRV_le hsigma hm_base_pos hm_shell_pos c₀) (c := eps / 2) (by positivity)
  have hcheb_le :
      ((∑ idx : GrpIdx J m_base m_shell, ∫ p, (grpCoordRV sigma c₀ idx p) ^ 2 ∂ν) /
        (eps / 2) ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hsum_sq_le]
  have hcheb_enn' : P_grp {z | eps / 2 ≤
      |(∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
        ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν|} ≤
      ENNReal.ofReal (1 / 4) :=
    hcheb_enn.trans (ENNReal.ofReal_le_ofReal hcheb_le)
  calc
    P_grp.real {z | eps < |grpDecode sigma c₀ (fun idx => (z idx).1)
        (fun idx => memBool (grpQuerySet sigma idx (z idx).1) (z idx).2) - meanOf D|}
        ≤ P_grp.real {z | eps / 2 ≤
            |(∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
              ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν|} :=
          measureReal_mono hsub_cheb (measure_ne_top P_grp _)
    _ = (P_grp {z | eps / 2 ≤
          |(∑ idx : GrpIdx J m_base m_shell, grpCoordRV sigma c₀ idx (z idx)) -
            ∑ idx : GrpIdx J m_base m_shell, ∫ p, grpCoordRV sigma c₀ idx p ∂ν|}).toReal := rfl
    _ ≤ (ENNReal.ofReal (1 / 4)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb_enn'
    _ = 1 / 4 := ENNReal.toReal_ofReal (by norm_num)

/-- Full `(2 * H + 1)`-group Median-of-Means Stage 2 concentration bound. -/
lemma refStage_fail_prob_le {k lam sigma eps : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (heps : 0 < eps) (hD : InMomentClass k lam sigma D)
    {numBins R_max K_grid H J m_base : ℕ} {m_shell : Fin J → ℕ}
    (hRmax : R_max = Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4)
    (hK : 0 < K_grid)
    (hK_ge : 64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps ≤ (K_grid : ℝ))
    (hJ_ge : (8 * sigma / eps) ^ (1 / (k - 1)) ≤ (2 : ℝ) ^ J)
    (hm_base_pos : 0 < m_base)
    (hm_base_ge : 23592960 * sigma ^ 2 / eps ^ 2 ≤ (m_base : ℝ))
    (hm_shell_pos : ∀ j : Fin J, 0 < m_shell j)
    (hshell_var :
      (∑ j : Fin J, (512 * (R_scale sigma j.1) ^ 2 / (m_shell j : ℝ)) *
        D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) ≤ eps ^ 2 / 32)
    {c₀ : ℝ} (hc₀_bdd : |c₀| ≤ lam + 152 * sigma) (hc₀_acc : |c₀ - meanOf D| ≤ 24 * sigma) :
    (Measure.pi fun _ : Fin (2 * H + 1) × GrpIdx J m_base m_shell =>
      (unifMeasure (StepRand numBins R_max K_grid)).prod D).real
      {z : Fin (2 * H + 1) × GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ |
        eps < |medianVec (H := H) (fun g =>
          grpDecode sigma c₀ (fun idx => (z (g, idx)).1)
            (fun idx => memBool (grpQuerySet sigma idx (z (g, idx)).1) (z (g, idx)).2)) -
          meanOf D|} ≤
      Real.exp (- (2 * (H : ℝ) + 1) / 8) := by
  haveI := hD.isProb
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  let ν := (unifMeasure (StepRand numBins R_max K_grid)).prod D
  let mp := measurePreserving_piCurry (Fin (2 * H + 1)) (GrpIdx J m_base m_shell) _ ν
  let est : (GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ) → ℝ := fun w =>
    grpDecode sigma c₀ (fun idx => (w idx).1)
      (fun idx => memBool (grpQuerySet sigma idx (w idx).1) (w idx).2)
  have hest : Measurable est :=
    measurable_of_stepRand_transcript (grpQuerySet_measurableSet sigma) (grpDecode sigma c₀)
  let E_curried : Set (Fin (2 * H + 1) → GrpIdx J m_base m_shell → StepRand numBins R_max K_grid × ℝ) :=
    {w | eps < |medianVec (H := H) (fun g => est (w g)) - meanOf D|}
  have hE_meas : MeasurableSet E_curried := by
    have hm_vec : Measurable (fun (w : Fin (2 * H + 1) → _) (g : Fin (2 * H + 1)) => est (w g)) := by
      rw [measurable_pi_iff]; intro g; exact hest.comp (measurable_pi_apply g)
    exact measurableSet_lt measurable_const (((measurable_medianVec.comp hm_vec).sub_const _).norm)
  have heq_m := mp.measure_preimage hE_meas.nullMeasurableSet
  have heq_r : (Measure.pi fun _ : Fin (2 * H + 1) × GrpIdx J m_base m_shell => ν).real
      (piCurryEquiv _ _ _ ⁻¹' E_curried) =
      (Measure.pi fun _ : Fin (2 * H + 1) => Measure.pi fun _ : GrpIdx J m_base m_shell => ν).real
        E_curried := by
    simp only [measureReal_def, heq_m]
  exact heq_r.trans_le (pi_median_of_means hest
    (grpDecode_fail_prob_le hk hsigma heps hD hRmax hK hK_ge hJ_ge hm_base_pos hm_base_ge
      hm_shell_pos hshell_var hc₀_bdd hc₀_acc))

/-! ## 10. Regime Allocation Schedules, Semantic Protocol Bridge, and Main Theorem -/

/-- Exact finite geometric sum identity `(1 - r) * ∑_{j < J} r^j = 1 - r^J`. -/
lemma one_sub_mul_geom_sum (r : ℝ) (J : ℕ) :
    (1 - r) * (∑ j : Fin J, r ^ j.1) = 1 - r ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_castSucc, mul_add]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (J : ℕ) :
    (∑ j : Fin J, r ^ j.1) ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := by linarith
  rw [le_div_iff₀ hpos, mul_comm, one_sub_mul_geom_sum]
  have hpow : 0 ≤ r ^ J := pow_nonneg hr0 J
  linarith

lemma geom_sum_rev_eq (r : ℝ) (J : ℕ) :
    (∑ j : Fin J, r ^ (J - 1 - j.1)) = ∑ j : Fin J, r ^ j.1 := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have h0 : J + 1 - 1 - 0 = J := by omega
    have hstep : ∀ j : Fin J, J + 1 - 1 - (j.1 + 1) = J - 1 - j.1 := fun _ => by omega
    simp only [Fin.val_zero, h0, Fin.val_succ, Fin.val_castSucc, Fin.val_last]
    simp_rw [hstep]
    rw [ih, add_comm]

lemma geom_sum_gt_one_le {q : ℝ} (hq : 1 < q) (J : ℕ) :
    (∑ j : Fin J, q ^ j.1) ≤ q ^ J / (q - 1) := by
  have hpos : 0 < q - 1 := by linarith
  rw [le_div_iff₀ hpos, mul_comm]
  have heq : (q - 1) * (∑ j : Fin J, q ^ j.1) = q ^ J - 1 := by
    linarith [one_sub_mul_geom_sum q J]
  linarith

lemma sum_four_pow_le (J : ℕ) :
    (∑ i ∈ Finset.range (J + 1), (4 : ℝ) ^ i) ≤ 2 * (4 : ℝ) ^ J := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have hpow : (4 : ℝ) ^ (J + 1) = 4 * (4 : ℝ) ^ J := by ring
    have h0 : (0 : ℝ) ≤ (4 : ℝ) ^ J := by positivity
    linarith

lemma pointwise_shell_k2 {sigma z : ℝ} (hsigma : 0 < sigma) (hz : 0 ≤ z) (J : ℕ) :
    (∑ j : Fin J, if R_scale sigma j.1 < z then (R_scale sigma j.1) ^ 2 else 0) ≤ 2 * z ^ 2 := by
  induction J with
  | zero => simp; positivity
  | succ J ih =>
    by_cases hgt : R_scale sigma J < z
    · have hle_all :
          (∑ j : Fin (J + 1), if R_scale sigma j.1 < z then (R_scale sigma j.1) ^ 2 else 0) ≤
            ∑ j : Fin (J + 1), (R_scale sigma j.1) ^ 2 := by
        refine Finset.sum_le_sum fun j _ => ?_
        split_ifs
        · exact le_rfl
        · exact sq_nonneg _
      have hsum_eq : (∑ j : Fin (J + 1), (R_scale sigma j.1) ^ 2) =
          (96 * sigma) ^ 2 * ∑ i ∈ Finset.range (J + 1), (4 : ℝ) ^ i := by
        rw [Fin.sum_univ_eq_sum_range (fun i => (R_scale sigma i) ^ 2) (J + 1), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        unfold R_scale
        have h24 : ((2 : ℝ) ^ i) ^ 2 = (4 : ℝ) ^ i := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc
          (96 * sigma * (2 : ℝ) ^ i) ^ 2 = (96 * sigma) ^ 2 * ((2 : ℝ) ^ i) ^ 2 := by ring
          _ = (96 * sigma) ^ 2 * (4 : ℝ) ^ i := by rw [h24]
      have hRJ_sq : (96 * sigma) ^ 2 * (2 * (4 : ℝ) ^ J) = 2 * (R_scale sigma J) ^ 2 := by
        unfold R_scale
        have h24 : ((2 : ℝ) ^ J) ^ 2 = (4 : ℝ) ^ J := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        calc
          (96 * sigma) ^ 2 * (2 * (4 : ℝ) ^ J) = 2 * ((96 * sigma) ^ 2 * ((2 : ℝ) ^ J) ^ 2) := by
            rw [h24]; ring
          _ = 2 * (96 * sigma * (2 : ℝ) ^ J) ^ 2 := by ring
      have hRJ_pos := R_scale_pos hsigma J
      have hsq_le : (R_scale sigma J) ^ 2 ≤ z ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hRJ_pos, abs_of_nonneg hz]; exact hgt.le)
      calc
        _ ≤ ∑ j : Fin (J + 1), (R_scale sigma j.1) ^ 2 := hle_all
        _ = (96 * sigma) ^ 2 * ∑ i ∈ Finset.range (J + 1), (4 : ℝ) ^ i := hsum_eq
        _ ≤ (96 * sigma) ^ 2 * (2 * (4 : ℝ) ^ J) :=
            mul_le_mul_of_nonneg_left (sum_four_pow_le J) (sq_nonneg _)
        _ = 2 * (R_scale sigma J) ^ 2 := hRJ_sq
        _ ≤ 2 * z ^ 2 := by linarith
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, hgt, ↓reduceIte, add_zero]
      exact ih

/-- Layer-cake shell variance bound at the critical exponent `k = 2`. -/
lemma sum_R_scale_sq_tail_k2_le {lam sigma : ℝ} {D : Measure ℝ}
    (hsigma : 0 < sigma) (hD : InMomentClass 2 lam sigma D) (J : ℕ) :
    (∑ j : Fin J, (R_scale sigma j.1) ^ 2 *
      D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) ≤ 2 * sigma ^ 2 := by
  haveI := hD.isProb
  have hk2 : (1 : ℝ) < 2 := by norm_num
  have hterm_eq : ∀ j : Fin J,
      (R_scale sigma j.1) ^ 2 * D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} =
      ∫ x, Set.indicator {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}
        (fun _ => (R_scale sigma j.1) ^ 2) x ∂D := by
    intro j
    have hm : MeasurableSet {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} :=
      measurableSet_lt measurable_const ((measurable_id.sub_const _).norm)
    rw [integral_indicator_const _ hm, smul_eq_mul, mul_comm]
  simp_rw [hterm_eq]
  have hint_ind : ∀ j : Fin J, Integrable
      (Set.indicator {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}
        (fun _ => (R_scale sigma j.1) ^ 2)) D := by
    intro j
    exact (integrable_const _).indicator
      (measurableSet_lt measurable_const ((measurable_id.sub_const _).norm))
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_ind j)]
  have hint_sq : Integrable (fun x : ℝ => 2 * |x - meanOf D| ^ 2) D := by
    have heq : (fun x : ℝ => 2 * |x - meanOf D| ^ 2) =
        fun x : ℝ => 2 * |x - meanOf D| ^ (2 : ℝ) := by
      funext x; rw [rpow_two]
    rw [heq]
    exact (hD.integrable_central_rpow hk2).const_mul 2
  calc
    _ ≤ ∫ x, (2 * |x - meanOf D| ^ 2) ∂D := by
        refine integral_mono (integrable_finsetSum Finset.univ fun j _ => hint_ind j) hint_sq
          fun x => ?_
        have hrew : (∑ j : Fin J, Set.indicator {y : ℝ | R_scale sigma j.1 < |y - meanOf D|}
            (fun _ => (R_scale sigma j.1) ^ 2) x) =
            ∑ j : Fin J, if R_scale sigma j.1 < |x - meanOf D|
              then (R_scale sigma j.1) ^ 2 else 0 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          by_cases h : R_scale sigma j.1 < |x - meanOf D| <;> simp [h]
        rw [hrew]
        exact pointwise_shell_k2 hsigma (abs_nonneg _) J
    _ = 2 * ∫ x, |x - meanOf D| ^ (2 : ℝ) ∂D := by
        rw [integral_const_mul]
        congr 1
        refine integral_congr_ae (ae_of_all D fun x => ?_)
        dsimp only
        rw [← rpow_two]
    _ ≤ 2 * sigma ^ (2 : ℝ) :=
        mul_le_mul_of_nonneg_left (hD.integral_central_rpow_le hk2 hsigma) (by norm_num)
    _ = 2 * sigma ^ 2 := by rw [rpow_two]

/-- Universal Markov bound `(R_j)^2 * ℙ(R_j < |X - μ|) ≤ 9216 * σ^2 * 2^((2 - k) * j)`. -/
lemma shell_markov_rpow_le {k lam sigma : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (hD : InMomentClass k lam sigma D) (j : ℕ) :
    (R_scale sigma j) ^ 2 * D.real {x : ℝ | R_scale sigma j < |x - meanOf D|} ≤
      9216 * sigma ^ 2 * (2 : ℝ) ^ ((2 - k) * (j : ℝ)) := by
  have hR_pos := R_scale_pos hsigma j
  have htail := hD.measureReal_abs_sub_gt_le hk hsigma hR_pos
  have hdiv_le : sigma / R_scale sigma j ≤ (2 : ℝ) ^ (-(j : ℝ)) := by
    unfold R_scale
    have h2_pos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    rw [rpow_neg (by norm_num), rpow_natCast]
    have hle : (2 : ℝ) ^ j ≤ 96 * (2 : ℝ) ^ j := by linarith
    have : sigma / (96 * sigma * (2 : ℝ) ^ j) = 1 / (96 * (2 : ℝ) ^ j) := by
      field_simp [hsigma.ne']
    rw [this, one_div]
    exact inv_anti₀ h2_pos hle
  have hk_pow : (sigma / R_scale sigma j) ^ k ≤ (2 : ℝ) ^ (-k * (j : ℝ)) := by
    calc
      (sigma / R_scale sigma j) ^ k ≤ ((2 : ℝ) ^ (-(j : ℝ))) ^ k :=
        rpow_le_rpow (by positivity) hdiv_le (by linarith)
      _ = (2 : ℝ) ^ (-k * (j : ℝ)) := by
        rw [← rpow_mul (by norm_num)]; ring_nf
  have hR_sq : (R_scale sigma j) ^ 2 = 9216 * sigma ^ 2 * (2 : ℝ) ^ (2 * (j : ℝ)) := by
    unfold R_scale
    have hpow : ((2 : ℝ) ^ j) ^ 2 = (2 : ℝ) ^ (2 * (j : ℝ)) := by
      rw [← rpow_natCast ((2 : ℝ) ^ j) 2, ← rpow_natCast 2 j, ← rpow_mul (by norm_num)]
      push_cast; ring_nf
    calc
      (96 * sigma * (2 : ℝ) ^ j) ^ 2 = 9216 * sigma ^ 2 * ((2 : ℝ) ^ j) ^ 2 := by ring
      _ = 9216 * sigma ^ 2 * (2 : ℝ) ^ (2 * (j : ℝ)) := by rw [hpow]
  calc
    (R_scale sigma j) ^ 2 * D.real {x : ℝ | R_scale sigma j < |x - meanOf D|}
        ≤ (R_scale sigma j) ^ 2 * (sigma / R_scale sigma j) ^ k :=
          mul_le_mul_of_nonneg_left htail (sq_nonneg _)
    _ ≤ (9216 * sigma ^ 2 * (2 : ℝ) ^ (2 * (j : ℝ))) * (2 : ℝ) ^ (-k * (j : ℝ)) := by
          rw [hR_sq]
          exact mul_le_mul_of_nonneg_left hk_pow (by positivity)
    _ = 9216 * sigma ^ 2 * ((2 : ℝ) ^ (2 * (j : ℝ)) * (2 : ℝ) ^ (-k * (j : ℝ))) := by ring
    _ = 9216 * sigma ^ 2 * (2 : ℝ) ^ ((2 - k) * (j : ℝ)) := by
          rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf

/-- Regime-adaptive per-shell sample count schedule `mShellSchedule` for `j : Fin J`. -/
def mShellSchedule (k sigma eps : ℝ) (J : ℕ) (j : Fin J) : ℕ :=
  if 2 < k then
    let r := (2 : ℝ) ^ (-(k - 2) / 2)
    Nat.ceil ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1) + 1
  else if k = 2 then
    Nat.ceil (32768 * sigma ^ 2 / eps ^ 2) + 1
  else
    let q := (2 : ℝ) ^ ((2 - k) / 2)
    Nat.ceil ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1)) + 1

lemma mShellSchedule_pos (k sigma eps : ℝ) (J : ℕ) (j : Fin J) :
    0 < mShellSchedule k sigma eps J j := by
  unfold mShellSchedule
  split_ifs <;> exact Nat.succ_pos _

/-- Unified verification across all three `k`-regimes (`2 < k`, `k = 2`, `1 < k < 2`) that
`mShellSchedule` achieves total shell variance factor `≤ eps^2 / 32`. -/
lemma mShellSchedule_var_le {k lam sigma eps : ℝ} {D : Measure ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (heps : 0 < eps) (hD : InMomentClass k lam sigma D) (J : ℕ) :
    (∑ j : Fin J, (512 * (R_scale sigma j.1) ^ 2 / (mShellSchedule k sigma eps J j : ℝ)) *
      D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) ≤ eps ^ 2 / 32 := by
  haveI := hD.isProb
  by_cases hk_gt2 : 2 < k
  · let r := (2 : ℝ) ^ (-(k - 2) / 2)
    have hr_pos : 0 < r := rpow_pos_of_pos (by norm_num) _
    have hr_lt1 : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1mr : 0 < 1 - r := by linarith
    have hterm_le : ∀ j : Fin J,
        (512 * (R_scale sigma j.1) ^ 2 / (mShellSchedule k sigma eps J j : ℝ)) *
          D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} ≤
          (eps ^ 2 / 32) * (1 - r) * r ^ j.1 := by
      intro j
      have hm_ge : (150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1 ≤
          (mShellSchedule k sigma eps J j : ℝ) := by
        unfold mShellSchedule
        rw [if_pos hk_gt2]
        push_cast
        linarith [Nat.le_ceil ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1)]
      have hm_pos : (0 : ℝ) < mShellSchedule k sigma eps J j :=
        Nat.cast_pos.mpr (mShellSchedule_pos k sigma eps J j)
      have hr2 : (2 : ℝ) ^ ((2 - k) * (j.1 : ℝ)) = r ^ j.1 * r ^ j.1 := by
        have : r ^ j.1 * r ^ j.1 = r ^ ((2 * j.1 : ℕ) : ℝ) := by
          rw [rpow_natCast, show 2 * j.1 = j.1 + j.1 by omega, pow_add]
        rw [this]
        dsimp [r]
        rw [← rpow_mul (by norm_num)]
        push_cast; ring_nf
      have hmarkov := shell_markov_rpow_le hk hsigma hD j.1
      rw [hr2] at hmarkov
      rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
      calc
        512 * (R_scale sigma j.1) ^ 2 * D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}
            ≤ 512 * (9216 * sigma ^ 2 * (r ^ j.1 * r ^ j.1)) := by linarith
        _ = (eps ^ 2 / 32) * (1 - r) * r ^ j.1 *
              ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1) := by
              field_simp [h1mr.ne', heps.ne']
              ring
        _ ≤ (eps ^ 2 / 32) * (1 - r) * r ^ j.1 * (mShellSchedule k sigma eps J j : ℝ) :=
              mul_le_mul_of_nonneg_left hm_ge (by positivity)
    calc
      _ ≤ ∑ j : Fin J, (eps ^ 2 / 32) * (1 - r) * r ^ j.1 :=
          Finset.sum_le_sum fun j _ => hterm_le j
      _ = (eps ^ 2 / 32) * (1 - r) * ∑ j : Fin J, r ^ j.1 := by rw [← Finset.mul_sum]
      _ ≤ (eps ^ 2 / 32) * (1 - r) * (1 / (1 - r)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr_pos.le hr_lt1 J) (by positivity)
      _ = eps ^ 2 / 32 := by field_simp [h1mr.ne']
  · by_cases hk_eq2 : k = 2
    · subst hk_eq2
      let m0 : ℕ := Nat.ceil (32768 * sigma ^ 2 / eps ^ 2) + 1
      have hm_eq : ∀ j : Fin J, mShellSchedule 2 sigma eps J j = m0 := by
        intro j; unfold mShellSchedule; simp [m0]
      simp_rw [hm_eq]
      have hm0_pos : (0 : ℝ) < m0 := by dsimp [m0]; positivity
      have hm0_ge : 32768 * sigma ^ 2 / eps ^ 2 ≤ (m0 : ℝ) := by
        dsimp [m0]; push_cast; linarith [Nat.le_ceil (32768 * sigma ^ 2 / eps ^ 2)]
      have hrew : (∑ j : Fin J, (512 * (R_scale sigma j.1) ^ 2 / (m0 : ℝ)) *
          D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}) =
          (512 / (m0 : ℝ)) * ∑ j : Fin J, (R_scale sigma j.1) ^ 2 *
            D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      calc
        (512 / (m0 : ℝ)) * ∑ j : Fin J, (R_scale sigma j.1) ^ 2 *
            D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}
            ≤ (512 / (m0 : ℝ)) * (2 * sigma ^ 2) :=
              mul_le_mul_of_nonneg_left (sum_R_scale_sq_tail_k2_le hsigma hD J) (by positivity)
        _ = 1024 * sigma ^ 2 / (m0 : ℝ) := by ring
        _ ≤ eps ^ 2 / 32 := by
              rw [div_le_iff₀ hm0_pos]
              have hmul := (div_le_iff₀ (sq_pos_of_pos heps)).mp hm0_ge
              nlinarith
    · have hk_lt2 : k < 2 := lt_of_le_of_ne (le_of_not_gt hk_gt2) hk_eq2
      let q := (2 : ℝ) ^ ((2 - k) / 2)
      have hq_gt1 : 1 < q := one_lt_rpow (by norm_num) (by linarith)
      have hq_pos : 0 < q := by linarith
      have hqi_pos : 0 < q⁻¹ := inv_pos.mpr hq_pos
      have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      have h1mqi : 0 < 1 - q⁻¹ := by linarith
      have hterm_le : ∀ j : Fin J,
          (512 * (R_scale sigma j.1) ^ 2 / (mShellSchedule k sigma eps J j : ℝ)) *
            D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|} ≤
            (eps ^ 2 / 32) * (1 - q⁻¹) * (q⁻¹) ^ (J - 1 - j.1) := by
        intro j
        have hm_ge : (150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1) ≤
            (mShellSchedule k sigma eps J j : ℝ) := by
          unfold mShellSchedule
          rw [if_neg hk_gt2, if_neg hk_eq2]
          push_cast
          linarith [Nat.le_ceil ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1))]
        have hm_pos : (0 : ℝ) < mShellSchedule k sigma eps J j :=
          Nat.cast_pos.mpr (mShellSchedule_pos k sigma eps J j)
        have hq2 : (2 : ℝ) ^ ((2 - k) * (j.1 : ℝ)) = q ^ (2 * j.1) := by
          dsimp [q]
          rw [← rpow_natCast ((2 : ℝ) ^ ((2 - k) / 2)) (2 * j.1), ← rpow_mul (by norm_num)]
          push_cast; ring_nf
        have hpow_rel : q ^ (2 * j.1) ≤ q ^ (J + j.1) * (q⁻¹) ^ (J - 1 - j.1) := by
          have hexp : J + j.1 = 2 * j.1 + (J - 1 - j.1) + 1 := by omega
          rw [hexp, pow_add, pow_add, pow_one]
          have hcancel : q ^ (J - 1 - j.1) * (q⁻¹) ^ (J - 1 - j.1) = 1 := by
            rw [← mul_pow, mul_inv_cancel₀ hq_pos.ne', one_pow]
          calc
            q ^ (2 * j.1) = q ^ (2 * j.1) * (q ^ (J - 1 - j.1) * (q⁻¹) ^ (J - 1 - j.1)) := by
                rw [hcancel, mul_one]
            _ ≤ q ^ (2 * j.1) * q ^ (J - 1 - j.1) * q * (q⁻¹) ^ (J - 1 - j.1) := by
                have hbase_pos : 0 ≤ q ^ (2 * j.1) * q ^ (J - 1 - j.1) * (q⁻¹) ^ (J - 1 - j.1) := by
                  positivity
                nlinarith
        have hmarkov := shell_markov_rpow_le hk hsigma hD j.1
        rw [hq2] at hmarkov
        rw [div_mul_eq_mul_div, div_le_iff₀ hm_pos]
        calc
          512 * (R_scale sigma j.1) ^ 2 * D.real {x : ℝ | R_scale sigma j.1 < |x - meanOf D|}
              ≤ 512 * (9216 * sigma ^ 2 * q ^ (2 * j.1)) := by linarith
          _ ≤ 512 * (9216 * sigma ^ 2 * (q ^ (J + j.1) * (q⁻¹) ^ (J - 1 - j.1))) := by
                gcongr
          _ = (eps ^ 2 / 32) * (1 - q⁻¹) * (q⁻¹) ^ (J - 1 - j.1) *
                ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1)) := by
                field_simp [h1mqi.ne', heps.ne']
                ring
          _ ≤ (eps ^ 2 / 32) * (1 - q⁻¹) * (q⁻¹) ^ (J - 1 - j.1) *
                (mShellSchedule k sigma eps J j : ℝ) :=
                mul_le_mul_of_nonneg_left hm_ge (by positivity)
      calc
        _ ≤ ∑ j : Fin J, (eps ^ 2 / 32) * (1 - q⁻¹) * (q⁻¹) ^ (J - 1 - j.1) :=
            Finset.sum_le_sum fun j _ => hterm_le j
        _ = (eps ^ 2 / 32) * (1 - q⁻¹) * ∑ j : Fin J, (q⁻¹) ^ (J - 1 - j.1) := by
            rw [← Finset.mul_sum]
        _ = (eps ^ 2 / 32) * (1 - q⁻¹) * ∑ j : Fin J, (q⁻¹) ^ j.1 := by
            rw [geom_sum_rev_eq]
        _ ≤ (eps ^ 2 / 32) * (1 - q⁻¹) * (1 / (1 - q⁻¹)) :=
            mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hqi_pos.le hqi_lt1 J) (by positivity)
        _ = eps ^ 2 / 32 := by field_simp [h1mqi.ne']

/-- Reusable bridge converting any finite semantic-indexed 1-bit query/decoder on `TotalIdx` into a
standard `NonAdaptiveOneBitProtocol n` along an index equivalence `e : TotalIdx ≃ Fin n`. -/
noncomputable def protoOfSemantic {TotalIdx : Type} [Fintype TotalIdx]
    {numBins R_max K_grid n : ℕ} (hK : 0 < K_grid) (e : TotalIdx ≃ Fin n)
    (qSem : TotalIdx → StepRand numBins R_max K_grid → Set ℝ)
    (hqSem : ∀ idx ω, MeasurableSet (qSem idx ω))
    (decSem : (TotalIdx → StepRand numBins R_max K_grid) → (TotalIdx → Bool) → ℝ) :
    NonAdaptiveOneBitProtocol n := by
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  exact
    { Ω := Fin n → StepRand numBins R_max K_grid
      instMeas := inferInstance
      P := Measure.pi fun _ : Fin n => unifMeasure (StepRand numBins R_max K_grid)
      isProb := inferInstance
      query := fun ωs t => qSem (e.symm t) (ωs t)
      measurable_query_set := fun ωs t => hqSem (e.symm t) (ωs t)
      measurable_bit := by
        intro t s hs
        let Ωn := Fin n → StepRand numBins R_max K_grid
        have : (fun p : Ωn × ℝ => memBool (qSem (e.symm t) (p.1 t)) p.2) ⁻¹' s =
            ⋃ ωs : Ωn, ({ωs} : Set Ωn) ×ˢ (memBool (qSem (e.symm t) (ωs t)) ⁻¹' s) := by
          ext ⟨ωs, x⟩; simp
        rw [this]
        exact MeasurableSet.iUnion fun ωs =>
          (MeasurableSet.singleton ωs).prod (measurable_memBool (hqSem (e.symm t) (ωs t)) hs)
      decode := fun ωs ys => decSem (fun idx => ωs (e idx)) (fun idx => ys (e idx))
      measurable_decode := Measurable.of_discrete }

lemma protoOfSemantic_err_eq {TotalIdx : Type} [Fintype TotalIdx]
    {numBins R_max K_grid n : ℕ} (hK : 0 < K_grid) (e : TotalIdx ≃ Fin n)
    (qSem : TotalIdx → StepRand numBins R_max K_grid → Set ℝ)
    (hqSem : ∀ idx ω, MeasurableSet (qSem idx ω))
    (decSem : (TotalIdx → StepRand numBins R_max K_grid) → (TotalIdx → Bool) → ℝ)
    (D : Measure ℝ) [IsProbabilityMeasure D] (eps : ℝ) :
    let proto := protoOfSemantic hK e qSem hqSem decSem
    letI : MeasurableSpace proto.Ω := proto.instMeas
    (proto.P.prod (Measure.pi fun _ : Fin n => D))
      {p : proto.Ω × (Fin n → ℝ) | eps < |proto.estimate p.1 p.2 - meanOf D|} =
    (Measure.pi fun _ : TotalIdx => (unifMeasure (StepRand numBins R_max K_grid)).prod D)
      {z : TotalIdx → StepRand numBins R_max K_grid × ℝ |
        eps < |decSem (fun idx => (z idx).1)
          (fun idx => memBool (qSem idx (z idx).1) (z idx).2) - meanOf D|} := by
  intro proto
  letI : MeasurableSpace proto.Ω := proto.instMeas
  haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK⟩⟩
  haveI := isProbabilityMeasure_unifMeasure (StepRand numBins R_max K_grid)
  let Ω₀ := StepRand numBins R_max K_grid
  let ν := (unifMeasure Ω₀).prod D
  have mp1 := (measurePreserving_arrowProdEquivProdArrow Ω₀ ℝ (Fin n)
    (fun _ => unifMeasure Ω₀) (fun _ => D)).symm
  have mp2 := (measurePreserving_piCongrLeft (fun _ : Fin n => ν) e).symm
  have mp := mp2.comp mp1
  let E_sem : Set (TotalIdx → Ω₀ × ℝ) :=
    {z | eps < |decSem (fun idx => (z idx).1)
      (fun idx => memBool (qSem idx (z idx).1) (z idx).2) - meanOf D|}
  have hE_meas : MeasurableSet E_sem :=
    measurableSet_lt measurable_const
      (((measurable_of_stepRand_transcript hqSem decSem).sub_const _).norm)
  have hpre : (((MeasurableEquiv.piCongrLeft (fun _ : Fin n => Ω₀ × ℝ) e).symm ∘
      (MeasurableEquiv.arrowProdEquivProdArrow Ω₀ ℝ (Fin n)).symm) ⁻¹' E_sem) =
      {p : proto.Ω × (Fin n → ℝ) | eps < |proto.estimate p.1 p.2 - meanOf D|} := by
    ext ⟨ωs, xs⟩
    simp only [Set.mem_preimage, Function.comp_apply, Set.mem_setOf_eq, E_sem]
    have hidx : ∀ idx : TotalIdx,
        ((MeasurableEquiv.piCongrLeft (fun _ : Fin n => Ω₀ × ℝ) e).symm
          ((MeasurableEquiv.arrowProdEquivProdArrow Ω₀ ℝ (Fin n)).symm (ωs, xs)) idx) =
        (ωs (e idx), xs (e idx)) := fun idx => rfl
    simp_rw [hidx]
    change eps < |decSem (fun idx => ωs (e idx))
        (fun idx => memBool (qSem idx (ωs (e idx))) (xs (e idx))) - meanOf D| ↔
      eps < |decSem (fun idx => ωs (e idx))
        (fun idx => memBool (qSem (e.symm (e idx)) (ωs (e idx))) (xs (e idx))) - meanOf D|
    simp_rw [e.symm_apply_apply]
  change (proto.P.prod (Measure.pi fun _ : Fin n => D))
    {p : proto.Ω × (Fin n → ℝ) | eps < |proto.estimate p.1 p.2 - meanOf D|} = _
  rw [← hpre]
  exact mp.measure_preimage hE_meas.nullMeasurableSet

/-- Elementary logarithm lower bound `1 / 2 ≤ log x` for `2 ≤ x`. -/
lemma half_le_log_of_two_le {x : ℝ} (hx : 2 ≤ x) : 1 / 2 ≤ Real.log x := by
  have hx_pos : 0 < x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos hx_pos
  have hinv : x⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hx
  linarith

/-- Refinement core factor `refCore(k, σ, ε)` appearing inside `minimaxRate`. -/
noncomputable def refCore (k sigma eps : ℝ) : ℝ :=
  if 2 < k then
    sigma ^ 2 / eps ^ 2
  else if k = 2 then
    (sigma ^ 2 / eps ^ 2) * Real.log (sigma / eps)
  else
    (sigma / eps) ^ (k / (k - 1))

lemma minimaxRate_eq_add_refCore (k lam sigma eps delta : ℝ) :
    minimaxRate k lam sigma eps delta =
      Real.log (lam / sigma) + refCore k sigma eps * Real.log (1 / delta) := by
  unfold minimaxRate refCore
  split_ifs <;> ring

lemma refCore_dominates {k sigma eps : ℝ} (hk : 1 < k) (hsigma : 0 < sigma)
    (heps : 0 < eps) (heps_le : eps ≤ (1 / 4) * sigma) :
    1 ≤ refCore k sigma eps ∧
      Real.log (sigma / eps) ≤ refCore k sigma eps ∧
      sigma ^ 2 / eps ^ 2 ≤ 2 * refCore k sigma eps := by
  let u := sigma / eps
  have hu_ge4 : 4 ≤ u := by
    dsimp [u]; rw [le_div_iff₀ heps]; linarith
  have hu_pos : 0 < u := by linarith
  have hu_ge1 : 1 ≤ u := by linarith
  have hlog_ge : 1 / 2 ≤ Real.log u := half_le_log_of_two_le (by linarith)
  have hlog_le_u : Real.log u ≤ u := by linarith [Real.log_le_sub_one_of_pos hu_pos]
  have hu_le_sq : u ≤ u ^ 2 := by nlinarith
  have hsq_eq : sigma ^ 2 / eps ^ 2 = u ^ 2 := by dsimp [u]; ring
  unfold refCore
  by_cases hk_gt2 : 2 < k
  · rw [if_pos hk_gt2, hsq_eq]
    exact ⟨by nlinarith, by linarith, by nlinarith⟩
  · rw [if_neg hk_gt2]
    by_cases hk_eq2 : k = 2
    · rw [if_pos hk_eq2, hsq_eq]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · rw [if_neg hk_eq2, hsq_eq]
      have hk_lt2 : k < 2 := lt_of_le_of_ne (le_of_not_gt hk_gt2) hk_eq2
      have hk1 : 0 < k - 1 := by linarith
      have hexp_ge2 : 2 ≤ k / (k - 1) := by
        rw [le_div_iff₀ hk1]; linarith
      have hpow_ge : u ^ (2 : ℝ) ≤ u ^ (k / (k - 1)) :=
        rpow_le_rpow_of_exponent_le hu_ge1 hexp_ge2
      rw [rpow_two] at hpow_ge
      exact ⟨by nlinarith, by linarith, by linarith⟩

/-- Explicit per-group sample constant `grpCardConst(k) > 0` depending only on `k`. -/
noncomputable def grpShellConst (k : ℝ) : ℝ :=
  if 2 < k then
    let r := (2 : ℝ) ^ (-(k - 2) / 2)
    48 * ((150994944 / (1 - r)) / (1 - r) * 2 + 2 * (30 / (k - 1) + 2))
  else if k = 2 then
    48 * 32 * 65540
  else
    let q := (2 : ℝ) ^ ((2 - k) / 2)
    48 * ((150994944 / (1 - q⁻¹)) / (q - 1) *
      (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) + 2 * (30 / (k - 1) + 2))

noncomputable def grpCardConst (k : ℝ) : ℝ :=
  754974752 + grpShellConst k

/-- Explicit constant `C_k > 0` for the non-adaptive 1-bit minimax sample complexity bound. -/
noncomputable def protocolConst (k : ℝ) : ℝ :=
  30 * grpCardConst k + 800

lemma grpCardConst_pos {k : ℝ} (hk : 1 < k) : 0 < grpCardConst k := by
  have hk1 : 0 < k - 1 := by linarith
  unfold grpCardConst grpShellConst
  by_cases hk_gt2 : 2 < k
  · rw [if_pos hk_gt2]
    dsimp only
    have hr_lt1 : (2 : ℝ) ^ (-(k - 2) / 2) < 1 :=
      rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have h1mr : 0 < 1 - (2 : ℝ) ^ (-(k - 2) / 2) := by linarith
    positivity
  · rw [if_neg hk_gt2]
    by_cases hk_eq2 : k = 2
    · rw [if_pos hk_eq2]; norm_num
    · rw [if_neg hk_eq2]
      dsimp only
      have hk_lt2 : k < 2 := lt_of_le_of_ne (le_of_not_gt hk_gt2) hk_eq2
      have hq_gt1 : 1 < (2 : ℝ) ^ ((2 - k) / 2) := one_lt_rpow (by norm_num) (by linarith)
      have hq1 : 0 < (2 : ℝ) ^ ((2 - k) / 2) - 1 := by linarith
      have hqi_lt1 : ((2 : ℝ) ^ ((2 - k) / 2))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
      have h1mqi : 0 < 1 - ((2 : ℝ) ^ ((2 - k) / 2))⁻¹ := by linarith
      positivity

lemma protocolConst_pos {k : ℝ} (hk : 1 < k) : 0 < protocolConst k := by
  unfold protocolConst
  have := grpCardConst_pos hk
  positivity

/-- Group cardinality bound `(card (GrpIdx J m_base mShellSchedule) : ℝ) ≤ grpCardConst k * refCore(k, σ, ε)`. -/
lemma card_grpIdx_le_refCore {k sigma eps : ℝ} (hk : 1 < k) (hsigma : 0 < sigma)
    (heps : 0 < eps) (heps_le : eps ≤ (1 / 4) * sigma)
    {J m_base : ℕ}
    (hJ_def : J = Nat.ceil (Real.log ((8 * sigma / eps) ^ (1 / (k - 1))) / Real.log 2))
    (hm_base_def : m_base = Nat.ceil (23592960 * sigma ^ 2 / eps ^ 2) + 1) :
    (Fintype.card (GrpIdx J m_base (mShellSchedule k sigma eps J)) : ℝ) ≤
      grpCardConst k * refCore k sigma eps := by
  obtain ⟨href_ge1, hlog_le_ref, hsq_le_ref⟩ := refCore_dominates hk hsigma heps heps_le
  have hk1 : 0 < k - 1 := by linarith
  let u := sigma / eps
  have hu_ge4 : 4 ≤ u := by dsimp [u]; rw [le_div_iff₀ heps]; linarith
  have hu_pos : 0 < u := by linarith
  have hlog2_ge : 1 / 2 ≤ Real.log 2 := half_le_log_of_two_le (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hlog_u_ge : 1 / 2 ≤ Real.log u := half_le_log_of_two_le (by linarith)
  let target_J := (8 * sigma / eps) ^ (1 / (k - 1))
  have h8u_eq : 8 * sigma / eps = 8 * u := by dsimp [u]; ring
  have h8u_gt1 : 1 < 8 * sigma / eps := by rw [h8u_eq]; linarith
  have htarget_gt1 : 1 < target_J := one_lt_rpow h8u_gt1 (by positivity)
  have hlog_t_pos : 0 < Real.log target_J := Real.log_pos htarget_gt1
  have hJ_lt : (J : ℝ) < Real.log target_J / Real.log 2 + 1 := by
    rw [hJ_def]
    exact Nat.ceil_lt_add_one (div_nonneg hlog_t_pos.le hlog2_pos.le)
  have h2J_le : (2 : ℝ) ^ J ≤ 2 * target_J := by
    have hmul := mul_lt_mul_of_pos_right hJ_lt hlog2_pos
    rw [add_mul, div_mul_cancel₀ _ hlog2_pos.ne', one_mul] at hmul
    have hpow_log : (J : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ J) := (Real.log_pow 2 J).symm
    have hprod_log : Real.log target_J + Real.log 2 = Real.log (2 * target_J) := by
      rw [mul_comm, Real.log_mul (by linarith) (by norm_num)]
    rw [hpow_log, hprod_log] at hmul
    exact (Real.log_lt_log_iff (by positivity) (by linarith)).mp hmul |>.le
  have hJ_log_le : (J : ℝ) ≤ (30 / (k - 1) + 2) * Real.log u := by
    have hlog_t_eq : Real.log target_J = (1 / (k - 1)) * (Real.log 8 + Real.log u) := by
      dsimp [target_J]
      rw [Real.log_rpow (by linarith), h8u_eq, Real.log_mul (by norm_num) hu_pos.ne']
    have hlog8_le : Real.log 8 ≤ 7 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)]
    have hlog_t_le : Real.log target_J ≤ (15 / (k - 1)) * Real.log u := by
      rw [hlog_t_eq]
      have : Real.log 8 + Real.log u ≤ 15 * Real.log u := by linarith only [hlog8_le, hlog_u_ge]
      calc
        (1 / (k - 1)) * (Real.log 8 + Real.log u)
            ≤ (1 / (k - 1)) * (15 * Real.log u) := mul_le_mul_of_nonneg_left this (by positivity)
        _ = (15 / (k - 1)) * Real.log u := by ring
    have hdiv_le : Real.log target_J / Real.log 2 ≤ (30 / (k - 1)) * Real.log u := by
      rw [div_le_iff₀ hlog2_pos]
      have hpos : 0 ≤ (15 / (k - 1)) * Real.log u := by positivity
      have hmul_log2 : (15 / (k - 1)) * Real.log u ≤
          (30 / (k - 1)) * Real.log u * Real.log 2 := by
        have h1 := mul_le_mul_of_nonneg_left hlog2_ge hpos
        have h2 : (15 / (k - 1)) * Real.log u =
            2 * ((15 / (k - 1)) * Real.log u * (1 / 2)) := by ring
        have h3 : (30 / (k - 1)) * Real.log u * Real.log 2 =
            2 * ((15 / (k - 1)) * Real.log u * Real.log 2) := by ring
        linarith only [h1, h2, h3]
      linarith only [hlog_t_le, hmul_log2]
    linarith only [hJ_lt, hdiv_le, hlog_u_ge]
  have hcard_eq : (Fintype.card (GrpIdx J m_base (mShellSchedule k sigma eps J)) : ℝ) =
      16 * (m_base : ℝ) + 48 * ∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ) := by
    simp only [GrpIdx, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool]
    push_cast
    rw [Finset.mul_sum]
    ring_nf
  have hm_base_le : 16 * (m_base : ℝ) ≤ 754974752 * refCore k sigma eps := by
    have hceil_lt : (Nat.ceil (23592960 * sigma ^ 2 / eps ^ 2) : ℝ) <
        23592960 * (sigma ^ 2 / eps ^ 2) + 1 := by
      have hcl := Nat.ceil_lt_add_one (show 0 ≤ 23592960 * sigma ^ 2 / eps ^ 2 by positivity)
      have heq_div : 23592960 * sigma ^ 2 / eps ^ 2 = 23592960 * (sigma ^ 2 / eps ^ 2) := by ring
      linarith only [hcl, heq_div]
    have hmb : (m_base : ℝ) < 23592960 * (sigma ^ 2 / eps ^ 2) + 2 := by
      rw [hm_base_def, Nat.cast_add, Nat.cast_one]
      linarith only [hceil_lt]
    nlinarith only [hmb, hsq_le_ref, href_ge1]
  rw [hcard_eq]
  unfold grpCardConst
  have hshell_bound :
      48 * (∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ)) ≤
        grpShellConst k * refCore k sigma eps := by
    unfold grpShellConst
    by_cases hk_gt2 : 2 < k
    · rw [if_pos hk_gt2]
      dsimp only
      let r := (2 : ℝ) ^ (-(k - 2) / 2)
      have hr_pos : 0 < r := rpow_pos_of_pos (by norm_num) _
      have hr_lt1 : r < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
      have h1mr : 0 < 1 - r := by linarith
      have hms_le : ∀ j : Fin J, (mShellSchedule k sigma eps J j : ℝ) ≤
          (150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1 + 2 := by
        intro j
        unfold mShellSchedule
        rw [if_pos hk_gt2]
        push_cast
        linarith [Nat.ceil_lt_add_one
          (show 0 ≤ (150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1 by positivity)]
      have hsum_le : (∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ)) ≤
          ((150994944 / (1 - r)) / (1 - r)) * (sigma ^ 2 / eps ^ 2) + 2 * (J : ℝ) := by
        calc
          _ ≤ ∑ j : Fin J, ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2) * r ^ j.1 + 2) :=
              Finset.sum_le_sum fun j _ => hms_le j
          _ = ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2)) * (∑ j : Fin J, r ^ j.1) +
                2 * (J : ℝ) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                Fintype.card_fin, nsmul_eq_mul]
              ring
          _ ≤ ((150994944 / (1 - r)) * (sigma ^ 2 / eps ^ 2)) * (1 / (1 - r)) + 2 * (J : ℝ) := by
              have hgeom := geom_sum_le_inv_one_sub hr_pos.le hr_lt1 J
              gcongr
          _ = ((150994944 / (1 - r)) / (1 - r)) * (sigma ^ 2 / eps ^ 2) + 2 * (J : ℝ) := by ring
      have hJ_ref : (J : ℝ) ≤ (30 / (k - 1) + 2) * refCore k sigma eps :=
        hJ_log_le.trans (mul_le_mul_of_nonneg_left hlog_le_ref (by positivity))
      have hA_le : ((150994944 / (1 - r)) / (1 - r)) * (sigma ^ 2 / eps ^ 2) ≤
          ((150994944 / (1 - r)) / (1 - r)) * (2 * refCore k sigma eps) :=
        mul_le_mul_of_nonneg_left hsq_le_ref (by positivity)
      change 48 * ∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ) ≤
        (48 * ((150994944 / (1 - r)) / (1 - r) * 2 + 2 * (30 / (k - 1) + 2))) *
          refCore k sigma eps
      linarith only [hsum_le, hJ_ref, hA_le]
    · rw [if_neg hk_gt2]
      by_cases hk_eq2 : k = 2
      · rw [if_pos hk_eq2]
        subst hk_eq2
        have hms_le : ∀ j : Fin J, (mShellSchedule 2 sigma eps J j : ℝ) ≤
            32768 * (sigma ^ 2 / eps ^ 2) + 2 := by
          intro j
          unfold mShellSchedule
          simp only [lt_self_iff_false, ↓reduceIte]
          push_cast
          have hcl := Nat.ceil_lt_add_one (show 0 ≤ 32768 * sigma ^ 2 / eps ^ 2 by positivity)
          have heq_d : 32768 * sigma ^ 2 / eps ^ 2 = 32768 * (sigma ^ 2 / eps ^ 2) := by ring
          linarith only [hcl, heq_d]
        have hsq_ge1 : 1 ≤ sigma ^ 2 / eps ^ 2 := by
          have hsq : sigma ^ 2 / eps ^ 2 = u ^ 2 := by dsimp [u]; ring
          nlinarith only [hsq, hu_ge4]
        have hsum_le : (∑ j : Fin J, (mShellSchedule 2 sigma eps J j : ℝ)) ≤
            (J : ℝ) * (65540 * (sigma ^ 2 / eps ^ 2)) := by
          calc
            _ ≤ ∑ _j : Fin J, (32768 * (sigma ^ 2 / eps ^ 2) + 2) :=
                Finset.sum_le_sum fun j _ => hms_le j
            _ = (J : ℝ) * (32768 * (sigma ^ 2 / eps ^ 2) + 2) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            _ ≤ (J : ℝ) * (65540 * (sigma ^ 2 / eps ^ 2)) :=
                mul_le_mul_of_nonneg_left (by linarith only [hsq_ge1]) (Nat.cast_nonneg J)
        have hJ_32 : (J : ℝ) ≤ 32 * Real.log u := by
          simpa [show (30 : ℝ) / (2 - 1) + 2 = 32 by norm_num] using hJ_log_le
        have href2 : refCore 2 sigma eps = (sigma ^ 2 / eps ^ 2) * Real.log u := by
          unfold refCore; simp [u]
        rw [href2]
        calc
          48 * ∑ j : Fin J, (mShellSchedule 2 sigma eps J j : ℝ)
              ≤ 48 * ((J : ℝ) * (65540 * (sigma ^ 2 / eps ^ 2))) := by linarith only [hsum_le]
          _ ≤ 48 * ((32 * Real.log u) * (65540 * (sigma ^ 2 / eps ^ 2))) := by gcongr
          _ = (48 * 32 * 65540) * ((sigma ^ 2 / eps ^ 2) * Real.log u) := by ring
      · rw [if_neg hk_eq2]
        dsimp only
        have hk_lt2 : k < 2 := lt_of_le_of_ne (le_of_not_gt hk_gt2) hk_eq2
        let q := (2 : ℝ) ^ ((2 - k) / 2)
        have hq_gt1 : 1 < q := one_lt_rpow (by norm_num) (by linarith)
        have hq_pos : 0 < q := by linarith
        have hq1 : 0 < q - 1 := by linarith
        have hqi_lt1 : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1
        have h1mqi : 0 < 1 - q⁻¹ := by linarith
        have hms_le : ∀ j : Fin J, (mShellSchedule k sigma eps J j : ℝ) ≤
            (150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1) + 2 := by
          intro j
          unfold mShellSchedule
          rw [if_neg hk_gt2, if_neg hk_eq2]
          push_cast
          linarith [Nat.ceil_lt_add_one
            (show 0 ≤ (150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1) by positivity)]
        have hq2J_le : q ^ J * (q ^ J / (q - 1)) ≤
            ((2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) / (q - 1)) * u ^ ((2 - k) / (k - 1)) := by
          have hq2_eq : q ^ J * q ^ J = ((2 : ℝ) ^ J) ^ (2 - k) := by
            dsimp [q]
            rw [← pow_add, ← rpow_natCast ((2 : ℝ) ^ ((2 - k) / 2)) (J + J),
              ← rpow_mul (by norm_num), ← rpow_natCast 2 J, ← rpow_mul (by norm_num)]
            push_cast; ring_nf
          have hpow_le : ((2 : ℝ) ^ J) ^ (2 - k) ≤ (2 * target_J) ^ (2 - k) :=
            rpow_le_rpow (by positivity) h2J_le (by linarith)
          have htarget_split : (2 * target_J) ^ (2 - k) =
              (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) * u ^ ((2 - k) / (k - 1)) := by
            have ht : target_J = (8 : ℝ) ^ (1 / (k - 1)) * u ^ (1 / (k - 1)) := by
              dsimp [target_J]
              rw [h8u_eq, mul_rpow (by norm_num) hu_pos.le]
            rw [ht, ← mul_assoc, mul_rpow (by positivity) (by positivity),
              ← rpow_mul hu_pos.le]
            ring_nf
          calc
            q ^ J * (q ^ J / (q - 1)) = ((q ^ J * q ^ J) / (q - 1)) := by ring
            _ = ((2 : ℝ) ^ J) ^ (2 - k) / (q - 1) := by rw [hq2_eq]
            _ ≤ (2 * target_J) ^ (2 - k) / (q - 1) :=
                div_le_div_of_nonneg_right hpow_le hq1.le
            _ = ((2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) / (q - 1)) * u ^ ((2 - k) / (k - 1)) := by
                rw [htarget_split]; ring
        have hu_prod : (sigma ^ 2 / eps ^ 2) * u ^ ((2 - k) / (k - 1)) = refCore k sigma eps := by
          unfold refCore
          rw [if_neg hk_gt2, if_neg hk_eq2]
          have hsq : sigma ^ 2 / eps ^ 2 = u ^ (2 : ℝ) := by rw [rpow_two]; dsimp [u]; ring
          rw [hsq, ← rpow_add hu_pos]
          congr 1
          field_simp [hk1.ne']
          ring
        have hsum_le : (∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ)) ≤
            ((150994944 / (1 - q⁻¹)) / (q - 1) * (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k)) *
              refCore k sigma eps + 2 * (J : ℝ) := by
          calc
            _ ≤ ∑ j : Fin J, ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2) * q ^ (J + j.1) + 2) :=
                Finset.sum_le_sum fun j _ => hms_le j
            _ = ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2)) *
                  (q ^ J * ∑ j : Fin J, q ^ j.1) + 2 * (J : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                congr 1
                rw [Finset.mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [pow_add]; ring
            _ ≤ ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2)) *
                  (q ^ J * (q ^ J / (q - 1))) + 2 * (J : ℝ) := by
                have hgeom := geom_sum_gt_one_le hq_gt1 J
                gcongr
            _ ≤ ((150994944 / (1 - q⁻¹)) * (sigma ^ 2 / eps ^ 2)) *
                  (((2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) / (q - 1)) * u ^ ((2 - k) / (k - 1))) +
                  2 * (J : ℝ) := by
                gcongr
            _ = ((150994944 / (1 - q⁻¹)) / (q - 1) * (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k)) *
                  ((sigma ^ 2 / eps ^ 2) * u ^ ((2 - k) / (k - 1))) + 2 * (J : ℝ) := by ring
            _ = ((150994944 / (1 - q⁻¹)) / (q - 1) * (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k)) *
                  refCore k sigma eps + 2 * (J : ℝ) := by rw [hu_prod]
        have hJ_ref : (J : ℝ) ≤ (30 / (k - 1) + 2) * refCore k sigma eps :=
          hJ_log_le.trans (mul_le_mul_of_nonneg_left hlog_le_ref (by positivity))
        change 48 * ∑ j : Fin J, (mShellSchedule k sigma eps J j : ℝ) ≤
          (48 * ((150994944 / (1 - q⁻¹)) / (q - 1) *
            (2 * (8 : ℝ) ^ (1 / (k - 1))) ^ (2 - k) + 2 * (30 / (k - 1) + 2))) *
            refCore k sigma eps
        linarith only [hsum_le, hJ_ref]
  linarith only [hm_base_le, hshell_bound]

/-- Stage 1 sample complexity bound when `24 * sigma < lam`. -/
lemma stage1_sample_bound {k lam sigma eps delta : ℝ}
    (hk : 1 < k) (hsigma : 0 < sigma) (heps : 0 < eps) (heps_le : eps ≤ (1 / 4) * sigma)
    (hdelta : 0 < delta) (hdelta_lt : delta < 1 / 2) (hlam_gt : 24 * sigma < lam)
    {M_half L : ℕ}
    (hM_def : M_half = Nat.ceil (lam / (48 * sigma)) + 1)
    (hL_def : L = Nat.ceil (32 * Real.log (4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta)) + 1) :
    3 * (L : ℝ) ≤
      96 * Real.log (lam / sigma) + 700 * (refCore k sigma eps * Real.log (1 / delta)) := by
  have hlam_pos : 0 < lam := by linarith
  obtain ⟨href_ge1, _, _⟩ := refCore_dominates hk hsigma heps heps_le
  have h1d_ge2 : 2 ≤ 1 / delta := by rw [le_div_iff₀ hdelta]; linarith
  have hlog_1d : 1 / 2 ≤ Real.log (1 / delta) := half_le_log_of_two_le h1d_ge2
  have hlog_1d_pos : 0 < Real.log (1 / delta) := by linarith
  have hNbins_le : ((2 * M_half + 1 : ℕ) : ℝ) ≤ lam / sigma := by
    have hceil : (Nat.ceil (lam / (48 * sigma)) : ℝ) < lam / (48 * sigma) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hM_lt : (M_half : ℝ) < (lam / sigma) / 48 + 2 := by
      rw [hM_def]; push_cast
      have hdiv48 : lam / (48 * sigma) = (lam / sigma) / 48 := by ring
      linarith only [hceil, hdiv48]
    have hu_gt24 : 24 < lam / sigma := (lt_div_iff₀ hsigma).mpr hlam_gt
    have hcast_N : ((2 * M_half + 1 : ℕ) : ℝ) = 2 * (M_half : ℝ) + 1 := by push_cast; ring
    linarith only [hM_lt, hu_gt24, hcast_N]
  have harg_ge1 : 1 ≤ 4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta := by
    have hN1 : (1 : ℝ) ≤ ((2 * M_half + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ 2 * M_half + 1 by omega)
    rw [le_div_iff₀ hdelta]
    nlinarith only [hN1, hdelta_lt]
  have hL_lt : (L : ℝ) < 32 * Real.log (4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta) + 2 := by
    have hcl := Nat.ceil_lt_add_one
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 32) (Real.log_nonneg harg_ge1))
    rw [hL_def, Nat.cast_add, Nat.cast_one]
    linarith only [hcl]
  have hN_pos : (0 : ℝ) < ((2 * M_half + 1 : ℕ) : ℝ) := by positivity
  have hlog_le : Real.log (4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta) ≤
      Real.log 4 + Real.log (lam / sigma) + Real.log (1 / delta) := by
    have hle_prod : 4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta ≤
        4 * (lam / sigma) * (1 / delta) := by
      rw [div_eq_mul_inv, one_div]
      gcongr
    calc
      Real.log (4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta)
          ≤ Real.log (4 * (lam / sigma) * (1 / delta)) :=
            Real.log_le_log (by positivity) hle_prod
      _ = Real.log (4 * (lam / sigma)) + Real.log (1 / delta) :=
            Real.log_mul (by positivity) (by positivity)
      _ = Real.log 4 + Real.log (lam / sigma) + Real.log (1 / delta) := by
            rw [Real.log_mul (by norm_num) (by positivity)]
  have hlog4_le : Real.log 4 ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have h1d_le_ref : Real.log (1 / delta) ≤ refCore k sigma eps * Real.log (1 / delta) :=
    le_mul_of_one_le_left hlog_1d_pos.le href_ge1
  linarith only [hL_lt, hlog_le, hlog4_le, hlog_1d, h1d_le_ref]

/-- **Main Theorem (Affirmative Resolution of Open Problem 1, `arXiv:2607.02896v1`, `ARXC-30137`)**:
For every fixed `k > 1`, there exist constants `c_k, C_k > 0` depending only on `k` such that for all
`λ ≥ σ > 0`, all `0 < ε ≤ c_k σ`, and all `δ ∈ (0, 1 / 2)`, there is a fully non-adaptive 1-bit
communication protocol that is `(ε, δ)`-accurate over `𝒟(k, λ, σ)` using at most
`n ≤ C_k · r_k(λ, σ, ε, δ)` samples. -/
theorem order_optimal_nonadaptive_one_bit_mean_estimation (k : ℝ) (hk : 1 < k) :
    ∃ (c_k C_k : ℝ), 0 < c_k ∧ 0 < C_k ∧
      ∀ (lam sigma eps delta : ℝ),
        0 < sigma →
        sigma ≤ lam →
        0 < eps →
        eps ≤ c_k * sigma →
        0 < delta →
        delta < 1 / 2 →
        ∃ (n : ℕ) (proto : NonAdaptiveOneBitProtocol n),
          (n : ℝ) ≤ C_k * minimaxRate k lam sigma eps delta ∧
          IsAccurate k lam sigma eps delta proto := by
  refine ⟨1 / 4, protocolConst k, by norm_num, protocolConst_pos hk, ?_⟩
  intro lam sigma eps delta hsigma hlam_ge heps heps_le hdelta hdelta_lt
  have hlam_pos : 0 < lam := lt_of_lt_of_le hsigma hlam_ge
  let target_J := (8 * sigma / eps) ^ (1 / (k - 1))
  let J : ℕ := Nat.ceil (Real.log target_J / Real.log 2)
  let R_max : ℕ := Nat.ceil ((lam + 152 * sigma) / (96 * sigma)) + 4
  let K_grid : ℕ := Nat.ceil (64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps) + 1
  let m_base : ℕ := Nat.ceil (23592960 * sigma ^ 2 / eps ^ 2) + 1
  let m_shell : Fin J → ℕ := mShellSchedule k sigma eps J
  let H : ℕ := Nat.ceil (4 * Real.log (2 / delta))
  have hK_pos : 0 < K_grid := Nat.succ_pos _
  have hK_ge : 64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps ≤ (K_grid : ℝ) := by
    have hcl : 64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps ≤
        (Nat.ceil (64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps) : ℝ) := Nat.le_ceil _
    have hcast : (K_grid : ℝ) =
        (Nat.ceil (64 * ((J + 1 : ℕ) : ℝ) * R_scale sigma J / eps) : ℝ) + 1 := by
      dsimp [K_grid]; push_cast; rfl
    linarith only [hcl, hcast]
  have hm_base_pos : 0 < m_base := Nat.succ_pos _
  have hm_base_ge : 23592960 * sigma ^ 2 / eps ^ 2 ≤ (m_base : ℝ) := by
    have hcl : 23592960 * sigma ^ 2 / eps ^ 2 ≤
        (Nat.ceil (23592960 * sigma ^ 2 / eps ^ 2) : ℝ) := Nat.le_ceil _
    have hcast : (m_base : ℝ) = (Nat.ceil (23592960 * sigma ^ 2 / eps ^ 2) : ℝ) + 1 := by
      dsimp [m_base]; push_cast; rfl
    linarith only [hcl, hcast]
  have hJ_ge : target_J ≤ (2 : ℝ) ^ J := by
    have hlog2_pos : 0 < Real.log 2 := by
      linarith [half_le_log_of_two_le (by norm_num : (2 : ℝ) ≤ 2)]
    have h8_gt1 : 1 < 8 * sigma / eps := by
      rw [lt_div_iff₀ heps]; linarith only [hsigma, heps_le]
    have ht_pos : 0 < target_J := rpow_pos_of_pos (by linarith) _
    have hceil : Real.log target_J / Real.log 2 ≤ (J : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ hlog2_pos).mp hceil
    rw [← Real.log_pow 2 J] at hmul
    exact (Real.log_le_log_iff ht_pos (by positivity)).mp hmul
  have hexp_H : Real.exp (- (2 * (H : ℝ) + 1) / 8) ≤ delta / 2 := by
    have hH_ge : 4 * Real.log (2 / delta) ≤ (H : ℝ) := Nat.le_ceil _
    have hle_log : - (2 * (H : ℝ) + 1) / 8 ≤ Real.log (delta / 2) := by
      have hneg : Real.log (delta / 2) = - Real.log (2 / delta) := by
        rw [← Real.log_inv, inv_div]
      rw [hneg]
      linarith only [hH_ge]
    calc
      Real.exp (- (2 * (H : ℝ) + 1) / 8) ≤ Real.exp (Real.log (delta / 2)) :=
          Real.exp_le_exp.mpr hle_log
      _ = delta / 2 := Real.exp_log (by positivity)
  have h2H1_le : ((2 * H + 1 : ℕ) : ℝ) ≤ 30 * Real.log (1 / delta) := by
    have h1d_ge2 : 2 ≤ 1 / delta := by rw [le_div_iff₀ hdelta]; linarith only [hdelta_lt]
    have hlog_1d : 1 / 2 ≤ Real.log (1 / delta) := half_le_log_of_two_le h1d_ge2
    have h2d_gt0 : 0 ≤ 4 * Real.log (2 / delta) := by
      have h2d1 : 1 ≤ 2 / delta := by rw [one_le_div hdelta]; linarith only [hdelta_lt]
      exact mul_nonneg (by norm_num) (Real.log_nonneg h2d1)
    have hH_lt : (H : ℝ) < 4 * Real.log (2 / delta) + 1 := Nat.ceil_lt_add_one h2d_gt0
    have hlog_2d : Real.log (2 / delta) = Real.log 2 + Real.log (1 / delta) := by
      rw [show 2 / delta = 2 * (1 / delta) by ring, Real.log_mul (by norm_num) (by positivity)]
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hcast_H : ((2 * H + 1 : ℕ) : ℝ) = 2 * (H : ℝ) + 1 := by push_cast; ring
    linarith only [hH_lt, hlog_2d, hlog2_le1, hlog_1d, hcast_H]
  have hgrp_card := card_grpIdx_le_refCore hk hsigma heps heps_le (J := J) (m_base := m_base) rfl rfl
  have hlog_lam_nonneg : 0 ≤ Real.log (lam / sigma) :=
    Real.log_nonneg ((one_le_div hsigma).mpr hlam_ge)
  have hlog_1d_pos : 0 < Real.log (1 / delta) := by
    have h1d_ge2 : 2 ≤ 1 / delta := by rw [le_div_iff₀ hdelta]; linarith only [hdelta_lt]
    linarith [half_le_log_of_two_le h1d_ge2]
  obtain ⟨href_ge1, _, _⟩ := refCore_dominates hk hsigma heps heps_le
  have href_part_le : ((2 * H + 1 : ℕ) : ℝ) * (Fintype.card (GrpIdx J m_base m_shell) : ℝ) ≤
      (30 * grpCardConst k) * (refCore k sigma eps * Real.log (1 / delta)) := by
    have hgc_pos := grpCardConst_pos hk
    have hprod := mul_le_mul h2H1_le hgrp_card (Nat.cast_nonneg _) (by positivity)
    linarith [show (30 * Real.log (1 / delta)) * (grpCardConst k * refCore k sigma eps) =
      (30 * grpCardConst k) * (refCore k sigma eps * Real.log (1 / delta)) by ring]
  have hpC_pos := protocolConst_pos hk
  by_cases hlam_small : lam ≤ 24 * sigma
  · -- Case 1: `lam ≤ 24 * sigma` — Stage 1 uses 0 samples (`c₀ = 0`).
    let RefIdx := Fin (2 * H + 1) × GrpIdx J m_base m_shell
    let n := Fintype.card RefIdx
    let e : RefIdx ≃ Fin n := Fintype.equivFin RefIdx
    let proto := protoOfSemantic (numBins := 1) (R_max := R_max) hK_pos e
      (fun p ω => grpQuerySet sigma p.2 ω)
      (fun p ω => grpQuerySet_measurableSet sigma p.2 ω)
      (fun ωs ys => medianVec (H := H) (fun g =>
        grpDecode sigma 0 (fun idx => ωs (g, idx)) (fun idx => ys (g, idx))))
    refine ⟨n, proto, ?_, ?_⟩
    · have hn_eq : (n : ℝ) = ((2 * H + 1 : ℕ) : ℝ) *
          (Fintype.card (GrpIdx J m_base m_shell) : ℝ) := by
        dsimp [n, RefIdx]; rw [Fintype.card_prod, Fintype.card_fin]; push_cast; rfl
      rw [hn_eq, minimaxRate_eq_add_refCore]
      have hpC_def : protocolConst k = 30 * grpCardConst k + 800 := rfl
      have hnonneg_loc : 0 ≤ protocolConst k * Real.log (lam / sigma) :=
        mul_nonneg hpC_pos.le hlog_lam_nonneg
      have hnonneg_800 : 0 ≤ 800 * (refCore k sigma eps * Real.log (1 / delta)) := by positivity
      rw [mul_add]
      nth_rw 2 [hpC_def]
      rw [add_mul]
      linarith only [href_part_le, hnonneg_loc, hnonneg_800]
    · intro D hD
      haveI := hD.isProb
      rw [protoOfSemantic_err_eq]
      have hc0_bdd : |(0 : ℝ)| ≤ lam + 152 * sigma := by rw [abs_zero]; positivity
      have hc0_acc : |(0 : ℝ) - meanOf D| ≤ 24 * sigma := by
        rw [zero_sub, abs_neg]
        exact (abs_le.mpr hD.mean_mem).trans hlam_small
      have href := refStage_fail_prob_le (numBins := 1) hk hsigma heps hD rfl hK_pos hK_ge hJ_ge
        hm_base_pos hm_base_ge (mShellSchedule_pos k sigma eps J)
        (mShellSchedule_var_le hk hsigma heps hD J) hc0_bdd hc0_acc (H := H)
      have hprob_le : (Measure.pi fun _ : RefIdx =>
          (unifMeasure (StepRand 1 R_max K_grid)).prod D).real
          {z | eps < |medianVec (H := H) (fun g =>
            grpDecode sigma 0 (fun idx => (z (g, idx)).1)
              (fun idx => memBool (grpQuerySet sigma idx (z (g, idx)).1) (z (g, idx)).2)) -
            meanOf D|} ≤ delta := by linarith only [href, hexp_H, hdelta]
      haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK_pos⟩⟩
      haveI := isProbabilityMeasure_unifMeasure (StepRand 1 R_max K_grid)
      rw [← ofReal_measureReal (h := measure_ne_top _ _)]
      exact ENNReal.ofReal_le_ofReal hprob_le
  · -- Case 2: `24 * sigma < lam` — Stage 1 (`3 * L` samples) + Stage 2 (`(2 * H + 1) * m_grp` samples).
    push_neg at hlam_small
    let M_half : ℕ := Nat.ceil (lam / (48 * sigma)) + 1
    let L : ℕ := Nat.ceil (32 * Real.log (4 * ((2 * M_half + 1 : ℕ) : ℝ) / delta)) + 1
    have hL_pos : 0 < L := Nat.succ_pos _
    let LocIdx := Fin 3 × Fin L
    let RefIdx := Fin (2 * H + 1) × GrpIdx J m_base m_shell
    let TotalIdx := LocIdx ⊕ RefIdx
    let n := Fintype.card TotalIdx
    let e : TotalIdx ≃ Fin n := Fintype.equivFin TotalIdx
    let qTotal : TotalIdx → StepRand (2 * M_half + 1) R_max K_grid → Set ℝ := fun idx ω =>
      match idx with
      | Sum.inl p => locQuerySet sigma M_half p.1 ω
      | Sum.inr p => grpQuerySet sigma p.2 ω
    have hqTotal : ∀ idx ω, MeasurableSet (qTotal idx ω) := by
      rintro (p | p) ω
      · exact locQuerySet_measurableSet sigma M_half p.1 ω
      · exact grpQuerySet_measurableSet sigma p.2 ω
    let decTotal : (TotalIdx → StepRand (2 * M_half + 1) R_max K_grid) → (TotalIdx → Bool) → ℝ :=
      fun ωs ys =>
        let c₀ := locDecodeAll sigma M_half (fun p => ωs (.inl p)) (fun p => ys (.inl p))
        medianVec (H := H) (fun g =>
          grpDecode sigma c₀ (fun idx => ωs (.inr (g, idx))) (fun idx => ys (.inr (g, idx))))
    let proto := protoOfSemantic hK_pos e qTotal hqTotal decTotal
    refine ⟨n, proto, ?_, ?_⟩
    · have hn_eq : (n : ℝ) = 3 * (L : ℝ) +
          ((2 * H + 1 : ℕ) : ℝ) * (Fintype.card (GrpIdx J m_base m_shell) : ℝ) := by
        dsimp [n, TotalIdx, LocIdx, RefIdx]
        rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin, Fintype.card_fin]
        push_cast; ring
      have h3L_le := stage1_sample_bound (M_half := M_half) (L := L)
        hk hsigma heps heps_le hdelta hdelta_lt hlam_small rfl rfl
      rw [hn_eq, minimaxRate_eq_add_refCore]
      have hpC_def : protocolConst k = 30 * grpCardConst k + 800 := rfl
      have hgc_pos := grpCardConst_pos hk
      have hpC_ge96 : 96 ≤ protocolConst k := by linarith only [hpC_def, hgc_pos]
      have hloc_le : 96 * Real.log (lam / sigma) ≤ protocolConst k * Real.log (lam / sigma) :=
        mul_le_mul_of_nonneg_right hpC_ge96 hlog_lam_nonneg
      have h100_nonneg : 0 ≤ 100 * (refCore k sigma eps * Real.log (1 / delta)) := by positivity
      rw [mul_add]
      nth_rw 2 [hpC_def]
      rw [add_mul]
      linarith only [h3L_le, href_part_le, hloc_le, h100_nonneg]
    · intro D hD
      haveI := hD.isProb
      haveI : Nonempty (Fin K_grid) := ⟨⟨0, hK_pos⟩⟩
      let Ω₀ := StepRand (2 * M_half + 1) R_max K_grid
      haveI := isProbabilityMeasure_unifMeasure Ω₀
      let ν := (unifMeasure Ω₀).prod D
      rw [protoOfSemantic_err_eq]
      let P_loc := Measure.pi fun _ : LocIdx => ν
      let P_ref := Measure.pi fun _ : RefIdx => ν
      have mp_sum := measurePreserving_sumPiEquivProdPi (fun _ : LocIdx ⊕ RefIdx => ν)
      let cHat : (LocIdx → Ω₀ × ℝ) → ℝ := fun z_loc =>
        locDecodeAll sigma M_half (fun p => (z_loc p).1)
          (fun p => memBool (locQuerySet sigma M_half p.1 (z_loc p).1) (z_loc p).2)
      let refEst : ℝ → (RefIdx → Ω₀ × ℝ) → ℝ := fun c₀ z_ref =>
        medianVec (H := H) (fun g =>
          grpDecode sigma c₀ (fun idx => (z_ref (g, idx)).1)
            (fun idx => memBool (grpQuerySet sigma idx (z_ref (g, idx)).1) (z_ref (g, idx)).2))
      let E_prod : Set ((LocIdx → Ω₀ × ℝ) × (RefIdx → Ω₀ × ℝ)) :=
        {p | eps < |refEst (cHat p.1) p.2 - meanOf D|}
      have hE_prod_meas : MeasurableSet E_prod := by
        have hm_total := measurable_of_stepRand_transcript hqTotal decTotal
        have hm_comp := hm_total.comp
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : LocIdx ⊕ RefIdx => Ω₀ × ℝ)).symm.measurable
        have heq_fn : (fun p : (LocIdx → Ω₀ × ℝ) × (RefIdx → Ω₀ × ℝ) => refEst (cHat p.1) p.2) =
            (fun z => decTotal (fun i => (z i).1) (fun i => memBool (qTotal i (z i).1) (z i).2)) ∘
              (MeasurableEquiv.sumPiEquivProdPi (fun _ : LocIdx ⊕ RefIdx => Ω₀ × ℝ)).symm := by
          funext ⟨z_loc, z_ref⟩; rfl
        rw [show E_prod = {p | eps < |(fun q : (LocIdx → Ω₀ × ℝ) × (RefIdx → Ω₀ × ℝ) =>
            refEst (cHat q.1) q.2) p - meanOf D|} from rfl, heq_fn]
        exact measurableSet_lt measurable_const ((hm_comp.sub_const _).norm)
      have hpre_sum : (MeasurableEquiv.sumPiEquivProdPi (fun _ : LocIdx ⊕ RefIdx => Ω₀ × ℝ)) ⁻¹'
          E_prod =
          {z : TotalIdx → Ω₀ × ℝ |
            eps < |decTotal (fun idx => (z idx).1)
              (fun idx => memBool (qTotal idx (z idx).1) (z idx).2) - meanOf D|} := by
        ext z; rfl
      rw [← hpre_sum, mp_sum.measure_preimage hE_prod_meas.nullMeasurableSet,
        Measure.prod_apply hE_prod_meas]
      let BadLoc : Set (LocIdx → Ω₀ × ℝ) := {z_loc | 24 * sigma < |cHat z_loc - meanOf D|}
      have hBadLoc_meas : MeasurableSet BadLoc := by
        have hm_cHat := measurable_of_stepRand_transcript (ι := LocIdx)
          (R_max := R_max) (K_grid := K_grid)
          (q := fun p ω => locQuerySet sigma M_half p.1 ω)
          (fun p ω => locQuerySet_measurableSet sigma M_half p.1 ω)
          (locDecodeAll sigma M_half)
        exact measurableSet_lt measurable_const ((hm_cHat.sub_const _).norm)
      have hslice_le : ∀ z_loc : LocIdx → Ω₀ × ℝ,
          P_ref (Prod.mk z_loc ⁻¹' E_prod) ≤
            ENNReal.ofReal (delta / 2) + BadLoc.indicator (fun _ => (1 : ℝ≥0∞)) z_loc := by
        intro z_loc
        by_cases hbad : z_loc ∈ BadLoc
        · rw [Set.indicator_of_mem hbad]
          calc
            P_ref (Prod.mk z_loc ⁻¹' E_prod) ≤ P_ref Set.univ := measure_mono (Set.subset_univ _)
            _ = 1 := measure_univ
            _ ≤ ENNReal.ofReal (delta / 2) + 1 := le_add_self
        · rw [Set.indicator_of_notMem hbad, add_zero]
          have hc0_acc : |cHat z_loc - meanOf D| ≤ 24 * sigma := not_lt.mp hbad
          have hc0_bdd : |cHat z_loc| ≤ lam + 152 * sigma :=
            abs_locDecodeAll_le hsigma rfl hlam_pos.le _ _
          have href := refStage_fail_prob_le (numBins := 2 * M_half + 1)
            hk hsigma heps hD rfl hK_pos hK_ge hJ_ge
            hm_base_pos hm_base_ge (mShellSchedule_pos k sigma eps J)
            (mShellSchedule_var_le hk hsigma heps hD J) hc0_bdd hc0_acc (H := H)
          have href_d2 : P_ref.real (Prod.mk z_loc ⁻¹' E_prod) ≤ delta / 2 := href.trans hexp_H
          rw [← ofReal_measureReal (h := measure_ne_top P_ref _)]
          exact ENNReal.ofReal_le_ofReal href_d2
      have hBadLoc_prob : P_loc BadLoc ≤ ENNReal.ofReal (delta / 2) := by
        have hloc := locStage_fail_prob_le (R_max := R_max) hk hsigma hD rfl hK_pos hL_pos
        have hexp_L : 2 * ((2 * M_half + 1 : ℕ) : ℝ) * Real.exp (- (L : ℝ) / 32) ≤ delta / 2 := by
          let Nb := ((2 * M_half + 1 : ℕ) : ℝ)
          have hNb_pos : 0 < Nb := by dsimp [Nb]; positivity
          have hcl : 32 * Real.log (4 * Nb / delta) ≤
              (Nat.ceil (32 * Real.log (4 * Nb / delta)) : ℝ) := Nat.le_ceil _
          have hL_ge : 32 * Real.log (4 * Nb / delta) ≤ (L : ℝ) := by
            have hcast : (L : ℝ) = (Nat.ceil (32 * Real.log (4 * Nb / delta)) : ℝ) + 1 := by
              dsimp [L, Nb]; push_cast; rfl
            linarith only [hcl, hcast]
          have hle_log : - (L : ℝ) / 32 ≤ Real.log (delta / (4 * Nb)) := by
            have hneg : Real.log (delta / (4 * Nb)) = - Real.log (4 * Nb / delta) := by
              rw [← Real.log_inv, inv_div]
            rw [hneg]; linarith only [hL_ge]
          calc
            2 * Nb * Real.exp (- (L : ℝ) / 32)
                ≤ 2 * Nb * Real.exp (Real.log (delta / (4 * Nb))) :=
                  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hle_log) (by positivity)
            _ = 2 * Nb * (delta / (4 * Nb)) := by rw [Real.exp_log (by positivity)]
            _ = delta / 2 := by field_simp [hNb_pos.ne']; ring
        have hreal_le : P_loc.real BadLoc ≤ delta / 2 := hloc.trans hexp_L
        rw [← ofReal_measureReal (h := measure_ne_top P_loc _)]
        exact ENNReal.ofReal_le_ofReal hreal_le
      calc
        (∫⁻ z_loc, P_ref (Prod.mk z_loc ⁻¹' E_prod) ∂P_loc)
            ≤ ∫⁻ z_loc, (ENNReal.ofReal (delta / 2) +
                BadLoc.indicator (fun _ => (1 : ℝ≥0∞)) z_loc) ∂P_loc :=
              lintegral_mono hslice_le
        _ = (∫⁻ _z_loc, ENNReal.ofReal (delta / 2) ∂P_loc) +
              ∫⁻ z_loc, BadLoc.indicator (fun _ => (1 : ℝ≥0∞)) z_loc ∂P_loc :=
              lintegral_add_left measurable_const _
        _ = ENNReal.ofReal (delta / 2) + P_loc BadLoc := by
              rw [lintegral_const, measure_univ, mul_one,
                lintegral_indicator_const hBadLoc_meas, one_mul]
        _ ≤ ENNReal.ofReal (delta / 2) + ENNReal.ofReal (delta / 2) :=
              add_le_add_right hBadLoc_prob _
        _ = ENNReal.ofReal delta := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              ring_nf

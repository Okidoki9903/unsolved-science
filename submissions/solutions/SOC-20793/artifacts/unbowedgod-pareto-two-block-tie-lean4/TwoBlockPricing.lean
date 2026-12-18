import Mathlib

/-!
# SOC-20793: when does two-block pricing only weakly dominate a two-part tariff?

Leland and Meyer showed by example that, for a nondegenerate distribution of consumer types, a
two-block plan can earn strictly more than the best two-part tariff, and asked: *does weak
(rather than strict) dominance of two-block pricing over two-part tariff hold only when the
distribution of buyer types is degenerate?* F. Chen (The American Economist 65(2), 2020,
doi:10.1177/0569434519899097) answered **No**. The full text of Chen's note was not available to
us; this file is an independent, fully explicit, machine-checked proof of the answer "No".

* Quasi-linear consumers of type `θ` have gross utility `u θ q` and pay `T q`; `T 0 = 0` is opting
  out. The monopolist has constant marginal cost `c`. Types are distributed according to `μ`.
* `twoPart F p`: fixed fee `F` (paid only by buyers) and unit price `p`.
* `twoBlock p₁ p₂ X`: unit price `p₁` on the first `X` units and `p₂` afterwards.

Main results, for every `a > 1` and `c > 0` with `c a / (a - 1) < 1`, for Pareto(`1`, `a`) types
(an atomless distribution) and the textbook linear inverse demand `θ (1 - q)⁺`:

* `tariff_upper_bound`: no tariff whatsoever earns more than `bestProfit a c`;
* `twoPart_isGreatest`, `twoBlock_isGreatest`: the best two-part tariff and the best two-block plan
  both exist and both earn exactly `bestProfit a c`;
* `lelandMeyer_answer_no`: so "not strictly dominated ⇒ degenerate types" is false.

The upper bound does not use an envelope theorem: it uses the scale invariance of the Pareto law
and the incentive constraints between `θ` and `lam * θ`, then lets `lam ↓ 1`.
-/

open MeasureTheory Set Filter Topology ProbabilityTheory

namespace SOC20793

/-! ## The general model -/

/-- A monopoly market: type space `types`, type distribution `μ`, gross utility `u θ q`, constant
marginal cost `c`. -/
structure Market where
  types : Set ℝ
  μ : Measure ℝ
  u : ℝ → ℝ → ℝ
  c : ℝ

/-- `q` is a measurable selection of optimal quantities of all types facing the tariff `T`. -/
def IsBestResponse (M : Market) (T q : ℝ → ℝ) : Prop :=
  Measurable q ∧ ∀ θ ∈ M.types, 0 ≤ q θ ∧ ∀ x, 0 ≤ x → M.u θ x - T x ≤ M.u θ (q θ) - T (q θ)

/-- Profit of the tariff `T` when type `θ` buys `q θ`. -/
noncomputable def profit (M : Market) (T q : ℝ → ℝ) : ℝ :=
  ∫ θ, (T (q θ) - M.c * q θ) ∂M.μ

/-- `T` can earn `π`: it has a best response, with well-defined (integrable) profit `π`. -/
def Earns (M : Market) (T : ℝ → ℝ) (π : ℝ) : Prop :=
  ∃ q, IsBestResponse M T q ∧ Integrable (fun θ => T (q θ) - M.c * q θ) M.μ ∧ π = profit M T q

/-- Two-part tariff; a consumer who buys nothing pays nothing. -/
noncomputable def twoPart (F p : ℝ) (x : ℝ) : ℝ := if x ≤ 0 then 0 else F + p * x

/-- Two-block tariff: `p₁` per unit up to `X`, then `p₂` per unit. -/
noncomputable def twoBlock (p₁ p₂ X : ℝ) (x : ℝ) : ℝ :=
  if x ≤ X then p₁ * x else p₁ * X + p₂ * (x - X)

def twoPartProfits (M : Market) : Set ℝ :=
  {π | ∃ F p, 0 ≤ F ∧ 0 ≤ p ∧ Earns M (twoPart F p) π}

def twoBlockProfits (M : Market) : Set ℝ :=
  {π | ∃ p₁ p₂ X, 0 ≤ p₁ ∧ 0 ≤ p₂ ∧ 0 ≤ X ∧ Earns M (twoBlock p₁ p₂ X) π}

/-- Some two-block plan earns strictly more than every two-part tariff. -/
def StrictlyDominates (M : Market) : Prop :=
  ∃ π ∈ twoBlockProfits M, ∀ π' ∈ twoPartProfits M, π' < π

/-- All consumers have (almost surely) the same type. -/
def Degenerate (μ : Measure ℝ) : Prop := ∃ θ₀, ∀ᵐ θ ∂μ, θ = θ₀

/-- Regularity of the demand side: types are a probability distribution on `types`; utility is
normalized, nondecreasing and concave in quantity, and marginal utility is ordered by type
(non-crossing demands). -/
structure Regular (M : Market) : Prop where
  prob : IsProbabilityMeasure M.μ
  supp : ∀ᵐ θ ∂M.μ, θ ∈ M.types
  cost : 0 < M.c
  zero : ∀ θ ∈ M.types, M.u θ 0 = 0
  mono : ∀ θ ∈ M.types, MonotoneOn (M.u θ) (Ici 0)
  concave : ∀ θ ∈ M.types, ConcaveOn ℝ (Ici 0) (M.u θ)
  ordered : ∀ θ ∈ M.types, ∀ θ' ∈ M.types, θ ≤ θ' → ∀ x y, 0 ≤ x → x ≤ y →
    M.u θ y - M.u θ x ≤ M.u θ' y - M.u θ' x

/-! ## The Pareto market with linear demand -/

/-- `v q = q - q²/2` up to the satiation point `q = 1`, constant afterwards. -/
noncomputable def v (q : ℝ) : ℝ := min q 1 - (min q 1) ^ 2 / 2

/-- Pareto types on `[1, ∞)` with shape `a`; inverse demand of type `θ` is `θ (1 - q)⁺`. -/
noncomputable def mkt (a c : ℝ) : Market where
  types := Ici 1
  μ := paretoMeasure 1 a
  u := fun θ q => θ * v q
  c := c

/-- Consumer surplus of type `θ` at unit price `p`. -/
noncomputable def S (p θ : ℝ) : ℝ := (θ - p) ^ 2 / (2 * θ)

/-- The optimal unit price. -/
noncomputable def pr (a c : ℝ) : ℝ := c * a / (a - 1)

noncomputable def bestProfit (a c : ℝ) : ℝ :=
  (1 - 1 / a) * ∫ θ, S (pr a c) θ ∂(paretoMeasure 1 a)

lemma v_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ v q := by
  unfold v
  have h1 : min q 1 ≤ 1 := min_le_right _ _
  have h0 : 0 ≤ min q 1 := le_min hq zero_le_one
  nlinarith

lemma v_le (q : ℝ) : v q ≤ 1 / 2 := by
  unfold v; nlinarith [sq_nonneg (min q 1 - 1)]

lemma v_of_le {q : ℝ} (h : q ≤ 1) : v q = q - q ^ 2 / 2 := by
  unfold v; rw [min_eq_left h]

lemma v_of_ge {q : ℝ} (h : 1 ≤ q) : v q = 1 / 2 := by
  unfold v; rw [min_eq_right h]; norm_num

lemma v_mono : Monotone v := by
  intro x y h
  rcases le_total y 1 with hy | hy
  · rw [v_of_le hy, v_of_le (h.trans hy)]; nlinarith
  · rw [v_of_ge hy]; exact v_le x

lemma v_measurable : Measurable v := v_mono.measurable

lemma v_tangent (x y : ℝ) (hy : y ≤ 1) : v x ≤ v y + (1 - y) * (x - y) := by
  rw [v_of_le hy]
  rcases le_total x 1 with h | h
  · rw [v_of_le h]; nlinarith [sq_nonneg (x - y)]
  · rw [v_of_ge h]; nlinarith [sq_nonneg (1 - y), mul_nonneg (sub_nonneg.2 hy) (sub_nonneg.2 h)]

lemma v_concave : ConcaveOn ℝ univ v := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ s t hs ht hst
  simp only [smul_eq_mul]
  rcases le_total (s * x + t * y) 1 with h | h
  · have h1 := mul_le_mul_of_nonneg_left (v_tangent x _ h) hs
    have h2 := mul_le_mul_of_nonneg_left (v_tangent y _ h) ht
    have e : t = 1 - s := by linarith
    subst e
    nlinarith
  · rw [v_of_ge h]
    have h1 := mul_le_mul_of_nonneg_left (v_le x) hs
    have h2 := mul_le_mul_of_nonneg_left (v_le y) ht
    nlinarith

/-- At unit price `p` the surplus of type `θ` is at most `S p θ`. -/
lemma surplus_le {p θ q : ℝ} (hp : 0 ≤ p) (hθ : 0 < θ) : θ * v q - p * q ≤ S p θ := by
  have hy : 1 - p / θ ≤ 1 := by have : 0 ≤ p / θ := by positivity
                                linarith
  have h := mul_le_mul_of_nonneg_left (v_tangent q (1 - p / θ) hy) hθ.le
  rw [v_of_le hy] at h
  have e : θ * ((1 - p / θ) - (1 - p / θ) ^ 2 / 2 + (1 - (1 - p / θ)) * (q - (1 - p / θ)))
      = S p θ + p * q := by
    unfold S; field_simp; ring
  linarith

lemma surplus_eq {p θ : ℝ} (hp : 0 ≤ p) (hθ : 0 < θ) :
    θ * v (1 - p / θ) - p * (1 - p / θ) = S p θ := by
  have hy : 1 - p / θ ≤ 1 := by have : 0 ≤ p / θ := by positivity
                                linarith
  rw [v_of_le hy]; unfold S; field_simp; ring

lemma S_sub {p θ : ℝ} (hθ : 0 < θ) :
    S p θ - (1 - p) ^ 2 / 2 = (θ - 1) / 2 * (1 - p ^ 2 / θ) := by
  unfold S; field_simp; ring

lemma S_expand {p θ : ℝ} (hθ : 0 < θ) : S p θ = θ / 2 - p + p ^ 2 / 2 * θ⁻¹ := by
  unfold S; field_simp; ring

/-! ## Integration against the Pareto law -/

/-- The Pareto density on `(1, ∞)`. -/
noncomputable def w (a θ : ℝ) : ℝ := a * θ ^ (-(a + 1))

lemma toReal_pdf {a : ℝ} (ha : 0 < a) (θ : ℝ) :
    (paretoPDF 1 a θ).toReal = (Ici (1 : ℝ)).indicator (w a) θ := by
  unfold paretoPDF
  rw [ENNReal.toReal_ofReal (paretoPDFReal_nonneg zero_le_one ha.le θ)]
  by_cases h : (1 : ℝ) ≤ θ
  · rw [indicator_of_mem (show θ ∈ Ici (1 : ℝ) from h)]
    simp [paretoPDFReal, h, w]
  · rw [indicator_of_notMem (show θ ∉ Ici (1 : ℝ) from h)]
    simp [paretoPDFReal, h]

lemma meas_pdf (a : ℝ) : Measurable (paretoPDF 1 a) :=
  ENNReal.measurable_ofReal.comp (measurable_paretoPDFReal 1 a)

lemma ind_mul (a : ℝ) (f : ℝ → ℝ) :
    (fun θ => (Ici (1 : ℝ)).indicator (w a) θ * f θ) =
      (Ici (1 : ℝ)).indicator (fun θ => w a θ * f θ) := by
  funext θ
  by_cases h : θ ∈ Ici (1 : ℝ) <;> simp [h]

lemma int_eq {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    ∫ θ, f θ ∂(paretoMeasure 1 a) = ∫ θ in Ioi 1, w a θ * f θ := by
  unfold paretoMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (meas_pdf a)
    (ae_of_all _ fun θ => by unfold paretoPDF; exact ENNReal.ofReal_lt_top)]
  simp only [toReal_pdf ha, smul_eq_mul]
  rw [ind_mul, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]

lemma integrable_iff {a : ℝ} (ha : 0 < a) (f : ℝ → ℝ) :
    Integrable f (paretoMeasure 1 a) ↔ IntegrableOn (fun θ => w a θ * f θ) (Ioi 1) := by
  unfold paretoMeasure
  rw [integrable_withDensity_iff (meas_pdf a)
    (ae_of_all _ fun θ => by unfold paretoPDF; exact ENNReal.ofReal_lt_top)]
  simp only [toReal_pdf ha]
  simp_rw [mul_comm (f _)]
  rw [ind_mul, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]

lemma ae_types {a : ℝ} : ∀ᵐ θ ∂(paretoMeasure 1 a), θ ∈ Ici (1 : ℝ) := by
  rw [ae_iff]
  have : {θ : ℝ | θ ∉ Ici (1 : ℝ)} = Iio 1 := by ext; simp
  rw [this]
  unfold paretoMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact lintegral_paretoPDF_of_le le_rfl

lemma w_nonneg {a θ : ℝ} (ha : 0 < a) (hθ : 0 < θ) : 0 ≤ w a θ := by unfold w; positivity

/-- Moments: `∫ θ^k = a / (a - k)` for `k < a`. -/
lemma moment {a k : ℝ} (ha : 0 < a) (hk : k < a) :
    Integrable (fun θ : ℝ => θ ^ k) (paretoMeasure 1 a) ∧
      ∫ θ, θ ^ k ∂(paretoMeasure 1 a) = a / (a - k) := by
  have e : EqOn (fun θ : ℝ => w a θ * θ ^ k) (fun θ => a * θ ^ (k - a - 1)) (Ioi 1) := by
    intro θ hθ
    have h0 : (0 : ℝ) < θ := zero_lt_one.trans hθ
    simp only [w]
    rw [mul_assoc, ← Real.rpow_add h0]
    congr 2; ring
  have hlt : k - a - 1 < -1 := by linarith
  constructor
  · rw [integrable_iff ha]
    have hi : IntegrableOn (fun θ : ℝ => a * θ ^ (k - a - 1)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one).const_mul a
    exact hi.congr_fun e.symm measurableSet_Ioi
  · rw [int_eq ha, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
      integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow]
    have h1 : k - a ≠ 0 := by linarith
    have h2 : a - k ≠ 0 := by linarith
    have h3 : k - a - 1 + 1 = k - a := by ring
    rw [h3]; field_simp; ring

lemma moment_one {a : ℝ} (ha : 1 < a) :
    Integrable (fun θ : ℝ => θ) (paretoMeasure 1 a) ∧
      ∫ θ, θ ∂(paretoMeasure 1 a) = a / (a - 1) := by
  simpa using moment (k := 1) (by linarith) ha

lemma moment_inv {a : ℝ} (ha : 0 < a) :
    Integrable (fun θ : ℝ => θ⁻¹) (paretoMeasure 1 a) ∧
      ∫ θ, θ⁻¹ ∂(paretoMeasure 1 a) = a / (a + 1) := by
  have h := moment (k := -1) ha (by linarith)
  simpa [Real.rpow_neg_one, sub_neg_eq_add] using h

instance {a : ℝ} [Fact (0 < a)] : IsProbabilityMeasure (paretoMeasure 1 a) :=
  isProbabilityMeasure_paretoMeasure zero_lt_one Fact.out

/-- Scale invariance of the Pareto tail: rescaling types costs at most the factor `lam ^ a`. -/
lemma scaling {a lam : ℝ} (ha : 0 < a) (hl : 1 ≤ lam) {U : ℝ → ℝ} (hU : ∀ θ, 1 ≤ θ → 0 ≤ U θ)
    (hint : Integrable U (paretoMeasure 1 a)) :
    Integrable (fun θ => U (lam * θ)) (paretoMeasure 1 a) ∧
      ∫ θ, U (lam * θ) ∂(paretoMeasure 1 a) ≤ lam ^ a * ∫ θ, U θ ∂(paretoMeasure 1 a) := by
  have hl0 : 0 < lam := by linarith
  have hon := (integrable_iff ha U).1 hint
  have hsub : Ioi (lam * 1) ⊆ Ioi (1 : ℝ) := Ioi_subset_Ioi (by linarith)
  have e : EqOn (fun θ => w a θ * U (lam * θ))
      (fun θ => lam ^ (a + 1) * (w a (lam * θ) * U (lam * θ))) (Ioi 1) := by
    intro θ hθ
    have h0 : (0 : ℝ) < θ := zero_lt_one.trans hθ
    simp only [w]
    rw [Real.mul_rpow hl0.le h0.le, Real.rpow_neg hl0.le]
    have : lam ^ (a + 1) ≠ 0 := (Real.rpow_pos_of_pos hl0 _).ne'
    field_simp
  have hcomp : IntegrableOn (fun θ => w a (lam * θ) * U (lam * θ)) (Ioi 1) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun s => w a s * U s) 1 hl0).2 (hon.mono_set hsub)
  have hcomp' : IntegrableOn
      (fun θ => lam ^ (a + 1) * (w a (lam * θ) * U (lam * θ))) (Ioi 1) := hcomp.const_mul _
  refine ⟨(integrable_iff ha _).2 (hcomp'.congr_fun e.symm measurableSet_Ioi), ?_⟩
  rw [int_eq ha, int_eq ha, setIntegral_congr_fun measurableSet_Ioi e, integral_const_mul,
    integral_comp_mul_left_Ioi (fun s => w a s * U s) 1 hl0, smul_eq_mul, ← mul_assoc]
  have e2 : lam ^ (a + 1) * lam⁻¹ = lam ^ a := by
    rw [Real.rpow_add hl0, Real.rpow_one]; field_simp
  rw [e2]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine setIntegral_mono_set hon ?_ (show Ioi (lam * 1) ≤ᵐ[volume] Ioi (1 : ℝ) from
    ae_of_all _ fun x hx => hsub hx)
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun θ hθ => ?_)
  have h1 : (1 : ℝ) < θ := hθ
  exact mul_nonneg (w_nonneg ha (by linarith)) (hU θ h1.le)

/-- From `(lam^a - 1) A ≥ (lam - 1) B` for all `lam > 1` to `a A ≥ B`. -/
lemma limit_lam {a A B : ℝ} (h : ∀ lam : ℝ, 1 < lam → (lam - 1) * B ≤ (lam ^ a - 1) * A) :
    B ≤ a * A := by
  have hd : HasDerivAt (fun x : ℝ => x ^ a) a 1 := by
    simpa using Real.hasDerivAt_rpow_const (x := 1) (p := a) (Or.inl one_ne_zero)
  have ht : Tendsto (fun x : ℝ => slope (fun x : ℝ => x ^ a) 1 x * A) (𝓝[>] 1) (𝓝 (a * A)) :=
    ((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono _ fun x hx => ne_of_gt hx)).mul_const A
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx1 : 0 < x - 1 := sub_pos.2 hx
  have := h x hx
  rw [slope_def_field, Real.one_rpow, div_mul_eq_mul_div, le_div_iff₀ hx1]
  linarith

/-- The information rent: for every incentive-compatible outcome, `E[θ v(q)] ≤ a E[U]`. -/
lemma rent {a : ℝ} (ha : 1 < a) {q U : ℝ → ℝ} (hq : Measurable q)
    (hq0 : ∀ θ, 1 ≤ θ → 0 ≤ q θ) (hU0 : ∀ θ, 1 ≤ θ → 0 ≤ U θ)
    (hIC : ∀ θ θ', 1 ≤ θ → 1 ≤ θ' → U θ + (θ' - θ) * v (q θ) ≤ U θ') :
    Integrable U (paretoMeasure 1 a) ∧
      Integrable (fun θ => θ * v (q θ)) (paretoMeasure 1 a) ∧
      ∫ θ, θ * v (q θ) ∂(paretoMeasure 1 a) ≤ a * ∫ θ, U θ ∂(paretoMeasure 1 a) := by
  have ha0 : 0 < a := by linarith
  have : Fact (0 < a) := ⟨ha0⟩
  have hm := (moment_one ha).1.div_const 2
  have hm' := (integrable_const (μ := paretoMeasure 1 a) (U 1)).add hm
  have hUle : ∀ θ, 1 ≤ θ → U θ ≤ U 1 + θ / 2 := by
    intro θ hθ
    have := hIC θ 1 hθ le_rfl
    nlinarith [v_le (q θ)]
  have hmono : MonotoneOn U (Ici 1) := by
    intro x hx y hy hxy
    have := hIC x y hx hy
    nlinarith [mul_nonneg (sub_nonneg.2 hxy) (v_nonneg (hq0 x hx))]
  have hres : (paretoMeasure 1 a).restrict (Ici 1) = paretoMeasure 1 a :=
    Measure.restrict_eq_self_of_ae_mem ae_types
  have hUm : AEStronglyMeasurable U (paretoMeasure 1 a) := by
    have := aemeasurable_restrict_of_monotoneOn (μ := paretoMeasure 1 a) measurableSet_Ici hmono
    rw [hres] at this
    exact this.aestronglyMeasurable
  have hUi : Integrable U (paretoMeasure 1 a) := by
    refine hm'.mono' hUm ?_
    filter_upwards [ae_types] with θ hθ
    rw [Real.norm_of_nonneg (hU0 θ hθ)]
    exact hUle θ hθ
  have hVi : Integrable (fun θ => θ * v (q θ)) (paretoMeasure 1 a) := by
    refine hm.mono' (measurable_id.mul (v_measurable.comp hq)).aestronglyMeasurable ?_
    filter_upwards [ae_types] with θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    rw [Real.norm_of_nonneg (mul_nonneg (by linarith) (v_nonneg (hq0 θ hθ)))]
    nlinarith [v_le (q θ)]
  refine ⟨hUi, hVi, limit_lam fun lam hl => ?_⟩
  obtain ⟨hsi, hsl⟩ := scaling ha0 hl.le hU0 hUi
  have key : ∫ θ, (U θ + (lam - 1) * (θ * v (q θ))) ∂(paretoMeasure 1 a)
      ≤ ∫ θ, U (lam * θ) ∂(paretoMeasure 1 a) := by
    refine integral_mono_ae (hUi.add (hVi.const_mul _)) hsi ?_
    filter_upwards [ae_types] with θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    have := hIC θ (lam * θ) hθ (by nlinarith)
    nlinarith
  rw [integral_add hUi (hVi.const_mul _), integral_const_mul] at key
  linarith

lemma S_integrable {a p : ℝ} (ha : 1 < a) :
    Integrable (S p) (paretoMeasure 1 a) ∧
      ∫ θ, S p θ ∂(paretoMeasure 1 a) =
        a / (2 * (a - 1)) - p + p ^ 2 * a / (2 * (a + 1)) := by
  have : Fact (0 < a) := ⟨by linarith⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨i1, e1⟩ := moment_one ha
  obtain ⟨i2, e2⟩ := moment_inv ha0
  have he : (fun θ : ℝ => θ / 2 - p + p ^ 2 / 2 * θ⁻¹) =ᵐ[paretoMeasure 1 a] S p := by
    filter_upwards [ae_types] with θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    exact (S_expand (by linarith)).symm
  have j1 : Integrable (fun θ : ℝ => θ / 2 - p) (paretoMeasure 1 a) :=
    (i1.div_const 2).sub (integrable_const p)
  have j2 : Integrable (fun θ : ℝ => p ^ 2 / 2 * θ⁻¹) (paretoMeasure 1 a) := i2.const_mul _
  refine ⟨(j1.add j2).congr he, ?_⟩
  rw [← integral_congr_ae he, integral_add j1 j2, integral_sub (i1.div_const 2)
    (integrable_const p), integral_div, e1, integral_const_mul, e2]
  have h1 : a - 1 ≠ 0 := by linarith
  have h2 : a + 1 ≠ 0 := by linarith
  simp only [integral_const, probReal_univ, one_smul]
  field_simp

/-- **No tariff earns more than `bestProfit a c`.** `T` is an arbitrary function with `T 0 = 0`. -/
theorem tariff_upper_bound {a c : ℝ} (ha : 1 < a) (hc : 0 < c) {T : ℝ → ℝ} (hT : T 0 = 0)
    {π : ℝ} (h : Earns (mkt a c) T π) : π ≤ bestProfit a c := by
  obtain ⟨q, ⟨hqm, hbr⟩, hint, rfl⟩ := h
  have ha0 : 0 < a := by linarith
  have hp : 0 < pr a c := by unfold pr; exact div_pos (by positivity) (by linarith)
  change Integrable (fun θ => T (q θ) - c * q θ) (paretoMeasure 1 a) at hint
  have hbr' : ∀ θ, 1 ≤ θ → 0 ≤ q θ ∧ ∀ x, 0 ≤ x → θ * v x - T x ≤ θ * v (q θ) - T (q θ) :=
    fun θ hθ => hbr θ hθ
  obtain ⟨U, hU⟩ : ∃ U : ℝ → ℝ, U = fun θ => θ * v (q θ) - T (q θ) := ⟨_, rfl⟩
  have hv0 : v 0 = 0 := by rw [v_of_le zero_le_one]; norm_num
  have hU0 : ∀ θ, 1 ≤ θ → 0 ≤ U θ := by
    intro θ hθ
    have := (hbr' θ hθ).2 0 le_rfl
    rw [hv0, hT] at this
    rw [hU]; simpa using this
  have hIC : ∀ θ θ', 1 ≤ θ → 1 ≤ θ' → U θ + (θ' - θ) * v (q θ) ≤ U θ' := by
    intro θ θ' h1 h2
    have := (hbr' θ' h2).2 (q θ) (hbr' θ h1).1
    rw [hU]; simp only; linarith
  obtain ⟨hUi, hVi, hr⟩ := rent ha hqm (fun θ hθ => (hbr' θ hθ).1) hU0 hIC
  have hci : Integrable (fun θ => c * q θ) (paretoMeasure 1 a) := by
    refine ((hVi.sub hUi).sub hint).congr (ae_of_all _ fun θ => ?_)
    rw [hU]; simp only [Pi.sub_apply]; ring
  have hprof : profit (mkt a c) T q = ∫ θ, θ * v (q θ) ∂(paretoMeasure 1 a)
      - ∫ θ, U θ ∂(paretoMeasure 1 a) - ∫ θ, c * q θ ∂(paretoMeasure 1 a) := by
    have hVU : Integrable (fun θ => θ * v (q θ) - U θ) (paretoMeasure 1 a) := hVi.sub hUi
    rw [← integral_sub hVi hUi, ← integral_sub hVU hci]
    unfold profit
    refine integral_congr_ae (ae_of_all _ fun θ => ?_)
    rw [hU]; change T (q θ) - c * q θ = _; simp only; ring
  have hSi := (S_integrable (p := pr a c) ha).1
  have hb : ∫ θ, ((1 - 1 / a) * (θ * v (q θ)) - c * q θ) ∂(paretoMeasure 1 a)
      ≤ bestProfit a c := by
    unfold bestProfit
    rw [← integral_const_mul]
    refine integral_mono_ae ((hVi.const_mul _).sub hci) (hSi.const_mul _) ?_
    filter_upwards [ae_types] with θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    have hs := surplus_le (p := pr a c) (q := q θ) hp.le (show 0 < θ by linarith)
    have hk : 0 ≤ 1 - 1 / a := by
      rw [sub_nonneg, div_le_one ha0]; exact ha.le
    have hcp : c = (1 - 1 / a) * pr a c := by
      unfold pr
      have : a - 1 ≠ 0 := by linarith
      field_simp
    calc (1 - 1 / a) * (θ * v (q θ)) - c * q θ
        = (1 - 1 / a) * (θ * v (q θ) - pr a c * q θ) := by
          rw [show c * q θ = (1 - 1 / a) * pr a c * q θ by rw [← hcp]]; ring
      _ ≤ (1 - 1 / a) * S (pr a c) θ := mul_le_mul_of_nonneg_left hs hk
  rw [integral_sub (hVi.const_mul _) hci, integral_const_mul] at hb
  have hr' : 1 / a * ∫ θ, θ * v (q θ) ∂(paretoMeasure 1 a) ≤ ∫ θ, U θ ∂(paretoMeasure 1 a) := by
    rw [one_div, inv_mul_le_iff₀ ha0]; exact hr
  rw [hprof]
  linarith

/-! ## The bound is attained by a two-part tariff and by a two-block plan -/

/-- The optimal fixed fee: all the surplus of the lowest type. -/
noncomputable def fee (a c : ℝ) : ℝ := (1 - pr a c) ^ 2 / 2

/-- The quantity bought by type `θ`. -/
noncomputable def qs (a c θ : ℝ) : ℝ := 1 - pr a c / θ

lemma pr_pos {a c : ℝ} (ha : 1 < a) (hc : 0 < c) : 0 < pr a c := by
  unfold pr; exact div_pos (mul_pos hc (by linarith)) (by linarith)

lemma qs_measurable (a c : ℝ) : Measurable (qs a c) :=
  measurable_const.sub (measurable_const.div measurable_id)

lemma qs_ge {a c θ : ℝ} (ha : 1 < a) (hc : 0 < c) (hθ : 1 ≤ θ) : 1 - pr a c ≤ qs a c θ := by
  unfold qs
  have : pr a c / θ ≤ pr a c := div_le_self (pr_pos ha hc).le hθ
  linarith

/-- The indirect utility gain over the lowest type. -/
lemma S_gain {a c θ : ℝ} (hθ : 1 ≤ θ) :
    (θ - 1) / 2 * (1 - pr a c ^ 2) ≤ S (pr a c) θ - fee a c := by
  unfold fee
  rw [S_sub (by linarith)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  have : pr a c ^ 2 / θ ≤ pr a c ^ 2 := div_le_self (sq_nonneg _) hθ
  linarith

lemma twoPart_br {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : pr a c < 1) :
    IsBestResponse (mkt a c) (twoPart (fee a c) (pr a c)) (qs a c) := by
  refine ⟨qs_measurable a c, fun θ hθ => ?_⟩
  have h1 : (1 : ℝ) ≤ θ := hθ
  have hp := pr_pos ha hc
  have hq := qs_ge ha hc h1
  refine ⟨by linarith, fun x hx => ?_⟩
  change θ * v x - _ ≤ θ * v (qs a c θ) - _
  have hopt := surplus_eq (p := pr a c) hp.le (show 0 < θ by linarith)
  have e : twoPart (fee a c) (pr a c) (qs a c θ) = fee a c + pr a c * qs a c θ := by
    unfold twoPart; rw [ite_eq_right (by linarith)]
  rw [e]
  change θ * v (qs a c θ) - pr a c * qs a c θ = _ at hopt
  have hgain := S_gain (a := a) (c := c) h1
  rcases hx.eq_or_lt with rfl | hx
  · have hv0 : v 0 = 0 := by rw [v_of_le zero_le_one]; norm_num
    have : 0 ≤ (θ - 1) / 2 * (1 - pr a c ^ 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    simp only [twoPart, le_refl, ite_true, hv0]
    linarith
  · have := surplus_le (p := pr a c) (q := x) hp.le (show 0 < θ by linarith)
    unfold twoPart
    rw [ite_eq_right (not_le.2 hx)]
    linarith

/-- The profit collected from the efficient-at-price-`pr` outcome equals the upper bound. -/
lemma profit_value {a c : ℝ} (ha : 1 < a) :
    Integrable (fun θ => fee a c + pr a c * qs a c θ - c * qs a c θ) (paretoMeasure 1 a) ∧
      ∫ θ, (fee a c + pr a c * qs a c θ - c * qs a c θ) ∂(paretoMeasure 1 a) =
        bestProfit a c := by
  have : Fact (0 < a) := ⟨by linarith⟩
  have ha0 : 0 < a := by linarith
  obtain ⟨i2, e2⟩ := moment_inv ha0
  have he : (fun θ => fee a c + pr a c * qs a c θ - c * qs a c θ) =
      fun θ : ℝ => (fee a c + (pr a c - c)) - (pr a c - c) * pr a c * θ⁻¹ := by
    funext θ; unfold qs; rw [div_eq_mul_inv]; ring
  have j1 := integrable_const (μ := paretoMeasure 1 a) (fee a c + (pr a c - c))
  have j2 := i2.const_mul ((pr a c - c) * pr a c)
  rw [he]
  refine ⟨j1.sub j2, ?_⟩
  rw [integral_sub j1 j2, integral_const_mul, e2]
  unfold bestProfit
  rw [(S_integrable ha).2]
  have hcp : c = (1 - 1 / a) * pr a c := by
    unfold pr
    have : a - 1 ≠ 0 := by linarith
    field_simp
  obtain ⟨p, hp⟩ : ∃ p, p = pr a c := ⟨_, rfl⟩
  unfold fee
  rw [← hp] at hcp ⊢
  rw [hcp]
  have h1 : a - 1 ≠ 0 := by linarith
  have h2 : a + 1 ≠ 0 := by linarith
  simp only [integral_const, probReal_univ, one_smul]
  field_simp
  ring

theorem twoPart_earns {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : pr a c < 1) :
    Earns (mkt a c) (twoPart (fee a c) (pr a c)) (bestProfit a c) := by
  have e : (fun θ => twoPart (fee a c) (pr a c) (qs a c θ) - c * qs a c θ)
      =ᵐ[paretoMeasure 1 a] fun θ => fee a c + pr a c * qs a c θ - c * qs a c θ := by
    filter_upwards [ae_types] with θ hθ
    have := qs_ge ha hc hθ
    unfold twoPart
    rw [ite_eq_right (by linarith)]
  exact ⟨qs a c, twoPart_br ha hc hlt, (profit_value ha).1.congr e.symm,
    ((profit_value ha).2.symm.trans (integral_congr_ae e).symm)⟩

/-- The block threshold of the optimal two-block plan (first-block price `1`). -/
noncomputable def blk (a c : ℝ) : ℝ := (1 - pr a c) / 2

lemma twoBlock_above {a c x : ℝ} (hx : blk a c < x) :
    twoBlock 1 (pr a c) (blk a c) x = fee a c + pr a c * x := by
  unfold twoBlock
  rw [ite_eq_right (not_le.2 hx)]
  unfold blk fee; ring

lemma twoBlock_br {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : pr a c < 1) :
    IsBestResponse (mkt a c) (twoBlock 1 (pr a c) (blk a c)) (qs a c) := by
  refine ⟨qs_measurable a c, fun θ hθ => ?_⟩
  have h1 : (1 : ℝ) ≤ θ := hθ
  have hp := pr_pos ha hc
  have hq := qs_ge ha hc h1
  have hb : blk a c < qs a c θ := by unfold blk; linarith
  refine ⟨by linarith, fun x hx => ?_⟩
  change θ * v x - _ ≤ θ * v (qs a c θ) - _
  have hopt := surplus_eq (p := pr a c) hp.le (show 0 < θ by linarith)
  change θ * v (qs a c θ) - pr a c * qs a c θ = _ at hopt
  rw [twoBlock_above hb]
  have hgain := S_gain (a := a) (c := c) h1
  rcases le_or_gt x (blk a c) with hxb | hxb
  · have hx1 : x ≤ 1 := by unfold blk at hxb; linarith
    unfold twoBlock
    rw [ite_eq_left hxb, v_of_le hx1]
    have hxx : x - x ^ 2 / 2 ≤ (1 - pr a c ^ 2) / 2 := by
      unfold blk at hxb
      nlinarith
    have := mul_le_mul_of_nonneg_left hxx (show 0 ≤ θ - 1 by linarith)
    nlinarith [sq_nonneg x]
  · have := surplus_le (p := pr a c) (q := x) hp.le (show 0 < θ by linarith)
    rw [twoBlock_above hxb]
    linarith

theorem twoBlock_earns {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : pr a c < 1) :
    Earns (mkt a c) (twoBlock 1 (pr a c) (blk a c)) (bestProfit a c) := by
  have e : (fun θ => twoBlock 1 (pr a c) (blk a c) (qs a c θ) - c * qs a c θ)
      =ᵐ[paretoMeasure 1 a] fun θ => fee a c + pr a c * qs a c θ - c * qs a c θ := by
    filter_upwards [ae_types] with θ hθ
    have := qs_ge ha hc hθ
    rw [twoBlock_above (by unfold blk; linarith)]
  exact ⟨qs a c, twoBlock_br ha hc hlt, (profit_value ha).1.congr e.symm,
    ((profit_value ha).2.symm.trans (integral_congr_ae e).symm)⟩

/-- The best two-part tariff exists and earns `bestProfit a c`. -/
theorem twoPart_isGreatest {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : c * a / (a - 1) < 1) :
    IsGreatest (twoPartProfits (mkt a c)) (bestProfit a c) := by
  refine ⟨⟨fee a c, pr a c, by unfold fee; positivity, (pr_pos ha hc).le,
    twoPart_earns ha hc hlt⟩, ?_⟩
  rintro π ⟨F, p, -, -, h⟩
  exact tariff_upper_bound ha hc (by simp [twoPart]) h

/-- The best two-block plan exists and earns `bestProfit a c` as well. -/
theorem twoBlock_isGreatest {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : c * a / (a - 1) < 1) :
    IsGreatest (twoBlockProfits (mkt a c)) (bestProfit a c) := by
  refine ⟨⟨1, pr a c, blk a c, zero_le_one, (pr_pos ha hc).le, ?_, twoBlock_earns ha hc hlt⟩, ?_⟩
  · have h : pr a c < 1 := hlt
    unfold blk; linarith
  rintro π ⟨p₁, p₂, X, -, -, hX, h⟩
  exact tariff_upper_bound ha hc (by simp [twoBlock, hX]) h

/-- The profit is strictly positive: the tie is not the trivial tie at zero. -/
theorem bestProfit_pos {a c : ℝ} (ha : 1 < a) (hc : 0 < c) (hlt : c * a / (a - 1) < 1) :
    0 < bestProfit a c := by
  have hlt' : pr a c < 1 := hlt
  have ha0 : 0 < a := by linarith
  unfold bestProfit
  have hk : 0 < 1 - 1 / a := by
    rw [sub_pos, div_lt_one ha0]; exact ha
  refine mul_pos hk ?_
  have : Fact (0 < a) := ⟨ha0⟩
  have hf : 0 < fee a c := by
    unfold fee
    have : 0 < 1 - pr a c := by linarith
    positivity
  have hge : ∫ _, fee a c / 2 ∂(paretoMeasure 1 a) ≤ ∫ θ, S (pr a c) θ ∂(paretoMeasure 1 a) := by
    refine integral_mono_ae (integrable_const _) (S_integrable ha).1 ?_
    filter_upwards [ae_types] with θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    have h0 : (0 : ℝ) < θ := by linarith
    unfold S fee
    rw [le_div_iff₀ (by positivity)]
    have h2 : 0 ≤ θ - 1 := by linarith
    have hp := pr_pos ha hc
    obtain ⟨d, hd⟩ : ∃ d, d = 1 - pr a c := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = θ - 1 := ⟨_, rfl⟩
    have e1 : θ - pr a c = t + d := by rw [hd, ht]; ring
    have e2 : θ = 1 + t := by rw [ht]; ring
    have hd0 : 0 ≤ d := by rw [hd]; linarith
    have hd1 : 0 ≤ 4 - d := by rw [hd]; linarith
    rw [e1, ← hd, e2]
    rw [← ht] at h2
    nlinarith [mul_nonneg (mul_nonneg h2 hd0) hd1, sq_nonneg t]
  simp only [integral_const, probReal_univ, one_smul] at hge
  linarith

/-! ## Answer to the question of Leland and Meyer -/

lemma mkt_regular {a c : ℝ} (ha : 1 < a) (hc : 0 < c) : Regular (mkt a c) where
  prob := isProbabilityMeasure_paretoMeasure zero_lt_one (by linarith)
  supp := ae_types
  cost := hc
  zero := by
    intro θ _
    change θ * v 0 = 0
    rw [v_of_le zero_le_one]; norm_num
  mono := by
    intro θ hθ x _ y _ hxy
    have h1 : (1 : ℝ) ≤ θ := hθ
    exact mul_le_mul_of_nonneg_left (v_mono hxy) (by linarith)
  concave := by
    intro θ hθ
    have h1 : (1 : ℝ) ≤ θ := hθ
    exact (v_concave.subset (subset_univ _) (convex_Ici 0)).smul (by linarith)
  ordered := by
    intro θ _ θ' _ hθ x y _ hxy
    change θ * v y - θ * v x ≤ θ' * v y - θ' * v x
    nlinarith [v_mono hxy]

lemma pareto_noAtoms (a : ℝ) : NullSingletonClass (paretoMeasure 1 a) :=
  ⟨fun x => by
    unfold paretoMeasure
    exact withDensity_absolutelyContinuous _ _ ((measure_singleton (μ := volume) x))⟩

lemma not_degenerate {μ : Measure ℝ} [IsProbabilityMeasure μ] [NullSingletonClass μ] : ¬ Degenerate μ := by
  rintro ⟨θ₀, h⟩
  have h0 : μ {θ₀}ᶜ = 0 := ae_iff.1 h
  have h1 := measure_add_measure_compl (μ := μ) (measurableSet_singleton θ₀)
  rw [h0, measure_singleton, measure_univ] at h1
  norm_num at h1

/-- **The answer is No.** It is false that, in regular markets, two-block pricing fails to strictly
dominate two-part tariffs only when buyer types are degenerate. -/
theorem lelandMeyer_answer_no :
    ¬ ∀ M : Market, Regular M → ¬ StrictlyDominates M → Degenerate M.μ := by
  intro h
  have ha : (1 : ℝ) < 2 := by norm_num
  have hc : (0 : ℝ) < 1 / 4 := by norm_num
  have hlt : (1 / 4 : ℝ) * 2 / (2 - 1) < 1 := by norm_num
  have : IsProbabilityMeasure (mkt 2 (1 / 4)).μ := (mkt_regular ha hc).prob
  have : NullSingletonClass (mkt 2 (1 / 4)).μ := pareto_noAtoms 2
  refine not_degenerate (h (mkt 2 (1 / 4)) (mkt_regular ha hc) ?_)
  rintro ⟨π, hπ, hall⟩
  exact absurd (hall _ (twoPart_isGreatest ha hc hlt).1)
    (not_lt.2 ((twoBlock_isGreatest ha hc hlt).2 hπ))

/-- Full form: for every `a > 1` and `c > 0` with `c a / (a - 1) < 1` there is a regular market with
an atomless (so nondegenerate) type distribution in which the best two-part tariff and the best
two-block plan exist, earn the same positive profit, and no other tariff of any shape earns more. -/
theorem weak_dominance_with_continuous_types {a c : ℝ} (ha : 1 < a) (hc : 0 < c)
    (hlt : c * a / (a - 1) < 1) :
    ∃ M : Market, M.μ = paretoMeasure 1 a ∧ M.c = c ∧ Regular M ∧ NullSingletonClass M.μ ∧ ¬ Degenerate M.μ ∧
      ∃ B : ℝ, 0 < B ∧ IsGreatest (twoPartProfits M) B ∧ IsGreatest (twoBlockProfits M) B ∧
        ∀ T : ℝ → ℝ, T 0 = 0 → ∀ π, Earns M T π → π ≤ B := by
  have : IsProbabilityMeasure (mkt a c).μ := (mkt_regular ha hc).prob
  have : NullSingletonClass (mkt a c).μ := pareto_noAtoms a
  exact ⟨mkt a c, rfl, rfl, mkt_regular ha hc, pareto_noAtoms a, not_degenerate, bestProfit a c,
    bestProfit_pos ha hc hlt, twoPart_isGreatest ha hc hlt, twoBlock_isGreatest ha hc hlt,
    fun _ hT _ h => tariff_upper_bound ha hc hT h⟩

end SOC20793

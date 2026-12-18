import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped Interval Topology

namespace FractionalRatio

/-- The Gamma normalization cancels, so this is the source operator as used in ratios. -/
noncomputable def kernelIntegral (α t : ℝ) (F : ℝ → ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, (t - s) ^ (α - 1) * F s

/-- The strict counterexample evaluates the four source integrals at first order. -/
theorem published_theorem_counterexample :
    kernelIntegral 1 1 (fun s => 1 + s) / kernelIntegral 1 1 (fun _ => 1) <
    kernelIntegral 1 1 (fun s => s * (1 + s)) / kernelIntegral 1 1 (fun s => s) := by
  have h₁ : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 :=
    continuous_const.intervalIntegrable _ _
  have h₂ : IntervalIntegrable (fun s : ℝ => s) volume 0 1 :=
    continuous_id.intervalIntegrable _ _
  have h₃ : IntervalIntegrable (fun s : ℝ => s ^ (2 : ℕ)) volume 0 1 :=
    (continuous_id.pow _).intervalIntegrable _ _
  have hp : (fun s : ℝ => s * (1 + s)) = (fun s => s + s ^ (2 : ℕ)) := by
    funext s
    ring
  simp only [kernelIntegral, sub_self, Real.rpow_zero, one_mul, hp,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_add h₂ h₃,
    integral_id, integral_pow, intervalIntegral.integral_const]
  norm_num

/-- The determinant of the exact four unnormalized integrals for a two-level profile. -/
theorem two_level_determinant (AL AR BL BR pL pR vL vR uL uR : ℝ) :
    (pL * vL * uL * AL + pR * vR * uR * AR) * (pL * BL + pR * BR) -
      (pL * vL * AL + pR * vR * AR) * (pL * uL * BL + pR * uR * BR) =
    pL * pR * (uR - uL) * (vR * AR * BL - vL * AL * BR) := by
  ring

/-- Positive continuous profiles that are constant except on a narrowing transition. -/
noncomputable def ramp (c l r : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  l + (r - l) * min 1 (max 0 ((x - c) * (n + 1)))

theorem ramp_continuous (c l r : ℝ) (n : ℕ) : Continuous (ramp c l r n) := by
  unfold ramp
  fun_prop

theorem ramp_bounds (c l r : ℝ) (n : ℕ) (x : ℝ) :
    min l r ≤ ramp c l r n x ∧ ramp c l r n x ≤ max l r := by
  let u := min (1 : ℝ) (max 0 ((x - c) * ((n : ℝ) + 1)))
  have hu₀ : 0 ≤ u := le_min (by norm_num) (le_max_left _ _)
  have hu₁ : u ≤ 1 := min_le_left _ _
  change min l r ≤ l + (r - l) * u ∧ l + (r - l) * u ≤ max l r
  rcases le_total l r with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hu₀,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu₁)]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) hu₀,
      mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu₁)]

theorem ramp_positive {c l r : ℝ} (hl : 0 < l) (hr : 0 < r) (n : ℕ) (x : ℝ) :
    0 < ramp c l r n x :=
  (lt_min hl hr).trans_le (ramp_bounds c l r n x).1

theorem ramp_eventually_constant (c l r x : ℝ) :
    ∀ᶠ n : ℕ in atTop, ramp c l r n x = if x ≤ c then l else r := by
  by_cases h : x ≤ c
  · apply Eventually.of_forall
    intro n
    have hn : 0 ≤ (n : ℝ) + 1 := by positivity
    simp [ramp, h, max_eq_left (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hn)]
  · have hp : 0 < x - c := sub_pos.mpr (lt_of_not_ge h)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (x - c))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
    have hmul : 1 ≤ (x - c) * ((n : ℝ) + 1) := by
      rw [mul_comm, ← div_le_iff₀ hp]
      linarith
    simp [ramp, h, min_eq_left (hmul.trans (le_max_right _ _))]

noncomputable def moment (m : Measure ℝ) (p : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ x, f x ^ p ∂m

theorem moment_ramp_tendsto (m : Measure ℝ) [IsFiniteMeasure m] (c l r p : ℝ)
    (hl : 0 < l) (hr : 0 < r) :
    Tendsto (fun n => moment m p (ramp c l r n)) atTop
      (𝓝 (l ^ p * m.real (Iic c) + r ^ p * m.real (Ioi c))) := by
  let F : ℕ → ℝ → ℝ := fun n x => ramp c l r n x ^ p
  let G : ℝ → ℝ := fun x => (if x ≤ c then l else r) ^ p
  have hmeas (n : ℕ) : AEStronglyMeasurable (F n) m := by
    apply Continuous.aestronglyMeasurable
    exact Continuous.rpow_const (ramp_continuous _ _ _ _) fun x =>
      Or.inl (ne_of_gt (ramp_positive hl hr n x))
  let B : ℝ := max ((min l r) ^ p) ((max l r) ^ p)
  have hbound (n : ℕ) : ∀ᵐ x ∂m, ‖F n x‖ ≤ (fun _ : ℝ => B) x := by
    apply Eventually.of_forall
    intro x
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (ramp_positive hl hr n x).le _)]
    rcases le_total 0 p with hp | hp
    · exact (Real.rpow_le_rpow (ramp_positive hl hr n x).le
        (ramp_bounds c l r n x).2 hp).trans (le_max_right _ _)
    · exact (Real.rpow_le_rpow_of_nonpos (lt_min hl hr)
        (ramp_bounds c l r n x).1 hp).trans (le_max_left _ _)
  have hlim : ∀ᵐ x ∂m, Tendsto (fun n => F n x) atTop (𝓝 (G x)) := by
    apply Eventually.of_forall
    intro x
    refine (tendsto_const_nhds : Tendsto (fun _ : ℕ => G x) atTop (𝓝 (G x))).congr' ?_
    filter_upwards [ramp_eventually_constant c l r x] with n hn
    simp [F, G, hn]
  have hconv := tendsto_integral_of_dominated_convergence (fun _ : ℝ => B) hmeas
    (integrable_const B) hbound hlim
  have hG : (∫ x, G x ∂m) = l ^ p * m.real (Iic c) + r ^ p * m.real (Ioi c) := by
    have hg : G = (Iic c).piecewise (fun _ => l ^ p) (fun _ => r ^ p) := by
      funext x
      by_cases hx : x ≤ c <;> simp [G, Set.piecewise, hx]
    rw [hg, integral_piecewise measurableSet_Iic (integrableOn_const (by finiteness))
      (integrableOn_const (by finiteness))]
    simp [smul_eq_mul, mul_comm, compl_Iic]
  rw [hG] at hconv
  exact hconv

/-- Cross-multiplied comparison, allowing distinct weighted and unweighted kernel measures. -/
def comparison (m w : Measure ℝ) (β γ δ : ℝ) (f : ℝ → ℝ) : Prop :=
  moment m (δ + γ) f * moment w β f ≤ moment m (δ + β) f * moment w γ f

/-- Universality over positive continuous profiles passes to both orientations of a jump. -/
theorem comparison_passes_to_steps (m w : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure w]
    (c β γ δ : ℝ)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 < f x) → comparison m w β γ δ f)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) :
    (l ^ (δ + γ) * m.real (Iic c) + r ^ (δ + γ) * m.real (Ioi c)) *
      (l ^ β * w.real (Iic c) + r ^ β * w.real (Ioi c)) ≤
    (l ^ (δ + β) * m.real (Iic c) + r ^ (δ + β) * m.real (Ioi c)) *
      (l ^ γ * w.real (Iic c) + r ^ γ * w.real (Ioi c)) := by
  exact le_of_tendsto_of_tendsto'
    ((moment_ramp_tendsto m c l r _ hl hr).mul (moment_ramp_tendsto w c l r _ hl hr))
    ((moment_ramp_tendsto m c l r _ hl hr).mul (moment_ramp_tendsto w c l r _ hl hr))
    (fun n => h _ (ramp_continuous _ _ _ _) (ramp_positive hl hr n))


/-- For increasing and decreasing steps of the same height, compute the two determinant signs. -/
theorem two_step_signs (m w : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure w]
    (c β γ δ M : ℝ) (hM : 1 < M)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 < f x) → comparison m w β γ δ f) :
    0 ≤ (M ^ (β - γ) - 1) *
       (M ^ δ * (m.real (Ioi c) * w.real (Iic c)) - m.real (Iic c) * w.real (Ioi c)) ∧
    0 ≤ (M ^ (β - γ) - 1) *
       (M ^ δ * (m.real (Iic c) * w.real (Ioi c)) - m.real (Ioi c) * w.real (Iic c)) := by
  let AL := m.real (Iic c)
  let AR := m.real (Ioi c)
  let BL := w.real (Iic c)
  let BR := w.real (Ioi c)
  have hpos : 0 < M := zero_lt_one.trans hM
  have hpow : 0 < M ^ γ := Real.rpow_pos_of_pos hpos _
  have hpβ : M ^ β = M ^ γ * M ^ (β - γ) := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hpδγ : M ^ (δ + γ) = M ^ γ * M ^ δ := by
    rw [← Real.rpow_add hpos]
    congr 1
    ring
  have hpδβ : M ^ (δ + β) = M ^ γ * M ^ δ * M ^ (β - γ) := by
    rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
    congr 1
    ring
  have hLR := comparison_passes_to_steps m w c β γ δ h (by norm_num : 0 < (1 : ℝ)) hpos
  have hRL := comparison_passes_to_steps m w c β γ δ h hpos (by norm_num : 0 < (1 : ℝ))
  simp only [Real.one_rpow, one_mul, hpβ, hpδγ, hpδβ] at hLR hRL
  change (AL + M ^ γ * M ^ δ * AR) * (BL + M ^ γ * M ^ (β - γ) * BR) ≤
    (AL + M ^ γ * M ^ δ * M ^ (β - γ) * AR) * (BL + M ^ γ * BR) at hLR
  change (M ^ γ * M ^ δ * AL + AR) * (M ^ γ * M ^ (β - γ) * BL + BR) ≤
    (M ^ γ * M ^ δ * M ^ (β - γ) * AL + AR) * (M ^ γ * BL + BR) at hRL
  change 0 ≤ (M ^ (β - γ) - 1) * (M ^ δ * (AR * BL) - AL * BR) ∧
    0 ≤ (M ^ (β - γ) - 1) * (M ^ δ * (AL * BR) - AR * BL)
  constructor
  · apply nonneg_of_mul_nonneg_right _ hpow
    convert sub_nonneg.mpr hLR using 1; ring
  · apply nonneg_of_mul_nonneg_right _ hpow
    convert sub_nonneg.mpr hRL using 1; ring

/-- Sharp necessity for the unrestricted continuous class. A nonzero power difference
forces both the right exponent sign and equality of the relative kernel masses at any cut. -/
theorem unrestricted_necessity (m w : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure w]
    (c β γ δ : ℝ)
    (h₁ : 0 < m.real (Iic c) * w.real (Ioi c))
    (h₂ : 0 < m.real (Ioi c) * w.real (Iic c))
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 < f x) → comparison m w β γ δ f) :
    β = γ ∨
      (0 ≤ (β - γ) * δ ∧ m.real (Iic c) * w.real (Ioi c) = m.real (Ioi c) * w.real (Iic c)) := by
  by_cases hn : β = γ
  · exact Or.inl hn
  right
  let A := m.real (Iic c) * w.real (Ioi c)
  let B := m.real (Ioi c) * w.real (Iic c)
  have hA : 0 < A := h₁
  have hB : 0 < B := h₂
  change 0 ≤ (β - γ) * δ ∧ A = B
  let M (n : ℕ) : ℝ := 1 + ((n : ℝ) + 1)⁻¹
  have hM (n : ℕ) : 1 < M n := by
    simp [M, add_pos_of_nonneg_of_pos]
  have hnTop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have hMlim : Tendsto M atTop (𝓝 1) := by
    simpa [M] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hnTop)
  have hp : Tendsto (fun n => M n ^ δ) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (Real.continuousAt_rpow_const 1 δ (Or.inl one_ne_zero)).tendsto.comp hMlim
  have hpA : Tendsto (fun n => M n ^ δ * A) atTop (𝓝 A) := by simpa using hp.mul_const A
  have hpB : Tendsto (fun n => M n ^ δ * B) atTop (𝓝 B) := by simpa using hp.mul_const B
  rcases lt_or_gt_of_ne hn with hd | hd
  · have hsign (z : ℝ) (hz : 1 < z) : z ^ (β - γ) - 1 < 0 := by
      have := Real.rpow_lt_rpow_of_exponent_lt hz (sub_neg.mpr hd)
      simpa using this
    have hb (z : ℝ) (hz : 1 < z) : z ^ δ * B ≤ A ∧ z ^ δ * A ≤ B := by
      obtain ⟨b, a⟩ := two_step_signs m w c β γ δ z hz h
      exact ⟨sub_nonpos.mp (nonpos_of_mul_nonneg_right (by simpa [mul_comm] using b) (hsign z hz)),
        sub_nonpos.mp (nonpos_of_mul_nonneg_right (by simpa [mul_comm] using a) (hsign z hz))⟩
    have hab : A = B :=
      le_antisymm (le_of_tendsto hpA (Eventually.of_forall fun n => (hb (M n) (hM n)).2))
        (le_of_tendsto hpB (Eventually.of_forall fun n => (hb (M n) (hM n)).1))
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hd.le) ?_, hab⟩
    by_contra! hδ
    have hpow : 1 < (2 : ℝ) ^ δ := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hδ
    have hbad := (hb 2 (by norm_num)).2
    rw [← hab] at hbad
    nlinarith only [hbad, mul_pos (sub_pos.mpr hpow) hA]
  · have hsign (z : ℝ) (hz : 1 < z) : 0 < z ^ (β - γ) - 1 := by
      have := Real.rpow_lt_rpow_of_exponent_lt hz (sub_pos.mpr hd)
      simpa using (sub_pos.mpr (show z ^ (0 : ℝ) < z ^ (β - γ) from this))
    have hb (z : ℝ) (hz : 1 < z) : A ≤ z ^ δ * B ∧ B ≤ z ^ δ * A := by
      obtain ⟨b, a⟩ := two_step_signs m w c β γ δ z hz h
      exact ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_right (by simpa [mul_comm] using b) (hsign z hz)),
        sub_nonneg.mp (nonneg_of_mul_nonneg_right (by simpa [mul_comm] using a) (hsign z hz))⟩
    have hab : A = B :=
      le_antisymm (ge_of_tendsto hpB (Eventually.of_forall fun n => (hb (M n) (hM n)).1))
        (ge_of_tendsto hpA (Eventually.of_forall fun n => (hb (M n) (hM n)).2))
    refine ⟨mul_nonneg (sub_nonneg.mpr hd.le) ?_, hab⟩
    by_contra! hδ
    have hpow : (2 : ℝ) ^ δ < 1 := by
      simpa using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hδ
    have hbad := (hb 2 (by norm_num)).2
    rw [← hab] at hbad
    nlinarith only [hbad, mul_pos (sub_pos.mpr hpow) hA]


/-- An integrable function that is strictly positive almost everywhere has positive integral
on a nonzero measure space. -/
theorem integral_pos_of_ae_pos {m : Measure ℝ} (hm : m ≠ 0)
    {f : ℝ → ℝ} (hi : Integrable f m) (hp : ∀ᵐ x ∂m, 0 < f x) :
    0 < ∫ x, f x ∂m := by
  have hn := integral_nonneg_of_ae (hp.mono fun _ hx => hx.le)
  apply lt_of_le_of_ne hn
  intro h0
  have hz := (integral_eq_zero_iff_of_nonneg_ae (hp.mono fun _ hx => hx.le) hi).mp h0.symm
  have hf : ∀ᵐ x ∂m, False := by
    filter_upwards [hp, hz] with x hxp hxz
    exact hxp.ne' hxz
  exact hm (by simpa using hf)

theorem integral_lt_of_ae_lt {m : Measure ℝ} (hm : m ≠ 0) {f g : ℝ → ℝ}
    (hf : Integrable f m) (hg : Integrable g m) (hlt : ∀ᵐ x ∂m, f x < g x) :
    (∫ x, f x ∂m) < ∫ x, g x ∂m := by
  have hi := integral_pos_of_ae_pos hm (hg.sub hf) (hlt.mono fun x hx => sub_pos.mpr hx)
  simp only [Pi.sub_apply] at hi
  rw [integral_sub hg hf] at hi
  exact sub_pos.mp hi

/-- Positive exponents strictly increase the right relative mass, and negative exponents
strictly increase the left relative mass. The statements apply to all strictly split
integrable kernels, including the Riemann–Liouville kernel. -/
theorem power_mass_order (m : Measure ℝ) [IsFiniteMeasure m] (c μ : ℝ)
    (hc : 0 < c)
    (hAl : 0 < m.real (Iic c)) (hAr : 0 < m.real (Ioi c))
    (hL : ∀ᵐ x ∂(m.restrict (Iic c)), 0 < x ∧ x < c)
    (hR : ∀ᵐ x ∂(m.restrict (Ioi c)), c < x)
    (hi : Integrable (fun x : ℝ => x ^ μ) m) :
    let AL := m.real (Iic c)
    let AR := m.real (Ioi c)
    let BL := ∫ x in Iic c, x ^ μ ∂m
    let BR := ∫ x in Ioi c, x ^ μ ∂m
    0 < BL ∧ 0 < BR ∧
      (0 < μ → AR * BL < AL * BR) ∧
      (μ < 0 → AL * BR < AR * BL) := by
  intro AL AR BL BR
  have hl : m.restrict (Iic c) ≠ 0 := by
    intro hz
    have hz' : (m.restrict (Iic c)).real univ = 0 := by simp [hz]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hz'
    exact hAl.ne' hz'
  have hr : m.restrict (Ioi c) ≠ 0 := by
    intro hz
    have hz' : (m.restrict (Ioi c)).real univ = 0 := by simp [hz]
    rw [Measure.real, Measure.restrict_apply MeasurableSet.univ, univ_inter] at hz'
    exact hAr.ne' hz'
  refine ⟨integral_pos_of_ae_pos hl hi.restrict (hL.mono fun _ hx => Real.rpow_pos_of_pos hx.1 _),
    integral_pos_of_ae_pos hr hi.restrict (hR.mono fun _ hx => Real.rpow_pos_of_pos (hc.trans hx) _),
    ?_, ?_⟩
  · intro hp
    have hbl := integral_lt_of_ae_lt hl hi.restrict (integrable_const (c ^ μ))
      (hL.mono fun _ hx => Real.rpow_lt_rpow hx.1.le hx.2 hp)
    have hbr := integral_lt_of_ae_lt hr (integrable_const (c ^ μ)) hi.restrict
      (hR.mono fun _ hx => Real.rpow_lt_rpow hc.le hx hp)
    simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, smul_eq_mul] at hbl hbr
    calc
      AR * BL < AR * (AL * c ^ μ) := mul_lt_mul_of_pos_left hbl hAr
      _ = AL * (AR * c ^ μ) := by ring
      _ < AL * BR := mul_lt_mul_of_pos_left hbr hAl
  · intro hp
    have hbl := integral_lt_of_ae_lt hl (integrable_const (c ^ μ)) hi.restrict
      (hL.mono fun _ hx => Real.rpow_lt_rpow_of_neg hx.1 hx.2 hp)
    have hbr := integral_lt_of_ae_lt hr hi.restrict (integrable_const (c ^ μ))
      (hR.mono fun _ hx => Real.rpow_lt_rpow_of_neg hc hx hp)
    simp only [integral_const, Measure.real, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, smul_eq_mul] at hbl hbr
    calc
      AL * BR < AL * (AR * c ^ μ) := mul_lt_mul_of_pos_left hbr hAl
      _ = AR * (AL * c ^ μ) := by ring
      _ < AR * BL := mul_lt_mul_of_pos_left hbl hAr

/-- Sharp necessity in the source power-weight comparison. The hypotheses on the kernel
are positivity of its two half-masses and integrability of the given power. -/
theorem power_weight_necessity (m w : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure w]
    (c μ β γ δ : ℝ) (hc : 0 < c)
    (hAl : 0 < m.real (Iic c)) (hAr : 0 < m.real (Ioi c))
    (hL : ∀ᵐ x ∂(m.restrict (Iic c)), 0 < x ∧ x < c)
    (hR : ∀ᵐ x ∂(m.restrict (Ioi c)), c < x)
    (hi : Integrable (fun x : ℝ => x ^ μ) m)
    (hwL : w.real (Iic c) = ∫ x in Iic c, x ^ μ ∂m)
    (hwR : w.real (Ioi c) = ∫ x in Ioi c, x ^ μ ∂m)
    (h : ∀ f : ℝ → ℝ, Continuous f → (∀ x, 0 < f x) → comparison m w β γ δ f) :
    β = γ ∨ (μ = 0 ∧ 0 ≤ (β - γ) * δ) := by
  obtain ⟨hBl, hBr, hgt, hlt⟩ := power_mass_order m c μ hc hAl hAr hL hR hi
  rw [← hwL] at hBl
  rw [← hwR] at hBr
  rcases unrestricted_necessity m w c β γ δ (mul_pos hAl hBr) (mul_pos hAr hBl) h with
    heq | ⟨hd, hm⟩
  · exact Or.inl heq
  refine Or.inr ⟨?_, hd⟩
  rcases lt_trichotomy μ 0 with hμ | hμ | hμ
  · exact ((hlt hμ).ne (by simpa [hwL, hwR] using hm)).elim
  · exact hμ
  · exact ((hgt hμ).ne (by simpa [hwL, hwR] using hm.symm)).elim

end FractionalRatio

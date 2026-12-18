import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-
FORM-21195. L. Matejicka, "Note to an Open Problem", Mathematica Aeterna 3 (2013), no. 3, 215-220.
Huang's problem (Open Problem 1.1 there): for continuous f >= 0 on [0,1] with
  (1)  int_t^1 f^g >= int_t^1 x^g   for all t in [0,1],
does (2)  int_0^1 f^(a+b) >= int_0^1 x^a f^b  hold when a, b >= 0, a + b < g?
Section 3 asks what has to be added to (1) so that (2) holds for a, b >= 0, a + b < g.
See SOLUTION.md for scope and prior art.
-/

open Set MeasureTheory intervalIntegral

namespace HuangMatejicka

/-- `f ≥ 0` is a continuous function on `[0,1]`. -/
def Adm (f : ℝ → ℝ) : Prop :=
  ContinuousOn f (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ f x

/-- Condition (1): `∫_t^1 f^γ ≥ ∫_t^1 x^γ` for every `t ∈ [0,1]`. -/
def Tail (γ : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, (∫ x in t..1, x ^ γ) ≤ ∫ x in t..1, f x ^ γ

/-- Inequality (2): `∫_0^1 f^{α+β} ≥ ∫_0^1 x^α f^β`. -/
def Ineq (α β : ℝ) (f : ℝ → ℝ) : Prop :=
  (∫ x in (0 : ℝ)..1, x ^ α * f x ^ β) ≤ ∫ x in (0 : ℝ)..1, f x ^ (α + β)

/-! ### Preliminaries -/

lemma int_pow {p : ℝ} (hp : 0 ≤ p) : (∫ x in (0 : ℝ)..1, x ^ p) = 1 / (p + 1) := by
  rw [integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith : p + 1 ≠ 0), sub_zero]

lemma adm_pow {f : ℝ → ℝ} (hf : Adm f) {p : ℝ} (hp : 0 ≤ p) :
    ContinuousOn (fun x => f x ^ p) (Icc 0 1) :=
  hf.1.rpow_const fun _ _ => Or.inr hp

lemma id_pow {p : ℝ} (hp : 0 ≤ p) : ContinuousOn (fun x : ℝ => x ^ p) (Icc 0 1) :=
  continuousOn_id.rpow_const fun _ _ => Or.inr hp

lemma ii {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) : IntervalIntegrable g volume 0 1 :=
  ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le zero_le_one])

lemma young {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a + b) :
    x ^ a * y ^ b ≤ a / (a + b) * x ^ (a + b) + b / (a + b) * y ^ (a + b) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (div_nonneg ha hab.le) (div_nonneg hb hab.le)
    (Real.rpow_nonneg hx (a + b)) (Real.rpow_nonneg hy (a + b)) (by field_simp)
  rwa [← Real.rpow_mul hx, ← Real.rpow_mul hy, mul_div_cancel₀ _ hab.ne',
    mul_div_cancel₀ _ hab.ne'] at h

/-- If all tail integrals of `h` are nonnegative, so is `∫_0^1 x^p h` for `p > 0`. -/
lemma weighted {h : ℝ → ℝ} (hi : IntervalIntegrable h volume 0 1) (hc : ContinuousOn h (Ioo 0 1))
    (ht : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in t..1, h x) {p : ℝ} (hp : 0 < p) :
    0 ≤ ∫ x in (0 : ℝ)..1, x ^ p * h x := by
  have hV : ContinuousOn (fun t => -∫ x in t..1, h x) (uIcc 0 1) := by
    refine (continuousOn_primitive_interval_left ?_).neg
    rw [uIcc_of_le zero_le_one, integrableOn_Icc_iff_integrableOn_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hi
  have key := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
    (u := fun x => x ^ p) (u' := fun x => p * x ^ (p - 1))
    (v := fun t => -∫ x in t..1, h x) (v' := h)
    (continuousOn_id.rpow_const fun _ _ => Or.inr hp.le) hV
    (fun x hx => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      exact Real.hasDerivAt_rpow_const (Or.inl hx.1.ne'))
    (fun x hx => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      have h1 := integral_hasDerivAt_left (a := x) (b := 1) (f := h)
        (hi.mono_set (by
          rw [uIcc_of_le hx.2.le, uIcc_of_le zero_le_one]
          exact Icc_subset_Icc_left hx.1.le))
        (hc.stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hc.continuousAt (isOpen_Ioo.mem_nhds hx))
      have h2 := h1.neg
      rw [neg_neg] at h2
      exact h2)
    ((intervalIntegrable_rpow' (by linarith)).const_mul p) hi
  rw [key]
  have h0 : (0 : ℝ) ≤ ∫ x in (0 : ℝ)..1, p * x ^ (p - 1) * ∫ y in x..1, h y :=
    integral_nonneg zero_le_one fun x hx =>
      mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hx.1 _)) (ht x hx)
  have h1 : (∫ x in (0 : ℝ)..1, p * x ^ (p - 1) * -∫ y in x..1, h y)
      = -∫ x in (0 : ℝ)..1, p * x ^ (p - 1) * ∫ y in x..1, h y := by
    rw [← intervalIntegral.integral_neg]
    exact integral_congr fun x _ => by ring
  rw [h1]
  simp [Real.zero_rpow hp.ne', h0]

/-! ### The added condition: one moment inequality per value of `α + β` -/

/-- Young's inequality reduces (2) to its `β = 0` member with the same `α + β`. -/
theorem ineq_of_moment {f : ℝ → ℝ} (hf : Adm f) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : 0 < α + β → 1 / (α + β + 1) ≤ ∫ x in (0 : ℝ)..1, f x ^ (α + β)) : Ineq α β f := by
  rcases (add_nonneg hα hβ).eq_or_lt with h0 | h0
  · have ha : α = 0 := by linarith
    have hb : β = 0 := by linarith
    subst ha hb
    simp [Ineq]
  · have hm := h h0
    have hI : (∫ x in (0 : ℝ)..1, x ^ α * f x ^ β) ≤
        ∫ x in (0 : ℝ)..1, (α / (α + β) * x ^ (α + β) + β / (α + β) * f x ^ (α + β)) := by
      refine integral_mono_on zero_le_one (ii ((id_pow hα).mul (adm_pow hf hβ)))
        (ii (((id_pow h0.le).const_mul _).add ((adm_pow hf h0.le).const_mul _)))
        fun x hx => young hx.1 (hf.2 x hx) hα hβ h0
    rw [intervalIntegral.integral_add (ii ((id_pow h0.le).const_mul _))
      (ii ((adm_pow hf h0.le).const_mul _)), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, int_pow h0.le] at hI
    unfold Ineq
    have h2 : α / (α + β) * (1 / (α + β + 1)) ≤
        α / (α + β) * ∫ x in (0 : ℝ)..1, f x ^ (α + β) :=
      mul_le_mul_of_nonneg_left hm (div_nonneg hα h0.le)
    have h3 : α / (α + β) + β / (α + β) = 1 := by field_simp
    calc _ ≤ _ := hI
      _ ≤ (α / (α + β) + β / (α + β)) * ∫ x in (0 : ℝ)..1, f x ^ (α + β) := by
        rw [add_mul]; linarith
      _ = _ := by rw [h3, one_mul]

/-- For each fixed `σ > 0`, inequality (2) on the whole segment `α + β = σ` is equivalent to the
single inequality `∫_0^1 f^σ ≥ 1/(σ+1)`. -/
theorem ineq_segment_iff {f : ℝ → ℝ} (hf : Adm f) {σ : ℝ} (hσ : 0 < σ) :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β = σ → Ineq α β f) ↔
      1 / (σ + 1) ≤ ∫ x in (0 : ℝ)..1, f x ^ σ := by
  constructor
  · intro h
    have := h σ 0 hσ.le le_rfl (add_zero σ)
    simpa [Ineq, int_pow hσ.le] using this
  · rintro h α β hα hβ rfl
    exact ineq_of_moment hf hα hβ fun _ => h

/-- **Section 3.** An added condition that is necessary and sufficient: inequality (2) holds for
all `α, β ≥ 0` with `α + β < γ` iff `∫_0^1 f^σ ≥ 1/(σ+1)` for every `0 < σ < γ`. -/
theorem added_condition_iff {f : ℝ → ℝ} (hf : Adm f) {γ : ℝ} :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → α + β < γ → Ineq α β f) ↔
      ∀ σ : ℝ, 0 < σ → σ < γ → 1 / (σ + 1) ≤ ∫ x in (0 : ℝ)..1, f x ^ σ := by
  constructor
  · intro h σ hσ hσγ
    exact (ineq_segment_iff hf hσ).1 fun α β hα hβ e => h α β hα hβ (by linarith)
  · intro h α β hα hβ hl
    exact ineq_of_moment hf hα hβ fun h0 => h _ h0 hl

/-! ### The exact region in which (1) alone suffices -/

/-- Huang, Theorem 3.1 (2012): (1) implies (2) when `α + β ≥ γ`. -/
theorem huang {f : ℝ → ℝ} (hf : Adm f) {γ α β : ℝ} (hγ : 0 < γ) (hT : Tail γ f) (hα : 0 ≤ α)
    (hβ : 0 ≤ β) (h : γ ≤ α + β) : Ineq α β f := by
  refine ineq_of_moment hf hα hβ fun hs => ?_
  set σ := α + β
  rcases h.eq_or_lt with e | hlt
  · have := hT 0 ⟨le_rfl, zero_le_one⟩
    rwa [int_pow hγ.le, e] at this
  have hcont : ContinuousOn (fun x => f x ^ γ - x ^ γ) (Icc 0 1) :=
    (adm_pow hf hγ.le).sub (id_pow hγ.le)
  have hsub : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ ∫ x in t..1, (f x ^ γ - x ^ γ) := by
    intro t ht
    have hu : uIcc t 1 ⊆ Icc 0 1 := by
      rw [uIcc_of_le ht.2]; exact Icc_subset_Icc_left ht.1
    rw [intervalIntegral.integral_sub ((adm_pow hf hγ.le).mono hu).intervalIntegrable
      ((id_pow hγ.le).mono hu).intervalIntegrable]
    exact sub_nonneg.2 (hT t ht)
  have hw := weighted (ii hcont) (hcont.mono Ioo_subset_Icc_self) hsub (sub_pos.2 hlt)
  have he : (∫ x in (0 : ℝ)..1, x ^ (σ - γ) * (f x ^ γ - x ^ γ)) =
      (∫ x in (0 : ℝ)..1, x ^ (σ - γ) * f x ^ γ) - 1 / (σ + 1) := by
    have hA : IntervalIntegrable (fun x => x ^ (σ - γ) * f x ^ γ) volume 0 1 :=
      ii ((id_pow (sub_nonneg.2 h)).mul (adm_pow hf hγ.le))
    rw [← int_pow hs.le, ← intervalIntegral.integral_sub hA (ii (id_pow hs.le))]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    have : x ^ (σ - γ) * x ^ γ = x ^ σ := by
      rw [← Real.rpow_add_of_nonneg hx.1 (sub_nonneg.2 h) hγ.le, sub_add_cancel]
    simp only [mul_sub, this]
  rw [he] at hw
  have hy : (∫ x in (0 : ℝ)..1, x ^ (σ - γ) * f x ^ γ) ≤
      ∫ x in (0 : ℝ)..1, ((σ - γ) / σ * x ^ σ + γ / σ * f x ^ σ) := by
    refine integral_mono_on zero_le_one
      (ii ((id_pow (sub_nonneg.2 h)).mul (adm_pow hf hγ.le)))
      (ii (((id_pow hs.le).const_mul _).add ((adm_pow hf hs.le).const_mul _))) fun x hx => ?_
    have := young hx.1 (hf.2 x hx) (sub_nonneg.2 h) hγ.le (by linarith : 0 < σ - γ + γ)
    simpa only [sub_add_cancel] using this
  rw [intervalIntegral.integral_add (ii ((id_pow hs.le).const_mul _))
    (ii ((adm_pow hf hs.le).const_mul _)), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, int_pow hs.le] at hy
  have hσ : σ ≠ 0 := hs.ne'
  have e1 : (σ - γ) / σ = 1 - γ / σ := by field_simp
  have hg : 0 < γ / σ := div_pos hγ hs
  rw [e1] at hy
  have : γ / σ * (1 / (σ + 1)) ≤ γ / σ * ∫ x in (0 : ℝ)..1, f x ^ σ := by linarith
  exact le_of_mul_le_mul_left this hg

/-- The witness `x ↦ c x^s` with `c^γ = (γ s + 1)/(γ + 1)`. -/
noncomputable def pw (γ s : ℝ) (x : ℝ) : ℝ := ((γ * s + 1) / (γ + 1)) ^ (1 / γ) * x ^ s

lemma base_pos {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) : 0 < (γ * s + 1) / (γ + 1) := by positivity

lemma pw_adm {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) : Adm (pw γ s) :=
  ⟨(id_pow (by linarith)).const_mul _, fun _ hx =>
    mul_nonneg (Real.rpow_nonneg (base_pos hγ hs).le _) (Real.rpow_nonneg hx.1 _)⟩

lemma pw_pow {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) {x : ℝ} (hx : 0 ≤ x) (p : ℝ) :
    pw γ s x ^ p = ((γ * s + 1) / (γ + 1)) ^ (p / γ) * x ^ (s * p) := by
  have hb := base_pos hγ hs
  rw [pw, Real.mul_rpow (Real.rpow_nonneg hb.le _) (Real.rpow_nonneg hx _), ← Real.rpow_mul hb.le,
    ← Real.rpow_mul hx, one_div_mul_eq_div]

lemma pw_tail_int {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∫ x in t..1, pw γ s x ^ γ) = (1 - t ^ (γ * s + 1)) / (γ + 1) := by
  have hs0 : 0 < s := by linarith
  have e : (∫ x in t..1, pw γ s x ^ γ) =
      ∫ x in t..1, (γ * s + 1) / (γ + 1) * x ^ (s * γ) := by
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le ht.2] at hx
    simp only [pw_pow hγ hs (ht.1.trans hx.1), div_self hγ.ne', Real.rpow_one]
  have hsg : 0 < s * γ := by positivity
  rw [e, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    mul_comm s γ]
  have : γ * s + 1 ≠ 0 := by positivity
  field_simp

/-- The witness satisfies (1), with equality at `t = 0`. -/
theorem pw_tail {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) : Tail γ (pw γ s) := by
  intro t ht
  rw [pw_tail_int hγ hs ht, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
  have h1 : t ^ (γ * s + 1) ≤ t ^ (γ + 1) :=
    Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 (by linarith) (by nlinarith)
  gcongr

/-- **The witness violates (2)** for every `s > 1` with `α + s β < γ`. -/
theorem pw_fails {γ α β s : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 ≤ β) (hs : 1 < s)
    (h : α + s * β < γ) : ¬ Ineq α β (pw γ s) := by
  have hs0 : 0 < s := by linarith
  have hb := base_pos hγ hs
  have hsb : 0 ≤ s * β := by positivity
  set B := (γ * s + 1) / (γ + 1) with hB
  have eL : (∫ x in (0 : ℝ)..1, x ^ α * pw γ s x ^ β) = B ^ (β / γ) * (1 / (α + s * β + 1)) := by
    rw [← int_pow (by positivity), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [pw_pow hγ hs hx.1, Real.rpow_add_of_nonneg hx.1 hα.le hsb, ← hB]
    ring
  have eR : (∫ x in (0 : ℝ)..1, pw γ s x ^ (α + β)) =
      B ^ (α / γ) * B ^ (β / γ) * (1 / (s * (α + β) + 1)) := by
    rw [← int_pow (by positivity), ← intervalIntegral.integral_const_mul]
    refine integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    simp only [pw_pow hγ hs hx.1, ← hB, add_div, Real.rpow_add hb]
  have hBern : B ^ (α / γ) ≤ 1 + α * (s - 1) / (γ + 1) := by
    have e : B = 1 + γ * (s - 1) / (γ + 1) := by rw [hB]; field_simp; ring
    have h1 := rpow_one_add_le_one_add_mul_self (s := γ * (s - 1) / (γ + 1)) (p := α / γ)
      (by have : 0 ≤ γ * (s - 1) / (γ + 1) := by
            have := sub_pos.2 hs
            positivity
          linarith) (by positivity) (by rw [div_le_one hγ]; linarith)
    rw [← e] at h1
    calc _ ≤ _ := h1
      _ = _ := by field_simp
  have key : (1 + α * (s - 1) / (γ + 1)) * (α + s * β + 1) < s * (α + β) + 1 := by
    have hg1 : 0 < γ + 1 := by linarith
    have hp : 0 < α * (s - 1) := mul_pos hα (by linarith)
    have : α * (s - 1) / (γ + 1) * (α + s * β + 1) < α * (s - 1) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hg1]
      exact mul_lt_mul_of_pos_left (by linarith) hp
    linarith [this]
  unfold Ineq
  rw [eL, eR, not_le]
  have hbp : 0 < B ^ (β / γ) := Real.rpow_pos_of_pos hb _
  rw [mul_comm (B ^ (α / γ)), mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ hbp
  rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  calc B ^ (α / γ) * (α + s * β + 1) ≤ (1 + α * (s - 1) / (γ + 1)) * (α + s * β + 1) :=
        mul_le_mul_of_nonneg_right hBern (by positivity)
    _ < _ := key

/-- **Exact region.** For `γ > 0` and `α, β ≥ 0`, condition (1) forces inequality (2) for every
admissible `f` if and only if `α = 0` or `α + β ≥ γ`. -/
theorem exact_region {γ α β : ℝ} (hγ : 0 < γ) (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    (∀ f : ℝ → ℝ, Adm f → Tail γ f → Ineq α β f) ↔ (α = 0 ∨ γ ≤ α + β) := by
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_le] at hc
    have hα' : 0 < α := lt_of_le_of_ne hα (Ne.symm hc.1)
    have hd : 0 < γ - (α + β) := sub_pos.2 hc.2
    have hs : 1 < 1 + (γ - (α + β)) / (β + 1) := by
      have : 0 < (γ - (α + β)) / (β + 1) := by positivity
      linarith
    refine pw_fails hγ hα' hβ hs ?_ (h _ (pw_adm hγ hs) (pw_tail hγ hs))
    have : (γ - (α + β)) / (β + 1) * β < γ - (α + β) := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · rintro (rfl | h) f hf hT
    · simp [Ineq]
    · exact huang hf hγ hT hα hβ h

/-- **Section 3, with condition (1) kept.** For admissible `f` satisfying (1), inequality (2) holds
for all `α, β ≥ 0` iff `∫_0^1 f^σ ≥ 1/(σ+1)` for every `0 < σ < γ`. -/
theorem added_condition_full {f : ℝ → ℝ} (hf : Adm f) {γ : ℝ} (hγ : 0 < γ) (hT : Tail γ f) :
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → Ineq α β f) ↔
      ∀ σ : ℝ, 0 < σ → σ < γ → 1 / (σ + 1) ≤ ∫ x in (0 : ℝ)..1, f x ^ σ := by
  rw [← added_condition_iff hf]
  refine ⟨fun h α β hα hβ _ => h α β hα hβ, fun h α β hα hβ => ?_⟩
  rcases lt_or_ge (α + β) γ with hl | hl
  · exact h α β hα hβ hl
  · exact huang hf hγ hT hα hβ hl

/-! ### Smoothness, monotonicity, convexity, equality in (1) or nearness to `x` do not help -/

lemma pw_near {γ s : ℝ} (hγ : 0 < γ) (hs : 1 < s) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |pw γ s x - x| ≤ Real.exp (s - 1) - 1 := by
  have hb := base_pos hγ hs
  have hs' : 0 < s - 1 := sub_pos.2 hs
  have eB : (γ * s + 1) / (γ + 1) = 1 + γ * (s - 1) / (γ + 1) := by field_simp; ring
  have hB1 : 1 ≤ (γ * s + 1) / (γ + 1) := by
    rw [eB]
    have : 0 ≤ γ * (s - 1) / (γ + 1) := by positivity
    linarith
  have hc1 : 1 ≤ ((γ * s + 1) / (γ + 1)) ^ (1 / γ) := Real.one_le_rpow hB1 (by positivity)
  have hc2 : ((γ * s + 1) / (γ + 1)) ^ (1 / γ) ≤ Real.exp (s - 1) := by
    have h1 : (γ * s + 1) / (γ + 1) ≤ Real.exp ((s - 1) * γ) := by
      rw [eB]
      have h2 : γ * (s - 1) / (γ + 1) ≤ γ * (s - 1) :=
        div_le_self (by positivity) (by linarith)
      have h3 := Real.add_one_le_exp ((s - 1) * γ)
      linarith [mul_comm (s - 1) γ]
    calc _ ≤ Real.exp ((s - 1) * γ) ^ (1 / γ) := Real.rpow_le_rpow hb.le h1 (by positivity)
      _ = Real.exp (s - 1) := by
        rw [← Real.exp_mul]
        congr 1
        field_simp
  have hxs : x ^ s ≤ x := by
    simpa using Real.rpow_le_rpow_of_exponent_ge' hx.1 hx.2 zero_le_one hs.le
  have hxs' : 1 + s * (x - 1) ≤ x ^ s := by
    have := one_add_mul_self_le_rpow_one_add (s := x - 1) (by linarith [hx.1]) hs.le
    rwa [add_sub_cancel] at this
  have hx0 : 0 ≤ x ^ s := Real.rpow_nonneg hx.1 _
  have he := Real.add_one_le_exp (s - 1)
  unfold pw
  set c := ((γ * s + 1) / (γ + 1)) ^ (1 / γ)
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hc1) hx0, mul_nonneg hs'.le hx.1]
  · nlinarith [mul_nonneg (sub_nonneg.2 hc1) (sub_nonneg.2 hx.2),
      mul_nonneg (zero_le_one.trans hc1) (sub_nonneg.2 hxs)]

/-- In the whole region `α > 0`, `α + β < γ` there are counterexamples to (1) ⇒ (2) that are
`C¹`, strictly increasing, convex, vanish at `0`, have equality at `t = 0` in (1), and are as
close to `x` as we like. So none of these properties is an admissible "added condition". -/
theorem regularity_insufficient {γ α β ε : ℝ} (hγ : 0 < γ) (hα : 0 < α) (hβ : 0 ≤ β)
    (h : α + β < γ) (hε : 0 < ε) :
    ∃ f : ℝ → ℝ, Adm f ∧ Tail γ f ∧
      (∫ x in (0 : ℝ)..1, f x ^ γ) = (∫ x in (0 : ℝ)..1, x ^ γ) ∧
      ContDiff ℝ 1 f ∧ StrictMonoOn f (Icc 0 1) ∧ ConvexOn ℝ (Icc 0 1) f ∧ f 0 = 0 ∧
      (∀ x ∈ Icc (0 : ℝ) 1, |f x - x| ≤ ε) ∧ ¬ Ineq α β f := by
  have hd : 0 < γ - (α + β) := sub_pos.2 h
  have he1 : 0 < (γ - (α + β)) / (β + 1) := by positivity
  have he2 : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  obtain ⟨e, he0, hea, heb⟩ : ∃ e, 0 < e ∧ e ≤ (γ - (α + β)) / (β + 1) ∧ e ≤ Real.log (1 + ε) :=
    ⟨_, lt_min he1 he2, min_le_left _ _, min_le_right _ _⟩
  have hs : 1 < 1 + e := by linarith
  have hc : 0 < (( γ * (1 + e) + 1) / (γ + 1)) ^ (1 / γ) := Real.rpow_pos_of_pos (base_pos hγ hs) _
  refine ⟨pw γ (1 + e), pw_adm hγ hs, pw_tail hγ hs, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pw_tail_int hγ hs ⟨le_rfl, zero_le_one⟩, int_pow hγ.le,
      Real.zero_rpow (by nlinarith), sub_zero]
  · exact contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (by simpa using hs.le))
  · intro x hx y _ hxy
    exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.1 hxy (by linarith)) hc
  · exact ((convexOn_rpow hs.le).subset Icc_subset_Ici_self (convex_Icc 0 1)).smul hc.le
  · simp [pw, Real.zero_rpow (by linarith : 1 + e ≠ 0)]
  · intro x hx
    refine (pw_near hγ hs hx).trans ?_
    have : Real.exp e ≤ 1 + ε := by
      rw [← Real.exp_log (by linarith : 0 < 1 + ε)]
      exact Real.exp_le_exp.2 heb
    rw [add_sub_cancel_left]
    linarith
  · refine pw_fails hγ hα hβ hs ?_
    have : e * (β + 1) ≤ γ - (α + β) := (le_div_iff₀ (by linarith)).1 hea
    nlinarith

/-! ### One condition free of `α, β, γ` -/

/-- If `∫_t^1 log f ≥ ∫_t^1 log x` for every `t ∈ [0,1]`, then (2) holds for all `α, β ≥ 0`. -/
theorem ineq_of_log_tail {f : ℝ → ℝ} (hf : Adm f) (hpos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < f x)
    (hL : IntervalIntegrable (fun x => Real.log (f x)) volume 0 1)
    (hT : ∀ t ∈ Icc (0 : ℝ) 1, (∫ x in t..1, Real.log x) ≤ ∫ x in t..1, Real.log (f x))
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) : Ineq α β f := by
  refine ineq_of_moment hf hα hβ fun hs => ?_
  set σ := α + β
  have hlog : IntervalIntegrable (fun x => Real.log (f x) - Real.log x) volume 0 1 :=
    hL.sub intervalIntegrable_log'
  have hw := weighted hlog
    ((hf.1.mono Ioo_subset_Icc_self).log (fun x hx => (hpos x hx).ne') |>.sub
      (continuousOn_id.log fun x hx => hx.1.ne'))
    (fun t ht => by
      have hu : uIcc t 1 ⊆ uIcc 0 1 := by
        rw [uIcc_of_le ht.2, uIcc_of_le zero_le_one]; exact Icc_subset_Icc_left ht.1
      rw [intervalIntegral.integral_sub (hL.mono_set hu) intervalIntegrable_log']
      exact sub_nonneg.2 (hT t ht)) hs
  have hint : IntervalIntegrable (fun x => x ^ σ * (Real.log (f x) - Real.log x)) volume 0 1 :=
    hlog.continuousOn_mul (by rw [uIcc_of_le zero_le_one]; exact id_pow hs.le)
  have hmono : (∫ x in (0 : ℝ)..1, (x ^ σ + σ * (x ^ σ * (Real.log (f x) - Real.log x)))) ≤
      ∫ x in (0 : ℝ)..1, f x ^ σ := by
    refine integral_mono_on_of_le_Ioo zero_le_one ((ii (id_pow hs.le)).add (hint.const_mul σ))
      (ii (adm_pow hf hs.le)) fun x hx => ?_
    have hfx := hpos x hx
    have e : f x ^ σ = x ^ σ * Real.exp (σ * (Real.log (f x) - Real.log x)) := by
      rw [Real.rpow_def_of_pos hfx, Real.rpow_def_of_pos hx.1, ← Real.exp_add]
      congr 1
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left
      (Real.add_one_le_exp (σ * (Real.log (f x) - Real.log x))) (Real.rpow_nonneg hx.1.le σ)
    linarith
  rw [intervalIntegral.integral_add (ii (id_pow hs.le)) (hint.const_mul σ),
    intervalIntegral.integral_const_mul, int_pow hs.le] at hmono
  have := mul_nonneg hs.le hw
  linarith

/-! ### Non-vacuity -/

/-- `f = e x²` satisfies (1) for every `γ > 0` and (2) for all `α, β ≥ 0`, although `f x < x` on
`(0, 1/3)`: the added condition is strictly weaker than the pointwise bound `f x ≥ x`. -/
theorem beyond_pointwise : ∃ f : ℝ → ℝ, Adm f ∧ (∀ γ : ℝ, 0 < γ → Tail γ f) ∧
    (∀ α β : ℝ, 0 ≤ α → 0 ≤ β → Ineq α β f) ∧ ∀ x ∈ Ioo (0 : ℝ) (1 / 3), f x < x := by
  have hA : Adm fun x : ℝ => Real.exp 1 * x ^ (2 : ℝ) :=
    ⟨(id_pow zero_le_two).const_mul _, fun x hx =>
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hx.1 _)⟩
  have hI : ∀ σ : ℝ, 0 < σ → ∀ t ∈ Icc (0 : ℝ) 1,
      (∫ x in t..1, (Real.exp 1 * x ^ (2 : ℝ)) ^ σ) =
        Real.exp σ * ((1 - t ^ (2 * σ + 1)) / (2 * σ + 1)) := by
    intro σ hσ t ht
    have e : (∫ x in t..1, (Real.exp 1 * x ^ (2 : ℝ)) ^ σ) =
        ∫ x in t..1, Real.exp σ * x ^ (2 * σ) := by
      refine integral_congr fun x hx => ?_
      rw [uIcc_of_le ht.2] at hx
      have hx0 : 0 ≤ x := ht.1.trans hx.1
      simp only [Real.mul_rpow (Real.exp_pos 1).le (Real.rpow_nonneg hx0 _), Real.exp_one_rpow,
        ← Real.rpow_mul hx0]
    rw [e, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.one_rpow]
  have hE : ∀ σ : ℝ, 0 < σ → 1 / (σ + 1) ≤ Real.exp σ / (2 * σ + 1) := by
    intro σ hσ
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith [Real.add_one_le_exp σ]
  have hT : ∀ γ : ℝ, 0 < γ → Tail γ fun x : ℝ => Real.exp 1 * x ^ (2 : ℝ) := by
    intro γ hγ t ht
    rw [hI γ hγ t ht, integral_rpow (Or.inl (by linarith)), Real.one_rpow]
    have h1 : t ^ (2 * γ + 1) ≤ t ^ (γ + 1) :=
      Real.rpow_le_rpow_of_exponent_ge' ht.1 ht.2 (by linarith) (by linarith)
    have h2 : t ^ (γ + 1) ≤ 1 := Real.rpow_le_one ht.1 ht.2 (by linarith)
    calc (1 - t ^ (γ + 1)) / (γ + 1) = 1 / (γ + 1) * (1 - t ^ (γ + 1)) := by ring
      _ ≤ Real.exp γ / (2 * γ + 1) * (1 - t ^ (2 * γ + 1)) :=
        mul_le_mul (hE γ hγ) (by linarith) (by linarith) (by positivity)
      _ = _ := by ring
  refine ⟨_, hA, hT, fun α β hα hβ => ?_, fun x hx => ?_⟩
  · refine ineq_of_moment hA hα hβ fun hs => ?_
    rw [hI _ hs 0 ⟨le_rfl, zero_le_one⟩, Real.zero_rpow (by linarith), sub_zero, mul_one_div]
    exact hE _ hs
  · have h3 := Real.exp_one_lt_d9
    have : Real.exp 1 * x < 1 := by nlinarith [hx.1, hx.2]
    simp only [Real.rpow_two]
    nlinarith [mul_lt_mul_of_pos_right this hx.1]

end HuangMatejicka

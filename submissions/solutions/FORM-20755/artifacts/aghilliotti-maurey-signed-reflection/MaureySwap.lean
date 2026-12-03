import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval

namespace MaureySwap

noncomputable section

private def half : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def sign (x : I) : ℝ :=
  if (x : ℝ) < 1 / 2 then 1 else if 1 / 2 < (x : ℝ) then -1 else 0

private theorem measurable_sign : Measurable sign := by
  unfold sign
  apply Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
  · exact measurable_const
  · exact Measurable.ite (measurableSet_lt measurable_const measurable_subtype_coe)
      measurable_const measurable_const

private theorem sign_reflect (x : I) : sign (unitInterval.symm x) = -sign x := by
  unfold sign
  change (if 1 - (x : ℝ) < 1 / 2 then (1 : ℝ) else
    if 1 / 2 < 1 - (x : ℝ) then -1 else 0) =
    -(if (x : ℝ) < 1 / 2 then 1 else if 1 / 2 < (x : ℝ) then -1 else 0)
  split_ifs <;> norm_num at * <;> linarith

private theorem sign_ne_midpoint :
    ∀ᵐ (x : I) ∂(volume : Measure I), (x : ℝ) ≠ 1 / 2 := by
  have h : ∀ᵐ x ∂(volume : Measure I), x ∉ ({half} : Set I) :=
    ae_iff.mpr (by simp)
  filter_upwards [h] with x hx he
  apply hx
  exact Set.mem_singleton_iff.mpr (Subtype.ext he)

private theorem abs_sign :
    ∀ᵐ x ∂(volume : Measure I), |sign x| = 1 := by
  filter_upwards [sign_ne_midpoint] with x hx
  unfold sign
  split_ifs <;> norm_num at *
  grind

variable {p : ℝ≥0∞}

abbrev IntervalLp (p : ℝ≥0∞) := Lp ℝ p (volume : Measure I)

private def swivel (h : IntervalLp p) (x : I) := sign x * h (unitInterval.symm x)

private theorem mem_swivel (h : IntervalLp p) :
    MemLp (swivel h) p (volume : Measure I) := by
  have hr := (Lp.memLp h).comp_measurePreserving unitInterval.measurePreserving_symm
  apply hr.of_le_mul (c := 1)
  · exact measurable_sign.aestronglyMeasurable.mul hr.aestronglyMeasurable
  · filter_upwards [abs_sign] with x hx
    simp [swivel, Real.norm_eq_abs, hx]

private def swap (h : IntervalLp p) : IntervalLp p :=
  (mem_swivel h).toLp (swivel h)

private theorem coe_swap (h : IntervalLp p) :
    (swap h : I → ℝ) =ᵐ[volume] swivel h :=
  (mem_swivel h).coeFn_toLp

private theorem add_swap (h k : IntervalLp p) : swap (h + k) = swap h + swap k := by
  apply Lp.ext
  have hadd := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (Lp.coeFn_add h k)
  filter_upwards [coe_swap (h+k), coe_swap h, coe_swap k,
    Lp.coeFn_add (swap h) (swap k), hadd] with x hl hh hk hs ha
  rw [hl, hs, Pi.add_apply, hh, hk]
  simp only [swivel, ha, Pi.add_apply, mul_add]

private theorem smul_swap (c : ℝ) (h : IntervalLp p) :
    swap (c • h) = c • swap h := by
  apply Lp.ext
  have hsmul := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae
    (Lp.coeFn_smul c h)
  filter_upwards [coe_swap (c • h), coe_swap h,
    Lp.coeFn_smul c (swap h), hsmul] with x hl hh hs ha
  rw [hl, hs, Pi.smul_apply, hh]
  simp only [swivel, ha, Pi.smul_apply, smul_eq_mul]
  ring

private theorem swap_norm (h : IntervalLp p) : ‖swap h‖ = ‖h‖ := by
  let hr := Lp.compMeasurePreserving unitInterval.symm unitInterval.measurePreserving_symm h
  have ha : ∀ᵐ x ∂(volume : Measure I), ‖swap h x‖ = ‖hr x‖ := by
    filter_upwards [coe_swap h, Lp.coeFn_compMeasurePreserving h
      unitInterval.measurePreserving_symm, abs_sign] with x hh hrx hx
    change hr x = h (unitInterval.symm x) at hrx
    rw [hh, hrx]
    simp [swivel, norm_mul, Real.norm_eq_abs, hx]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (ha.mono fun _ hx => hx.le))
    (Lp.norm_le_norm_of_ae_le (ha.mono fun _ hx => hx.ge)) |>.trans
    (Lp.norm_compMeasurePreserving h unitInterval.measurePreserving_symm)

variable [Fact (1 ≤ p)]

def swapOp : IntervalLp p →L[ℝ] IntervalLp p :=
  ({ toFun := swap, map_add' := add_swap, map_smul' := smul_swap } :
    IntervalLp p →ₗ[ℝ] IntervalLp p).mkContinuous 1 (by
      intro h
      change ‖swap h‖ ≤ 1 * ‖h‖
      simp [swap_norm])

theorem swap_square (h : IntervalLp p) : swapOp (swapOp h) = -h := by
  change swap (swap h) = -h
  apply Lp.ext
  have hinner := unitInterval.measurePreserving_symm.quasiMeasurePreserving.ae (coe_swap h)
  filter_upwards [coe_swap (swap h), hinner, abs_sign, Lp.coeFn_neg h] with x ho hi ha hn
  change swap h (unitInterval.symm x) = swivel h (unitInterval.symm x) at hi
  rw [ho, hn]
  unfold swivel
  rw [hi]
  simp only [swivel, sign_reflect, unitInterval.symm_symm, Pi.neg_apply]
  have hs : (sign x)^2 = 1 := by rw [← sq_abs, ha]; norm_num
  linear_combination -(h x) * hs

theorem skew_pairing (h : IntervalLp p) :
    ∫ x, h x * swapOp h x ∂(volume : Measure I) = 0 := by
  let g := fun x : I => h x * swivel h x
  have hg : ∀ x, g (unitInterval.symm x) = -g x := by
    intro x
    simp only [g, swivel, sign_reflect, unitInterval.symm_symm]
    ring
  have heq : (fun x => h x * swapOp h x) =ᵐ[(volume : Measure I)] g := by
    filter_upwards [coe_swap h] with x hx
    exact congrArg (h x * ·) hx
  rw [integral_congr_ae heq]
  have hi := unitInterval.measurePreserving_symm.integral_comp'
    (f := unitInterval.symmMeasurableEquiv) (g := g)
  change (∫ x, g (unitInterval.symm x) ∂(volume : Measure I)) =
    ∫ x, g x ∂(volume : Measure I) at hi
  simp only [hg, integral_neg] at hi
  linarith

def IsMeanZeroSign (A : Set I) (h : IntervalLp p) : Prop :=
  (∀ᵐ x ∂(volume : Measure I), h x ^ 2 = A.indicator (fun _ => (1 : ℝ)) x) ∧
  (∫ x, h x ∂(volume : Measure I)) = 0

/-- The source's mean-zero sign test for narrowness. -/
def Narrow (T : IntervalLp p →L[ℝ] IntervalLp p) : Prop :=
  ∀ A : Set I, MeasurableSet A → ∀ ε : ℝ, 0 < ε →
    ∃ h : IntervalLp p, IsMeanZeroSign A h ∧ ‖T h‖ < ε

/-- Zero in the topology of pointwise convergence against all L¹ tests,
pulled back to the set of signed indicators of A. -/
def weakStarZeroOnSigns (A : Set I) :
    Filter {h : IntervalLp p // IsMeanZeroSign A h} :=
  Filter.comap
    (fun h (g : IntervalLp 1) => ∫ x, h.val x * g x ∂(volume : Measure I))
    (𝓝 (0 : IntervalLp 1 → ℝ))

/-- Krasikova's vanishing weak-star pairing criterion. -/
def VanishingMaureyLimits (T : IntervalLp p →L[ℝ] IntervalLp p) : Prop :=
  ∀ A : Set I, MeasurableSet A →
    Tendsto
      (fun h : {h : IntervalLp p // IsMeanZeroSign A h} =>
        ∫ x, h.val x * T h.val x ∂(volume : Measure I))
      (weakStarZeroOnSigns A) (𝓝 0)

theorem maurey_limits : VanishingMaureyLimits (swapOp (p := p)) := by
  intro A _
  have heq :
      (fun h : {h : IntervalLp p // IsMeanZeroSign A h} =>
        ∫ x, h.val x * swapOp h.val x ∂(volume : Measure I)) = fun _ => 0 := by
    funext h
    exact skew_pairing h.val
  rw [heq]
  exact tendsto_const_nhds

theorem not_narrow : ¬ Narrow (swapOp (p := p)) := by
  intro hn
  obtain ⟨h, ⟨ha, -⟩, ht⟩ := hn Set.univ MeasurableSet.univ (1 / 2) (by norm_num)
  let c := Lp.const p (volume : Measure I) (1 : ℝ)
  have hc : ∀ᵐ x ∂(volume : Measure I), ‖h x‖ = ‖c x‖ := by
    filter_upwards [ha, Lp.coeFn_const (p := p) (μ := (volume : Measure I)) (c := (1 : ℝ))]
      with x hx hc
    change c x = 1 at hc
    simp only [Set.indicator_univ] at hx
    have hs : |h x| = 1 := by
      rw [abs_eq (by norm_num : (0 : ℝ) ≤ 1)]
      exact (sq_eq_one_iff).mp hx
    simpa [hc, Real.norm_eq_abs]
  have hnorm : ‖h‖ = ‖c‖ :=
    le_antisymm (Lp.norm_le_norm_of_ae_le (hc.mono fun _ hx => hx.le))
      (Lp.norm_le_norm_of_ae_le (hc.mono fun _ hx => hx.ge))
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one Fact.out)
  have h1 : ‖c‖ = 1 := by
    rw [show ‖c‖ = ‖(Lp.const p (volume : Measure I)) (1 : ℝ)‖ from rfl,
      Lp.norm_const (μ := (volume : Measure I)) (p := p) (c := (1 : ℝ)) hp0]
    simp [measureReal_def]
  change ‖swap h‖ < 1 / 2 at ht
  rw [swap_norm, hnorm, h1] at ht
  norm_num at ht

theorem problem_3_1 (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    ∃ T : IntervalLp p →L[ℝ] IntervalLp p,
      (∀ h, ‖T h‖ = ‖h‖) ∧
      (∀ h, T (T h) = -h) ∧
      (∀ h, (∫ x, h x * T h x ∂(volume : Measure I)) = 0) ∧
      VanishingMaureyLimits T ∧
      ¬ Narrow T :=
  ⟨swapOp, swap_norm, swap_square, skew_pairing, maurey_limits, not_narrow⟩

#print axioms problem_3_1

end

end MaureySwap

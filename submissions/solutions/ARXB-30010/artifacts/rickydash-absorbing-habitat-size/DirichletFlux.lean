import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/- The potential V and the flux j are divided by the positive diffusion coefficient.
   The primitive form applies also when a truncated top-hat has derivative corners. -/
namespace HabitatSize

open Set MeasureTheory

/-- An integrated stationary flux law and absorbing endpoints force zero density. -/
theorem integrated_zero (u V : ℝ → ℝ) (j L : ℝ) (hL : 0 < L)
    (hV : ContinuousOn V (Icc 0 L)) (hu0 : u 0 = 0) (huL : u L = 0)
    (hflux : ∀ x ∈ Icc 0 L, u x * Real.exp (-V x) - u 0 * Real.exp (-V 0) =
      j * ∫ s in (0 : ℝ)..x, Real.exp (-V s)) :
    j = 0 ∧ ∀ x ∈ Icc 0 L, u x = 0 := by
  have hw : ContinuousOn (fun s => Real.exp (-V s)) (Icc 0 L) :=
    Real.continuous_exp.comp_continuousOn hV.neg
  have pos : 0 < ∫ s in (0 : ℝ)..L, Real.exp (-V s) :=
    intervalIntegral.integral_pos hL hw (fun s _ => (Real.exp_pos _).le)
      ⟨0, ⟨le_rfl, hL.le⟩, Real.exp_pos _⟩
  have edge := hflux L ⟨hL.le, le_rfl⟩
  simp only [hu0, huL, zero_mul, sub_self] at edge
  have hj : j = 0 := (mul_eq_zero.mp edge.symm).resolve_right (ne_of_gt pos)
  refine ⟨hj, ?_⟩
  intro x hx
  have atx := hflux x hx
  simp only [hu0, zero_mul, sub_zero, hj] at atx
  exact (mul_eq_zero.mp atx).resolve_right (Real.exp_ne_zero _)

/-- If the weighted density has its stationary flux derivative on the open interval,
    the primitive law follows directly from the fundamental theorem of calculus. -/
theorem weighted_zero (u V : ℝ → ℝ) (j L : ℝ) (hL : 0 < L)
    (hV : ContinuousOn V (Icc 0 L))
    (hw : ContinuousOn (fun s => u s * Real.exp (-V s)) (Icc 0 L))
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hflow : ∀ x ∈ Ioo 0 L, HasDerivAt (fun s => u s * Real.exp (-V s))
      (j * Real.exp (-V x)) x) :
    j = 0 ∧ ∀ x ∈ Icc 0 L, u x = 0 := by
  apply integrated_zero u V j L hL hV hu0 huL
  intro x hx
  have hsub : Icc (0 : ℝ) x ⊆ Icc 0 L :=
    fun _ h => ⟨h.1, h.2.trans hx.2⟩
  have hc : ContinuousOn (fun s => j * Real.exp (-V s)) (Icc 0 x) :=
    continuousOn_const.mul (Real.continuous_exp.comp_continuousOn (hV.mono hsub).neg)
  have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 (hw.mono hsub)
    (fun s hs => hflow s ⟨hs.1, hs.2.trans_le hx.2⟩)
    (hc.intervalIntegrable_of_Icc hx.1)
  rw [intervalIntegral.integral_const_mul] at hf
  exact hf.symm

/-- Classical stationary drift-diffusion, for any differentiable potential. -/
theorem classical_zero (u V du dV : ℝ → ℝ) (j L : ℝ) (hL : 0 < L)
    (hu : ContinuousOn u (Icc 0 L)) (hV : ContinuousOn V (Icc 0 L))
    (hu0 : u 0 = 0) (huL : u L = 0)
    (hdu : ∀ x ∈ Ioo 0 L, HasDerivAt u (du x) x)
    (hdV : ∀ x ∈ Ioo 0 L, HasDerivAt V (dV x) x)
    (hflux : ∀ x ∈ Ioo 0 L, du x - u x * dV x = j) :
    j = 0 ∧ ∀ x ∈ Icc 0 L, u x = 0 := by
  apply weighted_zero u V j L hL hV
    (hu.mul (Real.continuous_exp.comp_continuousOn hV.neg)) hu0 huL
  intro x hx
  have hg := (hdu x hx).mul (hdV x hx).neg.exp
  change HasDerivAt (fun s => u s * Real.exp (-V s))
    (du x * Real.exp (-V x) + u x * (Real.exp (-V x) * (-dV x))) x at hg
  rw [← hflux x hx]
  convert hg using 1 <;> ring

end HabitatSize

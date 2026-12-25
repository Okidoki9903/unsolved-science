import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace PerceptionFronts

open Real Set

noncomputable def gap (t : ℝ) := (t-2) * exp t + t + 2
noncomputable def slope (t : ℝ) := (t-1) * exp t + 1

private theorem deriv_slope (t : ℝ) : HasDerivAt slope (t * exp t) t := by
  have h := (((hasDerivAt_id t).sub_const 1).mul (Real.hasDerivAt_exp t)).add_const 1
  convert h using 1
  · rfl
  · simp [id_eq]
    ring

private theorem deriv_gap (t : ℝ) : HasDerivAt gap (slope t) t := by
  have h := ((((hasDerivAt_id t).sub_const 2).mul (Real.hasDerivAt_exp t)).add (hasDerivAt_id t)).add_const 2
  convert h using 1
  · rfl
  · simp [slope, id_eq]
    ring

/-- Strict logarithmic-mean inequality in exponential coordinates. -/
theorem gap_pos {t : ℝ} (ht : 0 < t) : 0 < gap t := by
  have sm : StrictMonoOn slope (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (deriv_slope x).continuousAt)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(deriv_slope x).deriv]
      exact mul_pos hx (exp_pos x)
  have sg : ∀ x : ℝ, 0 < x → 0 < slope x := by
    intro x hx
    have q := sm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr hx.le) hx
    simpa [slope] using q
  have gm : StrictMonoOn gap (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (continuous_iff_continuousAt.mpr (fun x => (deriv_gap x).continuousAt)).continuousOn
    · intro x hx
      rw [interior_Ici] at hx
      rw [(deriv_gap x).deriv]
      exact sg x hx
  have q := gm (Set.mem_Ici.mpr (le_refl (0:ℝ))) (Set.mem_Ici.mpr ht.le) ht
  simpa [gap] using q

/-- A strictly ordered pair of positive far-field densities cannot satisfy both
the stationary flux relation and the symmetric-kernel jump relation. -/
theorem no_ordered_front (a b d γ : ℝ) (ha : 0 < a) (hab : a < b) (hd : 0 < d)
    (chemical : b = a * exp (γ*(b-a)/d))
    (balance : d*(b-a) = γ*(b^2-a^2)/2) : False := by
  have diff : 0 < b-a := by linarith
  have ps : 0 < a+b := by linarith
  have fac : (b-a) * (2*d-γ*(a+b)) = 0 := by nlinarith [balance]
  have ratio := (mul_eq_zero.mp fac).resolve_left (ne_of_gt diff)
  let t := 2*(b-a)/(a+b)
  have ht : 0 < t := div_pos (mul_pos (by norm_num) diff) ps
  have teq : γ*(b-a)/d = t := by
    dsimp [t]
    field_simp [hd.ne',ps.ne']
    nlinarith [congrArg (fun u : ℝ => u * (b-a)) ratio]
  rw [teq] at chemical
  have gpositive := mul_pos ha (gap_pos ht)
  have rel : t*(a+b) = 2*(b-a) := by
    dsimp [t]
    field_simp [ps.ne']
  have zero : a * gap t = 0 := by
    unfold gap
    calc
      _ = (t-2)*(a*exp t) + t*a + 2*a := by ring
      _ = 0 := by rw [← chemical]; nlinarith [rel]
  linarith

end PerceptionFronts

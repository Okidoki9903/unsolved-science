import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The critical values of the Finsler Rayleigh quotient need not be discrete

Mo Xiaohuan and Shen Zhongmin, "Recent developments and some open problems in Finsler geometry",
Chinese Science Bulletin 46 (2001), no. 13, 1059-1061, section 2, page 1060, state for a compact
Finsler manifold `(M, F)` and
`ε(f) = ∫_M [F^*(df)]² dμ / ∫_M f² dμ`, `f ∈ H_0^{1,2}(M)`:

> "ε has a discrete set of critical values (eigenvalues) λ₁ < λ₂ < ⋯."

This file refutes that statement for Finsler metrics in the usual sense (positively homogeneous,
not assumed reversible).  On the 2-torus `ℝ²/(2πℤ)²` take

  `F(x, y; v) = √(((a+1)/2)² v₁² + (a+1)⁴/(16 a³) v₂²) + ((a-1)/2) v₁`,
  `a(x)² = Φ'² + ½ (Φ'''/Φ' - (3/2)(Φ''/Φ')²)`,   `Φ(x) = x + e k(x)`,
  `k(x) = e^{-1/sin x} sin(1/sin x)` if `sin x > 0`, and `k(x) = 0` otherwise.

For every small `e > 0` this is a smooth strongly convex Randers metric with Busemann-Hausdorff
volume form `dx dy`; the value `1` is a critical value of `ε` and is the limit of critical values
`λ > 1` (`critical_values_accumulate`, `not_discrete_spectrum`).

Idea.  For `f = f(x)` the Euler-Lagrange equation is `p' = -λ f`, `f' = a² p` where `p ≥ 0` and
`f' = p` where `p ≤ 0`.  Where `p ≤ 0` it is `p'' = -λ p`.  Where `p ≥ 0` it is `p'' = -λ a² p`,
and at `λ = 1` this has the explicit solutions `sin(Φ(x) - Φ(s))/√Φ'(x)`.  A solution that starts
its rising phase at `s` closes up after one period for exactly one `λ = Λ(s)`, up to a jump of the
slope of `p`, and the jump vanishes exactly at critical points of `Λ`.  Since `Λ(s) - 1` has the
sign of `k(s)` near `s = 0`, the function `Λ` has local maxima with values `> 1` tending to `1`.

Functions on the torus `ℝ²/(2πℤ)²` are functions on `ℝ × ℝ` that are `2π`-periodic in both
variables.
-/

open Polynomial Real Filter Set MeasureTheory
open scoped Topology ContDiff NNReal

namespace FinslerSpectrum

noncomputable section

/-! ### The statement -/

/-- `f` is `2π`-periodic in both variables, i.e. a function on the torus `ℝ²/(2πℤ)²`. -/
def Periodic2 (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ z, f (z + (2 * π, 0)) = f z ∧ f (z + (0, 2 * π)) = f z

/-- A Finsler metric on the torus: periodic in the base point, smooth off the zero section,
positive, positively homogeneous, and with positive definite Hessian of `F²/2` in the fibre
(the second derivative of `F²/2` at `v` in every direction `u ≠ 0` is positive). -/
structure IsFinsler (F : ℝ × ℝ → ℝ × ℝ → ℝ) : Prop where
  periodic : ∀ v, Periodic2 fun z => F z v
  smooth : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (ℝ × ℝ) => F q.1 q.2) {q | q.2 ≠ 0}
  pos : ∀ z v, v ≠ 0 → 0 < F z v
  homog : ∀ z v (c : ℝ), 0 ≤ c → F z (c • v) = c * F z v
  convex : ∀ z v u, v ≠ 0 → u ≠ 0 → 0 < deriv (deriv fun t : ℝ => F z (v + t • u) ^ 2 / 2) 0

/-- The dual norm `F^*(ξ) = sup_{v ≠ 0} ξ(v) / F(v)`. -/
def dualNorm (F : ℝ × ℝ → ℝ × ℝ → ℝ) (z : ℝ × ℝ) (ξ : ℝ × ℝ →L[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ v : ℝ × ℝ, v ≠ 0 ∧ r = ξ v / F z v}

/-- The Busemann-Hausdorff density: the volume of the Euclidean unit disc divided by the volume of
the unit ball of `F` in the tangent plane at `z`. -/
def bhDensity (F : ℝ × ℝ → ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (volume {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1}).toReal / (volume {v : ℝ × ℝ | F z v < 1}).toReal

/-- A fundamental cell of the torus. -/
def cell : Set (ℝ × ℝ) := Icc 0 (2 * π) ×ˢ Icc 0 (2 * π)

/-- `∫_M [F^*(df)]² dμ` -/
def energy (F : ℝ × ℝ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z in cell, dualNorm F z (fderiv ℝ f z) ^ 2 * bhDensity F z

/-- `∫_M f² dμ` -/
def mass (F : ℝ × ℝ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ z in cell, f z ^ 2 * bhDensity F z

/-- the functional `ε` -/
def rayleigh (F : ℝ × ℝ → ℝ × ℝ → ℝ) (f : ℝ × ℝ → ℝ) : ℝ := energy F f / mass F f

/-- `lam` is a critical value of `ε`, attained at a `C¹` critical point: there is a nonzero `C¹`
function `f` on the torus, with mean value zero, such that `ε(f) = lam` and the derivative of `ε`
at `f` vanishes in every direction `v ∈ C¹`.  (`C¹` functions are dense in `H^{1,2}`.) -/
def IsCriticalValue (F : ℝ × ℝ → ℝ × ℝ → ℝ) (lam : ℝ) : Prop :=
  ∃ f : ℝ × ℝ → ℝ, ContDiff ℝ 1 f ∧ Periodic2 f ∧ (∃ z, f z ≠ 0) ∧
    (∫ z in cell, f z * bhDensity F z) = 0 ∧ rayleigh F f = lam ∧
    ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v → Periodic2 v →
      HasDerivAt (fun t : ℝ => rayleigh F fun z => f z + t * v z) 0 0

/-! ### A flat oscillating profile -/

/-- `(p(1/x) sin(1/x) + q(1/x) cos(1/x)) e^{-1/x}` for `x > 0`, and `0` for `x ≤ 0`. -/
def flatFn (p q : ℝ[X]) (x : ℝ) : ℝ :=
  (p.eval x⁻¹ * expNegInvGlue x) * sin x⁻¹ + (q.eval x⁻¹ * expNegInvGlue x) * cos x⁻¹

lemma flatFn_of_nonpos (p q : ℝ[X]) {x : ℝ} (hx : x ≤ 0) : flatFn p q x = 0 := by
  simp [flatFn, expNegInvGlue.zero_of_nonpos hx]

lemma flatFn_tendsto (p q : ℝ[X]) : Tendsto (flatFn p q) (𝓝 0) (𝓝 0) := by
  have h := (expNegInvGlue.tendsto_polynomial_inv_mul_zero p).abs.add
    (expNegInvGlue.tendsto_polynomial_inv_mul_zero q).abs
  simp only [abs_zero, add_zero] at h
  refine squeeze_zero_norm (fun x => ?_) h
  rw [Real.norm_eq_abs, flatFn]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul (_ * _) (sin _), abs_mul (_ * _) (cos _)]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))

lemma flatFn_hasDerivAt (p q : ℝ[X]) (x : ℝ) :
    HasDerivAt (flatFn p q)
      (flatFn (X ^ 2 * (p + q - derivative p)) (X ^ 2 * (q - p - derivative q)) x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [flatFn_of_nonpos _ _ hx.le]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hx] with y hy
    exact flatFn_of_nonpos _ _ hy.le
  · rw [flatFn_of_nonpos _ _ le_rfl, hasDerivAt_iff_tendsto_slope]
    refine ((flatFn_tendsto (p * X) (q * X)).mono_left inf_le_left).congr fun x => ?_
    rw [slope_def_field, flatFn_of_nonpos p q le_rfl]
    simp only [flatFn, eval_mul, eval_X]
    ring
  · have hi := hasDerivAt_inv hx.ne'
    have hp := (p.hasDerivAt x⁻¹).comp x hi
    have hq := (q.hasDerivAt x⁻¹).comp x hi
    have he := ((hasDerivAt_neg x⁻¹).exp).comp x hi
    have hs := (Real.hasDerivAt_sin x⁻¹).comp x hi
    have hc := (Real.hasDerivAt_cos x⁻¹).comp x hi
    have := ((hp.mul he).mul hs).add ((hq.mul he).mul hc)
    refine (this.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hx] with y hy
      simp [flatFn, expNegInvGlue, hy.not_ge]
    · simp [flatFn, expNegInvGlue, hx.not_ge]
      field_simp
      ring

lemma flatFn_contDiff_nat (m : ℕ) (p q : ℝ[X]) : ContDiff ℝ m (flatFn p q) := by
  induction m generalizing p q with
  | zero =>
    exact contDiff_zero.2
      (continuous_iff_continuousAt.2 fun x => (flatFn_hasDerivAt p q x).continuousAt)
  | succ m ih =>
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) = m + 1 from rfl]
    refine contDiff_succ_iff_deriv.2
      ⟨fun x => (flatFn_hasDerivAt p q x).differentiableAt, by simp, ?_⟩
    rw [show deriv (flatFn p q) = _ from funext fun x => (flatFn_hasDerivAt p q x).deriv]
    exact ih _ _

lemma flatFn_contDiff (p q : ℝ[X]) : ContDiff ℝ ∞ (flatFn p q) :=
  contDiff_infty.2 fun m => flatFn_contDiff_nat m p q

/-- The oscillating flat profile on the circle: `k x = e^{-1/sin x} sin (1/sin x)` where
`sin x > 0`, and `0` elsewhere. -/
def prof (x : ℝ) : ℝ := flatFn 1 0 (sin x)

lemma prof_contDiff : ContDiff ℝ ∞ prof := (flatFn_contDiff 1 0).comp Real.contDiff_sin

lemma prof_eq {x : ℝ} (hx : 0 < sin x) :
    prof x = exp (-(sin x)⁻¹) * sin (sin x)⁻¹ := by
  simp [prof, flatFn, expNegInvGlue, hx.not_ge]

lemma prof_of_sin_nonpos {x : ℝ} (hx : sin x ≤ 0) : prof x = 0 := flatFn_of_nonpos _ _ hx

lemma prof_periodic : Function.Periodic prof (2 * π) := fun x => by simp [prof]

/-- near `0` from the right the profile takes both signs -/
lemma prof_osc {δ : ℝ} (hδ : 0 < δ) :
    ∃ a m b : ℝ, 0 < a ∧ a < m ∧ m < b ∧ b < δ ∧ prof a < 0 ∧ 0 < prof m ∧ prof b < 0 := by
  have key : ∀ c : ℝ, 0 < c → ∃ N : ℕ, ∀ j : ℕ, N ≤ j → arcsin (c + j * (2 * π))⁻¹ < δ ∧
      (c + j * (2 * π))⁻¹ ≤ 1 := by
    intro c hc
    have hδ' : 0 < sin (min δ 1) := by
      apply sin_pos_of_pos_of_lt_pi (by positivity)
      exact (min_le_right _ _).trans_lt (by linarith [pi_gt_three])
    obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (sin (min δ 1))⁻¹)
    refine ⟨N, fun j hj => ?_⟩
    have hj' : (N : ℝ) ≤ j := by exact_mod_cast hj
    have h1 : max 1 (sin (min δ 1))⁻¹ < c + j * (2 * π) := by
      have : (j : ℝ) ≤ j * (2 * π) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pi_gt_three])
      linarith
    have h2 : (c + j * (2 * π))⁻¹ < sin (min δ 1) :=
      inv_lt_of_inv_lt₀ hδ' ((le_max_right _ _).trans_lt h1)
    refine ⟨lt_of_lt_of_le ?_ (min_le_left δ 1), ?_⟩
    · rw [arcsin_lt_iff_lt_sin']
      · exact h2
      · constructor
        · have : 0 < min δ 1 := by positivity
          linarith [pi_gt_three]
        · have : min δ 1 ≤ 1 := min_le_right _ _
          linarith [pi_gt_three]
    · exact inv_le_one_of_one_le₀ ((le_max_left _ _).trans h1.le)
  obtain ⟨N, hN⟩ := key (π / 2) (by positivity)
  have hval : ∀ c : ℝ, 0 < c → ∀ j : ℕ, N ≤ j → π / 2 ≤ c →
      sin (arcsin (c + j * (2 * π))⁻¹) = (c + j * (2 * π))⁻¹ := by
    intro c hc j hj hcc
    have hp : (0 : ℝ) < π / 2 + j * (2 * π) := by positivity
    have : (c + j * (2 * π))⁻¹ ≤ (π / 2 + j * (2 * π))⁻¹ := by
      apply inv_anti₀ hp; linarith
    refine sin_arcsin ?_ (this.trans (hN j hj).2)
    have : (0 : ℝ) < (c + j * (2 * π))⁻¹ := by positivity
    linarith
  have hpr : ∀ c : ℝ, 0 < c → ∀ j : ℕ, N ≤ j → π / 2 ≤ c →
      prof (arcsin (c + j * (2 * π))⁻¹) = exp (-(c + j * (2 * π))) * sin c := by
    intro c hc j hj hcc
    have h := hval c hc j hj hcc
    rw [prof_eq (by rw [h]; positivity), h, inv_inv]
    rw [sin_add_nat_mul_two_pi]
  have hmono : ∀ c d : ℝ, 0 < c → ∀ j i : ℕ, N ≤ j → N ≤ i → π / 2 ≤ c → π / 2 ≤ d →
      c + j * (2 * π) < d + i * (2 * π) →
      arcsin (d + i * (2 * π))⁻¹ < arcsin (c + j * (2 * π))⁻¹ := by
    intro c d hc j i hj hi hcc hdd h
    have h1 : (d + i * (2 * π))⁻¹ < (c + j * (2 * π))⁻¹ :=
      inv_strictAnti₀ (by positivity) h
    refine (arcsin_lt_arcsin ?_ h1 ?_)
    · have : (0 : ℝ) < (d + i * (2 * π))⁻¹ := by
        have : 0 < d := lt_of_lt_of_le (by positivity) hdd
        positivity
      linarith
    · have hp : (0 : ℝ) < π / 2 + j * (2 * π) := by positivity
      have : (c + j * (2 * π))⁻¹ ≤ (π / 2 + j * (2 * π))⁻¹ := by
        apply inv_anti₀ hp; linarith
      exact this.trans (hN j hj).2
  have hpi := pi_pos
  have hs3 : sin (3 * π / 2) = -1 := by
    rw [show 3 * π / 2 = π / 2 + π by ring, sin_add_pi, sin_pi_div_two]
  refine ⟨arcsin (3 * π / 2 + ((N + 1 : ℕ) : ℝ) * (2 * π))⁻¹,
    arcsin (π / 2 + ((N + 1 : ℕ) : ℝ) * (2 * π))⁻¹,
    arcsin (3 * π / 2 + ((N : ℕ) : ℝ) * (2 * π))⁻¹, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact arcsin_pos.2 (by positivity)
  · exact hmono _ _ (by positivity) _ _ (by omega) (by omega) le_rfl (by linarith) (by linarith)
  · refine hmono _ _ (by positivity) _ _ le_rfl (by omega) (by linarith) le_rfl ?_
    push_cast
    linarith
  · refine lt_of_le_of_lt ?_ (hN N le_rfl).1
    exact (hmono _ _ (by positivity) N N le_rfl le_rfl le_rfl (by linarith) (by linarith)).le
  · rw [hpr _ (by positivity) _ (by omega) (by linarith), hs3]
    have := exp_pos (-(3 * π / 2 + ((N + 1 : ℕ) : ℝ) * (2 * π)))
    linarith
  · rw [hpr _ (by positivity) _ (by omega) le_rfl, sin_pi_div_two]
    positivity
  · rw [hpr _ (by positivity) _ le_rfl (by linarith), hs3]
    have := exp_pos (-(3 * π / 2 + ((N : ℕ) : ℝ) * (2 * π)))
    linarith

/-- Facts about the angle function used by all later arguments; see `exists_phase`. -/
structure IsPhase (Φ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  per : ∀ x, Φ (x + 2 * π) = Φ x + 2 * π
  d1 : ∀ x, |deriv Φ x - 1| ≤ 1 / 100
  d2 : ∀ x, |deriv (deriv Φ) x| ≤ 1 / 100
  d3 : ∀ x, |deriv (deriv (deriv Φ)) x| ≤ 1 / 100
  near : ∀ x, |Φ x - x| ≤ 1 / 100
  flat : ∀ x, sin x ≤ 0 → Φ x = x
  osc : ∀ δ : ℝ, 0 < δ → ∃ a m b : ℝ, 0 < a ∧ a < m ∧ m < b ∧ b < δ ∧
    Φ a < a ∧ m < Φ m ∧ Φ b < b

/-- `Φ(x) = x + e k(x)` satisfies all the facts used below, for every small `e > 0`. -/
lemma exists_phase : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    IsPhase fun x => x + e * prof x := by
  have hc1 : ContDiff ℝ ∞ (deriv prof) := (contDiff_infty_iff_deriv.1 prof_contDiff).2
  have hc2 : ContDiff ℝ ∞ (deriv (deriv prof)) := (contDiff_infty_iff_deriv.1 hc1).2
  have hc3 : ContDiff ℝ ∞ (deriv (deriv (deriv prof))) := (contDiff_infty_iff_deriv.1 hc2).2
  have hper : ∀ f : ℝ → ℝ, Function.Periodic f (2 * π) → Function.Periodic (deriv f) (2 * π) := by
    intro f hf x
    rw [← deriv_comp_add_const]
    congr 1
    exact funext hf
  have hb : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → Function.Periodic f (2 * π) → ∃ C, ∀ x, |f x| ≤ C := by
    intro f hf hp
    obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1
      (hp.isBounded_of_continuous (by positivity) hf.continuous))
    exact ⟨C, fun x => by simpa using hC (f x) ⟨x, rfl⟩⟩
  obtain ⟨C0, h0⟩ := hb _ prof_contDiff prof_periodic
  obtain ⟨C1, h1⟩ := hb _ hc1 (hper _ prof_periodic)
  obtain ⟨C2, h2⟩ := hb _ hc2 (hper _ (hper _ prof_periodic))
  obtain ⟨C3, h3⟩ := hb _ hc3 (hper _ (hper _ (hper _ prof_periodic)))
  set C := max 1 (max (max C0 C1) (max C2 C3)) with hC
  have hCpos : 0 < C := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hC0 : C0 ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
  have hC1 : C1 ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
  have hC2 : C2 ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  have hC3 : C3 ≤ C := le_max_of_le_right (le_max_of_le_right (le_max_right _ _))
  refine ⟨1 / (100 * C), by positivity, fun e hepos he => ?_⟩
  have hsmall : ∀ y D : ℝ, |y| ≤ D → D ≤ C → |e * y| ≤ 1 / 100 := by
    intro y D h h'
    rw [abs_mul, abs_of_pos hepos]
    calc e * |y| ≤ e * C := by gcongr; exact h.trans h'
      _ ≤ 1 / (100 * C) * C := by gcongr
      _ = 1 / 100 := by field_simp
  have hd : ∀ x, HasDerivAt (fun x => x + e * prof x) (1 + e * deriv prof x) x := fun x =>
    (hasDerivAt_id x).add
      (((prof_contDiff.differentiable (by simp)) x).hasDerivAt.const_mul e)
  have hD : deriv (fun x => x + e * prof x) = fun x => 1 + e * deriv prof x :=
    funext fun x => (hd x).deriv
  have hD2 : deriv (fun x => 1 + e * deriv prof x) = fun x => e * deriv (deriv prof) x :=
    funext fun x => by
      simp
  have hD3 : deriv (fun x => e * deriv (deriv prof) x) =
      fun x => e * deriv (deriv (deriv prof)) x :=
    funext fun x => (((hc2.differentiable (by simp)) x).hasDerivAt.const_mul e).deriv
  refine ⟨contDiff_id.add (contDiff_const.mul prof_contDiff), ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [prof_periodic x]
    ring
  · intro x
    rw [hD]
    simpa using hsmall _ _ (h1 x) hC1
  · intro x
    rw [hD, hD2]
    exact hsmall _ _ (h2 x) hC2
  · intro x
    rw [hD, hD2, hD3]
    exact hsmall _ _ (h3 x) hC3
  · intro x
    simpa using hsmall _ _ (h0 x) hC0
  · intro x hx
    simp [prof_of_sin_nonpos hx]
  · intro δ hδ
    obtain ⟨a, m, b, h1, h2, h3, h4, h5, h6, h7⟩ := prof_osc hδ
    refine ⟨a, m, b, h1, h2, h3, h4, ?_, ?_, ?_⟩
    · simpa using mul_neg_of_pos_of_neg hepos h5
    · simpa using mul_pos hepos h6
    · simpa using mul_neg_of_pos_of_neg hepos h7

/-- `Φ'² + ½ (Schwarzian derivative of Φ)` -/
def pot (Φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv Φ x ^ 2 + deriv (deriv (deriv Φ)) x / (2 * deriv Φ x)
    - 3 / 4 * (deriv (deriv Φ) x / deriv Φ x) ^ 2

def qf (Φ : ℝ → ℝ) (x : ℝ) : ℝ := pot Φ x / deriv Φ x

section phase

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ)

include hΦ

lemma IsPhase.c1 : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.1 hΦ.smooth).2
lemma IsPhase.c2 : ContDiff ℝ ∞ (deriv (deriv Φ)) := (contDiff_infty_iff_deriv.1 hΦ.c1).2
lemma IsPhase.c3 : ContDiff ℝ ∞ (deriv (deriv (deriv Φ))) := (contDiff_infty_iff_deriv.1 hΦ.c2).2

lemma IsPhase.hasDerivAt (x : ℝ) : HasDerivAt Φ (deriv Φ x) x :=
  (hΦ.smooth.differentiable (by simp) x).hasDerivAt
lemma IsPhase.hasDerivAt1 (x : ℝ) : HasDerivAt (deriv Φ) (deriv (deriv Φ) x) x :=
  (hΦ.c1.differentiable (by simp) x).hasDerivAt
lemma IsPhase.hasDerivAt2 (x : ℝ) :
    HasDerivAt (deriv (deriv Φ)) (deriv (deriv (deriv Φ)) x) x :=
  (hΦ.c2.differentiable (by simp) x).hasDerivAt

lemma IsPhase.lo (x : ℝ) : 99 / 100 ≤ deriv Φ x := by
  have := abs_le.1 (hΦ.d1 x); linarith [this.1]
lemma IsPhase.hi (x : ℝ) : deriv Φ x ≤ 101 / 100 := by
  have := abs_le.1 (hΦ.d1 x); linarith [this.2]
lemma IsPhase.pos (x : ℝ) : 0 < deriv Φ x := by linarith [hΦ.lo x]

lemma IsPhase.pot_bounds (x : ℝ) : 9 / 10 ≤ pot Φ x ∧ pot Φ x ≤ 11 / 10 := by
  have h0 := hΦ.pos x
  have h1 := hΦ.lo x
  have h2 := hΦ.hi x
  have e1 : |deriv (deriv (deriv Φ)) x / (2 * deriv Φ x)| ≤ 1 / 100 := by
    rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < 2 * deriv Φ x), div_le_iff₀ (by linarith)]
    have := hΦ.d3 x
    linarith
  have e2 : |deriv (deriv Φ) x / deriv Φ x| ≤ 1 / 10 := by
    rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    have := hΦ.d2 x
    linarith
  have e3 : (deriv (deriv Φ) x / deriv Φ x) ^ 2 ≤ 1 / 100 := by
    have := sq_le_sq' (abs_le.1 e2).1 (abs_le.1 e2).2
    linarith
  have e4 := abs_le.1 e1
  have e5 := sq_nonneg (deriv (deriv Φ) x / deriv Φ x)
  unfold pot
  constructor <;> nlinarith [e4.1, e4.2]

lemma IsPhase.pot_pos (x : ℝ) : 0 < pot Φ x := by linarith [(hΦ.pot_bounds x).1]

lemma IsPhase.q_nonneg (x : ℝ) : 0 ≤ qf Φ x := (div_pos (hΦ.pot_pos x) (hΦ.pos x)).le

lemma IsPhase.q_le (x : ℝ) : qf Φ x ≤ 6 / 5 := by
  unfold qf
  rw [div_le_iff₀ (hΦ.pos x)]
  linarith [(hΦ.pot_bounds x).2, hΦ.lo x]

lemma IsPhase.pot_smooth : ContDiff ℝ ∞ (pot Φ) := by
  have h : ∀ x, deriv Φ x ≠ 0 := fun x => (hΦ.pos x).ne'
  have h' : ∀ x, 2 * deriv Φ x ≠ 0 := fun x => mul_ne_zero two_ne_zero (h x)
  exact ((hΦ.c1.pow 2).add (hΦ.c3.div (contDiff_const.mul hΦ.c1) h')).sub
    (contDiff_const.mul ((hΦ.c2.div hΦ.c1 h).pow 2))

lemma IsPhase.q_smooth : ContDiff ℝ ∞ (qf Φ) :=
  hΦ.pot_smooth.div hΦ.c1 fun x => (hΦ.pos x).ne'

lemma IsPhase.per1 (x : ℝ) : deriv Φ (x + 2 * π) = deriv Φ x := by
  rw [← deriv_comp_add_const, show (fun x => Φ (x + 2 * π)) = fun x => Φ x + 2 * π from
    funext hΦ.per, deriv_add_const]
lemma IsPhase.per2 (x : ℝ) : deriv (deriv Φ) (x + 2 * π) = deriv (deriv Φ) x := by
  rw [← deriv_comp_add_const, show (fun x => deriv Φ (x + 2 * π)) = deriv Φ from funext hΦ.per1]
lemma IsPhase.per3 (x : ℝ) :
    deriv (deriv (deriv Φ)) (x + 2 * π) = deriv (deriv (deriv Φ)) x := by
  rw [← deriv_comp_add_const,
    show (fun x => deriv (deriv Φ) (x + 2 * π)) = deriv (deriv Φ) from funext hΦ.per2]

lemma IsPhase.pot_per (x : ℝ) : pot Φ (x + 2 * π) = pot Φ x := by
  simp only [pot, hΦ.per1, hΦ.per2, hΦ.per3]

lemma IsPhase.q_per (x : ℝ) : qf Φ (x + 2 * π) = qf Φ x := by
  simp only [qf, hΦ.pot_per, hΦ.per1]

omit hΦ in
lemma lipschitz_of_periodic {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hp : ∀ x, f (x + 2 * π) = f x) : ∃ C : ℝ≥0, LipschitzWith C f := by
  have hd : ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.1 hf).2
  have hpd : Function.Periodic (deriv f) (2 * π) := fun x => by
    rw [← deriv_comp_add_const, show (fun x => f (x + 2 * π)) = f from funext hp]
  obtain ⟨C, hC⟩ := (isBounded_iff_forall_norm_le.1
    (hpd.isBounded_of_continuous (by positivity) hd.continuous))
  refine ⟨C.toNNReal, lipschitzWith_of_nnNorm_deriv_le
    (hf.differentiable (by simp)) fun x => ?_⟩
  exact NNReal.le_toNNReal_of_coe_le (hC _ ⟨x, rfl⟩)

/-! ### The angle equation `Y' = Φ' + κ q sin² Y` -/

omit hΦ in
lemma abs_sin_sq_sub (a b : ℝ) : |sin a ^ 2 - sin b ^ 2| ≤ |a - b| := by
  have h : sin a ^ 2 - sin b ^ 2 = sin (a + b) * sin (a - b) := by
    rw [sin_add, sin_sub]
    nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
  rw [h, abs_mul]
  calc |sin (a + b)| * |sin (a - b)| ≤ 1 * |a - b| :=
        mul_le_mul (abs_sin_le_one _) abs_sin_le_abs (abs_nonneg _) zero_le_one
    _ = |a - b| := one_mul _

omit hΦ in
/-- right-hand side of the angle equation -/
def rhs (Φ : ℝ → ℝ) (κ x y : ℝ) : ℝ := deriv Φ x + κ * qf Φ x * sin y ^ 2

lemma rhs_lo {κ : ℝ} (hκ : 0 ≤ κ) (x y : ℝ) : deriv Φ x ≤ rhs Φ κ x y := by
  have := mul_nonneg (mul_nonneg hκ (hΦ.q_nonneg x)) (sq_nonneg (sin y))
  unfold rhs; linarith

lemma kq_le {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (x : ℝ) : κ * qf Φ x ≤ 6 / 5 := by
  have := mul_le_mul hκ.2 (hΦ.q_le x) (hΦ.q_nonneg x) zero_le_one
  linarith

lemma rhs_hi {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (x y : ℝ) : rhs Φ κ x y ≤ 3 := by
  have h0 : 0 ≤ κ * qf Φ x := mul_nonneg hκ.1 (hΦ.q_nonneg x)
  have : κ * qf Φ x * sin y ^ 2 ≤ 6 / 5 * 1 :=
    mul_le_mul (kq_le hΦ hκ x) (sin_sq_le_one y) (sq_nonneg _) (by norm_num)
  have := hΦ.hi x
  unfold rhs; linarith

lemma rhs_lipschitz {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    LipschitzWith 2 (rhs Φ κ x) := by
  refine LipschitzWith.of_dist_le_mul fun a b => ?_
  have h0 : 0 ≤ κ * qf Φ x := mul_nonneg hκ.1 (hΦ.q_nonneg x)
  rw [Real.dist_eq, Real.dist_eq, show rhs Φ κ x a - rhs Φ κ x b =
    κ * qf Φ x * (sin a ^ 2 - sin b ^ 2) by unfold rhs; ring, abs_mul, abs_of_nonneg h0]
  exact mul_le_mul ((kq_le hΦ hκ x).trans (by norm_num)) (abs_sin_sq_sub a b) (abs_nonneg _)
    (by norm_num)

lemma rhs_continuous (κ : ℝ) : Continuous fun p : ℝ × ℝ => rhs Φ κ p.1 p.2 := by
  have h1 := hΦ.c1.continuous
  have h2 := hΦ.q_smooth.continuous
  unfold rhs
  fun_prop

lemma exists_angle (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : ∃ Y : ℝ → ℝ, Y s = 0 ∧
    ∀ x ∈ Icc (s - 1) (s + 6), HasDerivWithinAt Y (rhs Φ κ x (Y x)) (Icc (s - 1) (s + 6)) x := by
  have hpl : IsPicardLindelof (rhs Φ κ) (tmin := s - 1) (tmax := s + 6)
      ⟨s, by constructor <;> linarith⟩ 0 18 0 3 2 :=
    { lipschitzOnWith := fun t _ => (rhs_lipschitz hΦ hκ t).lipschitzOnWith
      continuousOn := fun y _ =>
        ((rhs_continuous hΦ κ).comp (continuous_id.prodMk continuous_const)).continuousOn
      norm_le := fun t _ y _ => by
        rw [Real.norm_eq_abs, abs_le]
        have := rhs_lo hΦ hκ.1 t y
        have := hΦ.pos t
        exact ⟨by push_cast; linarith, by simpa using rhs_hi hΦ hκ t y⟩
      mul_max_le := by
        simp only [add_sub_cancel_left, sub_sub_cancel]
        norm_num }
  exact hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

open Classical in
omit hΦ in
/-- A solution of the angle equation vanishing at `s`. -/
def ang (Φ : ℝ → ℝ) (s κ : ℝ) : ℝ → ℝ :=
  if h : IsPhase Φ ∧ κ ∈ Icc (0 : ℝ) 1 then (exists_angle h.1 s h.2).choose else 0

lemma ang_self (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : ang Φ s κ s = 0 := by
  rw [ang, dite_eq_left ⟨hΦ, hκ⟩]
  exact (exists_angle hΦ s hκ).choose_spec.1

lemma ang_hasDerivAt (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) {x : ℝ}
    (hx : x ∈ Ioo (s - 1) (s + 6)) :
    HasDerivAt (ang Φ s κ) (rhs Φ κ x (ang Φ s κ x)) x := by
  rw [ang, dite_eq_left ⟨hΦ, hκ⟩]
  exact ((exists_angle hΦ s hκ).choose_spec.2 x (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

lemma ang_continuousOn (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (ang Φ s κ) (Ioo (s - 1) (s + 6)) := fun _ hx =>
  (ang_hasDerivAt hΦ s hκ hx).continuousAt.continuousWithinAt

/-- at `κ = 0` the solution is explicit -/
lemma ang_zero (s : ℝ) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 5) :
    ang Φ s 0 (s + τ) = Φ (s + τ) - Φ s := by
  have hκ : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have hder : ∀ x ∈ Icc s (s + τ), HasDerivAt (fun x => ang Φ s 0 x - Φ x) 0 x := by
    intro x hx
    have h := (ang_hasDerivAt hΦ s hκ (x := x)
      ⟨by linarith [hx.1], by linarith [hx.2, hτ.2]⟩).sub (hΦ.hasDerivAt x)
    exact h.congr_deriv (by simp [rhs])
  have := constant_of_has_deriv_right_zero
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hder x (Ico_subset_Icc_self hx)).hasDerivWithinAt) (s + τ)
    ⟨by linarith [hτ.1], le_rfl⟩
  simp only [ang_self hΦ s hκ] at this
  linarith

/-- lower bound for the angle -/
lemma ang_ge (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 5) :
    Φ (s + τ) - Φ s ≤ ang Φ s κ (s + τ) := by
  have hder : ∀ x ∈ Icc s (s + τ), HasDerivAt (fun x => ang Φ s κ x - Φ x)
      (rhs Φ κ x (ang Φ s κ x) - deriv Φ x) x := fun x hx =>
    (ang_hasDerivAt hΦ s hκ (x := x)
      ⟨by linarith [hx.1], by linarith [hx.2, hτ.2]⟩).sub (hΦ.hasDerivAt x)
  have hmono : MonotoneOn (fun x => ang Φ s κ x - Φ x) (Icc s (s + τ)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun x hx => (hder x hx).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx =>
        (hder x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hder x (Ioo_subset_Icc_self hx)).deriv]
      linarith [rhs_lo hΦ hκ.1 x (ang Φ s κ x)]
  have := hmono (left_mem_Icc.2 (by linarith [hτ.1])) (right_mem_Icc.2 (by linarith [hτ.1]))
    (by linarith [hτ.1])
  simp only [ang_self hΦ s hκ] at this
  linarith

lemma ang_lip : ∃ C : ℝ, 0 ≤ C ∧ ∀ s₁ s₂ κ₁ κ₂ : ℝ, κ₁ ∈ Icc (0 : ℝ) 1 → κ₂ ∈ Icc (0 : ℝ) 1 →
    ∀ τ ∈ Icc (0 : ℝ) 5,
      |ang Φ s₁ κ₁ (s₁ + τ) - ang Φ s₂ κ₂ (s₂ + τ)| ≤ C * (|s₁ - s₂| + |κ₁ - κ₂|) := by
  obtain ⟨C1, h1⟩ := lipschitz_of_periodic hΦ.c1 hΦ.per1
  obtain ⟨C2, h2⟩ := lipschitz_of_periodic hΦ.q_smooth hΦ.q_per
  set M : ℝ := (C1 : ℝ) + C2 + 6 / 5 with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨M * (exp 10 / 2), by positivity, fun s₁ s₂ κ₁ κ₂ hκ₁ hκ₂ τ hτ => ?_⟩
  set ε := M * (|s₁ - s₂| + |κ₁ - κ₂|) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hd : ∀ s κ : ℝ, κ ∈ Icc (0 : ℝ) 1 → ∀ t ∈ Icc (0 : ℝ) 5,
      HasDerivAt (fun t => ang Φ s κ (s + t)) (rhs Φ κ (s + t) (ang Φ s κ (s + t))) t := by
    intro s κ hκ t ht
    exact (ang_hasDerivAt hΦ s hκ (x := s + t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).comp_const_add s t
  have hb : ∀ t y : ℝ, |rhs Φ κ₂ (s₂ + t) y - rhs Φ κ₁ (s₁ + t) y| ≤ ε := by
    intro t y
    have e1 : |deriv Φ (s₂ + t) - deriv Φ (s₁ + t)| ≤ C1 * |s₁ - s₂| := by
      have := h1.dist_le_mul (s₂ + t) (s₁ + t)
      rw [Real.dist_eq, Real.dist_eq] at this
      rwa [show s₂ + t - (s₁ + t) = -(s₁ - s₂) by ring, abs_neg] at this
    have e2 : |qf Φ (s₂ + t) - qf Φ (s₁ + t)| ≤ C2 * |s₁ - s₂| := by
      have := h2.dist_le_mul (s₂ + t) (s₁ + t)
      rw [Real.dist_eq, Real.dist_eq] at this
      rwa [show s₂ + t - (s₁ + t) = -(s₁ - s₂) by ring, abs_neg] at this
    have hsin := sin_sq_le_one y
    have hsin0 := sq_nonneg (sin y)
    rw [show rhs Φ κ₂ (s₂ + t) y - rhs Φ κ₁ (s₁ + t) y =
      (deriv Φ (s₂ + t) - deriv Φ (s₁ + t)) +
        (κ₂ * (qf Φ (s₂ + t) - qf Φ (s₁ + t)) + (κ₂ - κ₁) * qf Φ (s₁ + t)) * sin y ^ 2 by
      unfold rhs; ring]
    have e3 : |(κ₂ * (qf Φ (s₂ + t) - qf Φ (s₁ + t)) + (κ₂ - κ₁) * qf Φ (s₁ + t)) * sin y ^ 2| ≤
        C2 * |s₁ - s₂| + 6 / 5 * |κ₁ - κ₂| := by
      rw [abs_mul, abs_of_nonneg hsin0]
      refine (mul_le_of_le_one_right (abs_nonneg _) hsin).trans ((abs_add_le _ _).trans ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg hκ₂.1, abs_of_nonneg (hΦ.q_nonneg _), abs_sub_comm κ₂ κ₁]
      refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hκ₂.2).trans e2) ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hΦ.q_le _) (abs_nonneg _)
    refine (abs_add_le _ _).trans ((add_le_add e1 e3).trans ?_)
    rw [hε, hM]
    have a1 := abs_nonneg (s₁ - s₂)
    have a2 := abs_nonneg (κ₁ - κ₂)
    have a3 : 0 ≤ ((C1 : ℝ) + C2) * |κ₁ - κ₂| := by positivity
    nlinarith
  have hgr := dist_le_of_approx_trajectories_ODE (v := fun t => rhs Φ κ₁ (s₁ + t)) (K := 2)
    (f := fun t => ang Φ s₁ κ₁ (s₁ + t)) (g := fun t => ang Φ s₂ κ₂ (s₂ + t))
    (f' := fun t => rhs Φ κ₁ (s₁ + t) (ang Φ s₁ κ₁ (s₁ + t)))
    (g' := fun t => rhs Φ κ₂ (s₂ + t) (ang Φ s₂ κ₂ (s₂ + t)))
    (a := 0) (b := 5) (εf := 0) (εg := ε) (δ := 0)
    (fun t => rhs_lipschitz hΦ hκ₁ _)
    (fun t ht => (hd s₁ κ₁ hκ₁ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd s₁ κ₁ hκ₁ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ => by simp)
    (fun t ht => (hd s₂ κ₂ hκ₂ t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd s₂ κ₂ hκ₂ t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
    (fun t _ => by rw [Real.dist_eq]; exact hb _ _)
    (by simp [ang_self hΦ _ hκ₁, ang_self hΦ _ hκ₂]) τ hτ
  rw [Real.dist_eq] at hgr
  refine hgr.trans ?_
  rw [gronwallBound_of_K_ne_0 (by norm_num)]
  simp only [zero_mul, zero_add, sub_zero, NNReal.coe_ofNat]
  have : exp (2 * τ) ≤ exp 10 := exp_le_exp.2 (by linarith [hτ.2])
  calc ε / 2 * (exp (2 * τ) - 1) ≤ ε / 2 * exp 10 := by gcongr; linarith
    _ = M * (exp 10 / 2) * (|s₁ - s₂| + |κ₁ - κ₂|) := by rw [hε]; ring

/-- joint continuity -/
lemma ang_continuousOn_joint :
    ContinuousOn (fun p : (ℝ × ℝ) × ℝ => ang Φ p.1.1 p.1.2 (p.1.1 + p.2))
      ((univ ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 5) := by
  obtain ⟨C, hC0, hC⟩ := ang_lip hΦ
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith _ (2 * C).toNNReal ?_ ?_
  · rintro ⟨s, κ⟩ ⟨-, hκ⟩
    exact (ang_continuousOn hΦ s hκ).comp (continuous_const.add continuous_id).continuousOn
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro τ hτ
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro ⟨s₁, κ₁⟩ ⟨-, h₁⟩ ⟨s₂, κ₂⟩ ⟨-, h₂⟩
    rw [Real.dist_eq, Prod.dist_eq]
    refine (hC s₁ s₂ κ₁ κ₂ h₁ h₂ τ hτ).trans ?_
    simp only [Real.dist_eq]
    rw [Real.coe_toNNReal _ (by positivity)]
    have a1 := le_max_left |s₁ - s₂| |κ₁ - κ₂|
    have a2 := le_max_right |s₁ - s₂| |κ₁ - κ₂|
    nlinarith

end phase

/-! ### Integral helpers -/

lemma hasDerivAt_integral {k : ℝ → ℝ} {u v a x : ℝ} (hk : ContinuousOn k (Ioo u v))
    (ha : a ∈ Ioo u v) (hx : x ∈ Ioo u v) :
    HasDerivAt (fun x => ∫ t in a..x, k t) (k x) x := by
  refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
  · refine (hk.mono ?_).intervalIntegrable
    exact (ordConnected_Ioo.uIcc_subset ha hx)
  · exact hk.stronglyMeasurableAtFilter isOpen_Ioo x hx
  · exact hk.continuousAt (Ioo_mem_nhds hx.1 hx.2)

lemma linear_ode {k δ : ℝ → ℝ} {u v a b : ℝ} (hk : ContinuousOn k (Ioo u v))
    (hδ : ∀ x ∈ Ioo u v, HasDerivAt δ (k x * δ x) x) (ha : a ∈ Ioo u v) (hb : b ∈ Ioo u v)
    (hab : a ≤ b) : δ b = δ a * exp (∫ t in a..b, k t) := by
  have hsub : Icc a b ⊆ Ioo u v := fun x hx => ⟨ha.1.trans_le hx.1, hx.2.trans_lt hb.2⟩
  have hder : ∀ x ∈ Icc a b,
      HasDerivAt (fun x => δ x * exp (-∫ t in a..x, k t)) 0 x := by
    intro x hx
    have h := (hδ x (hsub hx)).mul (hasDerivAt_integral hk ha (hsub hx)).neg.exp
    refine h.congr_deriv ?_
    ring
  have := constant_of_has_deriv_right_zero
    (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hder x (Ico_subset_Icc_self hx)).hasDerivWithinAt) b ⟨hab, le_rfl⟩
  simp only [intervalIntegral.integral_same, neg_zero, exp_zero, mul_one] at this
  rw [← this, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]

section phase2

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ)

include hΦ

/-- The exponential factor relating two solutions of the same angle equation. -/
lemma ang_sub (s s' : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) (hs : |s' - s| < 1 / 2) {ℓ : ℝ}
    (hℓ : ℓ ∈ Icc (0 : ℝ) 5) :
    ang Φ s' κ (s' + ℓ) = ang Φ s κ (s' + ℓ) + -(ang Φ s κ s') *
      exp (∫ t in (0 : ℝ)..ℓ, κ * qf Φ (s' + t) * sin (ang Φ s' κ (s' + t) + ang Φ s κ (s' + t)) *
        sinc (ang Φ s' κ (s' + t) - ang Φ s κ (s' + t))) := by
  have hs' := abs_lt.1 hs
  set u := max (s - 1) (s' - 1) with hu
  set v := min (s + 6) (s' + 6) with hv
  set k : ℝ → ℝ := fun x => κ * qf Φ x * sin (ang Φ s' κ x + ang Φ s κ x) *
    sinc (ang Φ s' κ x - ang Φ s κ x) with hkdef
  have h1 : ∀ x ∈ Ioo u v, x ∈ Ioo (s - 1) (s + 6) := fun x hx =>
    ⟨(le_max_left _ _).trans_lt hx.1, hx.2.trans_le (min_le_left _ _)⟩
  have h2 : ∀ x ∈ Ioo u v, x ∈ Ioo (s' - 1) (s' + 6) := fun x hx =>
    ⟨(le_max_right _ _).trans_lt hx.1, hx.2.trans_le (min_le_right _ _)⟩
  have hk : ContinuousOn k (Ioo u v) := by
    have c1 := (ang_continuousOn hΦ s hκ).mono h1
    have c2 := (ang_continuousOn hΦ s' hκ).mono h2
    have c3 := hΦ.q_smooth.continuous.continuousOn (s := Ioo u v)
    exact ((continuousOn_const.mul c3).mul
      (continuous_sin.comp_continuousOn (c2.add c1))).mul
      (continuous_sinc.comp_continuousOn (c2.sub c1))
  have hδ : ∀ x ∈ Ioo u v, HasDerivAt (fun x => ang Φ s' κ x - ang Φ s κ x)
      (k x * (ang Φ s' κ x - ang Φ s κ x)) x := by
    intro x hx
    refine ((ang_hasDerivAt hΦ s' hκ (h2 x hx)).sub
      (ang_hasDerivAt hΦ s hκ (h1 x hx))).congr_deriv ?_
    set a := ang Φ s' κ x
    set b := ang Φ s κ x
    have e1 : sin (a - b) = sinc (a - b) * (a - b) := by
      by_cases h : a - b = 0
      · simp [h]
      · rw [sinc_of_ne_zero h]; field_simp
    have e2 : sin a ^ 2 - sin b ^ 2 = sin (a + b) * sin (a - b) := by
      rw [sin_add, sin_sub]
      nlinarith [sin_sq_add_cos_sq a, sin_sq_add_cos_sq b]
    calc rhs Φ κ x a - rhs Φ κ x b = κ * qf Φ x * (sin a ^ 2 - sin b ^ 2) := by
          unfold rhs; ring
      _ = κ * qf Φ x * (sin (a + b) * (sinc (a - b) * (a - b))) := by rw [e2, e1]
      _ = κ * qf Φ x * sin (a + b) * sinc (a - b) * (a - b) := by ring
  have hmem : ∀ t ∈ Icc (0 : ℝ) 5, s' + t ∈ Ioo u v := fun t ht =>
    ⟨max_lt (by linarith [ht.1, hs'.1]) (by linarith [ht.1]),
      lt_min (by linarith [ht.2, hs'.2]) (by linarith [ht.2])⟩
  have h0 : s' ∈ Ioo u v := by simpa using hmem 0 (by norm_num)
  have := linear_ode hk hδ h0 (hmem ℓ hℓ) (by linarith [hℓ.1])
  rw [ang_self hΦ s' hκ, zero_sub] at this
  have hint : (∫ t in (0 : ℝ)..ℓ, k (s' + t)) = ∫ t in s'..(s' + ℓ), k t := by
    rw [intervalIntegral.integral_comp_add_left]
    simp
  rw [← hint] at this
  linarith

lemma hasDerivAt_theta (s : ℝ) {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) {ℓ : ℝ} (hℓ : ℓ ∈ Icc (0 : ℝ) 5)
    (hπ : ang Φ s κ (s + ℓ) = π) :
    HasDerivAt (fun s' => ang Φ s' κ (s' + ℓ))
      (deriv Φ (s + ℓ) - deriv Φ s *
        exp (∫ t in (0 : ℝ)..ℓ, κ * qf Φ (s + t) * sin (2 * ang Φ s κ (s + t)))) s := by
  set E : ℝ → ℝ := fun s' => exp (∫ t in (0 : ℝ)..ℓ, κ * qf Φ (s' + t) *
    sin (ang Φ s' κ (s' + t) + ang Φ s κ (s' + t)) *
      sinc (ang Φ s' κ (s' + t) - ang Φ s κ (s' + t))) with hE
  have hnear : ∀ᶠ s' in 𝓝 s, |s' - s| < 1 / 2 := by
    have := Metric.ball_mem_nhds s (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [this] with s' hs'
    simpa [Real.dist_eq] using hs'
  have hev : (fun s' => ang Φ s' κ (s' + ℓ)) =ᶠ[𝓝 s]
      fun s' => ang Φ s κ (s' + ℓ) + -(ang Φ s κ s') * E s' := by
    filter_upwards [hnear] with s' hs'
    exact ang_sub hΦ s s' hκ hs' hℓ
  have hEs : E s = exp (∫ t in (0 : ℝ)..ℓ, κ * qf Φ (s + t) * sin (2 * ang Φ s κ (s + t))) := by
    rw [hE]
    simp only [sub_self, sinc_zero, mul_one, two_mul]
  have hEc : Tendsto E (𝓝 s) (𝓝 (E s)) := by
    refine (continuous_exp.tendsto _).comp ?_
    have hrest : ∀ t ∈ Icc (0 : ℝ) 5, s + t ∈ Ioo (s - 1) (s + 6) := fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hsub : ∀ t ∈ uIoc 0 ℓ, t ∈ Icc (0 : ℝ) 5 := fun t ht => by
      rw [uIoc_of_le hℓ.1] at ht
      exact ⟨ht.1.le, ht.2.trans hℓ.2⟩
    obtain ⟨C, hC0, hC⟩ := ang_lip hΦ
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => 6 / 5)
      ?_ ?_ ?_ ?_
    · filter_upwards [hnear] with s' hs'
      have hs2 := abs_lt.1 hs'
      have c1 : ContinuousOn (fun t => ang Φ s' κ (s' + t)) (uIcc 0 ℓ) := by
        rw [uIcc_of_le hℓ.1]
        exact (ang_continuousOn hΦ s' hκ).comp (continuous_const.add continuous_id).continuousOn
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hℓ.2]⟩
      have c2 : ContinuousOn (fun t => ang Φ s κ (s' + t)) (uIcc 0 ℓ) := by
        rw [uIcc_of_le hℓ.1]
        exact (ang_continuousOn hΦ s hκ).comp (continuous_const.add continuous_id).continuousOn
          fun t ht => ⟨by linarith [ht.1], by linarith [ht.2, hℓ.2]⟩
      have c3 : ContinuousOn (fun t => qf Φ (s' + t)) (uIcc 0 ℓ) :=
        (hΦ.q_smooth.continuous.comp (continuous_const.add continuous_id)).continuousOn
      have c := ((continuousOn_const (c := κ)).mul c3).mul
        (continuous_sin.comp_continuousOn (c1.add c2)) |>.mul
        (continuous_sinc.comp_continuousOn (c1.sub c2))
      exact (c.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun s' => Eventually.of_forall fun t _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (mul_nonneg hκ.1 (hΦ.q_nonneg _))]
      calc κ * qf Φ (s' + t) * |sin _| * |sinc _| ≤ 6 / 5 * 1 * 1 := by
            gcongr
            · exact kq_le hΦ hκ _
            · exact abs_sin_le_one _
            · exact abs_sinc_le_one _
        _ = 6 / 5 := by norm_num
    · exact intervalIntegrable_const
    · refine Eventually.of_forall fun t ht => ?_
      have ht5 := hsub t ht
      have t1 : Tendsto (fun s' => ang Φ s' κ (s' + t)) (𝓝 s) (𝓝 (ang Φ s κ (s + t))) := by
        rw [tendsto_iff_dist_tendsto_zero]
        have hz : Tendsto (fun s' : ℝ => C * (|s' - s| + |κ - κ|)) (𝓝 s) (𝓝 0) := by
          have : Continuous fun s' : ℝ => C * (|s' - s| + |κ - κ|) := by fun_prop
          simpa using this.tendsto s
        refine squeeze_zero (fun _ => dist_nonneg) (fun s' => ?_) hz
        rw [Real.dist_eq]
        exact hC s' s κ κ hκ hκ t ht5
      have hca : Tendsto (fun s' : ℝ => s' + t) (𝓝 s) (𝓝 (s + t)) :=
        (continuous_id.add continuous_const).tendsto s
      have t2 : Tendsto (fun s' => ang Φ s κ (s' + t)) (𝓝 s) (𝓝 (ang Φ s κ (s + t))) :=
        (ang_hasDerivAt hΦ s hκ (hrest t ht5)).continuousAt.tendsto.comp hca
      have t3 : Tendsto (fun s' => qf Φ (s' + t)) (𝓝 s) (𝓝 (qf Φ (s + t))) :=
        (hΦ.q_smooth.continuous.tendsto _).comp hca
      exact ((tendsto_const_nhds.mul t3).mul ((continuous_sin.tendsto _).comp (t1.add t2))).mul
        ((continuous_sinc.tendsto _).comp (t1.sub t2))
  have hs0 : s ∈ Ioo (s - 1) (s + 6) := ⟨by linarith, by linarith⟩
  have hsℓ : s + ℓ ∈ Ioo (s - 1) (s + 6) := ⟨by linarith [hℓ.1], by linarith [hℓ.2]⟩
  have d1 : HasDerivAt (fun s' => ang Φ s κ (s' + ℓ)) (deriv Φ (s + ℓ)) s := by
    have := (ang_hasDerivAt hΦ s hκ hsℓ).comp_add_const s ℓ
    rw [hπ] at this
    simpa [rhs] using this
  have d2 : HasDerivAt (fun s' => -(ang Φ s κ s') * E s') (-(deriv Φ s) * E s) s := by
    have h0 := (ang_hasDerivAt hΦ s hκ hs0).neg
    rw [ang_self hΦ s hκ] at h0
    have h0' : HasDerivAt (fun s' => -(ang Φ s κ s')) (-(deriv Φ s)) s := by
      exact h0.congr_deriv (by simp [rhs])
    rw [hasDerivAt_iff_tendsto_slope] at h0' ⊢
    refine (h0'.mul (hEc.mono_left nhdsWithin_le_nhds)).congr fun s' => ?_
    simp only [slope_def_field, ang_self hΦ s hκ]
    ring
  refine ((d1.add d2).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hEs]
  ring

end phase2

/-! ### The turning-point map and its critical points -/

/-- length of the rising phase when the falling phase is a half period of `sin (√(1+κ) x)` -/
def len (κ : ℝ) : ℝ := 2 * π - π / √(1 + κ)

lemma sqrt_one_add_bounds {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) :
    1 ≤ √(1 + κ) ∧ √(1 + κ) ≤ 3 / 2 ∧ √(1 + κ) ^ 2 = 1 + κ := by
  refine ⟨Real.one_le_sqrt.2 (by linarith [hκ.1]), ?_, Real.sq_sqrt (by linarith [hκ.1])⟩
  exact Real.sqrt_le_iff.2 ⟨by norm_num, by nlinarith [hκ.2]⟩

lemma len_ge {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : π + π * κ / 4 ≤ len κ := by
  obtain ⟨h1, h2, h3⟩ := sqrt_one_add_bounds hκ
  set r := √(1 + κ) with hr
  have h4 : 1 / r ≤ 1 - κ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have : κ = r ^ 2 - 1 := by linarith
    rw [this]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0 : ℝ) ≤ 4 - r - r ^ 2 by nlinarith [hκ.2])]
  have h5 : π / r = π * (1 / r) := by ring
  have h6 := mul_le_mul_of_nonneg_left h4 pi_pos.le
  unfold len
  rw [← hr, h5]
  linarith

lemma len_le {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : len κ ≤ 21 / 5 := by
  obtain ⟨h1, h2, -⟩ := sqrt_one_add_bounds hκ
  have h4 : π * (2 / 3) ≤ π / √(1 + κ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pi_pos]
  unfold len
  linarith [pi_lt_d2]

lemma len_mem {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : len κ ∈ Icc (0 : ℝ) 5 := by
  have := len_ge hκ
  have := len_le hκ
  have := mul_nonneg pi_pos.le hκ.1
  constructor <;> linarith [pi_pos]

lemma len_ge_pi {κ : ℝ} (hκ : κ ∈ Icc (0 : ℝ) 1) : π ≤ len κ := by
  have := len_ge hκ
  have := mul_nonneg pi_pos.le hκ.1
  linarith

lemma len_continuousOn : ContinuousOn len (Icc 0 1) := by
  refine continuousOn_const.sub (continuousOn_const.div ?_ fun κ hκ => ?_)
  · exact (continuous_sqrt.comp (continuous_const.add continuous_id)).continuousOn
  · have := (sqrt_one_add_bounds hκ).1
    positivity

section phase3

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ)

/-- total angle gained on the rising phase -/
def theta (Φ : ℝ → ℝ) (s κ : ℝ) : ℝ := ang Φ s κ (s + len κ)

include hΦ

lemma theta_continuousOn :
    ContinuousOn (fun p : ℝ × ℝ => theta Φ p.1 p.2) (univ ×ˢ Icc (0 : ℝ) 1) := by
  refine (ang_continuousOn_joint hΦ).comp (f := fun p : ℝ × ℝ => (p, len p.2)) ?_ ?_
  · exact continuousOn_id.prodMk (len_continuousOn.comp continuousOn_snd fun p hp => hp.2)
  · exact fun p hp => ⟨hp, len_mem hp.2⟩

lemma IsPhase.zero : Φ 0 = 0 := hΦ.flat 0 (by simp)

lemma IsPhase.flat_add {s τ : ℝ} (hs : 0 ≤ s) (hτ : π ≤ τ) (h : s + τ ≤ 2 * π) :
    Φ (s + τ) = s + τ := by
  refine hΦ.flat _ ?_
  have : sin (s + τ - π) = -sin (s + τ) := sin_sub_pi _
  have h2 : 0 ≤ sin (s + τ - π) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  linarith

lemma IsPhase.le_of_pos {s : ℝ} (hs : 0 ≤ s) : Φ s ≤ s + s / 100 := by
  have h := (convex_Icc (0 : ℝ) s).image_sub_le_mul_sub_of_deriv_le
    (f := Φ) (C := 101 / 100) hΦ.smooth.continuous.continuousOn
    ((hΦ.smooth.differentiable (by simp)).differentiableOn) (fun x _ => hΦ.hi x)
    0 (left_mem_Icc.2 hs) s (right_mem_Icc.2 hs) hs
  rw [hΦ.zero] at h
  linarith

lemma theta_ge {s κ : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hκ : κ ∈ Icc (0 : ℝ) 1) :
    s + len κ - Φ s ≤ theta Φ s κ := by
  have h := ang_ge hΦ s hκ (len_mem hκ)
  rwa [hΦ.flat_add hs.1 (len_ge_pi hκ) (by linarith [hs.2, len_le hκ, pi_gt_three])] at h

omit hΦ in
lemma len_zero : len 0 = π := by simp [len]; ring

lemma theta_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : theta Φ s 0 = s + π - Φ s := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  rw [theta, ang_zero hΦ s (len_mem h0), len_zero,
    hΦ.flat_add hs.1 le_rfl (by linarith [hs.2, pi_gt_three])]

/-- the condition that the two slopes at the turning points agree -/
def Balanced (Φ : ℝ → ℝ) (s κ : ℝ) : Prop :=
  deriv Φ (s + len κ) = deriv Φ s *
    exp (∫ t in (0 : ℝ)..(len κ), κ * qf Φ (s + t) * sin (2 * ang Φ s κ (s + t)))

lemma balanced_zero : theta Φ 0 0 = π ∧ Balanced Φ 0 0 := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  refine ⟨by rw [theta_zero hΦ h0, hΦ.zero]; ring, ?_⟩
  have hone : ∀ x ∈ Icc π (2 * π), deriv Φ x = 1 := by
    intro x hx
    have h1 : HasDerivWithinAt Φ (deriv Φ x) (Icc π (2 * π)) x := (hΦ.hasDerivAt x).hasDerivWithinAt
    have h2 : HasDerivWithinAt Φ 1 (Icc π (2 * π)) x := by
      refine (hasDerivWithinAt_id x _).congr_of_mem (fun y hy => ?_) hx
      have := hΦ.flat_add (s := 0) (τ := y) le_rfl hy.1 (by linarith [hy.2])
      simpa using this
    exact (uniqueDiffOn_Icc (by linarith [pi_pos]) x hx).eq_deriv _ h1 h2
  have e1 := hone π ⟨le_rfl, by linarith [pi_pos]⟩
  have e2 := hone (2 * π) ⟨by linarith [pi_pos], le_rfl⟩
  have e3 := hΦ.per1 0
  rw [zero_add] at e3
  rw [e2] at e3
  simp [Balanced, len_zero, e1, ← e3]

/-- if the angle is short, `κ` can be increased -/
lemma theta_step {s κ : ℝ} (hκ : κ ∈ Ico (0 : ℝ) 1) (h : theta Φ s κ < π) :
    ∃ κ' ∈ Icc (0 : ℝ) 1, κ < κ' ∧ theta Φ s κ' < π := by
  have hc : ContinuousOn (fun κ => theta Φ s κ) (Icc 0 1) :=
    (theta_continuousOn hΦ).comp (f := fun κ : ℝ => (s, κ))
      (continuous_const.prodMk continuous_id).continuousOn fun κ hκ => ⟨mem_univ _, hκ⟩
  have h1 : ∀ᶠ κ' in 𝓝[Icc 0 1] κ, theta Φ s κ' < π :=
    (hc κ (Ico_subset_Icc_self hκ)).eventually (gt_mem_nhds h)
  have h2 : Icc (0 : ℝ) 1 ∈ 𝓝[>] κ := Icc_mem_nhdsGT_of_mem hκ
  have h3 : ∀ᶠ κ' in 𝓝[>] κ, theta Φ s κ' < π :=
    (nhdsWithin_le_iff.2 h2) h1
  obtain ⟨κ', h4, h5, h6⟩ := (h3.and ((eventually_of_mem h2 fun x hx => hx).and
    (eventually_of_mem self_mem_nhdsWithin fun x (hx : x ∈ Ioi κ) => hx))).exists
  exact ⟨κ', h5, h6, h4⟩

/-- **Balanced turning points exist for arbitrarily small positive `κ`.** -/
lemma exists_balanced {δ : ℝ} (hδ : 0 < δ) :
    ∃ s κ : ℝ, κ ∈ Icc (0 : ℝ) 1 ∧ 0 < κ ∧ κ < δ ∧ theta Φ s κ = π ∧ Balanced Φ s κ := by
  obtain ⟨a, m, b, h0a, ham, hmb, hbδ, ha, hm, hb⟩ := hΦ.osc (min δ 1) (by positivity)
  have hb1 : b < 1 := hbδ.trans_le (min_le_right _ _)
  have hbδ' : b < δ := hbδ.trans_le (min_le_left _ _)
  have hI : ∀ s ∈ Icc a b, s ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨h0a.le.trans hs.1, hs.2.trans hb1.le⟩
  set K : Set (ℝ × ℝ) := (Icc a b ×ˢ Icc (0 : ℝ) 1) ∩ {p | theta Φ p.1 p.2 ≤ π} with hK
  have hcl : IsClosed K := by
    refine ((theta_continuousOn hΦ).mono
      (prod_mono (subset_univ _) subset_rfl)).preimage_isClosed_of_isClosed
      (isClosed_Icc.prod isClosed_Icc) isClosed_Iic
  have hcomp : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl inter_subset_left
  have hmK : theta Φ m 0 < π := by
    rw [theta_zero hΦ (hI m ⟨ham.le, hmb.le⟩)]
    linarith
  have hmem : (m, (0 : ℝ)) ∈ K := ⟨⟨⟨ham.le, hmb.le⟩, by simp⟩, hmK.le⟩
  obtain ⟨⟨s, κ⟩, ⟨⟨hs, hκ⟩, hle⟩, hmax⟩ :=
    hcomp.exists_isMaxOn ⟨_, hmem⟩ continuous_snd.continuousOn
  simp only [mem_ofPred_eq] at hs hκ hle
  have hmax' : ∀ s' κ', s' ∈ Icc a b → κ' ∈ Icc (0 : ℝ) 1 → theta Φ s' κ' ≤ π → κ' ≤ κ :=
    fun s' κ' h1 h2 h3 => hmax (a := (s', κ')) ⟨⟨h1, h2⟩, h3⟩
  have hκ0 : 0 < κ := by
    obtain ⟨κ', h1, h2, h3⟩ := theta_step hΦ (by simp) hmK
    exact h2.trans_le (hmax' m κ' ⟨ham.le, hmb.le⟩ h1 h3.le)
  have hge := theta_ge hΦ (hI s hs) hκ
  have hΦs := hΦ.le_of_pos (hI s hs).1
  have hlen := len_ge hκ
  have hκs : κ ≤ s := by
    have : π * κ / 4 ≤ s / 100 := by linarith
    nlinarith [pi_gt_three, hκ.1, (hI s hs).1]
  have hκ1 : κ < 1 := hκs.trans_lt (hs.2.trans_lt hb1)
  have hpi := mul_nonneg pi_pos.le hκ.1
  have hsa : s ≠ a := by
    rintro rfl
    linarith
  have hsb : s ≠ b := by
    rintro rfl
    linarith
  have hlt : ∀ s' ∈ Icc a b, π ≤ theta Φ s' κ := by
    intro s' hs'
    by_contra hcon
    obtain ⟨κ', h1, h2, h3⟩ := theta_step hΦ ⟨hκ.1, hκ1⟩ (not_le.1 hcon)
    exact absurd (hmax' s' κ' hs' h1 h3.le) (not_le.2 h2)
  have hθ : theta Φ s κ = π := le_antisymm hle (hlt s hs)
  refine ⟨s, κ, hκ, hκ0, hκs.trans_lt (hs.2.trans_lt hbδ'), hθ, ?_⟩
  have hmin : IsLocalMin (fun s' => ang Φ s' κ (s' + len κ)) s := by
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hs.1 hsa.symm) (lt_of_le_of_ne hs.2 hsb)]
      with s' hs'
    change theta Φ s κ ≤ theta Φ s' κ
    rw [hθ]
    exact hlt s' (Ioo_subset_Icc_self hs')
  have := hmin.hasDerivAt_eq_zero (hasDerivAt_theta hΦ s hκ (len_mem hκ) hθ)
  unfold Balanced
  linarith

end phase3

/-! ### The one-dimensional profile -/

/-- half of the `ξ`-derivative of `F*(x; ξ, 0)²`, where `F*(x; ξ, 0)` is `ξ / √V` for `ξ ≥ 0` and
`-ξ` for `ξ ≤ 0` -/
def flux (Φ : ℝ → ℝ) (x ξ : ℝ) : ℝ := if 0 ≤ ξ then ξ / pot Φ x else ξ

lemma alg_p (ρ r s c D1 κ V : ℝ) (hr : r ≠ 0) :
    (ρ * (-(κ * (V / r ^ 2) * s * c)) * s + ρ * (c * (r ^ 2 + κ * (V / r ^ 2) * s ^ 2))) / r
      - ρ * s * (D1 / (2 * r)) / r ^ 2 = ρ * (r * c - D1 * s / (2 * r ^ 3)) := by
  field_simp
  ring

lemma alg_z (ρ r s c D1 D2 κ : ℝ) (hr : r ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) (V : ℝ)
    (hV : V = r ^ 4 + D2 / (2 * r ^ 2) - 3 / 4 * (D1 / r ^ 2) ^ 2) :
    ρ * (-(κ * (V / r ^ 2) * s * c)) * (r * c - D1 * s / (2 * r ^ 3)) +
      ρ * ((D1 / (2 * r)) * c + r * (-s * (r ^ 2 + κ * (V / r ^ 2) * s ^ 2)) -
        ((D2 * s + D1 * (c * (r ^ 2 + κ * (V / r ^ 2) * s ^ 2))) * (2 * r ^ 3) -
          D1 * s * (2 * (3 * r ^ 2 * (D1 / (2 * r))))) / (2 * r ^ 3) ^ 2)
      = -((1 + κ) * (V * (ρ * s / r))) := by
  have h1 : ρ * (-(κ * (V / r ^ 2) * s * c)) * (r * c - D1 * s / (2 * r ^ 3)) +
      ρ * ((D1 / (2 * r)) * c + r * (-s * (r ^ 2 + κ * (V / r ^ 2) * s ^ 2)) -
        ((D2 * s + D1 * (c * (r ^ 2 + κ * (V / r ^ 2) * s ^ 2))) * (2 * r ^ 3) -
          D1 * s * (2 * (3 * r ^ 2 * (D1 / (2 * r))))) / (2 * r ^ 3) ^ 2)
      = -(ρ * κ * V * s / r) * (s ^ 2 + c ^ 2) -
        ρ * s / r * (r ^ 4 + D2 / (2 * r ^ 2) - 3 / 4 * (D1 / r ^ 2) ^ 2) := by
    field_simp
    ring
  rw [h1, hsc, ← hV]
  ring

section profile

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ) (s κ : ℝ)

/-- angle, amplitude, momentum and its derivative on the rising phase, in `τ = x - s` -/
def yf (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ := ang Φ s κ (s + τ)
def rhof (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ :=
  exp (∫ t in (0 : ℝ)..τ, -(κ * qf Φ (s + t) * sin (yf Φ s κ t) * cos (yf Φ s κ t)))
def rf (Φ : ℝ → ℝ) (s τ : ℝ) : ℝ := √(deriv Φ (s + τ))
def p1 (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ := rhof Φ s κ τ * sin (yf Φ s κ τ) / rf Φ s τ
def z1 (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ :=
  rhof Φ s κ τ * (rf Φ s τ * cos (yf Φ s κ τ) -
    deriv (deriv Φ) (s + τ) * sin (yf Φ s κ τ) / (2 * rf Φ s τ ^ 3))
/-- momentum and its derivative on the falling phase -/
def p2 (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ := -(rf Φ s 0 / √(1 + κ)) * sin (√(1 + κ) * (τ - len κ))
def z2 (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ := -(rf Φ s 0) * cos (√(1 + κ) * (τ - len κ))

variable {s κ}

include hΦ

lemma yf_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 6) :
    HasDerivAt (yf Φ s κ) (rhs Φ κ (s + τ) (yf Φ s κ τ)) τ :=
  (ang_hasDerivAt hΦ s hκ (x := s + τ)
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩).comp_const_add s τ

lemma rf_pos (τ : ℝ) : 0 < rf Φ s τ := Real.sqrt_pos.2 (hΦ.pos _)

lemma rf_sq (τ : ℝ) : rf Φ s τ ^ 2 = deriv Φ (s + τ) := Real.sq_sqrt (hΦ.pos _).le

lemma rf_hasDerivAt (τ : ℝ) :
    HasDerivAt (rf Φ s) (deriv (deriv Φ) (s + τ) / (2 * rf Φ s τ)) τ :=
  ((hΦ.hasDerivAt1 (s + τ)).comp_const_add s τ).sqrt (hΦ.pos _).ne'

lemma rhof_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 6) :
    HasDerivAt (rhof Φ s κ)
      (rhof Φ s κ τ * (-(κ * qf Φ (s + τ) * sin (yf Φ s κ τ) * cos (yf Φ s κ τ)))) τ := by
  have hy : ContinuousOn (yf Φ s κ) (Ioo (-1) 6) := fun t ht =>
    (yf_hasDerivAt hΦ hκ ht).continuousAt.continuousWithinAt
  have hq : Continuous fun t => qf Φ (s + t) :=
    hΦ.q_smooth.continuous.comp (continuous_const.add continuous_id)
  have hk : ContinuousOn (fun t => -(κ * qf Φ (s + t) * sin (yf Φ s κ t) * cos (yf Φ s κ t)))
      (Ioo (-1) 6) :=
    (((continuousOn_const.mul hq.continuousOn).mul (continuous_sin.comp_continuousOn hy)).mul
      (continuous_cos.comp_continuousOn hy)).neg
  exact (hasDerivAt_integral hk (by norm_num) hτ).exp

lemma q_eq (τ : ℝ) : qf Φ (s + τ) = pot Φ (s + τ) / rf Φ s τ ^ 2 := by rw [rf_sq hΦ, qf]

lemma p1_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 6) :
    HasDerivAt (p1 Φ s κ) (z1 Φ s κ τ) τ := by
  have h := (((rhof_hasDerivAt (s := s) hΦ hκ hτ).mul (yf_hasDerivAt (s := s) hΦ hκ hτ).sin)).div
    (rf_hasDerivAt (s := s) hΦ τ) (rf_pos (s := s) hΦ τ).ne'
  refine h.congr_deriv ?_
  rw [z1, ← alg_p _ _ _ _ _ κ (pot Φ (s + τ)) (rf_pos (s := s) hΦ τ).ne', rhs, q_eq hΦ,
    ← rf_sq hΦ]
  have := (rf_pos (s := s) hΦ τ).ne'
  simp only [Pi.mul_apply]
  field_simp

lemma z1_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Ioo (-1 : ℝ) 6) :
    HasDerivAt (z1 Φ s κ) (-((1 + κ) * (pot Φ (s + τ) * p1 Φ s κ τ))) τ := by
  have hr := (rf_pos (s := s) hΦ τ).ne'
  have hD1 : HasDerivAt (fun τ => deriv (deriv Φ) (s + τ)) (deriv (deriv (deriv Φ)) (s + τ)) τ :=
    (hΦ.hasDerivAt2 (s + τ)).comp_const_add s τ
  have hy := yf_hasDerivAt (s := s) hΦ hκ hτ
  have hrd := rf_hasDerivAt (s := s) hΦ τ
  have h := (rhof_hasDerivAt (s := s) hΦ hκ hτ).mul ((hrd.mul hy.cos).sub
    ((hD1.mul hy.sin).div ((hrd.pow 3).const_mul 2)
      (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr))))
  refine h.congr_deriv ?_
  rw [p1, ← alg_z (rhof Φ s κ τ) (rf Φ s τ) (sin (yf Φ s κ τ)) (cos (yf Φ s κ τ))
    (deriv (deriv Φ) (s + τ)) (deriv (deriv (deriv Φ)) (s + τ)) κ hr (sin_sq_add_cos_sq _)
    (pot Φ (s + τ)) (by rw [pot, ← rf_sq hΦ]; ring), rhs, q_eq hΦ, ← rf_sq hΦ]
  norm_num

omit hΦ in
lemma p2_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    HasDerivAt (p2 Φ s κ) (z2 Φ s κ τ) τ := by
  have h0 : √(1 + κ) ≠ 0 := by linarith [(sqrt_one_add_bounds hκ).1]
  have h1 : HasDerivAt (fun τ => √(1 + κ) * (τ - len κ)) (√(1 + κ) * 1) τ :=
    ((hasDerivAt_id τ).sub_const _).const_mul _
  refine (h1.sin.const_mul (-(rf Φ s 0 / √(1 + κ)))).congr_deriv ?_
  rw [z2]
  field_simp

omit hΦ in
lemma z2_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) (τ : ℝ) :
    HasDerivAt (z2 Φ s κ) (-((1 + κ) * p2 Φ s κ τ)) τ := by
  have h0 : √(1 + κ) ≠ 0 := by linarith [(sqrt_one_add_bounds hκ).1]
  have h2 := (sqrt_one_add_bounds hκ).2.2
  have h1 : HasDerivAt (fun τ => √(1 + κ) * (τ - len κ)) (√(1 + κ) * 1) τ :=
    ((hasDerivAt_id τ).sub_const _).const_mul _
  refine (h1.cos.const_mul (-(rf Φ s 0))).congr_deriv ?_
  have h3 : (1 + κ) * (rf Φ s 0 / √(1 + κ)) = rf Φ s 0 * √(1 + κ) := by
    field_simp
    linear_combination (-(rf Φ s 0)) * h2
  rw [p2]
  linear_combination (-(sin (√(1 + κ) * (τ - len κ)))) * h3

lemma yf_zero (hκ : κ ∈ Icc (0 : ℝ) 1) : yf Φ s κ 0 = 0 := by
  simp [yf, ang_self hΦ s hκ]

lemma p1_zero (hκ : κ ∈ Icc (0 : ℝ) 1) : p1 Φ s κ 0 = 0 := by
  simp [p1, yf_zero hΦ hκ]

lemma z1_zero (hκ : κ ∈ Icc (0 : ℝ) 1) : z1 Φ s κ 0 = rf Φ s 0 := by
  simp [z1, yf_zero hΦ hκ, rhof]

omit hΦ in
lemma p1_len (hπ : theta Φ s κ = π) : p1 Φ s κ (len κ) = 0 := by
  have : yf Φ s κ (len κ) = π := hπ
  simp [p1, this]

lemma z1_len (hπ : theta Φ s κ = π) (hb : Balanced Φ s κ) :
    z1 Φ s κ (len κ) = -(rf Φ s 0) := by
  have hy : yf Φ s κ (len κ) = π := hπ
  have h1 : z1 Φ s κ (len κ) = -(rhof Φ s κ (len κ) * rf Φ s (len κ)) := by
    simp [z1, hy]
  rw [h1, neg_inj]
  have hρ : 0 < rhof Φ s κ (len κ) := exp_pos _
  have hsq : (rhof Φ s κ (len κ) * rf Φ s (len κ)) ^ 2 = rf Φ s 0 ^ 2 := by
    rw [mul_pow, rf_sq hΦ, rf_sq hΦ, add_zero, hb, rhof, ← exp_nat_mul, mul_left_comm, ← exp_add,
      ← intervalIntegral.integral_const_mul]
    have : (∫ x in (0 : ℝ)..len κ,
        (2 : ℕ) * -(κ * qf Φ (s + x) * sin (yf Φ s κ x) * cos (yf Φ s κ x))) =
        -∫ t in (0 : ℝ)..len κ, κ * qf Φ (s + t) * sin (2 * ang Φ s κ (s + t)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [yf, sin_two_mul, Nat.cast_ofNat]
      ring
    rw [this, neg_add_cancel, exp_zero, mul_one]
  exact (pow_left_inj₀ (mul_pos hρ (rf_pos hΦ _)).le (rf_pos hΦ _).le two_ne_zero).1 hsq

lemma p1_nonneg (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (len κ)) : 0 ≤ p1 Φ s κ τ := by
  have hl := len_le hκ
  have hmono : MonotoneOn (yf Φ s κ) (Icc 0 (len κ)) := by
    have hd : ∀ t ∈ Icc (0 : ℝ) (len κ), HasDerivAt (yf Φ s κ) (rhs Φ κ (s + t) (yf Φ s κ t)) t :=
      fun t ht => yf_hasDerivAt hΦ hκ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hd t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hd t (Ioo_subset_Icc_self ht)).deriv]
      linarith [rhs_lo hΦ hκ.1 (s + t) (yf Φ s κ t), hΦ.pos (s + t)]
  have h0l : (0 : ℝ) ≤ len κ := hτ.1.trans hτ.2
  have h1 := hmono (left_mem_Icc.2 h0l) hτ hτ.1
  have h2 := hmono hτ (right_mem_Icc.2 h0l) hτ.2
  rw [yf_zero hΦ hκ] at h1
  rw [show yf Φ s κ (len κ) = π from hπ] at h2
  exact div_nonneg (mul_nonneg (exp_pos _).le (sin_nonneg_of_nonneg_of_le_pi h1 h2))
    (rf_pos hΦ _).le

omit hΦ in
lemma p2_len : p2 Φ s κ (len κ) = 0 := by simp [p2]

omit hΦ in
lemma z2_len : z2 Φ s κ (len κ) = -(rf Φ s 0) := by simp [z2]

omit hΦ in
lemma omega_len (hκ : κ ∈ Icc (0 : ℝ) 1) : √(1 + κ) * (2 * π - len κ) = π := by
  have h0 : √(1 + κ) ≠ 0 := by linarith [(sqrt_one_add_bounds hκ).1]
  unfold len
  field_simp
  ring

omit hΦ in
lemma p2_end (hκ : κ ∈ Icc (0 : ℝ) 1) : p2 Φ s κ (2 * π) = 0 := by
  simp [p2, omega_len hκ]

omit hΦ in
lemma z2_end (hκ : κ ∈ Icc (0 : ℝ) 1) : z2 Φ s κ (2 * π) = rf Φ s 0 := by
  simp [z2, omega_len hκ]

lemma p2_nonpos (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (len κ) (2 * π)) :
    p2 Φ s κ τ ≤ 0 := by
  have h0 : 0 < √(1 + κ) := by linarith [(sqrt_one_add_bounds hκ).1]
  have h1 : 0 ≤ √(1 + κ) * (τ - len κ) := mul_nonneg h0.le (by linarith [hτ.1])
  have h2 : √(1 + κ) * (τ - len κ) ≤ π := by
    rw [← omega_len hκ]
    exact mul_le_mul_of_nonneg_left (by linarith [hτ.2]) h0.le
  have h3 := sin_nonneg_of_nonneg_of_le_pi h1 h2
  have h4 : 0 < rf Φ s 0 / √(1 + κ) := div_pos (rf_pos hΦ _) h0
  rw [p2, neg_mul]
  linarith [mul_nonneg h4.le h3]

omit hΦ in
lemma len_lt (hκ : κ ∈ Icc (0 : ℝ) 1) : len κ < 2 * π := by
  linarith [len_le hκ, pi_gt_three]

/-- glued momentum -/
def Pf (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ := if τ ≤ len κ then p1 Φ s κ τ else p2 Φ s κ τ
/-- glued slope `f'` -/
def Nf (Φ : ℝ → ℝ) (s κ τ : ℝ) : ℝ :=
  if τ ≤ len κ then pot Φ (s + τ) * p1 Φ s κ τ else p2 Φ s κ τ
/-- periodic slope on the whole line -/
def nf (Φ : ℝ → ℝ) (s κ x : ℝ) : ℝ := Nf Φ s κ (2 * π * Int.fract ((x - s) / (2 * π)))
/-- the profile -/
def ff (Φ : ℝ → ℝ) (s κ x : ℝ) : ℝ := -(rf Φ s 0) / (1 + κ) + ∫ t in s..x, nf Φ s κ t

lemma Nf_continuousOn (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) :
    ContinuousOn (Nf Φ s κ) (Icc 0 (2 * π)) := by
  have hl := len_le hκ
  have hl0 := (len_mem hκ).1
  have hpc : ContinuousOn (fun τ => pot Φ (s + τ) * p1 Φ s κ τ) (Ioo (-1) 6) := by
    refine ContinuousOn.mul ?_ fun t ht => (p1_hasDerivAt hΦ hκ ht).continuousAt.continuousWithinAt
    exact (hΦ.pot_smooth.continuous.comp (continuous_const.add continuous_id)).continuousOn
  have hp2 : Continuous (p2 Φ s κ) :=
    continuous_iff_continuousAt.2 fun t => (p2_hasDerivAt hκ t).continuousAt
  refine ContinuousOn.if ?_ ?_ ?_
  · rintro a ⟨-, ha⟩
    have : frontier {a : ℝ | a ≤ len κ} = {len κ} := frontier_Iic
    rw [this, mem_singleton_iff] at ha
    subst ha
    rw [p1_len hπ, p2_len, mul_zero]
  · refine hpc.mono ?_
    rintro a ⟨ha, ha2⟩
    have : closure {a : ℝ | a ≤ len κ} = Iic (len κ) := isClosed_Iic.closure_eq
    rw [this] at ha2
    exact ⟨by linarith [ha.1], by linarith [mem_Iic.1 ha2]⟩
  · exact hp2.continuousOn

lemma Nf_zero (hκ : κ ∈ Icc (0 : ℝ) 1) : Nf Φ s κ 0 = 0 := by
  rw [Nf, ite_eq_left (len_mem hκ).1, p1_zero hΦ hκ, mul_zero]

omit hΦ in
lemma Nf_end (hκ : κ ∈ Icc (0 : ℝ) 1) : Nf Φ s κ (2 * π) = 0 := by
  rw [Nf, ite_eq_right (not_le.2 (len_lt hκ)), p2_end hκ]

lemma nf_continuous (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) :
    Continuous (nf Φ s κ) := by
  have hc : ContinuousOn (fun t => Nf Φ s κ (2 * π * t)) (Icc 0 1) := by
    refine (Nf_continuousOn hΦ hκ hπ).comp (continuous_const.mul continuous_id).continuousOn ?_
    intro t ht
    have := pi_pos
    constructor
    · exact mul_nonneg (by positivity) ht.1
    · simpa using mul_le_mul_of_nonneg_left ht.2 (by positivity : (0 : ℝ) ≤ 2 * π)
  have := hc.comp_fract'' (by simp [Nf_zero hΦ hκ, Nf_end hκ])
  exact this.comp ((continuous_id.sub continuous_const).div_const _)

omit hΦ in
lemma nf_periodic (x : ℝ) : nf Φ s κ (x + 2 * π) = nf Φ s κ x := by
  unfold nf
  have : (x + 2 * π - s) / (2 * π) = (x - s) / (2 * π) + 1 := by
    field_simp
    ring
  rw [this, Int.fract_add_one]

lemma nf_eq (hκ : κ ∈ Icc (0 : ℝ) 1) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) (2 * π)) :
    nf Φ s κ (s + τ) = Nf Φ s κ τ := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  rcases eq_or_lt_of_le hτ.2 with h | h
  · rw [h, nf_periodic, Nf_end hκ]
    simp [nf, Nf_zero hΦ hκ]
  · unfold nf
    rw [add_sub_cancel_left, Int.fract_eq_self.2 ⟨div_nonneg hτ.1 hp.le, (div_lt_one hp).2 h⟩,
      mul_div_cancel₀ _ hp.ne']

lemma ff_hasDerivAt (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) (x : ℝ) :
    HasDerivAt (ff Φ s κ) (nf Φ s κ x) x :=
  (((nf_continuous hΦ hκ hπ).integral_hasStrictDerivAt s x).hasDerivAt).const_add _

omit hΦ in
lemma ff_self : ff Φ s κ s = -(rf Φ s 0) / (1 + κ) := by simp [ff]

lemma ff_rise (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (len κ)) : ff Φ s κ (s + τ) = -(z1 Φ s κ τ) / (1 + κ) := by
  have hl := len_le hκ
  have h1 : (1 + κ) ≠ 0 := by linarith [hκ.1]
  have hder : ∀ t ∈ Icc (0 : ℝ) (len κ),
      HasDerivAt (fun t => ff Φ s κ (s + t) - -(z1 Φ s κ t) / (1 + κ)) 0 t := by
    intro t ht
    have e1 := (ff_hasDerivAt hΦ hκ hπ (s + t)).comp_const_add s t
    have e2 := ((z1_hasDerivAt (s := s) hΦ hκ (τ := t)
      ⟨by linarith [ht.1], by linarith [ht.2]⟩).neg).div_const (1 + κ)
    refine (e1.sub e2).congr_deriv ?_
    rw [nf_eq hΦ hκ ⟨ht.1, ht.2.trans (len_lt hκ).le⟩, Nf, ite_eq_left ht.2]
    field_simp
    ring
  have := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) τ hτ
  simp only [add_zero, ff_self, z1_zero hΦ hκ, sub_self] at this
  linarith

lemma ff_fall (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) (hb : Balanced Φ s κ) {τ : ℝ}
    (hτ : τ ∈ Icc (len κ) (2 * π)) : ff Φ s κ (s + τ) = -(z2 Φ s κ τ) / (1 + κ) := by
  have hl0 := (len_mem hκ).1
  have h1 : (1 + κ) ≠ 0 := by linarith [hκ.1]
  have hder : ∀ t ∈ Icc (len κ) (2 * π),
      HasDerivAt (fun t => ff Φ s κ (s + t) - -(z2 Φ s κ t) / (1 + κ)) 0 t := by
    intro t ht
    have e1 := (ff_hasDerivAt hΦ hκ hπ (s + t)).comp_const_add s t
    have e2 := ((z2_hasDerivAt (Φ := Φ) (s := s) hκ t).neg).div_const (1 + κ)
    refine (e1.sub e2).congr_deriv ?_
    rw [nf_eq hΦ hκ ⟨hl0.trans ht.1, ht.2⟩]
    have hN : Nf Φ s κ t = p2 Φ s κ t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, Nf, ite_eq_left le_rfl, p1_len hπ, p2_len, mul_zero]
      · rw [Nf, ite_eq_right (not_le.2 h)]
    rw [hN]
    field_simp
    ring
  have := constant_of_has_deriv_right_zero
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hder t (Ico_subset_Icc_self ht)).hasDerivWithinAt) τ hτ
  simp only [ff_rise hΦ hκ hπ ⟨hl0, le_rfl⟩, z1_len hΦ hπ hb, z2_len, sub_self] at this
  linarith

lemma ff_periodic (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) (hb : Balanced Φ s κ) (x : ℝ) :
    ff Φ s κ (x + 2 * π) = ff Φ s κ x := by
  have hc := nf_continuous hΦ hκ hπ
  have hper : Function.Periodic (nf Φ s κ) (2 * π) := nf_periodic
  have e1 : ff Φ s κ (s + 2 * π) = ff Φ s κ s := by
    rw [ff_fall hΦ hκ hπ hb ⟨(len_lt hκ).le, le_rfl⟩, z2_end hκ, ff_self]
  have e2 : (∫ t in s..(s + 2 * π), nf Φ s κ t) = 0 := by
    have : ff Φ s κ (s + 2 * π) = ff Φ s κ s + ∫ t in s..(s + 2 * π), nf Φ s κ t := by
      rw [ff_self, ff]
    linarith
  have e3 := hper.intervalIntegral_add_eq x s
  have e4 := intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (μ := MeasureTheory.volume) s x)
    (hc.intervalIntegrable (μ := MeasureTheory.volume) x (x + 2 * π))
  unfold ff
  rw [← e4, e3, e2, add_zero]

lemma flux_nf (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) (2 * π)) : flux Φ (s + τ) (nf Φ s κ (s + τ)) = Pf Φ s κ τ := by
  rw [nf_eq hΦ hκ hτ, Nf, Pf]
  split_ifs with h
  · have h1 := mul_nonneg (hΦ.pot_pos (s + τ)).le (p1_nonneg hΦ hκ hπ ⟨hτ.1, h⟩)
    rw [flux, ite_eq_left h1, mul_div_cancel_left₀ _ (hΦ.pot_pos _).ne']
  · have h1 := p2_nonpos (s := s) hΦ hκ ⟨(not_le.1 h).le, hτ.2⟩
    rcases eq_or_lt_of_le h1 with h2 | h2
    · simp [flux, h2]
    · rw [flux, ite_eq_right (not_le.2 h2)]

/-- the weak Euler–Lagrange equation for the profile -/
lemma ff_weak (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) (hb : Balanced Φ s κ)
    {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) (hgp : ∀ x, g (x + 2 * π) = g x) :
    (∫ x in (0 : ℝ)..(2 * π), flux Φ x (nf Φ s κ x) * deriv g x) =
      (1 + κ) * ∫ x in (0 : ℝ)..(2 * π), ff Φ s κ x * g x := by
  have hl := len_le hκ
  have hl0 := (len_mem hκ).1
  have hlt := (len_lt hκ).le
  have h1 : (1 + κ) ≠ 0 := by linarith [hκ.1]
  have hgd : ∀ x, HasDerivAt g (deriv g x) x := fun x =>
    (hg.differentiable (by simp) x).hasDerivAt
  have hgc : Continuous (deriv g) := hg.continuous_deriv (by simp)
  have hgp' : ∀ x, deriv g (x + 2 * π) = deriv g x := fun x => by
    rw [← deriv_comp_add_const, show (fun x => g (x + 2 * π)) = g from funext hgp]
  have hpA : Function.Periodic (fun x => flux Φ x (nf Φ s κ x) * deriv g x) (2 * π) := fun x => by
    simp only [flux, hΦ.pot_per, nf_periodic, hgp']
  have hpB : Function.Periodic (fun x => ff Φ s κ x * g x) (2 * π) := fun x => by
    simp only [ff_periodic hΦ hκ hπ hb, hgp]
  have hshift : ∀ F : ℝ → ℝ, Function.Periodic F (2 * π) →
      (∫ x in (0 : ℝ)..(2 * π), F x) = ∫ τ in (0 : ℝ)..(2 * π), F (s + τ) := by
    intro F hF
    have e := hF.intervalIntegral_add_eq 0 s
    rw [zero_add] at e
    rw [e, intervalIntegral.integral_comp_add_left, add_zero]
  rw [hshift _ hpA, hshift _ hpB]
  have hGd : ∀ τ, HasDerivAt (fun τ => g (s + τ)) (deriv g (s + τ)) τ := fun τ =>
    (hgd (s + τ)).comp_const_add s τ
  have hGc : Continuous fun τ => deriv g (s + τ) :=
    hgc.comp (continuous_const.add continuous_id)
  have hIcc1 : ∀ τ ∈ uIcc 0 (len κ), τ ∈ Icc (0 : ℝ) (len κ) := fun τ h => by
    rwa [uIcc_of_le hl0] at h
  have hIcc2 : ∀ τ ∈ uIcc (len κ) (2 * π), τ ∈ Icc (len κ) (2 * π) := fun τ h => by
    rwa [uIcc_of_le hlt] at h
  have hrng : ∀ τ ∈ Icc (0 : ℝ) (len κ), τ ∈ Ioo (-1 : ℝ) 6 := fun τ h =>
    ⟨by linarith [h.1], by linarith [h.2]⟩
  have hz1c : ContinuousOn (z1 Φ s κ) (uIcc 0 (len κ)) := fun τ h =>
    (z1_hasDerivAt hΦ hκ (hrng τ (hIcc1 τ h))).continuousAt.continuousWithinAt
  have hp1c : ContinuousOn (p1 Φ s κ) (uIcc 0 (len κ)) := fun τ h =>
    (p1_hasDerivAt hΦ hκ (hrng τ (hIcc1 τ h))).continuousAt.continuousWithinAt
  have hz2c : Continuous (z2 Φ s κ) :=
    continuous_iff_continuousAt.2 fun t => (z2_hasDerivAt hκ t).continuousAt
  have hp2c : Continuous (p2 Φ s κ) :=
    continuous_iff_continuousAt.2 fun t => (p2_hasDerivAt hκ t).continuousAt
  have hffc : Continuous fun τ => ff Φ s κ (s + τ) :=
    (continuous_iff_continuousAt.2 fun x => (ff_hasDerivAt hΦ hκ hπ x).continuousAt).comp
      (continuous_const.add continuous_id)
  have hgs : Continuous fun τ => g (s + τ) := hg.continuous.comp (continuous_const.add continuous_id)
  have A1 : (∫ τ in (0 : ℝ)..(len κ), flux Φ (s + τ) (nf Φ s κ (s + τ)) * deriv g (s + τ)) =
      (1 + κ) * ∫ τ in (0 : ℝ)..(len κ), ff Φ s κ (s + τ) * g (s + τ) := by
    have e1 : (∫ τ in (0 : ℝ)..(len κ), flux Φ (s + τ) (nf Φ s κ (s + τ)) * deriv g (s + τ)) =
        ∫ τ in (0 : ℝ)..(len κ), p1 Φ s κ τ * deriv g (s + τ) := by
      refine intervalIntegral.integral_congr fun τ h => ?_
      have hτ := hIcc1 τ h
      simp only [flux_nf hΦ hκ hπ ⟨hτ.1, hτ.2.trans hlt⟩, Pf, ite_eq_left hτ.2]
    rw [e1, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun τ h => p1_hasDerivAt hΦ hκ (hrng τ (hIcc1 τ h))) (fun τ _ => hGd τ)
      hz1c.intervalIntegrable (hGc.intervalIntegrable _ _), p1_len hπ, p1_zero hΦ hκ,
      ← intervalIntegral.integral_const_mul, zero_mul, zero_mul, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ h => ?_
    simp only [ff_rise hΦ hκ hπ (hIcc1 τ h)]
    field_simp
  have A2 : (∫ τ in (len κ)..(2 * π), flux Φ (s + τ) (nf Φ s κ (s + τ)) * deriv g (s + τ)) =
      (1 + κ) * ∫ τ in (len κ)..(2 * π), ff Φ s κ (s + τ) * g (s + τ) := by
    have e1 : (∫ τ in (len κ)..(2 * π), flux Φ (s + τ) (nf Φ s κ (s + τ)) * deriv g (s + τ)) =
        ∫ τ in (len κ)..(2 * π), p2 Φ s κ τ * deriv g (s + τ) := by
      refine intervalIntegral.integral_congr fun τ h => ?_
      have hτ := hIcc2 τ h
      simp only [flux_nf hΦ hκ hπ ⟨hl0.trans hτ.1, hτ.2⟩]
      congr 1
      rcases eq_or_lt_of_le hτ.1 with h | h
      · rw [← h, Pf, ite_eq_left le_rfl, p1_len hπ, p2_len]
      · rw [Pf, ite_eq_right (not_le.2 h)]
    rw [e1, intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun τ _ => p2_hasDerivAt hκ τ) (fun τ _ => hGd τ)
      (hz2c.intervalIntegrable _ _) (hGc.intervalIntegrable _ _), p2_len, p2_end hκ,
      ← intervalIntegral.integral_const_mul, zero_mul, zero_mul, sub_zero, zero_sub,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun τ h => ?_
    simp only [ff_fall hΦ hκ hπ hb (hIcc2 τ h)]
    field_simp
  have hint1 : ∀ a b : ℝ, IntervalIntegrable (fun τ => ff Φ s κ (s + τ) * g (s + τ))
      MeasureTheory.volume a b := fun a b => (hffc.mul hgs).intervalIntegrable a b
  have hfl : ContinuousOn (fun τ => flux Φ (s + τ) (nf Φ s κ (s + τ)) * deriv g (s + τ))
      (Icc 0 (2 * π)) := by
    have hP : ContinuousOn (fun τ => flux Φ (s + τ) (nf Φ s κ (s + τ))) (Icc 0 (2 * π)) := by
      have hform : ∀ x ξ : ℝ, flux Φ x ξ = max ξ 0 / pot Φ x + min ξ 0 := by
        intro x ξ
        unfold flux
        split_ifs with h
        · rw [max_eq_left h, min_eq_right h, add_zero]
        · rw [max_eq_right (not_le.1 h).le, min_eq_left (not_le.1 h).le, zero_div, zero_add]
      simp only [hform]
      have hn : Continuous fun τ => nf Φ s κ (s + τ) :=
        (nf_continuous hΦ hκ hπ).comp (continuous_const.add continuous_id)
      have hV : Continuous fun τ => pot Φ (s + τ) :=
        hΦ.pot_smooth.continuous.comp (continuous_const.add continuous_id)
      exact (((hn.max continuous_const).div hV fun τ => (hΦ.pot_pos _).ne').add
        (hn.min continuous_const)).continuousOn
    exact hP.mul hGc.continuousOn
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := len κ)
      ((hfl.mono (by rw [uIcc_of_le hl0]; exact Icc_subset_Icc_right hlt)).intervalIntegrable)
      ((hfl.mono (by rw [uIcc_of_le hlt]; exact Icc_subset_Icc_left hl0)).intervalIntegrable),
    ← intervalIntegral.integral_add_adjacent_intervals (hint1 0 (len κ)) (hint1 (len κ) (2 * π)),
    A1, A2, mul_add]

end profile

/-! ### The Randers norm on one tangent plane -/

/-- the Randers norm with parameter `a > 0`:
`√(((a+1)/2)² v₁² + ((a+1)⁴/(16 a³)) v₂²) + ((a-1)/2) v₁` -/
def rnorm (a : ℝ) (v : ℝ × ℝ) : ℝ :=
  √(((a + 1) / 2) ^ 2 * v.1 ^ 2 + (a + 1) ^ 4 / (16 * a ^ 3) * v.2 ^ 2) + (a - 1) / 2 * v.1

/-- Navigation data of the same norm: its unit ball is the ellipse with centre `(ww a, 0)` and
half-axes `hh a` and `1 / hh a`, see `rnorm_lt_one_iff`. -/
def hh (a : ℝ) : ℝ := (a + 1) / (2 * a)
def ww (a : ℝ) : ℝ := (1 - a) / (2 * a)

/-- the dual norm in closed form -/
def dnorm (a ξ η : ℝ) : ℝ := √(hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2) + ww a * ξ

section point

variable {a : ℝ} (ha : 0 < a)

include ha

lemma hh_pos : 0 < hh a := div_pos (by linarith) (by linarith)

lemma hw : hh a ^ 2 - ww a ^ 2 = 1 / a := by
  unfold hh ww
  field_simp
  ring

lemma abs_ww_lt : |ww a| < hh a := by
  have h := hw ha
  have : ww a ^ 2 < hh a ^ 2 := by
    have : 0 < 1 / a := by positivity
    linarith
  exact abs_lt_of_sq_lt_sq this (hh_pos ha).le

lemma rnorm_eq (v : ℝ × ℝ) : rnorm a v =
    √(a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2) - a * ww a * v.1 := by
  have e1 : a ^ 2 * hh a ^ 2 = ((a + 1) / 2) ^ 2 := by unfold hh; field_simp
  have e2 : a * hh a ^ 4 = (a + 1) ^ 4 / (16 * a ^ 3) := by unfold hh; field_simp; norm_num
  have e3 : a * ww a = (1 - a) / 2 := by unfold ww; field_simp
  rw [e1, e2, e3, rnorm]
  ring

lemma quad_pos {v : ℝ × ℝ} (hv : v ≠ 0) :
    0 < a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2 := by
  have h0 := hh_pos ha
  by_cases h1 : v.1 = 0
  · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
    rw [h1]
    positivity
  · positivity

lemma rnorm_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < rnorm a v := by
  have h0 := hh_pos ha
  have hq := quad_pos ha hv
  rw [rnorm_eq ha, sub_pos]
  apply Real.lt_sqrt_of_sq_lt
  have e : a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2 - (a * ww a * v.1) ^ 2 =
      a * (v.1 ^ 2 + hh a ^ 4 * v.2 ^ 2) := by
    have h := hw ha
    have : a * (hh a ^ 2 - ww a ^ 2) = 1 := by rw [h]; field_simp
    linear_combination (a * v.1 ^ 2) * this
  have : 0 < v.1 ^ 2 + hh a ^ 4 * v.2 ^ 2 := by
    by_cases h1 : v.1 = 0
    · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
      rw [h1]
      positivity
    · positivity
  nlinarith [mul_pos ha this]

/-- navigation form: `((v₁ - W F)/h)² + (h v₂)² = F²` -/
lemma rnorm_nav (v : ℝ × ℝ) :
    (v.1 - ww a * rnorm a v) ^ 2 + hh a ^ 4 * v.2 ^ 2 = hh a ^ 2 * rnorm a v ^ 2 := by
  have hq : 0 ≤ a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2 := by
    have := hh_pos ha
    positivity
  have hs := Real.sq_sqrt hq
  rw [rnorm_eq ha]
  set R := √(a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2)
  have h := hw ha
  have h' : a * (hh a ^ 2 - ww a ^ 2) = 1 := by rw [h]; field_simp
  have key : a * ((v.1 - ww a * (R - a * ww a * v.1)) ^ 2 + hh a ^ 4 * v.2 ^ 2) =
      a * (hh a ^ 2 * (R - a * ww a * v.1) ^ 2) := by
    linear_combination (-(R - a * ww a * v.1) ^ 2 - a * v.1 ^ 2) * h' - hs
  exact mul_left_cancel₀ ha.ne' key

lemma rnorm_lt_one_iff (v : ℝ × ℝ) :
    rnorm a v < 1 ↔ ((hh a)⁻¹ * (v.1 - ww a)) ^ 2 + (hh a * v.2) ^ 2 < 1 := by
  have h0 := hh_pos ha
  have h := hw ha
  have h' : a * (hh a ^ 2 - ww a ^ 2) = 1 := by rw [h]; field_simp
  have hwl := abs_lt.1 (abs_ww_lt ha)
  have e1 : ((hh a)⁻¹ * (v.1 - ww a)) ^ 2 + (hh a * v.2) ^ 2 < 1 ↔
      (v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2 < hh a ^ 2 := by
    rw [← sub_pos, ← sub_pos (a := hh a ^ 2)]
    have : hh a ^ 2 - ((v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2) =
        hh a ^ 2 * (1 - (((hh a)⁻¹ * (v.1 - ww a)) ^ 2 + (hh a * v.2) ^ 2)) := by
      field_simp
    rw [this, mul_pos_iff_of_pos_left (by positivity)]
  have e2 : (1 + a * ww a * v.1) ^ 2 - (a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2) =
      a * (hh a ^ 2 - ((v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2)) := by
    linear_combination (-a * v.1 ^ 2 - 1) * h'
  rw [e1, rnorm_eq ha, sub_lt_iff_lt_add]
  constructor
  · intro hlt
    have hpos : 0 < 1 + a * ww a * v.1 := (Real.sqrt_nonneg _).trans_lt hlt
    rw [Real.sqrt_lt' hpos] at hlt
    have : 0 < a * (hh a ^ 2 - ((v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2)) := by
      rw [← e2]; linarith
    have := (mul_pos_iff_of_pos_left ha).1 this
    linarith
  · intro hlt
    have hsq : (v.1 - ww a) ^ 2 < hh a ^ 2 := by
      have : 0 ≤ hh a ^ 4 * v.2 ^ 2 := by positivity
      linarith
    have hd := abs_lt.1 (abs_lt_of_sq_lt_sq hsq h0.le)
    have hpos : 0 < 1 + a * ww a * v.1 := by
      have e3 : 1 + a * ww a * v.1 = a * (hh a ^ 2 + ww a * (v.1 - ww a)) := by
        linear_combination -h'
      rw [e3]
      have : |ww a * (v.1 - ww a)| < hh a * hh a := by
        rw [abs_mul]
        exact mul_lt_mul'' (abs_ww_lt ha) (abs_lt.2 hd) (abs_nonneg _) (abs_nonneg _)
      have := (abs_lt.1 this).1
      exact mul_pos ha (by nlinarith)
    rw [Real.sqrt_lt' hpos]
    have : 0 < a * (hh a ^ 2 - ((v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2)) :=
      mul_pos ha (by linarith)
    rw [← e2] at this
    linarith

omit ha in
lemma rnorm_homog (v : ℝ × ℝ) {c : ℝ} (hc : 0 ≤ c) : rnorm a (c • v) = c * rnorm a v := by
  have : ((a + 1) / 2) ^ 2 * (c • v).1 ^ 2 + (a + 1) ^ 4 / (16 * a ^ 3) * (c • v).2 ^ 2 =
      c ^ 2 * (((a + 1) / 2) ^ 2 * v.1 ^ 2 + (a + 1) ^ 4 / (16 * a ^ 3) * v.2 ^ 2) := by
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [rnorm, this, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc, rnorm, Prod.smul_fst,
    smul_eq_mul]
  ring

omit ha in
lemma cauchy2 (p q x y : ℝ) : p * x + q * y ≤ √(p ^ 2 + q ^ 2) * √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (p * y - q * x)])

/-- the closed form really is the dual norm -/
lemma isGreatest_dual (ξ η : ℝ) :
    IsGreatest {r : ℝ | ∃ v : ℝ × ℝ, v ≠ 0 ∧ r = (ξ * v.1 + η * v.2) / rnorm a v}
      (dnorm a ξ η) := by
  have h0 := hh_pos ha
  have h := hw ha
  have h' : a * (hh a ^ 2 - ww a ^ 2) = 1 := by rw [h]; field_simp
  have harg : 0 ≤ hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2 := by positivity
  have hS2 := Real.sq_sqrt harg
  constructor
  · rcases (Real.sqrt_nonneg (hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2)).eq_or_lt with hS | hS
    · have hz : hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2 = 0 := by
        rw [← hS2, ← hS]; norm_num
      have h1 : 0 ≤ hh a ^ 2 * ξ ^ 2 := by positivity
      have h2 : 0 ≤ η ^ 2 / hh a ^ 2 := by positivity
      have hξ : ξ = 0 := by
        have : hh a ^ 2 * ξ ^ 2 = 0 := by linarith
        rcases mul_eq_zero.1 this with h3 | h3
        · exact absurd h3 (by positivity)
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
      have hη : η = 0 := by
        have : η ^ 2 / hh a ^ 2 = 0 := by linarith
        rcases div_eq_zero_iff.1 this with h3 | h3
        · exact pow_eq_zero_iff (two_ne_zero) |>.1 h3
        · exact absurd h3 (by positivity)
      refine ⟨(1, 0), by simp, ?_⟩
      simp [dnorm, hξ, hη]
    · set S := √(hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2) with hSdef
      set v : ℝ × ℝ := (ww a + hh a * (hh a * ξ / S), η / hh a / S / hh a) with hv
      have hSne := hS.ne'
      have hu : (hh a * ξ / S) ^ 2 + (η / hh a / S) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (by positivity), hS2]
        field_simp
      have hu1 : |hh a * ξ / S| ≤ 1 := by
        rw [← sq_le_one_iff_abs_le_one]
        have := sq_nonneg (η / hh a / S)
        linarith
      have hF : rnorm a v = 1 := by
        have hq : a ^ 2 * hh a ^ 2 * v.1 ^ 2 + a * hh a ^ 4 * v.2 ^ 2 =
            (1 + a * ww a * v.1) ^ 2 := by
          have e1 : hh a ^ 4 * v.2 ^ 2 = hh a ^ 2 * (η / hh a / S) ^ 2 := by
            simp only [hv]; field_simp
          have e2 : v.1 - ww a = hh a * (hh a * ξ / S) := by simp [hv]
          have e3 : (v.1 - ww a) ^ 2 + hh a ^ 4 * v.2 ^ 2 = hh a ^ 2 := by
            rw [e1, e2]; linear_combination (hh a ^ 2) * hu
          linear_combination (a * v.1 ^ 2 + 1) * h' + a * e3
        have hpos : 0 ≤ 1 + a * ww a * v.1 := by
          have e3 : 1 + a * ww a * v.1 = a * hh a * (hh a + ww a * (hh a * ξ / S)) := by
            simp only [hv]
            linear_combination -h'
          rw [e3]
          have : |ww a * (hh a * ξ / S)| ≤ hh a * 1 := by
            rw [abs_mul]
            exact mul_le_mul (abs_ww_lt ha).le hu1 (abs_nonneg _) h0.le
          have := (abs_le.1 this).1
          exact mul_nonneg (by positivity) (by linarith)
        rw [rnorm_eq ha, hq, Real.sqrt_sq hpos]
        ring
      refine ⟨v, ?_, ?_⟩
      · intro hv0
        rw [hv0, show (0 : ℝ × ℝ) = (0 : ℝ) • (0 : ℝ × ℝ) by simp, rnorm_homog _ le_rfl] at hF
        simp at hF
      · rw [hF, div_one, dnorm, ← hSdef]
        have e : ξ * v.1 + η * v.2 = ww a * ξ + (hh a ^ 2 * ξ ^ 2 + η ^ 2 / hh a ^ 2) / S := by
          simp only [hv]; field_simp; ring
        rw [e, ← hS2]
        field_simp
        ring
  · rintro r ⟨v, hv, rfl⟩
    have hF := rnorm_pos ha hv
    rw [div_le_iff₀ hF]
    have hnav := rnorm_nav ha v
    have hc := cauchy2 (hh a * ξ) (η / hh a) ((v.1 - ww a * rnorm a v) / hh a) (hh a * v.2)
    have e1 : ((v.1 - ww a * rnorm a v) / hh a) ^ 2 + (hh a * v.2) ^ 2 = rnorm a v ^ 2 := by
      have : ((v.1 - ww a * rnorm a v) / hh a) ^ 2 + (hh a * v.2) ^ 2 =
          ((v.1 - ww a * rnorm a v) ^ 2 + hh a ^ 4 * v.2 ^ 2) / hh a ^ 2 := by
        field_simp
      rw [this, hnav]
      field_simp
    rw [e1, Real.sqrt_sq hF.le, mul_pow, div_pow] at hc
    have e2 : hh a * ξ * ((v.1 - ww a * rnorm a v) / hh a) + η / hh a * (hh a * v.2) =
        ξ * v.1 + η * v.2 - ww a * ξ * rnorm a v := by
      field_simp
      ring
    rw [e2] at hc
    unfold dnorm
    linarith

/-- strong convexity, in the form "the Hessian of `F²/2` is positive definite" -/
lemma rnorm_convex {v u : ℝ × ℝ} (hv : v ≠ 0) (hu : u ≠ 0) :
    0 < deriv (deriv fun t : ℝ => rnorm a (v + t • u) ^ 2 / 2) 0 := by
  have h0 := hh_pos ha
  set α := a ^ 2 * hh a ^ 2 with hα
  set β := a * hh a ^ 4 with hβ
  set γ := -(a * ww a) with hγ
  have hαp : 0 < α := by positivity
  have hβp : 0 < β := by positivity
  set Q : ℝ → ℝ := fun t => α * (v.1 + t * u.1) ^ 2 + β * (v.2 + t * u.2) ^ 2 with hQ
  set Q' : ℝ → ℝ := fun t => α * (v.1 + t * u.1) * u.1 + β * (v.2 + t * u.2) * u.2 with hQ'
  have hform : (fun t : ℝ => rnorm a (v + t • u) ^ 2 / 2) =
      fun t => (√(Q t) + γ * (v.1 + t * u.1)) ^ 2 / 2 := by
    funext t
    have e1 : (v + t • u).1 = v.1 + t * u.1 := by simp
    have e2 : (v + t • u).2 = v.2 + t * u.2 := by simp
    rw [rnorm_eq ha, e1, e2, sub_eq_add_neg,
      show -(a * ww a * (v.1 + t * u.1)) = γ * (v.1 + t * u.1) by rw [hγ]; ring]
  have hQ0 : 0 < Q 0 := by simpa [hQ] using quad_pos ha hv
  have hlin : ∀ (p q t : ℝ), HasDerivAt (fun t => p + t * q) q t := fun p q t => by
    simpa using ((hasDerivAt_id t).mul_const q).const_add p
  have hQd : ∀ t, HasDerivAt Q (2 * Q' t) t := by
    intro t
    refine ((((hlin v.1 u.1 t).pow 2).const_mul α).add
      (((hlin v.2 u.2 t).pow 2).const_mul β)).congr_deriv ?_
    simp only [hQ']
    norm_num
    ring
  have hQ'd : ∀ t, HasDerivAt Q' (α * u.1 ^ 2 + β * u.2 ^ 2) t := by
    intro t
    refine ((((hlin v.1 u.1 t).const_mul α).mul_const u.1).add
      (((hlin v.2 u.2 t).const_mul β).mul_const u.2)).congr_deriv ?_
    ring
  have hcont : Continuous Q := continuous_iff_continuousAt.2 fun t => (hQd t).continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < Q t := hcont.continuousAt.eventually (lt_mem_nhds hQ0)
  have hs : ∀ t, 0 < Q t → HasDerivAt (fun t => √(Q t)) (Q' t / √(Q t)) t := by
    intro t ht
    refine ((hQd t).sqrt ht.ne').congr_deriv ?_
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hd1 : deriv (fun t : ℝ => rnorm a (v + t • u) ^ 2 / 2) =ᶠ[𝓝 0]
      fun t => (√(Q t) + γ * (v.1 + t * u.1)) * (Q' t / √(Q t) + γ * u.1) := by
    filter_upwards [hev] with t ht
    rw [hform]
    have := (((hs t ht).add ((hlin v.1 u.1 t).const_mul γ)).pow 2).div_const 2
    refine (this.congr_deriv ?_).deriv
    simp only [Pi.add_apply]
    norm_num
    ring
  rw [hd1.deriv_eq]
  have hsne : √(Q 0) ≠ 0 := (Real.sqrt_pos.2 hQ0).ne'
  have hd2 := ((hs 0 hQ0).add ((hlin v.1 u.1 0).const_mul γ)).mul
    (((hQ'd 0).div (hs 0 hQ0) hsne).add_const (γ * u.1))
  have hd2' : deriv (fun t => (√(Q t) + γ * (v.1 + t * u.1)) * (Q' t / √(Q t) + γ * u.1)) 0 =
      (Q' 0 / √(Q 0) + γ * u.1) ^ 2 + (√(Q 0) + γ * v.1) *
        (((α * u.1 ^ 2 + β * u.2 ^ 2) * Q 0 - Q' 0 ^ 2) / √(Q 0) ^ 3) := by
    refine hd2.deriv.trans ?_
    have hsq := Real.sq_sqrt hQ0.le
    simp only [Pi.add_apply, Pi.div_apply, zero_mul, add_zero]
    rw [← hsq]
    simp only [Real.sqrt_sq (Real.sqrt_nonneg _)]
    field_simp
  rw [hd2']
  have hFpos : 0 < √(Q 0) + γ * v.1 := by
    have := rnorm_pos ha hv
    rw [rnorm_eq ha] at this
    simp only [hQ, zero_mul, add_zero, hγ]
    linarith
  have hdisc : (α * u.1 ^ 2 + β * u.2 ^ 2) * Q 0 - Q' 0 ^ 2 =
      α * β * (v.1 * u.2 - v.2 * u.1) ^ 2 := by
    simp only [hQ, hQ', zero_mul, add_zero]
    ring
  rw [hdisc]
  have hs3 : 0 < √(Q 0) ^ 3 := pow_pos (Real.sqrt_pos.2 hQ0) 3
  by_cases hc : v.1 * u.2 - v.2 * u.1 = 0
  · obtain ⟨k, hk1, hk2, hk0⟩ : ∃ k : ℝ, u.1 = k * v.1 ∧ u.2 = k * v.2 ∧ k ≠ 0 := by
      by_cases h1 : v.1 = 0
      · have h2 : v.2 ≠ 0 := fun h => hv (Prod.ext h1 h)
        have h3 : u.1 = 0 := by
          rw [h1, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hc
          exact hc.resolve_left h2
        refine ⟨u.2 / v.2, by rw [h3, h1, mul_zero], by field_simp, ?_⟩
        refine div_ne_zero (fun h4 => hu (Prod.ext h3 h4)) h2
      · refine ⟨u.1 / v.1, by field_simp, ?_, ?_⟩
        · field_simp
          linarith
        · refine div_ne_zero (fun h4 => hu (Prod.ext h4 ?_)) h1
          rw [h4, mul_zero, sub_zero, mul_eq_zero] at hc
          exact hc.resolve_left h1
    have e : Q' 0 / √(Q 0) + γ * u.1 = k * (√(Q 0) + γ * v.1) := by
      have : Q' 0 = k * √(Q 0) ^ 2 := by
        rw [Real.sq_sqrt hQ0.le]
        simp only [hQ, hQ', zero_mul, add_zero, hk1, hk2]
        ring
      rw [this, hk1]
      field_simp
    rw [e, hc]
    have : 0 < (k * (√(Q 0) + γ * v.1)) ^ 2 := by
      have := mul_ne_zero hk0 hFpos.ne'
      positivity
    simpa using this
  · have h1 : 0 < (√(Q 0) + γ * v.1) * (α * β * (v.1 * u.2 - v.2 * u.1) ^ 2 / √(Q 0) ^ 3) :=
      mul_pos hFpos (div_pos (by positivity) hs3)
    have h2 := sq_nonneg (Q' 0 / √(Q 0) + γ * u.1)
    linarith

omit ha in
lemma absq_expand (n p : ℝ) :
    |(n + p) * |n + p| - n * |n| - 2 * |n| * p| ≤ p ^ 2 := by
  rcases le_total 0 n with hn | hn <;> rcases le_total 0 (n + p) with hp | hp
  · rw [abs_of_nonneg hn, abs_of_nonneg hp, abs_of_nonneg] <;> nlinarith [sq_nonneg p]
  · rw [abs_of_nonneg hn, abs_of_nonpos hp, abs_le]
    have h1 := mul_nonneg hn (show 0 ≤ -(n + 2 * p) by linarith)
    have h2 := sq_nonneg (n + p)
    constructor <;> nlinarith
  · rw [abs_of_nonpos hn, abs_of_nonneg hp, abs_le]
    have h1 := mul_nonneg (neg_nonneg.2 hn) (show 0 ≤ n + 2 * p by linarith)
    have h2 := sq_nonneg (n + p)
    constructor <;> nlinarith
  · rw [abs_of_nonpos hn, abs_of_nonpos hp, abs_le]
    constructor <;> nlinarith [sq_nonneg p]

omit ha in
lemma expand_aux {h w : ℝ} (h1 : 1 / 2 ≤ h) (h2 : h ≤ 2) (hw2 : |w| ≤ 2) (n p q : ℝ) :
    |(√(h ^ 2 * (n + p) ^ 2 + q ^ 2 / h ^ 2) + w * (n + p)) ^ 2 -
      (((h ^ 2 + w ^ 2) * n + 2 * h * w * |n|) * n +
        2 * (((h ^ 2 + w ^ 2) * n + 2 * h * w * |n|) * p))| ≤ 60 * (p ^ 2 + q ^ 2) := by
  have h0 : 0 < h := by linarith
  have hX : ∃ X, X = n + p := ⟨_, rfl⟩
  obtain ⟨X, hX⟩ := hX
  have hT2 := absq_expand n p
  rw [← hX] at hT2 ⊢
  have hS : ∃ S, S = √(h ^ 2 * X ^ 2 + q ^ 2 / h ^ 2) := ⟨_, rfl⟩
  obtain ⟨S, hS⟩ := hS
  rw [← hS]
  have hq0 : 0 ≤ q ^ 2 / h ^ 2 := by positivity
  have hS2 : S ^ 2 = h ^ 2 * X ^ 2 + q ^ 2 / h ^ 2 := by
    rw [hS]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 ≤ S := by rw [hS]; exact Real.sqrt_nonneg _
  have hSge : h * |X| ≤ S := by
    rw [hS]
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow, sq_abs]
    linarith
  have hq4 : q ^ 2 / h ^ 2 ≤ 4 * q ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ 4 * h ^ 2 := by nlinarith
    nlinarith [sq_nonneg q]
  have hd := sub_nonneg.2 hSge
  have hT1 : |X * (S - h * |X|)| ≤ 8 * q ^ 2 := by
    rw [abs_mul, abs_of_nonneg hd]
    have e2 : (S + h * |X|) * (S - h * |X|) = q ^ 2 / h ^ 2 := by
      have : |X| ^ 2 = X ^ 2 := sq_abs X
      linear_combination hS2 - h ^ 2 * this
    have e3 : h * |X| * (S - h * |X|) ≤ (S + h * |X|) * (S - h * |X|) :=
      mul_le_mul_of_nonneg_right (by linarith) hd
    have e4 : 0 ≤ |X| * (S - h * |X|) := mul_nonneg (abs_nonneg _) hd
    have e5 : 1 / 2 * (|X| * (S - h * |X|)) ≤ h * (|X| * (S - h * |X|)) :=
      mul_le_mul_of_nonneg_right h1 e4
    linarith [mul_assoc h |X| (S - h * |X|)]
  have hdec : (S + w * X) ^ 2 - (((h ^ 2 + w ^ 2) * n + 2 * h * w * |n|) * n +
      2 * (((h ^ 2 + w ^ 2) * n + 2 * h * w * |n|) * p)) =
      ((h ^ 2 + w ^ 2) * p ^ 2 + q ^ 2 / h ^ 2) + 2 * w * (X * (S - h * |X|)) +
        2 * w * h * (X * |X| - n * |n| - 2 * |n| * p) := by
    linear_combination hS2 + (h ^ 2 + w ^ 2) * (X + n + p) * hX
  rw [hdec]
  have hwsq : w ^ 2 ≤ 4 := by
    have := sq_le_sq' (abs_le.1 hw2).1 (abs_le.1 hw2).2
    linarith
  have hhsq : h ^ 2 ≤ 4 := by nlinarith
  have b1 : |(h ^ 2 + w ^ 2) * p ^ 2 + q ^ 2 / h ^ 2| ≤ 8 * p ^ 2 + 4 * q ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right (add_le_add hhsq hwsq) (sq_nonneg p)
    linarith
  have b3 : |2 * w * (X * (S - h * |X|))| ≤ 32 * q ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ)]
    have := mul_le_mul hw2 hT1 (abs_nonneg _) (by norm_num)
    linarith
  have b4 : |2 * w * h * (X * |X| - n * |n| - 2 * |n| * p)| ≤ 8 * p ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (zero_lt_two' ℝ), abs_of_pos h0]
    have e1 : |w| * h ≤ 2 * 2 := mul_le_mul hw2 h2 h0.le (by norm_num)
    have := mul_le_mul e1 hT2 (abs_nonneg _) (by norm_num)
    linarith
  refine (abs_add_three _ _ _).trans ?_
  linarith [sq_nonneg p, sq_nonneg q]

/-- quadratic Taylor estimate for the square of the dual norm at `(n, 0)` -/
lemma dnorm_expand (h1 : 1 / 2 ≤ hh a) (h2 : hh a ≤ 2) (n p q : ℝ) :
    |dnorm a (n + p) q ^ 2 - ((if 0 ≤ n then n / a ^ 2 else n) * n +
      2 * ((if 0 ≤ n then n / a ^ 2 else n) * p))| ≤ 60 * (p ^ 2 + q ^ 2) := by
  have hfl : (if 0 ≤ n then n / a ^ 2 else n) =
      (hh a ^ 2 + ww a ^ 2) * n + 2 * hh a * ww a * |n| := by
    have e1 : hh a + ww a = 1 / a := by unfold hh ww; field_simp; ring
    have e2 : hh a - ww a = 1 := by unfold hh ww; field_simp; ring
    split_ifs with hn
    · rw [abs_of_nonneg hn]
      have : n / a ^ 2 = (hh a + ww a) ^ 2 * n := by rw [e1]; field_simp
      rw [this]; ring
    · rw [abs_of_neg (not_le.1 hn)]
      have : n = (hh a - ww a) ^ 2 * n := by rw [e2]; ring
      linear_combination this
  rw [hfl]
  exact expand_aux h1 h2 ((abs_ww_lt ha).le.trans h2) n p q

end point

/-! ### The metric on the torus -/

/-- The Randers metric on `ℝ²/(2πℤ)²` attached to the angle function `Φ`: at the point `(x, y)` it
is the Randers norm with parameter `√(pot Φ x)`. -/
def torusMetric (Φ : ℝ → ℝ) (z v : ℝ × ℝ) : ℝ := rnorm (√(pot Φ z.1)) v

section metric

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ)

include hΦ

lemma sqrt_pot_pos (x : ℝ) : 0 < √(pot Φ x) := Real.sqrt_pos.2 (hΦ.pot_pos x)

lemma torusMetric_smooth : ContDiffOn ℝ ∞
    (fun q : (ℝ × ℝ) × (ℝ × ℝ) => torusMetric Φ q.1 q.2) {q | q.2 ≠ 0} := by
  have ha : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => √(pot Φ q.1.1) :=
    (hΦ.pot_smooth.comp (contDiff_fst.comp contDiff_fst)).sqrt fun q => (hΦ.pot_pos _).ne'
  have h1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
  have h2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) => q.2.2 := contDiff_snd.comp contDiff_snd
  have hc : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((√(pot Φ q.1.1) + 1) / 2) ^ 2 * q.2.1 ^ 2 +
        (√(pot Φ q.1.1) + 1) ^ 4 / (16 * √(pot Φ q.1.1) ^ 3) * q.2.2 ^ 2 := by
    refine ((((ha.add contDiff_const).div_const 2).pow 2).mul (h1.pow 2)).add
      ((((ha.add contDiff_const).pow 4).div (contDiff_const.mul (ha.pow 3)) fun q => ?_).mul
        (h2.pow 2))
    have := sqrt_pot_pos hΦ q.1.1
    positivity
  refine (hc.contDiffOn.sqrt fun q hq => ?_).add
    (((ha.sub contDiff_const).div_const 2).mul h1).contDiffOn
  have hp := sqrt_pot_pos hΦ q.1.1
  have hh0 := hh_pos hp
  by_cases hq1 : q.2.1 = 0
  · have hq2 : q.2.2 ≠ 0 := fun h => hq (Prod.ext hq1 h)
    rw [hq1]
    positivity
  · positivity

theorem torusMetric_isFinsler : IsFinsler (torusMetric Φ) where
  periodic v z := by
    constructor
    · simp only [torusMetric, Prod.fst_add, hΦ.pot_per]
    · simp only [torusMetric, Prod.fst_add, add_zero]
  smooth := torusMetric_smooth hΦ
  pos z _ hv := rnorm_pos (sqrt_pot_pos hΦ z.1) hv
  homog _ v _ hc := rnorm_homog v hc
  convex z _ _ hv hu := rnorm_convex (sqrt_pot_pos hΦ z.1) hv hu

omit hΦ in
lemma clm_apply (ξ : ℝ × ℝ →L[ℝ] ℝ) (v : ℝ × ℝ) : ξ v = ξ (1, 0) * v.1 + ξ (0, 1) * v.2 := by
  have : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  conv_lhs => rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma dualNorm_eq (z : ℝ × ℝ) (ξ : ℝ × ℝ →L[ℝ] ℝ) :
    dualNorm (torusMetric Φ) z ξ = dnorm (√(pot Φ z.1)) (ξ (1, 0)) (ξ (0, 1)) := by
  have h := (isGreatest_dual (sqrt_pot_pos hΦ z.1) (ξ (1, 0)) (ξ (0, 1))).csSup_eq
  rw [← h, dualNorm]
  simp only [torusMetric, ← clm_apply]

omit hΦ in
lemma volume_unit_ball {a : ℝ} (ha : 0 < a) :
    volume {v : ℝ × ℝ | rnorm a v < 1} = volume {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1} := by
  have h0 := hh_pos ha
  set f : ℝ → ℝ := fun x => (hh a)⁻¹ * (x - ww a) with hf
  set g : ℝ → ℝ := fun y => hh a * y with hg
  have hfm : Measurable f := by fun_prop
  have hgm : Measurable g := by fun_prop
  have hD : MeasurableSet {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1} :=
    (isOpen_lt (by fun_prop) continuous_const).measurableSet
  have hpre : {v : ℝ × ℝ | rnorm a v < 1} =
      Prod.map f g ⁻¹' {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1} := by
    ext v
    exact rnorm_lt_one_iff ha v
  have hmf : Measure.map f volume = ENNReal.ofReal |hh a| • (volume : Measure ℝ) := by
    have e1 : f = (fun x => (hh a)⁻¹ * x) ∘ fun x => x - ww a := rfl
    rw [e1, ← Measure.map_map (by fun_prop) (by fun_prop),
      (measurePreserving_sub_right (volume : Measure ℝ) (ww a)).map_eq,
      Real.map_volume_mul_left (inv_ne_zero h0.ne'), inv_inv]
  have hmg : Measure.map g volume = ENNReal.ofReal |(hh a)⁻¹| • (volume : Measure ℝ) :=
    Real.map_volume_mul_left h0.ne'
  rw [hpre, ← Measure.map_apply (hfm.prodMap hgm) hD, Measure.volume_eq_prod,
    ← Measure.map_prod_map _ _ hfm hgm, hmf, hmg, Measure.prod_smul_left, Measure.prod_smul_right,
    smul_smul, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_inv_cancel₀ h0.ne', abs_one,
    ENNReal.ofReal_one, one_smul]

omit hΦ in
lemma volume_disc_toReal : (volume {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1}).toReal ≠ 0 := by
  have hop : IsOpen {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1} :=
    isOpen_lt (by fun_prop) continuous_const
  refine ENNReal.toReal_ne_zero.2 ⟨(hop.measure_pos _ ⟨0, by simp⟩).ne', ?_⟩
  have hsub : {v : ℝ × ℝ | v.1 ^ 2 + v.2 ^ 2 < 1} ⊆ Icc (-1, -1) (1, 1) := by
    intro v hv
    have hv' : v.1 ^ 2 + v.2 ^ 2 < 1 := hv
    have h1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
      (show v.1 * v.1 ≤ 1 by nlinarith [sq_nonneg v.2]))
    have h2 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2
      (show v.2 * v.2 ≤ 1 by nlinarith [sq_nonneg v.1]))
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  exact (measure_mono hsub).trans_lt isCompact_Icc.measure_lt_top |>.ne

lemma bhDensity_eq (z : ℝ × ℝ) : bhDensity (torusMetric Φ) z = 1 := by
  unfold bhDensity torusMetric
  rw [volume_unit_ball (sqrt_pot_pos hΦ z.1)]
  exact div_self volume_disc_toReal

end metric

/-! ### Integrals over the torus -/

lemma cell_compact : IsCompact cell := isCompact_Icc.prod isCompact_Icc

lemma integrableOn_cell {G : ℝ × ℝ → ℝ} (hG : Continuous G) : IntegrableOn G cell :=
  hG.continuousOn.integrableOn_compact cell_compact

lemma cell_integral {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    (∫ z in cell, G z) = ∫ y in Icc (0 : ℝ) (2 * π), ∫ x in (0 : ℝ)..(2 * π), G (x, y) := by
  have hi : Integrable G (((volume : Measure ℝ).restrict (Icc 0 (2 * π))).prod
      ((volume : Measure ℝ).restrict (Icc 0 (2 * π)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact integrableOn_cell hG
  unfold cell
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm G hi]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  rw [integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le (by positivity)]

lemma hasDerivAt_of_quad {f : ℝ → ℝ} {c₀ c₁ M : ℝ}
    (h : ∀ t, |f t - (c₀ + t * c₁)| ≤ M * t ^ 2) : HasDerivAt f c₁ 0 ∧ f 0 = c₀ := by
  have h0 : f 0 = c₀ := by
    have := h 0
    simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at this
    linarith [abs_nonpos_iff.1 this]
  refine ⟨?_, h0⟩
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_dist_tendsto_zero]
  have hz : Tendsto (fun t : ℝ => M * |t|) (𝓝[≠] 0) (𝓝 0) := by
    have : Continuous fun t : ℝ => M * |t| := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hz
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := ht
  rw [Real.dist_eq, zero_add, h0, smul_eq_mul]
  have e : t⁻¹ * (f t - c₀) - c₁ = (f t - (c₀ + t * c₁)) / t := by
    field_simp
    ring
  rw [e, abs_div, div_le_iff₀ (abs_pos.2 ht0), mul_assoc, abs_mul_abs_self, ← sq]
  exact h t

section critical

variable {Φ : ℝ → ℝ} (hΦ : IsPhase Φ) {s κ : ℝ}

include hΦ

lemma flux_continuous (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) :
    Continuous fun x => flux Φ x (nf Φ s κ x) := by
  have hform : ∀ x ξ : ℝ, flux Φ x ξ = max ξ 0 / pot Φ x + min ξ 0 := by
    intro x ξ
    unfold flux
    split_ifs with h
    · rw [max_eq_left h, min_eq_right h, add_zero]
    · rw [max_eq_right (not_le.1 h).le, min_eq_left (not_le.1 h).le, zero_div, zero_add]
  simp only [hform]
  have hn := nf_continuous (s := s) hΦ hκ hπ
  exact (((hn.max continuous_const).div hΦ.pot_smooth.continuous fun x => (hΦ.pot_pos _).ne').add
    (hn.min continuous_const))

lemma ff_continuous (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) : Continuous (ff Φ s κ) :=
  continuous_iff_continuousAt.2 fun x => (ff_hasDerivAt hΦ hκ hπ x).continuousAt

lemma ff_contDiff (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) :
    ContDiff ℝ 1 (ff Φ s κ) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun x => (ff_hasDerivAt hΦ hκ hπ x).differentiableAt, ?_⟩
  rw [show deriv (ff Φ s κ) = nf Φ s κ from funext fun x => (ff_hasDerivAt hΦ hκ hπ x).deriv]
  exact nf_continuous hΦ hκ hπ

omit hΦ in
lemma fderiv_apply_continuous {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (w : ℝ × ℝ) :
    Continuous fun z => fderiv ℝ v z w :=
  (hv.continuous_fderiv (by simp)).clm_apply continuous_const

/-- the weak Euler–Lagrange equation on the torus -/
lemma weak2 (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π) (hb : Balanced Φ s κ)
    {v : ℝ × ℝ → ℝ} (hv : ContDiff ℝ 1 v) (hvp : Periodic2 v) :
    (∫ z in cell, flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0)) =
      (1 + κ) * ∫ z in cell, ff Φ s κ z.1 * v z := by
  have hA : Continuous fun z : ℝ × ℝ => flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0) :=
    ((flux_continuous hΦ hκ hπ).comp continuous_fst).mul (fderiv_apply_continuous hv _)
  have hB : Continuous fun z : ℝ × ℝ => ff Φ s κ z.1 * v z :=
    ((ff_continuous hΦ hκ hπ).comp continuous_fst).mul hv.continuous
  rw [cell_integral hA, cell_integral hB, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only
  have hg : ContDiff ℝ 1 fun x : ℝ => v (x, y) := hv.comp (contDiff_id.prodMk contDiff_const)
  have hgp : ∀ x : ℝ, v (x + 2 * π, y) = v (x, y) := fun x => by
    have := (hvp (x, y)).1
    simpa using this
  have hder : ∀ x : ℝ, deriv (fun x : ℝ => v (x, y)) x = fderiv ℝ v (x, y) (1, 0) := by
    intro x
    have h1 : HasFDerivAt v (fderiv ℝ v (x, y)) (x, y) :=
      (hv.differentiable (by simp) _).hasFDerivAt
    have h2 : HasDerivAt (fun x : ℝ => (x, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (h1.comp_hasDerivAt x h2).deriv
  have := ff_weak hΦ hκ hπ hb hg hgp
  simpa only [hder] using this

/-- **A balanced turning point gives a critical value `1 + κ` of the Rayleigh quotient.** -/
theorem isCriticalValue_of_balanced (hκ : κ ∈ Icc (0 : ℝ) 1) (hπ : theta Φ s κ = π)
    (hb : Balanced Φ s κ) : IsCriticalValue (torusMetric Φ) (1 + κ) := by
  set f : ℝ × ℝ → ℝ := fun z => ff Φ s κ z.1 with hf
  have hfc : ContDiff ℝ 1 f := (ff_contDiff hΦ hκ hπ).comp contDiff_fst
  have hfp : Periodic2 f := fun z => by
    constructor
    · simp only [hf, Prod.fst_add, ff_periodic hΦ hκ hπ hb]
    · simp only [hf, Prod.fst_add, add_zero]
  have hfd : ∀ z, HasFDerivAt f (nf Φ s κ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    intro z
    have h := (ff_hasDerivAt hΦ hκ hπ z.1).hasFDerivAt.comp z
      (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := z))
    refine h.congr_fderiv ?_
    ext <;> simp
  have hl : (0 : ℝ) < 1 + κ := by linarith [hκ.1]
  have hfs : ff Φ s κ s ≠ 0 := by
    rw [ff_self]
    exact div_ne_zero (neg_ne_zero.2 (rf_pos hΦ 0).ne') hl.ne'
  have hnc : Continuous fun z : ℝ × ℝ => nf Φ s κ z.1 :=
    (nf_continuous hΦ hκ hπ).comp continuous_fst
  have hflc : Continuous fun z : ℝ × ℝ => flux Φ z.1 (nf Φ s κ z.1) :=
    (flux_continuous hΦ hκ hπ).comp continuous_fst
  -- mass and energy of the profile
  set D0 := ∫ z in cell, f z ^ 2 with hD0
  have hD0pos : 0 < D0 := by
    have hc : Continuous fun z : ℝ × ℝ => f z ^ 2 := hfc.continuous.pow 2
    rw [hD0, cell_integral hc]
    have hper : Function.Periodic (fun x => ff Φ s κ x ^ 2) (2 * π) := fun x => by
      simp only [ff_periodic hΦ hκ hπ hb]
    have hpos : 0 < ∫ x in (0 : ℝ)..(2 * π), ff Φ s κ x ^ 2 := by
      have e := hper.intervalIntegral_add_eq 0 s
      rw [zero_add] at e
      rw [e]
      refine intervalIntegral.integral_pos (by linarith [pi_pos])
        ((ff_continuous hΦ hκ hπ).pow 2).continuousOn (fun x _ => sq_nonneg _)
        ⟨s, ⟨le_rfl, by linarith [pi_pos]⟩, by positivity⟩
    simp only [hf]
    rw [setIntegral_const, smul_eq_mul]
    refine mul_pos ?_ hpos
    rw [Real.volume_real_Icc_of_le (by positivity)]
    linarith [pi_pos]
  have hE0 : (∫ z in cell, flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1) = (1 + κ) * D0 := by
    have h := weak2 hΦ hκ hπ hb hfc hfp
    have e : ∀ z, fderiv ℝ f z (1, 0) = nf Φ s κ z.1 := fun z => by
      rw [(hfd z).fderiv]; simp
    simp only [e] at h
    rw [h, hD0]
    congr 2
    funext z
    simp only [hf]
    ring
  -- the two parts of the Rayleigh quotient along a line
  have hmass : ∀ v : ℝ × ℝ → ℝ, Continuous v →
      HasDerivAt (fun t : ℝ => mass (torusMetric Φ) fun z => f z + t * v z)
        (2 * ∫ z in cell, f z * v z) 0 ∧
      mass (torusMetric Φ) (fun z => f z + 0 * v z) = D0 := by
    intro v hv
    refine hasDerivAt_of_quad (f := fun t : ℝ => mass (torusMetric Φ) fun z => f z + t * v z)
      (M := ∫ z in cell, v z ^ 2) fun t => ?_
    have i1 : Integrable (fun z => f z ^ 2) (volume.restrict cell) :=
      integrableOn_cell (hfc.continuous.pow 2)
    have i2 : Integrable (fun z => 2 * t * (f z * v z)) (volume.restrict cell) :=
      (integrableOn_cell (hfc.continuous.mul hv)).const_mul _
    have i3 : Integrable (fun z => t ^ 2 * v z ^ 2) (volume.restrict cell) :=
      (integrableOn_cell (hv.pow 2)).const_mul _
    have i12 : Integrable (fun z => f z ^ 2 + 2 * t * (f z * v z)) (volume.restrict cell) :=
      i1.add i2
    have e : mass (torusMetric Φ) (fun z => f z + t * v z) =
        D0 + t * (2 * ∫ z in cell, f z * v z) + t ^ 2 * ∫ z in cell, v z ^ 2 := by
      unfold mass
      simp only [bhDensity_eq hΦ, mul_one]
      have e1 : ∀ z, (f z + t * v z) ^ 2 = (f z ^ 2 + (2 * t) * (f z * v z)) + t ^ 2 * v z ^ 2 :=
        fun z => by ring
      simp only [e1]
      rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul]
      ring
    rw [e]
    have hn : 0 ≤ ∫ z in cell, v z ^ 2 := integral_nonneg fun z => sq_nonneg _
    rw [show D0 + t * (2 * ∫ z in cell, f z * v z) + t ^ 2 * (∫ z in cell, v z ^ 2) -
      (D0 + t * (2 * ∫ z in cell, f z * v z)) = (∫ z in cell, v z ^ 2) * t ^ 2 by ring,
      abs_of_nonneg (by positivity)]
  have henergy : ∀ v : ℝ × ℝ → ℝ, ContDiff ℝ 1 v →
      HasDerivAt (fun t : ℝ => energy (torusMetric Φ) fun z => f z + t * v z)
        (2 * ∫ z in cell, flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0)) 0 ∧
      energy (torusMetric Φ) (fun z => f z + 0 * v z) = (1 + κ) * D0 := by
    intro v hv
    have hvx := fderiv_apply_continuous hv (1, 0)
    have hvy := fderiv_apply_continuous hv (0, 1)
    refine hasDerivAt_of_quad (f := fun t : ℝ => energy (torusMetric Φ) fun z => f z + t * v z)
      (M := 60 * ∫ z in cell, (fderiv ℝ v z (1, 0) ^ 2 + fderiv ℝ v z (0, 1) ^ 2)) fun t => ?_
    have hfdt : ∀ z, HasFDerivAt (fun z => f z + t * v z)
        (nf Φ s κ z.1 • ContinuousLinearMap.fst ℝ ℝ ℝ + t • fderiv ℝ v z) z := fun z =>
      (hfd z).add ((hv.differentiable (by simp) z).hasFDerivAt.const_mul t)
    have e : energy (torusMetric Φ) (fun z => f z + t * v z) = ∫ z in cell,
        dnorm (√(pot Φ z.1)) (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0))
          (t * fderiv ℝ v z (0, 1)) ^ 2 := by
      unfold energy
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [bhDensity_eq hΦ, mul_one, dualNorm_eq hΦ, (hfdt z).fderiv]
      simp
    have ha : Continuous fun z : ℝ × ℝ => √(pot Φ z.1) :=
      continuous_sqrt.comp (hΦ.pot_smooth.continuous.comp continuous_fst)
    have hane : ∀ z : ℝ × ℝ, 2 * √(pot Φ z.1) ≠ 0 := fun z =>
      mul_ne_zero two_ne_zero (sqrt_pot_pos hΦ z.1).ne'
    have hhc : Continuous fun z : ℝ × ℝ => hh (√(pot Φ z.1)) :=
      (ha.add continuous_const).div (continuous_const.mul ha) hane
    have hwc : Continuous fun z : ℝ × ℝ => ww (√(pot Φ z.1)) :=
      (continuous_const.sub ha).div (continuous_const.mul ha) hane
    have hhne : ∀ z : ℝ × ℝ, hh (√(pot Φ z.1)) ^ 2 ≠ 0 := fun z =>
      pow_ne_zero 2 (hh_pos (sqrt_pot_pos hΦ z.1)).ne'
    have hdc : Continuous fun z : ℝ × ℝ => dnorm (√(pot Φ z.1))
        (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0)) (t * fderiv ℝ v z (0, 1)) ^ 2 := by
      unfold dnorm
      exact ((continuous_sqrt.comp (((hhc.pow 2).mul ((hnc.add (hvx.const_mul t)).pow 2)).add
        (((hvy.const_mul t).pow 2).div (hhc.pow 2) hhne))).add
        (hwc.mul (hnc.add (hvx.const_mul t)))).pow 2
    have i0 := integrableOn_cell hdc
    have i1 : Integrable (fun z : ℝ × ℝ => flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1)
        (volume.restrict cell) := integrableOn_cell (hflc.mul hnc)
    have i2 : Integrable (fun z : ℝ × ℝ =>
        2 * t * (flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0))) (volume.restrict cell) :=
      (integrableOn_cell (hflc.mul hvx)).const_mul _
    have i12 : Integrable (fun z : ℝ × ℝ => flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1 +
        2 * t * (flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0))) (volume.restrict cell) :=
      i1.add i2
    have i3 : Integrable (fun z => fderiv ℝ v z (1, 0) ^ 2 + fderiv ℝ v z (0, 1) ^ 2)
        (volume.restrict cell) := integrableOn_cell ((hvx.pow 2).add (hvy.pow 2))
    rw [e, ← hE0]
    have hcomb : (∫ z in cell, dnorm (√(pot Φ z.1)) (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0))
          (t * fderiv ℝ v z (0, 1)) ^ 2) -
        ((∫ z in cell, flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1) +
          t * (2 * ∫ z in cell, flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0))) =
        ∫ z in cell, (dnorm (√(pot Φ z.1)) (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0))
          (t * fderiv ℝ v z (0, 1)) ^ 2 - (flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1 +
            2 * t * (flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0)))) := by
      rw [integral_sub i0 i12, integral_add i1 i2, integral_const_mul]
      ring
    rw [hcomb, ← Real.norm_eq_abs]
    have hbound : ∀ z, ‖dnorm (√(pot Φ z.1)) (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0))
          (t * fderiv ℝ v z (0, 1)) ^ 2 - (flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1 +
            2 * t * (flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0)))‖ ≤
        60 * t ^ 2 * (fderiv ℝ v z (1, 0) ^ 2 + fderiv ℝ v z (0, 1) ^ 2) := by
      intro z
      have hp := sqrt_pot_pos hΦ z.1
      have hsq : √(pot Φ z.1) ^ 2 = pot Φ z.1 := Real.sq_sqrt (hΦ.pot_pos z.1).le
      have hge : 1 / 3 ≤ √(pot Φ z.1) := by
        apply Real.le_sqrt_of_sq_le
        have := (hΦ.pot_bounds z.1).1
        linarith
      have h1 : 1 / 2 ≤ hh (√(pot Φ z.1)) := by
        unfold hh
        rw [le_div_iff₀ (by positivity)]
        linarith
      have h2 : hh (√(pot Φ z.1)) ≤ 2 := by
        unfold hh
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h := dnorm_expand hp h1 h2 (nf Φ s κ z.1) (t * fderiv ℝ v z (1, 0))
        (t * fderiv ℝ v z (0, 1))
      rw [hsq] at h
      rw [Real.norm_eq_abs]
      have hfx : flux Φ z.1 (nf Φ s κ z.1) =
          if 0 ≤ nf Φ s κ z.1 then nf Φ s κ z.1 / pot Φ z.1 else nf Φ s κ z.1 := rfl
      rw [← hfx] at h
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · congr 1; ring
      · ring
    refine (norm_integral_le_integral_norm _).trans ?_
    calc (∫ z in cell, ‖dnorm (√(pot Φ z.1)) (nf Φ s κ z.1 + t * fderiv ℝ v z (1, 0))
          (t * fderiv ℝ v z (0, 1)) ^ 2 - (flux Φ z.1 (nf Φ s κ z.1) * nf Φ s κ z.1 +
            2 * t * (flux Φ z.1 (nf Φ s κ z.1) * fderiv ℝ v z (1, 0)))‖)
        ≤ ∫ z in cell, 60 * t ^ 2 * (fderiv ℝ v z (1, 0) ^ 2 + fderiv ℝ v z (0, 1) ^ 2) :=
          integral_mono ((i0.sub i12).norm) (i3.const_mul _) hbound
      _ = 60 * (∫ z in cell, (fderiv ℝ v z (1, 0) ^ 2 + fderiv ℝ v z (0, 1) ^ 2)) * t ^ 2 := by
          rw [integral_const_mul]; ring
  refine ⟨f, hfc, hfp, ⟨(s, 0), hfs⟩, ?_, ?_, ?_⟩
  · -- mean value zero
    have h := weak2 hΦ hκ hπ hb (v := fun _ => 1) contDiff_const (fun z => ⟨rfl, rfl⟩)
    simp only [fderiv_fun_const, Pi.zero_apply, _root_.zero_apply, mul_zero,
      integral_zero, mul_one] at h
    simp only [bhDensity_eq hΦ, mul_one]
    rcases mul_eq_zero.1 h.symm with h1 | h1
    · exact absurd h1 hl.ne'
    · exact h1
  · have h1 := (hmass (fun _ => 0) continuous_const).2
    have h2 := (henergy (fun _ => 0) contDiff_const).2
    simp only [mul_zero, add_zero] at h1 h2
    rw [rayleigh, h1, h2, mul_div_cancel_right₀ _ hD0pos.ne']
  · intro v hv hvp
    obtain ⟨m1, m2⟩ := hmass v hv.continuous
    obtain ⟨e1, e2⟩ := henergy v hv
    have hne : mass (torusMetric Φ) (fun z => f z + 0 * v z) ≠ 0 := by
      rw [m2]; exact hD0pos.ne'
    have h := e1.div m1 hne
    refine h.congr_deriv ?_
    rw [m2, e2, weak2 hΦ hκ hπ hb hv hvp, div_eq_zero_iff]
    left
    ring

end critical

/-! ### Main results -/

/-- **The nonlinear spectrum of an explicit Randers 2-torus accumulates at `1`.**  With
`k(x) = e^{-1/sin x} sin(1/sin x)` where `sin x > 0` and `k(x) = 0` elsewhere, put
`Φ(x) = x + e k(x)`.  For every sufficiently small `e > 0` the metric `torusMetric Φ` is a smooth
strongly convex Finsler metric whose Busemann-Hausdorff volume form is `dx dy`, the number `1` is a
critical value of `ε`, and every interval `(1, 1 + δ)` contains another critical value. -/
theorem critical_values_accumulate : ∃ e₀ : ℝ, 0 < e₀ ∧ ∀ e : ℝ, 0 < e → e ≤ e₀ →
    IsFinsler (torusMetric fun x => x + e * prof x) ∧
    (∀ z, bhDensity (torusMetric fun x => x + e * prof x) z = 1) ∧
    IsCriticalValue (torusMetric fun x => x + e * prof x) 1 ∧
    ∀ δ : ℝ, 0 < δ → ∃ lam : ℝ, 1 < lam ∧ lam < 1 + δ ∧
      IsCriticalValue (torusMetric fun x => x + e * prof x) lam := by
  obtain ⟨e₀, h0, h⟩ := exists_phase
  refine ⟨e₀, h0, fun e he hle => ?_⟩
  have hΦ := h e he hle
  refine ⟨torusMetric_isFinsler hΦ, bhDensity_eq hΦ, ?_, fun δ hδ => ?_⟩
  · obtain ⟨h1, h2⟩ := balanced_zero hΦ
    simpa using isCriticalValue_of_balanced hΦ (s := 0) (κ := 0) (by simp) h1 h2
  · obtain ⟨s, κ, hκ, h0, h1, h2, h3⟩ := exists_balanced hΦ hδ
    exact ⟨1 + κ, by linarith, by linarith, isCriticalValue_of_balanced hΦ hκ h2 h3⟩

/-- **The claim fails.**  On some compact Finsler manifold (a Randers 2-torus), no set `S` of real
numbers that contains the critical values above (for instance the set of all critical values of `ε`
on `H^{1,2}`, or the set of critical values attained at `C¹` functions) is discrete, and no such
set can be listed as a strictly increasing sequence `λ₁ < λ₂ < ⋯`. -/
theorem not_discrete_spectrum : ∃ F : ℝ × ℝ → ℝ × ℝ → ℝ, IsFinsler F ∧
    ∀ S : Set ℝ, {lam : ℝ | IsCriticalValue F lam} ⊆ S →
      ¬ DiscreteTopology S ∧ ¬ ∃ lam : ℕ → ℝ, StrictMono lam ∧ range lam = S := by
  obtain ⟨e₀, h0, h⟩ := critical_values_accumulate
  obtain ⟨hF, -, h1, hacc⟩ := h e₀ h0 le_rfl
  refine ⟨_, hF, fun S hS => ⟨?_, ?_⟩⟩
  · intro hd
    have hopen : IsOpen ({⟨1, hS h1⟩} : Set S) := isOpen_discrete _
    obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 hopen
    have hmem : (1 : ℝ) ∈ U := by
      have : (⟨1, hS h1⟩ : S) ∈ Subtype.val ⁻¹' U := by
        rw [hUe]; rfl
      exact this
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hU 1 hmem
    obtain ⟨lam, hl1, hl2, hl3⟩ := hacc δ hδ
    have hin : (⟨lam, hS hl3⟩ : S) ∈ Subtype.val ⁻¹' U := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
      linarith
    rw [hUe, mem_singleton_iff, Subtype.mk.injEq] at hin
    linarith
  · rintro ⟨lam, hmono, hrange⟩
    obtain ⟨n, hn⟩ : (1 : ℝ) ∈ range lam := by rw [hrange]; exact hS h1
    have hgap : 0 < lam (n + 1) - 1 := by
      rw [← hn]; exact sub_pos.2 (hmono (Nat.lt_succ_self n))
    obtain ⟨l, hl1, hl2, hl3⟩ := hacc _ hgap
    obtain ⟨m, rfl⟩ : l ∈ range lam := by rw [hrange]; exact hS hl3
    rw [← hn] at hl1
    have h2 : lam m < lam (n + 1) := by linarith
    have h3 := hmono.lt_iff_lt.1 hl1
    have h4 := hmono.lt_iff_lt.1 h2
    omega

end

end FinslerSpectrum

/-
# PHYS-0006: the superradiance flux identity, kernel-checked for every real potential

Setting: the radial problem of a massless scalar field of frequency `ω` and azimuthal number `m`
on Kerr, written on the tortoise line as `u'' + V u = 0` with a REAL potential `V` (the standard
reduction of the s = 0 Teukolsky radial equation for real `ω`; that reduction is NOT formalized here).
Boundary data: a purely ingoing wave `T e^{-ikr*}` at the horizon (`r* → -∞`), with
`k = ω - m Ω_H`, and `A e^{-iωr*} + B e^{iωr*}` at infinity (`r* → +∞`), derivatives included.

Proved (no `sorry`, standard axioms only):
- `wron_const`: `W = Im(conj(u) u')` is constant because `V` is real.
- `horizon_current`, `infinity_current`: the asymptotic waves carry `-k |T|²` and `ω (|B|² - |A|²)`;
  the oscillating cross terms at infinity cancel exactly.
- `flux_identity`: `ω (|B|² - |A|²) = -k |T|²`.
- `amplified_iff`, `kerr_superradiant_iff`: for `ω > 0` and `T ≠ 0`, `|B| > |A|` exactly when
  `ω < m Ω_H`, so the amplification `Z = |B|²/|A|² - 1` changes sign exactly at `ω = m Ω_H`.
- `schwarzschild_absorbs`: with `Ω_H = 0` every `ω > 0` has `|B| < |A|` (Z < 0).

This is the linear scattering gain only. It says nothing about the bound-state instability
(black-hole bomb) growth rates, backreaction or saturation, which need a mass term or mirror and
remain open. Credits: Zel'dovich (1971), Starobinsky (1973), Teukolsky (1973, doi:10.1086/152444),
Teukolsky & Press (1974, doi:10.1086/153180); review
Brito, Cardoso & Pani, Lect. Notes Phys. 971 (2020), arXiv:1501.06570. Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

open Filter Topology Complex

namespace SuperradianceFlux

/-- The phase `e^{iθ}` for real `θ`. -/
noncomputable def ph (θ : ℝ) : ℂ := Complex.exp (θ * I)

theorem ph_eq (θ : ℝ) : ph θ = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * I := by
  rw [ph, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem norm_ph (θ : ℝ) : ‖ph θ‖ = 1 := Complex.norm_exp_ofReal_mul_I θ

/-- The Wronskian current `W = Im(conj(u) u')`. -/
noncomputable def wron (u u' : ℝ → ℂ) (r : ℝ) : ℝ := (starRingEnd ℂ (u r) * u' r).im

/-- For `u'' + V u = 0` with a REAL potential `V`, the Wronskian current is constant. -/
theorem wron_const (V : ℝ → ℝ) (u u' : ℝ → ℂ)
    (hu : ∀ r, HasDerivAt u (u' r) r) (hu' : ∀ r, HasDerivAt u' (-(V r : ℂ) * u r) r)
    (r s : ℝ) : wron u u' r = wron u u' s := by
  have hd : ∀ r, HasDerivAt (wron u u') 0 r := by
    intro r
    have h1 : HasDerivAt (fun r => starRingEnd ℂ (u r)) (starRingEnd ℂ (u' r)) r :=
      (hu r).star
    have h2 := h1.mul (hu' r)
    have h3 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt r h2
    have hv : Complex.imCLM (starRingEnd ℂ (u' r) * u' r + starRingEnd ℂ (u r) *
        (-(V r : ℂ) * u r)) = 0 := by
      simp only [Complex.imCLM_apply, Complex.add_im, Complex.mul_im, Complex.mul_re,
        Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
        Complex.ofReal_im]
      ring
    rw [hv] at h3
    exact h3
  have hdiff : Differentiable ℝ (wron u u') := fun r => (hd r).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun r => (hd r).deriv) r s

/-- Identifying a constant current with the current of the asymptotic wave: if
`u - a → 0`, `u' - b → 0` along a nontrivial filter, `a, b` are bounded and
`Im(conj(a) b)` is the constant `c∞`, then the constant value of `W` is `c∞`. -/
theorem const_eq_limit (l : Filter ℝ) [l.NeBot] (u u' a b : ℝ → ℂ) (c cinf M : ℝ)
    (hW : ∀ r, wron u u' r = c) (ha : ∀ r, ‖a r‖ ≤ M) (hb : ∀ r, ‖b r‖ ≤ M)
    (hab : ∀ r, (starRingEnd ℂ (a r) * b r).im = cinf)
    (h1 : Tendsto (fun r => u r - a r) l (𝓝 0)) (h2 : Tendsto (fun r => u' r - b r) l (𝓝 0)) :
    c = cinf := by
  set e1 := fun r => ‖u r - a r‖
  set e2 := fun r => ‖u' r - b r‖
  have t1 : Tendsto e1 l (𝓝 0) := by simpa using h1.norm
  have t2 : Tendsto e2 l (𝓝 0) := by simpa using h2.norm
  have tg : Tendsto (fun r => e1 r * M + M * e2 r + e1 r * e2 r) l (𝓝 0) := by
    simpa using ((t1.mul_const M).add (t2.const_mul M)).add (t1.mul t2)
  have bound : ∀ r, |c - cinf| ≤ e1 r * M + M * e2 r + e1 r * e2 r := by
    intro r
    have hM : 0 ≤ M := (norm_nonneg _).trans (ha r)
    have key : starRingEnd ℂ (u r) * u' r - starRingEnd ℂ (a r) * b r =
        starRingEnd ℂ (u r - a r) * b r + starRingEnd ℂ (a r) * (u' r - b r) +
          starRingEnd ℂ (u r - a r) * (u' r - b r) := by
      simp only [map_sub]; ring
    have him : c - cinf = (starRingEnd ℂ (u r) * u' r - starRingEnd ℂ (a r) * b r).im := by
      rw [Complex.sub_im, ← hW r, ← hab r]; rfl
    rw [him]
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [key]
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_left (hb r) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul_of_nonneg_right (ha r) (norm_nonneg _)
    · rw [norm_mul, Complex.norm_conj]
  have : |c - cinf| ≤ 0 := ge_of_tendsto' tg bound
  have := abs_nonpos_iff.mp this
  linarith

/-- Current of the purely ingoing horizon wave `T e^{-ikr*}`: `Im(conj(a) a') = -k |T|²`. -/
theorem horizon_current (k r : ℝ) (T : ℂ) :
    (starRingEnd ℂ (T * ph (-(k * r))) * (-(k : ℂ) * I * T * ph (-(k * r)))).im
      = -k * ‖T‖ ^ 2 := by
  have h := Real.sin_sq_add_cos_sq (-(k * r))
  rw [ph_eq, Complex.sq_norm, Complex.normSq_apply]
  generalize Real.cos (-(k * r)) = c at h ⊢
  generalize Real.sin (-(k * r)) = s at h ⊢
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  linear_combination (-k * (T.im ^ 2 + T.re ^ 2)) * h

/-- Current of `A e^{-iωr*} + B e^{iωr*}`: `ω (|B|² - |A|²)`; the cross terms cancel. -/
theorem infinity_current (ω r : ℝ) (A B : ℂ) :
    (starRingEnd ℂ (A * ph (-(ω * r)) + B * ph (ω * r)) *
        ((ω : ℂ) * I * (-A * ph (-(ω * r)) + B * ph (ω * r)))).im
      = ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) := by
  have h := Real.sin_sq_add_cos_sq (ω * r)
  rw [ph_eq, ph_eq, Real.cos_neg, Real.sin_neg, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  generalize Real.cos (ω * r) = c at h ⊢
  generalize Real.sin (ω * r) = s at h ⊢
  simp only [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.ofReal_neg, Complex.I_re, Complex.I_im, map_add, map_mul, map_neg]
  linear_combination (-ω * (A.im ^ 2 + A.re ^ 2 - B.im ^ 2 - B.re ^ 2)) * h

/-- **Flux identity.** Let `u'' + V u = 0` on the tortoise line with `V` real, a purely ingoing
wave `T e^{-ikr*}` at the horizon (`r* → -∞`) and `A e^{-iωr*} + B e^{iωr*}` at infinity
(`r* → +∞`), with matching derivatives. Then `ω (|B|² - |A|²) = -k |T|²`. -/
theorem flux_identity (ω k : ℝ) (A B T : ℂ) (V : ℝ → ℝ) (u u' : ℝ → ℂ)
    (hu : ∀ r, HasDerivAt u (u' r) r) (hu' : ∀ r, HasDerivAt u' (-(V r : ℂ) * u r) r)
    (hH : Tendsto (fun r => u r - T * ph (-(k * r))) atBot (𝓝 0))
    (hH' : Tendsto (fun r => u' r - (-(k : ℂ) * I * T * ph (-(k * r)))) atBot (𝓝 0))
    (hI : Tendsto (fun r => u r - (A * ph (-(ω * r)) + B * ph (ω * r))) atTop (𝓝 0))
    (hI' : Tendsto (fun r => u' r - ((ω : ℂ) * I * (-A * ph (-(ω * r)) + B * ph (ω * r))))
      atTop (𝓝 0)) :
    ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) = -k * ‖T‖ ^ 2 := by
  set c := wron u u' 0
  have hW : ∀ r, wron u u' r = c := fun r => wron_const V u u' hu hu' r 0
  have hbot : c = -k * ‖T‖ ^ 2 := by
    refine const_eq_limit atBot u u' (fun r => T * ph (-(k * r)))
      (fun r => -(k : ℂ) * I * T * ph (-(k * r))) c _ (‖T‖ * (|k| + 1)) hW ?_ ?_
      (fun r => horizon_current k r T) hH hH'
    · intro r
      rw [norm_mul, norm_ph, mul_one]
      nlinarith [norm_nonneg T, abs_nonneg k]
    · intro r
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I,
        norm_ph, mul_one]
      nlinarith [norm_nonneg T, abs_nonneg k]
  have htop : c = ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) := by
    refine const_eq_limit atTop u u' (fun r => A * ph (-(ω * r)) + B * ph (ω * r))
      (fun r => (ω : ℂ) * I * (-A * ph (-(ω * r)) + B * ph (ω * r))) c _
      ((‖A‖ + ‖B‖) * (|ω| + 1)) hW ?_ ?_ (fun r => infinity_current ω r A B) hI hI'
    · intro r
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, norm_ph, norm_ph]
      nlinarith [norm_nonneg A, norm_nonneg B, abs_nonneg ω]
    · intro r
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
      have : ‖-A * ph (-(ω * r)) + B * ph (ω * r)‖ ≤ ‖A‖ + ‖B‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, norm_neg, norm_ph, norm_ph]
        simp
      nlinarith [norm_nonneg A, norm_nonneg B, abs_nonneg ω, norm_nonneg (-A * ph (-(ω * r)) + B * ph (ω * r))]
  rw [← htop, hbot]

/-- **Superradiance criterion.** Under the hypotheses of `flux_identity`, with `ω > 0` and a
nonzero transmitted wave, the reflected wave is amplified (`|B| > |A|`) exactly when `k < 0`.
For Kerr, `k = ω - m Ω_H`, so this is `ω < m Ω_H`. -/
theorem amplified_iff (ω k : ℝ) (A B T : ℂ) (hω : 0 < ω) (hT : T ≠ 0)
    (hflux : ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) = -k * ‖T‖ ^ 2) :
    ‖A‖ < ‖B‖ ↔ k < 0 := by
  have hT2 : 0 < ‖T‖ ^ 2 := by positivity
  constructor
  · intro h
    have : 0 < ‖B‖ ^ 2 - ‖A‖ ^ 2 := by nlinarith [norm_nonneg A]
    have : 0 < -k * ‖T‖ ^ 2 := by rw [← hflux]; positivity
    by_contra hk
    push Not at hk
    nlinarith
  · intro hk
    have h1 : 0 < ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) := by rw [hflux]; nlinarith
    have h2 : 0 < ‖B‖ ^ 2 - ‖A‖ ^ 2 := by
      by_contra h
      push Not at h
      nlinarith
    nlinarith [norm_nonneg A, norm_nonneg B]

/-- Kerr form: with `k = ω - m Ω_H` (`Ω_H` the horizon angular velocity, `m` the azimuthal
number), amplification happens exactly in the band `ω < m Ω_H`. -/
theorem kerr_superradiant_iff (ω m ΩH : ℝ) (A B T : ℂ) (hω : 0 < ω) (hT : T ≠ 0)
    (hflux : ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) = -(ω - m * ΩH) * ‖T‖ ^ 2) :
    ‖A‖ < ‖B‖ ↔ ω < m * ΩH := by
  rw [amplified_iff ω (ω - m * ΩH) A B T hω hT hflux]
  constructor <;> intro h <;> linarith

/-- Schwarzschild (`Ω_H = 0`, so `k = ω`): every frequency `ω > 0` is absorbed, `|B| < |A|`. -/
theorem schwarzschild_absorbs (ω : ℝ) (A B T : ℂ) (hω : 0 < ω) (hT : T ≠ 0)
    (hflux : ω * (‖B‖ ^ 2 - ‖A‖ ^ 2) = -ω * ‖T‖ ^ 2) : ‖B‖ < ‖A‖ := by
  have hT2 : 0 < ‖T‖ ^ 2 := by positivity
  have : ‖B‖ ^ 2 < ‖A‖ ^ 2 := by nlinarith
  nlinarith [norm_nonneg A, norm_nonneg B]

end SuperradianceFlux

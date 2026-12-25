/-
# PHYS-0009: the CMB barrier holds for every Kerr-Newman black hole, except in superradiant modes

Geometric units (G = c = 1) for the black hole, SI for the crossover mass.

Proved (no `sorry`, standard axioms only):
- `kappa_le`, `kappa_eq_iff`: for every sub-extremal Kerr-Newman hole (M > 0, a² + Q² ≤ M²) the
  surface gravity κ = (r₊ - r₋) / (2 (r₊² + a²)) satisfies κ ≤ 1/(4M), with equality exactly when
  a = 0 and Q = 0. So spin and charge only cool a hole: T_H(M, a, Q) ≤ T_Schwarzschild(M).
- `kappa_extremal`: κ = 0 at extremality (a² + Q² = M²).
- `crossover_mass_bounds`: in SI units, the mass where T_Schwarzschild = T_CMB,
  M* = ħ c³ / (8 π G k_B T_CMB), lies in (4.49e22 kg, 4.52e22 kg) for every G in
  [6.6740e-11, 6.6746e-11] and every T_CMB in [2.7249, 2.7261] K (h, c, k_B exact SI values).
- `hawking_below_cmb`: for M > M*, every Kerr-Newman hole of mass M is colder than the CMB.
- `net_absorbs`: mode by mode, with greybody factor Γ = (ω̃/ω) τ (τ > 0; the sign of Γ is the
  superradiance flux identity, PR #2487) and ω̃ = ω - mΩ_H - qΦ_H, the net number flux
  Γ (n(ω̃/T_H) - n(ω/T_CMB)) is negative whenever ω̃/T_H > ω/T_CMB; in particular
  (`net_absorbs_noncorotating`) for every mode with mΩ_H + qΦ_H ≤ 0 once T_H < T_CMB.
- `net_emits_superradiant`: every superradiant mode (ω̃ < 0) has positive net flux at EVERY
  bath temperature: the temperature barrier never blocks it.

So for M > M* a detection protocol cannot use thermal Hawking emission in any non-superradiant
mode of any Kerr-Newman hole; only the superradiant window ω < mΩ_H + qΦ_H escapes the CMB barrier.
This extends the Schwarzschild-only dead end ihatesas-astrophysical-hawking-radiation-swamped-by-cmb.

Credits: Hawking (1975, doi:10.1007/BF02345020); Kerr-Newman surface gravity and the
Unruh-Starobinsky spontaneous superradiant emission as in Page (1976, doi:10.1103/PhysRevD.14.3260);
T_CMB = 2.7255(6) K from Fixsen (2009, doi:10.1088/0004-637X/707/2/916);
Physics in Lean by Richardson Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

namespace CMBBarrierKN

open Real

/-- `√(M² - a² - Q²)`, half the horizon separation `r₊ - r₋`. -/
noncomputable def disc (M a Q : ℝ) : ℝ := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

/-- Outer horizon `r₊`. -/
noncomputable def rp (M a Q : ℝ) : ℝ := M + disc M a Q

/-- Inner horizon `r₋`. -/
noncomputable def rm (M a Q : ℝ) : ℝ := M - disc M a Q

/-- Kerr-Newman surface gravity `κ = (r₊ - r₋) / (2 (r₊² + a²))`. -/
noncomputable def kappa (M a Q : ℝ) : ℝ := (rp M a Q - rm M a Q) / (2 * (rp M a Q ^ 2 + a ^ 2))

theorem kappa_eq (M a Q : ℝ) :
    kappa M a Q = disc M a Q / ((M + disc M a Q) ^ 2 + a ^ 2) := by
  unfold kappa rp rm
  by_cases h : (M + disc M a Q) ^ 2 + a ^ 2 = 0
  · rw [h]; simp
  · field_simp; ring

theorem disc_sq {M a Q : ℝ} (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    disc M a Q ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := by
  unfold disc; rw [sq_sqrt (by linarith)]

/-- Spin and charge only cool a black hole: `κ ≤ 1/(4M)`. -/
theorem kappa_le {M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    kappa M a Q ≤ 1 / (4 * M) := by
  rw [kappa_eq]
  have hs0 : 0 ≤ disc M a Q := Real.sqrt_nonneg _
  have hpos : 0 < (M + disc M a Q) ^ 2 + a ^ 2 := by positivity
  rw [div_le_div_iff₀ hpos (by positivity)]
  nlinarith [sq_nonneg (M - disc M a Q), sq_nonneg a]

/-- Equality `κ = 1/(4M)` holds exactly for Schwarzschild (`a = 0`, `Q = 0`). -/
theorem kappa_eq_iff {M a Q : ℝ} (hM : 0 < M) (h : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    kappa M a Q = 1 / (4 * M) ↔ a = 0 ∧ Q = 0 := by
  have hs0 : 0 ≤ disc M a Q := Real.sqrt_nonneg _
  have hs2 := disc_sq h
  constructor
  · intro heq
    rw [kappa_eq] at heq
    have hpos : 0 < (M + disc M a Q) ^ 2 + a ^ 2 := by positivity
    rw [div_eq_div_iff hpos.ne' (by positivity)] at heq
    have h0 : (M - disc M a Q) ^ 2 + a ^ 2 = 0 := by nlinarith
    have ha : a = 0 := by nlinarith [sq_nonneg (M - disc M a Q), sq_nonneg a]
    have hsM : disc M a Q = M := by
      have : (M - disc M a Q) ^ 2 = 0 := by nlinarith [sq_nonneg (M - disc M a Q), sq_nonneg a]
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
      linarith
    refine ⟨ha, ?_⟩
    have : Q ^ 2 = 0 := by rw [hsM, ha] at hs2; linarith
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp this
  · rintro ⟨rfl, rfl⟩
    rw [kappa_eq]
    have : disc M 0 0 = M := by
      unfold disc; simp; exact sqrt_sq hM.le
    rw [this]; field_simp; ring

/-- Extremal holes have zero surface gravity (zero Hawking temperature). -/
theorem kappa_extremal {M a Q : ℝ} (h : a ^ 2 + Q ^ 2 = M ^ 2) : kappa M a Q = 0 := by
  rw [kappa_eq]
  have : disc M a Q = 0 := by
    unfold disc; rw [show M ^ 2 - a ^ 2 - Q ^ 2 = 0 by linarith]; simp
  rw [this]; simp

theorem kappa_nonneg (M a Q : ℝ) : 0 ≤ kappa M a Q := by
  rw [kappa_eq]; exact div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-! ## SI crossover mass -/

/-- Planck constant (exact SI). -/
noncomputable def hP : ℝ := 6.62607015e-34
/-- Speed of light (exact SI). -/
noncomputable def cL : ℝ := 299792458
/-- Boltzmann constant (exact SI). -/
noncomputable def kB : ℝ := 1.380649e-23

/-- Schwarzschild Hawking temperature in SI, `ħ c³ / (8 π G M k_B)` with `ħ = h / (2π)`. -/
noncomputable def TS (G M : ℝ) : ℝ := (hP / (2 * π)) * cL ^ 3 / (8 * π * G * M * kB)

/-- Kerr-Newman Hawking temperature in SI, for mass `M` (kg) and dimensionless spin and charge
`χ = a/M`, `q = Q/M` (geometric): `T = T_S(M) · 4κ̂` with `κ̂ = κ(1, χ, q) ≤ 1/4`. -/
noncomputable def TKN (G M χ q : ℝ) : ℝ := TS G M * (4 * kappa 1 χ q)

/-- Crossover mass where `T_S = T_CMB`. -/
noncomputable def Mstar (G T : ℝ) : ℝ := (hP / (2 * π)) * cL ^ 3 / (8 * π * G * kB * T)

theorem crossover_mass_bounds {G T : ℝ} (hG1 : 6.6740e-11 ≤ G) (hG2 : G ≤ 6.6746e-11)
    (hT1 : 2.7249 ≤ T) (hT2 : T ≤ 2.7261) :
    4.49e22 < Mstar G T ∧ Mstar G T < 4.52e22 := by
  have hp1 := Real.pi_gt_d6
  have hp2 := Real.pi_lt_d6
  have hpi : 0 < π := Real.pi_pos
  have hG : 0 < G := by linarith
  have hT : 0 < T := by linarith
  have e : Mstar G T = hP * cL ^ 3 / (16 * π ^ 2 * G * kB * T) := by
    unfold Mstar; field_simp; ring
  rw [e]
  unfold hP cL kB
  have hden : 0 < 16 * π ^ 2 * G * 1.380649e-23 * T := by positivity
  constructor
  · rw [lt_div_iff₀ hden]
    have h1 : π ^ 2 < 3.141593 ^ 2 := by nlinarith
    have h2 : G * T ≤ 6.6746e-11 * 2.7261 := by nlinarith
    have h3 : π ^ 2 * (G * T) < 3.141593 ^ 2 * (6.6746e-11 * 2.7261) := by
      calc π ^ 2 * (G * T) ≤ π ^ 2 * (6.6746e-11 * 2.7261) := by
            apply mul_le_mul_of_nonneg_left h2; positivity
        _ < 3.141593 ^ 2 * (6.6746e-11 * 2.7261) := by
            apply mul_lt_mul_of_pos_right h1; norm_num
    nlinarith
  · rw [div_lt_iff₀ hden]
    have h1 : 3.141592 ^ 2 < π ^ 2 := by nlinarith
    have h2 : 6.6740e-11 * 2.7249 ≤ G * T := by nlinarith
    have h3 : 3.141592 ^ 2 * (6.6740e-11 * 2.7249) < π ^ 2 * (G * T) := by
      calc 3.141592 ^ 2 * (6.6740e-11 * 2.7249) < π ^ 2 * (6.6740e-11 * 2.7249) := by
            apply mul_lt_mul_of_pos_right h1; norm_num
        _ ≤ π ^ 2 * (G * T) := by
            apply mul_le_mul_of_nonneg_left h2; positivity
    nlinarith

/-- Above the crossover mass, every Kerr-Newman hole is colder than the CMB. -/
theorem hawking_below_cmb {G T M χ q : ℝ} (hG : 0 < G) (hT : 0 < T) (hM : Mstar G T < M)
    (hχq : χ ^ 2 + q ^ 2 ≤ 1) : TKN G M χ q < T := by
  have hpi : 0 < π := Real.pi_pos
  have hMs : 0 < Mstar G T := by unfold Mstar hP cL kB; positivity
  have hM0 : 0 < M := hMs.trans hM
  have hk : 4 * kappa 1 χ q ≤ 1 := by
    have := kappa_le (M := 1) (a := χ) (Q := q) one_pos (by simpa using hχq)
    linarith
  have hk0 : 0 ≤ 4 * kappa 1 χ q := by linarith [kappa_nonneg 1 χ q]
  have hTS : TS G M < T := by
    have e : TS G M = Mstar G T * T / M := by
      unfold TS Mstar; field_simp
    rw [e, div_lt_iff₀ hM0]
    exact mul_lt_mul_of_pos_right hM hT |>.trans_eq (mul_comm _ _)
  have hTS0 : 0 ≤ TS G M := by unfold TS hP cL kB; positivity
  unfold TKN
  calc TS G M * (4 * kappa 1 χ q) ≤ TS G M * 1 := mul_le_mul_of_nonneg_left hk hTS0
    _ < T := by simpa using hTS

/-! ## Mode-by-mode net flux in a thermal bath -/

/-- Bose-Einstein occupation `n(x) = 1/(e^x - 1)`. -/
noncomputable def occ (x : ℝ) : ℝ := 1 / (Real.exp x - 1)

theorem occ_pos {x : ℝ} (hx : 0 < x) : 0 < occ x := by
  unfold occ; have := Real.add_one_lt_exp hx.ne'; apply div_pos one_pos; linarith

theorem occ_strictAnti {x y : ℝ} (hx : 0 < x) (hxy : x < y) : occ y < occ x := by
  unfold occ
  have h1 : 0 < Real.exp x - 1 := by have := Real.add_one_lt_exp hx.ne'; linarith
  apply one_div_lt_one_div_of_lt h1
  linarith [Real.exp_lt_exp.mpr hxy]

theorem occ_neg {x : ℝ} (hx : x < 0) : occ x < 0 := by
  unfold occ
  have : Real.exp x < 1 := by simpa using Real.exp_lt_exp.mpr hx
  exact div_neg_of_pos_of_neg one_pos (by linarith)

/-- Net number flux of one mode: greybody factor `Γ = (ω̃/ω) τ` (positive transmission `τ`,
sign from the superradiance flux identity) times horizon occupation minus bath occupation.
`ω̃ = ω - mΩ_H - qΦ_H` is the frequency seen at the horizon. -/
noncomputable def netFlux (ω ωt τ TH TC : ℝ) : ℝ := (ωt / ω) * τ * (occ (ωt / TH) - occ (ω / TC))

/-- If the horizon-frame Boltzmann exponent exceeds the bath's, the mode is net-absorbing. -/
theorem net_absorbs {ω ωt τ TH TC : ℝ} (hω : 0 < ω) (hωt : 0 < ωt) (hτ : 0 < τ) (hTC : 0 < TC)
    (hx : ω / TC < ωt / TH) : netFlux ω ωt τ TH TC < 0 := by
  unfold netFlux
  have h1 : occ (ωt / TH) < occ (ω / TC) := occ_strictAnti (div_pos hω hTC) hx
  apply mul_neg_of_pos_of_neg (mul_pos (div_pos hωt hω) hτ)
  linarith

/-- Every mode with `mΩ_H + qΦ_H ≤ 0` (every mode of a non-rotating hole, for neutral fields)
is net-absorbing once the hole is colder than the bath. -/
theorem net_absorbs_noncorotating {ω mΩqΦ τ TH TC : ℝ} (hω : 0 < ω) (hc : mΩqΦ ≤ 0) (hτ : 0 < τ)
    (hTH : 0 < TH) (hcold : TH < TC) : netFlux ω (ω - mΩqΦ) τ TH TC < 0 := by
  have hTC : 0 < TC := hTH.trans hcold
  apply net_absorbs hω (by linarith) hτ hTC
  calc ω / TC < ω / TH := div_lt_div_of_pos_left hω hTH hcold
    _ ≤ (ω - mΩqΦ) / TH := div_le_div_of_nonneg_right (by linarith) hTH.le

/-- Every superradiant mode (`ω̃ < 0`) is net-emitting at EVERY bath temperature. -/
theorem net_emits_superradiant {ω ωt τ TH TC : ℝ} (hω : 0 < ω) (hωt : ωt < 0) (hτ : 0 < τ)
    (hTH : 0 < TH) (hTC : 0 < TC) : 0 < netFlux ω ωt τ TH TC := by
  unfold netFlux
  have h1 : occ (ωt / TH) < 0 := occ_neg (div_neg_of_neg_of_pos hωt hTH)
  have h2 : 0 < occ (ω / TC) := occ_pos (div_pos hω hTC)
  apply mul_pos_of_neg_of_neg
  · exact mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hωt hω) hτ
  · linarith

end CMBBarrierKN

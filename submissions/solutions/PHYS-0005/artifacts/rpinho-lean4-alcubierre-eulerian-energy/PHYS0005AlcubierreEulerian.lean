/-
# PHYS-0005: the Eulerian energy density of the whole Alcubierre class, kernel-checked

Metric (G = c = 1, signature (-, +, +, +), coordinates (t, x, y, z) = indices 0..3):

  ds² = -dt² + (dx - F dt)² + dy² + dz²,

for ANY `C²` function `F(t, x, y, z)`. Alcubierre's bubble is `F = v_s(t) f(r_s(t, x, y, z))`;
nothing here assumes constant speed, subluminal speed, spherical shape or time independence.

Proved (no `sorry`, standard axioms only):
- `koszul_eq`: the Levi-Civita (Koszul) symbols computed from `fderiv` of the metric equal an
  explicit table; `koszul_torsionFree`, `koszul_metricCompatible` confirm they are Levi-Civita.
- `alcubierre_eulerian_einstein`: with the curvature pipeline of lean-geometry-pde
  (`riemannComponents`, `ricciComponents`, `scalarCurvature`, `einsteinComponents`, copied below
  verbatim because CI only allows Mathlib imports), the Einstein tensor contracted twice with the
  Eulerian unit normal `n = (1, F, 0, 0)` is `G(n, n) = -((∂_y F)² + (∂_z F)²) / 4`.
  The mixed partial `∂_t ∂_x F` cancels only after Schwarz symmetry (`isSymmSndFDerivAt`).
- `eulerianNormal_lower`, `eulerianNormal_unit`: `n_a = -δ_a^0` and `g(n, n) = -1`.
- `eulerianEnergyDensity_eq`: with `G = 8π T`, `ρ = T(n, n) = -((∂_y F)² + (∂_z F)²) / (32π)`;
  `eulerianEnergyDensity_nonpos`: `ρ ≤ 0` everywhere; `eulerianEnergyDensity_neg_iff`:
  `ρ < 0` exactly where the transverse gradient is nonzero (the weak energy condition fails there).
- `wec_forces_transverse_constancy`: if `ρ ≥ 0` everywhere, `F` does not depend on `y, z`.
- `wec_localized_bubble_is_flat`: if moreover `F` vanishes somewhere on every `y`-line (any bubble of
  bounded transverse extent), then `F ≡ 0`: Minkowski space. So no member of the class, at any
  speed or speed profile, is a localized warp bubble with nonnegative Eulerian energy density.

Not claimed: anything about other observers' energy conditions beyond this one timelike family,
quantum energy inequalities, or warp metrics outside this class (e.g. Natário, Lentz,
Bobrick-Martire, Fell-Heisenberg shells).

Credits: curvature definitions from lean-geometry-pde by Richardson Dackam, part of the
Physics in Lean program (https://github.com/richardsondx/lean-geometry-pde). Metric:
M. Alcubierre, Class. Quantum Grav. 11 (1994) L73, https://doi.org/10.1088/0264-9381/11/5/001.
The density formula for time-independent `f` was derived in SymPy in the merged PHYS-0005 solution
`ihatesas-warp-metric-exact-energy-conditions`; this file kernel-checks it and extends it.

Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

open Finset
open scoped BigOperators

namespace AlcubierreEulerian

/-- Points of the chart `(t, x, y, z) = indices 0, 1, 2, 3`. -/
abbrev Pt := Fin 4 → ℝ

/-- Christoffel symbols on `R^n`: `Γ i k j = Γ^i_{kj}` (lean-geometry-pde convention). -/
abbrev ChristoffelSymbols (n : ℕ) := Fin n → Fin n → Fin n → ℝ

/-- Riemann components, verbatim from lean-geometry-pde `PseudoRiemannian.LeviCivita`:
`R^i_jkl = ∂_k Γ^i_lj - ∂_l Γ^i_kj + Σ_m (Γ^i_km Γ^m_lj - Γ^i_lm Γ^m_kj)`. -/
noncomputable def riemannComponents (n : ℕ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ)
    (i j k l : Fin n) : ℝ :=
  fderiv ℝ (fun y => Γ y i l j) x (Pi.single k 1)
    - fderiv ℝ (fun y => Γ y i k j) x (Pi.single l 1)
    + ∑ m, (Γ x i k m * Γ x m l j - Γ x i l m * Γ x m k j)

/-- Ricci components `Ric_jl = Σ_i R^i_jil` (lean-geometry-pde). -/
noncomputable def ricciComponents (n : ℕ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n) (x : Fin n → ℝ)
    (j l : Fin n) : ℝ :=
  ∑ i, riemannComponents n Γ x i j i l

/-- Scalar curvature `R = Σ g^{jl} Ric_jl` (lean-geometry-pde). -/
noncomputable def scalarCurvature (n : ℕ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n)
    (ginv : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ j, ∑ l, ginv j l * ricciComponents n Γ x j l

/-- Einstein components `G_jl = Ric_jl - (1/2) R g_jl` (lean-geometry-pde `PseudoRiemannian.Einstein`). -/
noncomputable def einsteinComponents (n : ℕ)
    (Γ : (Fin n → ℝ) → ChristoffelSymbols n)
    (g : (Fin n → ℝ) → Fin n → Fin n → ℝ)
    (ginv : Fin n → Fin n → ℝ) (x : Fin n → ℝ)
    (j l : Fin n) : ℝ :=
  ricciComponents n Γ x j l
    - (1 / 2) * scalarCurvature n Γ ginv x * g x j l

/-- Coordinate partial derivative `∂_k u (y)`, the same `fderiv … (Pi.single k 1)` used above. -/
noncomputable def pd (u : Pt → ℝ) (k : Fin 4) (y : Pt) : ℝ :=
  fderiv ℝ u y (Pi.single k 1)

/-- Alcubierre-class metric `ds² = -dt² + (dx - F dt)² + dy² + dz²`, lower components.
`F = v_s(t) f(r_s)` is Alcubierre's choice; here `F` is any function of `(t, x, y, z)`. -/
def alcMetric (F : Pt → ℝ) (y : Pt) : Fin 4 → Fin 4 → ℝ :=
  ![![-1 + F y ^ 2, -F y, 0, 0],
    ![-F y, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Inverse metric components. -/
def alcInv (F : Pt → ℝ) (y : Pt) : Fin 4 → Fin 4 → ℝ :=
  ![![-1, -F y, 0, 0],
    ![-F y, 1 - F y ^ 2, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

/-- Levi-Civita symbols from the metric by the Koszul formula
`Γ^i_kj = (1/2) Σ_l g^{il} (∂_k g_lj + ∂_j g_lk - ∂_l g_kj)`. -/
noncomputable def koszulGamma (g ginv : Pt → Fin 4 → Fin 4 → ℝ) : Pt → ChristoffelSymbols 4 :=
  fun y i k j => (1 / 2 : ℝ) * ∑ l, ginv y i l *
    (pd (fun z => g z l j) k y + pd (fun z => g z l k) j y - pd (fun z => g z k j) l y)

/-- Unit normal of the slices `t = const` (the Eulerian observer): `n^a = (1, F, 0, 0)`. -/
def eulerianNormal (F : Pt → ℝ) (y : Pt) : Fin 4 → ℝ := ![1, F y, 0, 0]

/-- Explicit Christoffel table in terms of `f = F(y)` and `D a = ∂_a F (y)`. -/
noncomputable def gammaExp (f : ℝ) (D : Fin 4 → ℝ) : ChristoffelSymbols 4 :=
  ![![![(D 1*f^2), (-D 1*f), (-D 2*f/2), (-D 3*f/2)],
    ![(-D 1*f), (D 1), (D 2/2), (D 3/2)],
    ![(-D 2*f/2), (D 2/2), 0, 0],
    ![(-D 3*f/2), (D 3/2), 0, 0]],
  ![![(-D 0 + D 1*f^3 - D 1*f), (-D 1*f^2), (-D 2*f^2/2 - D 2/2), (-D 3*f^2/2 - D 3/2)],
    ![(-D 1*f^2), (D 1*f), (D 2*f/2), (D 3*f/2)],
    ![(-D 2*f^2/2 - D 2/2), (D 2*f/2), 0, 0],
    ![(-D 3*f^2/2 - D 3/2), (D 3*f/2), 0, 0]],
  ![![(-D 2*f), (D 2/2), 0, 0],
    ![(D 2/2), 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]],
  ![![(-D 3*f), (D 3/2), 0, 0],
    ![(D 3/2), 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]]]

/-! ### Calculus of `pd` -/

section calculus

variable {u v : Pt → ℝ} {k : Fin 4} {y : Pt}

theorem pd_add (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    pd (fun z => u z + v z) k y = pd u k y + pd v k y := by
  simp [pd, fderiv_fun_add hu hv]

theorem pd_sub (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    pd (fun z => u z - v z) k y = pd u k y - pd v k y := by
  simp [pd, fderiv_fun_sub hu hv]

theorem pd_mul (hu : DifferentiableAt ℝ u y) (hv : DifferentiableAt ℝ v y) :
    pd (fun z => u z * v z) k y = u y * pd v k y + v y * pd u k y := by
  simp [pd, fderiv_fun_mul hu hv]

theorem pd_neg : pd (fun z => -u z) k y = -pd u k y := by
  simp [pd, fderiv_fun_neg]

theorem pd_div_const (hu : DifferentiableAt ℝ u y) (c : ℝ) :
    pd (fun z => u z / c) k y = pd u k y / c := by
  simp_rw [div_eq_mul_inv]
  simp [pd, fderiv_mul_const hu]
  ring

theorem pd_pow (hu : DifferentiableAt ℝ u y) (n : ℕ) :
    pd (fun z => u z ^ n) k y = n * u y ^ (n - 1) * pd u k y := by
  simp [pd, fderiv_fun_pow n hu]

theorem pd_const (c : ℝ) : pd (fun _ => c) k y = 0 := by
  simp [pd]

end calculus

/-! ### The metric and its Levi-Civita symbols -/

/-- Partial derivatives of the metric components. -/
def dMetric (f : ℝ) (D : Fin 4 → ℝ) (k : Fin 4) : Fin 4 → Fin 4 → ℝ :=
  ![![2 * f * D k, -D k, 0, 0],
    ![-D k, 0, 0, 0],
    ![0, 0, 0, 0],
    ![0, 0, 0, 0]]

theorem metric_pd {F : Pt → ℝ} (hF : Differentiable ℝ F) (l j k : Fin 4) (y : Pt) :
    pd (fun z => alcMetric F z l j) k y = dMetric (F y) (fun a => pd F a y) k l j := by
  have h1 : ∀ z, DifferentiableAt ℝ F z := hF
  fin_cases l <;> fin_cases j <;>
    simp [alcMetric, dMetric, pd_add, pd_neg, pd_pow, pd_const, h1, ]

theorem koszul_eq {F : Pt → ℝ} (hF : Differentiable ℝ F) (y : Pt) :
    koszulGamma (alcMetric F) (alcInv F) y = gammaExp (F y) (fun a => pd F a y) := by
  funext i k j
  simp only [koszulGamma, metric_pd hF]
  fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [Fin.sum_univ_four, alcInv, dMetric, gammaExp] <;> ring

theorem fderiv_single_eq_pd (u : Pt → ℝ) (k : Fin 4) (y : Pt) :
    fderiv ℝ u y (Pi.single k 1) = pd u k y := rfl

/-- Core computation, for any symbol field equal to the explicit table built from a
differentiable `F` with differentiable first partials `D a` and symmetric second partials. -/
theorem einstein_nn_core (F : Pt → ℝ) (D : Fin 4 → Pt → ℝ) (D2 : Fin 4 → Fin 4 → Pt → ℝ)
    (hF : Differentiable ℝ F) (hD : ∀ a, Differentiable ℝ (D a))
    (hFD : ∀ a y, pd F a y = D a y) (hD2 : ∀ a m y, pd (D a) m y = D2 a m y)
    (hsym : ∀ a m y, D2 a m y = D2 m a y)
    (Γ : Pt → ChristoffelSymbols 4) (hΓ : Γ = fun y => gammaExp (F y) (fun a => D a y))
    (y : Pt) :
    ∑ a, ∑ b, eulerianNormal F y a * eulerianNormal F y b *
        einsteinComponents 4 Γ (alcMetric F) (alcInv F y) y a b
      = -(D 2 y ^ 2 + D 3 y ^ 2) / 4 := by
  have hF' : ∀ z, DifferentiableAt ℝ F z := hF
  have hD' : ∀ a z, DifferentiableAt ℝ (D a) z := fun a => hD a
  subst hΓ
  simp only [einsteinComponents, scalarCurvature, ricciComponents, riemannComponents,
    fderiv_single_eq_pd, Fin.sum_univ_four]
  simp (disch := fun_prop) [gammaExp, alcMetric, alcInv, eulerianNormal, pd_add, pd_sub,
    pd_mul, pd_neg, pd_div_const, pd_pow, pd_const, hFD, hD2]
  simp only [hsym 1 0 y]
  ring

/-! ### Main theorem for any `C²` shift function -/

/-- **Eulerian Einstein component of the Alcubierre class.** For every `C²` function
`F(t, x, y, z)` (any shape, any speed profile, subluminal or superluminal, accelerating or not),
the Einstein tensor of `ds² = -dt² + (dx - F dt)² + dy² + dz²`, computed from the Levi-Civita
symbols of the metric, contracted twice with the Eulerian normal `n = (1, F, 0, 0)`, is
`G(n, n) = -((∂_y F)² + (∂_z F)²) / 4`. -/
theorem alcubierre_eulerian_einstein (F : Pt → ℝ) (hF : ContDiff ℝ 2 F) (y : Pt) :
    ∑ a, ∑ b, eulerianNormal F y a * eulerianNormal F y b *
        einsteinComponents 4 (koszulGamma (alcMetric F) (alcInv F)) (alcMetric F) (alcInv F y) y a b
      = -(pd F 2 y ^ 2 + pd F 3 y ^ 2) / 4 := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have h1d : Differentiable ℝ (fderiv ℝ F) := h1.differentiable (by norm_num)
  have hD : ∀ a, Differentiable ℝ (fun z => pd F a z) := fun a =>
    h1d.clm_apply (differentiable_const _)
  have hD2 : ∀ a m z, pd (fun z => pd F a z) m z =
      fderiv ℝ (fderiv ℝ F) z (Pi.single m 1) (Pi.single a 1) := by
    intro a m z
    simp [pd, fderiv_clm_apply (h1d z) (differentiableAt_const (Pi.single a (1 : ℝ)))]
  have hsym : ∀ a m z, fderiv ℝ (fderiv ℝ F) z (Pi.single m 1) (Pi.single a 1) =
      fderiv ℝ (fderiv ℝ F) z (Pi.single a 1) (Pi.single m 1) := by
    intro a m z
    exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  exact einstein_nn_core F (fun a z => pd F a z)
    (fun a m z => fderiv ℝ (fderiv ℝ F) z (Pi.single m 1) (Pi.single a 1))
    hFd hD (fun _ _ => rfl) hD2 hsym _ (funext fun z => koszul_eq hFd z) y

/-! ### Sanity checks: inverse metric, unit Eulerian normal, Levi-Civita symbols -/

theorem alcInv_is_inverse (F : Pt → ℝ) (y : Pt) (i j : Fin 4) :
    ∑ l, alcMetric F y i l * alcInv F y l j = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_four, alcMetric, alcInv] <;> ring

/-- `n` is the unit future normal of the slices: `n_a = g_ab n^b = -δ_a^0` (so `n` is orthogonal
to every spatial coordinate direction) and `g(n, n) = -1`. -/
theorem eulerianNormal_lower (F : Pt → ℝ) (y : Pt) (a : Fin 4) :
    ∑ b, alcMetric F y a b * eulerianNormal F y b = if a = 0 then -1 else 0 := by
  fin_cases a <;> simp [Fin.sum_univ_four, alcMetric, eulerianNormal]
  ring

theorem eulerianNormal_unit (F : Pt → ℝ) (y : Pt) :
    ∑ a, ∑ b, alcMetric F y a b * eulerianNormal F y a * eulerianNormal F y b = -1 := by
  simp [Fin.sum_univ_four, alcMetric, eulerianNormal]; ring

/-- The Koszul symbols are torsion-free. -/
theorem koszul_torsionFree (F : Pt → ℝ) (hF : Differentiable ℝ F) (y : Pt) (i k j : Fin 4) :
    koszulGamma (alcMetric F) (alcInv F) y i k j = koszulGamma (alcMetric F) (alcInv F) y i j k := by
  rw [koszul_eq hF]
  fin_cases i <;> fin_cases k <;> fin_cases j <;> simp [gammaExp]

/-- The Koszul symbols are metric-compatible (lean-geometry-pde `IsMetricCompatible`):
`∂_k g_ij = Σ_l (Γ^l_ki g_lj + Γ^l_kj g_il)`. With torsion-freeness, they are the
Levi-Civita symbols of `alcMetric F`. -/
theorem koszul_metricCompatible (F : Pt → ℝ) (hF : Differentiable ℝ F) (y : Pt) (i j k : Fin 4) :
    fderiv ℝ (fun z => alcMetric F z i j) y (Pi.single k 1) =
      ∑ l, (koszulGamma (alcMetric F) (alcInv F) y l k i * alcMetric F y l j +
        koszulGamma (alcMetric F) (alcInv F) y l k j * alcMetric F y i l) := by
  rw [fderiv_single_eq_pd, metric_pd hF, koszul_eq hF]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [Fin.sum_univ_four, dMetric, gammaExp, alcMetric] <;> ring

/-! ### Energy conditions -/

/-- Energy density measured by the Eulerian observer, `ρ = T(n, n)` with `G = 8π T`. -/
noncomputable def eulerianEnergyDensity (F : Pt → ℝ) (y : Pt) : ℝ :=
  (1 / (8 * Real.pi)) * ∑ a, ∑ b, eulerianNormal F y a * eulerianNormal F y b *
    einsteinComponents 4 (koszulGamma (alcMetric F) (alcInv F)) (alcMetric F) (alcInv F y) y a b

attribute [irreducible] eulerianEnergyDensity

theorem eulerianEnergyDensity_eq (F : Pt → ℝ) (hF : ContDiff ℝ 2 F) (y : Pt) :
    eulerianEnergyDensity F y = -(pd F 2 y ^ 2 + pd F 3 y ^ 2) / (32 * Real.pi) := by
  rw [eulerianEnergyDensity, alcubierre_eulerian_einstein F hF y]
  field_simp
  ring

theorem eulerianEnergyDensity_nonpos (F : Pt → ℝ) (hF : ContDiff ℝ 2 F) (y : Pt) :
    eulerianEnergyDensity F y ≤ 0 := by
  rw [eulerianEnergyDensity_eq F hF y]
  apply div_nonpos_of_nonpos_of_nonneg
  · nlinarith [sq_nonneg (pd F 2 y), sq_nonneg (pd F 3 y)]
  · positivity

theorem eulerianEnergyDensity_neg_iff (F : Pt → ℝ) (hF : ContDiff ℝ 2 F) (y : Pt) :
    eulerianEnergyDensity F y < 0 ↔ (pd F 2 y ≠ 0 ∨ pd F 3 y ≠ 0) := by
  have hpi : 0 < 32 * Real.pi := by positivity
  rw [eulerianEnergyDensity_eq F hF y, div_lt_iff₀ hpi, zero_mul]
  constructor
  · intro h
    by_contra hc
    simp only [ne_eq, not_or, not_not] at hc
    rw [hc.1, hc.2] at h
    norm_num at h
  · rintro (h | h)
    · have : 0 < pd F 2 y ^ 2 := by positivity
      nlinarith [sq_nonneg (pd F 3 y)]
    · have : 0 < pd F 3 y ^ 2 := by positivity
      nlinarith [sq_nonneg (pd F 2 y)]

/-- A differentiable function with vanishing `c`-th partial derivative is constant along
coordinate lines in direction `c`. -/
theorem const_along_line (F : Pt → ℝ) (hFd : Differentiable ℝ F) (c : Fin 4)
    (hc : ∀ z, pd F c z = 0) (z : Pt) (t : ℝ) : F (z + t • Pi.single c 1) = F z := by
  have hφ : ∀ t : ℝ, HasDerivAt (fun t : ℝ => F (z + t • Pi.single c 1))
      (fderiv ℝ F (z + t • Pi.single c 1) (Pi.single c 1)) t := by
    intro t
    have hl : HasDerivAt (fun t : ℝ => z + t • (Pi.single c 1 : Pt)) (Pi.single c 1) t := by
      simpa using ((hasDerivAt_id t).smul_const (Pi.single c (1 : ℝ) : Pt)).const_add z
    exact (hFd _).hasFDerivAt.comp_hasDerivAt t hl
  have hφd : Differentiable ℝ (fun t : ℝ => F (z + t • Pi.single c 1)) :=
    fun t => (hφ t).differentiableAt
  have hφ0 : ∀ t, deriv (fun t : ℝ => F (z + t • Pi.single c 1)) t = 0 := fun t => by
    rw [(hφ t).deriv]
    exact hc _
  have := is_const_of_deriv_eq_zero hφd hφ0 t 0
  simpa using this

/-- **No-go.** If the Eulerian energy density is nonnegative everywhere (the weak energy
condition for the Eulerian observers), then `F` does not depend on `y` or `z`. -/
theorem wec_forces_transverse_constancy (F : Pt → ℝ) (hF : ContDiff ℝ 2 F)
    (hwec : ∀ y, 0 ≤ eulerianEnergyDensity F y) (y : Pt) (s r : ℝ) :
    F (y + s • Pi.single 2 1 + r • Pi.single 3 1) = F y := by
  have hFd : Differentiable ℝ F := hF.differentiable (by norm_num)
  have h2 : ∀ z, pd F 2 z = 0 := by
    intro z
    rcases eq_or_ne (pd F 2 z) 0 with h | hne
    · exact h
    · exfalso
      have hlt : eulerianEnergyDensity F z < 0 := by
        rw [eulerianEnergyDensity_neg_iff F hF z]
        exact Or.inl hne
      exact absurd (hwec z) (not_le_of_gt hlt)
  have h3 : ∀ z, pd F 3 z = 0 := by
    intro z
    rcases eq_or_ne (pd F 3 z) 0 with h | hne
    · exact h
    · exfalso
      have hlt : eulerianEnergyDensity F z < 0 := by
        rw [eulerianEnergyDensity_neg_iff F hF z]
        exact Or.inr hne
      exact absurd (hwec z) (not_le_of_gt hlt)
  rw [const_along_line F hFd 3 h3, const_along_line F hFd 2 h2]

/-- **No-go for localized bubbles.** If the Eulerian energy density is nonnegative everywhere and
`F` vanishes somewhere on every line in the `y` direction (true for any warp bubble of bounded
transverse extent), then `F ≡ 0`: the metric is flat Minkowski space. -/
theorem wec_localized_bubble_is_flat (F : Pt → ℝ) (hF : ContDiff ℝ 2 F)
    (hwec : ∀ y, 0 ≤ eulerianEnergyDensity F y)
    (hloc : ∀ y : Pt, ∃ s : ℝ, F (y + s • Pi.single 2 1) = 0) (y : Pt) : F y = 0 := by
  obtain ⟨s, hs⟩ := hloc y
  have := wec_forces_transverse_constancy F hF hwec y s 0
  simp only [zero_smul, add_zero] at this
  rw [← this, hs]

end AlcubierreEulerian

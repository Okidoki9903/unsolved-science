/-
# PHYS-10068: global smooth 3D Navier-Stokes solutions from Beltrami (ABC) data, with nonzero convection

For every viscosity ν, amplitudes A, B, C and integer n, with k = 2πn, the unforced 3D periodic
Navier-Stokes equations have the global smooth solution

  u(x, t) = e^{-ν k² t} (A sin k x₂ + C cos k x₁, B sin k x₀ + A cos k x₂, C sin k x₁ + B cos k x₀),
  p(x, t) = -e^{-2 ν k² t} (A C sin k x₂ cos k x₁ + A B sin k x₀ cos k x₂ + B C sin k x₁ cos k x₀).

The initial field is an Arnold-Beltrami-Childress (ABC) flow, an eigenfield of the curl
(curl U = k U), so (U·∇)U = ∇(|U|²/2) and the pressure absorbs the nonlinear term exactly.
Unlike unidirectional shear (the merged MATH-10002 milestone aghilliotti-periodic-shear-regularity,
where (u·∇)u = 0), the convection term here is NOT zero (`convection_nonzero`): this is a
nonlinear, fully three-dimensional global smooth solution, for data of any size.

The solution predicate `PeriodicSolution` and the coordinate derivatives are copied verbatim from
aghilliotti's PeriodicShear.lean (MATH-10002), itself Fefferman's Clay formulation in coordinates,
so the two results are stated against the same definitions.

Main theorems (no `sorry`, standard axioms only):
- `abc_global_smooth`: `PeriodicSolution ν (abcInitial n A B C) (abcVel ν n A B C) (abcPres ν n A B C)`.
- `beltrami_identity`: Σⱼ Uⱼ ∂ⱼ Uᵢ = ∂ᵢ P with P = |U|²/2 - (A² + B² + C²)/2.
- `convection_nonzero`: at x = 0 the convection term of component 0 is e^{-2νk²t} A B k.

Credits: Arnold (1965), Childress (1970), Dombre et al., J. Fluid Mech. 167 (1986) 353,
doi:10.1017/S0022112086002859; exact unsteady Beltrami solutions of Navier-Stokes as in
Ethier & Steinman (1994), doi:10.1002/fld.1650190502; the coordinate Clay formulation and
PeriodicSolution structure from aghilliotti (MATH-10002); Physics in Lean / lean-fluid-dynamics by
Richardson Dackam (MIT). Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

open scoped BigOperators ContDiff
open Set

namespace ABCFlow

noncomputable section

abbrev Axis := Fin 3
abbrev Space := EuclideanSpace ℝ Axis
abbrev Velocity := Space → ℝ → Space
abbrev Pressure := Space → ℝ → ℝ

/-! ## Definitions copied verbatim from aghilliotti's PeriodicShear.lean (MATH-10002) -/

def unit (i : Axis) : Space := EuclideanSpace.single i 1

def timeDomain : Set ℝ := Ici 0

def spacetime : Set (Space × ℝ) := univ ×ˢ timeDomain

def spatialDerivative (i : Axis) (g : Space → ℝ) (x : Space) : ℝ :=
  deriv (fun s : ℝ => g (x + s • unit i)) 0

def laplacian (g : Space → ℝ) (x : Space) : ℝ :=
  ∑ j : Axis, spatialDerivative j (spatialDerivative j g) x

/-- Fefferman's periodic unforced equations, including periodic pressure. -/
structure PeriodicSolution (ν : ℝ) (u₀ : Space → Space) (u : Velocity)
    (p : Pressure) : Prop where
  velocitySmooth : ContDiffOn ℝ ∞ (Function.uncurry u) spacetime
  pressureSmooth : ContDiffOn ℝ ∞ (Function.uncurry p) spacetime
  momentum : ∀ x t, 0 ≤ t → ∀ i,
    derivWithin (fun s => u x s i) timeDomain t +
      (∑ j : Axis, u x t j * spatialDerivative j (fun y => u y t i) x) =
    ν * laplacian (fun y => u y t i) x - spatialDerivative i (fun y => p y t) x
  incompressible : ∀ x t, 0 ≤ t → (∑ i : Axis, spatialDerivative i (fun y => u y t i) x) = 0
  initial : ∀ x, u x 0 = u₀ x
  velocityPeriodic : ∀ x j t, 0 ≤ t → u (x + unit j) t = u x t
  pressurePeriodic : ∀ x j t, 0 ≤ t → p (x + unit j) t = p x t

/-! ## Coordinate calculus along lines -/

theorem unit_apply (j m : Axis) : unit j m = if m = j then 1 else 0 := by
  simp [unit, EuclideanSpace.single, eq_comm]

theorem line_coord (x : Space) (j m : Axis) (s : ℝ) :
    (x + s • unit j) m = x m + if m = j then s else 0 := by
  simp [unit_apply]

/-- A profile `y ↦ f (y m)` differentiates along axis `j` to `[m = j] f'`. -/
theorem profile_line {f f' : ℝ → ℝ} (hf : ∀ z, HasDerivAt f (f' z) z) (x : Space) (j m : Axis) :
    HasDerivAt (fun s : ℝ => f ((x + s • unit j) m)) (if m = j then f' (x m) else 0) 0 := by
  simp only [line_coord]
  by_cases h : m = j
  · subst h
    simp only [↓reduceIte]
    exact HasDerivAt.comp_const_add (x m) 0 (by rw [add_zero]; exact hf _)
  · simp only [h, ↓reduceIte, add_zero]
    exact hasDerivAt_const _ _

theorem sin_hd (k z : ℝ) : HasDerivAt (fun z => Real.sin (k * z)) (k * Real.cos (k * z)) z := by
  have h := ((hasDerivAt_id z).const_mul k).sin
  simp only [id, mul_one] at h
  convert h using 1; ring

theorem cos_hd (k z : ℝ) : HasDerivAt (fun z => Real.cos (k * z)) (-(k * Real.sin (k * z))) z := by
  have h := ((hasDerivAt_id z).const_mul k).cos
  simp only [id, mul_one] at h
  convert h using 1; ring

theorem sin_line (k : ℝ) (x : Space) (j m : Axis) :
    HasDerivAt (fun s : ℝ => Real.sin (k * (x + s • unit j) m))
      (if m = j then k * Real.cos (k * x m) else 0) 0 :=
  profile_line (f := fun z => Real.sin (k * z)) (sin_hd k) x j m

theorem cos_line (k : ℝ) (x : Space) (j m : Axis) :
    HasDerivAt (fun s : ℝ => Real.cos (k * (x + s • unit j) m))
      (if m = j then -(k * Real.sin (k * x m)) else 0) 0 :=
  profile_line (f := fun z => Real.cos (k * z)) (cos_hd k) x j m

theorem sd_eq {g : Space → ℝ} {x : Space} {j : Axis} {d : ℝ}
    (h : HasDerivAt (fun s : ℝ => g (x + s • unit j)) d 0) : spatialDerivative j g x = d :=
  h.deriv

theorem sd_const_mul (c : ℝ) (g : Space → ℝ) (j : Axis) :
    spatialDerivative j (fun y => c * g y) = fun x => c * spatialDerivative j g x := by
  funext x
  simp only [spatialDerivative]
  exact congrFun (deriv_const_mul_field' (v := fun s => g (x + s • unit j)) c) 0

/-! ## The ABC field -/

/-- `k = 2πn`. -/
def freq (n : ℤ) : ℝ := n * (2 * Real.pi)

/-- The three components of the ABC field. -/
def U (k A B C : ℝ) (i : Axis) (y : Space) : ℝ :=
  match i with
  | 0 => A * Real.sin (k * y 2) + C * Real.cos (k * y 1)
  | 1 => B * Real.sin (k * y 0) + A * Real.cos (k * y 2)
  | 2 => C * Real.sin (k * y 1) + B * Real.cos (k * y 0)

/-- `P = |U|²/2 - (A² + B² + C²)/2`. -/
def P (k A B C : ℝ) (y : Space) : ℝ :=
  A * C * (Real.sin (k * y 2) * Real.cos (k * y 1)) +
    A * B * (Real.sin (k * y 0) * Real.cos (k * y 2)) +
    B * C * (Real.sin (k * y 1) * Real.cos (k * y 0))

theorem P_half_norm_sq (k A B C : ℝ) (y : Space) :
    P k A B C y = ((U k A B C 0 y) ^ 2 + (U k A B C 1 y) ^ 2 + (U k A B C 2 y) ^ 2) / 2 -
      (A ^ 2 + B ^ 2 + C ^ 2) / 2 := by
  simp only [P, U]
  have h0 := Real.sin_sq_add_cos_sq (k * y 0)
  have h1 := Real.sin_sq_add_cos_sq (k * y 1)
  have h2 := Real.sin_sq_add_cos_sq (k * y 2)
  linear_combination (-(A ^ 2) / 2) * h2 + (-(B ^ 2) / 2) * h0 + (-(C ^ 2) / 2) * h1

/-- First derivatives `∂ⱼ Uᵢ`, written out. -/
def dU (k A B C : ℝ) (i j : Axis) (y : Space) : ℝ :=
  match i with
  | 0 => A * (if (2 : Axis) = j then k * Real.cos (k * y 2) else 0) +
          C * (if (1 : Axis) = j then -(k * Real.sin (k * y 1)) else 0)
  | 1 => B * (if (0 : Axis) = j then k * Real.cos (k * y 0) else 0) +
          A * (if (2 : Axis) = j then -(k * Real.sin (k * y 2)) else 0)
  | 2 => C * (if (1 : Axis) = j then k * Real.cos (k * y 1) else 0) +
          B * (if (0 : Axis) = j then -(k * Real.sin (k * y 0)) else 0)

theorem U_line (k A B C : ℝ) (i j : Axis) (x : Space) :
    HasDerivAt (fun s : ℝ => U k A B C i (x + s • unit j)) (dU k A B C i j x) 0 := by
  fin_cases i
  · exact ((sin_line k x j 2).const_mul A).add ((cos_line k x j 1).const_mul C)
  · exact ((sin_line k x j 0).const_mul B).add ((cos_line k x j 2).const_mul A)
  · exact ((sin_line k x j 1).const_mul C).add ((cos_line k x j 0).const_mul B)

theorem sd_U (k A B C : ℝ) (i j : Axis) :
    spatialDerivative j (U k A B C i) = dU k A B C i j := by
  funext x; exact sd_eq (U_line k A B C i j x)

theorem ite_line {F : ℝ → ℝ} {F' : ℝ} (p : Prop) [Decidable p] (h : HasDerivAt F F' 0) :
    HasDerivAt (fun s => if p then F s else 0) (if p then F' else 0) 0 := by
  split_ifs
  · exact h
  · exact hasDerivAt_const _ _

theorem laplacian_U0 (k A B C : ℝ) (x : Space) :
    laplacian (U k A B C 0) x = -(k ^ 2) * U k A B C 0 x := by
  simp only [laplacian, sd_U]
  have h : ∀ j : Axis, HasDerivAt (fun s : ℝ => dU k A B C 0 j (x + s • unit j))
      (A * (if (2 : Axis) = j then k * (if (2 : Axis) = j then -(k * Real.sin (k * x 2)) else 0)
        else 0) + C * (if (1 : Axis) = j then
          -(k * (if (1 : Axis) = j then k * Real.cos (k * x 1) else 0)) else 0)) 0 :=
    fun j => ((ite_line _ ((cos_line k x j 2).const_mul k)).const_mul A).add
      ((ite_line _ ((sin_line k x j 1).const_mul k).neg).const_mul C)
  rw [Fin.sum_univ_three, sd_eq (h 0), sd_eq (h 1), sd_eq (h 2)]
  simp [U]; ring

theorem laplacian_U1 (k A B C : ℝ) (x : Space) :
    laplacian (U k A B C 1) x = -(k ^ 2) * U k A B C 1 x := by
  simp only [laplacian, sd_U]
  have h : ∀ j : Axis, HasDerivAt (fun s : ℝ => dU k A B C 1 j (x + s • unit j))
      (B * (if (0 : Axis) = j then k * (if (0 : Axis) = j then -(k * Real.sin (k * x 0)) else 0)
        else 0) + A * (if (2 : Axis) = j then
          -(k * (if (2 : Axis) = j then k * Real.cos (k * x 2) else 0)) else 0)) 0 :=
    fun j => ((ite_line _ ((cos_line k x j 0).const_mul k)).const_mul B).add
      ((ite_line _ ((sin_line k x j 2).const_mul k).neg).const_mul A)
  rw [Fin.sum_univ_three, sd_eq (h 0), sd_eq (h 1), sd_eq (h 2)]
  simp [U]; ring

theorem laplacian_U2 (k A B C : ℝ) (x : Space) :
    laplacian (U k A B C 2) x = -(k ^ 2) * U k A B C 2 x := by
  simp only [laplacian, sd_U]
  have h : ∀ j : Axis, HasDerivAt (fun s : ℝ => dU k A B C 2 j (x + s • unit j))
      (C * (if (1 : Axis) = j then k * (if (1 : Axis) = j then -(k * Real.sin (k * x 1)) else 0)
        else 0) + B * (if (0 : Axis) = j then
          -(k * (if (0 : Axis) = j then k * Real.cos (k * x 0) else 0)) else 0)) 0 :=
    fun j => ((ite_line _ ((cos_line k x j 1).const_mul k)).const_mul C).add
      ((ite_line _ ((sin_line k x j 0).const_mul k).neg).const_mul B)
  rw [Fin.sum_univ_three, sd_eq (h 0), sd_eq (h 1), sd_eq (h 2)]
  simp [U]; ring

theorem laplacian_U (k A B C : ℝ) (i : Axis) (x : Space) :
    laplacian (U k A B C i) x = -(k ^ 2) * U k A B C i x := by
  fin_cases i
  · exact laplacian_U0 k A B C x
  · exact laplacian_U1 k A B C x
  · exact laplacian_U2 k A B C x

theorem P_line (k A B C : ℝ) (j : Axis) (x : Space) :
    HasDerivAt (fun s : ℝ => P k A B C (x + s • unit j))
      (A * C * ((if (2 : Axis) = j then k * Real.cos (k * x 2) else 0) * Real.cos (k * x 1) +
          Real.sin (k * x 2) * (if (1 : Axis) = j then -(k * Real.sin (k * x 1)) else 0)) +
        A * B * ((if (0 : Axis) = j then k * Real.cos (k * x 0) else 0) * Real.cos (k * x 2) +
          Real.sin (k * x 0) * (if (2 : Axis) = j then -(k * Real.sin (k * x 2)) else 0)) +
        B * C * ((if (1 : Axis) = j then k * Real.cos (k * x 1) else 0) * Real.cos (k * x 0) +
          Real.sin (k * x 1) * (if (0 : Axis) = j then -(k * Real.sin (k * x 0)) else 0))) 0 := by
  have h := ((((sin_line k x j 2).mul (cos_line k x j 1)).const_mul (A * C)).add
    (((sin_line k x j 0).mul (cos_line k x j 2)).const_mul (A * B))).add
    (((sin_line k x j 1).mul (cos_line k x j 0)).const_mul (B * C))
  unfold P
  convert h using 1
  simp

/-- The Beltrami identity in coordinates: `Σⱼ Uⱼ ∂ⱼ Uᵢ = ∂ᵢ P`. -/
theorem beltrami_identity (k A B C : ℝ) (i : Axis) (x : Space) :
    (∑ j : Axis, U k A B C j x * dU k A B C i j x) =
      spatialDerivative i (P k A B C) x := by
  rw [sd_eq (P_line k A B C i x), Fin.sum_univ_three]
  fin_cases i <;> simp [U, dU] <;> ring

theorem incompressible_U (k A B C : ℝ) (x : Space) :
    (∑ i : Axis, dU k A B C i i x) = 0 := by
  rw [Fin.sum_univ_three]; simp [dU]

/-! ## The solution -/

def g (ν k t : ℝ) : ℝ := Real.exp (-ν * k ^ 2 * t)

theorem g_hd (ν k t : ℝ) : HasDerivAt (g ν k) (-ν * k ^ 2 * g ν k t) t := by
  have h := ((hasDerivAt_id t).const_mul (-ν * k ^ 2)).exp
  simp only [id, mul_one] at h
  unfold g; convert h using 1; ring

def abcVel (ν : ℝ) (n : ℤ) (A B C : ℝ) : Velocity :=
  fun y t => WithLp.toLp 2 (fun i => g ν (freq n) t * U (freq n) A B C i y)

def abcPres (ν : ℝ) (n : ℤ) (A B C : ℝ) : Pressure :=
  fun y t => -(g ν (freq n) t) ^ 2 * P (freq n) A B C y

def abcInitial (n : ℤ) (A B C : ℝ) : Space → Space :=
  fun y => WithLp.toLp 2 (fun i => U (freq n) A B C i y)

theorem vel_apply (ν : ℝ) (n : ℤ) (A B C : ℝ) (y : Space) (t : ℝ) (i : Axis) :
    abcVel ν n A B C y t i = g ν (freq n) t * U (freq n) A B C i y := by
  simp [abcVel]

theorem U_contDiff (k A B C : ℝ) (i : Axis) :
    ContDiff ℝ ∞ (fun r : Space × ℝ => U k A B C i r.1) := by
  have hc : ∀ m : Axis, ContDiff ℝ ∞ (fun r : Space × ℝ => k * r.1 m) := fun m =>
    contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) m).contDiff.comp contDiff_fst)
  fin_cases i
  · exact (contDiff_const.mul (hc 2).sin).add (contDiff_const.mul (hc 1).cos)
  · exact (contDiff_const.mul (hc 0).sin).add (contDiff_const.mul (hc 2).cos)
  · exact (contDiff_const.mul (hc 1).sin).add (contDiff_const.mul (hc 0).cos)

theorem g_contDiff (ν k : ℝ) : ContDiff ℝ ∞ (fun r : Space × ℝ => g ν k r.2) :=
  (contDiff_const.mul contDiff_snd).exp

theorem U_periodic (n : ℤ) (A B C : ℝ) (i j : Axis) (x : Space) :
    U (freq n) A B C i (x + unit j) = U (freq n) A B C i x := by
  have key : ∀ m : Axis, ∃ e : ℤ, freq n * (x + unit j) m = freq n * x m + e * (2 * Real.pi) :=
    fun m => by
      refine ⟨if m = j then n else 0, ?_⟩
      simp only [PiLp.add_apply, unit_apply, freq]
      split_ifs <;> push_cast <;> ring
  have hs : ∀ m, Real.sin (freq n * (x + unit j) m) = Real.sin (freq n * x m) := fun m => by
    obtain ⟨e, he⟩ := key m; rw [he, Real.sin_add_int_mul_two_pi]
  have hc : ∀ m, Real.cos (freq n * (x + unit j) m) = Real.cos (freq n * x m) := fun m => by
    obtain ⟨e, he⟩ := key m; rw [he, Real.cos_add_int_mul_two_pi]
  fin_cases i <;> simp only [U, hs, hc]

theorem P_periodic (n : ℤ) (A B C : ℝ) (j : Axis) (x : Space) :
    P (freq n) A B C (x + unit j) = P (freq n) A B C x := by
  rw [P_half_norm_sq, P_half_norm_sq, U_periodic, U_periodic, U_periodic]

/-- Global smooth periodic solution of unforced 3D Navier-Stokes from ABC data, any size. -/
theorem abc_global_smooth (ν : ℝ) (n : ℤ) (A B C : ℝ) :
    PeriodicSolution ν (abcInitial n A B C) (abcVel ν n A B C) (abcPres ν n A B C) := by
  constructor
  · apply ContDiff.contDiffOn
    rw [contDiff_piLp]
    intro i
    have e : (fun r : Space × ℝ => (Function.uncurry (abcVel ν n A B C) r).ofLp i) =
        fun r => g ν (freq n) r.2 * U (freq n) A B C i r.1 := by
      funext r; simp [abcVel, Function.uncurry]
    rw [e]
    exact (g_contDiff ν (freq n)).mul (U_contDiff (freq n) A B C i)
  · apply ContDiff.contDiffOn
    have hP : ContDiff ℝ ∞ (fun r : Space × ℝ => P (freq n) A B C r.1) := by
      have e : (fun r : Space × ℝ => P (freq n) A B C r.1) = fun r =>
          ((U (freq n) A B C 0 r.1) ^ 2 + (U (freq n) A B C 1 r.1) ^ 2 +
            (U (freq n) A B C 2 r.1) ^ 2) / 2 - (A ^ 2 + B ^ 2 + C ^ 2) / 2 := by
        funext r; exact P_half_norm_sq (freq n) A B C r.1
      rw [e]
      exact (((((U_contDiff _ A B C 0).pow 2).add ((U_contDiff _ A B C 1).pow 2)).add
        ((U_contDiff _ A B C 2).pow 2)).div_const 2).sub contDiff_const
    have e2 : Function.uncurry (abcPres ν n A B C) =
        fun r : Space × ℝ => -(g ν (freq n) r.2) ^ 2 * P (freq n) A B C r.1 := by
      funext r; simp [abcPres, Function.uncurry]
    rw [e2]
    exact ((g_contDiff ν (freq n)).pow 2).neg.mul hP
  · intro x t ht i
    simp only [vel_apply, abcPres, sd_const_mul, sd_U]
    have htime : derivWithin (fun s => g ν (freq n) s * U (freq n) A B C i x) timeDomain t =
        -ν * (freq n) ^ 2 * g ν (freq n) t * U (freq n) A B C i x :=
      ((g_hd ν (freq n) t).mul_const _).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 t ht)
    have hlap : laplacian (fun y => g ν (freq n) t * U (freq n) A B C i y) x =
        g ν (freq n) t * laplacian (U (freq n) A B C i) x := by
      simp only [laplacian, sd_const_mul, Finset.mul_sum]
    rw [htime, hlap, laplacian_U, ← beltrami_identity]
    simp only [Fin.sum_univ_three]
    ring
  · intro x t _
    simp only [vel_apply, sd_const_mul, sd_U, ← Finset.mul_sum, incompressible_U, mul_zero]
  · intro x
    simp [abcVel, abcInitial, g]
  · intro x j t _
    simp only [abcVel, U_periodic]
  · intro x j t _
    simp only [abcPres, P_periodic]

/-- The convection term is not identically zero: at `x = 0`, component 0 equals `g² A B k`. -/
theorem convection_nonzero (ν : ℝ) (n : ℤ) (A B C t : ℝ) :
    (∑ j : Axis, abcVel ν n A B C 0 t j *
        spatialDerivative j (fun y => abcVel ν n A B C y t 0) 0) =
      g ν (freq n) t ^ 2 * (A * B * freq n) := by
  simp only [vel_apply, sd_const_mul, sd_U, Fin.sum_univ_three]
  simp [U, dU]
  ring

end

end ABCFlow

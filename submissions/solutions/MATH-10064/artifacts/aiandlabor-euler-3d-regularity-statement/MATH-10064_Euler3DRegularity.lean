import Mathlib

/-!
# Regularity of solutions of the Euler equations (MATH-10064)

The incompressible Euler equations on `ℝ³` are
`∂ₜ u + (u · ∇) u = -∇ p`, `div u = 0`.
The open question is whether every smooth, divergence-free initial velocity with
suitable decay (here: compact support) gives a solution that stays smooth for
all time. This is known in two dimensions and open in three dimensions.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Analysis>
- **Author:** AIandLabor
- **Status:** Open question. This file records the global regularity question and
  checks that the zero flow is a solution. It does not settle
  `Euler3DGlobalRegularity`.
- **Definition:** `E3 = EuclideanSpace ℝ (Fin 3)`. The time derivative is
  `deriv` in the time variable, the convective term is the Fréchet derivative
  `fderiv ℝ (u t) x (u t x)`, the pressure gradient is `gradient`, and the
  divergence is the sum of the diagonal entries of the Fréchet derivative.
  Smoothness means `ContDiff ℝ ∞` jointly in time and space on
  `[0, ∞) × ℝ³`, expressed with `ContDiffOn`.
-/

open scoped Gradient

/-- Three-dimensional Euclidean space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The divergence of a vector field `v : E3 → E3` at `x`. -/
noncomputable def divergence (v : E3 → E3) (x : E3) : ℝ :=
  ∑ i : Fin 3, (fderiv ℝ v x (EuclideanSpace.single i 1)) i

/-- `(u, p)` solves the incompressible Euler equations for all `t ≥ 0`. -/
def IsEulerSolution (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ x : E3,
    deriv (fun s => u s x) t + fderiv ℝ (u t) x (u t x) = - gradient (p t) x ∧
      divergence (u t) x = 0

/-- Global regularity for the 3D incompressible Euler equations (MATH-10064):
every smooth, compactly supported, divergence-free initial velocity on `ℝ³`
is the initial value of a solution that is smooth for all `t ≥ 0`. -/
def Euler3DGlobalRegularity : Prop :=
  ∀ u₀ : E3 → E3, ContDiff ℝ ⊤ u₀ → HasCompactSupport u₀ → (∀ x, divergence u₀ x = 0) →
    ∃ (u : ℝ → E3 → E3) (p : ℝ → E3 → ℝ),
      IsEulerSolution u p ∧
      ContDiffOn ℝ ⊤ (fun q : ℝ × E3 => u q.1 q.2) (Set.Ici 0 ×ˢ Set.univ) ∧
      ∀ x, u 0 x = u₀ x

/-- The divergence of the zero vector field is zero. -/
theorem divergence_zero (x : E3) : divergence (fun _ : E3 => (0 : E3)) x = 0 := by
  simp [divergence]

/-- The zero velocity with zero pressure solves the Euler equations. -/
theorem zero_isEulerSolution :
    IsEulerSolution (fun _ _ => (0 : E3)) (fun _ _ => (0 : ℝ)) := by
  intro t _ x
  refine ⟨?_, divergence_zero x⟩
  simp

/-- The zero initial velocity is smooth. -/
theorem zero_contDiff : ContDiff ℝ ⊤ (fun _ : E3 => (0 : E3)) :=
  contDiff_const

/-- The zero initial velocity has compact support. -/
theorem zero_hasCompactSupport : HasCompactSupport (fun _ : E3 => (0 : E3)) :=
  HasCompactSupport.zero

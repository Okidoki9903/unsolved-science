import Mathlib

/-!
# Yau's conjecture on the first eigenvalue (MATH-10155)

Formalization of Yau's conjecture on the first eigenvalue, as listed in the catalog: "the first
eigenvalue for the Laplace–Beltrami operator on an embedded minimal hypersurface of `S^{n+1}` is
`n`."

A closed embedded hypersurface `M ⊂ S^{n+1}` is represented as a regular level set
`M = {x ∈ S^{n+1} | g x = 0}` of a smooth function `g` whose spherical gradient does not vanish on
`M`. The spherical gradient is `∇_S g = ∇g - ⟨∇g, x⟩ x`, and the unit normal of `M` in the sphere is
`ν = ∇_S g / ‖∇_S g‖`. The hypersurface is minimal when its mean curvature in the sphere vanishes,
i.e. the spherical divergence of `ν` is zero along `M`.

The gradient of a function `u` tangent to `M` is obtained from its spherical gradient by removing
the component along `ν`. The first eigenvalue is the infimum of the Rayleigh quotient
`∫_M ‖∇_M u‖² dℋⁿ / ∫_M u² dℋⁿ` over smooth functions with `∫_M u dℋⁿ = 0` that do not vanish
identically on `M`, where `ℋⁿ` is `n`-dimensional Hausdorff measure. For a closed embedded
minimal hypersurface of the sphere this infimum is the smallest positive eigenvalue of the
Laplace–Beltrami operator.

* **Sources:**
  - Wikipedia, Yau's conjecture on the first eigenvalue:
    <https://en.wikipedia.org/wiki/Yau%27s_conjecture_on_the_first_eigenvalue>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
* **Author:** AIandLabor
* **Status:** Open conjecture. This file defines `levelHypersurface`, `IsMinimalInSphere`,
  `firstEigenvalue` and `YauFirstEigenvalueConjecture`, and proves that the equator is a regular
  level set, that the spherical gradient is tangent to the sphere, and that the zero function has
  Rayleigh quotient `0`. It does not settle the conjecture.
-/

open MeasureTheory Metric Set
open scoped ContDiff
open scoped Real

/-- The ambient space `ℝ^{n+2}`. -/
abbrev Amb (n : ℕ) := EuclideanSpace ℝ (Fin (n + 2))

/-- The spherical gradient `∇_S g (x) = ∇g(x) - ⟨∇g(x), x⟩ x`. -/
noncomputable def sphereGrad {n : ℕ} (g : Amb n → ℝ) (x : Amb n) : Amb n :=
  gradient g x - (inner ℝ (gradient g x) x) • x

/-- The level set `M = {x | ‖x‖ = 1 ∧ g x = 0}`. -/
def levelHypersurface {n : ℕ} (g : Amb n → ℝ) : Set (Amb n) :=
  {x | ‖x‖ = 1 ∧ g x = 0}

/-- `g` cuts out a closed embedded hypersurface of the unit sphere: `g` is smooth, the level set is
nonempty, and the spherical gradient of `g` does not vanish on it. -/
def IsRegularLevelHypersurface {n : ℕ} (g : Amb n → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ (levelHypersurface g).Nonempty ∧
    ∀ x ∈ levelHypersurface g, sphereGrad g x ≠ 0

/-- The unit normal of the level hypersurface inside the sphere. -/
noncomputable def unitNormal {n : ℕ} (g : Amb n → ℝ) (x : Amb n) : Amb n :=
  ‖sphereGrad g x‖⁻¹ • sphereGrad g x

/-- The divergence on the sphere of a vector field `X`, computed from an ambient extension:
`div_S X = div X - ⟨x, DX(x) x⟩`. -/
noncomputable def sphereDiv {n : ℕ} (X : Amb n → Amb n) (x : Amb n) : ℝ :=
  (∑ i : Fin (n + 2), (fderiv ℝ X x (EuclideanSpace.single i 1)) i) -
    inner ℝ x (fderiv ℝ X x x)

/-- The level hypersurface is minimal in the sphere: the spherical divergence of its unit normal
vanishes along it. -/
def IsMinimalInSphere {n : ℕ} (g : Amb n → ℝ) : Prop :=
  ∀ x ∈ levelHypersurface g, sphereDiv (unitNormal g) x = 0

/-- The gradient of `u` tangent to the level hypersurface. -/
noncomputable def tangentGrad {n : ℕ} (g u : Amb n → ℝ) (x : Amb n) : Amb n :=
  sphereGrad u x - (inner ℝ (sphereGrad u x) (unitNormal g x)) • unitNormal g x

/-- Surface measure on the level hypersurface: `n`-dimensional Hausdorff measure. -/
noncomputable def surfaceMeasure {n : ℕ} (g : Amb n → ℝ) : Measure (Amb n) :=
  (Measure.hausdorffMeasure (n : ℝ)).restrict (levelHypersurface g)

/-- The Rayleigh quotient of `u` on the level hypersurface. -/
noncomputable def rayleigh {n : ℕ} (g u : Amb n → ℝ) : ℝ :=
  (∫ x, ‖tangentGrad g u x‖ ^ 2 ∂surfaceMeasure g) / ∫ x, (u x) ^ 2 ∂surfaceMeasure g

/-- The first eigenvalue of the Laplace–Beltrami operator, as the infimum of the Rayleigh quotient
over smooth functions with mean zero that are not identically zero on the hypersurface. -/
noncomputable def firstEigenvalue {n : ℕ} (g : Amb n → ℝ) : ℝ :=
  sInf {r | ∃ u : Amb n → ℝ, ContDiff ℝ ∞ u ∧
    (∫ x, u x ∂surfaceMeasure g) = 0 ∧ (∃ x ∈ levelHypersurface g, u x ≠ 0) ∧ r = rayleigh g u}

/-- Yau's conjecture on the first eigenvalue (MATH-10155): for every `n ≥ 1` and every closed
embedded minimal hypersurface of the unit sphere `S^{n+1}`, the first eigenvalue of the
Laplace–Beltrami operator equals `n`. -/
def YauFirstEigenvalueConjecture : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∀ g : Amb n → ℝ, IsRegularLevelHypersurface g → IsMinimalInSphere g →
    firstEigenvalue g = n

/-! ### Sanity checks -/

/-- The spherical gradient is orthogonal to the position vector on the unit sphere. -/
theorem inner_sphereGrad_self {n : ℕ} (g : Amb n → ℝ) {x : Amb n} (hx : ‖x‖ = 1) :
    inner ℝ (sphereGrad g x) x = 0 := by
  simp [sphereGrad, inner_sub_left, inner_smul_left, hx]

/-- The equator `{x | x₀ = 0}` is a regular level hypersurface, cut out by the coordinate
function. -/
theorem isRegularLevelHypersurface_equator (n : ℕ) :
    IsRegularLevelHypersurface (fun x : Amb n => x 0) := by
  refine ⟨by fun_prop, ⟨EuclideanSpace.single 1 1, ?_, ?_⟩, ?_⟩
  · simp
  · simp
  · intro x hx hzero
    have hgrad : gradient (fun x : Amb n => x 0) x = EuclideanSpace.single 0 1 := by
      have hfun : (fun x : Amb n => x 0) = fun x : Amb n => inner ℝ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) x := by
        funext y
        simp [EuclideanSpace.inner_single_left]
      rw [hfun]
      have h := (innerSL ℝ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ))).hasFDerivAt (x := x)
      have hg : HasGradientAt (fun x : Amb n => inner ℝ (EuclideanSpace.single (0 : Fin (n + 2)) (1 : ℝ)) x)
          (EuclideanSpace.single 0 1) x := h
      exact hg.gradient
    have hx1 : ‖x‖ = 1 := hx.1
    have hx0 : x 0 = 0 := hx.2
    rw [sphereGrad, hgrad] at hzero
    have h := congrArg (fun v : Amb n => v 0) hzero
    simp [hx0] at h

/-- The Rayleigh quotient of the zero function is zero. -/
theorem rayleigh_zero {n : ℕ} (g : Amb n → ℝ) : rayleigh g (fun _ => 0) = 0 := by
  simp [rayleigh]

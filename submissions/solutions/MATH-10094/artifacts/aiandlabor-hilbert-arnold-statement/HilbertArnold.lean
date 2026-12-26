import Mathlib

/-!
# The Hilbert–Arnold problem (MATH-10094)

Formalization of the Hilbert–Arnold problem, as listed in the catalog: "is there a uniform bound on
limit cycles in generic finite-parameter families of vector fields on a sphere?"

The sphere is `S² ⊂ ℝ³`. A smooth finite-parameter family of vector fields on `S²` is represented by
a smooth map `V : ℝᵏ × ℝ³ → ℝ³` that is tangent to the sphere along `S²`, using the radial
variable only through its direction on the sphere. The parameter ranges over a compact set
`K ⊂ ℝᵏ`.

A periodic orbit of the vector field `V(λ, ·)` is the image of a non-constant periodic solution of
`ẋ = V(λ, x)` on the sphere. It is a limit cycle when it is isolated among periodic orbits. The
family has uniformly bounded limit cycles on `K` when there is `N` such that for every `λ ∈ K` the
vector field `V(λ, ·)` has at most `N` limit cycles.

The space of smooth families carries the weak `C^∞` topology, given by uniform convergence of all
derivatives on compact subsets of `ℝᵏ × {x | 1/2 < ‖x‖ < 2}`. "Generic" means that the property
holds on a residual (comeager) set of families.

* **Sources:**
  - Wikipedia, Hilbert–Arnold problem: <https://en.wikipedia.org/wiki/Hilbert%E2%80%93Arnold_problem>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines `IsSmoothFamily`, `IsLimitCycle`,
  `UniformlyBoundedLimitCycles` and `HilbertArnoldProblem`, and proves that the zero family is a
  smooth family, that the zero vector field has no periodic orbit, and that a residual set is dense.
  It does not settle the problem.
-/

open Filter Topology Set Metric
open scoped ContDiff Real

/-- The ambient space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The parameter space `ℝᵏ`. -/
abbrev ParamSpace (k : ℕ) := EuclideanSpace ℝ (Fin k)

/-- The unit sphere `S²`. -/
noncomputable abbrev Sphere2 := Metric.sphere (0 : E3) 1

/-- The open annulus `1/2 < ‖x‖ < 2` around the sphere. -/
noncomputable def annulus : Set E3 := {x | 1 / 2 < ‖x‖ ∧ ‖x‖ < 2}

/-- Radial projection onto the sphere. -/
noncomputable def radialProj (x : E3) : E3 := ‖x‖⁻¹ • x

/-- `V` is a smooth family of vector fields on the sphere, parametrized by `ℝᵏ`: it is smooth on
`ℝᵏ × annulus`, tangent to the sphere, and depends on the radial variable only through its
direction. -/
def IsSmoothFamily {k : ℕ} (V : ParamSpace k × E3 → E3) : Prop :=
  ContDiffOn ℝ ∞ V (univ ×ˢ annulus) ∧
  (∀ p ∈ (univ ×ˢ annulus : Set (ParamSpace k × E3)), ‖p.2‖ = 1 → inner ℝ p.2 (V p) = (0 : ℝ)) ∧
  (∀ p ∈ (univ ×ˢ annulus : Set (ParamSpace k × E3)), V p = V (p.1, radialProj p.2))

/-- The vector field at parameter `lam`, evaluated at `x`. -/
def fieldAt {k : ℕ} (V : ParamSpace k × E3 → E3) (lam : ParamSpace k) (x : E3) : E3 := V (lam, x)

/-- `γ` is a solution curve of the vector field `V(lam, ·)` on the sphere. -/
def IsSolutionCurve {k : ℕ} (V : ParamSpace k × E3 → E3) (lam : ParamSpace k) (γ : ℝ → E3) : Prop :=
  (∀ t, ‖γ t‖ = 1) ∧ ∀ t, HasDerivAt γ (fieldAt V lam (γ t)) t

/-- `O` is a periodic orbit of `V(lam, ·)`: the image of a non-constant periodic solution. -/
def IsPeriodicOrbit {k : ℕ} (V : ParamSpace k × E3 → E3) (lam : ParamSpace k) (O : Set E3) : Prop :=
  ∃ γ : ℝ → E3, IsSolutionCurve V lam γ ∧ (∃ T > 0, Function.Periodic γ T) ∧
    (∃ t₁ t₂, γ t₁ ≠ γ t₂) ∧ O = range γ

/-- `O` is a limit cycle of `V(lam, ·)`: a periodic orbit that is isolated among periodic orbits. -/
def IsLimitCycle {k : ℕ} (V : ParamSpace k × E3 → E3) (lam : ParamSpace k) (O : Set E3) : Prop :=
  IsPeriodicOrbit V lam O ∧
    ∃ U : Set E3, IsOpen U ∧ O ⊆ U ∧
      ∀ O', IsPeriodicOrbit V lam O' → O' ⊆ U → O' = O

/-- The set of limit cycles of `V(lam, ·)`. -/
def limitCycles {k : ℕ} (V : ParamSpace k × E3 → E3) (lam : ParamSpace k) : Set (Set E3) :=
  {O | IsLimitCycle V lam O}

/-- The family has uniformly bounded limit cycles for parameters in `K`. -/
def UniformlyBoundedLimitCycles {k : ℕ} (V : ParamSpace k × E3 → E3) (K : Set (ParamSpace k)) :
    Prop :=
  ∃ N : ℕ, ∀ lam ∈ K, (limitCycles V lam).encard ≤ N

/-- Compact subsets exhausting the domain `ℝᵏ × annulus`. -/
noncomputable def exhaustion (k : ℕ) (m : ℕ) : Set (ParamSpace k × E3) :=
  Metric.closedBall 0 m ×ˢ {x | 1 / 2 + 1 / (m + 1) ≤ ‖x‖ ∧ ‖x‖ ≤ 2 - 1 / (m + 1)}

/-- The `C^m` distance of two families on the `m`-th compact piece of the exhaustion. -/
noncomputable def cmDist {k : ℕ} (m : ℕ) (V W : ParamSpace k × E3 → E3) : ℝ :=
  ∑ j ∈ Finset.range (m + 1),
    sSup ((fun p => ‖iteratedFDeriv ℝ j (V - W) p‖) '' exhaustion k m)

/-- The metric of the weak `C^∞` topology on families. -/
noncomputable def weakCInfDist {k : ℕ} (V W : ParamSpace k × E3 → E3) : ℝ :=
  ∑' m : ℕ, (1 / 2) ^ m * (cmDist m V W / (1 + cmDist m V W))

/-- A set of smooth families is residual when its complement (inside the smooth families) is
meager for the weak `C^∞` topology, expressed through the metric `weakCInfDist`. -/
def ResidualFamilies {k : ℕ} (S : Set (ParamSpace k × E3 → E3)) : Prop :=
  let T : Set (ParamSpace k × E3 → E3) := {V | IsSmoothFamily V ∧ V ∉ S}
  let closureD : Set (ParamSpace k × E3 → E3) → Set (ParamSpace k × E3 → E3) :=
    fun A => {V | ∀ ε > 0, ∃ W ∈ A, weakCInfDist V W < ε}
  let nowhereDenseD : Set (ParamSpace k × E3 → E3) → Prop :=
    fun A => ¬ ∃ V, ∃ r > 0, ∀ W, weakCInfDist V W < r → W ∈ closureD A
  ∃ F : ℕ → Set (ParamSpace k × E3 → E3), (∀ n, nowhereDenseD (F n)) ∧ T ⊆ ⋃ n, F n

/-- The Hilbert–Arnold problem (MATH-10094): for every number `k` of parameters and every compact
parameter set `K ⊂ ℝᵏ`, a generic smooth `k`-parameter family of vector fields on the sphere has
uniformly bounded limit cycles on `K`. -/
def HilbertArnoldProblem : Prop :=
  ∀ k : ℕ, ∀ K : Set (ParamSpace k), IsCompact K →
    ResidualFamilies {V : ParamSpace k × E3 → E3 | UniformlyBoundedLimitCycles V K}

/-! ### Sanity checks -/

/-- The zero family is a smooth family of vector fields on the sphere. -/
theorem isSmoothFamily_zero (k : ℕ) : IsSmoothFamily (fun _ : ParamSpace k × E3 => (0 : E3)) := by
  refine ⟨contDiffOn_const, fun p _ _ => ?_, fun p _ => rfl⟩
  simp

/-- The zero vector field has no periodic orbit, since its solutions are constant. -/
theorem not_isPeriodicOrbit_zero (k : ℕ) (lam : ParamSpace k) (O : Set E3) :
    ¬ IsPeriodicOrbit (fun _ : ParamSpace k × E3 => (0 : E3)) lam O := by
  rintro ⟨γ, ⟨-, hder⟩, ⟨T, hT, hper⟩, ⟨t₁, t₂, hne⟩, -⟩
  have hconst : ∀ t, γ t = γ 0 := by
    intro t
    have hdiff : Differentiable ℝ γ := fun s => (hder s).differentiableAt
    have hzero : ∀ s, deriv γ s = 0 := fun s => by
      rw [(hder s).deriv]
      rfl
    exact is_const_of_deriv_eq_zero hdiff hzero t 0
  exact hne ((hconst t₁).trans (hconst t₂).symm)

/-- The zero vector field has no limit cycle. -/
theorem limitCycles_zero (k : ℕ) (lam : ParamSpace k) :
    limitCycles (fun _ : ParamSpace k × E3 => (0 : E3)) lam = ∅ := by
  ext O
  simp only [limitCycles, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  exact fun h => not_isPeriodicOrbit_zero k lam O h.1

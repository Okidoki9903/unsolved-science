import Mathlib

/-!
# Eden's conjecture (MATH-10089)

Formalization of Eden's conjecture, as listed in the catalog: "the supremum of the local Lyapunov
dimensions on the global attractor is achieved on a stationary point or an unstable periodic orbit
embedded into the attractor."

Setting: a `C¹` vector field `f` on `ℝⁿ` with a global flow `φ`. For the fundamental matrix
`X(t, x) = D_x φ(t, ·)`, let `σ₁(t, x) ≥ ⋯ ≥ σₙ(t, x)` be its singular values and
`LEᵢ(t, x) = (1/t) log σᵢ(t, x)` the finite-time Lyapunov exponents. The finite-time local Lyapunov
dimension `LD(t, x)` is given by the Kaplan–Yorke formula: if `LE₁(t, x) < 0` then `LD = 0`; if the
sum of all `n` exponents is nonnegative then `LD = n`; otherwise
`LD = j + (LE₁ + ⋯ + LEⱼ) / |LEⱼ₊₁|`, where `j` is the largest index with `LE₁ + ⋯ + LEⱼ ≥ 0`.
The local Lyapunov dimension at `x` is `LD(x) = limsup_{t → ∞} LD(t, x)`.

A global attractor is a compact invariant set attracting every bounded set. A point of a periodic
orbit is unstable when the orbit is not Lyapunov stable.

* **Sources:**
  - Wikipedia, Eden's conjecture: <https://en.wikipedia.org/wiki/Eden%27s_conjecture>
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - G. A. Leonov, N. V. Kuznetsov et al., Lyapunov dimension formula for the global attractor of the
    Lorenz system, Commun. Nonlinear Sci. Numer. Simul. 41 (2016): <https://arxiv.org/abs/1508.07498>
* **Author:** AIandLabor
* **Status:** Open conjecture. This file defines `IsGlobalFlow`, `IsGlobalAttractor`,
  `localLyapunovDimension` and `EdensConjecture`, and proves that the zero vector field has the
  identity flow, that every point is stationary for it, and that no point is periodic for the
  identity flow. It does not settle the conjecture.
-/

open Filter Topology
open scoped Real

/-- The phase space `ℝⁿ`. -/
abbrev PhaseSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- `φ` is the global flow of the `C¹` vector field `f`: `φ 0 = id`, `φ` satisfies the group law,
and `t ↦ φ t x` solves `ẋ = f x`. -/
def IsGlobalFlow {n : ℕ} (f : PhaseSpace n → PhaseSpace n) (φ : ℝ → PhaseSpace n → PhaseSpace n) :
    Prop :=
  ContDiff ℝ 1 f ∧
  (∀ x, φ 0 x = x) ∧
  (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
  (∀ t x, HasDerivAt (fun s => φ s x) (f (φ t x)) t) ∧
  (∀ t, Differentiable ℝ (φ t))

/-- `A` is a global attractor of the flow `φ`: compact, invariant, and attracting every bounded
set. -/
def IsGlobalAttractor {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (A : Set (PhaseSpace n)) :
    Prop :=
  IsCompact A ∧ (∀ t, φ t '' A = A) ∧
    ∀ B : Set (PhaseSpace n), Bornology.IsBounded B →
      Tendsto (fun t => Metric.hausdorffDist (φ t '' B) A) atTop (𝓝 0)

/-- The finite-time Lyapunov exponent `LEᵢ(t, x) = (1/t) log σᵢ(D_x φ(t, ·))`, with index `i`
zero-based. -/
noncomputable def finiteTimeLE {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (t : ℝ)
    (x : PhaseSpace n) (i : ℕ) : ℝ :=
  (1 / t) * Real.log ((fderiv ℝ (φ t) x).toLinearMap.singularValues i)

/-- The sum `LE₁(t, x) + ⋯ + LEⱼ(t, x)` of the first `j` finite-time exponents. -/
noncomputable def partialLESum {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (t : ℝ)
    (x : PhaseSpace n) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, finiteTimeLE φ t x i

/-- The finite-time local Lyapunov dimension `LD(t, x)` given by the Kaplan–Yorke formula. -/
noncomputable def finiteTimeLD {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (t : ℝ)
    (x : PhaseSpace n) : ℝ :=
  if finiteTimeLE φ t x 0 < 0 then 0
  else if 0 ≤ partialLESum φ t x n then n
  else
    let j := Nat.findGreatest (fun j => 0 ≤ partialLESum φ t x j) n
    j + partialLESum φ t x j / |finiteTimeLE φ t x j|

/-- The local Lyapunov dimension at `x`: `LD(x) = limsup_{t → ∞} LD(t, x)`. -/
noncomputable def localLyapunovDimension {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n)
    (x : PhaseSpace n) : ℝ :=
  limsup (fun t => finiteTimeLD φ t x) atTop

/-- `x` is a stationary point of `f`. -/
def IsStationaryPoint {n : ℕ} (f : PhaseSpace n → PhaseSpace n) (x : PhaseSpace n) : Prop := f x = 0

/-- The orbit of `x` is periodic and non-stationary. -/
def IsPeriodicPoint {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (x : PhaseSpace n) : Prop :=
  ∃ T : ℝ, 0 < T ∧ φ T x = x ∧ ¬ ∀ t, φ t x = x

/-- The orbit of `x` is Lyapunov stable: points starting close to the orbit stay close to it for
all future times. -/
def OrbitLyapunovStable {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (x : PhaseSpace n) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y, Metric.infDist y (Set.range fun t => φ t x) < δ →
    ∀ t, 0 ≤ t → Metric.infDist (φ t y) (Set.range fun t => φ t x) < ε

/-- `x` lies on an unstable periodic orbit. -/
def IsUnstablePeriodicPoint {n : ℕ} (φ : ℝ → PhaseSpace n → PhaseSpace n) (x : PhaseSpace n) :
    Prop :=
  IsPeriodicPoint φ x ∧ ¬ OrbitLyapunovStable φ x

/-- Eden's conjecture (MATH-10089): for every `C¹` vector field on `ℝⁿ` with a global flow and a
global attractor `A`, the supremum of the local Lyapunov dimensions over `A` is attained at a
stationary point or at a point of an unstable periodic orbit contained in `A`. -/
def EdensConjecture : Prop :=
  ∀ n : ℕ, ∀ f : PhaseSpace n → PhaseSpace n, ∀ φ : ℝ → PhaseSpace n → PhaseSpace n,
    IsGlobalFlow f φ → ∀ A : Set (PhaseSpace n), IsGlobalAttractor φ A →
      ∃ x ∈ A, (IsStationaryPoint f x ∨ IsUnstablePeriodicPoint φ x) ∧
        ∀ y ∈ A, localLyapunovDimension φ y ≤ localLyapunovDimension φ x

/-! ### Sanity checks -/

/-- The identity flow is the global flow of the zero vector field. -/
theorem isGlobalFlow_zero (n : ℕ) :
    IsGlobalFlow (fun _ : PhaseSpace n => 0) (fun _ x => x) := by
  refine ⟨contDiff_const, fun _ => rfl, fun _ _ _ => rfl, fun t x => ?_, fun _ => differentiable_id⟩
  exact hasDerivAt_const t x

/-- Every point is stationary for the zero vector field. -/
theorem isStationary_zero (n : ℕ) (x : PhaseSpace n) :
    IsStationaryPoint (fun _ : PhaseSpace n => 0) x := rfl

/-- No point is periodic for the identity flow, since every orbit is stationary. -/
theorem not_isPeriodicPoint_id (n : ℕ) (x : PhaseSpace n) :
    ¬ IsPeriodicPoint (fun (_ : ℝ) (x : PhaseSpace n) => x) x := by
  rintro ⟨T, hT, -, h⟩
  exact h fun _ => rfl

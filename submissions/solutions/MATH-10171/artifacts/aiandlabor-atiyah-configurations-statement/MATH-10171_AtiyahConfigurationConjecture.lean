import Mathlib

/-!
# Atiyah conjecture on configurations (MATH-10171)

Problem ID: MATH-10171
Source: https://en.wikipedia.org/wiki/Atiyah_conjecture_on_configurations
Author: AIandLabor

For distinct points in three-dimensional Euclidean space, the direction from each point to every other point determines a nonzero complex linear form. The product of the linear forms associated with each point is a homogeneous polynomial, and Atiyah conjectured that these polynomials are linearly independent.

This is an open question; this file records the statement and does not settle it.
-/

/-- Three-dimensional Euclidean space. -/
abbrev AtiyahSpace := EuclideanSpace ℝ (Fin 3)

/-- The spinor coordinate pair of a vector, using the Hopf map followed by scaling. The two formulas agree up to a nonzero complex scalar where both are defined. -/
noncomputable def atiyahSpinor (v : AtiyahSpace) : ℂ × ℂ :=
  if 0 ≤ v 0 then
    (((‖v‖ + v 0 : ℝ) : ℂ), (v 1 : ℂ) - (v 2 : ℂ) * Complex.I)
  else
    ((v 1 : ℂ) + (v 2 : ℂ) * Complex.I, ((‖v‖ - v 0 : ℝ) : ℂ))

/-- The linear form attached to the direction from one point to another. -/
noncomputable def atiyahLinearForm (u v : AtiyahSpace) : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (atiyahSpinor (v - u)).1 * MvPolynomial.X 0 +
    MvPolynomial.C (atiyahSpinor (v - u)).2 * MvPolynomial.X 1

/-- The homogeneous polynomial associated with the point indexed by `i`. -/
noncomputable def atiyahPolynomial {n : ℕ} (x : Fin n → AtiyahSpace) (i : Fin n) :
    MvPolynomial (Fin 2) ℂ :=
  ∏ j ∈ Finset.univ.erase i, atiyahLinearForm (x i) (x j)

/-- Atiyah's conjecture: for every finite configuration of distinct points in space, the associated polynomials are linearly independent over the complex numbers. -/
def AtiyahConfigurationConjecture : Prop :=
  ∀ (n : ℕ) (x : Fin n → AtiyahSpace), Function.Injective x →
    LinearIndependent ℂ (atiyahPolynomial x)

/-- For a single point, the associated polynomial is the empty product. -/
theorem atiyahPolynomial_single (x : Fin 1 → AtiyahSpace) (i : Fin 1) :
    atiyahPolynomial x i = 1 := by
  unfold atiyahPolynomial
  apply Finset.prod_eq_one
  intro j hj
  exact (Finset.ne_of_mem_erase hj (Subsingleton.elim _ _)).elim

/-- The spinor of a unit vector along the positive first axis is nonzero in its first coordinate. -/
theorem atiyahSpinor_first_axis :
    atiyahSpinor (EuclideanSpace.single 0 1 : AtiyahSpace) = (2, 0) := by
  norm_num [atiyahSpinor]

import Mathlib

/-!
# Jacobian conjecture for two-dimensional spaces (MATH-10122)

Catalog statement: if a two-dimensional polynomial mapping over a characteristic-0 field has a constant nonzero Jacobian determinant, then does it have a regular (i.e. with polynomial components) inverse function?

- **Sources:**
  - Wikipedia — List of unsolved problems in mathematics: <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Algebraic_geometry>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and proves small
  auxiliary facts. It does not settle the question.
-/

open MvPolynomial

/-- The Jacobian determinant of two polynomials in two variables. -/
noncomputable def jacobianDeterminant {K : Type*} [CommRing K]
    (F : Fin 2 → MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K :=
  pderiv 0 (F 0) * pderiv 1 (F 1) - pderiv 1 (F 0) * pderiv 0 (F 1)

/-- MATH-10122: over a field of characteristic zero, a planar polynomial map whose
Jacobian determinant is a nonzero constant has a polynomial inverse. -/
def PlanarJacobianConjecture : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (F : Fin 2 → MvPolynomial (Fin 2) K),
    (∃ c : K, c ≠ 0 ∧ jacobianDeterminant F = C c) →
      ∃ G : Fin 2 → MvPolynomial (Fin 2) K,
        (∀ i, bind₁ G (F i) = X i) ∧ (∀ i, bind₁ F (G i) = X i)

theorem jacobian_identity {K : Type*} [CommRing K] :
    jacobianDeterminant (fun i : Fin 2 => (X i : MvPolynomial (Fin 2) K)) = 1 := by
  simp [jacobianDeterminant, pderiv_X]

theorem jacobian_constant {K : Type*} [CommRing K] (a b : K) :
    jacobianDeterminant (fun i : Fin 2 => if i = 0 then (C a : MvPolynomial (Fin 2) K) else C b) = 0 := by
  simp [jacobianDeterminant]

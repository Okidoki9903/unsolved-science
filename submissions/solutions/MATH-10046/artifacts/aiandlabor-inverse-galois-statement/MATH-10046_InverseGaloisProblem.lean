import Mathlib

/-!
# Inverse Galois Problem
Problem ID: MATH-10046
Source: https://en.wikipedia.org/wiki/Inverse_Galois_problem
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

/-- The Inverse Galois Problem states that for every finite group G,
there exists a Galois extension K of ℚ such that the Galois group
Gal(K/ℚ) is isomorphic to G. -/
noncomputable def InverseGaloisProblem : Prop :=
  ∀ (G : Type) [Group G] [Finite G], ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K),
    IsGalois ℚ K ∧ Nonempty ((K ≃ₐ[ℚ] K) ≃* G)

/-- Every automorphism of the rational numbers over themselves fixes each rational number. -/
theorem rational_automorphism_apply (f : ℚ ≃ₐ[ℚ] ℚ) (q : ℚ) : f q = q := by
  exact_mod_cast map_ratCast f q

/-- The field ℚ is a Galois extension of itself. -/
theorem rationals_are_galois : IsGalois ℚ ℚ :=
  inferInstance

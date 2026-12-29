import Mathlib

/-! 
# Bass–Quillen conjecture (MATH-10114)

Formalisation of the Bass–Quillen conjecture.

*Source*: https://en.wikipedia.org/wiki/Bass%E2%80%93Quillen_conjecture  
*Author*: AIandLabor  
*Status*: This is an open question; this file records the statement and does not settle it.
-/

/-- 
The Bass–Quillen conjecture asserts that over a regular local ring `A`,
every finitely generated projective module over the polynomial ring
`MvPolynomial (Fin n) A` is free.
-/
def BassQuillenConjecture : Prop :=
  ∀ (A : Type*) [CommRing A] [IsRegularLocalRing A] (n : ℕ) (P : Type*)
    [AddCommGroup P] [Module (MvPolynomial (Fin n) A) P]
    [Module.Finite (MvPolynomial (Fin n) A) P]
    [Module.Projective (MvPolynomial (Fin n) A) P],
    Module.Free (MvPolynomial (Fin n) A) P

/-- A module that is free over a ring is projective. -/
theorem free_implies_projective (R : Type*) [Ring R] (M : Type*)
    [AddCommGroup M] [Module R M] [Module.Free R M] :
    Module.Projective R M := by
  infer_instance

/-- The regular ring `R` considered as a module over itself is free. -/
theorem free_self (R : Type*) [Ring R] : Module.Free R R := by
  infer_instance

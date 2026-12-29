import Mathlib

/-!
# Small Cohen–Macaulay Modules Conjecture
Problem ID: MATH-10029
Source: https://en.wikipedia.org/wiki/Homological_conjectures_in_commutative_algebra
Author: AIandLabor

This is an open question; this file records the statement and does not settle it.
-/

open Ideal

/-- Definition of a system of parameters for a local ring. -/
def IsSmallCMSystemOfParameters (R : Type) [CommRing R] [IsLocalRing R] (xs : List R) : Prop :=
  Ideal.ofList xs ≤ IsLocalRing.maximalIdeal R ∧
  (Ideal.ofList xs).radical = IsLocalRing.maximalIdeal R ∧
  (xs.length : WithBot ℕ∞) = ringKrullDim R

/-- Definition of a regular sequence on a module. -/
def IsSmallCMRegular (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] (xs : List R) : Prop :=
  (⊤ : Submodule R M) ≠ Ideal.ofList xs • (⊤ : Submodule R M) ∧
  ∀ i : ℕ, ∀ hi : i < xs.length, ∀ m : M,
    xs[i] • m ∈ (Ideal.ofList (xs.take i) • (⊤ : Submodule R M)) →
    m ∈ (Ideal.ofList (xs.take i) • (⊤ : Submodule R M))

/-- The Small Cohen–Macaulay Modules Conjecture. -/
noncomputable def SmallCohenMacaulayConjecture : Prop :=
  ∀ (R : Type) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R],
    ∃ (M : Type) (_ : AddCommGroup M) (_ : Module R M),
      Module.Finite R M ∧ Nontrivial M ∧
      ∃ xs : List R, IsSmallCMSystemOfParameters R xs ∧ IsSmallCMRegular R M xs

/-- The length of a system of parameters equals the Krull dimension of the ring. -/
theorem smallCM_system_length {R : Type} [CommRing R] [IsLocalRing R] {xs : List R}
    (h : IsSmallCMSystemOfParameters R xs) : (xs.length : WithBot ℕ∞) = ringKrullDim R :=
  h.2.2

/-- The empty list is a regular sequence on a nontrivial module. -/
theorem smallCM_empty_list_regular {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] [Nontrivial M] :
    IsSmallCMRegular R M [] := by
  constructor
  · simp [Ideal.ofList]
  · intro i hi
    exact False.elim (Nat.not_lt_zero i hi)

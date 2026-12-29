import Mathlib

/-!
# Class number problem for real quadratic fields
Problem ID: MATH-10338
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Algebraic_number_theory
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Polynomial

/-- A bundled field, so that fields can be collected in a finite set. -/
structure BundledField where
  /-- The underlying type. -/
  carrier : Type
  /-- Its field structure. -/
  [field : Field carrier]

attribute [instance] BundledField.field

/-- The quadratic polynomial `X² - d` over the rationals. -/
noncomputable def quadraticPoly (d : ℕ) : ℚ[X] := X ^ 2 - C (d : ℚ)

/-- There are infinitely many real quadratic fields with class number one: for every `N` there
are at least `N` square-free integers `d > 1` for which `X² - d` is irreducible and the field
`ℚ[X]/(X² - d)` has class number one. Distinct square-free `d > 1` give non-isomorphic fields. -/
def InfinitelyManyRealQuadraticClassNumberOne : Prop :=
  ∀ N : ℕ, ∃ s : Finset ℕ, N ≤ s.card ∧ ∀ d ∈ s, 1 < d ∧ Squarefree d ∧
    ∃ h : Irreducible (quadraticPoly d),
      haveI : Fact (Irreducible (quadraticPoly d)) := ⟨h⟩
      NumberField.classNumber (AdjoinRoot (quadraticPoly d)) = 1

/-- The class number of any number field is positive. -/
theorem classNumber_pos' (K : Type) [Field K] [NumberField K] : 0 < NumberField.classNumber K :=
  NumberField.classNumber_pos K

/-- The polynomial `X² - 2` is monic. -/
theorem quadraticPoly_monic (d : ℕ) : (quadraticPoly d).Monic := by
  unfold quadraticPoly
  exact monic_X_pow_sub_C _ (by norm_num)

/-- Every integer `d` is square-free or not, and 2 is square-free. -/
theorem squarefree_two : Squarefree (2 : ℕ) :=
  Nat.prime_two.squarefree

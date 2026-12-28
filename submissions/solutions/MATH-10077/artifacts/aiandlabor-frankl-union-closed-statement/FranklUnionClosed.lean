import Mathlib

/-!
# Frankl's union-closed sets conjecture (MATH-10077)

Catalog statement: Frankl's union-closed sets conjecture – for any family of sets closed
under sums there exists an element (of the underlying space) belonging to half or more of
the sets. ("Closed under sums" is a known corruption of "closed under unions"; the standard
statement quantifies over finite union-closed families other than the empty family.)

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Combinatorics>
  - Wikipedia, Union-closed sets conjecture:
    <https://en.wikipedia.org/wiki/Union-closed_sets_conjecture>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks small families.
  It does not settle the conjecture.
- **Note:** The family `{∅}` is union-closed and nonempty but has no element of its
  underlying space at all, so it is excluded, as is standard.
-/

/-- A finite family `F` of finite sets is union-closed if `A ∪ B ∈ F` whenever `A, B ∈ F`. -/
def IsUnionClosed {α : Type*} [DecidableEq α] (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F

/-- The number of members of `F` that contain `x`. -/
def frequency {α : Type*} [DecidableEq α] (F : Finset (Finset α)) (x : α) : ℕ :=
  (F.filter (fun S => x ∈ S)).card

/-- MATH-10077: every finite union-closed family other than `∅` and `{∅}` has an element
that belongs to at least half of its members. -/
def FranklUnionClosedConjecture : Prop :=
  ∀ (α : Type) [DecidableEq α] (F : Finset (Finset α)),
    F.Nonempty → F ≠ {∅} → IsUnionClosed F →
    ∃ x : α, F.card ≤ 2 * frequency F x

/-- The family `{∅, {0}}` over `Fin 1`. -/
def smallFamily : Finset (Finset (Fin 1)) :=
  {∅, {0}}

theorem smallFamily_unionClosed : IsUnionClosed smallFamily := by
  unfold IsUnionClosed smallFamily
  decide

theorem smallFamily_frequency : frequency smallFamily 0 = 1 := by
  decide

theorem smallFamily_card : smallFamily.card = 2 := by
  decide

/-- The power set of `{0, 1}` is union-closed, and `0` lies in half of its members. -/
def powerFamily : Finset (Finset (Fin 2)) :=
  Finset.univ

theorem powerFamily_unionClosed : IsUnionClosed powerFamily := by
  unfold IsUnionClosed powerFamily
  decide

theorem powerFamily_frequency : 2 * frequency powerFamily 0 = powerFamily.card := by
  decide

import Mathlib

/-!
# Finite lattice representation problem (MATH-10017)

Is every finite lattice isomorphic to the congruence lattice of some finite algebra?

An algebra is a set together with a family of finitary operations. A congruence is an
equivalence relation compatible with all the operations. The congruences, ordered by
inclusion, form a lattice.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and does not settle it.
-/

/-- A finite algebra: a finite carrier, and for each arity a finite set of operations. -/
structure FiniteAlgebra where
  carrier : Type
  [fintype : Fintype carrier]
  [decEq : DecidableEq carrier]
  ops : (n : ℕ) → Finset ((Fin n → carrier) → carrier)

attribute [instance] FiniteAlgebra.fintype FiniteAlgebra.decEq

/-- A congruence of a finite algebra: an equivalence relation compatible with every
operation of the algebra. -/
structure Congruence (A : FiniteAlgebra) where
  rel : A.carrier → A.carrier → Prop
  iseqv : Equivalence rel
  compat : ∀ n, ∀ f ∈ A.ops n, ∀ x y : Fin n → A.carrier, (∀ i, rel (x i) (y i)) → rel (f x) (f y)

/-- Congruences are ordered by inclusion of their relations. -/
instance (A : FiniteAlgebra) : PartialOrder (Congruence A) where
  le c d := ∀ x y, c.rel x y → d.rel x y
  le_refl _ _ _ h := h
  le_trans _ _ _ h1 h2 x y h := h2 x y (h1 x y h)
  le_antisymm c d h1 h2 := by
    cases c; cases d
    congr
    funext x y
    exact propext ⟨h1 x y, h2 x y⟩

/-- The finite lattice representation problem: every nonempty finite lattice is
order-isomorphic to the congruence lattice of some finite algebra. -/
def FiniteLatticeRepresentationProblem : Prop :=
  ∀ (L : Type) [Fintype L] [Nonempty L] [Lattice L],
    ∃ A : FiniteAlgebra, Nonempty (L ≃o Congruence A)

/-- The algebra on `Bool` with no operations. Its congruences are all equivalence
relations, namely equality and the total relation. -/
def boolNoOps : FiniteAlgebra where
  carrier := Bool
  ops := fun _ => ∅

/-- Equality is a congruence of `boolNoOps`. -/
def eqCong : Congruence boolNoOps where
  rel := (· = ·)
  iseqv := eq_equivalence
  compat := by
    intro n f hf
    exact absurd hf (Finset.notMem_empty f)

/-- The total relation is a congruence of `boolNoOps`. -/
def topCong : Congruence boolNoOps where
  rel := fun _ _ => True
  iseqv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  compat := by
    intro n f hf
    exact absurd hf (Finset.notMem_empty f)

/-- Every congruence of `boolNoOps` is equality or the total relation. -/
theorem boolNoOps_congruence_cases (c : Congruence boolNoOps) : c = eqCong ∨ c = topCong := by
  by_cases h : c.rel false true
  · right
    have hsym : c.rel true false := c.iseqv.symm h
    have hall : ∀ x y : Bool, c.rel x y := by
      intro x y
      cases x <;> cases y
      · exact c.iseqv.refl _
      · exact h
      · exact hsym
      · exact c.iseqv.refl _
    cases c with
    | mk rel iseqv compat =>
      simp only [topCong, Congruence.mk.injEq]
      funext x y
      exact propext ⟨fun _ => trivial, fun _ => hall x y⟩
  · left
    have hft : ¬ c.rel true false := fun hh => h (c.iseqv.symm hh)
    cases c with
    | mk rel iseqv compat =>
      simp only [eqCong, Congruence.mk.injEq]
      funext x y
      apply propext
      constructor
      · intro hr
        cases x <;> cases y
        · rfl
        · exact absurd hr h
        · exact absurd hr hft
        · rfl
      · intro hr
        subst hr
        exact iseqv.refl _

theorem topCong_rel_false_true : topCong.rel false true := trivial

theorem eqCong_not_rel_false_true : ¬ eqCong.rel false true := by simp [eqCong]

/-- `eqCong` is below `topCong`. -/
theorem eqCong_le_topCong : eqCong ≤ topCong := fun _ _ _ => trivial

/-- `topCong` is not below `eqCong`. -/
theorem topCong_not_le_eqCong : ¬ topCong ≤ eqCong := by
  intro h
  have := h false true trivial
  simp [eqCong] at this

open Classical in
/-- The two-element lattice `Bool` is order-isomorphic to the congruence lattice of
`boolNoOps`. -/
noncomputable def boolLatticeIso : Bool ≃o Congruence boolNoOps where
  toFun b := Bool.rec eqCong topCong b
  invFun c := @decide (c.rel false true) (Classical.propDecidable _)
  left_inv b := by
    cases b
    · exact decide_eq_false eqCong_not_rel_false_true
    · exact decide_eq_true topCong_rel_false_true
  right_inv c := by
    rcases boolNoOps_congruence_cases c with rfl | rfl
    · show Bool.rec eqCong topCong (@decide (eqCong.rel false true) _) = eqCong
      rw [decide_eq_false eqCong_not_rel_false_true]
    · show Bool.rec eqCong topCong (@decide (topCong.rel false true) _) = topCong
      rw [decide_eq_true topCong_rel_false_true]
  map_rel_iff' := by
    intro a b
    cases a <;> cases b
    · exact ⟨fun _ => Bool.false_le _, fun _ => le_refl _⟩
    · exact ⟨fun _ => Bool.false_le _, fun _ => eqCong_le_topCong⟩
    · exact ⟨fun h => absurd h topCong_not_le_eqCong, fun h => absurd h (by decide)⟩
    · exact ⟨fun _ => Bool.le_refl _, fun _ => le_refl _⟩

/-- The two-element lattice is the congruence lattice of a finite algebra, so it is
representable. -/
theorem bool_representable : Nonempty (Bool ≃o Congruence boolNoOps) := ⟨boolLatticeIso⟩

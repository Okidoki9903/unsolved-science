import Mathlib

/-!
# Babai's Problem (MATH-10201)
Source: https://en.wikipedia.org/wiki/Babai%27s_problem
Author: AIandLabor

Babai's original question whether every finite group has this invariance was answered negatively.
This file records the remaining classification problem for finite Babai invariant groups,
following Abdollahi and Zallaghi, where connection sets need not generate the group.
It is distinct from the catalog entry MATH-10526.

This is an open question; this file records the statement and does not settle it.
-/


/-- Connection sets admissible for Babai's problem: inverse-closed and not containing the identity. -/
def IsBabaiConnectionSet {G : Type} [Group G] (S : Finset G) : Prop :=
  (1 : G) ∉ S ∧ ∀ s ∈ S, s⁻¹ ∈ S

/-- Adjacency in the Cayley graph: x and y are adjacent when x⁻¹ * y belongs to S. -/
def babaiCayleyAdj {G : Type} [Group G] (S : Finset G) (x y : G) : Prop :=
  x⁻¹ * y ∈ S

/-- The set of sums over S of irreducible complex characters of degree ν. -/
def babaiCharacterSums (G : Type) [Group G] (S : Finset G) (ν : ℕ) : Set ℂ :=
  {z | ∃ ρ : Representation ℂ G (Fin ν → ℂ),
    Representation.IsIrreducible ρ ∧ z = ∑ s ∈ S, LinearMap.trace ℂ (Fin ν → ℂ) (ρ s)}

/-- A finite group is Babai invariant if isomorphic Cayley graphs have the same character-sum sets. -/
def IsBabaiInvariantGroup (G : Type) [Group G] : Prop :=
  ∀ S T : Finset G, IsBabaiConnectionSet S → IsBabaiConnectionSet T →
    (∃ e : G ≃ G, ∀ x y, babaiCayleyAdj S x y ↔ babaiCayleyAdj T (e x) (e y)) →
    ∀ ν : ℕ, 0 < ν → babaiCharacterSums G S ν = babaiCharacterSums G T ν

/-- A proposed classification P is correct if it describes exactly the finite Babai invariant groups. -/
def BabaiInvariantClassification (P : (G : Type) → [Group G] → Prop) : Prop :=
  ∀ (G : Type) [Group G] [Finite G], P G ↔ IsBabaiInvariantGroup G

/-- Empty and inverse conditions are part of an admissible connection set. -/
theorem babaiConnectionSet_one_not_mem {G : Type} [Group G] {S : Finset G}
    (h : IsBabaiConnectionSet S) : (1 : G) ∉ S := h.1

/-- An admissible Cayley adjacency relation is symmetric. -/
theorem babaiCayleyAdj_symm {G : Type} [Group G] {S : Finset G}
    (h : IsBabaiConnectionSet S) {x y : G} (hxy : babaiCayleyAdj S x y) :
    babaiCayleyAdj S y x := by
  have hi := h.2 _ hxy
  simpa [babaiCayleyAdj] using hi

/-- The empty set is always an admissible connection set. -/
theorem babai_empty_is_admissible {G : Type} [Group G] : IsBabaiConnectionSet (∅ : Finset G) := by
  simp [IsBabaiConnectionSet]

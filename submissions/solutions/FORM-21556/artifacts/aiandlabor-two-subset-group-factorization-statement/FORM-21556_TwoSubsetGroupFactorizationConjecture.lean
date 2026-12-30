import Mathlib

/-!
# Two-factor decompositions of finite groups (FORM-21556)

Problem ID: FORM-21556
Source: https://doi.org/10.1080/00927872.2021.1884254
Author: AIandLabor

Kourovka Notebook question 19.35 asks whether a finite group can be factored into subsets whose sizes realize any given factorization of the group order. The general statement is false for three or more factors. This file records the remaining case of two factors.

This is an open question; this file records the statement and does not settle it.
-/

/-- A finite type has a two-subset group factorization for the sizes `a` and `b` if there are subsets of those sizes whose products give every element. -/
def HasTwoSubsetFactorization (G : Type*) [Mul G] (a b : ℕ) : Prop :=
  ∃ A B : Finset G, A.card = a ∧ B.card = b ∧ ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g

/-- Every factorization of the order of a finite group into two positive integers is realized by a factorization of the group into two subsets. -/
def TwoSubsetGroupFactorizationConjecture : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] (a b : ℕ),
    Nat.card G = a * b → HasTwoSubsetFactorization G a b

/-- The trivial factorization using the identity and the whole group always exists. -/
theorem hasTwoSubsetFactorization_one (G : Type*) [Group G] [Fintype G] :
    HasTwoSubsetFactorization G 1 (Fintype.card G) := by
  classical
  refine ⟨{1}, Finset.univ, by simp, Finset.card_univ, ?_⟩
  intro g
  exact ⟨1, by simp, g, Finset.mem_univ _, one_mul g⟩

/-- Any two finite subsets whose product covers a finite group have cardinalities whose product is at least the order of the group. -/
theorem card_le_of_two_subsets_cover {G : Type*} [Mul G] [Fintype G]
    (A B : Finset G) (h : ∀ g : G, ∃ x ∈ A, ∃ y ∈ B, x * y = g) :
    Nat.card G ≤ A.card * B.card := by
  classical
  let f : A × B → G := fun p => (p.1 : G) * (p.2 : G)
  have hf : Function.Surjective f := by
    intro g
    obtain ⟨x, hx, y, hy, hxy⟩ := h g
    exact ⟨(⟨x, hx⟩, ⟨y, hy⟩), hxy⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod] using Fintype.card_le_of_surjective f hf

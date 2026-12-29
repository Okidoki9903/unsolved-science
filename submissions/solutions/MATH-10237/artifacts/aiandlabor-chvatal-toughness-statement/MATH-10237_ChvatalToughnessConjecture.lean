import Mathlib

/-!
# Chvátal's Toughness Conjecture
Problem ID: MATH-10237
Source: https://en.wikipedia.org/wiki/Toughness_(graph_theory)
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open SimpleGraph

/-- The number of connected components of the subgraph induced on the complement of `S`. -/
noncomputable def componentsAfterRemoval {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  Nat.card (G.induce ((S : Set (Fin n))ᶜ)).ConnectedComponent

/-- A finite simple graph `G` is `t`-tough if, for every vertex set `S` whose removal
disconnects the graph or leaves nothing, the number of remaining components is at most `|S| / t`. -/
def IsTTough {n : ℕ} (G : SimpleGraph (Fin n)) (t : ℝ) : Prop :=
  ∀ S : Finset (Fin n), ¬ (G.induce ((S : Set (Fin n))ᶜ)).Connected →
    (componentsAfterRemoval G S : ℝ) * t ≤ (S.card : ℝ)

/-- Chvátal's toughness conjecture states that there exists a constant `t > 0` such that
every `t`-tough graph on at least three vertices is Hamiltonian. -/
def ChvatalToughnessConjecture : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ n : ℕ, ∀ G : SimpleGraph (Fin n), 3 ≤ n → IsTTough G t → G.IsHamiltonian

/-- If a graph is `t`-tough and `0 ≤ t' ≤ t`, then it is also `t'`-tough. -/
theorem IsTTough_monotone {n : ℕ} {G : SimpleGraph (Fin n)} {t t' : ℝ}
    (_ht' : 0 ≤ t') (h : IsTTough G t) (h' : t' ≤ t) : IsTTough G t' := by
  intro S hS
  have h1 := h S hS
  have h2 : (componentsAfterRemoval G S : ℝ) * t' ≤ (componentsAfterRemoval G S : ℝ) * t :=
    mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg _)
  exact le_trans h2 h1

/-- The number of components after a removal is nonnegative, as a real number. -/
theorem componentsAfterRemoval_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    (0 : ℝ) ≤ (componentsAfterRemoval G S : ℝ) :=
  Nat.cast_nonneg _

/-- Removing no vertices leaves the components of the graph itself. -/
theorem componentsAfterRemoval_empty {n : ℕ} (G : SimpleGraph (Fin n)) :
    componentsAfterRemoval G ∅ =
      Nat.card (G.induce (((∅ : Finset (Fin n)) : Set (Fin n))ᶜ)).ConnectedComponent :=
  rfl

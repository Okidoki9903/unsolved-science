import Mathlib

/-!
# Reconstruction conjecture (MATH-10246)

Source: https://en.wikipedia.org/wiki/Reconstruction_conjecture  
Author: AIandLabor  

This is an open question; this file records the statement and does not settle it.
-/

/-- The reconstruction conjecture for undirected simple graphs on `Fin n` vertices.
The hypothesis `3 ≤ n` is required because the two‑vertex complete graph `K₂`
and its complement have the same deck. -/
def ReconstructionConjecture : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ G H : SimpleGraph (Fin n),
    (∃ σ : Fin n ≃ Fin n,
        ∀ v : Fin n,
          Nonempty ((G.induce ({v}ᶜ : Set (Fin n))) ≃g
                    (H.induce ({σ v}ᶜ : Set (Fin n)))) )
    → Nonempty (G ≃g H)

/-- An induced subgraph is isomorphic to the subgraph induced on the image of the vertex set
under a graph isomorphism. -/
def induceImageIso {n : ℕ} (G H : SimpleGraph (Fin n)) (e : G ≃g H) (s : Set (Fin n)) :
    (G.induce s) ≃g (H.induce (e '' s)) :=
  e.induce (e.toEquiv.bijOn_image)

/-- The vertex-deleted subgraph at `v` is taken over the complement of `{v}`. -/
theorem deleted_complement {n : ℕ} (v : Fin n) : ({v}ᶜ : Set (Fin n)) = {x | x ≠ v} := by
  ext x; simp

/-- Deleting a vertex leaves `n - 1` vertices. -/
theorem card_compl_singleton {n : ℕ} (v : Fin n) : Fintype.card ({v}ᶜ : Set (Fin n)) = n - 1 := by
  rw [Fintype.card_compl_set]
  simp

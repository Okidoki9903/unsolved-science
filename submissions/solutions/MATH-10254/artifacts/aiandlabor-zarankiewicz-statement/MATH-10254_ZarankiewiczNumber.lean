import Mathlib

/-!
# Zarankiewicz Problem
Problem ID: MATH-10254
Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Subgraphs
Author: AIandLabor
Status: This is an open question; this file records the statement and does not settle it.
-/

open Classical

/-- The edge set of a bipartite graph represented by relation E. -/
noncomputable def edgeSet (m n : ℕ) (E : Fin m → Fin n → Prop) : Finset (Fin m × Fin n) :=
  (Finset.univ : Finset (Fin m × Fin n)).filter (fun p => E p.1 p.2)

/-- The number of edges in the bipartite graph. -/
noncomputable def edges (m n : ℕ) (E : Fin m → Fin n → Prop) : ℕ := (edgeSet m n E).card

/-- Checks if the bipartite graph contains a K_{s,t} subgraph. -/
def containsKst (m n s t : ℕ) (E : Fin m → Fin n → Prop) : Prop :=
  ∃ A : Finset (Fin m), ∃ B : Finset (Fin n), A.card = s ∧ B.card = t ∧ ∀ a ∈ A, ∀ b ∈ B, E a b

/-- The Zarankiewicz number z(m, n, s, t) is the maximum number of edges in a K_{s,t}-free graph. -/
noncomputable def ZarankiewiczNumber (m n s t z : ℕ) : Prop :=
  (∃ E, ¬ containsKst m n s t E ∧ edges m n E = z) ∧ ∀ E, ¬ containsKst m n s t E → edges m n E ≤ z

/-- The empty relation has zero edges. -/
theorem empty_relation_zero_edges (m n : ℕ) : edges m n (fun _ _ => False) = 0 :=
  Finset.card_eq_zero.mpr (Finset.filter_false (Finset.univ : Finset (Fin m × Fin n)))

/-- The empty relation contains no K_{s,t} for positive s and t. -/
theorem empty_relation_no_kst (m n s t : ℕ) (hs : 0 < s) (ht : 0 < t) :
    ¬ containsKst m n s t (fun _ _ => False) := by
  rintro ⟨A, B, hA, hB, hE⟩
  rw [← hA] at hs
  have : ∃ a, a ∈ A := Finset.card_pos.mp hs
  obtain ⟨a, ha⟩ := this
  rw [← hB] at ht
  have : ∃ b, b ∈ B := Finset.card_pos.mp ht
  obtain ⟨b, hb⟩ := this
  exact hE a ha b hb

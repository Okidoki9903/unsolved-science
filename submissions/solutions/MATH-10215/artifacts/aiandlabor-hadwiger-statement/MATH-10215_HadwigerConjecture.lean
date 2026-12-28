import Mathlib

/-!
# The Hadwiger Conjecture (MATH-10215)

Formalization of Hadwiger's conjecture: every graph with no `K_t` minor is
`(t - 1)`-colorable.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Graph_coloring_and_labeling>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks a small
  fact about clique minors. It does not settle `HadwigerConjecture`.
- **Definition:** `G` has a `K_t` minor when there are `t` nonempty, pairwise
  disjoint branch sets, each inducing a connected subgraph, such that every two
  distinct branch sets are joined by an edge. This is the standard branch-set
  characterisation of minors.
-/

/-- `G` has the complete graph on `t` vertices as a minor, via branch sets. -/
def HasCliqueMinor {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ B : Fin t → Set V,
    (∀ i, (B i).Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    (∀ i, (G.induce (B i)).Connected) ∧
    (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v)

/-- Hadwiger's conjecture (MATH-10215): a finite graph with no `K_t` minor is
`(t - 1)`-colorable, for every `t ≥ 1`. -/
def HadwigerConjecture : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (t : ℕ), 1 ≤ t →
    ¬ HasCliqueMinor G t → G.Colorable (t - 1)

/-- A nonempty graph has a `K_1` minor (one singleton branch set). -/
theorem hasCliqueMinor_one {V : Type*} (G : SimpleGraph V) [Nonempty V] :
    HasCliqueMinor G 1 := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => {v}, ?_, ?_, ?_, ?_⟩
  · intro i; exact ⟨v, rfl⟩
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij
  · intro i
    have : Nonempty ({v} : Set V) := ⟨⟨v, rfl⟩⟩
    have : Subsingleton ({v} : Set V) := ⟨by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      simp only [Set.mem_singleton_iff] at ha hb
      subst ha; subst hb; rfl⟩
    exact SimpleGraph.Connected.of_subsingleton
  · intro i j hij; exact absurd (Subsingleton.elim i j) hij

/-- An edgeless graph on two vertices has no `K_2` minor. -/
theorem bot_fin_two_no_cliqueMinor_two : ¬ HasCliqueMinor (⊥ : SimpleGraph (Fin 2)) 2 := by
  rintro ⟨B, -, -, -, hadj⟩
  obtain ⟨u, -, v, -, h⟩ := hadj 0 1 (by decide)
  exact h

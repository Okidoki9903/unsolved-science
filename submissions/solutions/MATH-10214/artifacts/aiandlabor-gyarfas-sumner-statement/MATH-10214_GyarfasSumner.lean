import Mathlib

/-!
# The Gyárfás–Sumner Conjecture (MATH-10214)

Formalization of the conjecture that for every tree `T`, the graphs with no
induced subgraph isomorphic to `T` are χ-bounded.

- **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Graph_coloring_and_labeling>
- **Author:** AIandLabor
- **Status:** Open question. This file records the statement and checks a small
  fact about induced copies. It does not settle `GyarfasSumnerConjecture`.
- **Definition:** `H` is an induced subgraph of `G` when there is an injective map
  from the vertices of `H` to the vertices of `G` that preserves and reflects
  adjacency. A class is χ-bounded when the chromatic number is bounded by a
  function of the clique number.
-/

/-- `H` occurs as an induced subgraph of `G`. -/
def HasInducedCopy {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ a b, H.Adj a b ↔ G.Adj (f a) (f b)

/-- The Gyárfás–Sumner conjecture (MATH-10214): for every finite tree `T` there is
a function `f` such that every finite graph with no induced copy of `T` has
chromatic number at most `f` of its clique number. -/
def GyarfasSumnerConjecture : Prop :=
  ∀ (W : Type) [Fintype W] (T : SimpleGraph W), T.IsTree →
    ∃ f : ℕ → ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ¬ HasInducedCopy T G → G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞)

/-- Every graph has an induced copy of itself. -/
theorem hasInducedCopy_self {V : Type*} (G : SimpleGraph V) : HasInducedCopy G G :=
  ⟨id, Function.injective_id, fun _ _ => Iff.rfl⟩

/-- The one-vertex tree is an induced subgraph of every nonempty graph. -/
theorem hasInducedCopy_singleton {V : Type*} [Nonempty V] (G : SimpleGraph V) :
    HasInducedCopy (⊥ : SimpleGraph (Fin 1)) G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => v, ?_, ?_⟩
  · intro a b _; exact Subsingleton.elim a b
  · intro a b
    constructor
    · intro h; exact absurd h (by simp)
    · intro h
      have : a = b := Subsingleton.elim a b
      subst this
      exact absurd h (by simp)

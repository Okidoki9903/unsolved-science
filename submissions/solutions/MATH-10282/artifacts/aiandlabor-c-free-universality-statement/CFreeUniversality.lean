import Mathlib

/-!
# The universality problem for C-free graphs (MATH-10282)

Formalization of the universality problem for \`C\`-free graphs, as listed in the catalog:
"For which finite sets \`C\` of graphs does the class of \`C\`-free countable graphs have a universal
member under strong embeddings?"

Following Cherlin–Shelah, a graph \`G\` is \`C\`-free when it contains no member of \`C\` as a
(not necessarily induced) subgraph, i.e. no injective homomorphism from a member of \`C\`. A strong
embedding is an embedding as an induced subgraph. A countable \`C\`-free graph \`U\` is universal
under strong embeddings when every countable \`C\`-free graph is isomorphic to an induced subgraph
of \`U\`. Countable graphs are represented on the vertex set \`ℕ\`; finite graphs are included, since
isolated vertices may be added.

The problem is a classification problem, so the file defines the predicate
\`HasStronglyUniversalMember C\`, whose truth value for each finite set \`C\` is what the problem asks
to determine.

* **Sources:**
  - Wikipedia, List of unsolved problems in mathematics:
    <https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics>
  - G. Cherlin, S. Shelah, Universal graphs with a forbidden subtree, J. Combin. Theory Ser. B 97
    (2007): <https://arxiv.org/abs/math/0512218>
* **Author:** AIandLabor
* **Status:** Open problem. This file defines \`IsCFree\`, \`HasStronglyUniversalMember\` and
  \`UniversalityProblemCFreeGraphs\`, and proves that every graph is \`∅\`-free, that a strongly
  universal graph is itself \`C\`-free, and that strong universality passes to isomorphic graphs.
  It does not settle the problem.
-/

open SimpleGraph

/-- A finite graph, recorded together with its number of vertices. -/
abbrev FiniteGraph := Σ n : ℕ, SimpleGraph (Fin n)

/-- \`G\` is \`C\`-free: no member of \`C\` is contained in \`G\` as a subgraph. -/
def IsCFree (C : Finset FiniteGraph) (G : SimpleGraph ℕ) : Prop :=
  ∀ H ∈ C, ¬ H.2 ⊑ G

/-- The class of countable \`C\`-free graphs has a universal member under strong embeddings:
some countable \`C\`-free graph \`U\` contains every countable \`C\`-free graph as an induced
subgraph. -/
def HasStronglyUniversalMember (C : Finset FiniteGraph) : Prop :=
  ∃ U : SimpleGraph ℕ, IsCFree C U ∧ ∀ G : SimpleGraph ℕ, IsCFree C G → G ⊴ U

/-- The universality problem for \`C\`-free graphs (MATH-10282): determine for which finite sets
\`C\` of graphs the predicate \`HasStronglyUniversalMember C\` holds. The problem is recorded as the
predicate itself, evaluated on finite sets of finite graphs. -/
def UniversalityProblemCFreeGraphs (C : Finset FiniteGraph) : Prop :=
  HasStronglyUniversalMember C

/-! ### Sanity checks -/

/-- Every countable graph is \`∅\`-free. -/
theorem isCFree_empty (G : SimpleGraph ℕ) : IsCFree ∅ G := by
  intro H hH
  simp at hH

/-- A strongly universal member is itself \`C\`-free. -/
theorem isCFree_of_stronglyUniversal {C : Finset FiniteGraph} {U : SimpleGraph ℕ}
    (hU : IsCFree C U ∧ ∀ G : SimpleGraph ℕ, IsCFree C G → G ⊴ U) : IsCFree C U :=
  hU.1

/-- Every graph is contained in itself as an induced subgraph. -/
theorem isIndContained_self (G : SimpleGraph ℕ) : G ⊴ G :=
  ⟨RelEmbedding.refl _⟩

/-- If \`U\` is strongly universal for \`C\` and \`U'\` contains \`U\` as an induced subgraph and is
\`C\`-free, then \`U'\` is strongly universal for \`C\`. -/
theorem stronglyUniversal_of_isIndContained {C : Finset FiniteGraph} {U U' : SimpleGraph ℕ}
    (hU : IsCFree C U ∧ ∀ G : SimpleGraph ℕ, IsCFree C G → G ⊴ U)
    (hU' : IsCFree C U') (h : U ⊴ U') :
    IsCFree C U' ∧ ∀ G : SimpleGraph ℕ, IsCFree C G → G ⊴ U' := by
  refine ⟨hU', fun G hG => ?_⟩
  obtain ⟨f⟩ := hU.2 G hG
  obtain ⟨g⟩ := h
  exact ⟨g.comp f⟩

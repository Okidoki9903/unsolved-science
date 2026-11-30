# FORM-20388: Lean 4 formalization of a published answer (two witnesses)

**Catalogue entry.** G. T. Marimuthu, G. Kumar, *Solution to some open problems on E-super vertex
magic labeling of disconnected graphs*, Applied Mathematics and Computation 268 (2015) 657-663,
doi:10.1016/j.amc.2015.06.096.

## Problem

This is Problem 3 of I. D. Gray, J. A. MacDougall, *Vertex-magic labelings of regular graphs II*,
Discrete Math. 309 (2009) 5986-5999, Section 7. It is restated as Open problem 1 in Section 4 of the
entry. The question: can it be proven that the graphs (2t−1)C₃ ∪ C₄, or the graphs (2t)C₃ ∪ C₅, never
possess an E-super vertex magic labeling?

Let G be a finite simple graph with p vertices and q edges. A labeling f is an *E-super vertex magic
labeling* if:
- f is a bijection from V(G) ∪ E(G) onto {1, …, p+q};
- f(E(G)) = {1, …, q};
- every vertex u has the same weight f(u) + Σ_{v ∈ N(u)} f(uv), the magic constant k.

Gray and MacDougall call the same labelings *strong*: the largest labels go on the vertices.
C_n is the n-cycle, mG is m disjoint copies of G, and ∪ is disjoint union.

## Answer (published)

**No.** The claim of non-existence is false in both families.
- J. Holden, D. McQuillan, J. M. McQuillan, *A conjecture on strong magic labelings of 2-regular
  graphs*, Discrete Math. 309 (2009) 4130-4136, give labelings with the smallest labels on the
  vertices (their Theorems 2-3 and Corollary 1):
  - C₅ ∪ (2t)C₃ for every t ≥ 2;
  - C₄ ∪ (2t−1)C₃ for every t ≥ 3.
- For a regular graph the dual labeling x ↦ p+q+1−x turns these into E-super labelings (their
  Lemma 1).
- Marimuthu and Kumar use these two facts and state the result in Section 4: (2t−1)C₃ ∪ C₄ is E-super
  vertex magic except for t = 1, 2, and (2t)C₃ ∪ C₅ except for t = 1.
- Gray's exhaustive computer search (Gray-MacDougall, Table 1) found no such labeling for
  C₃ ∪ C₄, 3C₃ ∪ C₄ and 2C₃ ∪ C₅.

**Credit.** The result is published and not new. The question is due to Gray and MacDougall, the
constructions to Holden, McQuillan and McQuillan, and the E-super restatement and answer to
Marimuthu and Kumar. This package only formalizes the answer, through two members of the families.

## What `ESuperMagicCycleUnions.lean` proves

The file compiles with Lean 4.33.1 and Mathlib v4.33.1, with zero errors and zero warnings. It uses
only the axioms propext, Classical.choice and Quot.sound.

- **Definitions** (for any finite simple graph, as a Mathlib `SimpleGraph`):
  - `weight`: f(u) + Σ_{v ∈ N(u)} f(uv).
  - `IsESuperVML G fv fe k`: the total labeling on `V ⊕ E(G)` is injective with range {1, …, p+q},
    the edge labels fill {1, …, q}, and every weight is k.
  - `IsESuperVertexMagic G`: such a labeling exists.
- **Graphs:**
  - `copies m H` is m disjoint copies of H (the box product of the edgeless graph on `Fin m`
    with H), and `copies_adj` spells out its adjacency.
  - `famC4 t` is `copies (2t−1) (cycleGraph 3) ⊕g cycleGraph 4`, that is (2t−1)C₃ ∪ C₄.
  - `famC5 t` is `copies (2t) (cycleGraph 3) ⊕g cycleGraph 5`, that is (2t)C₃ ∪ C₅.
- **`of_succ`** (a general proved lemma): take a graph whose edges are exactly the pairs {u, σu} for
  an injective σ with σσu ≠ u. A table with injective vertex labels in {n+1, …, 2n}, injective edge
  labels in {1, …, n} and constant vertex sums gives an E-super vertex magic labeling.
- **`union_adj`, `succ_injective`, `succ_succ_ne`:** the successor map of mC₃ ∪ C_k satisfies those
  hypotheses.
- **`famC5_two_magic`:** an explicit labeling of 4C₃ ∪ C₅ (t = 2) with magic constant 44.
- **`famC4_three_magic`:** an explicit labeling of 5C₃ ∪ C₄ (t = 3) with magic constant 49.
- In both witnesses the table conditions are checked by `decide`. They are the duals of the
  Holden-McQuillan-McQuillan labelings at t = 2 (Corollary 1) and t = 3 (the Theorem 3
  construction). `check_witnesses.py` recomputes them.
- **`answer`:** `(¬ ∀ t ≥ 1, ¬ IsESuperVertexMagic (famC4 t)) ∧ (¬ ∀ t ≥ 1, ¬ IsESuperVertexMagic (famC5 t))`.

## Not formalized

- The existence for **every** t ≥ 3, respectively every t ≥ 2. That would need the Kotzig-array
  Lemmas 2 and 4 of Holden-McQuillan-McQuillan.
- The non-existence for C₃ ∪ C₄, 3C₃ ∪ C₄ and 2C₃ ∪ C₅, and the duality lemma. Duality was used only
  outside Lean, to produce the witnesses.
- The other results of the entry, such as its Theorems 5.1 and 6.1.
- This is **not** a formalization of the entry's Theorem 4.1, whose full statement was not readable.

## Reading choices and limits

- t ranges over positive integers. "Never possess" is read as non-existence for every member of
  each family. `answer` refutes it for each family separately, which also refutes it for the union
  of the two families.
- Labels are given as `fv : V → ℕ` and `fe : Sym2 V → ℕ`. Only the values of `fe` on edges enter the
  definition.
- Only the publisher's preview of the entry was readable (abstract, introduction, first lines of each
  section). The problem and the mathematics behind the answer were read in full in the two
  open-archive Discrete Mathematics papers above.
- Not compiled with the site's Lean 4.36.0 / Mathlib v4.36.0, which is not installed here. The proofs
  use stable lemma names, `omega`, short `simp only` calls, and `decide` on small finite tables.

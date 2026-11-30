# FORM-20413: Lean 4 formalization of the published answer to Problem 4 (PARTIAL)

**Scope: PARTIAL.** Formalized: the complete answer to **Problem 4** (Proposition 4): over graphs of order n,
SO3 ≤ π n (n−1)²/√2 and SO4 ≤ π n (n−1)³/4, each with equality iff G is the complete graph K_n. **Not formalized:**
Problem 2 (maximum of SO4 over trees; the paper uses a forgotten-index result from Li-Zhao, not proved there),
Propositions 1-3 (extremal trees for SO5, SO6, SO4), Lemmas 1-3, and the partial solutions to Problems 1 and 3.
Published result; no novelty is claimed.

## The problem and the answer
Tang, Li and Deng asked (Problem 4) for the maximum values of SO3 and SO4 over connected graphs of order n.
Ali, Milovanović, Albalahi, Alanazi and Hamza, MATCH 90 (2023) 505-512, Proposition 4, answer: K_n uniquely, with
values π n (n−1)²/√2 and π n (n−1)³/4. Credit to these authors.

## What `Form20413.lean` proves (`import Mathlib` only; no `sorry`; `#print axioms` on `SO3_max`, `SO4_max` gave
only `propext`, `Classical.choice`, `Quot.sound`; 10 lemmas/theorems, 1 `example`)
- `SO3`, `SO4` for a `SimpleGraph V` on a `Fintype V`: `edgeSum G f = (1/2) Σ_u Σ_v [Adj u v] f (deg u) (deg v)`
  (each edge counted once), `term a b = (a² + b²)/(a + b)`.
- `SO3_max G : SO3 G ≤ π n (n−1)²/√2 ∧ (SO3 G = π n (n−1)²/√2 ↔ G = ⊤)`, with `n = Fintype.card V`.
- `SO4_max G : SO4 G ≤ π n (n−1)³/4 ∧ (SO4 G = π n (n−1)³/4 ↔ G = ⊤)`.
- Helpers `term_le`, `term_eq`, `edgeSum_bound`, `edgeSum_top`, `degree_top`, `degree_eq_top`, `degree_le`,
  `sum_adj_eq_degree`. The `example` instantiates the equality case for `⊤ : SimpleGraph (Fin 3)`.

## Reading choices and differences
- The sum over edges is written as half the sum over ordered adjacent pairs (equivalent; avoids `Sym2` sums).
- Connectedness is not assumed (the statements hold for all graphs of order n, hence for connected ones; the
  hypotheses of the paper, connected graph of order n, are a special case).
- Proof differs from the paper: instead of Lemma 4 with Δ, each edge term is bounded by n−1 (since d ≤ n−1), the
  number of ordered adjacent pairs by n(n−1), and equality forces all degrees n−1.
- n ≤ 1 (no edges) is handled separately; there both sides are 0 and every graph is ⊤.

## Limits
Compiled with Lean 4.33.1 / Mathlib (not 4.36). Spec audit PR #941 (unbowedgod) exists for this entry.

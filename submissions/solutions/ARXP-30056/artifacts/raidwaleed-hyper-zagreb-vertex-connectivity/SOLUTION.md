# ARXP-30056: Lean 4 formalization of Theorem 2.5 of Das and Bera (hyper-Zagreb index, vertex connectivity)

**Source and credit.** K. C. Das and J. Bera, *Resolving Open Problems on the Hyper-Zagreb Index
and its Chemical Applications*, arXiv:2605.00044v1 [physics.chem-ph], 29 April 2026
(http://arxiv.org/abs/2605.00044v1). All mathematics here is theirs and is published. This package
only checks their theorems in Lean. It claims no new result.

## Problem and answer

`HM(G) = Σ_{uv ∈ E(G)} (d_u + d_v)^2`. On p. 3 the paper restates an open problem of Hayat et al.
(Alexandria Eng. J. 80 (2023) 259-268). Find sharp bounds on `HM` for graphs with a given vertex
connectivity or a given edge connectivity, and characterize the extremal graphs. For the upper
bound, the paper's answer is Theorem 2.5 (vertex connectivity) and Theorem 2.6 (edge connectivity).

**Theorem 2.5, formalized here:** if `G` has order `n` and vertex connectivity `k`, then
`HM(G) ≤ 4 C(k,2)(n−1)^2 + 4 C(n−k−1,2)(n−2)^2 + k(n−k−1)(2n−3)^2 + k(n+k−1)^2`,
with equality iff `G ≅ (K_1 ∪ K_{n−k−1}) ∨ K_k`.

## What `HyperZagreb.lean` proves (namespace `ARXP30056`)

- **Definitions.**
  - `hyperZagreb G`: the sum over `G.edgeFinset` of `(deg u + deg v)^2`.
  - `IsKVertexConnected G k`: `k < |V|`, and `G.induce Xᶜ` is connected whenever `#X < k`.
  - `HasVertexConnectivity G k`: `k`-connected and not `(k+1)`-connected.
    `hasVertexConnectivity_iff_isGreatest` shows this means `k` is the largest such number.
  - `IsExtremalConn G k`: there are `w` and `S` with `#S = k`, `w ∉ S`, `w` adjacent exactly to
    `S`, and all other pairs of distinct vertices adjacent. This is `G ≅ (K_1 ∪ K_{n−k−1}) ∨ K_k`
    written on `G`'s own vertex set.
- **`theorem_2_5`.** Let `G` be a graph with `Fintype.card V = n` and `HasVertexConnectivity G k`.
  Then `(HM(G) : ℤ)` is at most the bound above, written with `Nat.choose`. Equality holds iff
  `IsExtremalConn G k`. This covers every `n ≥ 1` and `0 ≤ k ≤ n − 1`, including disconnected
  graphs (`k = 0`) and the complete graph (`k = n − 1`).
- **`theorem_2_5_sharp`.** Every `(K_1 ∪ K_{n−k−1}) ∨ K_k` has vertex connectivity exactly `k` and
  attains the bound, so the bound is the exact maximum.
- **`hasVertexConnectivity_top`.** The convention `κ(K_n) = n − 1` for `n ≥ 1`.
- **`lemma_2_1`, `lemma_2_1_i`, `lemma_2_1_ii`.** `HM` strictly increases along a proper
  spanning supergraph; in particular, deleting an edge lowers `HM` and adding one raises it.
- **`theorem_2_2`, `theorem_2_2_sharp`** (additional result). For independence number `β`,
  `HM(G) ≤ 2(n−β)(n−β−1)(n−1)^2 + β(n−β)(2n−β−1)^2`, with equality iff `G` is a complete split graph
  with independent part of size `β`. The bound is attained for every `1 ≤ β ≤ n`.

**Proof route for Theorem 2.5.**
- If `k < n − 1`, there is a set `S` of `k` vertices whose removal disconnects `G` (`exists_cut`).
  Split the rest into `A` (one side) and `B`. Then `G ≤ (K_A ∪ K_B) ∨ K_S`.
- Twice the `HM` of that graph is an explicit polynomial `Phi n a b` (`hyperZagreb_joinGraph`).
- `Phi n 1 (a+b−1) − Phi n a b = 2(a−1)(b−1)·P` with `P ≥ 0`, and `P > 0` when `a, b ≥ 2`. So the
  maximum is at `a = 1` or `b = 1`, where it equals twice the printed bound.
- Equality forces `G` to be that graph, by `lemma_2_1`, with `a = 1` or `b = 1`.
- If `k = n − 1`, the comparison graph is `K_n` itself.

This replaces the paper's one-step shifting argument (Claim 2) with a closed-form identity. Claim 2's
first expansion and its final value `2(k_1−1)(6k+8k_1−7)` in the case `k_2 = k_1` were re-derived by
hand. The intermediate inequalities were not all re-checked, and the Lean proof does not use them.
One gap in the printed proof (p. 8): it starts from a vertex cut of size `k`, which does not exist
for a complete graph (`k = n − 1`). The statement is still true there, with bound
`HM(K_n) = 2n(n−1)^3` and extremal graph `K_n`, and the Lean proof treats that case separately.

## Reading choices

- **Vertex connectivity.** The paper does not define it, so the standard (Diestel) definition is
  used, with `κ(K_n) = n − 1`.
- **`SP(n, β)`.** It is printed (LaTeX source) as `\overline{K_β ∨ (n−β)K_1}`, with the overline over
  the whole join. Read literally, that graph is disconnected and does not match Theorem 2.2's
  bound. The bound's two terms determine the intended complete split graph.
- **"`G ≅ …`".** The isomorphism statements are rendered as structural descriptions on `G`'s own
  vertex set, `IsExtremalConn` and `G = splitGraph I`. On `n` vertices these are equivalent to
  isomorphism with the named graph.
- **Integer statements.** Bounds are stated in `ℤ`. In Theorem 2.5, `n − k − 1` inside `Nat.choose`
  is a genuine natural number because `k ≤ n − 1`.
- **Compilation.** The file compiles with no errors and no warnings on Lean 4.33.1 / Mathlib v4.33.1.
  Its declarations use only `propext`, `Classical.choice` and `Quot.sound`. It has not been compiled
  on the site's Lean/Mathlib v4.36.0.

## Not formalized

- **Theorem 2.6** (edge connectivity). The paper derives it from Theorem 2.5 using Whitney's
  inequality `κ(G) ≤ κ'(G)`, which is not in Mathlib, and the monotonicity of the bound in `k`.
- Theorem 2.3 (chromatic number) and Theorem 2.4 (number of leaves `p`, i.e. vertices of degree 1).
  Side note on 2.4: at `p = n − 2` the claimed extremal graph is the star, which has `n − 1` leaves.
  An exhaustive search with `n ≤ 6` finds the bound holds but is not attained there (for example
  `n = 4`, `p = 2`: maximum 34, bound 48).
- The minimum problem, which the paper leaves open, and Sections 3-4 (QSPR regressions, degeneracy).

Consistency with the merged spec audit (https://github.com/Okidoki9903/unsolved-science/pull/495):
the star value `(n − 1)n^2` it reports as the tree maximum is Theorem 2.2's bound at `β = n − 1`.

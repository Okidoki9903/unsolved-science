# Minimum hyper-Zagreb index of connected graphs with given vertex- or edge-connectivity

Problem id: ARXP-30056. Source: K. C. Das, J. Bera, "Resolving Open Problems on the Hyper-Zagreb Index and
its Chemical Applications", arXiv:2605.00044v1.

## 1. Which problem is addressed (scope)

The catalog statement of ARXP-30056 is the truncated abstract of the source paper and names no target
(already noted in the merged spec audit `ARXP-30056/jakeybakeypants-spec-audit-hyper-zagreb-tree-extremes`).
The source paper determines the **maximum** of HM for fixed vertex-/edge-connectivity and states in its
conclusion what is left open:

> determining the minimum HM index and characterizing the minimal graphs among connected graphs with fixed
> order and given vertex or edge connectivity remain open problems.

This document settles exactly that problem (the lower-bound half of Problem 1 of Hayat et al. 2023), for
every order n and every connectivity k, with the full list of extremal graphs. It does **not** address the
second problem quoted in the paper (prescribed diameter or matching number).

Notation: G is a finite simple graph with n vertices, m edges, degrees d_v, minimum degree δ;
HM(G) = Σ_{uv∈E(G)} (d_u + d_v)²; κ(G) is the vertex-connectivity (κ(K_n) = n−1), λ(G) the
edge-connectivity. Whitney's inequality: κ(G) ≤ λ(G) ≤ δ(G).

## 2. Result

**Theorem.** Let G be a connected graph of order n ≥ 2 with κ(G) = k (so 1 ≤ k ≤ n−1). Then

| case | minimum of HM | graphs attaining it |
|---|---|---|
| k = 1, n = 2 | 4 | K_2 |
| k = 1, n ≥ 3 | 16n − 30 | only the path P_n |
| k ≥ 2, nk even | 2nk³ | exactly the k-regular graphs with κ = k |
| k ≥ 3, nk odd | 2nk³ + (2k+1)(3k+1) | exactly the graphs with κ = k and degree sequence (k+1, k, …, k) |

In every case the extremal class is non-empty (for k ≥ 2 it contains the Harary graph H_{k,n}), so the
bounds are sharp for all admissible (n, k). The same statement holds verbatim with λ in place of κ.
For k = 2 the extremal graph is unique: the cycle C_n, with HM = 16n.

## 3. Proof

### Lemma 1 (identity and master inequality)
Let k ≥ 1 be an integer and G a graph with δ(G) ≥ k. Put x_v = d_v − k ≥ 0 and X = Σ_v x_v = 2m − nk. Then

    HM(G) = 2nk³ + 6k²X + 5k Σ_v x_v² + Σ_v x_v³ + 2 Σ_{uv∈E} x_u x_v  ≥  2nk³ + (6k² + 5k + 1) X,

with equality iff every x_v ∈ {0,1} and no edge joins two vertices with x_v = 1.

*Proof.* For an edge uv, (d_u + d_v)² = 4k² + 4k(x_u + x_v) + x_u² + x_v² + 2x_u x_v. Sum over the edges:
- Σ_{uv} 4k² = 4k² m = 2k²(nk + X) = 2nk³ + 2k²X;
- Σ_{uv} (x_u + x_v) = Σ_v d_v x_v = Σ_v (k + x_v) x_v = kX + Σ x_v², contributing 4k²X + 4k Σ x_v²;
- Σ_{uv} (x_u² + x_v²) = Σ_v d_v x_v² = k Σ x_v² + Σ x_v³.

This gives the identity. For non-negative integers x² ≥ x and x³ ≥ x, with equality iff x ∈ {0,1}, and
x_u x_v ≥ 0; since k ≥ 1 the inequality and its equality case follow. ∎

### Case k ≥ 2
Let κ(G) = k or λ(G) = k. By Whitney's inequality δ(G) ≥ k, so Lemma 1 applies with X ≥ 0.

*nk even.* HM(G) ≥ 2nk³, and equality forces X = 0, i.e. G is k-regular; conversely every k-regular
graph has HM = (nk/2)(2k)² = 2nk³.

*nk odd.* Σ_v d_v = nk + X is even, hence X is odd and X ≥ 1. Therefore
HM(G) ≥ 2nk³ + 6k² + 5k + 1 = 2nk³ + (2k+1)(3k+1). Equality forces X = 1, i.e. exactly one vertex of degree
k+1 and all others of degree k; conversely such a graph satisfies the equality conditions of Lemma 1
(a single vertex with x_v = 1 has no neighbour with x = 1).

*Sharpness.* Harary's graph H_{k,n} (2 ≤ k < n) is k-connected and has ⌈nk/2⌉ edges
(F. Harary, Proc. Natl. Acad. Sci. USA 48 (1962) 1142–1146; D. B. West, Introduction to Graph Theory,
2nd ed., Thm 4.1.5). Its minimum degree is therefore k, so κ = λ = k by Whitney's inequality, and its
degree sequence is (k, …, k) for nk even and (k+1, k, …, k) for nk odd. Hence H_{k,n} attains the bound
for both the vertex and the edge version. (Checked by exact computation for all 2 ≤ k < n ≤ 18, see §4.) ∎

### Case k = 1
For n = 2 the only connected graph is K_2 with HM = 4. Let n ≥ 3. We show that **every** connected graph
G of order n satisfies HM(G) ≥ 16n − 30 with equality iff G ≅ P_n; since κ(P_n) = λ(P_n) = 1, this settles
k = 1 for both versions.

Let p be the number of leaves (degree-1 vertices). Because G is connected and n ≥ 3, no edge joins two
leaves, so there are exactly p pendant edges, each joining a leaf to a non-leaf. For a non-leaf v put
e_v = d_v − 2 ≥ 0 and let ℓ_v be its number of leaf neighbours.
- pendant edge at v: (1 + d_v)² = 9 + 6e_v + e_v²;
- non-pendant edge uv: (d_u + d_v)² = (4 + e_u + e_v)² ≥ 16 + 8(e_u + e_v) + e_u² + e_v².

Summing, and using ℓ_v ≤ d_v,

    HM(G) ≥ 9p + 16(m − p) + Σ_v [ ℓ_v(6e_v + e_v²) + (d_v − ℓ_v)(8e_v + e_v²) ]
          ≥ 16m − 7p + Σ_v d_v(6e_v + e_v²) = 16m − 7p + Σ_v (e_v + 2)(e_v + 6) e_v ≥ 16m − 7p + 21 Σ_v e_v,

because (e+2)(e+6) ≥ 21 for every integer e ≥ 1. Since Σ_{non-leaves} e_v = Σ_{all v} (d_v − 2) + p = 2m − 2n + p,

    HM(G) ≥ 58m − 42n + 14p.                                                   (*)

If m ≥ n, (*) gives HM(G) ≥ 16n + 14p > 16n − 30. If m = n − 1, G is a tree, so p ≥ 2 and (*) gives
HM(G) ≥ 58(n−1) − 42n + 28 = 16n − 30; equality forces p = 2, i.e. G = P_n, and
HM(P_n) = 2·3² + (n−3)·4² = 16n − 30. ∎

Remark. The formula of the general case does not extend to k = 1 because no connected graph with n ≥ 4
has degree sequence (1, …, 1) or (2, 1, …, 1); connectedness forces m ≥ n − 1, which is what (*) exploits.

By-product. For every graph with minimum degree δ ≥ 1: HM(G) ≥ 2nδ³ + (6δ² + 5δ + 1)(2m − nδ).

## 4. Exact machine verification (integers only, no floating point)

Script: `hm_min_connectivity_verify.py` (Python ≥ 3.10, standard library only).
Run: `python hm_min_connectivity_verify.py --max-n 9 --harary-n 18` (about 2 minutes; `--max-n 8` takes seconds).

Results of the run with `--max-n 9 --harary-n 18`:
- All graphs up to isomorphism for n ≤ 9 were generated; the counts
  1, 2, 4, 11, 34, 156, 1044, 12346, 274668 equal OEIS A000088. 273192 connected graphs (n ≥ 2) were analysed.
- κ and λ were computed exactly for each graph (vertex-subset removal; exhaustive edge cuts). For each of the
  72 admissible triples (version, n, k) with 2 ≤ n ≤ 9 the minimum found equals the formula above, and the set
  of minimisers coincides with the set of graphs of connectivity k having the stated degree sequence: 72/72 agree.
- Lemma 1 was checked on every enumerated graph for every 1 ≤ k ≤ δ: 584816 checks, 0 failures.
  Inequality (*) was checked on every connected graph with n ≥ 3: 273191 checks, 0 failures.
- Harary graphs H_{k,n}, 2 ≤ k < n ≤ 18: κ = k (no k−1 vertices disconnect), λ = k (max-flow), stated degree
  sequence and HM equal to the formula: 136 graphs, 0 failures.
- Random graphs with 10 ≤ n ≤ 40: 167388 (graph, k) checks of Lemma 1, 0 failures.

Minimum of HM found by exhaustive search (in brackets: number of minimisers for the κ-version / λ-version):

| n \ k | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
|---|---|---|---|---|---|---|---|---|
| 2 | 4 (1/1) | – | – | – | – | – | – | – |
| 3 | 18 (1/1) | 48 (1/1) | – | – | – | – | – | – |
| 4 | 34 (1/1) | 64 (1/1) | 216 (1/1) | – | – | – | – | – |
| 5 | 50 (1/1) | 80 (1/1) | 340 (1/1) | 640 (1/1) | – | – | – | – |
| 6 | 66 (1/1) | 96 (1/1) | 324 (2/2) | 768 (1/1) | 1500 (1/1) | – | – | – |
| 7 | 82 (1/1) | 112 (1/1) | 448 (3/4) | 896 (1/2) | 1926 (1/1) | 3024 (1/1) | – | – |
| 8 | 98 (1/1) | 128 (1/1) | 432 (4/4) | 1024 (5/6) | 2000 (2/3) | 3456 (1/1) | 5488 (1/1) | – |
| 9 | 114 (1/1) | 144 (1/1) | 556 (19/22) | 1152 (12/16) | 2426 (14/20) | 3888 (3/4) | 6504 (1/1) | 9216 (1/1) |

Independent cross-check (not part of the script): κ, λ, HM, independence number and the canonical form were
compared with networkx 3.6.1 on 4000 random graphs with n ≤ 9 (0 mismatches), and 76 further Harary graphs
with 19 ≤ n ≤ 40 were confirmed to have κ = λ = k with networkx.

The enumeration is a falsification test and a check of the algebra; the result for all n rests on the proof in §3.

## 5. Supplementary finding on the source paper's maximum theorems

The same enumeration was compared with the five maximum theorems of arXiv:2605.00044v1 for n ≤ 9.
The theorems for independence number, chromatic number, vertex-connectivity and edge-connectivity agree with
the exhaustive data in every case (bound attained, unique maximiser equal to the stated graph).

The theorem for graphs with p ≤ n − 2 leaves ("HM ≤ … with equality iff G ≅ K_{n,p}", the pineapple graph)
is incorrect in the boundary case **p = n − 2**: K_{n,n−2} is K_2 with n−2 pendant vertices at one end, i.e. the
star K_{1,n−1}, which has n − 1 leaves. The bound still holds but is not attained. For connected graphs with
exactly n − 2 leaves (n ≥ 4) the two non-leaf vertices are adjacent and carry a and b = n − 2 − a leaves
(a, b ≥ 1), so HM = a(a+2)² + b(b+2)² + n², which is maximised only at {a, b} = {n−3, 1}:

    max HM = (n−3)(n−1)² + n² + 9   (double star S(n−3, 1)),

compared with the paper's (n−1)n². Exhaustive values (true maximum / paper's bound):
n=4: 34/48, n=5: 66/100, n=6: 120/180, n=7: 202/294, n=8: 318/448, n=9: 474/648 (the same maxima are found
when disconnected graphs are allowed). The statement is correct for p ≤ n − 3 in the tested range.
(Also degenerate: n = 2, p = 0.)

## 6. Limitations

- No Lean/Coq formalisation is included (no Lean toolchain was available in the working environment). The
  proof is elementary and short; the algebraic core is Lemma 1 and inequality (*).
- Sharpness for all n uses Harary's theorem (cited); it is machine-checked here only for n ≤ 18 (and by
  networkx samples up to n = 40).
- Whether this is the target the catalog entry intends is for a maintainer to decide (see §1).

## References
- K. C. Das, J. Bera, arXiv:2605.00044v1 (2026).
- S. Hayat, M. A. Khan, A. Khan, H. Jamil, M. Y. H. Malik, Extremal hyper-Zagreb index of trees of given segments
  with applications to regression modeling in QSPR studies, Alexandria Eng. J. 80 (2023) 259–268.
- F. Harary, The maximum connectivity of a graph, Proc. Natl. Acad. Sci. USA 48 (1962) 1142–1146.
- D. B. West, Introduction to Graph Theory, 2nd ed., Prentice Hall, 2001 (Thm 4.1.5 Harary graphs; Thm 4.1.9 Whitney).

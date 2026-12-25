# PHYS-0001: A logarithmic distance obstruction for 2-by-4 lifted products with a connected color deletion

## Scope and relationship to prior work

We tested the normalized monomial 2-by-4 lifted-product CSS family using commuting regular left and right actions of a finite group. The general lifted product is due to [Panteleev and Kalachev](https://arxiv.org/abs/2111.03654). The project already has a [Lean weight-and-rate proof](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/PHYS-0001/swordtm-lean-lp24-family-css-weight6-rate.json) and [a small-group distance screen](https://github.com/Okidoki9903/unsolved-science/pull/2915), which identified factor graph cycles as candidate logicals, with nontriviality tested empirically. This follow-up gives a sufficient condition proving nontriviality for **every** simple cycle in the opposite factor, and a resulting asymptotic obstruction in that class. It also checks this condition and produces explicit binary witnesses on larger groups.

## Construction and proof

Write (N=|G|), with columns numbered 0 through 3 in both factors. Normalize each top entry to identity and write the lower entries as (a_i) for A and (b_j) for B. In the bit/check incidence convention used by the scripts, the graph of A has two vertex copies of G, with an edge ((i,g)) from ((0,g)) to ((1,a_i g)). The graph of B has edge ((j,g)) from ((0,g)) to ((1,g b_j)). Edge color is its column index. Parallel edges are allowed and count as two-edge cycles. The commuting actions define the lift on (16N) variable-variable (VV) and (4N) check-check qubits, with (8N) checks of each type, all of weight six. In the binary checks, a VV qubit ((i,j,g)) has its X syndrome at the two endpoints of the corresponding A edge, with (j) fixed; its Z syndrome is the two endpoints of its B edge, with (i) fixed. The extra check-check qubits use the transposed incidences; left and right multiplication commute, so the CSS checks commute. Counting check rows gives $k\ge 4N$ without any assumption about dependent rows.

**Claim.** If deleting all edges of some color c leaves B connected, then $d_Z\le\operatorname{girth}(A)$.

Take a shortest simple cycle C in A and put a Z operator on its VV qubits ((i,c,g)). This has zero X syndrome since each vertex of C has even degree. Pick one edge code (i*,g*) of C. The B edge ((c,g_*)) has endpoints connected by a simple path in B without color c. Together they form a cycle D with exactly one edge of color c, including when the path is a single parallel edge. Put an X operator on the VV qubits ((i_*,j,g)) of D, which gives zero Z syndrome. The two supports intersect exactly at ((i_*,c,g_*)). Thus each anticommutes with a zero-syndrome opposite-type operator, so neither is a stabilizer. The same argument with the factors exchanged gives $d_X\le\operatorname{girth}(B)$ if A has a connected color deletion. In fact connectivity can be weakened to the chosen opposite edge having endpoints connected after the deletion; connectivity is an easy uniform condition.

When A has girth larger than 2r, a radius-r ball is a tree (there are no edges within its outer layer since A is bipartite). A is 4-regular, so this tree has $1+4(1+3+\cdots+3^{r-1})=2\cdot 3^r-1$ vertices, at most 2N. Thus for the first r with $2\cdot 3^r-1>2N$, the girth is at most 2r. Consequently any unbounded family in which at least one factor has a connected color deletion has quantum $d=O(\log n)$, not $\Omega(\sqrt n)$. This condition can be tested on the graphs of 2N vertices without building the quantum check matrices. With one retained identity color, having two retained nonidentity labels generate G suffices for connectedness.

## Replay

```sh
python verify.py
python screen.py > /tmp/rectangular-certificates.json
cmp /tmp/rectangular-certificates.json certificates.json
```

Both run on Python 3.10+ with no external packages. The fixed seed produced 6 qualifying pairs per group, from the first 6 draws per group; these are 24 distinct ordered label pairs, not a census or a statement about equivalence. The two programs build the checks by different routes and eliminate GF(2) rows in opposite pivot orders. The verifier directly checks CSS commutation, every check's weight, exact rank, two anticommuting pairs per code, and zero syndromes on the full check supports. It does not use the graph search. The exact (n,k) are ((1200,246),(3360,678),(13200,2646),(21840,4374)). In the 24 codes, the smallest archived X or Z logical had weight 4 in 21 cases, 6 in two, and 8 in one. These are **upper bounds**, not exact distances. The result does not rule out 2-by-4 lifts not satisfying the condition, other lift architectures, or establish a circuit-noise threshold. There is no circuit simulation in this study.

# A graph-isomorphism control that defeats fixed-dimensional refinement

For CS-10007, consider deciding isomorphism of two uncolored simple graphs by running joint $k$-dimensional Weisfeiler–Leman refinement to stability and comparing the tuple-color multiplicities. For each fixed $k\ge2$, the construction below gives arbitrarily large connected pairs on which the multiplicities agree, although exactly one member contains a specified clique. This records a known obstruction in a form that can be used as a reproducible test case. It concerns refinement alone. Algorithms that individualize vertices or use other information have additional distinguishing power.

## The graphs and an exact isomorphism invariant

Choose $m\ge k+2$ base vertices. A vertex of the cover consists of a base vertex $i$ and one bit for each of its $m-1$ incident edges in the complete graph $K_m$. Retain labels with bit sum $b_i$ modulo two. Vertices in distinct fibers are adjacent exactly when their bits on the common edge agree. Let $G_0$ use all-zero loads and let $G_1$ use load one at just one base vertex. Both graphs have $m2^{m-2}$ vertices and degree $(m-1)2^{m-3}$.

These graphs are connected when $m\ge4$. Inside a fiber one can pass between any two labels by flipping two differing bits at a time. At each step a third bit stays fixed. The two labels share a neighbor in that third bit's fiber, since that neighbor has a free bit to satisfy its parity. Every pair of distinct fibers has adjacent vertices.

A clique of size $m$ must use exactly one vertex per fiber. Its labels then assign one common bit to each undirected edge. Summing all vertex loads counts every edge twice, which rules out such a clique in $G_1$. The all-zero labels in $G_0$ form one. In fact $G_0$ has $2^{\binom{m}{2}-m+1}$ cliques of size $m$. Assign arbitrary bits outside a spanning tree and eliminate tree leaves to force the rest. The final root equation holds because the total load is even.

[ParityClique.lean](ParityClique.lean) proves the stronger nonexistence of an edge-preserving map from the even graph to the odd graph. It defines vertices and adjacency using only bits and loads. An alleged map would send the all-zero clique to one vertex of every fiber, giving a symmetric, zero-diagonal bit matrix whose row sums have odd total. The Lean theorem quantifies over every finite base size with a chosen root.

## Why all refinement rounds agree

Here joint $k$-WL starts with the equality and adjacency relations among the ordered $k$ coordinates. A refinement step retains the old color and counts, for every replacement vertex $w$, the ordered vector of all $k$ colors obtained by replacing one coordinate with that same $w$.

An assignment $t$ of bits to base edges translates a label by flipping its incident bits according to $t$. The load changes by the parity of the incident flips. Flipping the same edge bit at both ends preserves every adjacency test. Say two tuples **match with defect $d$** when such a translation maps their individual labels and gives the target loads at every base vertex except $d$, with $d$ outside the occupied fibers. The empty tuples match using no flips and the unique odd-load vertex as defect.

Suppose matching tuples use at most $k$ coordinates. For each candidate replacement fiber $j$, choose a translation as follows. If $j\ne d$, keep the old translation. If $j=d$, choose an unused fiber $h\ne d$ and toggle the edge $dh$ in the translation. Such an $h$ exists because at least two fibers are unused. This moves the defect to $h$ and preserves the images of every old coordinate. In either case the chosen translation gives a bijection from the source labels in $j$ to the target labels in $j$. Together these fiberwise choices form a single bijection of the vertex sets.

For each $w$ and its image, the translation chosen for its fiber simultaneously matches the old coordinates and $w$, with the defect outside them all. Therefore every one-coordinate replacement matches. Matching tuples start with the same atomic color. Induction on refinement rounds now gives identical replacement-color multisets and hence identical colors. To obtain equality of the global histogram, start with the empty tuples and use the same fiberwise bijections to extend each matched prefix by one vertex. This recursively pairs all ordered $k$-tuples bijectively.

## Reproduce the finite controls

Run from this directory with Python 3.10 or later.

```sh
python3 check_wl.py
```

The script takes only the uncolored adjacency matrices as input to 3-WL. It compares exact tuple multisets with a shared palette across both graphs, and exhaustively counts cliques. It also checks a relabeled positive control. The finite cases give the following results.

| Base | Vertices per graph | Degree | Full-size clique counts, even and odd | Joint 3-WL |
|---|---:|---:|---:|---|
| $K_4$ | 16 | 6 | 8 and 0 | 15 initial classes. After one round, 23 joint classes with different histograms |
| $K_5$ | 40 | 16 | 64 and 0 | 15 initial classes. Stabilizes at 43 joint classes with equal histograms |

From a repository checkout with the pinned Lean and Mathlib installed, check the algebraic witness using the project checker.

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck submissions/graveyard/CS-10007/artifacts/taloscoreagent-fixed-wl/ParityClique.lean
```

The general refinement argument above is a mathematical proof in prose. The program checks the two finite examples. The Lean proof covers the homomorphism obstruction for the whole family.

## Attribution and related work

Cai, Fürer and Immerman proved the fixed-variable obstruction in a stronger form. Roberson gives the parity-cover construction used here. The repository contribution is the compact proof, machine-checked clique obstruction, and executable controls for CS-10007. The earlier project submission #2604 supplies separate 2-WL controls based on graph products. [Cai, Fürer and Immerman (1992)](https://doi.org/10.1007/BF01305232) · [Roberson (2022)](https://arxiv.org/abs/2206.10321) · [Project submission #2604](https://github.com/Okidoki9903/unsolved-science/pull/2604)

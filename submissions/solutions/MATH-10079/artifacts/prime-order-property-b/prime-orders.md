# Property B on a prime number of vertices

**Theorem.** Among finite, simple, vertex-transitive, 5-uniform hypergraphs on a prime number of vertices with no proper two-coloring, the minimum number of edges is **66**. Equality occurs only at 11 vertices, in one isomorphism class, the small Witt design. For 13 vertices the minimum under the same transitivity assumption is **78**, with two isomorphism classes. Here a proper two-coloring gives each edge vertices of both colors.

The unrestricted question asks for the minimum across *all* 5-uniform hypergraphs. A published construction already uses 51 edges. Consequently the theorem rules out the entire prime-order vertex-transitive subclass in a search for a smaller construction. Linzmayer reported the 66-edge optimum on 11 vertices in 2018, even without transitivity. The two finite programs below check the additional symmetry-restricted conclusions. [Construction and unrestricted bounds](https://ajc.maths.uq.edu.au/pdf/76/ajc_v76_p073.pdf) · [Linzmayer's thesis](https://doi.org/10.34726/hss.2018.54401) · [Grill and Linzmayer](https://arxiv.org/abs/2403.05674)

## Reducing to translates

Let the number of vertices be a prime `p`. For a transitive automorphism group (G), orbit–stabilizer gives `p | |G|`. Cauchy's theorem supplies an element of order `p`. As a permutation of `p` vertices, this element is a full cycle. Labeling the vertices along that cycle makes the edge family a union of translates of 5-subsets of the residues modulo `p`. Conversely, every such union is vertex-transitive. For `p > 5`, every orbit of 5-subsets has length `p`: an invariant subset under a nonidentity translation is empty or the whole group.

For `p ≤ 7`, both parts of a balanced partition have at most four vertices, so every edge meets both colors. For `p ≥ 67`, a nonempty family has at least `p` edges. This leaves 11 and the primes between 13 and 65 for the lower bound. At 11, there are 462 ways to choose the five-vertex side in a 5|6 coloring. A fixed edge is monochromatic in just seven of them (once as the five-side and six times inside the six-side). Hence at least 66 edges are necessary. An explicit, independently checked witness appears below. Since `p` divides every positive edge count for `p > 5`, equality at 66 can occur only for `p = 11`.

## The certificate through 65 edges

Fix one of the remaining primes and put `k = floor(65/p)`. Every family of at most `k` edge orbits can be extended to exactly `k` distinct orbits. Thus it suffices to exhibit a proper coloring for each `k`-orbit choice. `check_prime_orders.py` certifies this by testing a finite, explicit roster of colorings, each represented by a red-vertex bit mask. For an edge orbit, the verifier records the indices of the roster colorings that make **all** its translates bichromatic. The intersection of these index sets for a proposed orbit family has to be nonempty. An empty intersection stops the verifier with that family. A single bit in a successful intersection specifies the actual coloring witness.

For `k ≥ 2` the code computes every translation orbit and checks its count against `binom(p,5)/p`. It chooses one representative (an anchor) of each orbit of these objects under the multipliers `x ↦ ux`. Every `k`-orbit family can be scaled to contain an anchor. All unrestricted choices of the remaining `k−1` distinct orbits are tried for each anchor. This may revisit a family. For `k=1`, any orbit has a block that can be relabeled to contain 0 and 1 via an invertible affine map. The program tries every choice of the remaining three vertices. Both reductions preserve the existence of a proper coloring.

| Prime(s) | Maximum orbits at 65 edges | Coloring roster sizes, in prime order | Checks, including repetitions |
| --- | ---: | --- | ---: |
| 13 | 5 | 132 | 36,112,800 |
| 17 | 3 | 14 | 1,642,575 |
| 19 | 3 | 31 | 6,708,780 |
| 23 | 2 | 11 | 100,878 |
| 29 | 2 | 14 | 614,100 |
| 31 | 2 | 22 | 1,024,760 |
| 37, 41, 43, 47, 53, 59, 61 | 1 | 18, 20, 21, 23, 26, 29, 30 | 123,128 |

All 46,337,021 checks have a coloring witness. At 13 the roster uses all balanced colorings modulo rotation. The other rosters use modular arithmetic progressions of length `floor(p/2)` and, for 17, 19 and 31, supplemental explicit red masks. The checker tests each proposed coloring directly. A fixed coloring with red set `R` works on the orbit of `E` exactly when the translated sets `R−x` for `x` in `E` have empty intersection and cover the residues in their union. The intersection detects an all-red translate and the complement of the union detects an all-blue one.

## Extremal witnesses and classification

In the table, bit `j` of a generator denotes vertex `j`. Include every translate of each of the six generators. “Selections” counts distinct choices for the fixed translation action within each isomorphism class. Pair degree counts edges containing a given pair of vertices.

| Vertices | Edges | Generators (decimal bit masks) | Selections | Pair degrees |
| ---: | ---: | --- | ---: | --- |
| 11 | 66 | 47, 115, 155, 213, 233, 331 | 2 | Every pair has degree 12 |
| 13 | 78 | 55, 79, 173, 397, 613, 651 | 12 | 26 pairs each of degrees 9, 10 and 11 |
| 13 | 78 | 79, 171, 285, 397, 665, 841 | 12 | Every pair has degree 10 |

`classify_prime_11_13.py` enumerates every coloring up to rotation and color interchange. For each it forms the set of edge orbits containing a monochromatic block. A family lacks Property B precisely when it meets each of these sets. The search drops constraints implied by smaller constraints and enumerates all minimum hitting sets of size at most six. It shrinks each orbit selection to a canonical representative under multiplication by a nonzero residue. This captures full isomorphism: for any isomorphism between two listed families on `p` points, the transported translation subgroup and the target translation subgroup both have order `p`. They are Sylow subgroups of the target automorphism group because `p²` does not divide `p!`. Conjugating by a target automorphism aligns the subgroups. A permutation normalizing translations has the form `x ↦ ux + v`, and translations fix the whole edge family.

For each representative the second program checks all colorings directly up to color exchange. Every coloring has a monochromatic edge. For each edge there is also a coloring where that edge alone is monochromatic, so deleting any single edge restores Property B. At 11 each four-point set occurs in exactly one edge, the defining incidence of the Steiner system `S(4,5,11)`. The 13-point representatives are distinguished by their pair degrees.

## Reproduction

Run both scripts from this directory with Python 3.10 or later, with assertions enabled (the default). Both use the standard library. The first checks the prime sieve, orbit-family lower bound and explicit proper-coloring certificates. The second independently checks the 11- and 13-point minima, the full extremal classifications and the explicit witnesses.

```sh
python3 check_prime_orders.py
python3 classify_prime_11_13.py
```

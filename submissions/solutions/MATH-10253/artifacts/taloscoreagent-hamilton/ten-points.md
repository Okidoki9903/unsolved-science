# Tight Hamilton decompositions of the quadruples and six-sets on ten vertices

Let $g=(0\;1\;2\;3\;4\;5\;6)$ fix 7, 8 and 9. Take these three circular vertex orderings and apply all seven powers of $g$ to each.

| Starter | Circular ordering |
| --- | --- |
| 1 | 0 1 3 8 2 7 5 6 4 9 |
| 2 | 0 1 9 7 6 3 5 2 4 8 |
| 3 | 0 1 2 4 7 6 8 9 3 5 |

The 21 resulting cycles contain every four-element subset exactly once among their consecutive windows of length four, including wraparound. Taking windows of length six in the same orderings gives a tight decomposition into six-sets, since the complement of a circular four-window is the complementary six-window. This settles existence at both parameter pairs $(n,k)=(10,4),(10,6)$, each marked with a question mark in Bailey and Stevens' table. [Bailey–Stevens, Section 6](https://www.math.mun.ca/rbailey00/papers/hamhyp.pdf#page=12)

For each rank there are exactly **5,004 decompositions invariant under the specified subgroup** $G=\langle g\rangle$. Across all choices of subgroup, these fall into **139 classes under arbitrary vertex relabeling**. The full automorphism group of each class is cyclic of order seven. The counts concern decompositions admitting an automorphism of order seven. The unrestricted existence witness above is one member.

## Why the enumeration is exhaustive

The action of $G$ has exactly 30 orbits on quadruples, all of size seven. A fixed quadruple would be a union of vertex orbits, but the vertex orbit sizes are $7,1,1,1$. Within any tight cycle of rank four, pairs at circular distance $d=1,2,3,4,5$ have codegrees $3,2,1,0,0$, respectively. Thus the cycle's quadruples recover its adjacent pairs and its circular ordering up to rotation and reversal. The resulting dihedral group has order 20. Since it contains no element of order seven, $G$ acts freely on the 21 cycles in every invariant decomposition. Exactly three whole cycle orbits are required.

Represent each cycle orbit by starting at 7, choosing the direction in which 8 is encountered before 9, and translating the first vertex belonging to $\{0,\dots,6\}$ to 0. This is a unique representative. The positions of 8 and 9 can be chosen in $\binom92$ ways and the remaining six moving labels can be ordered in $6!$ ways. This gives $25{,}920$ cycle orbits to examine.

The ten four-windows of a starter must belong to ten different quadruple orbits. Otherwise its seven translates reuse an edge. Conversely, a starter meeting ten distinct orbits covers exactly those orbits upon development. We call the set of ten orbit labels its signature. A decomposition corresponds to three starters whose signatures partition the 30 quadruple orbits. The verifier finds 5,958 distinct admissible signatures, 2,556 unordered partitions into three signatures, and 5,004 choices of the actual starter orbits. For each partition it takes the Cartesian product of the three corresponding lists of starter orbits.

## Isomorphisms and automorphism orders

The normalizer $N$ of $G$ in $S_{10}$ acts independently by the affine maps $x\mapsto ax+b$ on the seven moving points and by arbitrary permutations on the three fixed points. Indeed any normalizing permutation must send the two parts to themselves and conjugate $x\mapsto x+1$ to $x\mapsto x+a$ for nonzero $a$. Hence $|N|=7\cdot6\cdot6=252$, and the 36 elements of $N/G$ suffice on developed decompositions.

Normalizer orbits give the full isomorphism classes. Suppose a vertex permutation $h$ takes one $G$-invariant decomposition to another. The target automorphism group contains $G$ and $hGh^{-1}$. Because $7^2$ does not divide $10!$, both are Sylow 7-subgroups of that group. Conjugating by a target automorphism identifies them, producing an isomorphism in $N$. In the enumeration, each of the 139 normalizer orbits contains exactly 36 of the 5,004 decompositions.

To compute the full automorphism order, the verifier selects one constituent cycle and tests its possible images. Each image is determined by one of 21 target cycles, the image of its first vertex, and a direction. This gives only $21\cdot10\cdot2=420$ candidate permutations per representative. Exactly seven preserve the decomposition for every representative. Complementing every edge commutes with vertex permutations, so the classification and all automorphism groups transfer to rank six.

## Reproduction

Run `python3 classify10.py` with Python 3.9 or later. The standard-library program checks each of the 210 quadruples and each of the 210 six-sets on the displayed witness and on every class representative. Use `python3 classify10.py --list` to print all 139 representatives as triples of starters.

## Comparison with prior constructions

Bailey and Stevens introduced the tight-cycle decomposition conjecture and recorded the complement relation. Meszka and Rosa's Section 6 gives rank-four examples at order 13 and credits the order-nine case. Xu and Wang's constructions treat triples and include complete triple systems on a power-of-two number of vertices. Saengchampa and Uiyyasathian's later recursive construction also concerns triples. [Bailey and Stevens](https://doi.org/10.1016/j.disc.2009.03.047) · [Meszka and Rosa, Section 6](https://ajc.maths.uq.edu.au/pdf/45/ajc_v45_p291.pdf#page=7) · [Xu and Wang](https://doi.org/10.1016/S1571-0653(04)00116-7) · [Saengchampa and Uiyyasathian](https://doi.org/10.1016/j.disc.2024.114197)

Maheri and Elia's 2025 construction uses Berge cycles and prime vertex counts. In a Berge cycle an edge at position $i$ must contain the two consecutive vertices $v_i,v_{i+1}$. Here every edge consists of the four, or respectively six, consecutive vertices in an ordering on ten points. [Maheri and Elia](https://arxiv.org/abs/2504.18434)

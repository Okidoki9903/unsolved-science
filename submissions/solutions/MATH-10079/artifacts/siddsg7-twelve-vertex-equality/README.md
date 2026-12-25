# Equality in the 12-vertex Property B bound

**Theorem.** Every non-two-colorable 5-uniform hypergraph with 12 vertices
and 66 edges consists of the 11-point Witt design and an isolated vertex.
Consequently the minimum with all 12 vertices in the support is exactly
67. Equivalently, every 66-clique in the Johnson-scheme graph on the
5-subsets of 12 points with adjacency for intersection sizes 1, 2 and 3
is an embedded 11-point Witt design.

Linzmayer established the 66-edge minimum when isolated vertices are
allowed. Aljohani, Bamberg and Cameron exhibited the corresponding
66-clique using the Witt design. The result here classifies the equality
case and gives the minimum when all 12 points are used.
[Linzmayer’s thesis, §10.2.1 and Appendix A](https://doi.org/10.34726/hss.2018.54401).
[Aljohani, Bamberg and Cameron, §3](https://arxiv.org/abs/1706.01365).

## 1. Exact coverage of balanced partitions

There are 462 unordered balanced partitions of 12 points, each with two
6-element classes. A 5-edge is monochromatic in exactly seven, by choosing
the sixth point of its class. Thus 66 is a lower bound. Equality means
each balanced partition has exactly one monochromatic edge. In particular
two edges cannot be disjoint or meet in four points. Conversely any 66
5-sets with these pairwise intersection restrictions cover all 462
balanced partitions exactly once, since no partition sees two edges.

Write `d_i` for point degree, `c_ij` for pair degree, `t_ijk` for triple
degree and `q_S` for 4-set degree. We have `q_S ∈ {0,1}`.
There are 252 balanced partitions separating two specified points i,j.
An edge accounts for 2, 6 or 0 of them according as it contains zero,
one or two of the specified points. Double counting gives

```text
2(d_i + d_j) - 5 c_ij = 60.
```

Thus all d_i are multiples of 5. Indeed every pair sum is zero modulo 5,
so all point residues agree and twice the common residue is zero. Set
`k_i = d_i/5`. Then `sum k_i = 66` and `c_ij = 2(k_i+k_j-6)`. The link of
a point is a 4-set family on 11 points with no repeated triple, giving
`d_i ≤ floor(C(11,3)/4) = 41`. The link of a pair is a triple packing on
10 points with no repeated pair. Each point of that link occurs in at
most four triples so `c_ij ≤ floor(40/3) = 13`, hence at most 12 by parity.
The link of a triple is a matching on nine points, so `0 ≤ t_ijk ≤ 4`.

Now fix a 4-set S and pair it as {a,b}, {c,d}. There are 140 balanced
partitions separating both pairs. The edge weights are 2 if it takes
exactly one specified point, 5 if it takes exactly one from each pair,
and zero otherwise. In the second case the edge fixes three residual
points on its side and there are five choices for the fourth residual
point. Write `K = sum_{i∈S} k_i` and `T = sum_{U⊂S, |U|=3} t_U`.
Counting first by points and then by intersections with S gives

```text
140 = 2 sum_{i∈S} d_i - 4(c_ab+c_cd) + (c_ac+c_ad+c_bc+c_bd) - 4T + 12q_S
    = 6K + 48 - 4T + 12q_S.
```

For the first equality, the number with exactly one specified point is
`sum d_i − 2 sum c_ij + 3T − 4q_S`. The number with exactly one point
from each pair is `c_ac+c_ad+c_bc+c_bd − 2T + 4q_S`.
It follows that `2T = 3K − 46 + 6q_S`. Every 4-set has even K,
so all k_i have the same parity. Also `14 ≤ K ≤ 26` since
`0 ≤ T ≤ 16` and `0 ≤ q_S ≤ 1`. With `0 ≤ k_i ≤ 8`,
`6 ≤ k_i+k_j ≤ 12`, and total 66, the sorted vectors are exactly

```text
0, 6 × 11
2, 4, 6 × 10
4 × 3, 6 × 9.
```

The replay enumerates the sorted vectors.

## 2. The pair-covered vector is impossible

For the third vector, call the three points with k=4 low and the nine
with k=6 high. Reduction of the four-set identity modulo 3 gives
`sum_{U⊂S, |U|=3} (t_U−1) = 0` over `F_3`. This implies there are
point labels `x_i ∈ F_3` with

```text
t_ijk = 1 + x_i + x_j + x_k mod 3.
```

To see the implication, put `z_U = t_U−1` in the field. Fix distinct a,b.
Subtract the four-set equations on {a,i,j,l} and {b,i,j,l}. The pair
function `h_ij = z_{aij}−z_{bij}` on the remaining points sums to zero
around every triangle. For distinct u,v, the equations on {i,j,u}
and {i,j,v} give
`(h_iu−h_iv)+(h_ju−h_jv)=0` for all distinct i,j outside u,v.
Using three choices for i,j and that 2 is invertible shows all these
differences vanish. Hence every row is constant, and symmetry forces
one common value `c_ab`. Taking a pair outside {a,b,c} shows
`c_ab+c_bc=c_ac`. Fixing a reference point therefore gives
`c_ab=x_a−x_b`. After subtracting the sum of the three labels from z,
the resulting triple function is constant under exchange of one point.
A four-set sums four copies of that constant to zero, so the constant
vanishes.

For each pair ij, `sum_{u∉{i,j}} t_iju = 3c_ij`. The label formula then
gives `sum x_i = 2 mod 3`. A triple with residue 0, 1 or 2 in
`t_ijk` has permitted values {0,3}, {1,4} or {2}, respectively.
Enumerate the 10 sorted triples of low labels and the 55 sorted
9-tuples of high labels, identifying common shifts of the labels.
For each choice the exact pair sums and four-set sums must lie between
the sums of the least and greatest possible triple degrees. For a
four-set the target can be either `(3K−46)/2` or three larger. The
replay gives a single surviving sorted pattern. Two low points a,b
have label 0, the third low point s has label 2, and all high labels
are 0.

For any high pair, the 10 possible third points give nine triple
degrees from {1,4} and one from {0,3} (for s). Their maximum sum is
39. The required sum is 36, so exactly one triple at each high pair
falls short of its maximum. Call that triple deficient. For a
4-set of high points the total triple degree is 13 or 16, so two
deficient all-high triples cannot share two points. Their triangles
therefore share no graph edge.

For a 4-set consisting of a and three high points, the total is 10
or 13, strictly below the maximum of 16. If the three high points do
not form a deficient triple, at least one high pair in that triangle
must have a as its deficient third point. The same holds for b.
Color high pairs with a as deficient third point red and those with b
blue. The colors are consistent because each pair has only one
deficient third point. Every triangle other than a deficient
all-high triple already has both colors. Each deficient all-high
triple has all three of its edges still uncolored, and none of those
uncolored edges belongs to a second deficient all-high triple. Color
each of these triangles with both colors, then fill in the remaining
uncolored edges arbitrarily. This would give a red-blue coloring of
K9 with no monochromatic triangle. Already in K6, a vertex has three
neighbors of one edge color, and either an edge of that color joins
two neighbors or their triangle has the other color. This
contradiction excludes the pair-covered degree vector.

## 3. A zero pair-degree forces an isolated point

In the two remaining degree patterns, there are points u,v with
`c_uv = 0`. Identify them. Because distinct original edges cannot
share four points, this causes no duplicate edges. The resulting
5-uniform 66-edge family on 11 points is non-two-colorable by
lifting colorings.

In an 11-point 5|6 split each edge is monochromatic seven ways
and there are again 462 splits. Therefore each split has exactly
one, no two edges share four points, and the 66 edges cover all
`66 × 5 = C(11,4)` four-sets. This is the unique
Steiner system S(4,5,11). [Witt design uniqueness proof](https://doi.org/10.2969/jmsj/04030393).

Let w denote the merged point. Delete w from each block through it
and join two resulting 4-sets when they are disjoint. Two such
4-sets linked by this relation must come from edges that used the
same original point, since using u and v separately would make
the original edges disjoint. This graph has 30 vertices and is
connected for every choice of w. The replay checks that fact
on an explicit cyclic Witt design, so it holds by uniqueness
for the quotient here. Thus all uses of w came from only one of
u,v and the other point is isolated. This eliminates the vector
with all degrees positive and a missing pair.

The verifier checks the explicit Witt construction and
non-two-colorability. Adding any one 5-edge containing the isolated
point gives a 67-edge example with full support. The balanced-partition
argument also gives the stated clique classification, because even
without assuming non-two-colorability under unbalanced splits, a
66-clique has the same exact coverage and the zero-pair quotient has
exact coverage of 5|6 splits by lifting them with both merged points
on the size-five side. The quotient is therefore a Witt design by
the same four-set count.

Run `python3 verify.py` using the standard library. The program
replays the finite degree and label cases, enumerates the partition
coefficients independently, and verifies the witness and point links.
The general five-uniform Property B minimum remains open.

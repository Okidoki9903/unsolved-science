# The staggered Tanner mixed-block component screen

This is a bounded incidence-topology result, not a bound on arbitrary
CSS codes or Tanner local spaces. Use the staggered A-side spaces from
[PR #4398](https://github.com/Okidoki9903/unsolved-science/pull/4398):
one shortened Hamming space U, and a self-dual repetition space on
three pairs at the opposite A endpoint. On B, use even parity at
one endpoint and repetition at the other, over possibly different
partitions into pairs and triples. All rows remain of weight at most
six. Shifts act by left and right regular multiplication on any
finite group of order N.

## Rank and incidence screen

A B color is an edge of a bipartite multigraph on the two sets of
blocks. A connected component has e colors, m0,m1 blocks and t0,t1
triple blocks. Different B components give a direct sum of codes.
The B factor M has block (i,j) equal to the sum over its edges of
their right-translation permutation matrices. From the original
corner proof, each checked Pauli sector initially has three repetition
coefficient vectors in ker M or ker M^T. A parity condition in the
shortened Hamming chart uniquely determines one vector from the
other two. Thus both sectors together give

    n = 6eN,
    k <= 2[(m0+m1)N - 2 rank M].

So a 15% rate requires `2 rank(M)/N <= m0+m1-0.45e`.
All-triple components miss the rate by the 4/27 bound. The
[joint degree criterion](https://github.com/Okidoki9903/unsolved-science/pull/4317)
excludes square-root scaling at that rate when
`(t0+t1)/(2e) < 0.15`. For this bounded screen the positive rate
gap from that fraction is uniformly bounded away from zero.

For the other components use the following rank certificates.
* The odd columns, or odd rows in the transpose, give
  `rank M / N >= max(t0,t1)/3`.
* Each pair row with different opposite endpoint blocks equates
  two coefficient vectors up to a permutation. Choosing a forest
  of these equations gives rank N per edge, by eliminating leaf
  variables. Use the same argument for the transpose.
* Search block submatrices with rows that can be made triangular
  in a recursive order. A singleton matched edge is invertible,
  so contributes N. At a matched double edge incident to a pair
  block, assume both shifts differ. The sum of their permutation
  matrices has rank at least N/2: its kernel consists of constants
  on cycles of their relative nonidentity regular action, each of
  length at least two. The rank lower bound is the sum of diagonal
  block ranks, even with singular diagonal blocks: independent
  images of separate input groups extend successive output
  projections of a triangular matrix. If the bound would exceed
  the rate cap, a 15%-qualified code must have an equal-label twin.

## Why the surviving patterns have short logicals

Write V for the sheetwise A pair-repetition space as seen from the
shifted left charts. V is self-dual. Right multiplication commutes
with all left shifts and preserves V, U and U-perp. In each B color,
a same-type corner intersection must lie in U intersect V (X) or
U-perp intersect V (Z). If U intersect V vanishes, so does the other
intersection, since both U and V are half-dimensional and V is
self-dual. Total raw X plus Z rows equal n, so k would be zero.
Therefore k>0 implies U+V and U-perp+V are proper subspaces.

If colors j and j' are parallel edges of equal right shift and one
of their shared blocks is a pair, apply a CNOT j to j' at each
fixed A coordinate and physical sheet. This maps the equal two-bit
X support to j and equal Z support to j'. For a Q1 pair, Q0-even
X rows incident to the twin split into the twin row and, for a
triple, a row supported on j' and the third color. Thus the j
coordinates are an isolated subsystem with X row space U+V and
no Z checks. For a Q0 pair, the corresponding Q1-even Z basis
splits into the twin and a row on j and the third color, and the
j' coordinates are isolated with Z row space U-perp+V and no X
checks. The common right shift only reindexes coefficients.
A coordinate unit outside the proper isolated row span is a
logical. Inverting the CNOT gives an operator of weight at most two.

The remaining simple K2,3 has two triple blocks on one side and
three pairs on the other. Pivot an invertible monomial block.
The remaining row of the Schur complement consists of two sums
of regular shifts. If either is nonzero its rank is at least N/2,
so the total rank is at least 1.5N, above the permitted 1.15N.
Otherwise both vanish. This says the six edge labels factor as
`b_ij = h0_i^-1 h1_j`, so chart permutations remove them all
and commute with the left shifts. In the trivial gauge choose
a coordinate unit a outside U+V. Let b be the union of any two
Q1 pairs. It is even on the two Q0 blocks and repeats on each
Q1 pair, so a tensor b is in the X normalizer. Contracting the B
axis by a functional equal to one on b sends X stabilizers into
U+V. Thus the logical is nontrivial and has weight four.
The transpose gives the analogous Z witness.

Through 19 B colors, the census checks 45,455,497 connected labeled representations after the all-triple and high-high exclusions. The first certificates leave 152. The exact census removes all bounded high-high/rate survivors
except K2,3 and hence excludes square-root scaling in this
bounded-component case. If all B components are bounded in size,
some component must attain at least the total rate when the
whole code attains 15%. Its logarithmic or constant distance
also upper bounds the distance of the direct sum. Larger connected
B components and different local rules are not covered.

## Replay

Compile `g++ -O3 -std=c++20 census.cpp -o /tmp/staggered-census`
and run `/tmp/staggered-census 19 > census.tsv`; compare with the supplied receipt. The census enumerates row/column
sums of two or three, orders equal-degree rows lexicographically,
and uses transposition symmetry. Columns remain labeled within
degree classes, so totals are matrix representations, not distinct
isomorphism classes. It lists counts after the initial exclusions,
after singleton, forest and odd-coverage certificates, and after
conditional double certificates. The DFS chooses a pivot row
and removes all its other neighbor columns from the future
square minor; no canceled odd support is assumed for double
pivots.

Run `python short_logicals.py > replay.json` and compare with
`short-receipt.json`. The 330 commuting cyclic and dihedral cases
check the rank cap and verify the indicated weight-two or
weight-four witness directly against the original full syndrome
and stabilizer span. They illustrate the mechanism but are not
used as a proof for all regular-group lifts.

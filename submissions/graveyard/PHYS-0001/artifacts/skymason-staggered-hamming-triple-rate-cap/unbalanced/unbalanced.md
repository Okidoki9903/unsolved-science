# Unbalanced singleton/pair corners: a stronger rank cap

Keep the staggered architecture and charts of the mixed-component
supplement. On A0 use the shortened-Hamming [6,3,3] space U, whose
dual is also [6,3,3]. Replace the opposite repetition space by V,
a direct sum of p disjoint repetition pairs, f unrestricted
singletons and s frozen-to-zero singletons. Thus 2p+f+s=6, and
V has dimension a=p+f. Its orthogonal complement uses the same
pairs and interchanges the two singleton types. Here a is one
of 1,2,4,5. On B keep independently chosen partitions Q0,Q1
into pairs and triples. Use arbitrary regular-group shifts on
both axes. All generator rows still have weight at most six.

Let the group order be N, let e be the number of B colors,
let m0,m1 be the two block counts, and let r=rank(M) in the
shifted B-block parity matrix. The two corner intersections
have dimensions D_X and D_Z. With A0 dimension three and A1
dimension a, raw X and Z row counts now sum to
`[6e+(3-a)(m0-m1)]N`, so

    k = (a-3)(m0-m1)N + D_X + D_Z.

Each X repetition/singleton coefficient vector lies in one
copy of ker(M) of dimension m1N-r. Similarly in Z the
coefficient vectors lie in ker(M^T) of dimension m0N-r.
A nonzero parity equation from the other A corner can
always eliminate at least one coefficient vector in each
sector: a singleton contributes through a nonzero column,
and two endpoints of a repetition pair have different
columns, so a parity check distinguishes them. An invertible
left shift allows solving the selected coefficient.
The absence of weight-one or weight-two words in both U
and its dual is precisely what ensures those column facts.

If a side has at least two singleton generators, two of
their columns are independent; applying suitable linear
combinations of the parity checks, both coefficient vectors
are determined by the remaining coefficients. This holds
after arbitrary shifts: each singleton variable enters via
one invertible translation, and the two independent
constant column vectors admit a two-column left inverse.
The elimination applies simultaneously for every B block.
Since a!=3, f and s differ, and f+s is even. At least one of
f,s is therefore at least two. In total at least three
coefficient vectors can be eliminated across the two sectors.

Writing ellX,ellZ for the respective available eliminations,

    D_X <= (a-ellX)(m1N-r),
    D_Z <= (6-a-ellZ)(m0N-r).

Since both nullities are nonnegative, the best case is
ellX,ellZ equal to (1,2) or (2,1). After adding the raw-row
baseline and maximizing across those cases, the necessary
rate bound is

    k <= [m0+m1+max(m0,m1)]N - 3r.

In the all-triple case m0=m1=m and r>=mN/3, so k/n<=1/9.
For pair and triple mixtures, the joint-degree raw count
is no greater than for the balanced architecture:
at each A1 coordinate the V and V-perp generator degrees
are each at most one. Using the complementary degree-two
sets on A0 from the joint proof gives at most
3(t0+t1)N high-high columns. Thus its low-high-high
exclusions still apply. On the other topologies,
a 15% rate requires `3r/N <= m0+m1+max(m0,m1)-0.9e`.
The odd-support, pair-forest and triangular singleton
certificates described in the previous supplement suffice
for the census below; no conditional double or twin
argument is used.

## Replay

Run `python check_ranks.py` and compare stdout with
`rank-receipt.json`. The script builds the full CSS matrices
in 360 cases on cyclic and dihedral groups, checks commutation
and check weights, and independently verifies the corner
intersection bounds and joint-degree counts. Its largest
observed rate is 5/36, a finite observation, not the theorem.

Compile and replay `g++ -O3 -std=c++20 census.cpp -o /tmp/unbalanced`
and `/tmp/unbalanced 19 > census.tsv`; compare with the supplied
receipt. The 45,455,497 connected labeled matrix representations
remaining after all-triple and raw joint-degree exclusions
all miss the new rate requirement by an unconditional rank
certificate. Thus no collection of these components reaches
both 15% rate and square-root distance in this unbalanced
architecture. This does not treat a=0 or 6, components
having at least 20 colors, or a different local tensor rule.
It is not a threshold result.

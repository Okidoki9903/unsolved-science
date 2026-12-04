# A joint degree obstruction when neither full sector is graphic

The earlier argument in this contribution shortens one full sector.
This extension distributes the shortening across both sectors.
It needs only one low-degree sector per qubit, not a globally
low-degree sector. Degrees always refer to the stated generator
presentation. They may improve with a different generating basis.

Let B be the columns with degree at least three in both H_X and H_Z.
Partition the other columns into L,T so H_X on L and H_Z on T each
have column degree at most two. Assign ties arbitrarily. Write
H|S for the restriction to columns in S. Ranks are binary.

## Exact residual dimensions

The quotient for Z logicals on L has dimension
`r_X = |L| - rank(H_X|L) - rank(H_Z) + rank(H_Z|(T ∪ B))`.
The first two terms give the restricted kernel. The difference of
the last two ranks subtracts the rank of all Z stabilizers supported
on L, by rank-nullity for restriction of their row span to its
complement. The quotient for X logicals on T is obtained by
interchanging L,T and X,Z. Adding the formulas gives exactly

    r_X + r_Z = k - |B| + Delta_X + Delta_Z
    Delta_X = rank(H_X|(L ∪ B)) - rank(H_X|L) >= 0
    Delta_Z = rank(H_Z|(T ∪ B)) - rank(H_Z|T) >= 0.

In particular when B is empty their sum is k, even when neither
whole check matrix is degree two.

On either side, choose information coordinates of the shortened
stabilizer space. The restricted kernel projects onto all those
coordinates because it contains the shortened stabilizers. After
setting the information coordinates to zero, the kernel has
dimension r for that side and no nonzero stabilizer, so it injects
into the logical quotient. For column weight two draw an edge
between its two row vertices; for weight one add an edge to a
common auxiliary vertex. Its parity condition follows by summing
all the other vertex equations. A zero column counts as a loop.
The resulting cycle space is exactly the remaining kernel.

If the graph has a loop or parallel pair there is already a logical
of weight at most two. Otherwise trim all leaves and isolates
and join the remaining components by bridges without changing
any cycles. When r >= 2, the resulting simple graph has v <= n
vertices and v-1+r edges. Thus its average degree is at least
2+2(r-1)/n. The [irregular Moore bound](https://web.math.princeton.edu/~nalon/PDFS/ahl1.pdf)
implies a girth at most

    2 + 2 log(n) / log(1 + 2(r-1)/n).

Use the larger r on the two sides. At a fixed positive rate,
a linear deficit of |B| below k already forces O(log n) ideal
distance; positive rank corrections can give a stronger exclusion.
For d = Omega(sqrt(n)) it is necessary that
`|B| - Delta_X - Delta_Z >= k - O(sqrt(n) log n)`.
The condition does not prove a distance lower bound when it passes.

## Finite controls and application

The two pinned [native CPM circuit controls](https://github.com/Okidoki9903/unsolved-science/pull/4375),
[[348,58,11]] and [[372,62,11]], contain only degree types (2,3)
and (3,2), in equal numbers, so B is empty. The restricted rank
pairs are (144,144) and (154,154), both with shortened stabilizer
rank one per side. Residual dimensions are (29,29) and (31,31).
The replay independently verifies explicit weight-twelve graph
logicals in both sectors, separate from the published data distances.
An incidence-preserving lift of either template, cyclic or not,
therefore cannot achieve square-root distance at positive rate.
This does not invalidate either finite memory benchmark.

The staggered shortened-Hamming / pair corner of
[PR #4398](https://github.com/Okidoki9903/unsolved-science/pull/4398)
also illustrates the filter when B allows both pairs and triples.
Use primal A triples (012),(034),(135), and dual A triples
(024),(125),(345), in zero-based coordinates. The degree-two A
position sets are complementary. At a B coordinate j, the
X/Z degree pair is `(1+d_U(i)d_E0(j), 1+d_Uperp(i)d_E1(j))`,
because the opposite corner repeats on both axes. The even
basis is one pair row per pair or two star rows per triple.
A triple center in either partition contributes three high-high
qubit types, and an overlap of two centers contributes six,
so the count is exactly `|B| = 3(t0+t1)N`, where t0,t1
are the counts of triple blocks in the two B partitions and N is
the sheet count. With e B coordinates, n=6eN and the fraction
is (t0+t1)/(2e). In particular the pure-pair variant has B empty,
and a fixed mixed base with (t0+t1)/(2e) < 15% cannot scale at
the target rate with this architecture. This applies even with
distinct or nonabelian shifts. It leaves the mixed cases above
that raw count open and makes no threshold claim.

## Reproduction

The two JSON inputs are in the pinned public
[QEC Challenge code set](https://github.com/unitaryfoundation/qldpc-challenge/tree/abdcb573b80becc6fbd62f69ed2d122a153df678/codes).
Run `python joint_replay.py /path/to/pinned/challenge/codes > replay.json`
and compare with `joint_receipt.json`. The replay also checks
3,000 synthetic small CSS partitions and 90 staggered mixed and
pure partition controls. All graph witness supports are checked
against the full stabilizer span and syndrome matrix.

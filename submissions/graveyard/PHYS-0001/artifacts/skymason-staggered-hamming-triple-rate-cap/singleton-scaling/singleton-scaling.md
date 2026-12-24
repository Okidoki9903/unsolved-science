# Singleton A corners cannot reach square-root distance at rate 15%

This strengthens the finite mixed-component screen for the same
staggered shortened-Hamming construction. Allow any number of B
colors and any finite group with regular left/right shifts. Both
B partitions still use pairs and triples. A0 is the six-coordinate
shortened Hamming space U. A1 is the direct sum V of disjoint
repetition pairs, free coordinate singletons, and fixed-zero
singletons. This supplement covers every such V with at least one
singleton. The all-three-pair A rule remains distinct. In the
covered class, rate at least 15% implies ideal distance at most
logarithmic. Most cases have a constant upper bound.

## Notation and projection argument

Use the corner convention of the previous supplements:
X00 is U tensor E0, X11 is V tensor R1, Z10 is V-perp tensor
R0, and Z01 is U-perp tensor E1. E_i means even parity, and
R_i repetition, in partition Q_i. A0 is read in the ordinary A
sheet chart. The V sheet chart gives the pair relation
`x_j(g)=x_i((a_i^-1 a_j)g)`. A free singleton contributes
one function and a fixed singleton contributes zero. V-perp
has the same pair relations and exchanges the singleton types.

Let m_i be the block counts, N the group order, e the number of
B colors, and r the binary rank of the shifted block parity
matrix M from the previous supplement. Put
`W=ker M`, `W'=ker M^T`, and
`g_i=m_i N-r`. The X intersection is the A0/A1 intersection
with all its coordinate functions drawn from W; the Z one uses
W' with the dual A spaces. This follows by imposing B even
parities at each A coordinate and noting that left shifts
preserve W and W'. Let their dimensions be D_X,D_Z. For
a=dim V, the raw row count gives

    n = 6eN,
    k = (a-3)(m0-m1)N + D_X + D_Z.

For a fixed A coordinate the X checks project into
`S_X=E0+R1_shifted` on the B sheet/color coordinates. Its
codimension there is g0, from the transpose factor kernel.
Z checks project into `S_Z=R0+E1_shifted`, of codimension g1.
An A intersection word placed at a single B color commutes
with the opposite checks. Its nonmembership can be checked
by a fixed A projection outside S_X or S_Z. In particular,
a delta coefficient lets us project to any B unit (a right
translation repositions its one sheet without altering the
A constraints). For an involution Q an orbit-sum coefficient
instead projects to `(I+Q)` on a B unit.

If both A rules are constant on sheets, change the six A
basis coordinates simultaneously for U,V and contragrediently
for the duals. Split into U∩V, complements within the two,
and the remainder outside U+V. The common coordinates carry
the X-only B space S_X; the remainder is Z-only with S_Z;
the other two types encode zero. If the common dimension is
c, then

    k = c*g0 + (3-a+c)*g1.

So a positive-k constant case always has a logical of weight
at most six (one B unit and the inverse A change of basis).

## Uneven A dimension

Duality exchanges the X and Z cases and the B endpoints
(and inverts their right sheet shifts), so it suffices to
treat a=4,5,6 and infer a=2,1,0.

For a=6, V is all of A, and the constant formula gives
k=3g0. For k>0 an A weight-three U basis word on a B unit
outside S_X is logical because V-perp vanishes. The dual
a=0 has k=3g1 and the dual weight-three witness.

For a=5, V-perp is a unit or a single shifted pair equation.
For a pair, write `L(x)=x_i+T x_j`, with T its relative
left translation. U projects onto both coordinates, so take
u in U with u_i=1,u_j=0. The involution

    F(x) = x + u*(I+T)x_j

preserves U, commutes with all right shifts and sends the
constraint L to the constant constraint x_i=0. Apply the
inverse-transpose transformation to Z. The constant formula
gives k=2g0. If k>0, shorten U to the at least four free
sites; this leaves a nonzero word of weight at most four.
It gives the direct X witness outside S_X as above, without
paying any weight increase from undoing the shear.

For a=4, with no pair two fixed coordinates impose independent
restrictions in U, so the constant result is k=g0, rate at
most 1/12. With one pair, 48 of 60 local choices allow the
same shear preserving the fixed singleton: the projection
of U to the two pair sites and the fixed site is full. The
constant result again gives k=g0. In the remaining 12 cases
their free complement is a weight-three U word. If g0>0 it
supplies an X witness. If g0=0 then D_Z=0 and the dimension
of U shortened at the fixed singleton is two, giving
D_X<=2g1. Since m_i is between e/3 and e/2, this implies
`k <= (m1-m0)N <= eN/6`, i.e. rate at most 1/36.

With two pairs and no fixed coordinate, 36 of the 45 local
matchings admit a separating U word on one pair which is
zero on the other. The first shear fixes the other pair.
For the second, the two remaining pair sites together with
the first pivot have full projection, so it can be untwisted
while preserving the first constraint. The constant overlap
dimension is one; rate is at most 1/12. For the other nine,
the projection of U to the paired sites is exactly the even
space, with values (x,x+y,z,z+y). Its dual on those sites
and zero on the two free primal sites is the all-four word.
If T,P are the two shifts and H=<T,P>, the two primal pair
equations eliminate y to leave, with x,z in W,

    (I+T)x = (I+P)z.

The dual has one W' coefficient fixed by both shifts. The
primal image is the sum of (I+T)W and (I+P)W, the space of
all group differences. Thus

    k = g0 + dim(W_H) + dim((W')^H),

where subscripts mean coinvariants and superscripts
invariants. With a cyclic subgroup K≤H, W_K surjects onto
W_H and dim W_K=dim W^K by one-generator rank-nullity.
A regular action on the m1N ambient coordinates gives
`dim W^K <= m1 N/|K|`, and
`dim (W')^H <= m0 N/|H|`.
An element of order at least three therefore bounds the
rate by 5/36. If all nonidentity elements have order two
and |H|>=4, the bound is 7/48, using |K|=2.
For |H|=1 the constant-coordinate argument supplies a
short logical whenever k>0. This case does **not** always
miss the rate target: finite controls reach 25%.
For |H|=2, g0=0 bounds the rate by 1/24. Otherwise a B unit
outside S_X exists. If both pair shifts are the involution,
use x=z=delta, and if one is trivial, use delta on that
pair and zero on the other. The Hamming words occupy at
most two sheets and at least one paired coordinate projects
to delta. This gives an original weight-at-most-eight
logical. This proves the uneven cases at all B sizes.

## Dimension three with singletons

With no pair, use the constant-coordinate argument. With
one pair, shorten U at the two fixed sites. The nonzero
word has a nonzero projection to the pair, since it cannot
be supported on only the two free sites. If only one pair
entry is one, the intersection vanishes. If both are one,
its coefficient is fixed by the pair shift. For a
nonidentity shift J=dim(U∩V on A sheet coordinates)<=N/2.
The corresponding dual A intersection has the same
dimension because both ambient A spaces are half-dimensional.
Then `k <= (m0+m1)J <= eJ`, so rate<=1/12.
The identity case is constant.

With two pairs, shorten U at the one fixed site and
project to the four paired sites. This is an injective
projection of a dimension-two code. The 90 local choices
give the following counts, in both sectors for each choice:

| Pair projection types | count |
| --- | ---: |
| Two rank-two pairs, linked by a nonpermutation | 48 |
| Two rank-two pairs, linked by a permutation | 12 |
| Rank-one equal pair and rank-two pair | 24 |
| Two independent rank-one equal pairs | 6 |

The rate condition again requires J>=0.9N. For the first
three classes, a rank-two pair gives y=T x. With a second
rank-two pair linked by a nonpermutation of coordinates,
the second pair condition is a sum of three shifts on x;
it cannot be zero, every column is nonzero by odd parity,
and the rank is at least N/3. For a permutation it is a
difference of two shifts: if nonzero rank is at least N/2.
For a rank-one equal second pair, its value is x,y or x+y.
The second pair condition is a difference operator or a
product of two difference operators; if nonzero it is
regular with at most four support entries per row and
nonzero columns, so rank is at least N/4. Thus only the
permutation and mixed classes can qualify, and only when
the second condition vanishes. The dimensions are J=N,
also on the dual side. Use the delta coefficient in the
rank-two pair to get A support on at most two sheets. If
k>0 at least one of g0,g1 is positive, and the corresponding
sector yields a weight-at-most-eight original logical.

For two independent rank-one equal pairs the pair functions
are fixed separately by T and P. Thus
`J=N/ord(T)+N/ord(P)`; the same independent projections
hold in the dual. Two identities give a constant case.
If one is identity and g0>0, use its delta witness. If
g0=0 then the dual term vanishes, and with exactly one
nonidentity the X term is bounded by `g1+m1N/2`, rate
at most 1/8. If neither is identity, J>=0.9N requires both
to be involutions. The A words for these two independent
pair coefficients are of weight three on each sheet.
An orbit-sum projection outside the corresponding B
stabilizer projection gives a weight-six logical.

If no such orbit-sum projections exist in either sector,
apply Q0 block parity to S_X and shifted Q1 block parity
to S_Z. These maps are onto their full block/sheet spaces,
are equivariant for left translations, and map S_X to
im M and S_Z to im M^T respectively. It follows that
the images of both shift-difference operators are contained
in those images. Dualizing (each shift is an involution)
shows that W and W' are fixed by both T and P. Hence
k=2(g0+g1). If T≠P the generated group has order at least
four, so `g0+g1 <= (m0+m1)N/4` and rate<=1/12.

For T=P, let r_bar be the rank of the block parity matrix
on the N/2 left orbits of that involution. Invariant
vectors identify W and W' with the kernels of the orbit
matrix and its transpose; transposition holds on these
equal-sized orbits because each monomial descends to a
permutation and its inverse descends to its transpose.
Thus `g_i=m_i N/2-r_bar` as well as `g_i=m_i N-r`,
forcing m0=m1=m. We have k=2mN-4r_bar. Let t=e-2m be
the number of triple blocks on each side. Odd column
coverage gives r_bar>=tN/6; with k>=0.9eN, this gives
t<=0.06e. In the complementary degree-two Hamming bases
of [the joint-degree result](https://github.com/Okidoki9903/unsolved-science/pull/4317),
only triple centers can account for columns with degree
at least three in both sectors. Their fraction is at most
t/e<=6%, since repetition/singleton degrees are at most
one. A linear deficit from the 15% encoded rate then
forces O(log n) ideal distance. This branch needs no
constant-distance assertion.

## Reproduction and scope

Run `python local_classes.py` and `python replay.py`;
compare with `local.json` and `replay.json`. The first
enumerates the local spaces directly by six-bit words.
The second independently builds full binary CSS checks
on cyclic and dihedral controls, checks commutation and
weight, verifies the stated rank identities, and checks
explicit logicals in original coordinates by the full
syndrome and stabilizer span. It includes 990 controls,
444 explicit witnesses and 12 rate-qualified
equal-involution quotient controls. The small controls
corroborate the proofs, not an extrapolation in group size.
No claim is made about the all-three-pair A rule at
larger B size, general Tanner codes, or circuit threshold.

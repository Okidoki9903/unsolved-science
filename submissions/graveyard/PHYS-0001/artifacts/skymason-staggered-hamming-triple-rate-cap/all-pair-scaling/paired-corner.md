# A rank obstruction for 14 of 15 all-pair A corners

This supplements the bounded mixed-component screen in PR #4398.
The six A colors use the shortened-Hamming rule U and its dual at
one endpoint, and a perfect pairing V at the other. B uses arbitrary
pairs and triples, with no size or component-count cutoff. Labels
are regular left/right translations of an arbitrary finite group.
This result is about ideal distance, not a circuit threshold.

## Quotient dimensions

Let e be the number of B colors, N the order of the group,
m0,m1 the B block counts, and t0,t1 the B triple counts.
Write M for the shifted B block-parity matrix, W=ker M and
W'=ker M^T, of dimensions g1 and g0 respectively. Each space
is invariant under the commuting left translations.
The X dependency is the A restriction space inside W^6; the Z
dependency is the restriction of the dual A rule inside (W')^6.
Their dimensions DX,DZ give k=DX+DZ since the raw row count is n=6eN.

For either A rule, choose a three-vector basis and regard its six
coordinate functions as six distinct nonzero linear forms h_i in
the dual of F_2^3. A pair i,j imposes an equation on three W-valued
variables with terms h_i and T h_j, where T is invertible on W,
or the same over W' for the Z dependency.

Consider any two disjoint pairs with different pair sums.
In the dual constraint space the image of a pair lies in the
tensor product of span(h_i,h_j) with W*. Each nonzero vector in
that image has nonzero coefficients on both h_i and h_j, because
the second coefficient is an invertible transport of the first.
The two planes in F_2^3 are different (they contain four distinct
nonzero forms between them); their intersection is a line. An
image could have a nonzero vector in that line tensored with W*
only when the line is span(h_i+h_j). Therefore the pair images
have zero intersection when their pair sums differ. Each pair
has rank dim W, so those two impose rank 2 dim W together. This
proves DX <= g1, and the dual argument proves DZ <= g0.

For six nonzero forms with exactly one missing, the only matching
whose three pair sums agree is the matching by the missing form.
Indeed translation by the common sum permutes the six-element set;
the complement {0,missing} must also be permuted. In the coordinate
basis U=(7,25,42) and U-perp=(21,38,56), the matching is
(0,5),(1,4),(2,3) on both sides. Thus the bound covers exactly
14 of the 15 pairings for the stated shortened-Hamming corner.

## Rate versus high-high columns

Under the above bound k <= (m0+m1)N. If k/n >= 0.15, then
m0+m1 >= 0.9e. Since 2m_i+t_i=e, this implies t0+t1 <= 0.2e.
In the weight-at-most-six generator layout, the fraction of columns
with degree at least three in both Pauli types is at most
(t0+t1)/(2e), thus at most 0.10. By the joint low-degree criterion
in PR #4317, the strict 0.05 n deficit below k forces an ideal
logical operator of weight O(log n). Therefore none of the
14 pairings admits the target square-root family in this scope.

## Exceptional matching with all three shifts equal up to inverse

In either sector, take z to be the common form and choose one
endpoint from each pair with the three forms x,y,x+y. This is possible:
in the quotient by z the three forms are the three nonzero classes,
so their lifts sum to either zero or z, which can be corrected
by reversing a pair. Reversing a pair inverts its relative label.
The other endpoints have forms x+z,y+z,x+y+z. The pair equations,
up to this orientation, take the form
z=P1 x=P2 y=P3(x+y), where P_i=I+T_i, with T_i either left
translation by an element h or its inverse under the alignment hypothesis.
At least two P_i coincide. If their input variables are a,b,
the third input is a+b. Equality of the first two implies their
common P kills a+b. The two possible P_i have identical kernels,
so the third equality implies z=0. Both independent variables
then lie in the h-invariant subspace, and the converse holds.
Consequently DX=2 dim W^h and DZ=2 dim (W')^h.

If h has order L>=2, the h-invariant ambient block spaces have
dimensions m_i N/L. In particular k <= 2(m0+m1)N/L <=
(m0+m1)N. The same 0.10 degree-fraction cap and distance exclusion
apply. If h is the identity the A charts are constant, giving
the known decoupled A-basis case: any positive-k component has a
logical of weight at most six. In detail, the simultaneous A
basis splits U,V into their common, complementary and residual
coordinates; the common coordinates carry X checks only on the
B-axis proper span, or the residual coordinates carry Z checks
only on the B-axis proper span. A B-coordinate unit outside the
respective proper span gives the claimed logical after the inverse
A basis change. This is also the constant-chart argument in the
singleton supplement.

The remaining open class is the single exceptional matching
with relative shifts **not all equal up to inverse**, and B
components beyond the earlier bounded screen. None of this
establishes a general qLDPC bound.

## Replay

Run python paired_corner.py. It enumerates the local pairings in
both sectors and independently builds the full binary CSS matrices
for cyclic and dihedral controls, checks commutation and row weight,
counts physical high-high columns, verifies the rank bound in both
sectors, and checks the aligned-case dimensions by orbit quotient.
The finite controls are independent checks, not the basis of the
unrestricted group or size claim.

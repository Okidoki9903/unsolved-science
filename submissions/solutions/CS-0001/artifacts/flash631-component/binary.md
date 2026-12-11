# The 8 by 8 by 8 residual has binary and integer rank 17

The target is the integer tensor $F$ of [PR 555](https://github.com/Okidoki9903/unsolved-science/pull/555).
Run `python -B binary.py` in this directory with Python 3.12 and NumPy 2.
It reads the [integer witness](../aghilliotti-integral-rank48-residual-reduction/integer17.json)
and the [tensor](../aghilliotti-integral-rank48-residual-reduction/residual_8x8x8.json)
from that earlier contribution. It checks all 512 entries over the integers,
giving both upper bounds. The lower bound works entirely over the two-element
field. It applies to every decomposition of this tensor, independent of
how the multiplication problem was reduced to it.

Suppose $F$ modulo two is a sum of at most 16 simple tensors. Pad with
zeros to write it as a sum of 16 triples $(a_i,b_i,c_i)$. Contract the
first slot with a binary vector $x$ of length eight. Put

    M(x) = sum of b_i c_i^T over the terms with x dot a_i = 1
    R(x) = rank M(x)
    w(x) = number of such terms.

Thus $w(x)\ge R(x)$. The numbers of slices of ranks 0, 4, 5, 6 and 8
are 1, 81, 6, 96 and 72 respectively. Only zero gives a zero slice.
The linear map taking $x$ to the 16 bits $x\cdot a_i$ is therefore
injective. Its image is a binary code of dimension eight. Its minimum
distance is the smallest number of ones in a nonzero word.

We first force a word with four ones by [distance.py](distance.py).
We then rule out every way of realizing a slice with four products by
[binary.py](binary.py). In both parts bit zero encodes the first coordinate.

## Exhaustive parity extension

Suppose every nonzero word has weight at least five. Add a parity bit,
giving an even binary code of length 17 and dimension eight with minimum
distance at least six. Some word has weight exactly six. Otherwise balls
of radius three about the 256 words would be disjoint and would require
256 times (1 + 17 + 136 + 680) points, more than 2^17.

Put the six coordinates of such a word first. Projection onto the other
11 coordinates has kernel precisely the span of the chosen word, since
any other nonzero word supported on those six coordinates would have
weight less than six. Its image is a seven-dimensional code E. Each
nonzero y in E has two lifts whose first six bits are complementary.
One of those lifts has at most three ones there, so y has weight at
least three.

A four-row parity check matrix for E has 11 distinct nonzero columns
in GF(2)^4. A zero column or a repeated column in the matrix
would give a word of weight one or two, respectively. Of the 15 nonzero
vectors, four are omitted. Up to changes of basis, their only possibilities
are an independent set, a set with its unique dependence of size four, or
a set with its unique dependence of size three. Indeed four distinct
nonzero vectors cannot lie in a two-dimensional space. In binary integer
notation the three representatives are (1,2,4,8), (1,2,4,7), (1,2,3,4).

A lift is specified by a linear map from E to GF(2)^6 modulo the span of
the all-ones word. Choose representatives with top bit zero. For each
nonzero y the representative z must satisfy

    wt(y) + wt(z) is even,
    wt(y) + min(wt(z), 6 - wt(z)) >= 6.

The checker takes a basis of E in increasing weight order. Its first two
words both have weight three and their sum has weight four. Their images
are distinct unordered partitions into two triples, since an equal image
would lift the sum with just four ones. A permutation of the six positions
takes the two images to the classes of 7 and 11. Indeed the triples can
be oriented to intersect in two positions. The checker then branches on
the remaining basis images, checking both displayed conditions on every
new word in the growing span.

The three cases give 0, 0 and 192 normalized maps. For the third case
the checker takes one map and applies the coordinate permutations induced
by all invertible four-dimensional binary maps preserving the 11 check
columns, together with all permutations of the first six positions. The
normalized maps so obtained equal the complete set of 192 maps by direct
comparison on the seven basis words. Thus every extended code is
equivalent to the chosen representative. The original parity position
could have moved anywhere, so the checker tests all 17 punctures.

## A configuration forced by the rank function

Use integer labels for binary vectors, with addition by XOR. A *seed*
consists of a two-dimensional subspace E0 and two disjoint sets of three
nonzero points in the quotient by E0. Each set is a two-dimensional
subspace with zero removed. All four points above each of the six
quotient points must have values at least eight. Here values mean either
the rank function R or the weight function W of a candidate code.

Let H be the preimage of the sum of those two quotient subspaces. It has
dimension six. In the first-axis coordinates, the checker verifies the
seed given by

    E0 minus zero = {3, 160, 163}
    first triple of coset representatives = {13, 113, 124}
    second triple of coset representatives = {45, 93, 112}.

Each of the three cosets outside H consists of 16 blocks, each a coset of
E0. Each such collection is an affine four-dimensional space modulo E0.
For the displayed seed, in each collection one can split the 16 blocks
by an affine hyperplane so that

* on one side, all four values in every block are at least six,
* on the other side, every block contains a pair with both values at
  least eight and the same nonzero difference in E0 across that side.

The split and the difference may be chosen independently for each
outer coset. The checker tries all 15 nonzero linear forms with both
orientations, and all three nonzero differences. The property is
preserved by invertible linear maps and by pointwise increases of values.
Changing the origin of a collection may exchange the two sides. Changing
the representatives within any block preserves pair differences. Both
orientations and every nonzero difference are included.

If the code existed, composing c with the inverse of the punctured
representative's linear labeling would give an invertible linear map from
rank coordinates to code coordinates. The inequality w >= R would
transport the displayed seed and all three outer-coset tests to W.

For each puncture, the checker enumerates all binary two-dimensional
subspaces E0, using a < b < a XOR b to list each once. Cosets are
represented by their least integer, and quotient addition is XOR followed
by taking the least representative. The checker enumerates all disjoint
pairs of eligible quotient triples. Each puncture has 156 seeds. Of these,
144 pass no outer-coset test and 12 pass just one. None passes all three.
This contradiction proves that the minimum distance on the first axis must
be exactly four.

## What a four-product slice fixes

Take a nonzero $x$ of weight four, meaning $w(x)=4$. Then $R(x)=4$.
The four active column factors form a basis of the column space of
$M(x)$. The four row factors are determined by writing every column of
$M(x)$ in that basis. There are 840 unordered bases, since the ordered
count is $15\cdot14\cdot12\cdot8$ and each basis has 24 orderings.
We enumerate the 81 choices of $x$ with all 840 factorizations each.

To reduce repetitions the checker verifies three invertible triples
$(A,B,C)$ on every slice. Each satisfies either
$M(Ax)=B M(x) C^T$ or $M(Ax)=B M(x)^T C^T$. Thus a decomposition for one
case transports to the image case, exchanging the last two modes when
the transpose occurs. The first factors transform by the inverse transpose
of $A$. The checker starts with all 68,040 cases and removes images by
these maps, retaining 221 representatives. Completeness of a symmetry
group is unnecessary since every removed case is reached from a retained one.

For a given representative let $D_1,\ldots,D_4$ be the four known matrices
$b_i c_i^T$. Their unknown first factors give a linear map $l$ from the
eight-dimensional space to four bits with $l(x)=1111$. Subtracting these
terms leaves slices

$$
N(y)=M(y)+\sum_{i=1}^4 l_i(y)D_i .
$$

They are well defined on the quotient by the span of $x$, since $N(x)=0$.
All twelve remaining first factors vanish at $x$. On the quotient they
give twelve linear forms, repetitions and zero forms allowed. The number
of forms taking value one at $y$ is at least the rank of $N(y)$. We will
exclude even this necessary condition.

## Testing a restriction of the twelve forms

For a subspace with $d$ points, let $r$ be its required rank profile and
$w'$ the weight of the twelve forms restricted to it. Here $d$ is 16 or
128. If $n$ restrictions are nonzero, the sum of the weights is $nd/2$.
The parity of $w'$ is itself a linear form. For each of the $d$ possible
parity forms, round each $r(y)$ up to the nearest integer of that parity,
giving a lower bound $L(y)$. Discard the choice if the sum exceeds $6d$.

For nonzero $f$, let $m_f$ be its multiplicity among the restrictions.
Inside the kernel of $f$, each other nonzero form is one at exactly $d/4$
points. Hence

$$
\sum_{y\in\ker f} L(y)\le (n-m_f)d/4 .
$$

Define $u_f$ to be 12 minus the ceiling of the left side divided by
$d/4$. Then $u_f\ge m_f+12-n$. In particular the bounds must be
nonnegative, their sum must be at least 12, and at each $y$ the sum of
$u_f$ over $f(y)=1$ must reach $L(y)$. The sum test remains valid even
if some forms vanish on the subspace. These are the tests in `possible`.
A restriction survives if any choice of parity meets them.

## Covering all possible linear maps

For each representative two four-dimensional spaces in the quotient
are specified by the lists in `tests`. The checker verifies that each
lifted list together with $x$ has rank five and that the two lists
together with $x$ have rank eight. Their quotient spaces thus meet in
one dimension. We try all $16^4$ assignments to the four basis images
of each list, applying the restriction test above. If a lift contains
the extra $x$ coordinate, all four bits are toggled.

Every possible global map must occur among the pairs of surviving
assignments that agree on the intersection. Such a pair determines the
map on a complement of $x$. We construct that map and check the second
restriction directly. The checker tests 32 more four-spaces, selected by
average slice rank to prune early, then the whole quotient. Omitting other
four-spaces can only retain additional cases.

## Finishing with integer multiplicities

For each surviving rank profile choose a four-space with largest rank
sum. The checker builds the 11,811 four-spaces in dimension seven by
adjoining the least element of each new coset above all current elements.
This enumerates each space once. Its lower half in increasing binary
order is the kernel of its highest nonzero coordinate, and the next
element is the least member of the other coset.

All remaining cases have rank sum above 88 on the chosen space. Thus all
twelve restrictions must be nonzero there, and their weight sum is exactly
96. If the rank sum exceeds 96 the case fails. Otherwise enumerate all
ways to distribute the difference between 96 and the rank sum among the
15 nonzero points. For each resulting weight function the exact count
of each nonzero form is

$$
m_f=12-\tfrac14\sum_{y\in\ker f} w'(y).
$$

Keep nonnegative integer counts and check that they reproduce all weights.
Pass to the next dimension by trying all $2^{12}$ assignments of one
additional bit to these twelve forms. Check the new weights against the
slice ranks on the new coset. Sorting the forms only forgets their order.
Repeat until dimension seven. With the specified ordering the counts are

| Rank profiles | Dimension 4 | Dimension 5 | Dimension 6 | Dimension 7 |
|---:|---:|---:|---:|---:|
| 22 | 0 | 0 | 0 | 0 |
| 2 | 1 | 1 | 1 | 0 |
| 1 | 7 | 21 | 13 | 0 |

No rank profile admits the required twelve forms. This rules out a
weight-four word, contradicting the first part. Consequently the binary
rank of $F$ is 17. Reduction modulo two of any integer decomposition gives
a binary decomposition of no greater length. The integer rank is therefore
also 17. The same argument works over the rationals with odd denominators
in each individual simple tensor, since vanishing two by two flattening
minors persist under reduction. It does not give a lower bound of 17 over
the unrestricted rationals.

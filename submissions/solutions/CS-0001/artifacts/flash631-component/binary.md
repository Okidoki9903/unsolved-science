# A binary lower bound for the 8 by 8 by 8 residual

The tensor F in residual_8x8x8.json has rank at least 16 over GF(2).
The proof uses a finite enumeration. Run `python -B binary.py`
with Python 3.12 and NumPy 2. The checker reads the
[8 by 8 by 8 tensor](../aghilliotti-integral-rank48-residual-reduction/residual_8x8x8.json)
from PR 555. Run [component.py](component.py) to verify the embeddings
and the multiplication identity. The optional source comparison is
described in [README.md](README.md). All elimination and subspace
tests here use integer or binary arithmetic.

This rules out a 15-term decomposition of F over the integers, or over
rationals with odd denominators, by reduction modulo two. This reasoning
also applies when each individual rank-one tensor has entries with odd
denominators but its displayed factors do not. Indeed all two-by-two
minors of each flattening vanish over the rationals and still vanish
after reduction. A nonzero tensor with all flattenings of rank at most
one is a simple tensor, by factoring out one vector and then factoring
the residual matrix. Even denominators in the summand entries prevent
this reduction. The proof leaves unrestricted rational rank open and
does not bound the rank of general matrix multiplication by 48.

## Weights and their second binary digit

Suppose F is the sum of at most 15 simple tensors. Pad with zero terms
to obtain exactly 15 triples, using zero factors for each padded triple.
On one axis write the factors as a_i, and write the other factors in
cyclic order as b_i and c_i. For a contraction variable x in GF(2)^8,

    M_x = sum over i with x dot a_i = 1 of b_i c_i^T
    R(x) = rank M_x
    w(x) = number of i with x dot a_i = 1.

Thus w(x) >= R(x). The checker makes two invertible changes of coordinates
and checks that all three axes have the same rank function R in the new
coordinates. R(x) is positive for every nonzero x. Consequently the a_i
span the eight-dimensional space, since a nonzero vector orthogonal to
all a_i would give a zero slice.

Put lambda = XOR of the a_i. The parity of w(x) is lambda dot x. Its
second binary digit is q(x) = binomial(w(x), 2) modulo two, since this
binomial coefficient is odd for residues 2 and 3 modulo four. In GF(2),

    q(x) = sum over i < j of (x dot a_i)(x dot a_j).

Hence q is a quadratic with no constant term. Its 36 coefficients use
eight linear monomials and 28 distinct products of two variables, with
squares replaced by linear terms. For a candidate pair (lambda, q), let
L(x) be the smallest integer at least R(x) congruent to

    (lambda dot x) + 2 q(x) modulo four.

Any actual weights satisfy w >= L pointwise.

## Subspace bounds and enumeration

On a d-dimensional binary subspace U, a linear form is either zero or
takes value one at exactly 2^(d-1) points. Therefore

    sum over U of L <= sum over U of w <= 15 times 2^(d-1).

Whenever the first and last quantities agree, w = L on every point of U
and every column a_i must be nonzero as a linear form on U. The checker
retains both consequences. The zero point can be omitted since L(0) = 0.

The function extend builds subspaces by adjoining one vector outside a
previous subspace and including its entire coset. Every resulting set
used in a bound is a true subspace with zero omitted. The proof needs
only necessary conditions from these spaces, so screening a subset is
sufficient. The checker obtains 97,155 spaces of dimension three and
200,787 of dimension four. In 16 three-dimensional spaces, collectively
called G, all seven nonzero points have rank eight.

* If lambda is nonzero on a member of G, four points there have odd
  weight. The lower bounds of 9 on those four and 8 on the other three
  sum to 60. Thus all seven weights equal their bounds, and q vanishes
  there. For each of the 255 nonzero lambda the checker enumerates all
  q satisfying these linear equations. In total 16,464 pairs remain.
  Every pair violates the 120 bound on one of the 280 four-dimensional
  spaces with sum of the least even ranks equal to 108.
* For lambda zero, on each member of G the lower bound is 8 + 2q at
  nonzero points. Thus q can be one at most twice on each member.
  The checker processes the 16 spaces in a fixed order. It uses independent
  point evaluations as coordinates on the space of quadratics, completing
  them to a basis using coordinate projections. Inverting the resulting
  binary matrix gives the coefficient vector of q from those coordinates.
  Before each test all previously unused bits needed for its evaluations
  are branched over, and only patterns violating that test are removed.
  After all 16 tests there are 349,404 patterns on 32 coordinates.
  Enumerating all four remaining bits gives 5,590,464 quadratics.

For even weights put R0 = R + (R modulo two). Then L(x) equals R0(x)
plus twice the indicator that q(x) differs from the second binary digit
of R0(x). In each of the 280 spaces above at most six such mismatches
are possible. Counting them with a binary population count leaves 4,191
quadratics.

## Forced column and row spaces

On any point where saturation forces w(x) = L(x) = R(x), the R(x) active
columns b_i span the column space of M_x, and the active c_i span its row
space. Indeed each corresponding span contains the required space and
has dimension at most R(x). For each candidate column a, intersect the
column spaces at all such points x with x dot a = 1. Do the same for the
row spaces. Both intersections must contain a nonzero vector whenever
there is an active point. A zero factor at such a point would prevent
the slice from attaining its rank.

The checker removes columns that fail this test or vanish on a saturated
space. If the remaining columns fail to span dimension eight, the proposed
quadratic cannot occur on that axis. It keeps a quadratic if even one
of the three axes passes. The constraints accumulate in three rounds.

| Dimension | Sum of R0 on each space | Spaces tested | Quadratics left |
|---|---|---|---|
| 4 | at least 102 | 2,008 | 367 |
| 3 | at least 46 | 17,926 | 175 |
| 4 | exactly 100 | 7,500 | 31 |

If q is zero, all codewords (x dot a_i) have weight divisible by four.
The weight identity for the sum of two binary words shows their supports
intersect in even size. This eight-dimensional code would lie in its
orthogonal complement of dimension seven, which is impossible.

For each remaining q put S = {x with R(x) >= 6 and L(x) >= 8}. Six cases
have sum of L on S equal to 976, but each linear form is one at most 64
times on S, giving a total upper bound of 960. The other 24 cases remain.

## Testing the possible triples

All 24 cases saturate every member of G. Each axis therefore admits only
the 89 columns nonzero as linear forms on every member. At the points x
covered by G with L(x) = 8 the active b_i and c_i form bases. Writing
their matrices as B and C gives M_x = B C^T, so C^T M_x^(-1) B = I.
In particular every active triple must satisfy

    c_i^T M_x^(-1) b_i = 1.

For each axis separately the checker takes the union of triples passing
all its active-point tests for at least one of the 24 quadratics. It
returns these triples to the same axis order and intersects the three
unions. This allows different quadratics for different triples and so
can only enlarge the set of possibilities.

Exactly 224 triples remain. Binary elimination on their 512-entry
outer products gives dimension 189. Appending the transformed target
increases the dimension to 190. Thus F lies outside the span of every
allowed summand, contradicting the assumed decomposition.

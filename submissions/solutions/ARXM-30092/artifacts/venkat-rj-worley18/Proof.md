# A finite lattice with 8 join-irreducibles and 80 meet-irreducibles

Worley’s Problem 18 asks for the maximum number $f(n)$ of meet-irreducibles in a finite lattice with $n$ join-irreducibles. Here is a construction proving $f(8)\ge80$. The OEIS entry for the equivalent union-independent set-family problem records a lower bound of 79 at eight points. A separate finite certificate proves $f(8)\le83$. The exact value remains open. [Problem 18](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-18) · [OEIS A347025](https://oeis.org/A347025)

## Construction

Take two disjoint four-point sets $A$ and $B$. Choose $p\in B$. Write $C=A\cup\{p\}$. On the eight points choose the following subsets.

| Size | Members | Count |
| --- | --- | ---: |
| 2 | All pairs in $A$ | 6 |
| 3 | All triples in $B$, and each pair in $A$ with $p$ added | 10 |
| 4 | All four-sets except $B$ and the five four-subsets of $C$ | 64 |

The counts sum to 80. Each selected set has a point missing from every strictly smaller selected subset it contains. For a pair there are no such subsets. A triple in $B$ contains no selected pair. A triple formed from a pair in $A$ has $p$ as its private point.

Every selected four-set $S$ meets $A$ and contains some point of $B\setminus\{p\}$. If $S$ has just one point in $A$, that point is private. If it has at least two points in $A$, it contains no triple from $B$, so every point of $S\cap(B\setminus\{p\})$ is private. This proves that none of the 80 sets is a union of others.

## The lattice itself

Let $U=A\cup B$. Take the complements in $U$ of the 80 selected sets, close under intersections, and include $U$ as the empty intersection. The result is a finite lattice ordered by inclusion. Its meet is intersection and its join is the intersection of all closed upper bounds.

The meet-irreducibles are precisely the 80 generators. An expression for a generator as an intersection of other generators would express its complementary set as a union of others. Every other proper closed set is a minimal intersection of at least two generators and splits as the meet of two strictly larger closed sets.

All eight singletons are closed. Indeed, for distinct $x,y$ we can find a selected set containing $y$ and omitting $x$. Use a pair of $A$ if $y\in A$, or a triple of $B$ if $y\in B$. Intersecting the corresponding complements over $y\ne x$ gives $\{x\}$. The bottom is empty. Every closed set is the join of its singletons, so the singletons are exactly the join-irreducibles.

The Python replay constructs all closed sets, builds the Hasse diagram by strict inclusion with no intermediate closed set, and counts both kinds of irreducibles. The Lean certificate checks the 80 distinct masks on eight points and verifies the union-independence condition for every mask. The lattice interpretation is proved above.

## Why there cannot be 84

For the upper bound, start with any finite lattice having eight join-irreducibles. Represent an element by the set of join-irreducibles below it. This representation is injective because every element is the join of those below it, and meet becomes intersection. Take the complements of the sets representing the meet-irreducibles. These are nonempty and union-independent: a union expression using other members would write a meet-irreducible as a meet of strictly greater elements. Thus it suffices to rule out a union-independent family of 84 nonempty sets on eight points. Any larger family would contain such a subfamily.

Let $v_j$ count selected sets of size $j$. Fix disjoint sets of $b$ base points and $m$ free points. Keep the selected sets lying between the base and its union with the free points, then remove the base from each and discard the empty set. The result is union-independent on $m$ points, since taking unions of the nonempty projected sets commutes with restoring their common base.

Suppose $\sum_i w_i v_i\le L$ holds on $m$ points. Average over all choices of base and free points on $n$ points. There are $\binom mi$ possible sets at relative size $i$, and each is uniformly distributed among sets of absolute size $b+i$. This gives the necessary inequality
$
\sum_{i=1}^m w_i\,\frac{\binom mi}{\binom n{b+i}}\,v_{b+i}\le L.
$

These six applications suffice at $n=8$. Each row specifies $m$, $b$, the weights in order of increasing set size, and the bound to be transferred.

| $m$ | $b$ | Weights | $L$ |
| ---: | ---: | --- | ---: |
| 5 | 0 | 0, 1, 1, 3, 12 | 18 |
| 6 | 0 | 1, 1, 1, 2, 4, 16 | 35 |
| 6 | 0 | 3, 2, 4, 4, 8, 35 | 86 |
| 6 | 0 | 6, 4, 9, 14, 28, 114 | 252 |
| 6 | 1 | 12, 12, 12, 13, 16, 126 | 288 |
| 6 | 2 | 1, 1, 1, 1, 1, 11 | 24 |

The [standalone certificate](check_upper.py) verifies the table and the final integer calculation. It enumerates the 1,385,552 union-independent families on five points, recording their 766 distinct size profiles. It tests its five-point inequalities on every profile. It then transfers those inequalities to six points and enumerates the remaining integer profiles. Two elementary restrictions sharpen that enumeration. If the whole ground set is selected, its private point occurs in no other member. Also, the union of selected singletons cannot be a selected set of size two or greater. Exactly 24,725 six-point profiles survive these necessary tests. Each satisfies every six-point row used above.

Finally the certificate clears the binomial denominators and checks every possible eight-point integer profile of total 84 against the six rows. Its search prunes a partial assignment only if its remaining capacity is too small or even the cheapest completion exceeds an inequality. No profile survives. The upper bound uses integer arithmetic and the Python standard library. It requires no optimization software. Together with the construction this gives $80\le f(8)\le83$.

## Two direct consequences

Given a union-independent family on $n$ points, adjoin a new point to each member of a uniform layer of the old power set and add these new sets to the family. The new point is private in each added set. The old sets retain their private points. The largest uniform layer supplies $\binom n{\lfloor n/2\rfloor}$ new sets. Applying this standard extension to the displayed family gives $f(9)\ge150$ and $f(10)\ge276$. The same complement construction still has singleton atoms because the enlarged family separates points in both directions. For an old point use an old set omitting the new one, and to separate the new point from a prescribed old one choose a layer member omitting that point. [Related uniform-layer construction, Živković](https://doi.org/10.1016/j.laa.2011.03.061)

A constraint search found the eight-point example. One search extended a published seven-point witness, and a separate search imposed a permutation symmetry on the eight points. The block construction above comes from the symmetric search and can be checked by hand. The claims are explicit lower bounds. [Published seven-point witness](https://github.com/willblair0708/verified-combinatorics/tree/main/union-free-A347025)

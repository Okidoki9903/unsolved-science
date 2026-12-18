# The eight-point maximum in Worley Problem 18 is 80

Worley’s Problem 18 asks for the maximum number $f(n)$ of meet-irreducibles in a finite lattice with $n$ join-irreducibles. We obtain $f(8)=80$. A family of 80 nonempty subsets gives a 184-element lattice attaining the bound. An exhaustive computer-assisted proof excludes 81. The OEIS entry for the equivalent set-family problem lists 79 as a lower bound at eight points. [Problem 18](https://theworld.com/~worley/Math/problem-notebook.pdf#nameddest=problem-18) · [OEIS A347025](https://oeis.org/A347025)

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

For the upper bound, start with any finite lattice having eight join-irreducibles. Represent an element by the set of join-irreducibles below it. This representation is injective because every element is the join of those below it, and meet becomes intersection. Take the complements of the sets representing the meet-irreducibles. These are nonempty and union-independent: a union expression using other members would write a meet-irreducible as a meet of strictly greater elements. For the first upper estimate it suffices to rule out a union-independent family of 84 nonempty sets on eight points. Any larger family would contain such a subfamily.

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

## Sharpening the upper bound to 81

Suppose a union-independent family has at least 82 members. Retain exactly 82. In this smaller family choose a largest member $S$, write $k=|S|$, and choose a private point $p$ of $S$. Split the eight points into three labeled blocks, namely $\{p\}$, $S\setminus\{p\}$ and the exterior of $S$. Their sizes are $g=(1,k-1,8-k)$.

Let $x_u$ count selected sets whose three block counts equal $u$. There are $C_u=\prod_j\binom{g_j}{u_j}$ sets of that type. Each $x_u$ is an integer between zero and $C_u$. The type of $S$ is selected. Types of total size greater than $k$ are absent, as is every proper subset of $S$ containing $p$. The remaining counts must sum to 82. We impose no symmetry on the selected family.

Choose free points with block counts $d$ and disjoint base points with counts $b$, uniformly among choices of these types. For an offset $u-b$ satisfying $0\le u_j-b_j\le d_j$ and $i=\sum_j(u_j-b_j)>0$, the expected number of selected sets of type $u$ on this face equals
$
x_u\,\frac{\prod_j\binom{d_j}{u_j-b_j}}{C_u}.
$
Indeed a face has exactly the numerator many positions of this type, and block permutations distribute each position uniformly over the $C_u$ sets. Consequently each verified inequality on $m=\sum_j d_j$ points gives another necessary linear inequality in the $x_u$ by multiplying this expression by the size-$i$ weight and summing over types.

The [replay for 81](check_81.py) applies this formula to every five- and six-point face type. It checks all five-point inequalities against the directly enumerated families. For the six-point inequalities, the previous relaxation leaves 153 potentially offending size profiles. The [six-point subset search](check_six.cpp) tests each of those profiles by inclusion and exclusion on the 63 nonempty sets. It rejects an addition only when it breaks union independence or when there are too few remaining sets of some required size. A forced layer is included before continuing. Relabeling the singletons, or one selected member if there are no singletons, removes equivalent cases. No exceptional profile is realizable.

For each $k=1,\ldots,8$, the replay clears all denominators, imposes the integer capacities and the sum 82, and runs CP-SAT to completion. All eight instances are infeasible. This excludes 82, and heredity excludes every larger family. At this stage the two possibilities are 80 and 81. The Lean theorem certifies the lower construction. The upper bound uses the exact enumeration and integer feasibility checks described here.

To run the stronger check from the artifacts directory, use a C++20 compiler available as `c++` and run the following command.

```sh
uv run --no-project --python 3.12 --with ortools==9.14.6206 python check_81.py
```

## Excluding 81

Delete members of any larger family until exactly 81 remain. Deletion preserves every surviving private point. Mark a largest member and one of its private points as above. For largest-member sizes 1, 2, 3, 6, 7 and 8 the same marked-count inequalities already exclude 81. The remaining sizes need different arguments.

### A largest member of size five

The marked blocks have sizes $(1,4,3)$. On a face with $d_j$ free points in block $j$, assign a nonnegative integer weight to each nonzero vector of block counts. The [weight file](five_block_weights.json) contains 189 triples consisting of the free block sizes, the weights in lexicographic order, and their proposed upper bound. For each row, [the checker](check_exact.py) recomputes the exact maximum of its weighted sum over local families. It enumerates all inclusion-maximal union-independent families on four and five points. There are 266 and 33,363 respectively. Nonnegativity makes maximal families sufficient.

The [enumerator](maximal_small.cpp) visits nonempty sets in increasing bitmask order. Every proper subset precedes its supersets. It tries the inclusion branch precisely when the new set has a private point. At a leaf it attempts each missing set and tests private points for every member of the enlarged family. A leaf is maximal exactly when every insertion fails.

For every possible base type $b$, apply the expectation formula above, this time using the weight of the vector $u-b$. Clear denominators and impose the resulting inequalities on the integer counts $x_u$. Together with the verified rank inequalities these constraints have no integer solution of total 81.

### A largest member of size four

Fix the graph $G$ of selected pairs and the set $S$ of selected singletons. If an edge has both ends in $S$, discard this choice. For a triple or quartet $X$, let $C(X)$ be the union of all selected singletons and pairs contained in $X$. A triple is available exactly when $C(X)$ is a proper subset of $X$. The same test is necessary for a quartet $Q$. If $Q$ is selected, at most one of its triples can be selected. A single selected triple $T$ forbids $Q$ precisely when its missing point belongs to $C(Q)$. These rules are sufficient because all remaining proper subsets of $Q$ have size at most two.

The [graph checker](check_four.cpp) builds representatives by adding one vertex with every possible neighborhood. It identifies isomorphic graphs by sorting vertices by degree and minimizing the edge mask over all permutations within each degree class. Deleting one vertex proves inductively that this visits every graph type. It generates 12,346 types on eight vertices and tests all 256 choices of $S$ for each.

Write $h=|E(G)|+|S|$. First bound the family size by $h$ plus the numbers of available triples and quartets. A second count assigns each quartet the contribution of five times its selection indicator plus the number of selected triples it contains. Each triple occurs in five quartets, so this sum equals five times the family size above $h$. If the quartet is unavailable, bound its contribution by the number of available triples inside it. If it is available, bound the contribution by five, plus one if some available triple can coexist with it. An omitted quartet contributes at most four. These two bounds leave 1,046 graph and singleton configurations.

For each five-point face with empty base, fix the restriction of $G,S$ and maximize twice the number of triples plus five times the number of quartets. Over all such faces each global triple occurs ten times and each quartet four times. The sum of local maxima therefore bounds twenty times the number of selected triples and quartets. On six-point faces use weights three and five. The multiplicities are ten and six, giving a divisor of thirty. To compute a local maximum, enumerate subsets of available triples and add every surviving quartet. Once a triple kills a quartet, later choices cannot restore it. The search prunes only if selecting every remaining triple while keeping all surviving quartets cannot improve the current best.

Only six configurations survive both face bounds. All have empty $S$. Their graphs are the empty graph, one edge, two or three disjoint edges, a triangle, and a triangle with one disjoint edge. For each configuration the checker creates one Boolean variable per available triple or quartet. It imposes the coexistence rules above, all 56 five-point and 28 six-point face inequalities, and total size 81 including the fixed lower sets. All six integer models return infeasible.

Together the eight cases exclude 81. The explicit family attains 80, so $f(8)=80$. The lower-bound certificate is checked by Lean. The upper-bound replay uses C++20, Python and OR-Tools CP-SAT's integer infeasibility result. It does not produce a Lean proof of the upper bound.

Run the full upper-bound check from this directory.

```sh
uv run --no-project --python 3.12 --with ortools==9.14.6206 python check_exact.py
```

## Two direct consequences

Given a union-independent family on $n$ points, adjoin a new point to each member of a uniform layer of the old power set and add these new sets to the family. The new point is private in each added set. The old sets retain their private points. The largest uniform layer supplies $\binom n{\lfloor n/2\rfloor}$ new sets. Applying this standard extension to the displayed family gives $f(9)\ge150$ and $f(10)\ge276$. The same complement construction still has singleton atoms because the enlarged family separates points in both directions. For an old point use an old set omitting the new one, and to separate the new point from a prescribed old one choose a layer member omitting that point. [Related uniform-layer construction, Živković](https://doi.org/10.1016/j.laa.2011.03.061)

A constraint search found the eight-point example. One search extended a published seven-point witness, and a separate search imposed a permutation symmetry on the eight points. The block construction above comes from the symmetric search and can be checked by hand. The extensions on nine and ten points give lower bounds. [Published seven-point witness](https://github.com/willblair0708/verified-combinatorics/tree/main/union-free-A347025)

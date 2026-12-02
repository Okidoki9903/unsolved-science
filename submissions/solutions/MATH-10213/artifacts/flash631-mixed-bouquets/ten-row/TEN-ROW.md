# A degree-six family at every large order

Let $N$ count triangles. At each $N\ge28$, one Skolem or hooked Skolem table and one literal vertex-label set support at least

$$
\frac{2^{\max(0,\lceil(N-94)/12\rceil)}}{(2N+1)(2N)}
$$

pairwise nonisomorphic triangular cacti of maximum degree six or less. Their labels give the ordinary graceful spectrum when $N\equiv0,1\pmod4$. In the other residues they omit vertex mark $3N$ and give differences $1,\ldots,3N-1,3N+1$. In fact the three directed differences at each indexed triangle agree throughout the family. The lower limit of the base-two logarithm of the family size per triangle is at least $1/12$.

## The ten rows

Start from one of the [four explicit pure snakes](https://github.com/Okidoki9903/unsolved-science/pull/3794). Consider consecutive rows whose widths drop by one, whose short gaps drop by two, and whose third labels are all the short gap from the same side. For third labels on the right, use the temporary coordinates $x\mapsto-x$ and sort each triangle in these coordinates. This makes its third label $Q=L+g$. All translation amounts are changed back to the original coordinates when the switch is made.

Choose a start such that the next interval moves its left endpoint. In each ten-row window write $j=0,\ldots,9$, $a_j=\lceil j/2\rceil$, $b_j=\lfloor j/2\rfloor$. Its three marks are

$$
L+a_j,\qquad R-b_j,\qquad Q+a_j-2j.
$$

The single shared mark with the preceding row is $L$. The shared mark with the following row is $L+5$. Denote $L+i$ by $A_i$, and $R-i$ by $B_i$. The original endpoint edges form the path $A_0,B_0,A_1,B_1,A_2,B_2,A_3,B_3,A_4,B_4,A_5$. Each such edge supports a triangle with one private mark.

For the second choice, transpose the private marks of rows 3 and 4, and of rows 6 and 7. For each transposed mark translate its entire row by the difference between its new and old private marks. The translation vector in row order is

$$
(0,0,0,-2,2,0,-1,1,0,0).
$$

The resulting endpoints, in row order, are

| Row | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---|---|---|---|---|---|---|---|---|---|
| Left index $i$ in $A_i$ | 0 | 1 | 1 | 0 | 4 | 3 | 2 | 5 | 4 | 5 |
| Right index $i$ in $B_i$ | 0 | 0 | 1 | 3 | 0 | 2 | 4 | 2 | 4 | 4 |

These ten edges give a tree on the same eleven endpoints. The path from $A_0$ to $A_5$ is $A_0,B_0,A_4,B_4,A_5$. The remaining edges attach the chains $A_0,B_3$, $B_0,A_1,B_1$, $B_4,A_2$, and $A_5,B_2,A_3$. The maximum degree of this tree is three, and each boundary vertex has degree two. The ten private marks still occur exactly once. Replacing each listed tree edge with its full triangle gives a triangular cactus. Neither the set of endpoints nor the set of private marks changed, and translating a row preserves all its signed differences. Thus all outside intersections still occur precisely at the original two boundary vertices.

Leave at least two unchanged rows between chosen windows. Every boundary vertex of a switched window now meets at most its two internal triangles and one exterior triangle. Every interior vertex meets at most three triangles. Incidence in three triangles gives graph degree six. Replacing subpaths by these trees preserves the cactus property.

## How many windows fit?

In the four constructions put $N=4m+r$; here $m\ge7$. The table lists consecutive runs on which the short-gap side is fixed and the width and short gap decrease by one and two respectively. An entry gives an upper bound on the number of such runs. The remaining rows can stay fixed.

| $r$ | Runs | Rows outside the runs | Why the bound applies |
|---:|---:|---:|---|
| 0 | 4 | 3 | Early rows split at one threshold in the strictly decreasing left candidate. The two late bands each use the left. The two exceptions and terminal row are fixed. |
| 1 | 5 | 3 | Each of the two early bands has at most one side change. The last band uses the left. The short, large, and middle exceptions are fixed. |
| 2 | 5 | 3 | B and D each have at most one side change. G uses the right. A, C, and F are fixed. |
| 3 | 6 | 4 | In B the decreasing left candidate crosses one threshold. One excluded value $2s$, for $s=m+1$, can split the left run into three parts. Each of the two late bands uses the left. A, H, C, and the postponed F are fixed. |

The formulas and ordering of the exceptional rows follow the [pure snake proof and its four residue files](https://github.com/Okidoki9903/unsolved-science/pull/3794). The bounds on the short-gap side also follow directly from the fact that the gap drops by two while the left endpoint increases by at most one at each unit step.

Within each run of length $h$, reserve a row at each end. This avoids the exceptional attachments through old private marks. Discard at most one further row to align the first internal move. A group of twelve then consists of ten usable rows followed by two unchanged rows. The parity of the start is the same in all successive groups. Consequently one can use at least $\max(0,\lfloor(h-3)/12\rfloor)$ windows in this run. In particular, twelve times this number is at least $h-15$. The runs cover at least $N-4$ rows and there are at most six runs. The number $k$ of independent choices satisfies $12k\ge N-94$.

## Reading the choices from the graph

Mark one private vertex in each original end triangle, and order the marks. Take the unique path between them in the incidence tree, whose two kinds of nodes are the graph vertices and its triangles. An unchanged row advances the walk through one triangle. At the known start of a window, the first graph vertex strictly after entry is $B_0$ in either choice. Inside the original path it meets two triangles. Inside the switched tree it meets three. This vertex has no contact with the exterior, so its incidence determines the choice. Advance by ten triangles for the original path and four for the switched one. Repeat until the second mark. This reconstructs every binary word even when the number of triangles between the two marks depends on that word.

Different words therefore give different isomorphism types with ordered marks. An unmarked graph has at most $(2N+1)(2N)$ ordered pairs of distinct marked vertices. Dividing $2^k$ by this number gives the bound above.

## Checks and related work

The [replay](check.py) imports the four seed formulas from the bundled [seed checker](seed-check.py), rechecks its Skolem pairs, finds windows from literal labels, and reads each word independently from the incidence tree. It checks the full vertex sets, indexed signed differences, global spectrum, connectivity, incidence-tree counts, and maximum degree. A run with Python 3 tested 1,936 words at 240 orders, including every word in 66 nontrivial families. The consecutive orders were 28 through 260. At each of orders 1000 through 1003 the checker found 81 separated windows.

The bundled seed checker is unchanged from [PR #3794 at commit `52072c45275ca0d22063a6df9f1ca21e4477427f`](https://github.com/flash631/unsolved-science/blob/52072c45275ca0d22063a6df9f1ca21e4477427f/submissions/solutions/MATH-10213/artifacts/flash631-nested-caterpillars/pure/check.py), Git blob `c842a6cd5ca28cb85d7427cd6df33ae6de1f5395`. The proof depends on the four residue constructions and their proofs in that still-open PR. From this directory run `python -I -B check.py`; `--seed-check PATH` selects another copy of the pinned checker. The tests do not replace the unbounded written argument.

An earlier local search identified two- and three-triangle switches and left open the positive-density step on valid snakes at all orders. The present switch uses two transpositions on a ten-row interval of the explicit snake. The published windmill results and Moulton’s pure-snake theorem concern different classes or establish labelability of individual graphs. The source search does not establish publication priority. [Alkasasbeh, Dyer and Shalaby](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [Moulton, *Graceful labelings of triangular snakes*](https://combinatorialpress.com/ars/vol28/)

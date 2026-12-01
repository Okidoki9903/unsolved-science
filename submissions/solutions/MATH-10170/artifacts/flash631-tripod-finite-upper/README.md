# Finite upper bounds for tripod packings

At most **421** disjoint tripods of order 31 and **505** of order 34 can have their centers in the corresponding cube. A center is an integer triple in $[0,n)^3$. Each of its three arms contains $n$ cells starting at the center and extending in one positive coordinate direction. The arms can extend outside the cube.

The theorems `TripodUpper.bound31` and `TripodUpper.bound34` apply to every packing satisfying these conditions. They leave both maximum packing sizes open.

## Counting shared columns

Represent each center $(x,y,z)$ by color $z$ in cell $(x,y)$. Two centers that fail to increase or decrease together in at least two coordinates meet at their coordinatewise maximum. It follows that each color occupies distinct rows and columns. The row and column of a filled cell share only the color at that cell. This is the induced-matching representation described by Aronov and coauthors. [Section 4.3, *More Turán-Type Theorems for Triangles in Convex Point Sets*](https://doi.org/10.37236/7224)

Write $r_x$ and $d_j$ for the numbers of filled cells in row $x$ and column $j$. At a filled cell, $h_{xj}=n+1-r_x-d_j$ counts the colors missing from both. Suppose two distinct rows $x,u$ share $c_{xu}$ filled columns, one of them $j$. For each of the other shared columns $k$, the color at $(u,k)$ occurs in neither row $x$ nor column $j$. Those colors are distinct, so $c_{xu}-1\le h_{xj}$.

Sum over shared columns, then over ordered pairs of distinct rows. The result is

$$
\sum_{x\ne u}c_{xu}(c_{xu}-1)
\le \sum_{(x,j)\;\mathrm{filled}}h_{xj}(d_j-1).
$$

The same count holds with rows and columns exchanged. Adding the two right sides gives $\sum h_{xj}(n-1-h_{xj})$. The sum of $c_{xu}$ over ordered row pairs is $\sum_j d_j(d_j-1)$. Each of these sums can be bounded using $v(v-1)\ge 2tv-t(t+1)$ for integers $v,t$, which follows from $(v-t)(v-t-1)\ge0$.

The Lean theorem `countCertificate` applies this inequality to degrees, shared-column counts and missing-color counts, using integer parameters $a,b,k$, respectively. For a packing of size $m$ it gives the following two certificates.

| Order | $(a,b,k)$ | Necessary inequality | Upper bound |
|---:|---:|---:|---:|
| 31 | $(13,5,4)$ | $962m\le405604$ | 421 |
| 34 | $(14,6,5)$ | $1148m\le579768$ | 505 |

For comparison, Östergård and Pöllänen determined $f(10)=32$ and $f(11)=38$, and tabulated constructive lower bounds through order 26. Tiskin proved the asymptotic upper bound $f(n)=o(n^2)$. The two integer certificates here concern specific side lengths. [Östergård and Pöllänen, Table 1](https://doi.org/10.1007/s00454-018-0012-2) · [Tiskin, *Packing tripods: Narrowing the density gap*](https://wrap.warwick.ac.uk/id/eprint/31862/)

## Check the proof

The source imports only Lean's `Std`. From the repository root, with its pinned Lean toolchain installed, run

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10170/artifacts/flash631-tripod-finite-upper/TripodUpper.lean
```

The checker compiles the proof, replays its declarations in an independent kernel check and audits their axiom dependencies.

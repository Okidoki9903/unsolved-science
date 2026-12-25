# A Rosa labeling for every fully decorated windmill

Let $r\ge1$. Join $r$ triangles at one common vertex, and attach one pendant triangle at a noncentral vertex of each. The resulting triangular cactus has $n=2r$ triangles, $2n+1$ vertices and $3n$ edges. It has a graceful labeling for $n\equiv0\pmod4$ and a strict near-graceful labeling for $n\equiv2\pmod4$. In the latter case labels lie in $[0,3n+1]$ with $3n$ omitted, and the differences are $[1,3n-1]\cup\{3n+1\}$.

For every even $n\ge64$ there is a unique representation $n=12L+2k$ with $L\ge5$ and $k\in\{2,3,4,5,6,7\}$. The large-order proof uses four-mark rulers supplied by [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4), using the theorem number in their open manuscript. The paper appeared in the [Journal of Combinatorial Theory, Series A](https://doi.org/10.1016/j.jcta.2026.106199). Their theorem says that an $(L,4,3)$ perfect system of difference sets exists for every $L\ge5$: its $L$ four-mark rulers have the positive differences $3,4,\ldots,6L+2$, once each. The arm tables and caps below translate those rulers into cactus labels.

The separate [tree-lift construction](../tree-lift/TREE-LIFT.md) imposes an additional consecutive-label property on an underlying tree for certain orders. The all-order result here does not claim that property.

## Six arms from each ruler

Let the successive gaps of four increasing marks be $a,b,c$. Write $A=6a,B=6b,C=6c,D=A+B,E=B+C,F=A+B+C$. The ruler's six positive differences are distinct. Interpret $(h,j,x,y)$ as the triangles $(0,h,j)$ and $(j,x,y)$. Use the following six rows.

| $h$ | $j$ | $x$ | $y$ |
|---|---|---|---|
| $A+1$ | $F-1$ | $C+2$ | $E$ |
| $C-1$ | $F+1$ | $A$ | $D-1$ |
| $C-2$ | $F-2$ | $C$ | $E+1$ |
| $D+1$ | $F+2$ | $A+2$ | $D+2$ |
| $E+2$ | $F$ | $C+1$ | $E-2$ |
| $E-3$ | $F-3$ | $A-2$ | $D$ |

For each of the six symbols $V$, the edges of these rows use $V-3,V-2,V-1,V,V+1,V+2$ once each. This is an identity in $a,b,c$, verified by forming $h,j,|h-j|,|j-x|,|j-y|,|x-y|$ row by row and collecting terms. For example the first row gives $A+1,F-1,E-2,D-3,A-1,B-2$. Every nonzero vertex is a symbol and offset from the same list, and the 24 ordered symbol-offset pairs in the table are distinct. The ruler differences partition $[3,6L+2]$, so the six-term intervals are consecutive and disjoint. Thus the union of all $6L$ arms has no vertex collision away from zero, and its differences fill $[15,36L+14]$ exactly.

## Replacing the maximal ruler

Use threshold $c_0=3$. The full set of differences on the rulers is $[3,6L+2]$. Exactly one ruler has largest difference $6L+2$. For this ruler $F=36L+12$. Keep the six rows on every other ruler and replace the six rows on the maximal ruler by the following eight.

| $h$ | $j$ | $x$ | $y$ |
|---|---|---|---|
| 9 | 10 | 2 | 13 |
| 12 | 14 | 1 | 8 |
| $E+1$ | $B$ | $D-3$ | $D+1$ |
| $E$ | $B+2$ | 4 | $E+2$ |
| $A-2$ | $F-3$ | $C$ | $E-3$ |
| $D-1$ | $F-2$ | $C-2$ | $E-1$ |
| $D+2$ | $F-1$ | $A-3$ | $A+2$ |
| $C+2$ | $F$ | $C-1$ | $E-2$ |

The resulting local edge multiset is the six original intervals, with $F+1,F+2$ deleted and $[1,14]$ added. Subtracting the same six pairs per row checks this as an integer coefficient identity. Each nonzero vertex is a different formal mark, either in $[1,14]$ or in one of the retained intervals of the maximal ruler. Since the least ruler difference is three, the first high interval starts at 15. All signs in the local edge identity are therefore valid. The resulting $6L+2$ arms have $12L+4$ triangles and use the edge lengths $1,\ldots,36L+12$.

For the ordinary orders $n=12L+8$, replace the same maximal ruler by the following ten arms.

| $h$ | $j$ | $x$ | $y$ |
|---|---|---|---|
| 8 | 14 | 2 | 11 |
| $D-1$ | $B+1$ | 4 | $E+1$ |
| $F+1$ | $C+1$ | $E$ | $F+2$ |
| $F+4$ | $C+2$ | $E+2$ | $F-1$ |
| $E-2$ | $E-1$ | $B$ | $B+2$ |
| $F+8$ | $F-3$ | $C-1$ | $E-3$ |
| $F+11$ | $F-2$ | $A-2$ | $D$ |
| $A+1$ | $F+3$ | 3 | $A+2$ |
| $F+6$ | $F+10$ | 1 | $F$ |
| 7 | $F+12$ | 5 | $F+7$ |

The six differences from each row, collected as above, give all six original bands together with $1,\ldots,14$ and $F+3,\ldots,F+12$. The 40 nonroot marks are distinct within these bands. The two new intervals are outside every old ruler band. The graph has $6L+4$ arms with differences $1,\ldots,36L+24$.

## The other four residue cases

For threshold three the six-row construction has edge differences $[15,M]$, $M=36L+14$. Four additional certificates give $k$ complete arms for $k=3,5,6,7$. Their nonzero vertex labels and their differences lie in the unused low and high intervals. Writing $H=M+6k-14$, the new edge differences are $[1,14]$, $[M+1,H-1]$, and $H+(k\bmod2)$. Each certificate lists every mark as a low integer or as $M$ plus a positive integer. Thus each same-band edge is constant and each cross-band edge has the form $M+e$. Direct subtraction verifies these identities uniformly in $L$. [Three-arm cap](cap-14-3.json) · [Five-arm cap](cap-14-5.json) · [Six-arm cap](cap-14-6.json) · [Seven-arm cap](cap-14-7.json)

The two exceptional maximal-ruler tables give $k=2,4$, counted by the net number of added arms. As $k$ ranges from 2 through 7, $12L+2k$ takes all six even residues modulo twelve. Since $L$ can be any integer at least five, these six constructions cover every even $n\ge64$, with ordinary spectrum when $4\mid n$ and near-graceful spectrum otherwise. At $L=5$ the four cap assemblies were independently evaluated at $n=66,70,72,74$ and passed literal graph and spectrum checks. The two exceptional tables give $n=64,68$ at the same boundary.

## The remaining finite orders

The files [ordinary-small.json](ordinary-small.json) and [strict-small.json](strict-small.json) give literal arms for the 15 orders $4,8,\ldots,60$ and the 16 orders $2,6,\ldots,62$, respectively. Each is checked directly against the full spectrum and graph incidence conditions. Together with the six residue cases above, these 31 finite witnesses prove the stated result at every order.

## Verification and scope

Run `python -I -B check.py` or `python -I -B referee.py`. Both entry points run the same standard-library verifier. For SIX, EIGHT and TEN, it computes the six edge differences of every arm as integer coefficient tuples. The verifier selects a sign only when all variable coefficients are nonnegative and the expression is positive at $A,B,C\ge18$; this proves the sign for the entire stated domain, including constant differences. It also checks that the symbolic nonzero labels are distinct and belong to the displayed edge bands. For each cap it uses the same method with $M\ge194$, and checks all labels and edge forms against its required low and high bands. The two exceptional templates use the largest ruler: no other ruler uses any of its difference bands, and the added low and upper bands are disjoint from the retained bands.

The literal checks reconstruct each graph from its arms, count vertices and edges, recover one pendant per vane from adjacency, and compare every difference with the full target spectrum. They also require all nonzero vertex labels to lie in that spectrum, including omission of $3n$ for strict near-gracefulness. The verifier checks all 31 small graphs and all six complete boundary graphs at $n=64,66,68,70,72,74$, and rejects one deliberately corrupted graph. The general conclusion uses the exact coefficient and sign checks plus the cited ruler-existence theorem; the boundary graphs are examples, not a substitute for the all-order argument. Lean 4.36.0 checks the all-order graph construction assuming the published ruler-existence theorem. [Standalone proof and replay](../windmill-lean/README.md) [Verifier](referee.py) · [Table definitions and entry point](check.py) · [Expected replay](replay.json)

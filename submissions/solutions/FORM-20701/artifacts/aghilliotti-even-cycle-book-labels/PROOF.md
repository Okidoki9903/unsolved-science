# Super edge-magic total labels for every even-square (4,3)-cycle book

Section 5, Problem 1 of Swita et al. asks for a super edge-magic total labeling of a book with an even positive number of square pages and any number of triangular pages at least three. The construction below gives a labeling for every positive number of triangular pages. The cases of one or two triangular pages already appear in the source. [Swita et al., 2025, §5, Problem 1](https://doi.org/10.1155/ijmm/5582258)

An open contribution in the same catalog entry treats Problem 2 by bounding the triangular page count for odd square counts and reducing residual instances to exact cover. [Repository PR #957](https://github.com/Okidoki9903/unsolved-science/pull/957)

## The labels

Write the number of square pages as $\alpha=2r$ and the number of triangular pages as $\beta=b$. All pages share one edge, the spine. The graph has $p=4r+b+2$ vertices and $q=6r+2b+1$ edges. Give the ends of the spine labels 1 and $p$.

For each $j=0,\ldots,r-1$ let $d_j=r-j$. Use the following two middle labels, with division by 2 rounded down.

| Index $j$ | $u_j$ | $t_j$ |
| --- | --- | --- |
| Even | $r+2+\lfloor j/2\rfloor$ | $2r+2-\lfloor j/2\rfloor$ |
| Odd | $2r+3+\lfloor j/2\rfloor$ | $3r+2-\lfloor j/2\rfloor$ |

The $2r$ labels are distinct and lie in $[r+2,3r+2]$. Within each parity, the $u_j$ increase, the $t_j$ decrease, and the largest $u_j$ is less than the smallest $t_j$. In the even case the latter gap is $r-2k$, where $k$ is the largest $\lfloor j/2\rfloor$ in the even case. It is positive because $2k<r$. In the odd case that gap is $r-1-2k$, positive because $2k+1<r$. Every even label is at most $2r+2$, whereas every odd label is at least $2r+3$. Direct subtraction gives $t_j-u_j=d_j$.

Orient each square's three-edge path between the spine ends from 1 to $p$. For each $j$, use the two paths
$$
1,\ u_j,\ d_j+1,\ p
\qquad\text{and}\qquad
1,\ p-d_j,\ t_j,\ p.
$$
As $j$ varies, the small labels $d_j+1$ fill $[2,r+1]$ and the large labels $p-d_j$ fill $[p-r,p-1]$. The middle interval $M=[r+2,p-r-1]$ has $2r+b$ members and contains all $u_j,t_j$, since $b\ge1$. Use its $b$ remaining labels for the third vertices of the triangular pages. This labels every vertex bijectively: the two spine labels, the small and large labels, and the middle interval partition $[1,p]$.

## Every edge sum

The nonspine edges incident to 1 have sums in $[r+3,p]$, with exactly the values $1+t_j$ missing. The first square of each pair has internal edge $u_j+(d_j+1)=1+t_j$, filling those gaps.

The nonspine edges incident to $p$ have sums in $[p+2,2p-r-1]$, with exactly the values $p+u_j$ missing. The second square of each pair has internal edge $(p-d_j)+t_j=p+u_j$, filling those gaps. The spine contributes $p+1$. Hence all $q$ vertex sums are distinct and form the interval
$$
[r+3,\,2p-r-1]=[r+3,\,7r+2b+3].
$$
Give an edge with vertex sum $s_e$ label $p+q+r+3-s_e$. Edge labels range bijectively from $p+1$ to $p+q$, and every edge has total $p+q+r+3=11r+3b+6$. This proves the requested super edge-magic total labeling.

The two middle-label rows can also be obtained by taking adjacent pairs along the alternating-extremes permutation $0,r,1,r-1,\ldots$ and putting adjacent pairs of opposite index parity in intervals translated by $r$. This explains the choice of differences $1,\ldots,r$. The construction has one formula for each parity of the page-pair index, independent of the number of triangles.

## Reproduction

From this directory run `python3 verify.py` to check explicit vertex and edge assignments on the included range and sample larger inputs. The algebraic argument holds for every $r\ge1$ and $b\ge1$. In Lean, bookEndpoints assigns both endpoints to each actual edge occurrence. The theorem book_super_edge_magic proves the vertex label range and injectivity, bijective edge labels and every edge total for all parameters. Distinct page interiors follow from the two distinct small and large vertex types, endpoint_injective for the middle square vertices, and the disjoint middle complement used for the triangle vertices. From the repository root, run `python3 tools/lean_check.py --require-compile <path-to-EvenBooks.lean>` with the pinned toolchain.

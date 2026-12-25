# Rosa labellings of triangular cacti with at most two cut vertices

Take one triangle containing two designated vertices $u,v$, and add $a$ bare triangles at $u$ and $b$ at $v$. Each new triangle shares just its designated hub with the rest of the graph. Put $n=1+a+b$. This graph has an injective vertex labelling in $[0,3n]$ with edge differences $[1,3n]$ for $n\equiv0,1\pmod 4$. For $n\equiv2,3\pmod4$, it has an injective vertex labelling in $[0,3n+1]$ with edge differences $[1,3n-1]\cup\{3n+1\}$. Intervals in this note contain the integers.

This covers exactly the triangular cacti with at most two cut vertices, assuming at least one triangle. When there are two cut vertices, the unique path between them in the block-cut tree must pass through a single block. Otherwise an internal cut-vertex node on that path gives a third cut vertex. Every remaining triangle meets one of these two, and the other two vertices of that triangle are private to it. With at most one cut vertex the graph is a single triangle or a windmill.

## The starting labelling

Choose any Skolem pairing $\{(p_j,q_j):1\le j\le n\}$ with $q_j-p_j=j$. All $2n$ positions are distinct. Their set $P$ is $[1,2n]$ at ordinary orders $n\equiv0,1$, or $[1,2n-1]\cup\{2n+1\}$ at hooked orders $n\equiv2,3$. These pairings exist in the indicated congruence classes. [Skolem (1957)](https://doi.org/10.7146/math.scand.a-10490) · [O’Keefe (1961)](https://doi.org/10.7146/math.scand.a-10624) · [Definitions and windmill construction, Alkasasbeh et al. (2025), §2](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)

The $n$ triangles $(0,n+p_j,n+q_j)$ give the required edge differences on a single windmill. Its radial edges carry the differences $n+P$; its opposite edges carry $[1,n]$. If $\min(a,b)=0$, this already proves the claim, including all orders one and two. Assume henceforth $n\ge3$ and, after exchanging names, $1\le b\le\lfloor(n-1)/2\rfloor$.

Choose a position $p_*=2n-d$ as follows.

| $n\bmod4$ | 0 | 1 | 2 | 3 |
|---|---:|---:|---:|---:|
| $d$ | 0 | 1 | 2 | 1 |

In each case $p_*\in P$, $k=n-d$ is a positive even integer, and precisely $d+1$ positions are at least $p_*$. Write $H=n+p_*$. Keep fixed every triangle containing any position at least $p_*$, including the unique triangle containing $p_*$ itself. This last triangle will be the bridge, with vertices labelled $0,H$ and its third label.

## Choosing which triangles to reflect

Reflecting a triangle means replacing its three vertex labels $x$ by $H-x$. It preserves every edge difference and moves the hub from zero to $H$. For a free triangle, each position $q$ is less than $p_*$, so its reflected outer label $H-(n+q)=p_*-q$ lies strictly between zero and $H$. Reflected labels are mutually distinct; unreflected outer labels are mutually distinct. A reflected outer label from position $q$ could equal an unreflected outer label from position $p$ precisely when

$$
                      p+q=k .
$$

Every position of a fixed triangle is at least $p_*-n=k$, since its two positions differ by at most $n$. It therefore cannot participate in such a collision. For the $N$ free triangles, join two distinct indices by a graph edge if some pair of their positions sums to $k$. To avoid every collision, reflect a union of connected components. Self-pairs and pairs whose two positions are in the same triangle impose no constraint.

There are at most $k/2-1$ unordered unequal pairs of positive integers summing to the even integer $k$. Writing $E$ for the actual edge count, we have $E\le k/2-1$ after dropping repeated edges. At most $d+1$ triangles are fixed, so $N\ge n-d-1=k-1$. In particular $2E<N$.

**Component lemma.** If a graph has $N$ vertices and $E$ edges with $2E<N$, a union of components exists of every size from zero through $N$. To prove this, let $s$ count singleton components and let $t_1,\ldots,t_\ell\ge2$ be the remaining component sizes. Connectivity gives $E\ge\sum_i(t_i-1)$ and $N=s+\sum_i t_i$, hence

$$
                    \sum_i(t_i-2)<s .
$$

In particular $s\ge1$ and $t_i\le s+1$ for every $i$. Singletons alone realize $[0,s]$. If the components already considered realize $[0,T]$ with $T\ge s$, adding size $t_i$ realizes also $[t_i,t_i+T]$. These intervals have no integer gap, proving the lemma by induction.

For the four rows of the table, $N\ge n-1,n-2,n-3,n-2$, respectively. Each bound is at least $\lfloor(n-1)/2\rfloor$ for the applicable $n\ge3$; in the third row $n\ge6$. Choose components totaling $b$ and reflect precisely those triangles. Every remaining triangle is incident with label 0; exactly the bridge among them includes $H$. The reflected triangles all meet at $H$, have no other vertex in common, and have no further intersection with the unreflected triangles. Their outside labels are in the original allowed range. The resulting labelled graph has the required two hub loads and the unchanged full edge spectrum. This completes the proof for all $a,b$.

## Check and literature

The argument is uniform in the choice of the Skolem pairing. As a direct implementation check, [verify_two_hubs.py](verify_two_hubs.py) enumerates every ordinary or hooked pairing through order nine, constructs each possible split up to interchange of the hubs, and checks the vertex count, the spectrum of all edges, hub multiplicities and the bridge. It uses integer arithmetic and the Python standard library.

~~~bash
python -I -O -B verify_two_hubs.py
~~~

The companion [Reflection.lean](Reflection.lean) proves the component subset-sum lemma from the spanning-tree edge bound, preservation of absolute differences under reflection, and injectivity of the outer labels when the move choice agrees on complementary positions. The pairing existence and the construction of the conflict graph are supplied by the mathematical proof above. The project checker compiled the Lean file and independently rechecked its exported terms with Lean 4.36.0 (40 declarations).

The exhaustive check gave 3,342 pairings and 15,954 verified splits. Three damaged versions of a five-triangle example also had to fail for the expected reason, namely an incorrect hub load, a repeated edge difference and a collision between outer labels.

Dyer et al. proved the two-pendant case, and Alkasasbeh et al. proved the three-pendant case. An affine construction in #3754 treats four and five off-hub triangles at every feasible order. Padding a fixed rooted core with a sufficiently large fan also covers families in which the number of off-hub triangles stays fixed. Here both hub loads can grow together, and every pair is covered by the same reflection argument. The full conjecture for arbitrary triangular cacti remains open. [Dyer et al. (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al. (2025)](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [Companion submission #3754](https://github.com/Okidoki9903/unsolved-science/pull/3754)

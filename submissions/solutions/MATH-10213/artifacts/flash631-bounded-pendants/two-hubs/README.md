# Adding fans at two prescribed vertices of any triangular cactus

Let $G$ be a triangular cactus with $e\ge1$ triangles, and mark any two distinct vertices. Attach $a$ new bare triangles at one vertex and $b$ at the other. Each new triangle introduces two private vertices. Write $n=e+a+b$. For **every** split $(a,b)$, the resulting cactus has Rosa's prescribed labelling whenever

$$ n\ge 567e+286. $$

The two marked vertices may be any distance apart. Either may have had degree two in $G$. One can put label zero at a marked vertex receiving the larger number of new triangles. The sum of the two fan sizes determines the sufficient bound.

## Installing the prescribed core

Call the marked vertex with the larger added fan $o$, and call the other $v$. Use the [linear construction](../linear/README.md) on all $e$ triangles of $G$. It allows any proper three-colouring in which $o$ has colour A. We can give $v$ colour C. Indeed, the unique path between the two vertices in the block–vertex incidence tree visits a sequence of graph vertices. Colour these from A to C with adjacent colours different. Such a walk on three colours exists at every positive length: for an odd length begin with A,C, for an even length begin with A,B,C, and insert as many A,B,A excursions at the start as needed. Give the third vertex in every path triangle its remaining colour, and extend the colouring down each remaining branch.

Put $D=3e$, $p=4\lceil 7e/4\rceil$, $q=3p+1$, and $S=3q+1=9p+4$. The linear construction gives a labelled copy of $G$ with $S-e$ additional bare triangles at $o$. Its labels are of two kinds: fixed low integers between $0$ and $S$, and high integers $h+i$ with $1\le i\le2S$, where $h$ can be any integer at least $S$. The label of $o$ is zero. The edge differences are exactly $[1,S]\cup(h+[1,2S])$. In particular, a vertex of colour C has a high offset $U=4q+2+t$ for some $-D\le t\le2D$. Thus

$$ S<U\le 2S. $$

For the lower bound subtract $S$ and use $q+1-D>0$. The upper bound follows from $2D\le2q$. This separation between the second marked vertex and the low labels will prevent new petals from meeting the wrong core vertex.

Set $R=3S+1$ for $n\equiv0,1\pmod4$ and $R=3S+2$ for $n\equiv2,3\pmod4$. Extend the seed at $o$ by $R-S$ further ordinary windmill triangles from a Langford pairing of defect $S+1$, translating its slots by $2S$. Use a perfect pairing at the first two residues and a hooked pairing at the other two. Here $S\equiv0\pmod4$. The perfect length $2S+1$ is $1\pmod4$, and the hooked length $2S+2$ is $2\pmod4$. Both meet the size condition for this odd defect. All new vertices have high labels. The enlarged seed consists of the original core and exactly $R-e$ bare triangles at $o$. Its low labels remain in $[0,S]$, and its edge differences become $[1,R]\cup(h+P_R)$, where

$$P_R=\{1,\ldots,2R-1\}\cup\{2R+\epsilon\},\qquad
\epsilon=\begin{cases}0&n\equiv0,1\pmod4,\\1&n\equiv2,3\pmod4.\end{cases}$$

The marked offset $U$ is unchanged and $U<R$. [Simpson, *Langford sequences: perfect and hooked*, existence conditions](https://doi.org/10.1016/0012-365X(83)90008-0)

## Filling the middle differences and splitting the fans

It suffices that $n\ge3R+1$. Put $m=n-R$ and evaluate the enlarged seed at $h=3n-2R=n+2m$. Take a **perfect** Langford pairing of length $m$ and defect $R+1$ on $[1,2m]$. Its gaps are $R+1,\ldots,n$. The length condition is $m\ge2R+1$. If $R=3S+1\equiv1\pmod4$, the defect is even and $m\equiv3,0\pmod4$. If $R=3S+2\equiv2\pmod4$, the defect is odd and $m\equiv0,1\pmod4$. Thus the required perfect pairing exists in both cases. For each pair $(x,y)$ put a triangle $(0,n+x,n+y)$ at $o$. These triangles add differences $[R+1,h]$, precisely filling the space between the two parts of the seed spectrum. Together the edge differences are $[1,3n-1]\cup\{3n+\epsilon\}$.

The label of $v$ is $T=h+U$. To move a new triangle from $o$ to $v$, replace each of its labels $z$ by $T-z$. Its outside vertices then have labels $2m+U-x$ and $2m+U-y$. Each lies in $[U,2m+U-1]$, strictly above the seed's low labels and strictly below its high labels because $U<R<n$. The stationary new outside labels lie in $[n+1,h]$, which also avoids every seed vertex. Reflection preserves all three edge differences and produces distinct outside labels among all moved triangles.

A moved outside vertex from slot $y$ can meet a stationary outside vertex from slot $x$ only when

$$ x+y=n-2R+U. $$

Make a graph on the $m$ pairs. Join two distinct pairs if they have slots satisfying this equation. Its number of edges $E$ is at most the number of unordered pairs of distinct positive integers with the indicated sum. Consequently $2E\le n-2R+U<m$ because $U<R$. Moving a union of whole connected components avoids every mixed collision.

For completeness, a graph with $m$ vertices and $2E<m$ has a union of components of every size from zero to $m$. If $s$ components are singletons and the others have sizes $t_i\ge2$, each of those has at least $t_i-1$ edges. Hence $\sum_i(t_i-2)<s$. In particular $s\ge1$ and each $t_i\le s+1$. The singleton components realize every size in $[0,s]$. Adding a component of size at most $s+1$ to an already available interval $[0,L]$, $L\ge s$, extends it to $[0,L+t_i]$ without an integer gap. [Two-hub reflection argument](https://github.com/Okidoki9903/unsolved-science/pull/3756)

The larger requested fan has at least $(n-e)/2\ge R-e$ triangles, enough to place the seed. The remaining $m$ triangles can therefore be divided in exactly the requested proportions. Finally $p\le7e+3$, $S\le63e+31$, and $3R+1\le9S+7\le567e+286$. This proves the stated bound.

## A criterion using two vertices of the final graph

In a given triangular cactus choose any distinct $u,v$, and let $d$ be the number of triangles incident to **neither** vertex. Then $n\ge1134d+1420$ suffices for Rosa's labelling. To see this, keep the path between $u$ and $v$ in the incidence tree and delete bare triangles at either marked vertex outside the path. The remaining core has at least one triangle. It has $d$ triangles missing both marks, and at most two path triangles containing a mark. Every other retained triangle containing a mark has a non-private vertex on a branch off the path. Through that vertex it meets a triangle missing both marks. Distinct retained triangles of this kind lead to distinct branches of the incidence tree. There are therefore at most $d$ of them, giving $e\le2d+2$. The removed triangles are exactly two bare fans to which the theorem applies.

The earlier windmill constructions give methods for appending triangles at one hub. Here the two marked vertices are chosen before the labelling. The packing of the edge differences leaves a complete interval for a second set of triangles, and the reflection argument permits any division of that set between the two vertices. [Dyer et al., Corollary 4.1](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=17) · [Alkasasbeh, Theorem 2.4.3](https://files01.core.ac.uk/download/491343147.pdf#page=66)

## Independent replay

Run from this directory with the shared linear seed implementation.

~~~sh
python -I -B check_two.py ../linear/linear.py
~~~

The checker exercises every nonroot mark in every ordered parent history through four blocks, giving 944 cases. Different histories can represent the same cactus. It places the mark in color C by reordering the two new vertices in each affected triangle, then checks the linear seed and the marked offset.

Four tests use a two-block core with nonadjacent marks at final orders 40, 121, 43 and 130. They realize every remaining split of the bulk triangles and give 284 graphs across all four residues. Six split sizes each on a three-block path and a five-block branched core add 12 graphs at orders 1,984 and 2,956. Each test checks the distinct vertex labels, both marked hub incidences, and the full edge spectrum. [Replay program](check_two.py) · [Exact record](verification.json)

The `CactusTwo` namespace in the shared Lean file checks the marked offset, reflected label range, collision equation, conflict-edge budget, available fan sizes, four bulk congruences and both two-vertex thresholds. The written proof gives the incidence-tree and graph arguments and uses Simpson's theorem to obtain pairings at arbitrary admissible lengths. [Lean arithmetic](../Extend.lean)

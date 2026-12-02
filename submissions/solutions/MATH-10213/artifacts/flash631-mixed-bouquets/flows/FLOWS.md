# Integral flows classify a family of gracefully labelled triangular cacti

Let \(m\ge1\) and \(m\equiv0,1\pmod4\). On \(49m+8\) triangles there is a family of ordinary gracefully labelled cacti with exactly
\[
|\{x\in\mathbb Z_{\ge0}^{\binom{m+1}{2}}:
  \operatorname{netflow}(x)=(4,0,\ldots,0,-4)\}|
\]
unlabelled shapes. The arcs are all \(i\to j\) with \(0\le i<j\le m\), and netflow means outgoing minus incoming flow. Every shape has maximum degree 114. Within this family the literal vertex labels and all indexed, directed edge differences agree. The same count holds with maximum degree 118 on \(49m+10\) triangles under the strict hooked convention. There the labels omit \(3N\), and the differences are \(1,\ldots,3N-1,3N+1\), where \(N\) is the triangle count.

The count is exact for the two-origin construction below. Other cacti may realize the same labels and differences.

## Two origins for each ruler

Take a graceful snake of \(m\) triangles, rooted at a private vertex of its first triangle with label zero. Such a choice exists in the ordinary residues. In the explicit constructions cited here the first triangle spans the entire label interval. At most one endpoint of this interval continues into the second triangle. Reflecting about \(3m\) makes a private endpoint zero if necessary. [Ordinary seeds with \(m\equiv0\)](https://github.com/flash631/unsolved-science/blob/52072c45275ca0d22063a6df9f1ca21e4477427f/submissions/solutions/MATH-10213/artifacts/flash631-nested-caterpillars/pure/ZERO.md) · [Ordinary seeds with \(m\equiv1\)](https://github.com/flash631/unsolved-science/blob/52072c45275ca0d22063a6df9f1ca21e4477427f/submissions/solutions/MATH-10213/artifacts/flash631-nested-caterpillars/pure/ONE.md)

Number the blocks \(0,\ldots,m-1\). In each block designate slots \(0,1,2\) for its parent, its forward joint and its private side vertex. At the last block choose either child as slot 1. For marker purposes use index \(m\) for the end of the snake. This end contributes no block or choice.

The construction works with \(L\ge1\) four-mark rulers whose six positive differences each partition \([1,6L]\) collectively. Set \(s=6L\) and \(K=12L+1\). Keep the singleton copy with digit zero at every vertex. For each ruler \(X\), each block and each of the twelve even permutations \(p\) on four slots, use the vertex labels
\[
K f_h + X_{p(h)}-X_{p(d)},\qquad h=0,1,2 .
\]
Choose \(d=0\) (concentrate) or \(d=3\) (spread) independently for each pair of a ruler and a block, with \(d=0\) mandatory at block 0. Multiplication of all local digits by any fixed block sign gives the same argument.

For any two distinct slots, the even permutations run through all twelve ordered pairs of distinct ruler marks. Consequently both child slots always receive the twelve signed ruler differences, once each. At a spread block the parent digits have this same inventory. At a concentrated block they are all zero. Every nonzero old label \(f\) therefore produces exactly the cell \(Kf+[-s,s]\), taking the singleton and all rulers together. Every new triangle meets the earlier graph at its prescribed parent alone. The cells are disjoint, and each parent mark used in a row already exists. The result is a cactus.

Subtracting two labels in the same row cancels \(X_{p(d)}\). The difference at every indexed and ordered pair of endpoints is therefore fixed under the choices. An old positive edge length \(a\) supplies the interval \([Ka-s,Ka+s]\). Over the old snake these intervals tile \([s+1,3Km+s]\). The vertex set is zero together with the cells just described.

For \(L=4\) take the rulers \((0,1,7,23),(0,2,14,19),(0,3,13,21),(0,4,15,24)\). Attach the eight ordinary or ten hooked bare root triangles of the split cap. In the ordinary case the cap supplies \([1,24]\). In the hooked case seven low triangles supply \([4,24]\), and the three high triangles supply \([1,3]\) and six lengths above \(147m+24\), skipping \(147m+30\). The cap is independent of all choices. [Rulers and cap pairings](https://github.com/flash631/unsolved-science/blob/6090330c3c03dcacb28d1f1b19e47a4ebc193646/submissions/solutions/MATH-10213/artifacts/flash631-mixed-bouquets/columns.py)

## What the unlabelled graph remembers

The singleton gives a backbone of \(m\) triangles. For one ruler, let \(0=i_0<i_1<\cdots<i_r=m\) list its concentrated sites, followed by the end marker. At a concentrated site all twelve of the ruler's new triangles attach to the singleton parent. Until the next concentrated site, each forward child has exactly one continuation and each side child is private. At the next concentration the twelve old arms end. Their twelve successors start on the backbone at that site. Thus the segment \(i\to j\) creates twelve pendant pure snakes of \(j-i\) triangles at site \(i\). Their far ends attach nowhere else. This also explains why the last block has a choice while index \(m\) has none.

For \(L\) rulers let \(x_{ij}\) count segments \(i\to j\). The array \(x\) is an integral flow of value \(L\). Conversely, repeatedly following positive arcs from source to sink and subtracting one on the resulting path decomposes every such flow into \(L\) paths. The network is acyclic and conservation prevents a path from stopping at an intermediate site. Assign the paths to rulers in any order. Attaching \(12x_{ij}\) pure snakes of length \(j-i\) to backbone site \(i\) specifies the entire unlabelled graph.

To recover the array, first recover the root. With \(c\ge2\) bare cap triangles it has incidence degree \(12L+1+c\), where incidence degree counts triangles at a vertex. Every other backbone joint belongs to at most \(12L+2\) triangles, and every vertex off the backbone belongs to at most two. Hence the root is the unique vertex of maximum graph degree \(2(12L+1+c)\). In the uncapped construction the root is still intrinsic: its incidence degree is \(12L+1\), while all other vertices of incidence degree at least three have degree \(2\bmod 12\).

Starting at the root, subtract \(c\) from the number of bare triangle branches. At each site group its forward triangle branches by exact rooted isomorphism type. Each pure-snake branch of length \(\ell\) occurs \(12x_{i,i+\ell}\) times, plus one if the singleton continuation has that same type. Integer division of its multiplicity by 12 recovers \(x_{i,i+\ell}\). Exactly one type has remainder one, the type of the singleton continuation. Its triangle has a private side child and its forward child carries the next site's branches. Select any copy of this type and continue. At the last triangle both children are private. This procedure also covers a singleton continuation that is a bare triangle or that is a pure snake of any greater length. Removing a cap triangle of a given type or choosing among equal copies does not affect the result.

An incidence-tree centroid need not identify the root. Let \(N=Km+c\), and let \(b=m+12\sum_{1\le i<j\le m}(j-i)x_{ij}\) count triangles in the singleton root branch. The other root branches have at most \(m\) triangles each. A branch of \(u\) triangles contributes \(3u\) incidence-tree nodes after deleting the root. Thus for \(L\ge1\) the root is a centroid precisely when \(6b\le3N+1\). This inequality is always strict when it holds because the two sides differ modulo three. Concentrating all layers at site 1 yields \(b=1+K(m-1)\), which exceeds the threshold in the four- and five-block examples.

## Schedules producing each shape

Let \(h_i=\sum_{j>i}x_{ij}\). At each site \(i<m\) the \(h_i\) arriving ruler names can be assigned to the outgoing destinations in \(h_i!/\prod_{j>i}x_{ij}!\) ways, including \(h_0=L\) at the source. The number of ordered schedules giving a specified shape is therefore
\[
\prod_{i=0}^{m-1}\frac{h_i!}{\prod_{j=i+1}^{m}x_{ij}!}.
\]
For instance, exchanging the suffixes of paths \(0,1,2,3,4\) and \(0,2,4\) at 2 gives paths \(0,1,2,4\) and \(0,2,3,4\). The path multiset has changed while the flow and the shape agree.

Such exchanges describe all collisions. Given two ordered schedules with the same flow, process sites from 0 through \(m-1\). Once the earlier outgoing destinations agree for each ruler name, the same names arrive at the current site in both schedules. The two lists of next destinations have the same multiplicities \(x_{ij}\). Swap entire suffixes between arriving names until their next destinations agree. These swaps preserve all earlier choices. Induction transforms the first schedule into the second. Thus two schedules give isomorphic graphs exactly when one can be obtained from the other by these exchanges, including exchanges at the source.

The full flow also records information lost by the multisets of vertex degrees at each distance from the root. Take the following interior visit sets of four rulers on a four-block snake:

| Schedule | Ruler 1 | Ruler 2 | Rulers 3 and 4 |
| --- | --- | --- | --- |
| A | \(\{1,2\}\) | \(\{3\}\) | empty |
| B | \(\{1,3\}\) | \(\{2\}\) | empty |

Both have \(h_1=h_2=h_3=1\). At each level \(i\) the singleton forward joint gets \(1+12h_i\) children blocks and exactly \(12(L-h_i)\) other joints get one each. All remaining vertices at that level have no children blocks. The level degree profiles therefore agree. Yet A has twelve pendant snakes of length 3 at the root where B has twelve of length 2. The flow recovery distinguishes them.

## Enumeration

The resulting shapes are in bijection with the lattice points of the \(L\)-fold dilate of the Chan–Robbins–Yuen polytope \(P_m\). One can check the indexing directly. Form an \(m\)-by-\(m\) array with entry \(x_{ij}\) in row \(j\), column \(i+1\) for \(i<j\), entry \(L-h_j\) in row \(j\), column \(j+1\) for \(j<m\), and zero elsewhere. Every row and column sums to \(L\). Conversely the entries on and below the diagonal recover the flow. This is the integer array of section 2 in the original paper. Its enumeration and recurrence are due to Chan, Robbins and Yuen. [Section 2, Theorem 1 and characteristic polynomials](https://arxiv.org/pdf/math/9810154#page=3)

For \(L=4\), in the partition order \(4,31,22,211,1111\), their transfer rule gives
\[
M=\begin{pmatrix}
2&2&1&0&0\\1&4&1&2&0\\1&2&3&3&0\\1&3&1&6&1\\1&4&0&6&5
\end{pmatrix},\qquad a_m=(M^{m-1}{\bf1})_1.
\]
The count begins \(1,5,35,294,2695,25725\) for \(m=1,\ldots,6\). The graceful seeds used here give the graph interpretation at \(m\equiv0,1\pmod4\). The characteristic polynomial is \(t^5-20t^4+135t^3-396t^2+518t-245\).

## Literal checks and scope

The standard-library script [replay.py](replay.py) constructs each triangle from integer vertex labels and checks all indexed directed differences, the common literal vertex set, and the required spectrum. It tests that the incidence graph is a tree, computes an unrooted canonical form from its centroid or centroids, and separately decodes the flow by rooted branch multiplicities at the unique maximum-degree vertex. Its two-way comparison checks each canonical shape against its decoded flow. It checks the product formula for the number of ordered schedules over every shape in each case. [Recorded replay](replay.json)

| Seed blocks | Cap | Schedules checked | Unlabelled shapes |
| ---: | --- | ---: | ---: |
| 4 | Ordinary | 4,096 ordered schedules | 294 |
| 4 | Hooked | 330 path multisets | 294 |
| 5 | Ordinary | 3,876 path multisets | 2,695 |
| 5 | Hooked | 3,876 path multisets | 2,695 |

The earlier ruler construction established common triangle partitions. The existing local-translation construction distinguishes families by multisets of parent degrees. Here segment lengths and multiplicities recover the whole integral flow, including choices invisible in those degree multisets. A targeted literature search found the flow enumeration in Chan, Robbins and Yuen and related graceful labellings of triangular cacti, but did not locate this specific realization. That search cannot establish priority. Rosa's general conjecture remains open. [Earlier local degree profiles](https://github.com/flash631/unsolved-science/blob/6090330c3c03dcacb28d1f1b19e47a4ebc193646/submissions/solutions/MATH-10213/artifacts/flash631-mixed-bouquets/routes/ROUTES.md) · [Alkasasbeh, Dyer and Shalaby, 2025](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)

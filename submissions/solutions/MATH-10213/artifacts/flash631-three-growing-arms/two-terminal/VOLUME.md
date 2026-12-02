# Subdivisions of a fixed triangular-cactus skeleton

Let \(S\) be the incidence skeleton of a triangular cactus. Start with one node for each triangle and each **shared** vertex, join them by containment, and suppress every node of degree two. Keep the triangle or vertex type of every surviving node. This gives a tree. Its edges are called segments. Fix \(S\) with \(E\ge2\) segments. Let \(P_h\) count its **unoriented** simple paths of \(h+1\) segments whose \(h\) internal nodes are all degree-three triangle nodes. In particular \(P_1=3B\) if there are \(B\) such triangle nodes.

For \(n=4m+e\), count each isomorphism type of \(n\)-triangle cactus with skeleton \(S\) once. In each fixed residue \(e\in\{-1,0,1,2\}\), the lower limit of the fraction admitting the required labeling is at least
\[
 \boxed{\displaystyle
 \frac{E}{288^{E-1}}+
 2\sum_{h\ge1}P_h {E-1\choose h}\,
             \frac{1}{16^h\,288^{E-1-h}} .}
\]
The labelings are graceful for \(e=0,1\). For \(e=-1,2\) they use labels in \([0,3n+1]\), omit vertex label \(3n\), and have edge differences \(\{1,\ldots,3n-1,3n+1\}\). The calculation uses the stronger local bound for the two-end construction and its extension to interior attachments. [Two-end bound](README.md) · [Interior attachment theorem](MIXED.md)

The earlier public two-end construction imposed \(m\ge144(K+2)\). [Public proof, commit 9b9ee18](https://github.com/flash631/unsolved-science/blob/9b9ee18344b73c8d4e06ce5410bf0c3532e59099/submissions/solutions/MATH-10213/artifacts/flash631-three-growing-arms/two-terminal/README.md)

## Lengths and rooted pieces

Give each segment \(f\) an integer coordinate \(z_f\ge0\). The shortest alternating incidence path between its endpoints has \(b_f=1\) internal triangle if both endpoints are vertex nodes, and \(b_f=0\) otherwise. Inserting one additional triangle and one shared vertex increases \(z_f\) by one. Thus
\[
 C=\#\{\text{triangle nodes of }S\}+\sum_f b_f,\qquad N=n-C,\qquad \sum_f z_f=N.
\]
These coordinates reconstruct the whole graph up to the type-preserving symmetries of \(S\). Each triangle receives enough private vertices to bring its incidence degree back to three. With named segments there are \(\binom{N+E-1}{E-1}\) length vectors.

Orient one of the paths counted by \(P_h\) and denote its consecutive segments by \(f_1,\ldots,f_{h+1}\). Include in the connecting snake all triangles strictly inside those segments and all \(h\) internal triangle nodes. At a vertex endpoint, the endpoint is the common root of the snake and the piece beyond it. At a triangle endpoint, keep the endpoint triangle in the end piece. Its neighboring shared vertex along the segment is the common root. This includes a leaf triangle as a one-triangle end piece. Both outer segments will be long enough to supply an end triangle of the snake in every case.

Each internal triangle uses two of its vertices along the snake. Its third vertex is shared with an off-path triangle, because the node has degree three in the trimmed incidence tree. The component at that third vertex gives a nonempty rooted interior piece. The tree property puts every remaining triangle in exactly one end or interior piece. Every segment on this path touches an internal triangle node, so \(b_{f_i}=0\). Writing \(s=\sum_{f\notin P}z_f\), the total number of attached triangles and the zero-based positions of the internal sites are exactly
\[
 K=C-h+s,\qquad
 p_i=z_{f_1}+\cdots+z_{f_i}+i-1\quad(1\le i\le h).
\]
In particular, adjacent sites correspond to a segment with no extra triangle. There is no further gap constraint.

## Exact count before quotienting by symmetries

Let \(J\) be the integer interval of allowable positions in the interior attachment theorem, with lower and upper endpoints
\[
 1+2m+[e\ne-1]+[e=-1,\ m\equiv1\bmod3]
       +\lceil m/4\rceil
 \quad\hbox{and}\quad
 1+2m+[e\ne-1]+[e=-1,\ m\equiv1\bmod3]
       +\lfloor m/2\rfloor .
\]
Set \(W=|J|\), \(r=E-1-h\), and \(L_h=\lfloor(m-24h)/72\rfloor-2-C+h\). For all sufficiently large \(n\), the number supplied by the following choices for this orientation is
\[
              {W\choose h}{L_h+r\choose r}.
\]
Indeed \(s\le L_h\) gives \(m\ge72(K+2)+24h\), while \(m\ge432\) holds eventually. Choose any \(h\) sites \(p_1<\cdots<p_h\) in \(J\), and any \(r\) off-path coordinates of total at most \(L_h\). These determine \(z_{f_1}=p_1\), \(z_{f_i}=p_i-p_{i-1}-1\) for \(2\le i\le h\), and \(z_{f_{h+1}}=N-s-p_h+h-1\). The latter grows at least as \((1-5/8-1/288)N-O_S(1)\). Here \(O_S(1)\) denotes a quantity bounded by a constant depending only on the fixed skeleton.

For a single chosen segment \(f\), the same endpoint convention gives \(K=C-b_f+\sum_{g\ne f}z_g\). A fixed skeleton with \(E\ge2\) has triangles in the end pieces. Define \(L_f=\lfloor m/72\rfloor-2-C+b_f\). Choosing all other coordinates with total at most \(L_f\) gives exactly \(\binom{L_f+E-1}{E-1}\) vectors for that segment when \(n\) is large. Its own coordinate exceeds \(N/2\).

## Why the counts add

For a mixed path, the first length lies between \(9N/16-O_S(1)\) and \(5N/8+O_S(1)\). The last lies between \((3/8-1/288)N-O_S(1)\) and \(7N/16+O_S(1)\). Every intervening segment has length at most \(N/16+O_S(1)\), and every off-path length is at most \(N/288+O_S(1)\). Exactly two lengths exceed \(N/3\) for all sufficiently large \(n\). Of these, only the first exceeds \(N/2\).

The two segments over \(N/3\) uniquely determine the path in the tree, including both terminal segments. The segment over \(N/2\) determines its direction. Hence different paths, including paths with different \(h\), give disjoint sets of length vectors. In a single-segment family exactly one length exceeds \(N/3\). All recognized families can therefore be added.

Since \(W=N/16+O_S(1)\) and \(L_h=N/288+O_S(1)\), division of the oriented count by \(\binom{N+E-1}{E-1}\) gives the limit \(\binom{E-1}{h}16^{-h}288^{-r}\). Each single-segment count similarly gives \(288^{-(E-1)}\). An equivalent volume computation takes the \(h\) ordered partial sums in the interval \((9/16,5/8)\) and the \(r\) off-path coordinates in a simplex of total at most \(1/288\). Their volumes multiply to \(16^{-h}288^{-r}/(h!\,r!)\). The full simplex has volume \(1/(E-1)!\).

The union is invariant under every type-preserving automorphism of \(S\). For a tree with at least two edges, an automorphism fixing every edge fixes their common endpoints and then their leaf endpoints. It is the identity. Any other automorphism forces two coordinates to be equal, so fixes \(O_S(N^{E-2})\) vectors, including in this union. Burnside's orbit formula applied to both the union and the full simplex gives the same limiting fraction for unlabelled graphs. The bound applies independently along each order residue.

For a three-arm skeleton with a central triangle and three leaf triangles, \(E=3\), \(B=1\). The one-segment contribution is \(1/27648\) and the two-segment contribution is \(1/384\), giving a total of \(73/27648\). Every vector in the second contribution has largest length at most \(5N/8+O(1)\) and a second length greater than \(N/3\). This example distinguishes the new family from a single segment containing almost the entire graph. A skeleton with one segment is a pure snake, and the isolated triangle has fixed order. Neither requires the density formula.

More generally fix \(9/16<t\le5/8\), and require the largest length to be at most \(tN\). On each mixed path the first segment is the largest. Its normalized length is the smallest of the ordered partial sums. The choices exceeding the cap have all \(h\) partial sums above \(t\). Thus the mixed contribution satisfying the cap has the same limiting formula with \(16^{-h}\) replaced by \(16^{-h}-(5/8-t)^h\). Whenever at least one such path exists, this is positive for every \(t>9/16\) in the stated range. The second segment in size still exceeds \(N/3\).

## Integer checks

At \(m=576,e=0\), a full weighted scan of the three-arm subdivisions counted 2,648,451 named length vectors, of which 18 qualified on one segment and 2,610 on two. For a tree with two adjacent branching triangles and four leaf triangles, a direct count for one oriented three-segment path at \(m=576\) gave 31,320 vectors in each residue. Of these, 432 had neighboring interior sites. These checks concern the subdivision counts. The finite labeling construction has its own replay in the interior attachment theorem. [Integer checker](volume_check.py)

For the special three-arm skeleton with a central triangle, a separate construction in this submission gives the larger fraction 1/36. The path count here also applies to longer paths in other skeletons. [Three-arm construction](../README.md)

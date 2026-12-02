# A long terminal snake on an arbitrary rooted triangular cactus

Let \(n=4m+e\), with \(e\in\{-1,0,1,2\}\), and let \(C\) be any rooted triangular cactus with \(K\ge1\) triangles. If
\[
 m\ge4096(K+2),
\]
attach a pure snake of \(n-K\) triangles to the root of \(C\). Identify the root with a private vertex of an end triangle of the snake. The resulting cactus is graceful for \(e=0,1\), and almost graceful for \(e=-1,2\) with vertex label \(3n\) omitted. There is no restriction on the valence, depth, or branching of \(C\).

## The extra donor for the end of the snake

Use the Skolem banks and alternating rails from the [arbitrary decoration construction](../rooted/README.md#the-spine-banks-and-their-preserved-rails). The standalone checker contains all four slot banks. As in that construction \(b=[e=-1,\ m\equiv1\bmod3]\) records whether the O'Keefe gap-one row Z is spliced between H and F. Let \(I=2m+[e\ne-1]\) be the index origin for the last regular run, G. Let \(\ell\) be its last local index. Before omissions the left rail at the beginning of that run is \(L_0\). The parameters are
\[
 \begin{array}{c|c|c}
 e & \ell & L_0\\\hline
 -1&2m-3&m+1+b\\
 0,1&2m-3+e&m\\
 2&2m&m+[m\text{ even}]
 \end{array}.
\]

In addition to the \(R\) even-distance donations used on \(C\), withhold one middle G row \(h\). For \(e=0,1,2\), take the largest even \(h\le5m/8\). For \(e=-1\), take the largest even \(h\le3m/4\) with \(h\equiv-b\bmod3\). In both cases \(h<m\), and all ordinary omissions come later than \(m+1\) because \(d\le192(K+2)\le3m/64\).

Write \(W,g\) for this middle row's width and gap, and \(T=3n+[e=-1\text{ or }2]\) for the maximum label. The first move is right for \(e=0,1,2\), leaving \(T\) as an unused endpoint of the opening triangle. That is the only retained triangle using \(T\). Place the withheld row at \((T,T-W,T-g)\). Denote by \(x=T-W\) the new root and by \(y=T-g\) the other fresh vertex. For \(e=-1\) the first move is left, so 0 is the endpoint used only on the opening triangle. Place the row at \((0,W-g,W)\), with \(x=W-g,\ y=W\). In each case the three differences are \(g,W-g,W\).

Thus the withheld row extends the retained spine by one triangle at its original opening. It is the new end triangle, and its two vertices \(x,y\) are private in the snake. The rooted cactus will attach at \(x\).

## Rail accounting with the extra omission

The middle \(h\) is even, so the skip into its next retained row at \(I+h\) goes right. The \(R\) regular omissions use distinct even distances from the last G row. Their \(h\)-indices all have parity \(\ell\) and are later than the middle omission. The middle omission reverses the compressed parity of the first regular skip. The regular skip bonuses therefore contribute \(\lceil R/2\rceil\) left units when \(\ell\) is even and \(\lfloor R/2\rfloor\) when \(\ell\) is odd. The consecutive retained moves within G still alternate starting left. Their left units, before the skip bonuses, number \(\lceil(\ell-R-1)/2\rceil\). Adding the two contributions in either parity gives \(\lfloor\ell/2\rfloor\). Hence the final left rail is
\[
 U=L_0+\lfloor\ell/2\rfloor .
\]
It is \(2m-2\) for \(e=0\), \(2m-1\) for \(e=1\), \(2m+[m\text{ even}]\) for Hilton, and \(2m-1+b\) for O'Keefe.

These bounds are no larger than the corresponding bounds in the arbitrary decoration proof. Use its early private choices, and use high on every remaining G row. The G highs are strictly increasing because their formula is \(L_j+n+p_j\), with strictly increasing \(p_j\). The gap still exceeds the remaining width loss, so these highs are below the final right rail. They all exceed every H or F private. Hilton's A low \(2m+3\) still exceeds \(U\), and its skipped unit at C is undisturbed. The splice in O'Keefe needs the additional check below.

If \(e=0,1\), the two labels of the new end row are
\[
 x=4m+1+h,\qquad y=8m+1+e+2h .
\]
The second lies strictly between the largest F-driven early high \(9m+1+3e\) and the smallest rail-driven early high \(10m+3e\). Thus \(y\) is in the macro right gap and misses the early and late tips. For Hilton,
\[
 x=4m+2+h,\qquad y=8m+5+2h .
\]
Here \(y\) lies above the macro gap's lower edge \(9m+5+[m\text{ even}]\) and below the first possible D high \(10m+1+2[m\text{ even}]\). Its low early and late tips are in other bands.

## The O'Keefe phase and its gap-one splice

Here \(x=4m-1+h\), \(y=8m-2-h\). This \(y\) is below the final right rail \(U+W_0=8m+b\). It lies above every chosen low, below the macro right gap, and above the inserted Z high \(6m+1\) when \(b=1\). To exclude equality with a retained G high, divide the G indices \(j\) into three regions.

* For \(j<m\), the G high is at most \(5m+b+\lceil3j/2\rceil\), below \(y\), which is at least \(29m/4-2\).
* For \(j\ge m\) before any regular donation, the middle omission has already occurred. It was right-going, so the left rail is \(m+1+b+\lfloor j/2\rfloor\). The high is \(5m+b+2+\lfloor3j/2\rfloor\). The floor term has residues zero or one modulo three. The difference \(y-(5m+b+2)=3m-4-b-h\) has residue two by the chosen \(h\).
* At or after the first possible regular omission, a surviving index satisfies \(j\ge 2m-3-192(K+2)\ge15m/8\). There are at most \(1+R\) omissions before it. Its left endpoint is at least \(m+\lceil(j-1-R)/2\rceil\ge m+7m/8\). It follows that the high is at least \(31m/4+1\), above \(y\le29m/4+4\).

If \(b=1\), the inserted Z high \(6m+1\) remains free. Before \(h\), the original G highs are \(5m+1+\lceil3j/2\rceil\), which miss it because \(m\equiv1\bmod3\). After \(h\) and before \(m\), even the smaller floor walk exceeds it, since \(\lfloor3j/2\rfloor>m\) for \(j>h\ge3m/4-6\). At and after \(m\), the left endpoint is at least \(m+2\), giving high at least \(6m+3\). This explains why the middle omission is placed near \(3m/4\) in this bank. Its two splice joints \(m+1,m+2\) are unchanged. Reflection about \(T\) at the end moves the unused 1 to \(3n\).

## Placing the rooted cactus

The single root \(x\) lies in \([17m/4-1,19m/4+4]\). Use that interval for normalized coordinates, with a low vertex at \(u\) and a high vertex at \(W_0+u\), where \(W_0\) is the last G width. It lies wholly inside the spare low interval \((4m+1,5m-1)\). The corresponding physical highs lie in \([41m/4,43m/4+9]\), strictly inside the macro gap in every residue. In that gap use only the unused early-high residue \(\rho\bmod3\) from the bank.

As in the arbitrary decoration proof, process the rooted triangle blocks in parent-before-child order. If Z is needed as a donation, reserve a final leaf block and put the low child along the path to its parent. For a regular block choose an even distance \(2\le d\le192(K+2)\) and put \(g=\gamma+2d\), with \(\gamma\) the last G gap. The normalized new low and high labels are
\[
\begin{array}{c|cc}
 &\text{positive direction}&\text{negative direction}\\\hline
 \text{low anchor }u &(u+g,u+d)&(u-g,u-\gamma-d)\\
 \text{high anchor }W_0+u &(u+\gamma+d,u+g)&(u-d,u-g).
\end{array}
\]
These use the exact differences \(g,W_0+d-g,W_0+d\). Choose the sign toward \(9m/2\). The move size is at most \(3+384(K+2)<m/8\), so the invariant interval is preserved even when a move passes the midpoint.

The high-residue condition fixes \(d\bmod3\), and evenness gives at least \(32(K+2)-1\) candidates. Excluding used distances and normalized coincidences within one unit of earlier labels discards at most \(19K\). If Z will be used on the final leaf, also forbid the single normalized mark
\[
 z=y-(W_Z-1),
\]
where \(W_Z\) is Z's width. This rules out at most two more values of \(d\) per step. The initial root is different from \(z\). Indeed \(x-z=m+e-h>0\) in the ordinary cases and \(x-z=m+2h>0\) in unspliced O'Keefe. All other regular choices have high residue \(\rho\), which is clear in their physical interval.

For the reserved Z use \((u,u-1,u+W_Z-1)\) at the resulting low parent \(u\). Its low tip avoids every earlier mark by the neighbor exclusions. Its far tip lies in \([37m/4-2,39m/4+6]\), between the F-driven and rail-driven high types, and below the regular high lane. The forbidden \(z\) prevents its far tip from coinciding with \(y\). This reasoning applies for \(K=1\) even when no regular donations are used.

Exactly one vertex of the new end row, \(x\), is identified with the rooted cactus. All other prescribed incidences are maintained by the inherited vertex names and the two fresh labels at every decoration step. The original opening triangle meets the new end row at the endpoint that its other spine neighbor does not use. Thus there are \(n-K\) snake triangles, and the graph is precisely the required terminal extension. Every original bank row contributes its three differences.

## Fixed typed incidence skeletons

For a triangular cactus, take the tree whose nodes are triangles and shared vertices, with an edge for containment. Suppress degree-two nodes, retaining the types of the remaining essential nodes. Leaf nodes are triangle nodes. Branching nodes can be triangle nodes of degree three or shared-vertex nodes of any degree at least three. Each edge of the resulting typed tree represents one alternating segment. For each segment, its parameter is the number of extra triangle nodes over the shortest segment compatible with its endpoint types. That number can be any nonnegative integer since one extra triangle and one degree-two shared vertex preserve alternation.

Fix such a typed skeleton with \(E\ge2\) segments. Choose one terminal segment with a leaf triangle at the outer end. All of its triangles away from its inner essential node form a snake and meet the remaining rooted cactus at one vertex. If the inner node is a shared vertex, use it as the root. If it is a triangle node, use that triangle's vertex through which the segment leaves the core.

Independently give the other \(E-1\) segments lengths in \([cn,2cn]\) above their minima. Take a fixed \(c>0\) with \(2c(E-1)\le1/32768\). The rooted core then has \(K\le n/32768+O(1)\) triangles, so the terminal theorem applies for sufficiently large \(n\). The length of the chosen terminal segment is fixed by the total order and grows proportionally to it. Every other length does also.

There are \(\Theta(n^{E-1})\) choices, with multiplicity at most the number of type-preserving automorphisms of the fixed skeleton. The entire class has \(\Theta(n^{E-1})\) shapes by distributing the extra triangle counts over its \(E\) segments. Thus the labelable fraction has positive lower limit in every residue, even with every segment required to grow proportionally to the order. This includes skeletons with shared vertices of degree greater than three.

## Replay

Run python -I -B -O check.py. The standalone script streams the literal triangles and checks the exact pair and edge inventories, vertex-label range, and a bijection with independently specified abstract vertex identities. It performs 22 full checks totaling 1,933,463 triangles, including both hooked residues, two O'Keefe unit splices, single-triangle cores, long rooted paths, a high-valence core, noncollinear branching, and four rejected controls. [Saved replay](replay.json)

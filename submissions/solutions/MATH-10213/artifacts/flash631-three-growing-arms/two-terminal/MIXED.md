# Arbitrary attached cacti at both ends and consecutive interior sites

Fix a final order \(n=4m+e\), with \(e=-1,0,1,2\). Take a snake of \(n-K\) triangles. Attach arbitrary rooted triangular cacti at its two ends and at \(s\) chosen interior triangles. Each interior attachment is at the triangle's private vertex. Either end may have no attachment. The attached pieces have \(K\ge1\) triangles in total and each of the \(s\) interior pieces is nonempty.

Write the connecting triangles in order, starting at position zero. The allowable interior positions are
\[
  1+2m+[e\ne-1]+[e=-1,\ m\equiv1\pmod3]+j,\qquad
  \lceil m/4\rceil\le j\le\lfloor m/2\rfloor.
\]
Any subset of \(s\) such positions is allowed, including consecutive positions. If
\[
 m\ge\max\{432,\ 72(K+2)+24s\},
\]
every resulting cactus has the required graceful or strict near-graceful labeling. For fixed \(n\) all the choices use the same partition into triangle-difference triples. The case \(s=0\) is the [two-end theorem](README.md). Here is the construction for \(s>0\).

## Make room for the interior roots

Use the same four Skolem banks and the two end triangles from the [two-end construction](README.md#the-two-end-triangles). For ordinary banks and Hilton's bank, take \(h_1\) to be the largest even integer at most \(7m/8\). For O'Keefe's bank retain the original \(h_1\), the largest even integer at most \(3m/4\) with \(h_1\equiv-b-1\bmod3\), where \(b=[e=-1,\ m\equiv1\pmod3]\). In all cases take \(h_2\) to be the largest odd integer at most \(15m/16\). These omissions still make right jumps in the retained spine and both precede local index \(m\). Regular omissions lie after \(7m/4\). The parity count for the final left endpoint and the special O'Keefe check at \(7m/4\) therefore apply unchanged.

At each prescribed local G index \(j\), use the *low* private label in place of the high one. Its value is
\[
 u_j=5m+\chi-\lfloor3j/2\rfloor,\qquad
 \chi=b\ (e=-1),\quad 2e-1\ (e=0,1),\quad [m\text{ even}]+2\ (e=2).
\]
Every selected index precedes both omitted rows. Counting the initial end triangle and the extra spliced triangle when \(b=1\) gives the displayed positions. The whole interval of possible internal root labels lies in \([17m/4-1,37m/8+4]\). Distinct \(j\)'s give distinct labels. The original private highs removed at these positions create no new identifications.

Let \(x_1,x_2\) be the two end roots and \(y_1,y_2\) the other private labels on those end triangles. The explicit formulas in the two-end proof give
\[
 33m/8\le x_2<33m/8+8,\qquad 145m/16\le y_2<145m/16+9.
\]
Outside O'Keefe's bank, \(39m/8-1 < x_1\le39m/8+2\) and \(39m/4-3<y_1\le39m/4+5\). In O'Keefe's bank, \(19m/4-7<x_1\le19m/4-1\) and \(y_1=8m-2-h_1\) as before. In particular \(x_2\) is below all the new roots and \(x_1\) is above them, with at least one free integer between them and the new roots. Both end roots and every \(u_j\) lie in \([4m+16,5m-16]\). The regular G private highs and the early selected tips leave this low interval free. The end tips \(y_2\) and, outside O'Keefe's bank, \(y_1\), lie strictly between the early highs forced near \(9m\) and those forced near \(10m\). O'Keefe's \(y_1\) uses the original residue check. These comparisons follow from the displayed bounds for \(m\ge432\).

## Add the prescribed blocks

Start the donor construction with all \(s+2\) roots marked low. Keep its two exclusions for a future low parent whose gap-one far label would collide with \(y_1\) or \(y_2\). Each regular graft introduces one low label and one high label. Before step \(i\) there are \(i\) used distances, \(s+2+i\) low labels and \(i\) high labels. The candidate distances form one residue class with spacing six. A low label and its two neighbors exclude at most one candidate since the new low coordinate has slope of magnitude one or two. The candidate menu thus contains at least
\[
 A-3i-s-4,\qquad A=\lfloor(m-38)/24\rfloor .
\]
Our bound on \(m\) gives \(A\ge3K+s+4\). The inward step and the unused high residue keep every new label in the required band, at arbitrary depth in each attached piece. A parent can be used as many times as the prescribed rooted cactus requires.

If a final gap-one row Z is reserved, arrange for its parent \(u\) to be low as in the two-end proof. Write \(W_Z=5m+1+2e\) at ordinary orders and \(W_Z=5m\) in the O'Keefe reserve case. Normally use \((u,u-1,u+W_Z-1)\). If \(u-1\) is occupied, use \((u,u+1,u+W_Z)\). Both give lengths \(1,W_Z-1,W_Z\).

Only an initial interior root can need the upward choice. All new low labels have both neighbors protected from all other low labels. The initial end roots have gaps on both sides. Among the possible \(u_j\), the successive decrements alternate between one and two, so no three successive integers can be occupied. Thus \(u+1\) is free whenever \(u-1\) is occupied. For an interior root either far mark lies between \(37m/4-2\) and \(77m/8+7\), strictly between \(y_2\) and the ordinary or Hilton \(y_1\) when present. O'Keefe's \(y_1\) is below this band. For an end root the downward far label is separated as well. The second root's far label is within a constant of \(73m/8\); the first root's is within a constant of \(79m/8\) at ordinary orders or \(39m/4\) in O'Keefe's bank. The two-end proof's early-high and regular-high comparisons apply throughout the far band. This accounts for both directions of the reserved unit and completes the construction.

## Counting labelings and graph shapes

Let \(R_i\) count the regular donated rows of piece \(i\), and \(R=\sum_i R_i\), which is either \(K\) or \(K-1\). The two end-marker triangles can be recovered from their distinct small gaps, and the path between them determines the connector with a direction. Every off-path triangle belongs to a particular end or interior piece, identified by its place on that path. Its small gap specifies which row it received. The group of symmetries of the unlabelled output can therefore identify at most \(\prod_i R_i!\) assignments with a given labeling up to equivalence. The refinement using the rooted automorphisms of each piece works as in the two-end proof. Each fixed output graph has at least
\[
 \left\lceil{\prod_{i=0}^{R-1}(A-3i-s-4)\over\prod_j R_j!}\right\rceil
 \ \ge\ {R!\over\prod_j R_j!}\,3^R
\]
inequivalent labelings with the prescribed partition. The statement includes the empty product when \(R=0\).

There is also a shape count that can be checked after forgetting every label. Fix the two end pieces and a list of \(s>0\) nonempty rooted interior pieces. Put \(B=\lfloor m/2\rfloor-\lceil m/4\rceil+1\). The choices give at least \(\binom Bs s!/\prod_t a_t!\) nonisomorphic graphs, where \(a_t\) is the multiplicity of each rooted interior type in the list.

To recover the interior sites, use the full bipartite incidence tree, with one node for each triangle and each graph vertex. Let \(P\) be the path between the first and last connector triangle nodes before any trimming. Repeatedly delete all leaves, simultaneously in each round, for \(t=2K+3\) rounds. Every component off \(P\) has depth at most \(2K+1\), measured from its attachment on \(P\). All are deleted. Every edge of \(P\) farther than \(t\) from its ends survives since \(P\) alone supplies that distance on both sides. The tree left over is a long path, with each endpoint shifted along \(P\) by at most \(t\). These two shifts depend only on the fixed end pieces. The first and last \(2t+1\) positions of \(P\) have no interior attachment by the site interval and the bound on \(m\). What happens at either end in \(t\) rounds depends only on the original tree within that distance.

For a retained interior triangle its off-path vertex in the original tree has another incident triangle precisely when it was an active site. The trimmed endpoints are strictly inside the connector since \(t>2K+1\). Every active site survives strictly inside the path, well away from both ends. Its original incidence coordinate is \(2p\), where \(p\) is its zero-based connector position in the theorem statement. It satisfies \(2p-(n-K-1)\ge m/2+K+1\), while trimming shifts the midpoint by at most \(t/2\). Consequently every active site lies strictly in the same half of the intrinsic trimmed path. Since \(s>0\), that observation orients the path. Distances along it recover all the sites: the shifts at its ends are the same for all the graphs being compared. At each site the component starting at its third vertex recovers exactly the rooted piece installed there. This proves the count for unlabelled shapes.

## Replay

Run `python -I -B -O mixed_audit.py` in this directory. The scorer discards the constructor's abstract vertex IDs, reconstructs the physical connector and its private vertices, and checks all prescribed end and interior attachments, vertex labels, pairs and edge differences. Its 377 graphs comprise 941,244 triangles. Trimming the incidence trees distinguished all 80 site arrangements in four test groups without using their labels. There are upper- and lower-parent grafts and both choices for the reserved unit. Six deliberately wrong graph or input descriptions were rejected. [Checker](mixed_audit.py) · [Receipt](mixed-replay.json)

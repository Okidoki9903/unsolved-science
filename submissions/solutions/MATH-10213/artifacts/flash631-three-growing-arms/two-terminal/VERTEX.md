# A long triangular snake with two kinds of junction

Fix \(n=4m+e\), \(e\in\{-1,0,1,2\}\), and \(s\) selected local indices \(j_1<\cdots<j_s\) between \(\lceil m/4\rceil\) and \(\lfloor m/2\rfloor\), inclusive. Give each site one of two types.

- At **T**, the connecting triangle has one vertex for the preceding triangle, a second for the following triangle, and a third for its attached rooted cactus.
- At **V**, the preceding and following triangles share a vertex. One additional triangle meets them at that same vertex. One of its other two vertices can carry an arbitrary rooted cactus. The other is private.

Let \(v\) be the number of V sites. Require every V index to be even. If \(v>0\), take the selected indices at least two apart. If \(v=0\), consecutive T sites are allowed by the [interior attachment theorem](MIXED.md). The two end roots also carry arbitrary rooted triangular cacti, including single vertices. Write \(K\ge1\) for the number of triangles in **all the rooted pieces**, excluding the compulsory first triangle of each V offshoot. A T site used as a branching site has a nonempty piece. A V site has a branch even if its rooted piece contains no triangle.

If \(m\ge\max(432,72(K+2)+24s)\), these graphs have a graceful labeling for \(e=0,1\). For \(e=-1,2\), they have a labeling with vertex marks in \([0,3n+1]\) omitting \(3n\), and edge differences \(1,\ldots,3n-1,3n+1\). Each construction at the same order uses the same prescribed triples of edge differences.

The connecting snake has \(n-K-v\) triangles and starts at position zero. Put \(b=[e=-1,\ m\equiv1\bmod3]\) and
\[
 P(j)=1+2m+[e\ne-1]+b+j,\qquad a(j)=\#\{j'<j:j'\text{ has type V}\}.
\]
A T site is at triangle \(P(j)-a(j)\). A V site is the common vertex of triangles \(P(j)-a(j)-1\) and \(P(j)-a(j)\). Thus an earlier V shifts every later position by one. For \(s=0\) use the two-end construction directly. The proof below takes \(s>0\).

## The two rails

Use the pair banks, parameters \(L_0,\ell,W_0,\gamma,\rho\), and marked end rows of the [two-end construction](README.md). The G widths decrease by one per local index. Before any omission the original rule moves the right rail into each even G row and the left rail into each odd one. Reverse this rule immediately **after** each selected V row and keep the reversed rule until the next V switch. For any \(j\) preceding the first omission, its left endpoint is
\[
 L_j=L_0+\begin{cases}\lceil j/2\rceil,&a(j)\text{ even},\\
                         \lfloor j/2\rfloor,&a(j)\text{ odd}.
          \end{cases}
\]
Both formulas agree at every switch, since its index is even. The formula follows by counting left moves between successive switches. Use the low private mark at all selected sites. It is
\[
 u_j=5m+\chi-\lfloor 3j/2\rfloor
       -[j\text{ odd},\ a(j)\text{ odd}],\qquad
 \chi=\begin{cases}
 b,&e=-1,\\
 2e-1,&e=0,1,\\
 2+[m\text{ even}],&e=2 .
 \end{cases}
\]
The gap decreases by two per index here, while the left endpoint increases by zero or one. Thus the low candidates decrease by one or two at each step, even across a switch. All selected marks are at least two apart when the sites are at least two apart.

At a V row \(j\), the moves into \(j\) and \(j+1\) affect the same rail. Its opposite endpoint therefore belongs to rows \(j-1,j,j+1\). The endpoint introduced in row \(j\) is discarded in row \(j+1\). All other consecutive moves alternate except for the designated switches. No run of three equal moves occurs, including when two V sites are just two indices apart. Deleting the middle triangle at each of these runs leaves a simple connecting snake. Each deleted triangle meets that snake only at its stated hub. The first end row and the possible O'Keefe unit splice occur before any site, giving the position \(P(j)\) before these deletions.

## End rows and terminal mark

Put \(f=v\bmod2\). For \(e=0,1,2\), let \(h_1\) be the largest integer at most \(7m/8\) of parity \(f\). For \(e=-1\), let it be the largest integer at most \(3m/4\) of parity \(f\) with
\[
 h_1\equiv-b-1-f\pmod3.
\]
Let \(h_2\) be the largest integer at most \(15m/16\) of parity \(1-f\). Use these two omitted rows as the marked end triangles. The jumps over both omissions move the right rail. All switches precede \(h_1\), and \(h_1<h_2<m\).

For brevity write \(C_0(j)=\lceil j/2\rceil\), \(C_1(j)=\lfloor j/2\rfloor\). After all switches and before \(h_1\), \(L_j=L_0+C_f(j)\). Between the two special omissions \(L_j=L_0+C_{1-f}(j)-1\). After \(h_2\), until the first regular omission, \(L_j=L_0+C_f(j)-1\). These follow from the two-unit moves of the right rail and one-unit alternating moves between them.

The terminal left rail is \(U=L_0+C_f(\ell)-1\). For \(f=0\) this is the two-end parity count with the same regular omissions. To obtain \(f=1\), compare the two final phases at a common retained \(j_0\) after both choices of \(h_2\) and before any regular omission. Their left endpoints sum to \(2L_0+j_0-2\). Each subsequent width decrease, including a jump over an omitted regular row, is taken on opposite rails in the two constructions. The sum of the final left endpoints is therefore \(2L_0+\ell-2\), giving the stated \(f=1\) formula. Use \(U+\gamma\) as the private mark of the final G row.

## Distinct vertex marks

Write \(\delta=-[f=1,\ \ell\text{ odd}]\). Compared with the formulas in the two-end table, the terminal low mark and both labels \(x_2,y_2\) on the second end row change by \(\delta\) for the chosen \(h_2\). The first end row still uses exactly the table's \(x_1,y_1\) for its chosen \(h_1\). In particular,
\[
 \begin{aligned}
 33m/8-1 &\le x_2<33m/8+8,&
 145m/16-1 &\le y_2<145m/16+9,\\
 17m/4-2 &\le u_j\le37m/8+4.
 \end{aligned}
\]
Outside O'Keefe's bank, \(39m/8-1<x_1\le39m/8+2\) and \(39m/4-3<y_1\le39m/4+5\). In O'Keefe's bank \(19m/4-7<x_1\le19m/4-1\) and \(y_1=8m-2-h_1\). At \(m\ge432\) these inequalities put both end roots and the interior roots in \([4m+16,5m-16]\). The end roots are separated from the interior roots on their respective sides by at least two.

All standard early rails and their low and high candidates are unchanged. Keep an early low precisely under the original test with the new values of \(U\) and \(U+\gamma\), retaining the original fixed-tip exclusions. The two-end early-high lower bounds still apply: a high selected by the rail cutoff or by equality to \(U+\gamma\) comes from a low at most the old \(U+\gamma\). A switch forced by a fixed early mark uses its original high. The Hilton fixed marks and its gap-one row are unchanged. In all banks the terminal low is above \(U\) and below the fixed F and H marks and the G highs. The early chosen lows use none of the donor band. The regular G highs \(L_j+n+p_j\) increase strictly. They stay inside the terminal rail interval since the remaining width decrease is at most \(\ell-j\) and their gap exceeds \(\ell-j\). These bounds also keep the early selected highs, the second marker \(y_2\), and the ordinary or Hilton \(y_1\) in the separated intervals of the [interior attachment proof](MIXED.md). In detail, \(y_2\) and those \(y_1\) are above the early highs forced near \(9m\), below the early highs forced near \(10m\), and below the upper donor band.

O'Keefe's \(y_1\) needs its own check. For \(j<m\) each G high is at most \(5m+b+\lceil3j/2\rceil<y_1\), by the rail formulas, including the interval between the two special omissions. From \(j=m\) until the regular omissions its high is
\[
 5m+b+1+j+C_f(j).
\]
The final summand \(j+C_f(j)\) uses residues \(0,2\) modulo three if \(f=0\), and \(0,1\) if \(f=1\). The chosen congruence for \(h_1\) puts \(y_1-(5m+b+1)\) in the missing residue. At \(j=\lfloor7m/4\rfloor\), an index before all regular omissions, the high exceeds \(y_1\). Strict increase handles later rows.

When \(b=1\), the spliced unit row uses \(6m+1\) as its far mark. Up to \(m/2\) all G highs are smaller. Between the last site and \(h_1\) their formula is \(5m+1+j+C_f(j)\). For \(f=0\) it misses \(6m+1\) since \(m\equiv1\bmod3\). For \(f=1\) its unique equality occurs at the odd index \(j_*=(2m+1)/3\), strictly between \(m/2\) and \(h_1\). Use its low mark \(4m\) instead. Indeed \(L_{j_*}=m+2+(j_*-1)/2\) and the gap is \(4m-1-2j_*\). Mark \(4m\) is above all left rails, below all right rails, and outside the donor and root band. The O'Keefe opening low is \(4m-1\), the other standard early lows are at most \(4m-2\), H has low \(5m-1\), and F has low \(3m+1\). The terminal low and both bridge private marks also miss \(4m\). For either \(f\) the G high has passed \(6m+1\) by \(h_1+1\). Strict increase rules out a second collision. The opening skipped label and the reflection in O'Keefe's bank are unchanged.

## Attach the remaining blocks

Apply the two-end donor construction with the \(s+2\) marked roots. Its label intervals, permitted upper residue, and inward steps are unchanged. Put \(A=\lfloor(m-38)/24\rfloor\). After \(i\) regular donors, the \(i\) used distances, the \(s+2+i\) low neighborhoods, the \(i\) occupied highs, and at most two forbidden low parents for the reserved unit remove at most \(3i+s+4\) candidate distances from the chosen class. At least \(A-3i-s-4\ge3(K-i)\) choices survive. Every donor attaches at its specified parent and introduces two fresh marks.

When a unit donor is needed, orient the protected route so its parent \(u\) is low. If \(v>0\) all initial roots have both immediate neighbors free and every subsequent low protects its neighbors. Use the unit pointing down. For either end root or an interior root, its far mark cannot equal a marker \(y_i\). With \(W_Z=5m+1+2e\) at ordinary orders or \(5m\) in the O'Keefe reserve case, the far mark is \(u+W_Z-1\). For \(u=x_2\) it lies within 11 of \(73m/8\). For \(u=x_1\) it lies within 9 of \(79m/8\) at ordinary orders or \(39m/4\) in O'Keefe's bank. For an interior root it lies in \([37m/4-3,77m/8+7]\). The bounds on \(y_i\) above give separation throughout. For a subsequent parent the two forbidden values \(y_i-W_Z+1\) give the separation directly. The far mark always lies above the early highs forced near \(9m\), below those forced near \(10m\) and below the upper donor band, as in the two-end proof. For \(v=0\) use the interior theorem's reserved-unit rule, which also handles consecutive sites.

Every bank row is now used exactly once. The only new shared rails are the three-triangle hubs prescribed above. The distinct-mark and edge-difference checks establish the asserted graph and labeling.

For a fixed graph the two marked end triangles are distinguished by their gaps. The path between them in the full incidence tree gives the oriented snake, including all its T hosts and V hubs. At a V hub the first off-path triangle is uniquely determined. Its small gap belongs to this compulsory triangle. Every regular donated triangle therefore lies in an identifiable rooted piece and its small gap recovers its donor distance. If the pieces receive \(R_1,\ldots,R_{s+2}\) regular donors, \(R=\sum_i R_i\), the same argument as in the two-end proof gives at least
\[
 \left\lceil \frac{\prod_{i=0}^{R-1}(A-3i-s-4)}{\prod_{q=1}^{s+2}R_q!}\right\rceil
 \ \ge\ \frac{R!}{\prod_{q=1}^{s+2}R_q!}\,3^R
\]
inequivalent labelings with the prescribed difference partition. A compulsory V triangle counts neither as a donor nor in \(R\).

## Subdividing a path on a fixed skeleton

Use the [segment coordinates](VOLUME.md) on a fixed reduced triangle/shared-vertex incidence tree. For segment \(g\) write \(z_g\) for its additional triangles and \(b_g=1\) for a vertex-to-vertex segment, zero otherwise. Then \(n=C+\sum_g z_g\), with \(C\) the number of triangle nodes in the skeleton plus \(\sum_g b_g\). Let an oriented path have \(h+1\) segments \(g_1,\dots,g_{h+1}\), with \(h\ge1\) internal nodes, each of degree three. Their types determine \(v\) and all T/V designations.

Include the internal triangles of each path segment and the internal T nodes in the projected snake. Keep endpoint triangles in the end pieces. At a V node the unique off-path segment supplies the compulsory first offshoot triangle. Require \(z_g\ge1\) on that segment. This guarantees a degree-two triangle in the trimmed incidence tree immediately beyond the V, hence a private vertex and a continuation vertex as required by the construction. These off-path segments are distinct, by the tree property. Other branching vertices or triangles in the rooted pieces can have every degree permitted for their type.

Put \(d_i=z_{g_i}+b_{g_i}\) and \(s_{\rm off}=\sum_{g\notin P}z_g\). Before the \(i\)th node, the number of path triangles through its incoming segment is \(\sum_{k\le i}d_k+\#\{\text{preceding T nodes}\}\). This is the index of the triangle at a T, or the triangle just after a V. Consequently
\[
 P(j_i)=\sum_{k\le i}d_k+i-1,\qquad
 K=C+s_{\rm off}-\sum_{g\in P}b_g-h .
\]
Both formulas include all shortest-segment and V corrections. Given the sites and off-path coordinates, they determine the entire length vector. Site gaps of at least four suffice even on vertex-to-vertex segments.

Let \(E\) be the number of segments, \(r=E-1-h\), and \(N=n-C\). The \(h\) ordered site coordinates range in an interval of \(W=N/16+O_S(1)\) integer positions. Requiring even \(j_i\) only at the \(v\) vertex sites gives
\[
 2^{-v}W^h/h!+O_S(W^{h-1})
\]
site tuples. Indeed, fix any allowed coordinate parity pattern, partition the interval into pairs of consecutive integers, and choose \(h\) distinct pairs in increasing order. Each chosen pair then has one index of the required parity. Endpoints, duplicate pairs and gaps below four account for only \(O_S(W^{h-1})\) tuples. There are \(2^{h-v}\) allowed patterns.

The \(r\) off-path coordinates range over a simplex of total at most \(N/288+O_S(1)\) by the bound on \(m\). The fixed lower bounds on the \(v\) first offshoot segments change the total allowance by a constant. The first segment of the oriented path then has length between \(9N/16-O_S(1)\) and \(5N/8+O_S(1)\), and the last between \((3/8-1/288)N-O_S(1)\) and \(7N/16+O_S(1)\). The remaining lengths are at most \(N/16+O_S(1)\). Thus the two segments longer than \(N/3\) recover the path, and the one longer than \(N/2\) recovers its direction. This makes the counted paths and directions disjoint, including across different values of \(h\). The old one-segment regions each have just one segment longer than \(N/3\).

Writing \(P_{h,v}\) for the number of **unoriented** paths with those parameters, division by the full number \(\binom{N+E-1}{E-1}\) of named length vectors gives the following lower limit for the proportion of labelable subdivisions in every order residue:
\[
 \frac{E}{288^{E-1}}+
 2\sum_{h\ge1}\sum_{v=0}^h
 P_{h,v}\binom{E-1}{h}
 \frac{2^{-v}}{16^h\,288^{E-1-h}}.
\]
The same bound holds after forgetting the segment names. The counted union is invariant under type-preserving symmetries. Each nonidentity symmetry for \(E\ge2\) equates two length coordinates and fixes only \(O_S(N^{E-2})\) vectors, so Burnside's formula gives the same limiting proportion. A single shared hub with three leaf triangles has \(E=3\) and \(P_{1,1}=3\), giving \(1/27648+1/768=37/27648\). Its second term has two arms longer than \(N/3\) and none longer than \(5N/8+O(1)\). Requiring the third arm to have length between \(cN\) and \(2cN\) for any fixed \(0<c<1/576\) retains positive area and lets all three arms grow.

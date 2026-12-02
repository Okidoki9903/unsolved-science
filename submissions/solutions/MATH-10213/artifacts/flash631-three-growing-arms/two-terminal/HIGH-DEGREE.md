# Shared vertices of arbitrary degree along a triangular snake

Here \(n=4m+e\) is the total number of triangles, with \(e=-1,0,1,2\). Use the [two-end construction](README.md) and its [degree-three extension](VERTEX.md). All positions below use local G indices. Put \(J=[\lceil m/4\rceil,\lfloor m/2\rfloor]\cap\mathbb Z\).

Choose at least one group \((a_i,r_i)\), in increasing order of \(a_i\), with integers \(r_i\ge1\). Its middle rows are \(a_i,\ldots,a_i+r_i-1\), all in \(J\). Require \(a_{i+1}\ge a_i+r_i+2\). The group creates one shared vertex incident with exactly \(r_i+2\) triangles of this part of the graph. The first and last belong to the connecting snake. Each of the other \(r_i\) triangles has two further vertices: one remains private and the other may carry an arbitrary rooted triangular cactus.

Let \(H\subset J\) be the set of rows carrying a **nonempty** rooted piece. A row of \(H\) within a group is an active offshoot. Every group row outside \(H\) remains a single undecorated triangle. A row of \(H\) outside the groups is a T site, with the piece attached at the third vertex of its connecting triangle. T sites may be consecutive. Exclude \(a_i-1\) and \(a_i+r_i\) from \(H\) for every group, as in the constructor. Each end also has a rooted piece, possibly a single vertex. Write \(s=|H|\), \(q=\sum_i r_i\), and let \(K\ge1\) count just the triangles in all the rooted pieces, excluding the \(q\) compulsory offshoot triangles.

The entry move at \(a_i\) is **left** if \(a_i-\sum_{k<i}r_k\) is odd and **right** otherwise. All \(r_i\) extra moves of that group take the same side. Define
\[
  q_L=\sum_{i:\ {\rm entry\ left}}r_i,\qquad
  f=q\bmod2,\qquad S=q_L-\lfloor q/2\rfloor,\qquad
  b=[e=-1,\ m\equiv1\bmod3].
\]
The following sufficient conditions apply independently of the number of groups.

| Bank | Allowed final displacement |
|---|---|
| Ordinary, \(e=0,1\) | Every \(S\) |
| O'Keefe, \(e=-1,\ b=0\) | Every \(S\) |
| O'Keefe, \(e=-1,\ b=1\) | Every \(S\) |
| Hilton, \(e=2\) | \(S\le0\) |

If
\[
 m\ge1024(q+1)+72(K+2)+24s ,
\]
the resulting graph has a graceful labeling for \(e=0,1\). For \(e=-1,2\) it has a labeling in \([0,3n+1]\) omitting the vertex mark \(3n\), with edge differences \(1,\ldots,3n-1,3n+1\). All the labelings at a fixed order use the same partition of differences into triples. The construction and the formulas below prove the claim under the displayed sufficient conditions.

## Coordinates of the graph and its rails

Let \(D(j)=1+2m+[e\ne-1]+b+j\), and put \(c(j)=\#\{k<j:k\text{ is a compulsory offshoot row}\}\). After the \(q\) offshoot triangles are removed, the connecting snake has \(n-K-q\) triangles. An ordinary T site lies at zero-based position \(D(j)-c(j)\). The hub of group \(i\) is shared by the connecting triangles in positions \(D(a_i)-c(a_i)-1\) and \(D(a_i)-c(a_i)\).

For this group add repeated moves into \(a_i+1,\ldots,a_i+r_i\), preserving the entry side. All other G moves alternate in the index with the extra moves removed, before accounting for the two marker omissions and later donor omissions. The run contains \(r_i+1\) moves and holds the other endpoint for \(r_i+2\) triangles, from \(a_i-1\) to \(a_i+r_i\). Every intermediate changed endpoint occurs in one triangle of this run. The moves just outside it affect the opposite rail. The group separation keeps these runs distinct. Removing their middle triangles leaves a simple snake. The offshoot triangles in one group meet one another only at the single stated hub.

Write \(C_0(j)=\lceil j/2\rceil\), \(C_1(j)=\lfloor j/2\rfloor\). Before any omission let \(t(j)\) be the number of extra moves into rows through \(j\) inclusive, and \(t_L(j)\) the number of these on the left. Deleting them leaves \(j-t(j)\) ordinary moves, the first on the left. Hence
\[
 L_j=L_0+\lceil(j-t(j))/2\rceil+t_L(j).
\]
The active low mark is
\[
 u_j=5m+\chi-\lfloor3j/2\rfloor+
       \lceil(j-t(j))/2\rceil+t_L(j)-\lceil j/2\rceil ,
\]
where \(\chi=b,2e-1,2+[m\text{ even}]\) in O'Keefe, ordinary and Hilton banks respectively. The change to the old formula has magnitude at most \(q\). The low candidates decrease by one or two per row anywhere in \(J\), because each left increment is zero or one and each gap decreases by two. The roots are distinct, including in long consecutive runs. Use highs on bare group triangles and elsewhere in G except for the terminal and repair rows below.

After all extra moves, \(L_j=L_0+C_f(j)+S\) until the first marker omission. Choose \(h_1\) as the largest index at most \(7m/8\) of parity \(f\) in the ordinary and Hilton banks. In O'Keefe choose it at most \(3m/4\), with the same parity and \(h_1\equiv-b-1-f-S\pmod3\). Take \(h_2\) as the largest integer at most \(15m/16\) of parity \(1-f\), in every case, including \(H=\varnothing\). The groups are finished before \(h_1<h_2<m\). Both skips take two right units. Between them the left endpoint is \(L_0+C_{1-f}(j)+S-1\); after both and before the regular omissions it is \(L_0+C_f(j)+S-1\).

The terminal left endpoint is \(U=L_0+C_f(\ell)-1+S\). Subtract \(S\) after the groups and use the final-rail calculation of the degree-three proof: the two parity cases have complementary late moves with the same width decreases at all regular omissions. The final private mark is \(z=U+\gamma\). The \(h_1\) row attaches at the opening exterior; the \(h_2\) row attaches at \(z\).

## The early rows, end markers and unit repair

Compared with the [two-end table](README.md), evaluated at the current \(h_1,h_2\), the first marker labels \(x_1,y_1\) are unchanged. The second marker labels \(x_2,y_2\), and \(z\), increase by \(S-[f=1,\ell\text{ odd}]\). In particular
\[
\begin{aligned}
 33m/8-q-1&\le x_2<33m/8+q+8,\\
 145m/16-q-1&\le y_2<145m/16+q+9,\\
 17m/4-q-2&\le u_j\le37m/8+q+4 .
\end{aligned}
\]
Outside O'Keefe, \(39m/8-1<x_1\le39m/8+2\), \(39m/4-3<y_1\le39m/4+5\). In O'Keefe \(19m/4-7<x_1\le19m/4-1\), \(y_1=8m-2-h_1\). Since \(m\ge1024(q+1)\), the roots satisfy \(x_2+2\le u_j\le x_1-2\), and all roots lie in
\[
 I=[4m+p,5m-p],\qquad p=16+4q .
\]

The early rails, the fixed private marks and the macro gap in the right rails are unchanged. For an early ordinary or O'Keefe standard row keep its low when this exceeds \(U\) and avoids the fixed low and \(z\); otherwise use its high. In both banks \(z\le2m+3+q\). A switch due to the cutoff or to \(z\) therefore comes from a low at most \(2m+3+q\). The two candidates sum to \(12m+3e-[i\text{ odd}]\) in ordinary banks or \(12m-1+[i\text{ odd}]\) in O'Keefe. Thus any such forced high is at least \(10m-q-4\). A switch forced by the fixed F low still has high at most \(9m+4\), strictly inside its bank's macro gap. All high candidates remain below the original upper edge of that gap and omit the original donor residue \(\rho\). Fixed ordinary H and F marks are \(5m-1+2e,3m-1\); fixed O'Keefe A, H and F marks are \(4m-1,5m-1,3m+b\). They clear the terminal low and the two donor lanes.

In Hilton, \(S\le0\) gives \(z=2m+[m\text{ even}]+1+S<2m+3\). Hence the fixed A mark \(2m+3\) survives, and all B lows still exceed that mark and the rail cutoff. A D row can switch only from a low at most \(2m+3\). Its high is at least \(10m+1+2[m\text{ even}]\), lies inside its original macro gap and misses \(\rho\). Hilton's skipped early C mark is at most \(m/2+1\) or at least \(11m+6\); its relation to its own rails is unchanged. The terminal low exceeds \(U\), is above the possible low C mark, and is below A and F. The initial hook omissions in Hilton and reflected O'Keefe are unchanged.

The chosen early lows stay below \(4m+1\) apart from the fixed H/F marks above \(5m-2\). The regular G highs \(L_j+n+p_j\) are strictly increasing; their initial high lies above the fixed early low tips. Each G gap exceeds the remaining width decrease, so every such high is below the final right rail. This rail is \(U+W_0<9m-2\), and the terminal low lies below the first G high. The bounds on \(y_2\) and the ordinary or Hilton \(y_1\) put them above \(9m+4\), below \(10m-q-4\), and in the macro gap, with \(y_2<y_1\) whenever both are there. In these comparisons \(q+1\le m/1024\).

O'Keefe's \(y_1\), near \(29m/4\), is inside the terminal rails. For \(j<m\), an upper bound on each tested G high is \(5m+b+\lceil3j/2\rceil+q<y_1\). This also follows between \(h_1,h_2\) from the displayed intermediate rail formula. For \(m\le j\) before the regular omissions the high is
\[
 5m+b+1+S+j+C_f(j).
\]
The variable term uses residues \(0,2\) for \(f=0\) and \(0,1\) for \(f=1\). The congruence for \(h_1\) puts \(y_1\) in the missing residue. At \(\lfloor7m/4\rfloor\), before the first regular omission, the high exceeds \(y_1\) even with \(S=-q\). Subsequent highs increase strictly.

If \(b=1\), the spliced Z row at \((m+1,m+2,6m+1)\) needs one additional check. Through \(m/2\), all G highs are below \(6m+1\), by the bound \(5m+1+\lceil3j/2\rceil+q\). By \(h_1+1\) the G high exceeds \(6m+1\), since \(h_1>3m/4-6\), \(S\ge-q\), and \(m\ge1024(q+1)\). Only \(m/2<j<h_1\) can collide. There its high is \(5m+1+S+j+C_f(j)\). At equality \(j+C_f(j)=m-S\) and its alternative low is \(6m+1-3j\). This equals \(4m+2S+1\) for even \(j\), or \(4m+2S+2-2f\) for odd \(j\). Crucially, it is \(1\equiv4m\pmod3\) because \(m\equiv1\pmod3\). Every standard early low \(4m-1-\lfloor3i/2\rfloor\) has residue \(4m-1\) or \(4m-2\); the fixed A low \(4m-1\) also misses this residue. This separates the repair even when \(S<0\). Its interval \([4m-2q,4m+2q+2]\) misses H and F, lies above all left rails, below all right rails, and below \(4m+p-1\). It also misses all retained G highs and the terminal low. Use this alternative if equality occurs. Strict increase makes it unique.

## Donors and a free neighbor for the reserved row

For a regular donor use distances in the same residue class modulo six as in the two-end construction, through \(6A\), where \(A=\lfloor(m-38-8q)/24\rfloor\). Its maximum normalized displacement \(3+12A\) is at most \(m/2-p\); an inward step from either half therefore stays in \(I\). All possible donor indices are later than \(7m/4\). The physical upper lane \(W_0+I\) lies inside the macro gap above both end markers, and requiring residue \(\rho\) clears every selected early high. The lower lane and its one-unit margin clear the possible O'Keefe repair.

A regular prefix of length \(i\) has \(s+2+i\) marked lows, \(i\) occupied highs and \(i\) used distances. Each old low together with its two neighbors rejects at most one candidate in a class with spacing six. For each of the two end markers \(y_j\), forbid \(y_j-W_Z\) and \(y_j-W_Z+1\) in a reserve bank. These adjacent integer positions together exclude at most one candidate per marker. At least \(A-3i-s-4\ge3(K-i)\) regular choices survive. This argument permits adjacent initial roots.

Choose the rooted block order before making any donor choices. If the separate unit row is reserved and any block has a parent outside the initial root set, a deepest such block is a leaf. Place it last and protect its parent route as in the two-end construction. Its low parent has both neighbors free, since the regular donors exclude the neighborhoods of earlier lows. Otherwise every block is attached directly at an initial root. Among the roots bearing a block, choose the **smallest physical low mark** and put one of its blocks last. Its lower neighbor is free. Indeed every listed interior root is active, the only possibly inactive roots are the two ends, and these differ by at least two from the others. All subsequent lows also exclude that neighbor. This establishes existence for every prescribed rooted forest; an arbitrary order hard-wiring another final leaf need not work.

Use the downward unit \((u,u-1,u+W_Z-1)\). Here \(W_Z=5m+1+2e\) at ordinary orders and \(5m\) in the O'Keefe reserve case. For every possible parent the far mark lies in \([9m+p-1,10m-p+2]\), above \(9m+4\) and below \(10m-q-4\) and the upper lane. For a newly chosen parent the two exclusions avoid the end markers. For initial \(x_2\), its far mark lies between \(73m/8-q-2\) and \(73m/8+q+10\). For an interior root it lies between \(37m/4-q-3\) and \(77m/8+q+6\). For initial \(x_1\), it is within 9 of \(79m/8\) at ordinary orders or of \(39m/4\) at O'Keefe orders. The bounds on \(y_1,y_2\) above separate each interval, since \(m\ge1024(q+1)\). These lane and marker checks cover all stages, including bare groups with no active interior root. Using each row once now proves the graph and edge-difference assertions.

## Removing the Hilton sign restriction

For a statement valid with either sign at every order, take the eligible interval from (lceil m/4
ceil+1) through (lfloor m/2
floor), and require (mge1024(q+1)+72(K+3)+24s). Given a Hilton pattern with (S>0), absorb the first connecting triangle into the initial rooted piece. The common vertex of that triangle and the next becomes the new end root. It was a private end vertex of the shortened connecting path. The absorbed triangle has the former end root as one of its children. The old initial piece remains attached to that child. The abstract graph is therefore unchanged.

The shortened connector has one fewer triangle. Every later site position drops by one, which is exactly the shift from (j) to (j-1) in (D(j)-c(j)). All groups and active tips still lie inside the original eligible interval. The shift reverses the entry side in every group and gives (q_L'=q-q_L), so (S'=f-Sle0). The direct Hilton proof now applies with (K+1) rooted triangles. The other end, group sizes and continuations are unchanged. The same partition of edge differences is used because the total order and table are unchanged.

The [wrapper](endpoint_absorption.py) puts the absorbed triangle first in the enlarged input list. The [independent scorer](absorption_audit.py) recovers this triangle at the physical end marker, restores it to the connector and checks the original positions and branches. [Physical replay](absorption-replay.json)

## Fraction of subdivisions of a fixed skeleton

Take any fixed reduced triangle/shared-vertex incidence tree with \(E\ge2\) segments and the [usual length coordinates](VOLUME.md). Write \(z_g\ge0\) for the extra triangles of segment \(g\), \(b_g=1\) for a segment joining vertex nodes and zero otherwise, and \(n=C+\sum_g z_g\), where \(C\) counts the skeleton's triangle nodes plus \(\sum_g b_g\).

Orient a path \(P\) of \(h+1\) segments, \(h\ge1\). Its internal T nodes have degree three. At each internal V node of degree \(d_i\ge3\), put \(r_i=d_i-2\), one compulsory offshoot on each unused incident segment. Require \(z_g\ge1\) on each such segment. These segments are distinct by the tree property. Their first triangle then has a private vertex and a continuation vertex as required. If desired impose the same lower bound on all off-path segments. Each is a fixed unit cost. Keep endpoint triangles in the end pieces. Components beyond the chosen path may branch arbitrarily.

For its path segments let \(d'_k=z_{g_k}+b_{g_k}\). At the \(i\)th internal node put \(a_i\) for its group start or its single T row, and let \(w_i=r_i\) at a V and \(w_i=1\) at a T. The incoming segment brings the projected snake's triangle count to \(\sum_{k\le i}d'_k+\#\{\text{preceding T nodes}\}\). Undoing the earlier compulsory deletions therefore gives the same inverse for both types,
\[
 D(a_i)=\sum_{k\le i}d'_k+\sum_{k<i}w_k,\qquad
 K=C+\sum_{g\notin P}z_g-\sum_{g\in P}b_g-\sum_{i=1}^h w_i .
\]
Choose the \(a_i\) with a constant minimum separation large enough for every prescribed group, and a constant margin at the top of \(J\). Then the inverse differences give nonnegative segment coordinates even when \(b_g=1\), and every group lies wholly in \(J\). The last path coordinate follows from \(n\).

Write \(v\) for the number of V nodes on the path. In the space of ordered sites in \(J\), each of the \(2^v\) left/right patterns has the same leading count. For each group, its entry parity differs from its raw start parity by the fixed total of earlier extra moves. Thus the direction constraints prescribe exactly one parity at each group start. Partition \(J\) into consecutive pairs and choose distinct pairs for the \(h\) ordered sites. The fixed gaps, margins, and the choices with a repeated pair affect only \(O_S(|J|^{h-1})\) tuples. With \(v=0\) use the interior-T theorem.

Endpoint absorption allows every pattern in every residue. Discarding the first eligible position and reserving capacity for one extra triangle cost only fixed constants. Hence each path has weight one. For a path without an internal V node use the T-site theorem directly.

Now \(N=n-C\), \(|J|=N/16+O_S(1)\), and the \(E-1-h\) off-path coordinates have total at most \(N/288+O_S(1)\) by the displayed bound on \(m\). All fixed constants, including the margin for \(q\), are absorbed here. The long initial segment is between \(9N/16-O_S(1)\) and \(5N/8+O_S(1)\); the long final segment is between \((3/8-1/288)N-O_S(1)\) and \(7N/16+O_S(1)\). Every remaining segment is at most \(N/16+O_S(1)\). Thus different paths and directions have disjoint recognized vectors: exactly two segment lengths exceed \(N/3\), and only the first exceeds \(N/2\).

Summing over **unoriented** paths \(P\) of at least two segments, the lower limiting proportion of labelable subdivisions is at least
\[
 \frac{E}{288^{E-1}}+
 2\sum_P\binom{E-1}{h(P)}
        16^{-h(P)}288^{-(E-1-h(P))}.
\]
This bound applies separately in all four order residues. The first term counts the one-long-segment regions. The proof by dividing ordered site and simplex counts by \(\binom{N+E-1}{E-1}\), and the passage to unlabelled graphs via Burnside's formula, are as in the degree-three result. In particular every branching skeleton has a two-long-segment region of positive limiting measure. Requiring every off-path coordinate to lie between \(cN\) and \(2cN\) for sufficiently small fixed \(c>0\), and keeping the finitely many ordered sites in separated subintervals, still gives positive limiting measure with all segments growing.

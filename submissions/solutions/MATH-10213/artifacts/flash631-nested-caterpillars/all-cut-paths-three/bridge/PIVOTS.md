# Opposite-center cut paths from 151 triangles

Let the order be $4s-1$. The argument below covers every pair of unequal center moves for $s\ge38$. The preceding [four-piece reduction](../FOUR-PIECES.md) and [direct donor construction](../DIRECT.md) supply the row table and its fixed labels. The donor inequalities alone first cover $s\ge70$. The final two sections cover the intervening orders down to 38.

## Two positions for the terminal donor

Use the records $(j,x,y,f)$ and $(h,X,Y,F)$ in the [earlier count bounds](../ADAPTIVE.md). Put $p=s-j$, $k=y-j-x$, and $a=s+k$. The original first half contains $a$ left moves. Let $P(i)$ count the left moves before position $i$. In the first piece take the first adjacent LL, with first position $d_1$, and the last adjacent LL, with last position $d_2$. Let $b$ and $B$ count the R's before the respective runs. Then $0\le b\le B\le x$. Before the first LL every L is followed by an R, so $d_1\le2b$. The reversed suffix gives $d_2\ge p-1-2(x-B)$.

For $q\ge\max(1,-\Delta)$ let $c+q+h_R$ be the position of the $(q+1)$st L from the center. Delete $r=q+h_R-1$ letters from a surviving R run of the second piece and restore them using $r$ regular donors. Restore one deleted L with the terminal unit. The case $r=0$ requires only the terminal donor. Put $u=s+k-1+q+f$ and $H=u+6s$.

If an early high equals the F private label then its index $i$ satisfies $i+Q(i)=a+q-1$, where $Q$ counts left letters in the shortened word. The original scalar guard $s\ge2j+x+k+q+2$ puts every such hit before the R deletion. For the first choice of L, a clash after the deletion requires $t+P(t)=a+q+1$, with $t=i+1$. For the last choice, a clash before the deletion requires $t+P(t)=a+q-1$, with $t=i$. Removing any letter of a run of equal moves produces the same shortened word and the same attachment joint.

For each retained level $\ell=q\pm1$ require both bounds
\[
 s\ge4b+2-k-\ell,\qquad s\ge2j+4(x-B)+x+k+\ell+3.
\]
The original walk $t+P(t)$ is at most $4b$ up to $d_1$. At $d_2$ it is at least $2[p-1-2(x-B)]-x\ge a+\ell+1$. Thus all target hits lie strictly between the deletions. To check the two possible indexing exceptions, consider first $i\le d_1$ when removing $d_1$. A hit would require $a+q-1\le4b$. The lower guard implies that equality is the only possibility. It would require $i=d_1=2b$, where the actual walk equals $3b$. Equality implies $b=i=0$, whereas ordinary early rows have $i\ge1$. For $i>d_2$ when removing $d_2$, the original index becomes $t=i+1\ge d_2+2$. The walk there exceeds $a+\ell+2$, the level the shifted hit would require.

The walk takes a step of size one on R and two on L. Each odd gap between successive target levels therefore spends a separate R between $d_1$ and $d_2$. Their total is at most $B-b$. One can also use the parity at each end. With smallest and largest levels $\ell_0,\ell_m$, the required count is at least
\[
 ((a+\ell_0-b)\bmod 2)+\sum_{i=1}^m((\ell_i-\ell_{i-1})\bmod2)+((B-a-\ell_m)\bmod2).
\]
This follows because $t+P(t)=2t-\#R[0,t)$. The calculation remains valid if $d_1$ and $d_2$ belong to the same long L run.

## Exact donor-label test

Relative to $H$, the terminal tips are $-z$ and $1-z$, where $z=k+q+b'+2$ and $b'$ is $b$ or $B$. At an R anchor with coordinate $A$, put $L=u-A=q+\mathrm{free}$ with $0\le\mathrm{free}\le y$. A donor at distance $t$ has offsets $-2-L-t$ and $1-L+t$. All donor tips must be distinct and must avoid zero.

Suppose the ordinary late low at index $j'$ has offset $-d$. If its preceding $j'$ late moves contain $e$ right moves, then $d=1+j'+e$. Its alternate high has offset $2d-3-3e$. The complete list can use $0\le e\le\min(Y-h_R,\lfloor(d-1)/2\rfloor)$. There are no hits for $d<2$. For every terminal or donor tip below $H$, exclude zero and every donor or terminal tip from its list of possible alternate highs. Different actual switched highs are already distinct because the high stream increases. If the first few of those $j'$ moves are known, narrow the list of $e$ by counting the R's in that prefix. These calculations allow either terminal tip, and also the upper regular donor tip, to lie on either side of $H$.

One deterministic choice of distances uses this list against every earlier tip. A second choice separates the switched highs of regular donors using the interval bounds in the [direct proof](../DIRECT.md). The verifier can use either. With maximum deficit $D$, maximum positive excess $E$, and last omitted distance $t_{\max}$, the guard $s\ge k-1+q+f+E+2$ keeps every switched high and positive graft tip below the opening private $8s-1$. The remaining rail, placement, and width bounds are those of the [earlier table](../ADAPTIVE.md) applied to the actual $r$ and $t_{\max}$.

The script **donors.py** obtains $s\ge70$ without Z3 on all 1,468 ordered count records. **pivot_examples.py** checked one full graph in every record at its own cutoff. It used the second placement 16 times, used no regular donor in 391 graphs, and put both terminal labels above $H$ in two graphs.

## The finite bridge

The earlier 16-and-up sweep proved 108 unordered cell intervals empty. It uses the actually blocked early row of the unturned Bang table. When the terminal right jump skips two positions, either the selected high equals the final rail or its surplus is at least three. The four-layout failure queries use integer prefix counts. For $i\le j$, any two true counts differ by an integer between zero and $j-i$. Adding these inequalities lazily only broadens the feasibility problem until the sorted checkpoints admit a consistent interpolation.

At $s=43$, 102 other unordered count cells with two-pivot cutoffs above 43 needed a further check. The [proof inventory](certificate.json) uses the widest available certified intervals, including overlaps with the later checks starting at 38. Eight of the original 102 needed a further check. The conditional-prefix queries in **queries.py** eliminate six. These queries record the third-piece R's by their number of preceding L's, with all sufficiently late ranks clipped to a common overflow rank. They identify the actual first and last LL of the specified piece.

Two cells remain. For $(2,1,5,1)^2$, calling **prefixes.outcomes** at $(s,q_{\max},K)=(43,7,2)$ leaves no signature. Here $K$ is the length of known late prefix used in the switch formula. For $(1,3,3,1)^2$, the unconditional prefix check at $(45,10,2)$ suffices from 45, including both parities. At $(42,8,3)$ the endpoint parity check above leaves no signature and covers every larger even $s$.

At $s=43$, cell $(1,3,3,1)^2$ has 15 surviving signatures. Each has $b=0$, with $B=0$ for ten signatures and $B=1$ for five. All three exceptional ranks are at most five, so none is clipped. Each signature gives the exact third piece and the permitted first pieces. Among choices for the three R's in the first 42 positions, the first letter is fixed L. Eight choices give $(b,B)=(0,0)$ and 140 give $(0,1)$. Thus each oriented bank has $10\cdot8+5\cdot140=780$ entries. For entries $(A,C)$ and $(B,D)$ the full word is $A\,\mathrm{rc}(D)\,C\,\mathrm{rc}(B)$, where $\mathrm{rc}$ means reverse and interchange L and R.

The finite verifier tests the source nested intervals and their available unit turns in both directions and with both letter names. It reserves the endpoints and the required omitted hooked vertex, then uses bipartite matching to give each triangle a distinct private label. If these attempts fail, it removes the final unit of the direct O’Keefe table. Deleting one of two consecutive equal moves preserves their joint. The verifier tries the six placements of the missing triangle at that joint and reserves its two new tips before checking the remaining rows. Of 608,400 ordered words, 605,696 match before this repair and 2,704 need it. Zero remain. The source row inventory in **banks.py** verifies the required edge differences independently of the word.

The command **python -I -B -O verify.py finite** includes this census.

## Additional finite orders 38 through 42

For these five orders the same proof also uses the actual original prefix walk of each candidate first piece. Keep that piece for a signature only if all its required levels are attained strictly between the two terminal removal positions. The strict inequalities were verified in the first section. If an exceptional rank has been clipped to the overflow value, expand it to all allowed actual ranks up to the total number of L's in the piece. Sorted ranks may coincide, so sequences with repetitions are required. The resulting two banks use the same Cartesian product as above. A zero bank gives immediate coverage.

The [proof inventory](certificate.json) specifies each interval contradiction and each fixed-order bank. Sizes explicitly reconstructed by the native matcher are:

| $s$ | Ordered combinations matched | Needed the terminal-triangle repair |
|---:|---:|---:|
| 38 | 648,905 | 0 |
| 39 | 2,824,057 | 33,856 |
| 40 | 10,763 | 4 |
| 41 | 11,664 | 16 |
| 42 | 0 | 0 |

At 42 every residual bank is empty or covered by the endpoint parity check. No size limit or unmatched word occurred in these five orders. Combining the two finite bridges gives the cutoff $s\ge38$, or $n\ge151$ in residue class three. The earlier separate small-order result through $s=15$ and the [order-16 proof](BOUNDARY.md) leave $17\le s\le37$.

The same finite command regenerates the five rows. The wrapper checks the half-bank sizes and the counts of matched graphs and rejects every unexamined or unmatched case.

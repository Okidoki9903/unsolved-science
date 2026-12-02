# Adaptive O'Keefe donors for $m\ge22$

This part proves the unbounded range in the [all-order theorem](README.md). The original layout reductions use [core rail admission](CORE.md) and the [front type equations](FRONT.md).

## Exact reachability of prefix counts

For a binary word of length $N$, let $Q_t$ count L's in its first $t$ positions. The no-three rule is exactly the system of difference constraints
$$
0\le Q_{i+1}-Q_i\le1,\qquad 1\le Q_{i+3}-Q_i\le2.
$$
For a segment of length $h$, the minimum count is $\lfloor h/3\rfloor$ and the maximum is $h-\lfloor h/3\rfloor$. The inequality follows by dividing the segment into triples and a remainder. A phase of a periodic 001 or 110 word attains each extreme and extends to the full length of the word.

In the directed difference-constraint graph, an inequality $Q_b-Q_a\le w$ is an edge $a\to b$ of weight $w$. The shortest-path bound $d(a,b)$ is the maximum attainable difference $Q_b-Q_a$. In one direction, summing along a path gives an upper bound. In the other, the distances from $a$ give a potential satisfying all constraints, since $d(a,b)\le d(a,i)+w$ for every edge $i\to b$ of weight $w$. Therefore $d(a,b)=h-\lfloor h/3\rfloor$ if $b-a=h\ge0$, and $d(a,b)=-\lfloor h/3\rfloor$ if $a-b=h>0$.

Consequently the pairwise interval inequalities are already an **exact** projection onto any prescribed set of prefix count checkpoints, including $Q_0=0$. Indeed, for values $Q_a=u_a$ at the pinned indices, put
$$
Q_i=\min_a\{u_a+d(a,i)\}.
$$
Every edge inequality is preserved by this minimum. Each pinned value is attained by its own term and no other term is smaller there, precisely by the pairwise inequalities. The resulting potential is integral. Its successive differences give an actual word and it obeys the no-three constraints. This also applies when the checkpoint indices were first found by integer solving. In the geometric checks below, every bit that matters is a difference of two pinned counts, not an independent bonus variable. [Explicit reconstruction and count controls](checkpoints.py)

## A clearing O'Keefe front after one deletion

Write $c=2m$, $k=\lfloor(2m-1)/3\rfloor$, and normalize the original center to R. If an adjacent move agrees, read towards it and use the standard O'Keefe table. For the other words the center is LRL. We may assume that original Hilton, O'Keefe and traded Hilton with either choice of K have all failed in both directions and both unit forms. The [core rail proof](CORE.md#rail-admission) validates these tests for $m\ge22$ with no probabilistic assumption.

Write $S_i=\#\mathrm{R}[i,c)$ in either reading direction. A traded Hilton high-K hit at $i\le k-1$ gives $S_k\le S_i=i+5-\beta\le k+4$. The other reading direction's low-K failure supplies $j\le k$ with $2j+S_j=2m-1$. Since $S_j-S_k\le k-j$, we have $S_k\ge 2m-1-2k\ge k$. Original Hilton's low A would work if its final left endpoint were at most $2m+2$. Its two initial and unit bonuses total at most two, so the original word has at least $2m+1$ L's.

The [front type calculation](FRONT.md) assigns each half a type $(\Delta,D)$. A pair of halves survives only when each half's $\Delta$ belongs to the other's $D$. We only need the O'Keefe deletion tests. Try the first move of a repeated pair in the crossing window $[k-7,k+7)$ or the bonus window $[m-5,m+3)$. At least one move remains at that joint.

Delete the chosen move at index $p$, obtaining $v$. If $v_c=v_{c+1}$, the agreeing O'Keefe front is clear. Otherwise use the shortened word without complementation, so its physical macro move is R. Let $T_i=\#\mathrm{L}_v[i,c)$. At the critical index,
$$
T_k=2m-k-S_k-e,\qquad e\in\{0,1\}.
$$
For $p\ge k$, $e$ records whether the deleted move was L. For $p<k$, it records whether the original move at $k$ was L. In either case the original center R has entered the interval but adds no L. The O'Keefe walk is $2i+T_i+\beta$ for a unit bonus $\beta\in\{0,1\}$. A failure requires a hit of $2m$ at $i\le k$. The value at $k$ exceeds the target by at most $k-S_k-e+\beta\le1$, while the walk increases by at least one per step. Any hit is therefore in $[k-1,k]$. The test uses the slightly wider $[k-5,k]$, so absence of its hit does certify a clearing O'Keefe front.

The [restricted window replay](front.py) finds no compatible pair of original types for which neither half offers such a deletion. For $22\le m\le35$ it retains the actual joint window and counts feasible tails. For $m\ge33$ the crossing and bonus windows do not overlap. Allowing the windows to be independent only enlarges the candidate types. Increasing $m$ by three increases $k$ and each represented $S_i$ at the crossing by two. The crossing window translates by two positions and the bonus window by three. The original hit equations, type compatibility, and the shortened O'Keefe test are invariant. A deleted position in the crossing window is always before the bonus window, and one in the bonus window is always after the crossing window, so the deletion's index shifts are invariant as well. The three representative checks at $m=120,121,122$ cover the independent-window model. The true-size checks cover the overlap.

## Choosing and placing the O'Keefe donor

Omit an interior late row of zero-based late index $z$. The original table has width $8m+3-z$ and gap $4m-2z$ in that row. The full late rows have indices $0,\ldots,2m-1$. They are the G rows of O'Keefe, with their index decreased by one. After skipping $z$, the two adjacent unit width decreases become one decrease of two. The F row, first late row, last late row and early unit step are preserved.

Subtract $u=L_F$ from every label in what follows. The F private is $4m+1$, A's private is $A=4m+2-u$, and the first late right endpoint is $8m+3$. The last left coordinate lies in $[B,B+1]$, where $B$ is the exact value computed without counting the extra unit from the omitted late step. The last right coordinate is then at least $B+6m+4$. Write $h$ for the retained joint in this shifted coordinate system. Its value does not depend on the donor. The upper bound $B+1$ does not depend on the donor either. Put $a=\max(A,2m,B+1)$.

If the joint is low, aim the higher graft tip as near to the final right endpoint as the lower-tip bound permits. Use
$$
t=\min(B+6m+3,\ 2h+12m+5-a),\qquad
z_0=\max(1,h+8m+3-t).
$$
Set $z=z_0+1$ if $h+4m+3+z_0=4m+1$, and $z=z_0$ otherwise. Its exact new tips are
$$
G_0=h+4m+3+z,\qquad G_1=h+8m+3-z.
$$
The choice is tested to give $G_0>\max(A,2m,L_{\rm final})$, $G_0\ne4m+1$ and $4m+1<G_1<R_{\rm final}$. The order $G_0<G_1$ follows from the positive gap of the interior row. Any conflict is with a selected late high. Switch that row to its low. If it hits $G_0$, its new low is greater than $\max(A,2m,L_{\rm final})$ and less than the F private. If it hits $G_1$, its new low is between $L_{\rm final}$ and $2m$. The latter can meet one chosen early low. Switch that early row to its high. The final check puts this high strictly above the first late right endpoint, above E's high when E uses it, and below the first possible early right endpoint $10m+4$. Early high labels are strictly ordered. The two changed late lows lie on opposite sides of $2m$, and the other late high labels lie above F. These separations cover all further coincidences.

If the joint is high, compute the first B row $r$ whose low is at most $2m$. It exists because the last B gap is $2m+3$, while the L count between that row and F is at least $\lfloor(m+2)/3\rfloor>3$. The B lows decrease strictly. When E uses its low $2m$, only this row can be forced high by a collision with E. Let $t=8m+4$ when E uses its high. Otherwise let $t$ be $8m+3$ increased to the high of $r$ if that high exceeds $8m+3$ and the low of $r$ is exactly $2m$. Use
$$
z=\max\!\left(1,\ \left\lceil\frac{t+1-h+4m}{2}\right\rceil,\ a+8m+4-h\right).
$$
The new tips are $G_0=h-8m-3+z$ and $G_1=h-4m+2z$. The obligations put $G_0$ between $\max(A,2m,L_{\rm final})$ and F, and $G_1$ between the last protected early-special mark and the first early right endpoint. They also check every chosen early high for equality with $G_1$. Thus neither graft mark needs a switch.

In both cases, the unchanged core private labels have the rail admission already proved. Before subtracting $u$, A uses $4m+2$. The final left endpoint is at most $(8m+2)/3+3$, and an E low is $u+2m\le(4m+4)/3+2+2m$. Both are below A for $m\ge22$. The F private is above A since $u>1$, and the late highs are above F. The C mark sits in the skipped unit gap. On the left it is below the graft and alternate bands. On the right it is above the early right minimum, which the graft and alternate highs strictly avoid. The graft's three edge lengths are exactly the donor's three. Insert it between the two retained blocks at the marked joint. This restores the original run length and introduces no extra shared vertex. Reflect all labels after an initial left move to place the prescribed hook at $3n$.

## Integer obligations and replay

The [transport checker](transport.py) expresses each rail label as a prefix count of the shortened word plus the actual initial, unit and omitted-step bonuses. When the needed shortened prefix crosses $p$, its count is the original prefix one position later minus the deleted letter. The main O'Keefe jump goes right. The exact original middle bits, the repeated move to delete, the two live suffix intervals, and the lower bound on the original total L count are included. The checkpoint projection above justifies using the interval constraints even when two symbolic checkpoint indices change their order.

For each adaptive donor, first ask whether $z$ can leave the interval $1\le z\le2m-2$. In that query no potentially invalid late-row coordinate is introduced. Then ask whether any of the listed strict separation obligations can fail with an interior donor, including arbitrary candidate early and late rows for potential collisions. All four queries are UNSAT in quantifier-free integer linear arithmetic with unbounded $m\ge22$. The adaptive donor exists before testing its validity. In the high case the crossing row exists by the preceding direct count, and all other choices are explicit integer formulas.

The [coordinate controls](coordinate_controls.py) compare 3,312 expressions against literal source tables. The [literal controls](literal_controls.py) construct 140 graphs covering both joint sides, both center cases, and both repair stages. One adverse example at $m=22$ is reconstructed from its prefix counts. The fixed high donor causes an actual label collision on that example and the adaptive donor repairs it. Run the [default proof replay](check.py) and see the [recorded results](verified.json).

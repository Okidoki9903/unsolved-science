# Exponentially small exceptional fraction at orders $4m+2$

Let $F_{4m+2}$ count each unlabelled cut-path triangular cactus once, with no degree restriction. Two hooked Skolem pairings, together with relocating twelve or thirteen pendant triangles at one joint, give $1-F_{4m+2}=O(e^{-cm})$ for a constant $c>0$. The earlier two-pairing argument gave $O(1/m)$. The relocation changes which row supplies each pendant while preserving the prescribed graph. [Pairings and earlier obstruction](DENSITY-ONE-TWO.md) · [O'Keefe's row table and rules](OKEEFE-TWO.md)

## Changing the critical count

Use zero-based letters in a word of length $4m+1$. Set $C=2m$ and $K=\lfloor(2m-1)/3\rfloor$. Assume both letters occur in runs of at least fourteen near position $m$. From a run choose $d$ consecutive identical moves, leaving at least one occurrence at the joint. Delete these moves to obtain a shorter word. In either Skolem pairing, omit $d$ distinct late rows, away from the ends and from the large middle step. Use the shortened word on the remaining intervals. The removed triangles will all be attached at the marked joint. Its rail is well defined because at least one move of the run survives. Reinsert the $d$ triangles there in the block order. The joint run length increases by exactly $d$, restoring the original word up to letter complementation and hence the original cactus.

If the original letters at $C+12,C+13$ agree, take $d=12$. Otherwise take $d=13$. In the latter case the letters of the shortened word at $C-1,C,C+1$ are either different, equal, equal or strictly alternating. Thus the shortened center agrees with its following letter or differs from both its neighbors. When the center agrees with the following letter, the O'Keefe construction has a safe E-high in this direction.

In the isolated case normalize the shortened word to have center R. Its center comes from the same original letter regardless of the run chosen. All rows and moves up to the first late interval are still exactly those used in the earlier comparison at order $4m+2$. In particular, if both pairings encounter their early exceptional collision, a critical index $h$ satisfies
$$
 K-5\le h\le K-1,\qquad
 \#R[h,C)+\beta=h+5,\qquad \beta\in\{0,1\}.
$$
Consequently $K-6\le\#R[K,C)\le K+4$. This interval has width ten. The two choices of deleted run both lie strictly between $K$ and $C$. The two counts at the same index $K$ in the shortened words differ by precisely $d$: one deletion removed $d$ right moves and the other removed $d$ left moves from the same original interval $[K,C+d)$. Both words cannot have a count in that ten-unit range. At least one of the two core placements on at least one selected joint clears the early tests.

## Keeping the late rows and the new triangles disjoint

We give the separations at their limiting scales. Consider any sequence $m\to\infty$ for which every interval has discrepancy $o(m)$ from half its length and the marked run lies at position $m+o(m)$. All positions below are divided by $m$. Deleting up to thirteen letters changes every corresponding ordinary count by $O(1)$. Each retained late row still has its original width and gap. When rows are skipped, the next decline in width is the sum of the omitted steps and the next decrease in gap is twice this amount. Thus the two streams of late candidate tips remain strict. The first and last late rows and the middle and endpoint comparisons near them are unchanged. The largest change from the skipped width steps in a rail count is bounded by thirteen.

On O'Keefe's layout normalize the large F-to-G move to R. Before the large move the left rail ends near 1 and the right rail near 11. After it the left rail runs from 1 to 2 and the right rail from 9 to 8. The chosen regular early lows lie between 2 and 4 to limiting precision. Regular highs forced by a low at or below the last left endpoint have limiting lower bound 10. In the isolated-center case an additional early high can be forced by a collision with E's low; if allowed by the early test, its limiting value is 9. The large fixed tips are near 3 or 9 at E, 4 at A and 5 at F. The unit's skipped position is near $1/2$ or $23/2$. At late row $j/m\to x$, its original right tip tends to $5+3x/2$ and its other tip to $5-3x/2$. These follow by substituting the uniform rail counts into the row widths and gaps.

Choose $d$ distinct late indices $a=m+O(1)$, for example $m,m+1,\ldots,m+d-1$. Write $W_a,g_a$ for the width and gap.

* If the shared rail $H$ is high, $H/m\to23/2$. Add $(H,H-g_a,H-W_a)$ on each omitted row. The two groups of tips tend to $19/2$ and $9/2$. Both groups lie in free intervals of the core. Within each group the distinct gaps or widths give distinct labels.
* If $H$ is low, $H/m\to1/2$. Add $(H,H+W_a-g_a,H+W_a)$. Its tip groups tend to $11/2$ and $15/2$. Only chosen late right tips can meet them. Switch each colliding late tip to its low. These lows are distinct and tend respectively to $9/2$ and $5/2$. Only the latter group can meet a core tip, an early low. Switch every such early low to its high. A low of limiting size $5/2$ comes from index $j/m\to1$, since its size is $4-3j/(2m)+o(1)$ on either side of the unit. Its corresponding high tends to $19/2$, strictly between the potential early high near 9 and the other selected early highs of limiting size at least 10. The early high stream remains strict across the unit row. If the potential early low is already assigned high it creates no collision.

On the traded Hilton pairing the isolated-center construction uses a large left move. Its early chosen lows are at most 3 in the limit; selected early highs are at most 9 and start near 8. The first late left endpoint is near 3, the last is near 4 and the least right endpoint is near 10. The large fixed tips are near 7 at B and F and near 9 at K. A and the unit row use known skipped positions near the outer or early rails. A late row with $j/m\to x$ has candidate low $7-3x/2+o(1)$ and high $7+3x/2+o(1)$.

* If $H$ is high, choose $d$ indices $a=m+O(1)$ in one residue $r\bmod3$ such that $4m+2+r\not\equiv0\pmod3$. Add $(H,H-g_a,H-W_a)$. The graft highs tend to $19/2$ and are free. Graft lows tend to $9/2$; only a late low can meet them. Switch all colliding late lows to their highs. At such a collision $j/m\to5/3$, so the new high also tends to $19/2$. Two switched highs are distinct by strict ordering. Equality of the switched high associated with a graft low from row $b$ and the graft high from any row $a$ would require
$$
 W_j-2g_j=W_b-g_a,\qquad 1+3j=4m+3+2a-b .
$$
This contradicts the chosen residue. The equations use the actual late widths $8m+5-j$ and gaps $4m+2-2j$ and hold even across a skipped row.
* If $H$ is low, choose $d$ distinct $a=\lfloor5m/6\rfloor+O(1)$ and add $(H,H+g_a,H+W_a)$. Its tips tend to $17/6$ and $23/3$. The higher group is already free. A lower tip can meet an early low. Switch each such low to its high. A colliding row has index divided by $m$ tending to $7/9$, and its high tends to $55/6$, above every previously selected early high and below all right endpoints. All switched highs are distinct by strict ordering of the early high candidates.

In each construction one may reflect the whole graph at the end exactly as in its parent layout to put the hook at the prescribed label. All changed tips remain strictly inside the permitted range. Each added triangle uses exactly the three differences of the withheld pair. Insertion at the marked joint adds no other incidence.

## Probability of finding the runs

The strict limiting comparisons and the exact Hilton congruence imply that some fixed $\eta>0$ and $m_0$ suffice when every interval discrepancy is at most $\eta m$ and both required runs lie within $\eta m$ of index $m$. Otherwise for each integer $t$ one could choose a failure with $m\ge t$, discrepancy at most $m/t$, and both runs within $m/t$, contradicting the preceding argument along that sequence. Reduce $\eta$ if necessary so both runs are after $K$ and before $C$ and the initial early separation proof applies.

For fair independent letters, a union bound over all intervals and the fair-binomial tail bound make excess discrepancy exponentially rare. In the indicated window take disjoint blocks of fourteen letters. The probability that no block is all L, or no block is all R, is at most $2(1-2^{-14})^{\lfloor(2\eta m-O(1))/14\rfloor}$. This is exponentially small. The word-to-unlabelled correction from reversal is exponentially small too. These estimates prove the claim without specifying a numerical value of the exponential constant. The result concerns the fraction of shapes; it leaves open whether every finite cut-path cactus has the prescribed labeling.

The [literal replay](check_relocated_two.py) constructs the four graft types at both deletion sizes and checks the edge inventory and the ordered joint runs. An isolated-center control makes both tables reject the first run and checks the actual labeling at the opposite run. Run `python -I -B check_relocated_two.py --full` for the longer controls and the independent matching tests. [Placement code](relocated_two.py)

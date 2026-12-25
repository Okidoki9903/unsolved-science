# Every repeated middle move

A cut path at hooked order n=4m+2 has an almost-graceful Skolem labeling whenever its middle endpoint move agrees with either neighbor. The unrestricted census covers m≤12, and the earlier [donor bound](../THIRTY-NINE.md#non-isolated-center) covers m≥30. This proof treats 13≤m≤29 using prefix counts of the two halves.

Use the majority-center construction first. For the minority case name the old center L and reverse the reading if needed. Let a copies precede the center within its run and d−1 follow it, where a≥1 and a≥d−1. A failed direct O'Keefe placement forces a+d≤m. The exchanged Hilton construction deletes the d copies beginning at the center, uses physical L for old R and puts back the withheld triangles at their original joint u. Reserve s=min(d,max(0,a−2)) terminal donors and choose r=d−s≤3 adjustable donors. The [initial construction](../REPEATED.md) proves the separation of the terminal marks and gives the necessary witness p when O fails.

Let P(i) count old L before i in the head and A=P(2m). The letter following the d removed copies is R. Let Q count old L on the tail starting just after this R; it has length 2m−d. Thus T=A+d+Q(2m−d) is the old total. Both prefix functions start at zero and increment by zero or one. The two inequalities for an O-failure witness are T−P(p)≤p+b_O and 2p+A−P(p)≤2m+b_O−1, where 1≤p≤m−1 and b_O is the unturned O unit bonus. The reverse O table can also be tried since a≥1 supplies two consecutive central old L in that reading. Its old head count is T−A−1, and its prefix at i≤m+1 is Q(2m−d)−Q(2m−d−i).

## Conflicts for an adjustable donor

For a regular early index 1≤i<2m−1 with i≠m−2, put e=[i>m−2] and let b be the H unit bonus. The distance from u back to its left endpoint is

    D_i = 2m−A−i+P(i)+(1−e)b.

Its low has offset 4m−1−2i−D_i relative to u. It was selected high exactly when this exceeds 2m−3. A donor z has offsets 4m+2−2z and 8m+5−z. The following necessary equalities follow by subtracting these actual labels.

* A previously selected early high can equal the upper donor mark only if D_i=i+z+1−e and 3i+z≤2m+1.
* The lower mark forces an early switch only if D_i=2z−2i−3. Its new high equals K-high only if 3i+8−e=2z. It equals the upper mark of donor t only if 3i=2z−t−4+e, including t=z.
* An originally selected early high equals K-high only if D_i=i+5−e.

The earlier proof guarantees the upper right rail for interior donors through Z=min(floor(8m/5),2m−s−1). Beyond Z and before the terminal donors we check the rail directly. For a switched high at i, a lower bound for the final right endpoint minus that high is

    4m−2−T+P(i)−2i+s+(1−e)b+e.

Indeed the high is 8m+6+2i−P(i)+2f+e(b−1), with f the initial physical L bit, and the final right endpoint is at least 12m+4−T+2f+b+s. Exclude a donor if this difference bound is nonpositive. Its lower mark is still in the left macro gap, above the terminal lower marks, and its upper mark is above the fixed B/F and terminal upper marks.

## Two choices for K

For 13≤m≤20 try all r-element subsets of m+3,...,2m−s−1. K-high is free unless an original or newly selected early high equals it. Alternatively use K-low, of label u+4m+1. This lies above every left rail and between the donor bands. A late row whose low equals K-low must switch to its high. For raw zero-based index j, put q=2m−j. A hit is equivalent to a weighted right displacement of q from K through that row. Its new high is u+10m+2−3q, and 1≤q≤m since its left displacement 2j−2m+1 is nonnegative. The new high lies below the final right rail and above all ordinary late lows, the B/F marks and all terminal upper marks: the latter are at most u+6m+5+s with s≤(m−2)/2.

If the adjustable omissions before the retained j are z_0<...<z_(h−1), the exact weighted right count is

    Q(j+1−h) + sum_b (Q(z_b−b+1)−Q(z_b−b)).

The ordinary prefix is shorter by h. Each omitted unit of width duplicates the physical move crossing it. Adjacent omissions use the same move twice, and all terminal omissions follow j. For this unique late switch, its high can hit an original early high only if 3q=2m−4−i+e+D_i, or an adjustable upper mark only if 3q=2m−3+z. If it hits a high induced by z, both D_i=2z−2i−3 and 3i=2m−7+2z−3q+e must hold. The verifier tests these only when the raw row is retained and its exact weighted count equals q.

For each donor set the finite problem requires a common failure, or failures of both K choices. Every actual failed word satisfies these constraints. All 614 run sizes give UNSAT: the counts by m are 48,55,63,71,80,89,99,109. The two cases (m,a,d)=(14,1,1),(14,2,1) also require the reverse O failure. Using only the first reading leaves a model for each.

## Orders 21 through 29

The earlier K-low count for r≤2 still suffices at these orders, with its integer bound checked for each run size. For r=3 the earlier two-reading argument supplies some direction with K-high originally free: 2m−2floor((2m−4)/3)−5>11. Whenever its simple donor count falls short, impose failure on every set of r indices from m+3 through Z in such a direction. The prefix problem uses the common and high-specific equalities above. For the two remaining cases (21,2,3) and (23,2,3), use the equality of the two run lengths to try both readings with T=A_left+A_right+1, and extend the donor set to 2m−s−1 using the explicit rail bound. Each reading can then fail by an originally blocked K-high or by the donor exclusions. The two joint projections both give UNSAT.

[The verifier](central_runs.py) checks all run sizes. The [independent literal controls](controls.py) compare 54,376 early/late rows and 455 K-low switches with the actual frame, then check the whole graph for 628 donor placements (584 K-high, 25 K-low and 19 K-low with a late switch). The controls check the interpretation of the formulas; the count implications and the previous large-order proof supply the universal conclusion.

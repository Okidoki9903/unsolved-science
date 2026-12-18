# Hooked cut paths from 158 triangles

Every cut-path triangular cactus on \(4m+2\) triangles has the prescribed almost-graceful Skolem labeling for \(m\ge39\). The non-isolated-middle case already works for \(m\ge30\). Use the row formulas and graph realizations in the [earlier unrestricted proof](RESTRICTED-PORTFOLIO.md). The refinements below change the admissible donor intervals and the finite choice of front geometries. [Exact integer checks](proof39.py) · [Finite-window replay](Front39.cs)

## Isolated middle

Write \(k=\lfloor(2m-1)/3\rfloor\), \(c=2m\) and \(\delta=S_k-k\) for the excess of old R moves from \(k\) to the center. Normalize the old center to LRL. Retain the physical orientation, row formulas, and collision logic of the [integer interval proof](INTEGER-BRIDGE.md).

### Expanded late anchor

Let \(J=4m+2-k\) be the original index of the late anchor, \(P\) count physical L moves in the shortened word, and \(P^*(J)\) count them after interpolating omitted late rows. If \(h\) omitted steps precede \(J\), the expanded prefix consists of the original shortened prefix of length \(J-h\), with \(h\) duplicates, of which \(s\) are L. Thus \(P^*(J)=P(J-h)+s\), where \(0\le s\le h\le d\). Monotonicity and the unit Lipschitz bound on prefix counts give
\[
P(J-d)\le P^*(J)\le P(J-d)+d .
\]
Both tips have the same translation. This encloses them in an interval of width \(d\). Apply its upper endpoint to the two O-left comparisons for a switched late high. The Hilton comparison with at most six units of early low drop also precedes its unit throughout this range, since \(m-2-k\ge12\) for \(m\ge39\). All other late and final rail inequalities are retained. The new \(P(J-d)\) is an ordinary prefix variable subject to all pairwise order and difference constraints.

### Upper marks on early rows

For two increasing regular early indices \(i<i'\), let \(a=i'-i\), let \(q\) be the left displacement, and put \(\epsilon=1\) if crossing the unit. Then the early low drops by \(2a-q\) and the high rises by \(a+q-\epsilon\). This gives
\[
2(h_{i'}-h_i)-(l_i-l_{i'})=3q-2\epsilon .
\]
If the unit bonus \(b=1\), crossing it contributes a left unit, so \(q\ge\epsilon\). In this case the lower-slope comparison for highs forced by \(U\) has no additive loss. With \(b=0\) we retain the earlier loss of two. This applies in O's base case and to the upper mark in O-right.

Let \(l,h\) be the early low/high at \(k\) and let \(E=u+8m+4\). In O-left a regular low is safe to switch if its high exceeds \(E\). Restrict the low to at most \(l-1\). All its row indices exceed \(k\). Any dangerous row has high at most \(E\). If \(E-h<m-2-k\) the row cannot cross the unit: every ordinary high before it grows by at least one, and the unit is at index \(m\). In this case its low remains at least \(l-2(E-h)\). Otherwise the general bound is \(l-2(E-h)-2\). It suffices respectively to use the closed low limits \(l-2(E-h)-1\) and \(l-2(E-h)-3\), always retaining the other limits in the original proof. The same pre-unit observation when \(l-(u+2m)<m-2-k\) drops the upper-slope additive error of two for the exceptional high forced by E-low in O-right. On that part of the early stream \(q\le a\), so \(h_{i'}-h_i\le2(l_i-l_{i'})\).

Let \(A\) be the resulting maximum admissible early low in the O-left branch. For the late switch choose the donor's upper mark \(B\) above the upper bound \(h_G^+\) on the late anchor high. A dangerous later row has low \(\ge A+1\), hence high at most \(h_G^++2(l_G^+-(A+1))\), by the exact late upper slope on the expanded frame. Therefore \(B\ge h_G^++2(l_G^+-A)-1\) suffices. All old modular and mark-range restrictions are retained.

In the O-right main interval the opening mark occupies exactly \(4m+2\). The largest regular early low is the first, equal to \(4m-1+2f\), where \(f=P(1)\). Admit candidate lower marks at least \(4m+2f\), then delete the unique one equal to \(4m+2\) if present. An interval of at least \(d+1\) candidates supplies \(d\) donors. An interval of length \(d\) also suffices when that exceptional index is outside. The secondary wider interval uses the sharper occupancy count below.

### Terminal comparison and the wider donor interval

**Terminal comparison.** Let \(A\) be the largest O-left low mark that can force a safe early high. At the last O'Keefe row its low tip is at most \(U+2\), and the high at most \(R+d-2\), since that row is retained and its gap is two. On the expanded regular late stream a low drop is at most twice its associated high gain. Consequently any G row with low \(\ge A+1\) has high \(\le R+d-2-(A-U-1)/2\). An upper donor mark \(B\) strictly above this last bound therefore forces any hit to switch to a low at most \(A\). This alternative operates in addition to the late reference anchor. Both retain \(B<R\) and the fixed-mark lower bound.

**Counting unobstructed integer labels.** In O-right's wider secondary donor interval \([a_0,a_1]\) of \(M\) consecutive integer low marks, require \(a_0>l_k\). Any early low in this interval comes from \(1\le i<k\), and equals \(4m+1+f-2i+P(i)\), where \(f=P(1)\). Hence its index is between
\[
i_{\min}=\max(1,\lceil(4m+1+2f-a_1)/2\rceil),\qquad
i_{\max}=\min(k-1,4m+1+f-a_0).
\]
If there are \(h\) such hits, the first and last differ by at least \(2(h-1)-V\), where \(V=\min(P(k)-f,\max(0,i_{\max}-i_{\min}))\). Thus \(h\le\lfloor(M+1+V)/2\rfloor\). The first regular early low is \(4m-1+2f\), and the sequence strictly decreases. Only the first \(M'=\max(0,\min(a_1,4m-1+2f)-a_0+1)\) integer marks can be early hits. Replacing \(M\) by \(M'\) in \(2(h-1)\le M'-1+V\) bounds the number of hits by \(\min(\max(0,i_{\max}-i_{\min}+1),\lfloor(M'+1+V)/2\rfloor)\). Add one exclusion if the old opening mark \(4m+2\) is in the interval. A sufficient test is that the interval length minus these exclusions is at least \(d\).

### Which directions to try

For a single deletion, in the case where the new O macro is old R, keep physical L equal to old L and try the old H-left/O alternatives. If the new O macro is old L, use an old RR repeat in either window, when present, for the O-right E-high placement. At this stage no regular single-deletion O-left placement with exchanged letters is needed. The window table records the masks lacking one of these two possibilities, with their reciprocal K-switch types, excess, and the original special two-deletion flag. It also records any type failing a non-exchanged reading. If a type never fails that reading, a realized unresolved half of the type must have old L at its new O macro. Every arithmetic condition not involving the gap between the two windows depends only on \(2m-3k\); for \(m\ge39\) both windows are disjoint, and their ordering as used in each deletion formula is fixed.

The three finite scans at \(m=39,40,41\) respectively cover 720,896, 2,670,592 and 1,400,832 extended live half-records. They leave 0, 5 and 8 unresolved half states, and 0, 4 and 33 ordered compatible pairs. Every remaining pair is one of the following.

1. Both excesses vanish and one half meets the existing two-deletion conditions. This is the original two-deletion repair.
2. One half has excess zero and meets those same conditions, while the other has excess one. The two-deletion front uses only the head, not the opposite count. Select the turned unit in O: it works for equal middle/macro letters (E-high) and was already the choice for each unequal pair requiring O. H uses either bonus in its LL repair, so it too may take the turned unit. The old opposite tail has one extra R. Thus the physical reduced count called *back* in the interval model increases by one if physical L is old R (O-right), and decreases by one otherwise (O-left/H-left). The new unbounded queries allow both this and zero excess.
3. Both halves have the same excess, two when \(m=1\bmod3\), or one when \(m=2\bmod3\). Neither head type ever fails the non-exchanged single-deletion test. A genuinely unresolved word therefore presents old L after the middle neighbor on each side. Its five middle letters are **LLRLL**. Delete at \(p=c-2\), the first move of the left LL. The shortened central/macro letters are both old L, so use O with physical R equal to old L: its E-high is available. The graft joint is left; exactly one physical L separates the prefix counters \(P(p)\) and \(P(c+1)\). These prefixes are beyond the same unit bonus, so **\(H=u-1\)**. Although the deleted letter is outside the old two windows, it is still in an early regular O row with the same width formula. The old head-count and tail-count removal identities still hold because \(p\ge k\), the center and the retained repeated letter have the stated values, and the interval verification includes the new index \(p\) explicitly.

All seven unbounded integer implications return UNSAT from \(m=39\). The single-deletion O-left query in the original windows is used only in the non-exchanged reading. The separate central query allows both paired-excess classes from item 3. The original coupled count restrictions and the special two-deletion conditions are from the reviewed front proof; the new C# test compares the full set of compatible residuals with the three cases above.

The three representatives preserve the comparisons used for the two windows when \(m\) rises by three and \(k\) rises by two. In particular, their windows remain disjoint and the earlier necessary front inequalities hold, including \(2m-2\lfloor(2m-4)/3\rfloor-5>12\) and \(k+6<m-2\).

## Non-isolated center

Use the original minority orientation and its early O-failure witness. As in the [original proof](REPEATED.md), \(a\) is the old central run length strictly left of the middle, and \(d-1\) its length to the right. Orient with \(a\ge d-1\). Put \(s=\min(d,\max(0,a-2))\) and \(r=d-s\le3\). Use the \(s\) terminal donors and choose \(r\) interior donors. For \(m\ge54\), use the interval \([m+3,\lfloor3m/2\rfloor]\) and the periodic counts below. After excluding collisions of upper donor marks with already chosen early highs there are at least
\[
D=\lfloor m/2\rfloor-2-\lfloor(m-2)/3\rfloor
\]
indices, by the original inequality \(3i+z\le2m+1\).

**The donor conflicts are paths.** A donor's lower mark strictly decreases with its index \(z\). If it forces a formerly selected early low to high, its row index strictly increases with \(z\), because the early lows decrease. The new high therefore strictly increases. The donor upper marks strictly decrease in \(z\). Thus the partial map \(z\mapsto z'\) where the new high equals donor \(z'\)'s upper mark is injective and strictly order reversing. Remove its possible fixed point, of which there is at most one. The remaining simple undirected graph has maximum degree two. A cycle with three or more distinct vertices would have to be a directed cycle, since every vertex has in- and out-degree at most one. On a finite cycle the order-reversing map permutes that cycle by reversing its order, and its square is the identity. This rules out any such cycle. A directed two-cycle is just an edge in the simple graph. Every component is therefore a path, whose larger alternating class contains at least half its vertices. Five eligible donors suffice for any three, and three suffice for any two.

**Three donors can use K-high.** If \(r=3\), necessarily \(a\ge2\) and \(d=a+1\). Thus both halves have the same central-run length, and either reading satisfies the original minority orientation. Try the O construction in each reading. If both fail, and an original selected H-early high in the first reading equals K-high, the original calculation gives \(B=T-A\le12\), where \(A\) counts old L before the center and \(T\) is the full count. The reversed \(A'\) equals \(B-1\le11\), because the middle letter itself is L. But another K-high collision would require
\[
A'=2m-2h+P(h)+b_H-5\ge 2m-2\lfloor(2m-4)/3\rfloor-5>11
\]
at these orders. Hence one reading can use K-high. Exclude the possible fixed point of the donor map and at most one donor forcing an early high equal to K-high. This leaves \(D-2\) candidates.

Retain the existing majority construction and minority O-failure witness \(p\). Let \(P(i)\) now count old L moves before \(i\), \(A=P(2m)\), and \(T\) be the old total. In particular
\[
T-P(p)\le p+b_O,\qquad 2p+A-P(p)\le2m+b_O-1 .
\]
In the fallback with \(a,d,s,r\) as above, for \(30\le m\le53\), take interior donors with indices
\[
m+3\le z\le Z=\min(\lfloor8m/5\rfloor,2m-s-1).
\]
This is below all terminal donors. The original gap, fixed-label and monotonicity arguments still hold for every such \(z\). Only the upper rail of a newly switched early high needs a wider range proof.

If a donor lower mark forces a switch at \(i\), the earlier equality gives \(u-L_i=2z-2i-3\) and \(i\le z-2\). Let \(S=A-P(i)\). The exact H endpoint gives \(S=2m+i-2z+3+(1-\epsilon)b_H\ge2m+i-2z+3\), where \(\epsilon\) records whether the early unit has been crossed. For \(i\ge p\) the two O-failure bounds imply \(T-P(i)\le m+1-S/2\). The old lower bound on the final right minus the switched high is therefore at least
\[
4m-2-(T-P(i))-2i\ \ge\ 4m-\tfrac32-z-\tfrac32 i
\ \ge\ 4m+\tfrac32-\tfrac52 z>0 .
\]
For \(i<p\) the old argument \(T\le2m,\ i\le m-2\) suffices.

A regular earlier high originally chosen and equal to an upper donor mark has \(3i+z\le2m+1\). Thus it precedes the unit. Its equality also gives \(z=2m-2i-(A-P(i))+b_H-1\), where \(A-P(i)\ge a\) since \(i\) lies before the central run. At most
\[
F=\max(0,\min(\lfloor(m-2)/3\rfloor,\lfloor(m-a-3)/2\rfloor))
\]
original high indices can exclude donors. When K-high itself hits an original high at index \(h\), an original high blocking a donor comes from \(i<h\). The distance of the two highs is exactly \(z-4\). As both precede the unit, \(z-4\le2(h-i)\). Thus we can also use \(F\le\max(0,\lfloor(2m-4)/3\rfloor-\lfloor m/2\rfloor)\).

For the K-low case, suppose K-high equals an originally selected regular high at index \(h\). Put \(t=2m-4-3h\ge0\). The O-failure witness gives \(T\le h+P(h)+11\) and \(A=2m-2h+P(h)+b_H-5\). The number \(B=T-A\) of old L letters after the left half is therefore at most \(12-t\). The late gap index \(q\) satisfies \(q\le12-t-s\), so its switched high is at least \(u+10m-34+3t+3s\).

The low at the colliding early row \(h\) is \(u+4m-6-3h=u+2m-2+t\). Any selected early high after \(h\) had low at least \(u+2m-2\). The drop is at most \(t\), and the rise of the high is at most twice that drop plus two, including the width-two unit. Earlier highs are no larger than the high of \(h\). Thus all originally selected highs are at most \(u+8m+3+2t\), strictly below the switched late high for \(2m>37\). The older fixed and graft-upper bounds also clear this switch throughout the verified range.

The possible q form a short list even if some adjustable donor indices follow the colliding late row j=2m−q. At a retained row let h'≤r be the number of adjustable omissions encountered in reaching it. Terminal omissions lie after it. In the late stream starting at K, shortening by h' removes h' raw moves from the reference prefix; filling the missing width adds between zero and h' right units. If N(j) denotes the fixed raw prefix length for j before these adjustments, its weighted right count is between P_R(N(j)−r) and P_R(N(j)−r)+r, where P_R counts ordinary right moves in the shortened stream. This inclusion follows because extending an ordinary prefix by one changes its count by zero or one. N(j) grows by one with j. Therefore q−P_R(N(2m−q)−r) strictly increases with q, and membership in [0,r] permits at most r+1 distinct integer q values across all donor sets. As before only values within reach of a donor-induced early high must be discarded.

In the K-high case at least \(Z-m-2-F-2\) donors remain. In the K-low case at least
\[
Z-m-2-F-1-\min(r+1,\#\{0\le q\le12-s:10m+2-3q\le8m+4+Z\})
\]
remain. For all 1,452 nonzero-donor choices \(30\le m\le53\), \(1\le a<m\), \(1\le d\le\min(a+1,m-a)\), the applicable bound reaches \(2r-1\). At \(m\ge30\) the reverse lower bound \(2m-2\lfloor(2m-4)/3\rfloor-5>11\) suffices for the earlier two-direction argument. The case \(r=0\) uses only the terminal donors and the same fixed-mark separation. For \(m\ge54\), the six base orders \(54,\ldots,59\) have \(D-2\ge5\) for K-high and \(D-1\) minus the number of susceptible \(q\)'s at least three for K-low over \([m+3,\lfloor3m/2\rfloor]\). Increasing \(m\) by six raises \(D\) by one and can only lower that number. Every donor set supplied by these counts fits the earlier graph realization.

## Replay

Run `python -I -B -O check.py proof`. The final proof uses seven unbounded integer implications, the three window inventories, and the finite and periodic donor counts. The replay also runs the previously published cutoff proof for comparison. See [dependencies and common checks](README.md).

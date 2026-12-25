# Direct labeling of opposite-center cut paths from 3,999 triangles

Let \(n=4s-1\), \(s\ge1000\). Every triangular cactus whose cut vertices induce a path and whose two middle endpoint moves differ has a hooked Skolem labeling. Together with the [equal-center theorem](EQUAL-17.md), this covers every cut path of these orders. The argument uses a single redistribution of triangles from the direct O’Keefe pairing. The [adaptive argument](ADAPTIVE.md) first lowers its sufficient cutoff to 539 triangles. The [two-pivot bridge](bridge/PIVOTS.md) then lowers it to 151 triangles. It requires no general theorem on adding fans at many vertices.

## The four pieces

Put \(c=2s-1\). Normalize the endpoint word \(w\) of length \(2c\) so \(w_{c-1}w_c=RL\). The [previous reduction](FOUR-PIECES.md) and the [extreme half-count cases](EXTREME.md) leave only words satisfying the following conditions. The left-letter total \(T\) satisfies \(|T-c|\le2\). For some \(p,p'\in[s-4,s-1]\), split the word at \(p,c,2c-p'\). The four pieces, taken together, have at most 14 letters different from their respective designated letters L, R, L, R. This statement makes no assumption about the individual run lengths. Write \(a\) for the number of L's in the first half, so \(s-18\le a\le s+13\).

Choose one L run of length at least two in the first piece, and one R run of length at least 62 in the second. The first piece has length at least \(s-4\) and at most 14 R's. The second has length at least \(s\) and at most 14 L's, so its R's lie in at most 15 groups and some group has length at least \((s-14)/15\). We can choose groups entirely within the pieces. Delete one L from the chosen L run. A number \(r\) of R's will be deleted from the chosen R run. Use the first letters of each selected group. If the removed L is the first move, the retained part of the group guarantees that the original first letter is unchanged. Both runs retain a move, so each still has a joint at which its deleted triangles can be restored.

## Choosing the central private label

For each integer \(q=32,\dots,48\) let \(c+d\) be the index of the \((q+1)\)st L counted from \(c\), inclusive. It is in the third piece, and \(q\le d\le q+14\). Set \(r=d-1\), so \(31\le r\le61\). In the shortened word the central move at \(c\) is now L, and its preceding prefix contains exactly \(a-1+q\) L's. The original initial letter is unchanged. Put \(f=[w_0=L]\) and let \(Q(i)\) be the shortened L count strictly before \(i\). In the direct O’Keefe table its central left endpoint is

\[
 u=Q(c)+f=a-1+q+f,\qquad s+13\le u\le s+61.
\]

The opening row has width \(12s-2\), followed by the ordinary early rows \(1\le i\le2s-2\) of width \(12s-3-i\) and gap \(4s-2-2i\). Their high private candidates are \(8s-1+f+i+Q(i)\). The central rows H and F have widths \(10s-2,8s-2\), with respective gaps \(4s-2,2s-1\). We will choose their high private labels \(H_*=u+6s\) and \(F_*=u+8s-1\). [Direct O’Keefe row inventory](LAYOUTS.md)

Choose \(q\) so that \(F_*\) is no ordinary early high. A collision would require \(i+Q(i)=a-1+q\). For \(i\ge p-1\) the left side is at least \(2(p-1)-14\): after deleting the L, the first \(p-1\) letters still have at most 14 R's. This exceeds every target \(a-1+q\le s+60\). For \(i<p-1\), the prefix comes before the R deletion and hence is independent of \(q\). The walk \(i+Q(i)\) increases by one on R and two on L. Hitting all 17 consecutive target integers would require 16 R steps between the first and last hits. There are at most 14. Fix any successful \(q\).

## The graft labels

Withhold the terminal unit of width \(5s\) and \(r\) consecutive regular late rows. Number regular late rows by \(j=1,\ldots,2s-3\). They have width \(8s-2-j\) and gap \(4s-1-2j-2[j\ge s]\). The donated rows are at distances \(t=250,\ldots,250+r-1\) from the last regular row, so \(j=2s-3-t\). Their widths and gaps are \(6s+1+t,3+2t\). All these indices exceed \(s\) and the final regular row is retained.

Let \(V\) be the right rail on the chosen outer L run and \(A\) the left rail on the chosen R run. The terminal triangle is translated and reflected to

\[
 (V,V-5s,V-5s+1).
\]

Place each other donor at \(A\) with new vertices \(A+6s-2-t,A+6s+1+t\). Their difference is \(3+2t\) and the larger displacement from \(A\) is \(6s+1+t\), as required.

We have \(12s-17\le V\le12s-2\) because at most 14 original R steps precede that outer run, plus at most one extra right unit on the first step. The number of L steps between the R joint and the early center is \(q\) plus at most 14 L's in the second piece. Thus \(32\le u-A\le62\). Relative to \(H_*=u+6s\) the new labels occupy the following separated integer ranges.

| New labels | Position relative to \(H_*\) |
|---|---:|
| Two terminal labels | from 14 to 78 below |
| Lower regular-donor labels | from 284 to 374 below |
| Upper regular-donor labels | from 189 to 279 above |

Each regular group has distinct labels because \(t\) varies strictly. The largest final left endpoint \(U\) is \(T-1+f+2s-1+\varepsilon\), where \(0\le\varepsilon\le r\) is the extra left displacement on crossing the omitted regular rows. The final right endpoint is \(R=U+6s+1\). Hence \(U\le4s+61\) and \(R\ge10s-4+f\). All graft labels lie strictly between these rails.

## Choosing the remaining tips

Use \(8s-1\) on the opening row, \(H_*,F_*\) on the central rows, and the ordinary early low whenever it is at most \(u+2s-1\). The early lows decrease strictly. The last is at least \(u+1\) because its gap is two and only one unit step remains before the center. Thus all selected early lows lie in the left-rail gap between \(u\) and \(u+2s\). A forced high at \(i\) requires \(2i+Q(c)-Q(i)\le2s-2\). In particular \(i\le s-1\), before any of the \(q\) new late-prefix L's have entered the first half; their first index is \(c-d\ge2s-63\). Thus

\[
8s-1<8s-1+f+i+Q(i)\le10s-3+f-q<R.
\]

These highs increase strictly and avoid \(F_*\) by choice of \(q\). The opening, central labels and early lows belong to disjoint ranges. In particular \(8s-1<F_*<R\) and \(H_*<8s-1\).

Use the ordinary low on every retained late row unless it equals a terminal or lower donor label; then switch that row to its high. The late lows decrease strictly, even over the omitted rows, because the gap decrease is at least twice the width decrease there. Their first is at most \(H_*-2\) and their last is \(U+3\). Hence these are the only necessary switches. For \(j\le375\) there is no omission, \(j<s\), and the moves determining the late left coordinate are still in the third original piece, since \(d+j\le62+375<s\). If \(Y_j\) is the number of L's in those \(j\) moves, then \(j-14\le Y_j\le j\). The low deficit and high excess are

\[
 D=H_*-\mathrm{low}=1+2j-Y_j,\qquad \mathrm{high}-H_*=j+Y_j-1.
\]

By \(j=375\) the deficit is at least 376, so every possible collision was included. For terminal hits \(14\le D\le78\), the switched high is strictly above \(H_*\) and at most \(H_*+2D-3\le H_*+153\). Strictness follows already from \(2j+1\ge D\ge14\). For hits on a lower regular donor, \(284\le D\le374\), and the switched excess is at least \(2D-45\ge523\) and at most \(2D-3\le745\). Thus neither type meets the upper donor range \([189,279]\). All switched highs are below \(8s-1\). They increase strictly with \(j\), so they also avoid each other. The labels therefore realize all original differences and the exact prescribed runs. As usual, reflect about \(12s-2\) when the initial move is L so the unused extreme-adjacent label is \(3n\).

Run `python -I -B -O direct.py` for literal full graph checks against the required Skolem slot multiset, edge differences, distinct vertex labels, and consecutive joint intersections, including both types of late switch. The argument above supplies coverage for every word satisfying the four-piece reduction.

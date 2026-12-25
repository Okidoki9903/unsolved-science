# All non-isolated centers at hooked orders \(4m+2\)

For \(m\ge100\), every cut-path triangular cactus on \(4m+2\) triangles whose central endpoint move agrees with at least one neighbor has an almost-graceful Skolem labeling. This permits arbitrary runs and vertex degrees. Use the row tables in [O'Keefe's construction](../density/OKEEFE-TWO.md) and the [three-pair exchange in Hilton's table](../density/DENSITY-ONE-TWO.md). The new step below replaces a chosen central run's triangles when the original O'Keefe layout is obstructed. The isolated-center case is separate.

Index moves from zero, write \(c=2m\), and name the center L in the original word \(w\). Let \(a\) and \(d-1\) be the numbers of other L moves in that run before and after \(c\), respectively. A reversal lets us assume \(a\ge d-1\). The run has at least two letters, so \(a\ge1\). The word prescribes the actual incidences: each equal run of \(r\) moves gives a joint shared by \(r+1\) triangles. A complement swaps left and right roles without changing those incidences.

## O'Keefe's right macro

In this section choose physical letters so the large move is R. For the original table use it at \(c+1\). Let \(e=L_F\), \(U\) the final left endpoint and \(J=e+8m+3\) the first G right endpoint. Choose A-low \(4m+2\), F-low \(e+4m+1\) and the G-high stream. If E-to-F is R then its high is \(J+1\). Put each regular early tip at its low if it is above \(U\); otherwise choose its high. These early low and high streams are strictly ordered. For early index \(i\), the low is \(L_i+4m+1-2i\); the high is \(L_i+8m+5+i\) before the unit and one less relative to \(L_i\) after the unit. The largest early low is at most \(4m+1\), and every early high is below the early right rails. G-highs strictly increase and stay below the final right endpoint, since each G gap exceeds the total remaining width loss. They lie above all left endpoints. The skipped label from the first width-two move protects the hook, and the ordinary gap-one row uses its own skipped point.

If the old center letter is the global majority, choose a reading in which \(w_c=w_{c+1}\) and use the complement. The physical L count is at most \(2m\) and \(U\) is at most \(2m+2\). A required early high could hit the G right range or E-high only at \(i\le m-1\), since it would require \(e-L_i\ge i+1\) before the unit or \(e-L_i\ge i\) after it. Before the unit the low selection would then require at least \(4m+1-2i\) physical left displacement from that row to the end. The available count is at most \(2m+1\), a contradiction. All fixed labels are disjoint in this case except that F-low equals A-low if \(e=1\). Use F-high \(e+6m+3\). At most one G-high can equal it. At such a hit, with the one-based G index \(j\) and accumulated left count \(Q_j\), one has \(j+Q_j=2m+1\). Replace that G tip by its low \(e+6m+3-3j\). It is strictly above the final left endpoint by the remaining width loss argument, and \(j\ge m+1\) makes it below A-low and the G-highs. If it meets a selected early low, switch that early row to high. Here \(e=1\) makes \(e-L_i\ge i+1\) impossible at every early regular index, so that switch is safe.

Now let the old center L be the minority. If \(d\ge2\), use the complement in the same reading and the original O'Keefe table. Its center E-to-F and macro are both R. The old word has at least one L after \(c\), so \(e\ge2\). The old run has at least two L's, which gives \(U\le4m+1\), and the fixed labels all separate. If \(d=1\), turn E, replacing its width \(10m+5\) by \(8m+4\), and put it after F. In the complemented word the macros at \(c-1,c,c+1\) are R,R,L. The first of these shrinks the right endpoint by two into F. The label \(R_F+1\) that it skips is exactly the outside private of the turned E interval. Now \(J=e+8m+4\), and this E private lies strictly above all regular early highs. The other separations hold as above. If \(e=1\) in this turned construction, the old word has all its L's before or at \(c\). Use F-high. The G-highs are \(e+4m+2+2j\), so none equals F-high. This case is handled directly.

If the prescribed O'Keefe layout still fails, there is an early regular row \(p\le m-1\) where the low is at most \(U\) and the high is at most \(J+1\) in the first layout or \(J\) in the turned layout. Let \(P(i)\) count old L's before \(i\), \(T=P(4m+1)\), \(A=P(c)\), and \(b_O\) be the extra left unit at the O'Keefe unit in the complemented word. Both layouts give
\[
T-P(p)\le p+b_O,\qquad 2p-P(p)\le2m-A+b_O-1 .
\]
The second inequality forces \(p\) before the central run, since inside that run there is no physical left displacement from \(p\) to F. The first therefore gives \(a+d\le m\). These are necessary inequalities for the fallback, with no assumption on the surrounding run lengths.

## Changing the center and grafting the deleted rows

Delete the \(d\) old L's at and after \(c\), retain the \(a\) preceding copies, and complement the shortened word. Its Hilton large move at \(c\) is now L. Use the exchanged Hilton table. Write \(u=L_F\), \(f=[w_0=R]\) and \(b_H=[w_{m-2}=R]\) for the two early bonuses, so
\[
u=2m-A+2f+b_H .
\]
The low cutoff for a regular early tip is \(u+2m-3\). B and F use highs \(u+6m+4,u+6m+5\), since the preceding retained R move fixes their left coordinate, and the late lows decrease from at most \(u+6m+1\). A uses its first skipped label and the unit uses its own skipped point. The earliest regular high is at least \(8m+7+2f\) and exceeds F, since \(A\ge a\). K uses \(u+8m+1\) unless an early high equals it.

Withhold \(d\) late rows. Put their replacement triangles at \(u\), the shared joint of the retained R run. Late row \(z\) has width \(8m+5-z\) and gap \(4m+2-2z\). Use \((u,u+4m+2-2z,u+8m+5-z)\), which preserves all three of its differences.

Take \(s=\min(d,\max(0,a-2))\) rows from the very end. Their low offsets are even and at most \(2s+2\); these miss the odd early low offsets in the retained central run and the early low offsets at least \(2a-1\) before that run. For the latter bound a displacement across the unit can add at most one above the index difference. Their highs lie between the fixed B/F band and the earliest regular high. There remain \(r=d-s\le3\) adjustable donors.

Choose the other donor indices from \(m+3\le z\le\lfloor3m/2\rfloor\). If \(r>0\) and \(s>0\), then \(2s+3\le a+d\le m\), which makes the two donor intervals disjoint. When \(s=0\) there are no terminal donors. Each new low lies within the open left macro gap. If it meets a regular early low, switch just that row to high. The index of a switched row is at most \(z-2\), by the equality \(u-L_i=2z-2i-3\). That new high is below the last right endpoint. Indeed the last right is at least \(8m+3+4m+1-T+2f+b_H+s\). Its difference from the early high is at least
\[
4m+1-(T-P(i))-2i-3.
\]
For \(i\ge p\), use \(T-P(i)\le p+b_O\le m\) and \(i\le\lfloor3m/2\rfloor-2\). For \(i<p\), use \(T\le2m\) and \(i\le m-2\). This also clears every originally selected early high, whose index is at most \(m\). Early highs are strictly increasing, so changing a low cannot duplicate an existing early high.

A donor's upper mark can equal an original selected early high only if \(3i+z\le2m+1\), by adding its high equality to the early selection inequality. At most \(\lfloor(m-2)/3\rfloor\) early indices can occur. Its own switched high coincides with its upper mark for at most one donor index, since this requires \(u-L_i=4i+5-2[i>m-2]\), with opposite monotonicity of the two sides. Exclude also the unique possible donor whose switched early high equals K's high. Remaining donor conflicts have maximum degree two: each donor gives at most one switched early high, and each such high or donor upper mark is individually injective in its donor. Greedy independent selection thus suffices for \(r\le3\), since there are at least \(\lfloor m/2\rfloor-2-\lfloor(m-2)/3\rfloor-2\ge 9\) donor indices left for \(m\ge100\).

## The exceptional K switch

If K-high hits an originally selected early high at \(h\), it gives
\[
 A=2m-2h+P(h)+b_H-5,\qquad 3h\le2m-4 .
\]
Here \(h\) is before the unit; a row past the unit cannot meet the analogous bound. The old O'Keefe inequalities then imply \(p\le h+5\) by monotonicity of \(2i-P(i)\), and \(T\le h+P(h)+11\). Consequently \(B=T-A\le12\). Use K-low \(u+4m+1\), above all left endpoints. A late low hit at index \(j\) is unique. Its weighted right displacement since K is \(k=2m-j\). Since all the old L's on this side other than the deleted \(d\) are among those \(B\) letters, and the \(r\) interior omissions create at most \(r\) extra right units, \(k\le B-d+r=B-s\le12\). Switch that late row to high, which is \(u+10m+2-3k\). It is above every original or switched early high (at most \(u+8m+6+\lfloor3m/2\rfloor\)) and above all graft highs for \(m\ge100\). It stays below the last right rail because its own gap exceeds the remaining total width loss. The late low stream stays strict across skipped rows. Hence all labels are distinct.

Insert all donors in the retained central run and reflect when the initial move skips 1 instead of \(12m+6\). This completes the almost-graceful labeling for the asserted class. The [literal constructions](repeated.py) implement both O’Keefe cases and the Hilton donor choices. The [independent controls](repeated_controls.py) verify the F/A case and the resulting early and late switches.

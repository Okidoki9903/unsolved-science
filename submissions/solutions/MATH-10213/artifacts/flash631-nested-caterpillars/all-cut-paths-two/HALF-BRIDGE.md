# Finite hooked cut-path census by halves

This method covers the next small hooked orders without enumerating every full move word. It first checks a sufficient geometric rule for each half. If both readings fail that rule, it performs the full pairing-table matching on the remaining word. Literal grafts label the graphs that still remain.

At \(m=8\), there are \(2{,}147{,}516{,}416\) cut-path shapes on \(4m+2=34\) triangles. Only \(8{,}425{,}993\) shapes reach the full matching. The 11,079 matching residuals all have literal labelings. The native matching took 20.541 seconds and the literal checks 17.920 seconds on one CPU.

## Word domain and the half invariants

Write \(c=2m\); the move word has length \(2c+1\). Normalizing its central move to L chooses one of each pair of words related by exchange of the two letters. Then write the result as
\[
h_1\ \mathrm L\ \operatorname{reverse}(h_2),
\]
where each \(h_i\) has length \(c\). Reversing the move word exchanges the two halves. Thus the complete quotient has \((2^{2c}+2^c)/2\) shapes. An isolated center means both halves end R and a non-isolated center means at least one ends L.

For a fixed reading, the ordinary width drops determine each early left coordinate from the head prefix \(P(i)\), the count of its physical L moves before index \(i\). The two head-dependent opening and unit bonuses enter this coordinate explicitly. The unaltered late stream moves one endpoint by one at each step. Its final left or right rail therefore depends on the global physical L count, but the interior shape of the late movement does not enter the sufficient test. The other half supplies just a count and its last bit.

## Direct admission rules

The native [half catalogue](HalfBridge.cs) uses the actual row formulas for shifted widths and gaps, with the same unit turns as the [original constructions](ISOLATED.md). The tests below are sufficient. A shape bypasses the remaining census only when one of these rules produces a labeling.

### O'Keefe frames

In all three O'Keefe cases, put \(f=[w_0=\mathrm L]\), \(j=m-\mathrm{turn}\), \(b=[w_j=\mathrm L]\), and \(\eta_i=[i>j]\), in the physical orientation of the table. A regular early row has
\[
L_i=P(i)+f+\eta_i b,\qquad
g_i=4m+1-2i,\qquad W_i=12m+6-i-\eta_i .
\]
The unit reserves the skipped label of its width-two move. If the physical total is \(T\), the final left rail is \(U=T+f+b\). The guard requires \(U<4m+2\) for the usual opening low.

- For the isolated case, the physical middle is RLR. The macro is R, one index after the center, and \(u=P(c)+f+b+1\) is F's left endpoint. The fixed E and F lows are \(u+2m\) and \(u+4m+1\). Choose an early low when it exceeds \(U\) and differs from E-low, or use its high strictly above \(u+8m+3\), the first G right rail. At \(u=1\), choose A-high \(8m+5\) and require all chosen early highs strictly above it. The isolated exception \(u=2m+2\) is left to the H rule or matching.
- For a non-isolated reading whose opposite half ends L in the normalized word, use the complemented physical letters. E-to-F and the macro are both R. Now \(u=P(c)+f+b\), E-high is \(u+8m+4\), and the early lows need clear only \(U\). Any early high must strictly exceed E-high. At \(u=1\), the original F-high repair works in this unit form. The G high equal to F-high, if present, has \(j'+Q_{j'}=2m+1\). Its alternate low is above \(U\), and below the A and F marks since \(j'\ge m+1\). Any early low equal to that alternate may use its high, which is at least \(8m+6\) and hence above E-high. The marked G row is unique since the late highs strictly increase.
- For a non-isolated reading with its own half ending L and the opposite half ending R in the normalized word, complement and turn E. The physical three moves around the splice are RRL. Replace the row of width \(10m+5\) with its width \(8m+4\) turn and put it immediately after F. Its private point is \(R_F+1\), skipped by the preceding right width-two step into F. The first G right rail is \(u+8m+4\). The rule requires any early high above this rail. All early highs are below the skipped point, by their strict increase and the last regular row's gap three. The \(u=1\) case in this turned layout is passed on to the other reading or the matching.

For both non-isolated readings the macro is physically right, and the early bonuses are the only left bonuses. In every O case the G highs are strictly increasing and above all left endpoints. A late gap exceeds the remaining width loss, putting each G high strictly below the final right rail. Every selected early low exceeds \(U\) and avoids the fixed central marks. The largest regular early low is \(4m+1\), below A-low. At \(u=0\) the early left coordinates vanish, so the largest early low is smaller still and does not meet F-low \(4m+1\). The late highs start above F-low, or use the unique F-high repair just described. All early highs are in their asserted free bands and strictly ordered. The first gap skipped by the opening move keeps the required hole unused, after reflection when necessary.

### Exchanged Hilton frame for an isolated center

Here the physical macro at \(c\) is L and the two half endings are R. Use \(f=2[w_0=\mathrm L]\), \(j=m-2-\mathrm{turn}\), \(b=[w_j=\mathrm L]\), \(u=P(c)+f+b\) and the early coordinates \(L_i=P(i)+f+[i>j]b\). The gap and width on a regular early row are \(4m-1-2i\) and \(12m+5-i-[i>j]\). The final right rail is \(8m+3+T+f+b\) and K-high is \(u+8m+1\).

Use an early low up to the cutoff \(u+2m-3\). It is above the largest early left coordinate \(u\) because its gap exceeds the remaining displacement to that coordinate. It is below the first late left coordinate \(u+2m-2\). Otherwise use its high, subject to the two tests that it lies below the final right rail and differs from K-high. The two central highs B and F are \(u+6m+4,u+6m+5\) and the smallest regular high is at least \(8m+7+f\), checked to be above both. The regular late lows are below those central highs, strictly decrease, and still exceed the final left rail because their gaps exceed the remaining width loss. The fixed opening and unit labels use their separate skipped opening and unit positions. This gives the entire graph in that reading.

## Joining the surviving halves

Cache the rejected isolated heads by their own count and the global count. Cache the non-isolated rejected heads by those counts and both last bits. The reverse reading sees the exchanged counts and endings. A pair needs the full check exactly when both heads occur in the corresponding rejected lists. For distinct count and bit groups, take the Cartesian product once. For identical groups, take the upper triangle including the diagonal. These rules enumerate all residual reversal classes once. The native matching reuses the unmodified adjacency and matching logic of [SmallWide.cs](SmallWide.cs) with the new entry point. It tests the same genuine Skolem pairing and turned-row inventory in both directions.

At \(m=5,6,7\), the unmatched sets agree word for word, after canonicalizing by reversal and exchange, with the older full enumeration. The archived matching failures at those sizes number 1, 151 and 985. Each subsequent admitted construction is independently scored as a whole graph. This verifies every vertex label, hook hole, edge difference, and the cut-path run signature. The JSON repair receipt retains a digest of all the literal witnesses in order.

## Replay

Run `python -I -B -O check.py finite` from this directory to reconstruct the residuals and verify every witness. [Recorded counts](finite-counts.json)

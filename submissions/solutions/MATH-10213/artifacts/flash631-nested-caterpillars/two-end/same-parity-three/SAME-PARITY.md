# Any number of fans on alternating joints at order \(4s-1\)

Let a pure triangular snake have any number of extra triangles attached at joints of the same parity along its path. The selected joints can include either end joint or both. Each extra triangle has two new vertices and meets the snake at its stated joint. If the final cactus has \(n=4s-1\) triangular blocks, it admits an almost-graceful hooked Skolem labeling. In particular this covers two arbitrarily prescribed loads when the two joints have the same parity. The result also allows more than two loads.

Name the two moves of the cut path so that L is the only letter allowed to repeat. The length \(N=n-1=4s-2\) word then has no RR. The surplus \(k\) of triangles above the underlying snake is the number of adjacent LL pairs. It suffices to handle every such word, including those starting or finishing with a long L run. Use the [shifted O'Keefe pairing and its row inventory](../../density/DENSITY-ONE-THREE.md), derived there from [O'Keefe's original hooked pairings](https://doi.org/10.7146/math.scand.a-10624).

## The construction for \(s\ge8,\ k\ge6\)

At least one of the middle two letters is L. Read from a direction that places such a letter at the macro move \(c=2s-1\), with indices starting at zero, then interchange the two letters. The resulting physical word \(w\) has no LL and \(w_c=\mathrm R\). Let \(b_i=[w_i=\mathrm L]\), \(P_i=\sum_{j<i}b_j\), and let \(L_i,R_i\) be the row endpoints. Use the ordinary outgoing unit row in the shifted table. Its three extra units of left motion before or at the macro are at the opening, the unit row and the move into B. In particular
\[
 u=L_c=P_c+b_0+b_s+b_{c-1},\qquad
 U=L_{n-1}=P_N+b_0+b_s+b_{c-1}.
\]
Whenever both reading directions are eligible, prefer one having \(u\ne2\).

Write \(K_0=2s-1+2b_0\). Collapsing the \(k\) RR repeats in the physical word gives an alternating word of length \(N-k\) with the same number of L's. Thus \(2P_N\le N-k+1\), and \(U-K_0\le(1-k)/2+2<0\). The first late right endpoint is \(u+8s-2\), the last early right endpoint is \(u+10s-4\), and the macro skips all right marks strictly between them. The final right endpoint is \(U+6s\).

Use A's low \(4s-1\). At K use its low \(K_0\), except for the single case below. Use the mark skipped by the unit row's outgoing move. The central B and F tips are ordinarily their lows \(u+4s-3,u+4s-2\). When \(u=1\), use F's high \(u+4s\). When \(u=2\), use B's high \(u+6s-1\). In the latter case, if \(b_{c-1}=1\), use K's high \(10s-3\).

Start every late row at its high mark. If a late high hits B's chosen high, move that late row to its low. Finally choose each regular early row's low whenever it exceeds \(U\) and avoids the foregoing private marks. Otherwise choose its high.

### Why the late switch is safe

For \(1\le j\le2s-2\) let \(t\) count physical L's in the first \(j\) moves after the macro. Late row \(j\) has left mark \(u+t\), width \(8s-2-j\), and short gap \(4s-2-2j\). Its high is \(u+t+4s+j\); these marks increase strictly, beginning above \(u+4s\) and ending two below the final right endpoint. B's high when \(u=2\) is strictly below this last endpoint, since \(u+6s-1<U+6s\). A collision with B is unique and satisfies \(j+t=2s-1\). The new low is then \(u+3t\). There are just \(t-1\) moves remaining, so \(U\le u+2t-1<u+3t\). Also \(2t\le j+1\) because there is no LL. Hence \(3t\le2s\) and the new low is at most \(2s+2\). This separates it from A, B, F, all late highs and both endpoint rails.

Only the low K could coincide with this new low. If \(b_{c-1}=0\), the other direction is eligible too. Our direction choice means that both values of \(u\) equal two. The prefix in each direction contains at most two physical L's, and the middle two letters are R. Thus the whole word has at most four L's. The new low is at most \(2+3\cdot4=14<K_0\) for \(s\ge8\).

If \(b_{c-1}=1\), this single L and its bonus already account for all of \(u=2\). Every earlier move is R. Thus \(b_0=0\), every regular early \(L_i=0\), and K's high equals \(10s-3\). It lies strictly in the skipped right interval \((8s,10s-2)\). Every regular early high is at most \(10s-5\), so this K choice is safe.

### Why the early choices are safe

The regular early rows have \(2\le i\le2s-2,\ i\ne s\) and the two tips
\[
 L_i+4s-1-2i,\qquad L_i+8s-2+i-[i>s].
\]
The lows decrease strictly, the highs increase strictly, and the two streams are disjoint. This includes the step across the omitted unit row, where the left displacement is at most three as the short gap decreases by four. Every regular early low is at most \(4s-2\) (the row at \(i=2\) has \(L_2\le3\)). It is also at most \(u+4s-5\). Thus no early low can meet A, B, F, the late highs or the exceptional high K. The only additional exclusions above \(U\) are the low K or the switched late low. The left unit mark is at most \(u\); the right unit mark is above the last early right endpoint. Every early row sent high consequently has low at most \(2s+2\), so \(i\ge s-1\).

For \(d=u-L_i\), no LL gives \(d\le\lceil(2s-1-i)/2\rceil+[i<s]+1\), with the last two terms bounding the unit and pre-B bonuses. At \(i=s-1\), \(i-d\ge s-3-\lceil s/2\rceil\ge1\) for \(s\ge8\). At \(i\ge s+1\), \(i-d\ge s-\lceil(s-2)/2\rceil>1\). The high then lies strictly above \(u+8s-2\). It is strictly below \(u+10s-4\) since their difference is \(d+2s-2-i+[i>s]>0\). It misses the exceptional high K by the preceding paragraph.

The fixed low marks also separate directly. At \(u=0\) the central lows are \(4s-3,4s-2\); at \(u=1\) the chosen central tips are \(4s-2,4s+1\); at \(u=2\) they are \(6s+1,4s\). For \(u\ge3\) both central lows exceed A, and they precede the first late high. All those central lows lie above \(U\), since \(U<K_0\le2s+1\), and below \(U+6s\). The opening skips 1 or \(3n\). The other skipped unit mark is distinct from it. Reflect about \(3n+1\) after an initial L. The resulting graph has the required run sequence, distinct private vertices, and edge differences \(1,\ldots,3n-1,3n+1\).

## Completing every order

For \(s\ge13\) with \(k\le5\), \(3k<4s-34\), so the existing [linear bound for arbitrary joint additions](../../density/LINEAR-AND-DEGREE.md) applies. For \(s\le7\), the [finite checker](finite.py) includes every word with no RR. For \(8\le s\le12\) it includes every such word with at most five repeats. It counts oriented words without quotienting by reversal. For each base pairing it validates its slots and short gaps, then tries strictly nested interval schedules as in the [small degree-six construction](../../density/degree-six/README.md).

For a fixed schedule, give each row an edge between its two legal private labels, or a loop at its only legal label. A row with no label rejects that schedule. A connected component can give each edge a different endpoint exactly when its edge count is at most its vertex count. Necessity follows by counting. A tree assigns each edge to its child; a component with one cycle assigns its cycle edges around the cycle and treats the attached trees the same way. This includes loops and parallel edges. [Finite.cs](Finite.cs) detects a second cycle as the graph is assembled. The resulting label choices realize the given incidence and preserve the paired edge differences.

As an independent count, suppose there are \(h\) positive L runs and endpoint indicators \(e_1,e_2\) for a starting or ending R. The number of isolated R's is \(r=h-1+e_1+e_2\). The L surplus is \(x=N-r-h\). When admissible, there are \(\binom{x+h-1}{h-1}\) words; the checker sums these values separately.

| Orders \(n\) | Words checked in order | Unmatched |
|---|---|---|
| 3, 7, 11, 15, 19, 23, 27 | 3, 21, 144, 987, 6,765, 46,368, 317,811 | 0 |
| 31, 35, 39, 43, 47 | 15,452, 28,119, 48,033, 77,946, 121,234 | 0 |

Run `python -I -B -O finite.py` and `python -I -B -O single_parity.py` from this directory. The finite replay uses the .NET Framework compiler on Windows or Mono on Linux. [The base pairings](base-pairings.json) record the width and gap integers of the [earlier small inventory](../../density/degree-six/README.md) and, at orders 43 and 47, the two shifted O’Keefe variants, shifted Bang, direct O’Keefe and Hilton tables. The replay checks their complete slot and gap inventories before testing a word. The [literal constructor](single_parity.py) checks full graph labels, edge spectra and run lists on 2,561 targeted and seeded cases, including both choices of K and the late-row switch.

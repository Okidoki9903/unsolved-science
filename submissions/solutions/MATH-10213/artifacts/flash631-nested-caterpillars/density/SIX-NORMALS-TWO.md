# More than 23,999 of every 24,000 cut-path shapes in the limit at order \(4m+2\)

Let \(F_n\) be the fraction of unlabelled \(n\)-triangle cacti whose cut vertices induce a path and which admit the prescribed Rosa labeling. There is no upper bound on the number of cut vertices or their degrees. Then
\[
 \liminf_{m\to\infty} F_{4m+2}>\frac{23999}{24000}.
\]
The constant comes from two extra restrictions on the failed Hilton layout and two versions of the unit row in each pairing. A [later three-pair exchange](DENSITY-ONE-TWO.md) shows that this fraction tends to one. The [earlier proof](COMBINED-TWO.md) gives \(161/162\) using fewer necessary conditions.

## Five constraints on the six interval counts

Use the normalized fair word from the earlier proof, with center R. Outside an event of exponentially small probability, failure requires both neighbors L. This isolated center has probability \(1/4\). Divide the two halves into thirds, giving six consecutive intervals of length \(2m/3+O(1)\). Write \(Y_j\) for the excess of L letters over half the free interval length, initially **without** scaling. Fixing the adjacent central letters affects formulas by at most a constant. Put \(S=\sum Y_j\).

O'Keefe's forward and reverse failures give \(Y_2+Y_3\le o_P(\sqrt m)\) and \(Y_4+Y_5\le o_P(\sqrt m)\). Hilton's need for its high A gives \(S\ge-O(1)\). These are the three conditions already used in the [four crossing proof](COMBINED-TWO.md). There are two further conditions. At the offending Hilton row \(i\), its high tip equals A precisely when \(i+L_i=2m\). Its low tip must also be unavailable, requiring \(L_i+4m+1-2i\le U\), where \(U\) is the final left endpoint. By the equality, that low tip is \(6m+1-3i\). [Hilton row choices](HILTON-WORDS.md)

The crossing index \(i\) lies within \(O_P(\sqrt m)\) of \(4m/3\). On this scale the difference between the centered L count at \(i\) and at \(\lfloor4m/3\rfloor\) is \(o_P(\sqrt m)\). One justification is to use a fixed window of radius \(m^{3/5}\): binomial concentration excludes a crossing outside the window with probability tending to zero, and the maximal centered fluctuation within it is \(o_P(\sqrt m)\). The two width bonuses affect a physical endpoint by at most two. Hence
\[
 3i/2=2m-(Y_1+Y_2)+o_P(\sqrt m),\qquad U=2m+S+O(1).
\]
Substituting into the unavailable-low inequality gives \(S\ge2(Y_1+Y_2)-o_P(\sqrt m)\). Reversal gives \(S\ge2(Y_5+Y_6)-o_P(\sqrt m)\).

After division by \(\sqrt{m/6}\), the six counts converge to independent standard normals, denoted below by the same \(Y_j\). The limiting intersection therefore satisfies the five half-space inequalities
\[
 Y_2+Y_3\le0,\quad Y_4+Y_5\le0,\quad
 S\ge0,\quad S\ge2(Y_1+Y_2),\quad S\ge2(Y_5+Y_6).
\]
Their boundaries have zero limiting probability.

## Counting the required integer hits

Try each table in each direction, with both possible positions of the unit row's width-two move. Shortening the unit interval by one moves this extra unit from its outgoing move to its incoming move. Its private label occupies the newly skipped position. The regular gap decreases by four over the two neighboring rows in either version. Consequently the original separations, with their margins of order \(m\) on typical words, still apply. [Hilton's private choices](HILTON-WORDS.md) · [O'Keefe's private choices](OKEEFE-TWO.md) · [Literal offset controls](offset_control.py)

In the shortened layout, an incoming left move skips the label \(L-1\) and an incoming right move skips \(R+1\). Use that label as C's tip. If the original width is \(w\), the three edge lengths are still \(1,w-1,w\). After the outgoing move every subsequent interval is translated by the left indicator on the incoming move minus the left indicator on the outgoing move. In Hilton, C is row \(m-1\), so the additional left unit after C uses bit \(m-1\) or \(m-2\). The initial extra unit still uses bit 0. In O'Keefe, C is row \(m\), and the extra left unit uses bit \(m\) or \(m-1\) in the complementary alphabet. Thus an inward-to-outward walk of length \(k\) from the center has \(T_k=k+\#L-1+w(b)\) in the Hilton alphabet, where \(w(b)\) is the left indicator for the selected bit \(b\). The two bits lie inside the counted suffix at every relevant B row. The relative positions of E, F and G are unchanged, as they all translate together. This also preserves the exact small separations at the large jump.

The four crossing windows, two on each half, are the disjoint windows from the earlier proof. On one half, Hilton's two integer levels agree if the letters at \(m-2,m-1\) agree, and otherwise differ by one. O'Keefe's levels agree if the letters at \(m-1,m\) agree, and otherwise differ by one. The two indicators of change are independent fair bits: specifying them and the middle letter determines all three letters. The other half gives two more independent change indicators. The six letters used here lie outside all four crossing windows for large \(m\).

Expose the exterior letters and the four window totals as in the earlier proof. When computing the five normal constraints from the exterior, omit the six letters just mentioned as well. Omitting them costs only a bounded error. Removing the windows costs \(o_P(\sqrt m)\) in the centered sums, by the same window concentration. Thus the limiting normal constraints are independent of the four change indicators. Conditional on typical exterior data and totals, reach a distance \(\lceil\log m\rceil+O(1)\) below the smaller required level in each window. The next \(\lceil\log m\rceil+O(1)\) increments couple to independent fair steps of size one or two with error \(o(1)\), uniformly on these data. The chance of hitting one level tends to \(2/3\). Hitting both adjacent levels also requires an immediate step of size one after visiting the smaller level, reducing the probability to \(1/3+o(1)\). The four conditional window probabilities multiply. Averaging over their independent change bits gives \(((2/3+1/3)/2)^4=1/16\). This bounds only the necessary hits and does not assert that each hit destroys every possible labeling.

## Computing the normal probability

Adding the two final low-tip inequalities yields \(Y_3+Y_4\ge0\). With the two O'Keefe signs this forces the ordering
\[
 d=-Y_2\ \ge\ c=Y_3\ \ge\ b=-Y_4\ \ge\ a=Y_5 .
\]
These are four independent standard normals, so that order has probability \(1/24\). Conditional on the order their joint distribution is that of four sorted standard normal draws. The remaining independent \(N(0,2)\) variables \(A=Y_1+Y_6,\ B=Y_1-Y_6\) have to obey
\[
 A\ge(d-c)+(b-a),\qquad |B-(d+a)|\le c-b.
\]
Let \(f(a,b,c,d)\) be the conditional probability of these two inequalities. With \(\Phi\) the standard normal distribution function,
\[
 f=\Phi\!\left(-\frac{d-c+b-a}{\sqrt2}\right)
 \left[\Phi\!\left(\frac{d+a+c-b}{\sqrt2}\right)
       -\Phi\!\left(\frac{d+a-c+b}{\sqrt2}\right)\right].
\]
Combining the center, four integer crossings and ordering bounds gives
\[
 \limsup_{m\to\infty}(1-F_{4m+2})\le\frac{\mathbb E[f]}{4\cdot16\cdot24}
 =\frac{\mathbb E[f]}{1536}.
\]
The adjustment from words to unlabelled graph shapes is exponentially small. Even \(f\le1/2\) gives the purely algebraic bound \(1-1/3072\) for the lower limit.

The [one-thread rational calculation](six_normals.py) encloses \(\mathbb E[f]\) between 0.0407468 and 0.0630169 (rounded outwards). It partitions \([-4,4]\) into 128 equal bins and lists each ordered quadruple of bins once. Within a cell, bound the normal tail at the smallest and largest possible sum of end gaps. The second probability increases with the middle gap \(c-b\) and decreases with \(|d+a|\); use the endpoint bounds on those quantities. Multiply the interval estimates by the cell masses and the number of distinct permutations of its bins. The tails add at most \(4\Pr(|Z|>4)/2\), since \(f\le1/2\). CDF bounds use the alternating exponential integral series and rational enclosures for its constants, and every sum and the final comparison use integers. The upper result divided by 1536 is below \(1/24000\). This is a limiting guarantee for the entire cut-path class. A particular finite graph still needs its own labeling.

Run `python -I -B six_normals.py` for the exact rational enclosure and `python -I -B offset_control.py` for the independent literal translation and target checks.

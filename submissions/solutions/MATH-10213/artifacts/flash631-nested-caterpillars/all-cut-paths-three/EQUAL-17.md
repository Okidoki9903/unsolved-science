# A 17-parameter threshold for every word with equal middle letters

Every cut path of order \(4s-1,\ s\ge17\), whose middle moves agree admits the required hooked labeling. The [imbalance theorem](IMBALANCE.md) covers either letter total outside the interval \(2s-7,\ldots,2s+5\). Here we handle all thirteen remaining totals.

Name both middle letters L in a word of length \(2c,\ c=2s-1\). Take the smaller-half reading first, so the L counts \(a,b\) in its halves satisfy \(a\le T/2\le s+2\), with \(T=a+b\). We use the two [complementary frames and their row inventories](LAYOUTS.md). View Bang in the given names and view O’Keefe in the complementary names, so its macro is R. In any reading we need below, \(a\le s+4\) and \(b\ge T-(s+4)\ge s-11\ge6\). In complementary O’Keefe the central left coordinate is at least \(c-a>2\). Whenever its low K is available, the [unrestricted early-row comparison](IMBALANCE.md) gives the labeling.

Write \(f=[w_0=L],\ g=[w_s=L],\ e=[w_{c+1}=R],\ z=[w_{2c-1}=R]\) in the Bang frame. The central left coordinate is \(v=a+2f+g\). The final right endpoint is \(R=8s-2+T+2f-(1-g)-e-2z\). Both B's original high \(B=8s-1+3f\) and the terminal tip \(R-2s+3\) exceed the central and late marks, which are at most \(v+6s+1\). For the terminal mark the difference is exactly \(b-1-e-2z>0\). For B the difference is \(2s-2-a+f-g>0\). Also \(R>B\). When complementary O's low K is unavailable, the terminal mark is at most \(B+1\). As in the linked proof equality with B implies the final left step and allows B's low \(4s-4+3f\) in the final hole. It exceeds the early low threshold \(v+2s-5\). This leaves only the possibility of a selected regular high reaching the final right rail. The fixed private labels, increasing and decreasing tip streams, and skipped unit retain their pairwise separation.

If a reading fails, there must therefore be an early index \(p\le s-1\) such that
\[
 T-P(p)\le p+1+(1-g)+e+2z\le p+5 .
\]
Indeed, selection high implies \(2p+a-P(p)\le2s+1\). This excludes \(p>s\), and \(s\) is the unit. On a pre-unit row the regular high is \(P(p)+2f+8s-1+p\); compare it with \(R\). In particular \(b\le p+5\le s+4\). If the first reading fails, this proves that the required half bounds apply also in reverse. If either reading succeeds we are done.

Suppose both fail. In each direction we have \(P(s)\ge T-s-4\), and its inside piece of length \(s-1\) thus has at most \(2s+8-T\le15\) L's. Since \(s-1\ge16\), the central L run on either side is contained in that inside piece. Write \(\alpha,d\) for the two portions of the run, oriented so \(\alpha\ge d\ge1\). In our reading \(b+\alpha\le T-P(p)\le s+4\); in reverse \(a+d\le s+4\). Hence
\[
 2d\le\alpha+d\le2s+8-T\le15 .
\]
The donor count satisfies \(d\le7\) regardless of graph size.

Delete the last \(d\) letters of the run and omit the last \(d\) late rows in shifted O’Keefe. Keep the L names from Bang, making the new macro R. Its central left endpoint is \(u=a+f+g+1\) and the final left endpoint is \(U=T-d+f+g+1<4s-1\). The failure in this reading gives \(P(p)\ge T-s-4\ge s-11\ge6\) with \(p\) before the run. Thus \(u\ge d+3\). The right endpoints at the macro are \(H=u+10s-4,\ J=u+8s-2\).

When \(U<K_0=2s-1+2f\), use this low K and the unrestricted early-row comparison. Otherwise use \(K_1=10s-3+2f\). The latter case gives \(T\ge2s+d-2-g+f\), so \(P(p)\ge s+d-6-g+f\). Now \(J<K_1\) follows from \(a\le s+4\), and \(H-2d>K_1\) follows from \(u\ge P(p)+d+f+g+1\) and \(s>6\). All late highs are at most \(U+6s-2<K_1\).

For high K, use every early low above \(U\). The first \(s\) letters have at most \(2s+4-T\) R's. At a regular \(i<s\), the low is therefore at least \(T+2s-5-i+f>U\); the index \(s\) itself is the unit. For \(i>s\) a low at most \(U\) requires
\[
 2i\ge P(i)+4s-2-T+d\ \ge\ 3s-6+d .
\]
Here \(P(i)\ge P(p)\ge T-s-4\). The high minus \(K_1\) equals \(P(i)+g-f+i-2s\ge i-s+d-6>0\), since \(s\ge17,\ d\ge1\). This high lies strictly below \(H\) by the width shrinkage before the macro, and strictly above \(J\). Thus the original rails, fixed marks and selected ordinary tips are mutually disjoint.

In either case reattach the \(d\) terminal rows at \(H\), giving new labels \(H-W,H-g_j\) for width \(W\) and row gap \(g_j\). Their lower marks range from \(u+4s-3-d\) through \(u+4s-4\), between the opening mark and the central marks. Their higher marks have even deficits \(2,4,\ldots,2d\) from \(H\), inside the macro gap since \(d\le7\); they are above \(K_1\) whenever used. The last \(d\) early high candidates are in the post-unit stream since \(d\le7,\ s\ge17\). The right endpoint is \(H\) there, and their deficits are the odd numbers \(3,5,\ldots,2d+1\); all previous regular highs are smaller. This admits all graft marks. Reattachment restores the exact old cut path and the omitted edge differences.

# Individual hooked cut paths with growing maximum degree

Let \(n=4s-1\). If the longest run of a cut-path word has length \(D\) and \(s\ge 12(D+1)+1\), the triangular cactus has an almost-graceful Skolem labeling. Equivalently, writing \(\Delta\) for the maximum vertex degree, it suffices that \(6\Delta+1\le s\). This bound allows the degree to grow in proportion to graph order and applies to each individual graph. For degree eight the sufficient threshold is \(s\ge49\). The construction and proof below concern the specified inequality.

Put \(r=D+1,\ c=2s-1,\ N=4s-2\). Every interval of length \(h\) has at least \(\lfloor h/r\rfloor\) moves of each kind. We use the same [complementary shifted O’Keefe and Bang pairings](../DENSITY-ONE-THREE.md), with the original form of their unit rows. Write \(P(i)\) for the normalized L count before \(i\). In Bang normalize the macro move at index \(c\) to L and put \(a=P(c),\,b=P(N)-P(c),\,T=a+b\). Uppercase \(U\) denotes the final left endpoint of an O’Keefe frame in its own orientation.

## The two base frames

In O’Keefe, normalize the same macro to R. Its low-K tip is \(K_0=2s-1+2[w_0=L]\). When \(U<K_0\), put the normal early tips at their lows if above \(U\) and different from \(K_0\); take the high otherwise. Write \(u=L_c\) in this frame. The fixed central low tips exceed A because \(u\ge\lfloor c/r\rfloor>3\). A regular early low at most \(K_0\) requires \(i\ge s-1\). On the suffix up to \(c\), the left displacement satisfies
\[
u-L_i\le c-i-\lfloor(c-i)/r\rfloor+2 .
\]
For \(i\ge s-1\), \(i-(u-L_i)\ge\lfloor s/r\rfloor-3>1\). The bound follows first at \(i=s-1\); its right side \(2i-c+\lfloor(c-i)/r\rfloor-2\) increases with \(i\). Thus every forced high exceeds the first late right endpoint \(u+8s-2\). Its gap exceeds the shrinkage to the macro, so it lies below the early right rail. The original ordered streams and the skipped unit label provide the other separations.

If O’Keefe does not use low K, then \(T\le2s+1\) in the complementary Bang reading. In this case the explicit [terminal comparison](../DENSITY-ONE-THREE.md) puts the terminal Bang private at most one above the first B high. Equality with B permits B's low in the gap one below the terminal left endpoint. To verify the remaining fixed-label comparisons, let \(v=L_c\) in Bang. Its central privates are at most \(v+6s+1\), with \(v\le c-\lfloor c/r\rfloor+3\), so they and all late lows are below the first B high. The final right endpoint \(R\) is at least \(8s+T-6\). Thus the terminal private \(R-2s+3\) exceeds \(v+6s+1\) since \(b\ge\lfloor c/r\rfloor>7\) and \(v\le a+3\). Also \(R\) exceeds the first B high since \(T\ge\lfloor N/r\rfloor\). Any remaining obstruction requires a regular early high reaching \(R\).

A row selected high satisfies \(2i+a-P(i)\le2s+1,\ i\le s-1\). If it reaches \(R\), its literal label \(L_i+8s-1+i-[i>s]\) gives \(T-P(i)\le i+8\). In particular,
\[
b\le i+8-(a-P(i))\le s+7-\lfloor s/r\rfloor\le s-5 .
\]
This is a necessary condition for failure of a complete direction, after trying both pairings.

If the central moves differ, the Bang letter names interchange in the reversed reading. For low K to fail in both directions we must therefore have \(T\ge N-(2s+1)=2s-3\). Its final right endpoint is at least \(10s-9\), while every selected early high is at most \(8s+2+2(s-1)-\lfloor(s-1)/r\rfloor<10s-9\). So one of the two original pairings succeeds.

## Moving the last rows back to the central joint

Suppose both central moves are L in the Bang naming and neither direction worked. Applying the bound to both halves gives \(a,b\le s-5\). Write \(\alpha,d\) for the number of L moves in the central run before and from \(c\). Orient so \(\alpha\ge d\). Delete the last \(d\) letters of that run, leaving the first \(\alpha\) copies. The shortened word now has an R macro at \(c\) and uses shifted O’Keefe in the original letter names. The central joint retained by the preceding L has label \(H=u+10s-4\), where \(u=a+[w_0=L]+[w_s=L]+1\). The compressed word has \(T-d\) L moves. Omit the last \(d\) late rows, so there are no additional interior width drops. It follows that \(U\le T-d+3<2s-1\). Use K low. All early rows and moves through \(c\) agree with the original word, so the suffix inequality above still places forced highs in the right gap. Truncating the increasing late high stream retains its ordering. Its last retained high is below its own right endpoint, and its first high is above both central private marks.

For each of the last \(d\) rows, add a triangle at \(H\) with the other labels \(H-W_j,H-g_j\), where \(W_j=8s-2-j\), \(g_j=4s-2-2j\), and \(2s-1-d\le j\le2s-2\). Its edge differences are exactly the three differences of the omitted row. Its lower label is in the consecutive interval
\[
[u+4s-3-d,\ u+4s-4].
\]
The prefix before the central L run has at least \(\lfloor(c-\alpha)/r\rfloor\) L's, hence \(u\ge \alpha+\lfloor(c-\alpha)/r\rfloor+1\ge d+3\). Every lower graft label is therefore above A and every ordinary early low, and below both fixed central privates and all late highs. It is above every left endpoint since \(U<2s-1\); all right endpoints are at least \(u+6s\).

The higher graft labels are \(H-2,H-4,\ldots,H-2d\). They are strictly in the macro's right gap, above \(u+8s-2\), because \(d\le D\) and \(s> D+1\). All of the last \(\alpha\) regular early rows are after the unit, since \(\alpha\le D<s-2\). Their right endpoint equals \(H\). For a regular early row at distance \(1\le h\le\alpha\) before \(c\), the high candidate is \(H-(2h+1)\). The exceptional B row at distance one uses its low. Thus no such high candidate has even deficit from \(H\). Every earlier regular high is strictly smaller than \(H-(2\alpha+1)\). This excludes the last possible collision. All low graft labels are distinct, all high graft labels are distinct, and the two bands are disjoint. Reinsert the triangles at \(H\). The central run and the original joint path are then restored, and the reflection after an initial L provides the prescribed missing hook.

The [literal replay](tail.py) rebuilds the full labeling, including the donated triangles and the prescribed joint sequence.

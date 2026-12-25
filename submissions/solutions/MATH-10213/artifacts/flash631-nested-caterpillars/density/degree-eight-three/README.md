# All degree-eight cut paths at orders \(4s-1\) through \(s=49\)

Each triangular cactus in this class has an almost-graceful hooked Skolem labeling. The degree bound is inclusive. In a move word, a run of length \(h\) gives a joint of degree \(2(h+1)\). We therefore cover all words of length \(4s-2\) with no four consecutive equal letters, at both endpoints as well as in the interior. For the complementary unbounded result see the [large-order construction](../quarter-counts/QUARTERS.md).

## Original layouts

Use zero-based indexing, \(c=2s-1\), \(M=2c\). Write \(P_j\) for the number of L moves before \(j\), and \(b_j=P_{j+1}-P_j\). The regular left and right coordinates of each row give candidates \(L+g,R-g\), where \(g\) is its short gap. We use both unit placements. Put \(f=b_0\), and let \(\gamma\) be \(b_s\) or \(b_{s-1}\) according to that placement. [Original tables](../DENSITY-ONE-THREE.md) · [Unrestricted sufficient tests for shifted Bang and O’Keefe](../../two-end/OTHER-RANGES.md)

For the shifted O’Keefe table put its macro at an R. The last early left endpoint is \(u=P_c+f+\gamma+b_{c-1}\), and the final left endpoint is \(U=P_M+f+\gamma+b_{c-1}\). The opening private is \(4s-1\). Use \(K_0=2s-1+2f\) if above \(U\); otherwise use the high \(K=10s-3+2f\) only if it lies in the open macro gap \((u+8s-2,u+10s-4)\). The two central privates are \(u+4s-3,u+4s-2\), and all late privates are high. The sufficient rules require \(U<4s-1\) and \(u\notin\{1,2\}\). For each ordinary early row \(2\le i\le2s-2,\ i\ne s\), put \(\ell=P_i+f+[i>s]\gamma\). Its candidates are
\[
 \ell+4s-1-2i,\qquad \ell+8s-2+i-[i>s].
\]
If the low is at most \(U\) or equals the selected K, require its high to exceed \(u+8s-2\) and differ from K. The high is strictly below the early right rail. The increasing high stream and decreasing low stream are disjoint. The unit's private is its skipped endpoint.

For Bang, normalize the macro to L and use the [published construction in this packet](../../two-end/OTHER-RANGES.md). With \(v=P_c+2f+\gamma\), the fixed central values are \(v+6s-b_{c-1},v+6s+1,v+6s-5,v+6s-6+2b_{c+1}\). The final right endpoint is
\[
 R=8s+P_M-2(1-f)-(1-\gamma)-(1-b_{c+1})-2(1-b_{M-1}).
\]
The terminal high is \(C=R-(2s-3)\); the first regular high is preceded by the exceptional \(B=8s-1+3f\). If \(B=C\) and the last move is L, switch B to its low \(4s-4+3f\) inside the terminal skipped interval. Otherwise require \(B<R\). Require all six fixed marks to be distinct. For \(2\le i\le2s-3,\ i\ne s\), the regular early low is \(P_i+2f+[i>s]\gamma+4s-3-2i\). If it exceeds \(v+2s-5\), require the corresponding high \(P_i+2f+[i>s]\gamma+8s-1+i-[i>s]\) to be below \(R\) and distinct from the fixed marks. These are exactly the sufficient comparisons for arbitrary words; no interval-balance estimate is used.

Through \(s=14\) we also try the [second O’Keefe table](../degree-six/README.md#second-okeefe-table). Normalize the move \(h=2s\) to L. Write \(v=P_h+2f+\gamma\), \(K=v+8s-4\), \(B=8s-3+3f\), and \(R=v+10s-5-(M-h-1-P_M+P_{h+1})-(1-b_{h+1})\). Instead of inferring fixed-mark inequalities from a degree-six bound, explicitly require \(v+6s-2<B<K<R\). The four central and opening rows and the late lows have the order proved for that table: all central/late privates except K are at most \(v+6s-2\); the increasing early highs exceed B. For each ordinary early row set \(\ell=P_i+2f+[i>s]\gamma\). Whenever \(\ell+4s-1-2i>v+2s-4\), require \(\ell+8s-3+i-[i>s]<R\) and that it differ from K. All selected early lows lie in the open left macro gap; the ordinary late low stream stays above the final left rail. These deterministic comparisons give the same label placement.

## Equal middle letters and one terminal donor

Normalize the middle two letters to LL. Their run has length two or three, so one reading has \(b_{c+1}=0\). Delete the L at \(c\), retain the original letters elsewhere, and omit the final shifted O’Keefe late row \(j=2s-2\). The new macro is R. Its retained earlier move is L and fixes the right endpoint \(H=u+10s-4\), where \(u=P_c+f+\gamma+1\). The compressed final left endpoint is \(U=P_M+f+\gamma\). Attach the omitted triangle at \(H\) with the other two marks \(G_0=u+4s-4,\ G_1=u+10s-6\). Indeed its width is \(6s\) and its short gap is 2; these are \(H-6s,H-2\). Inserting that triangle between the two rows sharing \(H\) restores the original joint.

Require \(u>3,\ U<4s-1\). The low graft mark is then strictly above the opening private and every regular early low, strictly below both central privates, and between the left and right endpoint rails. The high graft mark lies strictly inside the right macro gap. It exceeds every regular early high: the last regular row at \(i=2s-2\) has \(\ell=u-2\), because the incoming move to the central row was L of width two. Its high is \(u+10s-7\), and earlier highs are smaller. The retained late highs lie below the first late right endpoint, and exceed the central private band. The K selection and all remaining ordinary early comparisons are as in the original O’Keefe rule, now using \(U\) for the compressed frame. When a high K is needed, also require \(K\ne G_1\). This proves the sufficient terminal test in [checkpoints.py](checkpoints.py).

## Exact coverage

For \(15\le s\le49\), both readings and both unit placements are tested. The [checker](verify.py) uses integer prefix variables \(P_0=0\), \(0\le P_{i+1}-P_i\le1\), \(1\le P_{i+4}-P_i\le3\). These conditions describe exactly the degree-eight words. The input is normalized to \(b_c=1\). If the middle letters differ, the reversed reading is complemented; otherwise it is simply reversed and we may take the reading with \(b_{c+1}=0\). In each scenario the solver searches for a word failing all applicable sufficient tests. Both queries are UNSAT at every listed order. For \(8\le s\le14\) the additional table likewise gives UNSAT for equal centers except \(s=9\).

For opposite central moves at \(8\le s\le14\), split the word as \(A\overline{B^{\rm rev}}\). Both halves end in R. In one direction, for a fixed half \(A\), failure of all three original layouts in its two unit placements depends on the other half \(B\) only through its L count and its first, penultimate and antepenultimate bits. These supply respectively the total count, final move and the two bits beyond the central move required by the formulas above. In the reverse/complement direction the roles interchange. First the solver verifies that the count pair of every simultaneous failure belongs to [the finite list](count-bins.json) by asking for any failure outside it. Then [Bridge.cs](Bridge.cs) generates each eligible no-four half word with each retained count and each of the eight opposite bit patterns, tests the original formulas, and takes all pairs whose signatures agree in both directions. Removing a mirror copy preserves the graph. Equal centers at \(s=9\) use \(AB^{\rm rev}\) with both halves ending in L; all possible count pairs are included. Pairs with both half-ends already having two L's are discarded since their concatenation would contain four L's. The native test can retain extra invalid words, which only enlarges the set checked.

All of these remaining words are tested by actual candidate-label matching on the complete rows. For \(s\le7\), directly generate every word starting R with no four equal letters; complementing handles initial L. Each ordinary row pairing (width \(W\), short gap \(g\)) is checked against the complete gap inventory and hooked slot inventory. Optional turns \((W,g)\mapsto(W-g,-g)\) preserve its three differences. Sort by decreasing width, rejecting ties, and fix all row endpoints by the actual move word. A matching assigns each row one private mark avoiding the endpoints, the hook, and all other privates. This gives exactly the prescribed sequence of shared vertices, one short gap \(1,\ldots,n\) per triangle over the graph, and the full hooked edge inventory. An initial L uses the reflected integer labels. At \(s=10\) it suffices to add one further schedule, turning gaps 2 and 12 together in the shifted O’Keefe pairing.

| \(s\) | Literal matchings requested after the half-word tests, opposite | Equal |
|---:|---:|---:|
| 8 | 7,154 | UNSAT |
| 9 | 25,076 | 36,696 |
| 10 | 56,466 | UNSAT |
| 11 | 15,392 | UNSAT |
| 12 | 7,204 | UNSAT |
| 13 | 816 | UNSAT |
| 14 | 78 | UNSAT |

All requested matchings exist. At \(s=1,\ldots,7\) the corresponding full-word counts are 2, 24, 274, 3,136, 35,890, 410,744 and 4,700,770. They equal the number of compositions of \(4s-2\) into parts at most three, checked separately by a tribonacci recurrence. These counts distinguish initial-letter-normalized words from unlabelled shapes.

Run \(\texttt{python -I -B -O verify.py}\) in this directory. It uses the Python Z3 package, the .NET Framework C# compiler on Windows or Mono on Linux, and one solver thread. The [bundled integers](base-pairings.json) come from the [small hooked inventory](../degree-six/README.md) and the two shifted O’Keefe, shifted Bang, direct O’Keefe and Hilton formulas for the additional sizes. No remote data is required to replay the checks.

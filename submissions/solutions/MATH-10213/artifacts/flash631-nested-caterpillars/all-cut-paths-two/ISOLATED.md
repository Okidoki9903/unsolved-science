# Unrestricted isolated centers at hooked orders \(4m+2\)

Every sufficiently large triangular cactus on \(4m+2\) triangles whose cut vertices induce a path has an almost-graceful Skolem labeling. This note handles isolated central moves. The [companion construction](REPEATED.md) covers all other central runs for \(m\ge100\).

A cut-path graph is encoded by the lengths of equal runs in a word of \(4m+1\) endpoint moves. An equal run of \(r\) moves represents a joint in \(r+1\) triangles. Deleting \(d\) copies inside a run while retaining one, then inserting \(d\) triangles at that joint, preserves the cut path. Use the published [O'Keefe pairing](https://doi.org/10.7146/math.scand.a-10624), the [three-pair exchange from Hilton's table](../density/DENSITY-ONE-TWO.md) and, in one auxiliary case, [original Hilton](../density/HILTON-WORDS.md). Denote the exchanged table by H, O'Keefe by O, and original Hilton by H0.

## Keeping all labels within their rails

Normalize the isolated middle of the old word \(w\) to LRL, with center index \(c=2m\). For both O and H first read the complement \(v\). Thus O's macro at \(c+1\) is R and H's macro at \(c\) is L. Write \(P_i=\#L_v[0,i)\), \(T=\#L_v\), and \(C=P_c\). All arguments apply from each end. A unit bonus \(b\) is the additional left displacement from the small width-two step. The two placements of the unit put this step immediately before or after it, and the unit takes the skipped label.

In O put \(e=L_F=C+1+[v_0=L]+b_O\). The F-low is \(e+4m+1\), E-low is \(e+2m\), A-low is \(4m+2\), and the first G right endpoint is \(e+8m+3\). Choose an early low if it exceeds the final left endpoint and does not equal E-low. Otherwise take that row's high. Early lows strictly decrease and early highs strictly increase below the pre-macro right rails. G highs strictly increase above F and remain below every late right endpoint because each gap exceeds the total remaining width loss. The unit and the hook use their skipped labels. The final left endpoint is at most \(4m+1\) because \(v\) has at least two R's.

If \(e=1\), A-low would equal F-low. Use A-high \(8m+5\) instead. It lies one above the first G right endpoint. Here \(e-L_i\ge i+1\) is impossible for any regular early row, so all chosen early highs exceed A-high. If \(e=2m+2\), E-low would equal A-low. In this case the pre-center word \(v\) consists of \(2m-1\) L's followed by R. The exchanged H table works directly. Its cutoff forces at most its first regular row high, below the late right rail and distinct from K-high. This follows from \(2i+u-L_i=2m+i\) before the unit and \(2m+i-1\) after it, where \(u=L_F\) in H. For \(2\le e\le2m+1\) all O fixed marks separate.

An O failure from a regular low at or below the final left endpoint needs an index \(p\le m-1\). Its high fails the test of exceeding \(e+8m+3\). In old-word counts \(\bar P_i=i-P_i\), \(\bar T=4m+1-T\), the necessary inequalities are
\[
\bar T-\bar P_p\le p+b_O,\qquad p+P_p\le C+b_O-1. \tag{1}
\]
If that regular low was instead forced away by E-low, the test is a collision at \(h\) with
\[
2h+C-P_h+b_O=2m,\qquad 3h\le2m-1. \tag{2}
\]
An early row beyond the gap-one unit cannot be a failed high in either equation, since it would require more left displacement before F than the number of intervening moves.

For H put \(u=C+2[v_0=L]+b_H\). B and F use \(u+6m+4,u+6m+5\), K-high is \(u+8m+1\), and the late lows strictly decrease from \(u+6m\). Take an early low at most \(u+2m-3\) and take its high otherwise. The first late left endpoint is \(u+2m-2\). Selected early highs are distinct and above B and F, since \(C\le2m-1\) and the first early high is at least \(8m+7+2[v_0=L]\). A required early high lies at \(i\le m\), and its tests are
\[
\begin{split}
2i+C-P_i+(1-\epsilon)b_H&\le2m+1,\\
T-P_i+(1-\epsilon)b_H+\epsilon&\le i+3
\end{split} \tag{3}
\]
if it reaches the right rail. Here \(\epsilon=[i>m-2]\). The second line comes from \(R_{\rm last}=8m+3+T+2[v_0=L]+b_H\). K-high is below that rail. The other H obstruction is a K-high collision, before the unit, with
\[
h+P_h=C+b_H-5,\qquad 3h\le2m-4. \tag{4}
\]

If \(T\ge2m+1\), an H rail failure in (3) can only occur at \(i=m\), with \(P_m\ge m-1,\ C-P_m\le1,\ T\le2m+2\). An O rail failure (1) would then give \(\bar T\le m+1\), but \(\bar T\ge2m-1\). An O collision (2) is also impossible since its left side is at most \(m+h+2<2m\) for \(m\ge7\). Thus, after trying both H orientations, any unresolved case must have (4) in both. A simultaneous O rail failure (1) in the same direction as an H collision at \(h\) would give \(p\le h+5\) and \(\bar T\le h+\bar P_h+11\). Equation (4) gives \(2m-C=2m-2h+\bar P_h+b_H-5\), so the other half has at most \(3h-2m+16\le12\) old L's. The reverse H collision needs at least \(2m-2\lfloor(2m-4)/3\rfloor-5>12\) for large \(m\).

If \(T\le2m\), (1) is impossible. If O fails in both directions, (2) gives \(C=2m-2h+P_h-b_O\) and the analogous reverse count. An H rail failure at \(i\) gives \(i\le h+2\) from the first line of (3), since \(2i-P_i\) is strictly increasing. Its second line then gives \(T\le h+P_h+7\). Adding the two half counts and the center L yields \(4m-8\le3h+2h'\le5(2m-1)/3\), impossible for \(m\ge10\).

Consequently any remaining isolated word has only the original O and H critical collisions in both directions and unit forms. These comparisons require no regularity or run cap.

## Exact finite front tests

Put \(k=\lfloor(2m-1)/3\rfloor\), and write \(S_i=\#R_w[i,c)\) in each old half. Equations (2) and (4) become the critical walk tests in the [earlier front calculation](../density/degree-six-two/FRONT.md). Their sum localizes each hit to \(k-5,\ldots,k\), so \(S_k=k+O(1)\) in each half. The constant is independent of the word and \(m\).

The low choice \(u+4m+1\) for K is above the last left endpoint. At its one possible late low hit \(j\), the corresponding opposite-half index \(r=2m-1-j\) satisfies \(2r+S_r=2m-1\). The switched late high is \(u+4m+2+3j\). This lies below the last right endpoint because the row's gap exceeds its remaining width loss. The fixed central marks are separated from it since \(r=k+O(1)\) and this high is \(u+8m+O(1)\). Its difference from K-high is \(\delta=2m-2-3r\). As in the earlier front test, \(r\in[k-6,k]\), so \(\delta\in[-1,19]\). A half has the type \((\delta,D)\), where \(D\) records which relative selected H highs in this range occur in both unit forms. An unresolved pair of types must be reciprocally compatible: each \(\delta\) occurs in the other half's \(D\).

Use all binary words in the two local windows \([k-7,k+7)\) and \([m-5,m+3)\), with no run cap. The finite test fixes the counts in the crossing window from one known H hit and constructs all types and compatible pairs. It tries one deletion from each repeated pair in either window. For a deletion at \(p\), the compressed letter count between \(j\) and \(c\) is the opposite count in the old half minus the deleted letter's contribution for \(j\le p\), or the same opposite count starting at \(j+1\) for \(j>p\). Each unit bonus is taken at its shifted index. If both compressed forms were to fail, the same increasing-walk sum would localize the hits. When the O center and macro agree instead, E-high is available directly. This is why the one-deletion test only needs the two windows.

Increasing \(m\) by three translates \(k\) and every critical suffix count by two, and preserves the tests. For sufficiently large \(m\) the windows are disjoint and internal. The [finite replay](PortfolioAudit.cs) gives no compatible unresolved pair at \(m\equiv0,1\pmod3\). At \(m\equiv2\pmod3\) every paired-viable remaining half has \(\delta=-1,\ S_k=k\) and
\[
w[m-3:m+2]=\mathrm{RRRRR},\qquad
w_{k-1}=R\quad\text{or}\quad w_{k-2}w_{k-1}=LL.
\]
The [residual enumeration](PortfolioAudit.cs) checks these masks separately after fixing \(S_k=k\).

For this last case delete exactly two R's starting at \(m-3\). The shortened center and following move are \(w_{c+2},w_{c+3}\). Equal letters give O with E-high. If they are RL, O uses old R as the physical left direction. Its new suffix at \(k\) is \(k-1\), and the turned unit bonus is one. Its O walk at \(k\) is \(2m-1\), below the failure target \(2m\). If the two letters are LR, O and H use old L as physical left. Then the new suffix at \(k\) is \(k+2\) and the turned O bonus is zero. If \(w_{k-1}=R\), the O walk jumps over \(2m\) into its value \(2m+1\) at \(k\). Otherwise the two old L's at \(k-2,k-1\) make the H offset walk take values \(-1,1,3\) there and at \(k\), skipping zero. Both H bonuses are zero because they still read the old fixed R run. A usable front therefore exists after deleting one or two letters.

## Transport of the omitted triangles

The exact integer proof bounds all donor positions and checks both types of central move. [Integer transport](INTEGER-BRIDGE.md) · [Threshold 72](RESTRICTED-PORTFOLIO.md)

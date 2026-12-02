# Cut paths at ordinary orders \(4m\)

Every triangular cactus with \(4m\) triangular blocks whose cut vertices induce a path admits a graceful Skolem labeling for every positive integer \(m\). There is no restriction on the cut degrees. The choices below use either the reversed Skolem pairing (Table 12) or the Davies pairing. Earlier constructions used these pairings under a regularity condition or for bounded numbers of repeated moves. [Alkasasbeh, Dyer and Howell, 2024, Appendix A, Table 12](https://combinatorialpress.com/ars-articles/volume-159/graceful-labellings-of-variable-windmills-using-skolem-type-sequences/) · [Skolem, 1957, Theorem 2](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Davies, 1959](https://www.cambridge.org/core/journals/mathematical-gazette/article/abs/on-langfords-problem-ii/C8B96417FD2094A51224F3A5F36C3102) · [Literal row tables](support.py)

The triangles joining consecutive cut vertices are the path triangles. Each has a private third vertex, since three cut vertices in one triangle would make a cycle in the cut-vertex subgraph. All other triangles are bare at a single cut vertex. List the triangles from one end of the path to the other, putting each bare triangle between the neighboring path triangles at its joint. Write \(c=2m-1\). A word \(w\) of \(4m-1\) moves represents the cut-path shape. A run of \(r\) identical moves prescribes a joint shared by \(r+1\) triangles. Word reversal and complementation preserve the shape. If a repeated letter is removed, the lost triangle can be restored by adding a pendant at the joint shared by the retained copies.

## Rails and exceptional labels

In Table 12 the unit row is at \(m-1\), the middle row at \(c-1\), B at \(c\), and the large left move is from B into the first late row. The middle, B and first late widths are \(10m+1,10m,8m+1\). Put \(u=L_B\), use B's high private \(u+6m+1\), and choose late low privates. These strictly decrease and lie between the last left endpoint and \(u+6m+1\). The middle private is \(u+2m-2\) if move \(c-1\) is L, and \(u+8m+2\) if it is R. Use an early low at most \(u+2m-3\) in the first case and at most \(u+2m-2\) in the second. The early lows strictly decrease to a value above \(u\), so the selected lows lie in the open left macro gap. The unit takes the label skipped by its outgoing two-unit move, or use the alternative unit placement in which the two-unit decrease is incoming.

Let \(P(i)\) count L's before move \(i\) in this orientation. Let \(b\) be the extra left unit contributed by the unit row, \(P_{\mathrm{tot}}\) the total L count, and \(\theta=[w_{c-1}=L]\). A selected early high is necessarily in \(0\le i\le m-2\), because its selection requires
\[
2i+u-L_i\le 2m-2+\theta
\]
and \(i=m-1\) is the unit. Its value is \(8m+3+i+P(i)\). The final right endpoint is \(8m+P_{\mathrm{tot}}+b\), so a selected high reaches that rail only if \(P_{\mathrm{tot}}-P(i)+b\le i+3\). Early highs strictly increase. The only other possible obstructions are the middle high reaching this rail or equaling a selected high. The rail assertion uses the unit steps after the macro, which run through each right label from the final rail to the right endpoint before the late stream. Earlier high labels are below the unit's right hole. The bounds also show all chosen B and late privates lie below the early highs.

In Davies, the initial unit has width \(12m\) and takes the first skipped label. Put \(\alpha_0=[w_0=L]\). The exceptional H row is at \(m\), B at \(2m\), and F at \(2m+1\). Normalize the large move from B to F to L. Let \(u=L_B\), \(A=P(2m)\), and \(T=P_{\mathrm{tot}}\). The first regular early high is at least \(8m+1+\alpha_0\), and any selected early high occurs at \(1\le i\le m-1\) with
\[
2i+A-P(i)\le2m,\qquad H_i=8m+i+P(i)+\alpha_0.
\]
For a later regular early row \(i>m\), selection would require \(2i+u-L_i\le2m+1\), impossible. Again the low cutoff is \(u+2m-2\). B's high is \(u+6m-1\), H's high is \(L_H+7m\), and F can use either \(u+8m-1\) or \(u+4m-1\). The first value can hit an early high, necessarily at a row \(h\) with \(A-P(h)=h+1\) and \(3h\le2m-1\). H's high is strictly above B's and below all early highs. Indeed \(u-L_H\le m\). If the first move is R then \(L_H\le m-1\), and if it is L then \(L_H\le m+1\) and the first regular high is at least \(8m+3\).

The final right endpoint is \(8m-1+T+\alpha_0+\delta_L\), where \(\delta_L\) counts the left bonus at the second late width loss. Removing \(s\) terminal late rows raises the last retained width by \(s\) and adds \(s\) to this formula when the retained portion includes the late width loss. An early high can hit the rail only if \(T-P(i)+\delta_L\le i+1\). In particular \(T\ge2m\) excludes such hits. The final right endpoint is also at least \(u+8m\), so F's high does not hit a rail.

F's low lies above the left rails and below the right rails, since the total further left displacement after F is at most \(2m-1\). It can equal a unique late low. Let \(j\) count late rows from F, \(b_j\) count R moves in that prefix and \(\delta_R=[w_{3m}=R]\) be the late right bonus. A hit requires \(j\ge m\) and \(j+b_j+\delta_R=2m\). Switching this late row gives the private
\[
u+10m-3k,\qquad k=2m-j.
\]
If \(s\) late terminal rows were omitted, the remaining right displacement after the hit is at most \(k-2-s\). Consequently the new private is below the last right endpoint by at least \(k+s+1\). This deterministic comparison replaces a typical-word estimate.

## A non-isolated center

Normalize the center run to L. Choose a reading with \(\alpha\) members of this run before \(c\) and \(s\le\alpha\) after \(c\), so \(\alpha\ge1\). Apply Table 12 in this reading. If it fails, a selected rail obstruction at \(p\le m-2\) gives, with \(A=P(c)+1\) and \(T=P_{\mathrm{tot}}\),
\[
2p+A-P(p)+b\le2m,\qquad T-P(p)+b\le p+3.
\]
In particular \(T\le2m-1\). The failed row \(p\) is before the central run. Otherwise \(2p+A-P(p)\ge2m+p\), which is impossible for \(p>0\), and a run reaching the first move would instead give \(T\ge2m\). Thus the run of length \(\alpha+s+1\) is included in \(T-P(p)\), and \(p\le m-\lceil(\alpha+1)/2\rceil\). These inequalities give \(\alpha\le m-1\) and \(s\le(2m+3)/5\) when \(m\ge12\).

Delete the \(s\) L moves after \(c\) and complement the shortened word. Its large Davies move at \(c+1\) now shrinks left, and its L count is \(4m-1-T\ge2m\). Withhold the last \(s\) late Davies rows and add them all at \(u=2m-A+\alpha_0\), the joint of the remaining central R run. For a deleted row of width \(W\) and gap \(g\) use \((u,u+g,u+W)\). Its three differences remain \(g,W-g,W\). The graft lows have odd offsets at most \(2s+1\). The early low offsets in the central run are even, and earlier early lows are at least \(2\alpha+2\). This follows by evaluating the low stream at the start of the run, using the virtual gap \(2m\) at the H row if the run starts there. The graft highs are above all unchanged late lows and B, below H, and at most \(8m\). For the H bound use \(u-L_H\le m-\alpha-1\), because the last \(\alpha+1\) pre-macro moves are R.

If F's high hits an early high at \(h\), the equality in the complemented word gives
\[
A=2m-2h-1+P(h),\qquad 3h\le2m-1.
\]
The original Table 12 selection inequality then gives \(p\le h+1\), by strict increase of \(2i-P(i)\). Its right obstruction gives \(T\le h+P(h)+5\). Hence the old opposite half, including the center, has
\[
B=T-A+1\le3h+7-2m\le6.
\]
Use F's low. If a late row \(j\) needs to switch, its parameter \(k=2m-j\) is at most \(B-s\), since the late R count in the complemented word comes from the old L count, after deleting \(s\) copies and excluding the center. Its high is above the graft labels and both H and B, since \(k\le6\), and is below the final right rail by the preceding comparison.

If this switched high hit another selected early high at \(i\), subtract the two early high formulas to obtain
\[
(2i-P(i))-(2h-P(h))=2m+1-3k>0.
\]
The walk \(2i-P(i)\) increases by at most two per move and \(i\le m-1\), so \(2h+3\le3k\le3(B-s)\). Combining with \(3h\ge2m+B-7\) yields \(4m\le7B+5-9s\le47\), contradictory for \(m\ge12\). Thus the terminal-graft construction works whether or not F needs the switch.

## An isolated center

Normalize the middle three moves to LRL. Here use \(P\) for the L prefix counts in that orientation, \(A=P(c)\), \(B=T-A\) for the L counts on the two sides, and \(T=A+B\). Davies uses this reading and Table 12 uses its complement. Reverse both readings when needed.

If \(T\ge2m\), Davies has no early rail obstructions. If its F-high fails in both directions, each failing index \(h\) gives \(A-P(h)=h+1\), \(3h\le2m-1\), and \(A\le2h+1\). The same bound holds for \(B\) from the reverse direction. In Table 12 a selected early high at \(p\) requires \(p+P(p)\le A-1-b\le h+P(h)\), hence \(p\le h\). Its rail failure would give \(2p-P(p)\ge4m-4-T+b\), while \(2h-P(h)=3h+1-A\le2m-A\), forcing \(B\ge2m-4+b\). This contradicts the reverse bound for \(m\ge6\), since \(2\lfloor(2m-1)/3\rfloor+1<2m-4\) throughout this range. The Table 12 middle high can hit the right rail only if \(B\ge2m-3\), also impossible.

If \(T\le2m-1\), Table 12 on the complement has no early rail obstruction. A Table 12 middle rail obstruction would give opposite count \(B\ge2m-3\). In the reverse Davies reading that large early count forces selected early indices \(i\le3\), so no Davies rail failure for \(m\ge6\). Its F-high could not collide either, since that would require \(B\le2\lfloor(2m-1)/3\rfloor+1\). Otherwise both Table 12 readings can fail only by middle-high collisions. Write their indices as \(p,p'\) and unit bonuses \(b,b'\). Then
\[
A=2m-2-2p+P(p)+b,\quad B=2m-2-2p'+P'(p')+b',
\quad 3p,3p'\le2m-3.
\]
If a Davies high failed its right rail at \(i\), its selection would imply \(i\le p+2-b\). Its rail failure would imply \(T\le i+P(i)+1-\delta_L\le p+P(p)+5-2b-\delta_L\). Use the turned unit in the reverse Table 12 reading, with \(b'=[w'_{m-2}=R]\). Then \(b'+\delta_L=1\). Applying the displayed expressions for \(A,B\) yields \(4m-8\le3p+2p'\le5(2m-3)/3\), impossible for \(m\ge6\).

The remaining obstruction is the critical row collision from the previous critical-row analysis. Here the needed arithmetic is independent of the interval counts. Write \(x_i=\#R[0,i)\) in the LRL reading, \(a_0=x_c\), and let \(p,i\) be the Table 12 and Davies collision positions. For either Table 12 unit bonus \(b\), their conditions are
\[
 p+x_p=a_0+b-1,\quad 3p\le2m-3,\qquad
 2i-x_i=2m-2-a_0,\quad i+x_i\le a_0+1.
\]
Put \(d=i-p\), \(z=x_i-x_p\), and \(t=2m-3-3p\). The walk \(2i-x_i\) gives \(d\ge0\) and the equations give \(2d-z=t+b\), \(d+z\le2-b\). With \(0\le z\le d\), the possibilities for \((b,d,z,t)\) are \((0,0,0,0)\) for \(3\mid m\), \((0,1,0,2)\) for \(m\equiv1\), and \((0,1,1,1),(0,2,0,4),(1,1,0,1)\) for \(m\equiv2\). In all cases \(i=\lfloor(2m-1)/3\rfloor\) and \(\#R[i,c)=2m-2-2i\). The remaining allowance for a later Davies high, \(a_0+1-i-x_i\), is two, one, or zero, respectively.

Put \(j_*=2m-2-i\). In the opposite reading the prescribed prefix of late R moves gives \(b_{j_*}=2m-2-2i\), since the excluded macro move is L. At \(j_*\) the hit walk \(j+b_j+\delta_R\) minus its target \(2m\) is \(2m-4-3i+\delta_R\). Its next letter is at \(i-1\) in the reverse reading and \(\delta_R\) is the turned Table 12 bonus in that reading. For \(m\equiv1\) the walk starts two short, with its next letter L by the sole line of the table. A hit can occur only two steps later, giving a switched high three above F's first high. The remaining early allowance is one, so any later selected high reaches at most two above it. For \(m\equiv2\) the walk starts \(3-\delta_R\) short. If \(\delta_R=1\), its next letter is L by the \(b=1\) line, and otherwise one step is insufficient. A hit is at least two steps later and gives a switched high strictly above F's first high, which was the last selected early high. For \(3\mid m\) the walk starts one short and hits only if that reverse next letter is L. The switched high is then one above F's first high, and can meet the next early high only if the current letter at \(i\) is R. If both turns and both directions still fail in this last residue, the word therefore satisfies, in both readings, with \(i_*=2k-1\),
\[
w_{i_*-1}w_{i_*}=LR,\qquad w_{m-2}w_{m-1}=LL,\qquad
\#R[i_*,c)=2k .
\]
The first \((2k-1)\)-move L counts \(a,b\) in the two readings then give \(T=a+b+4k\).

### Closing the remaining multiple of three

Suppose first that the five central moves are not RLRLR. In some reading \(w_{c-2}=L\), and \(w_{c-1}=L\) holds by isolation. Turn the middle Table 12 row, putting its shorter width \(8m+2\) immediately after B. The changed private is \(u-1\), the label skipped by the two-unit left move into B. See the [turned middle implementation](support.py). Its regular early highs are at most \(28k+a-1\). Indeed \(i+P(i)\le4k+a-4\) for \(i\le m-2\), using \(w_{i_*}=R\) for \(i>i_*\) and the bound \(P(i)\le a\) for \(i\le i_*\). The final right endpoint is \(28k+a+b+\beta\), where \(\beta\) is the Table 12 unit bonus. This estimate holds for \(k\ge2\). The other bands separate by the rail and gap differences as in Table 12. In particular the last early low is \(u+1\), the two middle moves make the required left hole \(u-1\), and the B high \(u+6m+1\) is below the first possible early high.

Now suppose the middle five moves are RLRLR. Delete \(w_{m-1}=L\), adjacent to another L at \(m-2\), and complement the shortened word. Use Davies, with its large left move still at \(2m\), and omit the late row \(j_0=m-2\). If \(x\) counts the original L moves in \([i_*,m-2)\), the removed repeat's joint is
\[
H=3k-2-a-x+\alpha_0,\qquad u=4k-a+\alpha_0.
\]
At that joint add the omitted row as \((H,H+g,H+W)\). The newly shortened Davies F-high cannot collide with a regular early high: its equality would require \(2i-P(i)=4k-a-1\), where \(P\) is the old L prefix. The value at \(i_*\) is one below this target, and the old R at \(i_*\) makes the next step two. All selected original early highs use \(i\le2k\), since their selection reads \(i+P(i)\le2k+a\). Their bound \(28k-a+\alpha_0\) is below the last right endpoint \(32k-2-a-b+\alpha_0\) or higher.

The graft's high is \(24k-a-x+\alpha_0\). It is below the first regular early high and above the exceptional Davies H-high by \(2-[w_m=R]\). It also lies above B and all natural late lows, since its offset from \(u\) is \(20k-x\) and \(x\le k-1\). The graft's low is \(u+5k+2-x\), in the open macro gap for \(k\ge4\). The only possible early-low hit is \(i=m-3\) when \(w_{m-3}=R\). To check it, the hit equation is \(i+P(i)=3k-3+a+x\), one below the value at \(m-2\). All later regular lows are strictly smaller than the low at \(m-2\). Switch that row to its high. Since \(m-3>2k\), this high exceeds every initially selected high and the fixed F-high. It is below the last right endpoint by at least \(2k+4+x-b>0\). The omitted late row changes one width step, and the late low stream still strictly decreases. Inserting its triangle at \(H\) restores the original repeated run.

## Small orders and executable evidence

For non-isolated centers at \(4\le m\le11\), the same terminal-graft analysis holds through the late switch. The bounds on \(\alpha\) and \(s\) imply the last retained late row still has \(j\ge m\) in this range. If the switched high hits a fixed label, this can only be H: the switched high is at least \(u+7m\), whereas the graft highs are at most \(u+6m+s\) and B has \(u+6m-1\). Include all \(k=m\) cases conservatively for H equality.

Write the input as \(XL Y^{\mathrm{rev}}\), with two half words of length \(c\), oriented so the last L run of \(X\) is at least the last L run of \(Y\). The [finite non-isolated checker](finite.py) enumerates the remaining profiles exactly. First include only pairs of halves for which both Table 12 unit placements fail in this reading. For each possible F collision index \(h\), generate the left halves from the necessary suffix count \(A-P(h)=2m-2h-1\). The switched-high equality with an early row determines candidate \(k\) from its index \(i\), or include \(k=m\). On the right half, the exact F-low hit equation is
\[
k=B-1-s-P_Y(k-2-s)+[Y_{m-2-s}=L].
\]
The suffix omitted on the right after the hit has length \(k-2-s\). The discarded central R repeats of the complemented word come from \(s\) old L letters. These two facts give the equation, including its late bonus. The matching check constructs and scores an actual labeling for every remaining profile.

For the isolated cases, exact literal enumeration is used through \(m=5\), with choices of reversed Skolem, Davies and direct Skolem frames also available at the three smallest orders. At \(m=6,9\), the isolated-center rail argument and the critical equations above still hold. The turned-middle argument handles a letter L two positions from the center on either side. For the remaining RLRLR patterns, the [small checker](small.py) enumerates the two halves with their critical positions fixed and tests literal donor choices. These are finite cases only. At \(m=7,8,10,11\) the isolated-center proof already applies.

The [large-order literal driver](complete_large.py) exercised both types of central grafts and the turned middle, including a control with 145 relocated triangles. The independent graph scorer checks the full vertex inventory, edge differences, Skolem pair positions and the prescribed cut sequence.

The analytic argument applies from \(m=12\), and the finite checks close every smaller case. Run the standard-library verifier without arguments for the full finite replay, or add the option --large to include the deterministic analytic-range controls. The replay is read-only.

~~~text
python -I -B -O verify.py --large
~~~

The [verification record](verified.json) gives exact case counts, timings and file hashes. A second implementation exhausts all oriented non-isolated words through $m=7$, then tests every possible critical first half at $m=12$ with selected opposite halves. [Independent finite and analytic-boundary checks](independent/README.md)

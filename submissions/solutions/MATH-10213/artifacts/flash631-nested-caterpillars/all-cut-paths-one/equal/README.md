# Equal central moves at order \(4m+1\)

Every triangular cactus of order \(n=4m+1\) whose cut vertices induce a path has a graceful Skolem labeling. This note handles equal central endpoint moves, with no degree bound. The [opposite-center result](../opposite/README.md) handles the complementary class. The one-triangle graph has labels \(0,1,3\).

The construction uses the reversed Bang Skolem pairing. Number the \(4m\) endpoint moves from zero and put \(c=2m\). The letters L and R say which endpoint changes when passing to the next triangle. A run of \(r\) equal moves represents a joint in \(r+1\) triangles. Reversing the word reverses the cut path, and complementing all letters gives the same ordered joint sizes. [Bang's pairing in Skolem, Thm. 2](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Reversed table and endpoint layout](../support.py)

## When the four original layouts fail

Normalize the two central letters to LL. As in the opposite-center proof, use each of the two unit-row placements in both readings. A failed placement has some selected early high at a row \(p\le m-1\), with
\[
2p+A-P(p)+b\le2m,\qquad T-P(p)+b\le p+2 .
\]
Here \(P(i)\) counts old L moves before \(i\), \(A=P(c)\), \(T=P(4m)\), and \(b\) is the old unit bonus for that placement. The other possible private labels are separated by the rails and the two fixed central privates as in the [original-layout check](../opposite/README.md#reducing-the-opposite-center-words). The four base tests use identical early arithmetic here because the macro direction is L in both readings.

Let \(\alpha\) and \(d\) count the letters of the central L run before and from \(c\), respectively. Choose the reading with \(\alpha\ge d\). The old failing row is before the central run. Indeed, a row \(p>0\) inside the run has \(A-P(p)=2m-p\), contradicting the first inequality. If \(p=0\) were in that run, then \(T\ge 2m+1>2\), contradicting the second inequality. Therefore
\[
\alpha+d\le p+2\le m+1,\qquad
p\le m-\lceil\alpha/2\rceil,\qquad
d\le(2m+4)/5 .
\]
For the last bound, combine \(2d\le\alpha+d\le p+2\) and \(p\le m-d/2\). Also \(T\le 2p+2\le2m\). If \(T=2m\), equality forces \(p=m-1\), \(P(p)=p\), and \(b=0\).

## Relocating the central repeats

Delete the \(d\) central L moves at indices \(c,\ldots,c+d-1\) and complement the shortened word. The new macro move at index \(c\) is L. The preceding \(\alpha\) moves are R, all at the same left endpoint
\[
u=2m-A+\beta .
\]
Here \(\beta\) is the new unit bonus, equal to the indicator that the unturned unit's outgoing move at index \(m\) is L. Omit \(d\) late rows and add their triangles at \(u\). This restores the prescribed central run because every added triangle meets exactly that retained joint. All other move runs still occur in the same order.

Number the late rows from \(z=0\) to \(2m-1\). Row \(z\) has width \(W_z=8m+2-z\) and gap \(g_z=4m-2z\). Graft it as
\[
(u,\ u+g_z,\ u+W_z).
\]
Its differences are \(g_z,W_z-g_z,W_z\), unaffected by the relocation. All chosen donors have \(z\ge m+1\). Hence the graft lows lie strictly in the open left macro gap, below the middle private \(u+2m-1\). The graft highs lie strictly above the two fixed central privates and the late lows, whose upper bounds are \(u+6m+2\) and \(u+6m\). They are also below the final right endpoint, which is at least \(u+8m+2\).

An omission only increases a late width step between retained rows, except when the last retained row shifts earlier. The late low stream is still strictly decreasing, since over a width decrease of \(q\) a left endpoint increases by at most \(q\) while the gap decreases by \(2q\). All its labels sit above the final left endpoint. Let \(k\) count consecutive omitted rows at the end. The final retained width is \(6m+3+k\). There are \(4m-T\) L moves after the deletion and complementation, and the macro and unit contribute \(2m-1+\beta\) extra left displacement. Thus the final right endpoint is at least
\[
R_{\mathrm{last}}\ge 8m+2+4m-T+\beta+k. \tag{1}
\]
An interior omission may increase this bound by one more.

All initially selected early highs from the shortened frame are below this right endpoint. This follows from their row index \(i\le m-1\), their value \(8m+4+2i-P(i)\), and \(4m-T\ge2m\). If \(T=2m\) and \(k=0\), the equality case above gives \(P(i)=i\) for \(i\le m-1\), making the inequality strict as well. The early low and high streams are individually strict in opposite directions. The unit's skipped label lies below or at \(u\) if the unit moves left and above the last right endpoint if it moves right.

## Choosing the donors

**When \(\alpha>d\).** Omit the last \(d\) rows, with indices \(2m-d,\ldots,2m-1\). Their graft low offsets are even, from 2 to \(2d\le2\alpha-2\). For an early regular row inside the central run, the left endpoint is \(u\), so its low offset is odd. For an earlier row, its low offset is at least \(2\alpha-1\). To see the latter, put \(i_0=c-\alpha\) and observe that \(L_{i_0}=u\). Over \(i_0-i\) moves the left displacement is at most \(i_0-i+1\), including the unit bonus. Substituting in \(L_i+4m-1-2i-u\) gives the claimed lower bound. The graft highs are at most \(u+6m+d+2\le8m+2\) because \(A\ge\alpha\). Thus they avoid the early highs, whose minimum is \(8m+4\).

**When \(\alpha=d\).** Omit the last \(d-1\) rows. The same low and high estimates apply to these rows. Choose one additional row
\[
m+1\le z\le M=\lfloor(3m-1)/2\rfloor .
\]
The bound on \(d\) gives \(M\le2m-d\) for \(m\ge9\), so this row is outside the last \(d-1\) rows. If \(u+g_z\) hits an early low, switch that row to its high. There is at most one hit, by strict descent. Its index \(i\) is below \(z\), because the equality implies \(u-L_i=2z-2i-1\ge0\).

The switched high is inside the right rail. Write \(\epsilon=[i>m]\). It is \(8m+4+2i-P(i)-\epsilon(1-\beta)\). From (1) with \(k\ge d-1\), the difference between the right endpoint and the switched high is at least
\[
4m-(T-P(i))-2i+d-3+\beta+\epsilon(1-\beta).
\]
If \(i<p\), this is at least \(2m-2i+d-3>0\), since \(i<m-\lceil d/2\rceil\). If \(p\le i<m\), use \(T-P(i)\le p+2\) to get \(4m-p-2i+d-5\ge m+d-2>0\). If \(i>m\), the last two bonus terms sum to one and \(i\le M-1\). The difference is then at least \(4m-p-2M+d-2\ge\lceil d/2\rceil+d-1>0\). The unit row \(i=m\) is not switched. Strict ascent of the early high stream keeps the new high distinct from all other early highs.

It remains to choose \(z\) so that its graft high avoids the early high stream. If it equals an initially selected early high at row \(i<m\), then
\[
i+L_i=u-z-2,\qquad 2i+u-L_i\le2m .
\]
Adding gives \(3i+z+2\le2m\). For our candidates there are at most \(\lfloor m/3\rfloor\) such rows and hence at most that many hits. There are \(J=\lfloor(m-1)/2\rfloor>\lfloor m/3\rfloor\) candidates for \(m\ge9\).

A candidate avoiding the initially selected highs can still be unusable if its graft high equals its own switched high. Combining those equalities gives \(z=3i+3-\epsilon\) and \(u-L_i=4i+5-2\epsilon\). The first expression for \(u-L_i\) is nonincreasing in \(i\) and the second is strictly increasing, so at most one candidate does this. Moreover \(i<m\) since \(z\le M\). Its high is above all initially selected highs, because the low stream is decreasing and the initially selected highs form an initial segment of regular rows. If this candidate were the only one free of the initially selected highs, it would have to be the largest graft high, namely \(z=m+1\). Then \(i=(m-2)/3\), and the \(J-1\) other candidates, all with smaller graft highs, would require distinct earlier rows. This is impossible since \(J-1>(m-2)/3\) for \(m\ge9\). This supplies the final donor.

## Small orders and replay

The argument above covers every \(m\ge9\). For \(2\le m\le8\), write an old normalized word as \(XY^{\mathrm{rev}}\), where \(X\) and \(Y\) are \(2m\)-letter words ending in L. For a half \(X\) let
\[
B(X)=
\min_{b\in\{[X_{m-1}=L],[X_m=L]\}}
\max_{\substack{0\le i<m\\2i+A+b-P(i)\le2m}}
\big(P(i)+i+2-b\big).
\]
Use a bound of \(-1\) for the maximum of the empty set. Then all four base placements fail exactly when \(T\le \min(B(X),B(Y))\). This identity permits grouped exhaustive enumeration without constructing every full word. Group each half by its L count, final L run length and \(B\). At a compatible pair of groups, the run sizes and \(T\) are fixed.

The finite scan uses the same terminal grafts and allows one additional donor anywhere in \(m+1,\ldots,2m-d\) in the symmetric case. For each fixed first half it checks the early high collisions exactly, with the other half needed only for one bit. If a nonterminal donor is omitted, the width step that crosses it makes a left move precisely when the old letter at position \(c+d+z\) is R. That move increases the final right endpoint in (1) by one. Otherwise (1) is an equality. This gives a mask of permissible R positions of the other half. For symmetric runs either reading may work. All paired halves satisfy one of the original or repaired constructions. The remaining order-five graphs use the three literal equal-center labelings in [small.json](small.json).

Run the [read-only standard-library replay](verify_all.py) to check the complete finite inventory, the small labels and literal large-order controls. The [receipt](../verified.json) records counts and source hashes.

~~~text
python -I -B -O verify_all.py
~~~

[Literal constructor](arbitrary.py) · [Exact grouped verifier](half_inventory.py)

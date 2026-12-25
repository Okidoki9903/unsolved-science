# Three-arm cacti at ordinary orders \(4m\) and \(4m+1\)

Let \(\epsilon\in\{0,1\}\), \(n=4m+\epsilon\), \(k,j\ge1\), and \(a=\lfloor3j/2\rfloor\). The three-arm triangular cactus with arm lengths
\[
 \bigl(2m+1+j,\ 2m+\epsilon-k-3-j,\ k+1\bigr)
\]
has a graceful labeling whenever one of the following conditions holds:
\[
 \begin{array}{ll}
 \text{positive-first regular donations:} &9k+4\le a\le m-3k-3+2\epsilon,\\
 \text{negative-first regular donations:} &3k\le a\le m-9k-7+2\epsilon.
 \end{array}
\]
Arm lengths count triangles away from the central triangle. Each shared vertex belongs to exactly two triangles, so the maximum vertex degree is four. Both even and odd values of \(j\) occur in these ranges.

## Pair bank

Take slot pairs \(p<q\), with row width \(W=n+q\) and gap \(g=q-p\). These are the ordinary Skolem and Bang banks, written in decreasing \(q\). [Th. Skolem, 1957, pp. 57–58](https://doi.org/10.7146/math.scand.a-10490)

| Row | Index | \(p\) | \(q\) |
|---|---:|---:|---:|
| Early | \(0\le i<2m\) | \(4m+2\epsilon+i\) | \(8m+2\epsilon-i\) |
| H | \(2m\) | \(2m+1\) | \(6m+2\epsilon\) |
| F | \(2m+1\) | \(2m+2\epsilon\) | \(4m-1+2\epsilon\) |
| G | \(i=2m+1+h,\ 1\le h\le\ell=2m-3+\epsilon\) | \(h+2[h\ge m+\epsilon]\) | \(4m-1+2\epsilon-h\) |
| Z | \(4m+\epsilon-1\) | \(m+\epsilon\) | \(m+1+\epsilon\) |

The G lower slots and Z use exactly \([1,2m-1+\epsilon]\). The next two slots are the H and F lower slots. The G upper slots then fill \([2m+2+\epsilon,4m-2+2\epsilon]\), followed by F's upper slot. The two early ranges on either side of H's upper slot complete the inventory to \(2n\). The early rows use all even gaps \(2,\ldots,4m\). The first G part uses the odd gaps \(2m+1,\ldots,4m-3+2\epsilon\), and the second uses \(3,\ldots,2m-3\). H, F and Z supply the remaining odd gaps \(4m-1+2\epsilon,2m-1,1\). The bank therefore supplies every edge difference from 1 through \(3n\) once by taking the three lengths \(g,n+p,n+q\) on each row.

## Spine and its reserved labels

Withhold Z and \(k\) regular late rows having distances
\[
 d_i=12\lfloor i/2\rfloor+d_0+3[i\text{ odd}]\qquad (0\le i<k)
\]
from the last G row \(h=\ell\). The offset \(d_0\in\{0,\ldots,5\}\) will meet one congruence modulo three and one modulo two. The conditions give \(12k\le m-7+2\epsilon\) and \(j\le(2m+1)/3\). Since \(d_i\le6k-1\), every omission is after \(m+\epsilon\) and after the host at \(h=j\).

Start with rails \(0,12m+3\epsilon\) and shrink them alternately right, then left, by the difference of the retained widths. Through H the left rail at index \(i\) is \(\lfloor i/2\rfloor\). The right rail on H is \(11m+3\epsilon\) and the H-to-F move sends it to \(9m-1+3\epsilon\). Both have left rail \(m\). At the host \(h=j\), the left rail is \(m+\lceil j/2\rceil\). Use its low private
\[
 x=5m-1+2\epsilon-a.
\]
Use the low privates \(5m-1+2\epsilon\) and \(3m-1\) on H and F, respectively.

Choose \(d_0\equiv k+\epsilon\bmod2\). The earliest omitted \(h\) is then even because the largest \(d_i\) has parity \(1+\epsilon\), which is also the parity of \(\ell\). The omitted indices alternate parity. An omission at \(h\) with \(v\) earlier omissions makes the next retained row's compressed index \(2m+1+h-v\), which is odd. All width bonuses therefore go to the right rail, except that removing the last G row creates no bonus. The number of transitions after F is \(\ell-k\) and the first goes left. Thus the final left rail is
\[
 U=m+\left\lceil\frac{\ell-k}{2}\right\rceil\le2m-1.
\]

For an early row the low and high candidates are \(4m-\lceil3i/2\rceil\) and \(8m+3\epsilon+\lfloor3i/2\rfloor\). Use the low when it exceeds \(U\) and is different from \(3m-1\). Otherwise use the high. These streams are strictly monotone. A high forced by the left rail is at least \(10m+3\epsilon\), since the candidate sum is \(12m+3\epsilon-[i\text{ odd}]\). A high forced by F's private is either \(9m+3\epsilon\) or \(9m+1+3\epsilon\). All chosen highs lie inside the macro right gap \((9m-1+3\epsilon,11m+3\epsilon)\), and their two residues modulo three are \(8m+3\epsilon\) and \(8m+1+3\epsilon\).

Use high privates on all other G rows. They are \(L_h+4m+h+2[h\ge m+\epsilon]\), so they strictly increase. The first G row, before any omission, has left rail \(m+1\), giving high tip \(5m+2\). Thus these tips lie above the H and F privates and \(U\). For a retained G row, its right rail differs from the last retained right rail by at most \(\ell-h\), while its gap is at least \(2(\ell-h)+3\). Thus its high tip is strictly below the last right rail. In particular it lies below the macro right gap. The last right rail is at least \(6m+2+2\epsilon\). The host and all forthcoming chain joints belong to the separate lane strictly between \(4m\) and \(5m-1+2\epsilon\); the bounds are given below.

## Z and the regular chain

Attach Z at \(x\) with the two new labels
\[
 A=x-1,\qquad B=x+5m+2\epsilon .
\]
Its three differences are \(1,5m+2\epsilon,5m+1+2\epsilon\), as required. The inequalities on \(a\) give
\[
 9m+1+3\epsilon < B < 10m+3\epsilon .
\]
This lies between the two types of selected early highs. Therefore Z can always use \(x-1\) for its new joint, with no restriction on host parity.

Each regular donor has width \(6m+2+2\epsilon+d_i\) and gap \(3+2d_i\). Start at \(A\), add or subtract the donor gap with alternating signs, and place the high at the smaller joint plus the donor width. For the positive-first chain the successive joints \(z_i\) and the donor highs \(b_i\) are
\[
\begin{aligned}
 z_{2u}&=A-6u,& z_{2u+1}&=A+18u+3+2d_0,\\
 b_{2u}&=A+6m+2+2\epsilon+d_0+6u,&
 b_{2u+1}&=A+6m-1+2\epsilon+d_0+6u.
\end{aligned}
\]
All its joints lie in \([x-1-3k,x+9k+3]\). The positive-first parameter range puts this interval strictly between \(4m\) and \(5m-1+2\epsilon\). Its highs are greater than \(B\), since their difference from \(B\) is at least \(m-2+d_0\). The largest is at most \(x+6m+3+2\epsilon+3k<11m+3\epsilon\).

For the negative-first chain the corresponding streams are
\[
\begin{aligned}
 z_{2u}&=A+6u,& z_{2u+1}&=A-18u-3-2d_0,\\
 b_{2u}&=A+6m-1+2\epsilon-d_0-6u,&
 b_{2u+1}&=A+6m+2+2\epsilon-d_0-6u.
\end{aligned}
\]
All its joints lie in \([x-9k-5,x+3k-1]\), which the negative-first range puts in the same open lane. The lowest donor high exceeds \(B\) by at least \(m-4-3k>0\). The highest is at most \(x+6m+1+2\epsilon\le11m+4\epsilon-3k<11m+3\epsilon\).

In both chains the joint streams are strictly monotone within their parities. They are disjoint and avoid \(x=A+1\). The highs interleave in steps of three. To put them in the missing early-high residue \(2m-1\bmod3\), take
\[
 d_0\equiv
 \begin{cases}
 2m-A-2\epsilon\pmod3 & \text{for the positive-first chain},\\
 A+2\epsilon-2m\pmod3 & \text{for the negative-first chain}.
 \end{cases}
\]
Combine this with the earlier parity condition. The donor highs lie in the same right gap as the selected early highs and avoid them by their residue. They also lie above Z's high. The joint lane is between the final rails and avoids every retained tip except \(x\). Hence each new label is fresh where required.

Two consecutive retained triangles meet only on their stationary rail. Alternation ensures that two nonconsecutive retained rows share neither rail. The donated triangles form a chain and meet the spine only at \(x\). There are \(2m+1+j\) spine rows before the host, \(2m+\epsilon-k-3-j\) after it, and \(k+1\) donated rows. The edge inventory is unchanged because each row uses exactly its three specified differences.

## Distinct shapes and proportion

The arms are strictly decreasing in the stated order by \(k\le m/12\) and \(j\le(2m+1)/3\). Thus the shortest and longest arms recover \(k\) and \(j\), including when both signs are available for a single graph. The total number of three-arm shapes at this order is \(4m^2/3+O(m)\), counting ordered positive triples of sum \(4m+\epsilon-1\), dividing by six and accounting for \(O(m)\) triples with equal parts.

For \(k\le m/18+O(1)\) the allowed \(a\)-intervals overlap and have a union of length \(m-6k+O(1)\). Beyond that they have total length \(2m-24k+O(1)\), up to \(k=m/12+O(1)\). The number of \(j\)'s in an \(a\)-range \([A_1,A_2]\) is the number of integers in \([\lceil 2A_1/3\rceil,\lfloor(2A_2+1)/3\rfloor]\). The main term in the total shape count is therefore
\[
 \frac{2m^2}{3}\left(\int_0^{1/18}(1-6t)\,dt+\int_{1/18}^{1/12}(2-24t)\,dt\right)
 =\frac{m^2}{27}.
\]
The fraction supplied by this construction is \(1/36+O(1/m)\). Requiring \(k\ge m/24\) gives \(11/1152+O(1/m)\) and makes all three arms proportional to the order.

## Replay

Run python -I -B -O check.py. The checker validates every row's exact differences, the complete ordinary Skolem inventory, and the full block-intersection tree. It enumerates every admitted parameter and sign for \(17\le m\le50\), then tests endpoint and middle cases through \(m=513\). The completed run checked 4,075 full constructions containing 2,053,737 triangles, tested all 16 possible residue, sign and offset combinations, and rejected six out-of-range controls. The exact shape counter also agrees with direct small enumeration. [Saved replay](replay.json)

# Growing three-arm cacti at hooked orders \(4m-1\)

Let \(k,j\ge1\), \(a=\lfloor3j/2\rfloor\), and \(b=[m\equiv1\pmod3]\). At order \(n=4m-1\), the three-arm triangular cactus with arm lengths
\[
 (2m+b+j,\quad 2m-3-k-j,\quad k+1-b)
\]
has an almost-graceful labeling whenever either of the following ranges holds:
\[
 \begin{array}{ll}
 \text{positive-first regular donations:} & 9k+12\le a\le m-3k-12,\\
 \text{negative-first regular donations:} & 3k+12\le a\le m-9k-12.
 \end{array}
\]
The lengths count triangles away from the central branching triangle. Each shared vertex lies on exactly two triangles, so maximum vertex degree is four. The labels omit \(3n\) and give edge differences \(\{1,\ldots,3n-1,3n+1\}\).

## The hooked bank

Use the following hooked Skolem pairs \((p,q)\) in decreasing \(q\), with gap \(g=q-p\) and width \(W=n+q\). [E. S. O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624)

| Row | Index | \(p\) | \(q\) |
|---|---:|---:|---:|
| A | \(0\) | \(4m\) | \(8m-1\) |
| Early | \(1\le i\le2m-2\) | \(4m+i\) | \(8m-2-i\) |
| H | \(2m-1\) | \(2m+1\) | \(6m-1\) |
| F | \(2m\) | \(2m\) | \(4m-1\) |
| G | \(2m+h,\ 1\le h\le\ell=2m-3\) | \(h+2[h\ge m]\) | \(4m-1-h\) |
| Z | \(4m-2\) | \(m\) | \(m+1\) |

The G lower slots and Z use \([1,2m-1]\). The H and F lower slots are \(2m,2m+1\), and the G upper slots use \([2m+2,4m-2]\). Then F and A give \(4m-1,4m\). The early lower slots, H upper slot and early upper slots give \([4m+1,6m-2]\), \(6m-1\), and \([6m,8m-3]\). The A upper slot is \(8m-1\), so the omitted slot is \(8m-2=2n\). H and the regular early gaps supply each positive even gap through \(4m-2\). A, F, Z and the two G gap streams supply each odd gap through \(4m-1\). Thus the three differences \(g,n+p,n+q\) from each row partition the required edge spectrum.

## The retained spine

Withhold Z and \(k\) G rows at distances
\[
 d_i=12\lfloor i/2\rfloor+d_0+3[i\text{ odd}],\qquad 0\le i<k,
\]
from the last G row. The entry \(d_0\in\{0,\ldots,5\}\) must satisfy \(d_0\equiv k\bmod2\). A congruence modulo three is specified below. The ranges give \(12k\le m-24\), \(j\le(2m+1)/3\), and \(d_i\le6k-1\). All omitted G rows have \(h\ge2m-2-6k>\max(m,j)\).

Start with rails \(0,12m-2\) and move the left rail first, alternating thereafter on the retained rows. The first step has size two and skips label 1. Before H, at \(i\ge1\), the rails are \(\lceil i/2\rceil+1\) and \(12m-2-\lfloor i/2\rfloor\). On H they are \(m+1,11m-1\). When \(b=0\), the F step keeps the left rail and sends the right rail to \(9m-1\). When \(b=1\), shift both F rails and every subsequent rail by one relative to the unshifted configuration. Insert Z between H and F at
\[
 (m+1,m+2,6m+1).
\]
This uses the gap 1 and long differences \(5m-1,5m\) of Z. It shares the old left rail with H and the shifted left rail with F.

The first omitted \(h\) is even because the largest \(d_i\) is odd. Consecutive omitted indices differ by three or nine and therefore alternate parity. If there are \(v\) earlier omissions when row \(h\) is skipped, the next retained row has alternating index \(2m+h-v\). This is even, so the additional unit goes to a right move. Omitting the last G row creates no such move. The \(\ell-k\) retained transitions after F thus use only single-unit increases on the left, giving the final left rail
\[
 U=m+1+b+\lceil(\ell-k)/2\rceil\le2m-1+b.
\]
At \(h=j\), before any omitted rows, the left rail is \(m+1+b+\lceil j/2\rceil\) and the chosen low tip is \(x=5m+b-a\).

Use the low privates \(4m-1\), \(5m-1\), and \(3m+b\) on A, H, and F. Select the low on a regular early row when it exceeds \(U\) and is different from \(3m+b\), and use its high otherwise. These two candidate streams are
\[
 4m-1-\lfloor3i/2\rfloor,\qquad 8m+\lceil3i/2\rceil .
\]
One strictly decreases while the other strictly increases. Their sum is \(12m-1+[i\text{ odd}]\). A high forced by the rail is at least \(10m-b\). A high forced by F's private would require \(\lfloor3i/2\rfloor=m-1-b\). The left side has residue zero or one modulo three. When \(m\equiv0\) or 1 the right side has residue two. When \(m\equiv2\), \(i\) would be odd and the high equals \(9m\). Each selected high is strictly inside the macro gap \((9m-1+b,11m-1)\). Their only residues modulo three are \(8m,8m+2\).

Use the high tip \(L_h+4m-1+h+2[h\ge m]\) on G except at the host. These highs strictly increase from \(5m+2+b\). Each remains below the last right rail because the remaining width loss is at most \(\ell-h\), while its gap is at least \(2(\ell-h)+3\). The first G tip lies above the H and F privates, and the last right rail is at least \(U+6m+1\). This separates the retained tips and rails, except that the inserted Z still needs checking when \(b=1\).

In that splice case \(m+1\) occurs only on H among the retained rows and \(m+2\) occurs only on F. The earlier left rails are at most \(m\), and the later left rails are at least \(m+3\). The new Z high \(6m+1\) is above every left rail and below the final right rail. At \(h<m\), before any omission, the G high is \(5m+1+\lceil3h/2\rceil\). It cannot equal \(6m+1\) because \(m\equiv1\pmod3\) and the ceilings have residues zero or two. At \(h\ge m\), the G high is at least \(5m+3+h>6m+1\), even after omissions. The remaining core tips have already separated below \(5m\) or above \(9m-1+b\).

## The branch and its two directions

If \(b=0\), start the branch with Z at \((x,x-1,x+5m-1)\). Its high \(10m-1-a\) is strictly between \(9m\) and \(10m\), hence avoids every selected early high. Its shared new label is \(x-1\). If \(b=1\), Z is already in the spine and the branch begins directly at \(x\). In both cases set \(A_0=x-1+b\) for the initial regular donor joint.

The row at distance \(d_i\) has width \(6m+1+d_i\) and gap \(3+2d_i\). Starting at \(A_0\), move along the branch by alternating signed gaps. Choose a row's high at the smaller of its two joints plus its width, so the three differences are exactly the row's prescribed bank differences.

For the positive-first direction the joints \(z_i\) and highs \(B_i\) are
\[
\begin{aligned}
 z_{2u}&=A_0-6u,&z_{2u+1}&=A_0+18u+3+2d_0,\\
 B_{2u}&=A_0+6m+1+d_0+6u,&B_{2u+1}&=A_0+6m-2+d_0+6u .
\end{aligned}
\]
The joints lie in \([A_0-3k,A_0+9k+4]\), strictly between \(4m-1\) and \(5m-1\) by the positive-first range. The highs are at least \(A_0+6m-2\) and at most \(A_0+6m+3+3k\). They exceed \(9m\) and are below \(11m-1\). For \(b=0\) they also exceed Z's high by at least \(m-2\).

For the negative-first direction the streams are
\[
\begin{aligned}
 z_{2u}&=A_0+6u,&z_{2u+1}&=A_0-18u-3-2d_0,\\
 B_{2u}&=A_0+6m-2-d_0-6u,&B_{2u+1}&=A_0+6m+1-d_0-6u .
\end{aligned}
\]
The joints lie in \([A_0-9k-4,A_0+3k]\), again strictly between \(4m-1\) and \(5m-1\). The highs are at least \(A_0+6m-4-3k\) and at most \(A_0+6m+1\). The negative-first interval puts these highs strictly between \(9m\) and \(11m-1\). When \(b=0\), their excess over Z's high is at least \(m-4-3k>0\).

In both directions \(x\) also lies in the joint lane, between both final rails and clear of all core tips other than the intended host. Even and odd joint streams are internally distinct and separated. They avoid the old \(x=A_0+1\) when \(b=0\), or only use \(x=A_0\) initially when \(b=1\). The donor highs interleave in steps of three. Choose their residue to be the unused early residue \(8m+1\bmod3\) by taking
\[
 d_0\equiv
 \begin{cases}
 2m-A_0\pmod3 &\text{for the positive-first direction},\\
 A_0-2m\pmod3 &\text{for the negative-first direction}.
 \end{cases}
\]
This and the parity condition uniquely determine \(d_0\in\{0,\ldots,5\}\). The donor highs therefore avoid the early highs, and their macro gap is disjoint from the other core labels. All unreflected labels avoid 1. Reflecting about \(12m-2\) puts the hole at \(3n\) and preserves every edge difference.

The alternate rail moves give a spine with only successive intersections. The splice shares two different left labels with its neighbors, and those are distinct from their other joints. The branch is a chain with fresh labels and meets the spine only at the host. Its length is \(k+1-b\). The host's index in the full spine is \(2m+b+j\), with \(2m-3-k-j\) spine rows after it. This gives precisely the asserted tree of triangle intersections.

## Counts and replay

For a fixed \(m\) the arm lengths are strictly decreasing, so they recover \(k\) and \(j\). The total three-arm shape count is \(4m^2/3+O(m)\), from the ordered positive triples summing to \(4m-2\) divided by six, with \(O(m)\) repeated-part triples. Up to \(k=m/18+O(1)\) the union of allowed \(a\)-intervals has length \(m-6k+O(1)\). Beyond that its length is \(2m-24k+O(1)\), up to \(m/12+O(1)\). The number of hosts per \(a\)-interval is its length times \(2/3\), up to a bounded error. Summing gives \(m^2/27+O(m)\) constructed shapes. Their fraction of the class is \(1/36+O(1/m)\). Removing the terms \(k<m/24\) gives \(11/1152+O(1/m)\), with all three arm lengths proportional to the order.

Run python -I -B -O check.py. The standalone replay verifies actual differences against each slot pair, the entire hooked spectrum, the vertex hole and the exact block-intersection tree. It exhausts the stated parameter ranges for \(36\le m\le69\), then checks boundary and interior choices through \(m=811\). The recorded run passed 2,182 constructions with 1,592,490 total triangles. It includes 702 uses of the unit splice, 144 uses of the last regular row as a donor, all 24 attainable residue, direction and offset combinations, and six negative controls. An exact interval counter independently agrees with direct small enumeration. [Saved replay](replay.json)

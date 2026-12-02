# Growing three-arm cacti at hooked orders \(4m+2\)

Let \(k,j\ge1\) and \(a=\lfloor3j/2\rfloor\). At order \(n=4m+2\) the three-arm triangular cactus with arm lengths
\[
 (2m+1+j,\quad 2m-k-j,\quad k)
\]
has an almost-graceful labeling if either of the following conditions holds:
\[
 \begin{array}{ll}
 \text{positive-first chain:} &9k+5\le a\le m-3k,\\
 \text{negative-first chain:} &3k+2\le a\le m-9k-4.
 \end{array}
\]
Arm lengths count triangles away from the central branching triangle. Every shared vertex lies on exactly two triangles, so maximum vertex degree is four. The labels omit \(3n\) and the edge differences are \(\{1,\ldots,3n-1,3n+1\}\).

Both directions use Hilton's hooked pairing for \(4m+2\), with freely chosen regular late donors. No extra terminal row is needed. [Hilton's pairing as reproduced by Alkasasbeh, Dyer and Howell, 2024, Table 14](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

## The retained spine

Write \(W=n+q\) and \(g=q-p\) for the width and gap of a row. The following are Hilton's slot pairs in decreasing width. The displayed index \(i\) is global and \(h\) is local to G.

| Row | Index | \(p\) | \(q\) |
|---|---:|---:|---:|
| A | \(0\) | \(6m+2\) | \(8m+5\) |
| B | \(1\le i\le m-2\) | \(4m+3+i\) | \(8m+4-i\) |
| C | \(m-1\) | \(7m+4\) | \(7m+5\) |
| D | \(m\le i\le2m-1\) | \(4m+2+i\) | \(8m+3-i\) |
| F | \(2m\) | \(2m+2\) | \(6m+3\) |
| G | \(i=2m+1+h,\ 0\le h\le2m\) | \(h+1\) | \(4m+3-h\) |

The two G entry ranges are \([1,2m+1]\) and \([2m+3,4m+3]\), with the F left slot between them. The B and D left slots then cover \([4m+4,6m+1]\), followed by \(6m+2,6m+3\) on A and F. The D right slots are \([6m+4,7m+3]\). The C slots are \(7m+4,7m+5\), and the B right slots occupy \([7m+6,8m+3]\). The A right slot is \(8m+5\), leaving the required hook \(8m+4=2n\). The even gaps \(2,\ldots,4m+2\) are all on G, and the others give each odd gap from 1 through \(4m+1\) exactly once. Each supplied triple has differences \(g,n+p,n+q\), so together the rows yield the exact hooked edge inventory.

Start with rails \(0,12m+7\). Alternate shrinking right, then left, by the width difference between retained rows. The first move is right by two, which leaves \(3n=12m+6\) unused on the rails. Before the macro step there are no omissions. Let \(\beta=[m\text{ even}]\). On B the left rail is \(\lfloor i/2\rfloor\); on D it is \(\lfloor i/2\rfloor+\beta\). On F the rails are \(m+\beta,11m+5+\beta\). The F-to-G step shrinks right by \(2m\), leaving the right rail \(9m+5+\beta\). The host is G row \(h=j\), and it precedes all omissions. Its left rail is \(m+\beta+\lceil j/2\rceil\), so its low private label is
\[
 x=5m+\beta+2-a.
\]

## Omission parity and spine labels

Select \(k\) donor rows of G at distances
\[
 d_i=12\lfloor i/2\rfloor+d_0+3[i\text{ odd}],\qquad 0\le i<k,
\]
from its last row \(h=2m\). Both parameter conditions give \(12k\le m-5\) and \(j\le(2m+1)/3\). With \(0\le d_0\le5\), the largest distance is at most \(6k-1\), so the first omission has \(h\ge2m-6k+1>j\).

Choose \(d_0\equiv k-1\bmod2\). The largest distance is then even, so the earliest omitted row has even \(h\). Successive omitted G indices differ by three or nine and alternate parity. When an omitted row at \(h\) has \(v\) earlier omissions, the next retained row has compressed global index \(2m+1+h-v\). This index is odd, as \(h-v\) is always even. Hence every actual skip contributes its extra unit to a right move. An omitted last row contributes no move. The number of retained moves after G's first row is \(2m-k\), starting with L. Consequently the final left rail is
\[
 U=2m+\beta-\lfloor k/2\rfloor.
\]

A uses \(2m+3>U\). C uses the skipped label at its outgoing two-unit step. It is below the last left rail when that move is left, and above the smallest early right rail when that move is right. The latter label also lies below the initially skipped hook. F uses \(5m+\beta+1\). G uses the high private label on every retained row except the host, which uses \(x\). On B and D take a low if it exceeds \(U\) and differs from A's private. Otherwise take the high.

B's lowest candidate is \(4m+1-\lceil3(m-2)/2\rceil>2m+3\), so every B choice stays low. The low sequence decreases strictly across B and D, including across C. A forced D high equals \(8m+4+\beta+\lfloor3i/2\rfloor\); these highs strictly increase. The sum of its low and high is \(12m+5+2\beta-[i\text{ odd}]\). Since a switch requires a low at most \(2m+3\), every chosen D high is between \(10m+1+2\beta\) and \(11m+2+\beta\). These labels lie in the open macro right gap \((9m+5+\beta,11m+5+\beta)\) and use only the two residues
\[
 8m+4+\beta,\quad 8m+5+\beta\pmod3.
\]

Every G high equals \(L_h+4m+3+h\) and strictly increases with \(h\). It exceeds the final left rail and is below the final right rail: the remaining width decrease is at most \(2m-h\), while its gap is \(4m+2-2h>2m-h\). This remains true if a donor is the last G row. Thus G highs are above F's private and below the macro right gap. All other retained private choices either use C's reserved hole or lie below \(4m+2\), except the host and F. The host is strictly between \(4m+1\) and F's private, as established by the joint bounds below.

## The two donated chains

Start at the host's private \(x\). At donor \(i\), move to a new shared label by signed gap \(2+2d_i\), alternating signs. Give the row a private high equal to the smaller of its two shared labels plus its width \(6m+5+d_i\). The edge differences of this triangle are exactly its three bank differences.

For the positive-first chain, the shared labels and private highs at even and odd indices are
\[
\begin{aligned}
 x_{2u}&=x-6u,&x_{2u+1}&=x+18u+2+2d_0,\\
 b_{2u}&=x+6m+5+d_0+6u,&b_{2u+1}&=x+6m+2+d_0+6u.
\end{aligned}
\]
The shared labels, including both ends, lie in \([x-3k,x+9k+3]\). The parameter bounds put this entire interval strictly between \(4m+1\) and \(5m+\beta+1\). The new highs are greater than \(x+6m+1\) and at most \(x+6m+7+3k\). In particular they lie in the open macro right gap.

For the negative-first chain the streams are
\[
\begin{aligned}
 x_{2u}&=x+6u,&x_{2u+1}&=x-18u-2-2d_0,\\
 b_{2u}&=x+6m+3-d_0-6u,&b_{2u+1}&=x+6m+6-d_0-6u .
\end{aligned}
\]
The shared labels lie in \([x-9k-3,x+3k]\), again strictly between \(4m+1\) and \(5m+\beta+1\). The lowest possible high is at least \(x+6m+1-3k\). The upper parameter bound implies \(x\ge4m+\beta+6+9k\), so this high lies above \(9m+5+\beta\). Every high is at most \(x+6m+6\le11m+\beta+3\). This gives the same macro-gap separation.

In either chain the two streams of shared labels are internally distinct and separated on the two sides of \(x\). The highs interleave in steps of three and are distinct. Use the missing D-high residue \(8m+6+\beta\bmod3\), by taking
\[
 d_0 \equiv
 \begin{cases}
 2m+1+\beta-x\pmod3 &\text{for the positive-first chain},\\
 x-2m-\beta\pmod3 &\text{for the negative-first chain}.
 \end{cases}
\]
This congruence and the earlier parity condition uniquely select \(d_0\) in \(0,\ldots,5\). All new high labels thus avoid the early choices. The new shared labels lie between the final left and right rails and avoid the retained private labels except for \(x\). No new label can reach the hook \(3n\).

The alternating rails yield a spine with only successive triangle intersections. The last retained width remains positive even if the last bank row is used as a donor. The donor chain has just its consecutive intersections and meets the retained spine only at \(x\). There are \(2m+1+j\) spine rows before the host and \(2m-k-j\) after it. This verifies the claimed incidence at every admitted parameter, without a finite matching step.

## Shape count

The arm lengths are strictly decreasing as displayed, so their sorted values recover \(j\) and \(k\). There are \(4m^2/3+O(m)\) unordered triples of positive lengths summing to \(4m+1\). Indeed, the ordered count is \(\binom{4m}{2}\), and only \(O(m)\) ordered triples have a repeated entry.

For each fixed \(k\), the union of allowed \(a\)-intervals has length \(m-6k+O(1)\) through \(k=m/18+O(1)\). Afterward it has length \(2m-24k+O(1)\) through \(k=m/12+O(1)\). Passing from \(a\) to \(j\) multiplies these lengths by \(2/3\) up to an additive constant. There are therefore \(m^2/27+O(m)\) distinct shapes from the union. Their fraction of the whole three-arm class is
\[
 \frac1{36}+O(1/m).
\]
Retaining \(k\ge m/24\) gives a fraction \(11/1152+O(1/m)\), from the same sum with its initial interval removed. Every arm is then of length proportional to the order.

The simpler rectangle \(m\ge32(k+2)\), \(\lceil m/4\rceil\le j\le\lfloor m/2\rfloor\) lies in the positive-first range. In particular that rectangle needs no restriction on host parity.

## Replay

Run python -I -B -O check.py. The verifier checks each row's three actual edge differences against its slots, the exact whole-graph spectrum and hook, and the complete prescribed block-incidence tree. It checks every admissible parameter and direction for \(17\le m\le50\), plus end and middle controls in the counting ranges through \(m=513\). The two directions permit first distances \(d_0\in\{0,2,3,5\}\) and \(d_0\in\{1,2,4,5\}\), respectively. All eight direction and distance combinations occur in the replay. The completed run checked 2,010 constructions containing 1,023,096 triangles, including 323 cases that omitted the last G row, and rejected six invalid parameters. [Saved replay](replay.json)

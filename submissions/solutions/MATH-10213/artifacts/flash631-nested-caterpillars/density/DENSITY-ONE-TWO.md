# Density one for unrestricted cut-path cacti at order \(4m+2\)

Among all unlabelled triangular cacti of order \(4m+2\) whose cut vertices induce a path, let \(F_{4m+2}\) denote the fraction with an almost-graceful labeling in Rosa's sense. Then
\[
  F_{4m+2}=1-O(m^{-1}),\qquad
  \limsup_{m\to\infty}m(1-F_{4m+2})\le\frac{75}{8\pi}.
\]
There is no restriction on degrees or on the number of triangles at a joint. The new pairing changes three pairs of Hilton's table. Together with O'Keefe's table, it forces the possible collision on each end of the word into five fixed locations in each direction. [Earlier eight-layout lower bound](SIX-NORMALS-TWO.md) [Hilton's table](HILTON-WORDS.md) · [O'Keefe's earlier construction](OKEEFE-TWO.md)

## The replacement pairs

Start with Hilton's hooked order \(n=4m+2\) table and replace the pairs for gaps \(2m+3,\ 4m-1,\ 2\) by \((2m+1,4m+4),\ (2m+3,6m+2),\ (8m+3,8m+5)\), respectively. The old pairs for these gaps are \((6m+2,8m+5),\ (4m+4,8m+3),\ (2m+1,2m+3)\). Thus all six slots, all gaps and the hook at \(8m+4\) are preserved. The rows below are their resulting widths \(n+q\) and their gaps, in decreasing order of width.

| Row | Width | Gap |
|---|---:|---:|
| A | \(12m+7\) | 2 |
| Regular \(1\le i\le m-3\) | \(12m+5-i\) | \(4m-1-2i\) |
| C at \(i=m-2\) | \(11m+7\) | 1 |
| Regular \(m-1\le i\le2m-2\) | \(12m+4-i\) | \(4m-1-2i\) |
| B, F | \(10m+5,\ 10m+4\) | \(4m+1,\ 4m-1\) |
| K | \(8m+6\) | \(2m+3\) |
| Late \(0\le j\le2m-1\) | \(8m+5-j\) | \(4m+2-2j\) |

Fix a word \(w\) of length \(4m+1\) and normalize its center \(w_{2m}\) to R. If either neighbor also equals R, the earlier O'Keefe proof supplies a labeling in the appropriate direction outside an exponentially rare deviation event. Suppose the center is isolated with neighbors L. Write \(q_i=\#R[0,i)\), \(a=q_{2m}\). For this replacement pairing use the *complement* word \(v\) and nested intervals, so the central F-to-K move goes left. Let \(f=[v_0=\mathrm L]\), \(\beta=[v_{m-2}=\mathrm L]\). At F the left endpoint is \(u=a+2f+\beta\). The bonuses are the two extra units on the first move and the single extra unit leaving C.

At A use 2 when the first move goes left, or \(12m+5\) when it goes right. The first step of width three skips this label and also 1 or \(12m+6\), respectively. Reflect the finished labels about \(12m+7\) after a left first move to put the prescribed hole at \(12m+6\). Use the skipped label at the outgoing C step for its private vertex. On a regular row take \(L_i+g_i\) when at most \(u+2m-3\) and \(R_i-g_i\) otherwise. Use right privates at B, F and K, and left privates throughout the late rows.

In this normalization B to F and K to the first late row both go right. The B and F privates are \(u+6m+4,\ u+6m+5\). K uses \(u+8m+1\). The late low stream starts at \(u+6m\), strictly decreases, and ends four above the final left endpoint. The regular low and high streams are each strict, including across the unit row. The smallest early low exceeds \(u\), since it has gap three and at most two unit steps remain to F. This puts every selected regular low in the open interval before the first late left endpoint \(u+2m-2\).

Use the regularity condition \(|\#R-l/2|\le m/100\) for every interval of \(l\) letters. Uniform words violate it with exponentially small probability by a binomial tail bound and a union bound. It implies the prefix condition of the earlier O'Keefe proof in either direction. For all sufficiently large \(m\), on a regular word \(u=m+O(m/100)+O(1)\), and the last right endpoint is at least \(9.9m\), since the large central move goes left and the right moves in each half cost at most \(m+m/100+O(1)\). Any forced regular high has \(2i+a-q_i\le2m+O(1)\) since the width bonuses are at most three. Thus \(i<0.7m<m-2\) for large \(m\). Its high is \(8m+6+i+q_i+2f<9.1m\), well below every right endpoint and above all late lows and the B and F privates. A and C are protected: the skipped C point on the left is below \(u\), and a skipped C point on the right is above every selected private on the regular scale. All early and late privates are away from the first skipped labels. The only possible collision is between K and an early high.

## Two complementary integer walks

An early high equals K precisely if \(i+q_i=a+\beta-5\). It was selected only if \(2i+a-q_i\le2m+1-\beta\), hence \(3i\le2m-4\). O'Keefe's construction in this orientation can fail only if an early row \(h\) satisfies \(2h+(L_E-L_h)=2m\) and \(3h\le2m-1\). Here \(L_E-L_h=a-q_h+\beta_O\), with \(\beta_O=[w_m=\mathrm R]\), because the O'Keefe table is also using the complement. Thus simultaneous failure implies
\[
 i+q_i=a+\beta-5,\qquad
 2h-q_h=2m-a-\beta_O,\qquad
 3i\le2m-4,\quad 3h\le2m-1 .
\]
Both \(t+q_t\) and \(2t-q_t\) increase by at least one at each step, and they sum to \(3t\). Put \(k=\lfloor(2m-1)/3\rfloor\). Their values at \(i,h\) sum to at least \(2m-6\) and at most \(3k-(k-i)-(k-h)\). Therefore \(k-5\le i,h\le k\). The stronger bound on \(i\) gives \(i\le k-1\), so the traded table has at most five critical indices. For a given index the necessary event is
\[
 \#R[i,2m)+\beta=i+5 .
\]

Conditional on the normalized isolated center, the final letter of this suffix is L. Its length \(l=2m-i\) is \(4m/3+O(1)\). The distinct bonus letter at \(m-2\) is inside it. Its fair value selects a target \(i+5\) or \(i+3\) for the count on the other \(l-2\) independent letters. Thus one suffix has probability at most the largest mass of \(\mathrm{Binomial}(l-2,1/2)\), or \((1+o(1))\sqrt{3/(2\pi m)}\). Reversal gives an independent necessary event on the other side of the center. There are five indices on each side and the center is isolated with probability \(1/4\). Squaring the one-side bound and multiplying by \(1/4\) gives \(75/(8\pi m)\) to leading order. The exponentially small word-to-unlabelled correction follows from the reversal count. [Uniform graph-shape measure](README.md#the-underlying-counting-measure)

The [replay](density_one_two.py) checks the pair inventory at 257 orders, exhausts 17,408 small oriented words, and constructs both tables literally on a separate set of 384 inputs. Among these larger inputs 151 were successful only with the original table and 71 only with the new one. Both tables failed on 53 inputs; the inputs include nearly alternating controls selected to stress the critical window. All 96 large controls that met the regularity condition had precisely the predicted types of failure. The limiting result follows from the indexed events above; the literal checks do not assume finite coverage.

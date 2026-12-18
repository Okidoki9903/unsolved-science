# Late sites, both end joints, and coincident joints

Write $n=4s-1$. Start with the pure snake on $n-2$ triangles and add one triangle at each of two prescribed joints, allowing the same choice twice. The $n-3=4s-4$ joints of the snake are numbered from zero. Our labels belong to $[0,3n+1]\setminus\{3n\}$ and produce the differences $[1,3n-1]\cup\{3n+1\}$. All constructions use [O'Keefe's hooked pairing](https://doi.org/10.7146/math.scand.a-10624). The decreasing-width rows A, B, H, F, late, C and their gaps are in the [pure-snake proof](README.md#why-the-two-pass-test-is-complete-for-a-recipe).

The order of triangle intersections gives a word of left and right endpoint moves, alternating except for the extra copies at the selected joints. A run of length $h$ means the same joint is shared across $h$ moves and belongs to $h+1$ triangles. For sites $a\le b$ starting the word with R, the ordinary alternating word is reversed in sign on the half-open interval of move indices $[a+1,b+2)$. Prefix left counts therefore differ from the alternating counts by zero or one unit. After that interval the difference is constant, with value $\delta=0$ for even interval length, $+1$ for odd length starting at an even index, and $-1$ for odd length starting at an odd index.

## Two sites in the late part

Suppose $s\ge6$ and $2s-1\le a\le b\le4s-6$, after reflecting the snake if necessary. The early A, B and H intervals are unchanged. Neither repeat changes the large left move after H. The deviations in the late intervals end before the last late row.

For $\delta\ge0$, and for $\delta=-1$ with $s\equiv1\pmod3$, omit F and keep the remaining intervals. In B use $L+g$ if at most $3s-1$ and unequal to $2s+\delta$, otherwise use $R-g$. Use right tips $8s-1,7s-1$ at A and H, and left tips on every late row and C. The last late row has left endpoint $4s-2+\delta$ and right endpoint $10s-1+\delta$. It shares its left endpoint with C. The last two triangles are

$$C=(4s-2+\delta,4s-1+\delta,9s-2+\delta),\qquad
F=(2s+\delta,4s-1+\delta,10s-2+\delta).$$

The late left endpoints increase to $4s-2+\delta$. Their tips strictly decrease from $7s-3$ to $4s+1+\delta$, since each unit width decrease lowers the gap by at least two. These tips avoid the endpoints, the special rows and the early choices. As in the pure case, the early high tips forced by $L+g>3s-1$ lie in $[8s,9s-3]$. When $\delta=-1$, the only extra check is the label $9s-3$ at C. Equality would require $\lfloor3i/2\rfloor=s-2$, which has the missing residue two when $s\equiv1$. The extra high tip, if an early left tip equals $2s+\delta$, has value $10s-3-\delta-(i\bmod2)$. For $\delta\ge0$ it lies above C's right endpoint and below F's high label. For $\delta=-1$ its equality would require $\lceil3i/2\rceil=2s-1$, whose residue one is absent when $s\equiv1$.

For $\delta=-1$ with $s\equiv0$ or $2\pmod3$, instead omit C. Keep right tips at A, H and F, left tips on the late rows, and the left tip in each B row when it is at most $3s-2$. The left rail jumps to $3s-1$ at F. The last late row has left endpoint $4s-4$ and private tip $4s-1$. Append $C=(4s-1,4s,9s-1)$. The last unit move before C is R, so the previous late tip is $4s+1$ and the new label $4s$ is fresh. F's tip is $9s-2$. An early high choice can equal this value only if $\lfloor3i/2\rfloor=s-1$ and $\lceil3i/2\rceil\le s-1$. This forces even $i$ and $s\equiv1$, excluded in this case. The high early choices therefore stay below both F and C. The late tips decrease from $7s-4$ to $4s-1$ and avoid all rails and other fixed tips.

In both versions the appended triangle meets the preceding block at its private tip. This uses the required nonrepeated last move. The two prescribed repeated moves remain in the retained part. [Literal replay](families.py)

## A pendant at each end joint

Use the alternating pure prefix A, B, H, late, omitting F and C. Attach F at the first joint zero with labels $(0,2s-1,8s-2)$, and C at the last joint with labels $(5s-1,5s,10s-1)$. Use the A tip $4s-1$ and the H tip $7s-1$. In B choose the left tip when it is at most $3s-1$ and differs from $2s-1$. The extra forced B high tip from omitting $2s-1$ is $10s-2-(i\bmod2)$, below the late right rail. Use the late left tips except where they equal $5s-1$ or $5s$. Both values can occur only for $j\ge s$. At $j=2k$, the left and right tips there are $7s-4-3k$ and $7s+3k$. At $j=2k+1$, they are $7s-5-3k$ and $7s+2+3k$.

For $s\equiv0$ the sole alternate tip is $9s-3$, obtained because the left tip $5s-1$ occurs on an even row. It is missed by the early chosen high stream, since equality would require $\lfloor3i/2\rfloor=s-2$ with $i$ odd and $\lceil3i/2\rceil\le s-2$. For $s\equiv1$ the left tip $5s$ occurs on an odd row and again the alternate tip is $9s-3$. This time the value requires the missing floor residue two. For $s\equiv2$ the two alternate tips are $9s-2,9s-4$. The first exceeds all ordinary early high choices. The second would require $\lfloor3i/2\rfloor=s-3$ of residue two. All late right rails are at least $10s-1$, and the smaller left rails are at most $4s-2$, so the alternatives are fresh. The two appended pendants repeat the first and last joints once each. [Literal replay](families.py)

## Both pendants at one joint

The late-part result with $a=b$, and its reflection, covers every joint except the end type and the central type. For $s\ge8$ use the formulas below for those types.

At the end, use the pure alternating prefix A, B, H, late again, appending both F and C to the last joint. They have labels $(2s+1,4s,10s-1)$ and $(5s-1,10s-2,10s-1)$. Use A and H tips $8s-1,7s-1$, the B left tip when it is at most $3s-1$ and unequal to $2s+1$, and the late left tip unless it equals $5s-1$. The extra B high tip if it excludes $2s+1$ is at most $10s-4$ and at least $10s-5$, between the ordinary B high choices and C's high extra label. The same computation as for the two-end case shows that the late alternate tip is $9s-3$ for $s\equiv0$ or $9s-2$ for $s\equiv2$, with no alternate needed for $s\equiv1$. This is a run of three moves at the last joint.

For the central type, omit both H and F and take A, B and the late rows in decreasing width with the alternating endpoint moves starting R. Attach H and F between the last B and the first regular late row at their shared vertex $s-1$. Use

$$H=(s-1,5s-3,11s-3),\qquad F=(s-1,7s-2,9s-3).$$

The early intervals remain unchanged. A uses private label $4s-1$. The late intervals have

$$L_j=s-1+\lfloor j/2\rfloor,\qquad R_j=9s-4-\lfloor(j-1)/2\rfloor.$$

Use the late right tip except at $7s-2$ and, for $s\equiv1$, at the penultimate late row. The usual right tips strictly increase from $5s-1$ through $8s-5$. The right tip $7s-2$ can occur only for $j\ge s$. The two parities give $5s+3k$ and $5s+3k+1$, respectively. This means its alternate left tip is $3s-3$ when $s\equiv0$ or $3s-2$ when $s\equiv1$, and there is no such collision when $s\equiv2$. Neither alternate occurs as a B left tip in its indicated residue, since the required ceiling residue would be one. Similarly, when $s\equiv1$ the penultimate late left alternative $2s+2$ does not occur as a B left tip.

For $s\equiv0$ or $2$, finish with nested C having labels $(3s-2,8s-3,8s-2)$. For $s\equiv1$, finish with $C=(3s-5,8s-6,8s-5)$, attached at the last late private vertex. The penultimate flip above clears $8s-6$. The label $3s-5$ misses all B left tips since $\lceil3i/2\rceil=s+3$ is impossible in this residue. It differs from the new late label $2s+2$ for $s\ge8$.

In B use the left tip above $2s-3$ unless it equals the nested C endpoint $3s-2$. A B fallback forced by $L+g\le2s-3$ lies in $[10s-1,11s-4]$, which avoids all new caps and endpoint rails. A B fallback forced by $L+g=3s-2$ is $9s-1$ for $s\equiv0$ or $9s-2$ for $s\equiv2$. Both avoid the latest right rail and the F label $9s-3$. All other choices lie in the separated intervals just listed. The anchor $s-1$ in H and F is shared with the two adjacent core triangles, giving exactly the required central run of length three. [Literal replay](families.py)

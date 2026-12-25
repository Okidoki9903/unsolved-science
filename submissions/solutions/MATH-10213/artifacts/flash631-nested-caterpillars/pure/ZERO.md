# A Skolem construction for every pure triangular snake of order 4m

For $m\ge3$, take the pairs of Skolem's Theorem 2, p. 58, at order $n=4m$. A pair $(p,q)$ gives width $w=n+q$ and short gap $g=q-p$. Use the following rows, ordered by decreasing width. [Skolem, 1957](https://www.mscand.dk/article/viewFile/10490/8511#page=2)

| Part | Width $w$ | Gap $g$ | Index |
|---|---|---|---|
| Early | $12m-j$ | $4m-2j$ | $0\le j<2m$ |
| First exception | $10m$ | $4m-1$ | |
| Second exception | $8m-1$ | $2m-1$ | |
| Late | $8m-1-a$ | $4m-1-2a$ | $1\le a<m$ |
| Late, continued | $7m-1-b$ | $2m-3-2b$ | $0\le b\le m-3$ |
| Terminal | $5m+1$ | $1$ | |

Start at $[0,12m]$. Until the terminal row, shrink the left and right endpoints alternately to attain the listed widths, beginning with the left. The first exception has endpoints $[m,11m]$. A step of size $2m+1$ gives $[3m+1,11m]$ on the second exception. The late run finishes at $[4m-1,10m+1]$ with gap three. Left endpoints therefore lie in $[0,m]\cup[3m+1,4m-1]$, and every right endpoint is at least $10m+1$.

On the early rows use $L+g$ if it is at most $3m$, and $R-g$ otherwise. The possible left labels decrease strictly to $m+2$. The right labels increase, start at $8m$, and are at most $9m$ when used: here $L+R\le12m+1$ and $L+g\ge3m+1$. Use $R-g$ on both exceptions, giving $7m+1$ and $9m+1$. On every late row use $L+g$. These values decrease strictly from $7m-2$ to $4m+2$, because the gaps decrease by at least two and the left endpoint increases by at most one. The third-label intervals are disjoint from one another and from the endpoints.

The terminal triangle has labels $(4m+2,4m+3,9m+3)$. Its first label is the private vertex of the preceding triangle. The last move in the late run is right, so the preceding late row also has $L=4m-1$. Its gap is at least five. Thus the last late private label is $4m+2$ and the preceding one is at least $4m+4$, leaving $4m+3$ free. The other new label $9m+3$ lies above all third labels and below all earlier right endpoints. This attachment preserves the pure block path. Each triangle contributes the three differences $g,w-g,w$, which exhaust $1,\ldots,3n$ by the Skolem pairing. The order-four and order-eight examples in the checker have the same pairing property and complete the proof. [Exact checker](check.py)

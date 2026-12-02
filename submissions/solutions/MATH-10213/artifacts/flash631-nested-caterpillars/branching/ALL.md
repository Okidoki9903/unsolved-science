# Degree-four graceful cacti with many branch triangles at every large order

For every order $n\ge1680$, there are at least $2^{n/168-6}$ nonisomorphic triangular cacti of maximum degree four, each with more than $n/168-6$ triangles containing three cut vertices. They are graceful for $n\equiv0,1\pmod4$ and almost graceful for $n\equiv2,3\pmod4$, with missing vertex label $3n$ and edge spectrum $[1,3n-1]\cup\{3n+1\}$. They consist of a triangular snake with one extra triangle attached at the private vertex of each of a freely chosen collection of sites in prescribed slots.

The residue-zero construction and the proof that the slots give different underlying graphs are in [BULK.md](ZERO.md). The same proof of distinctness applies below. All chosen sites belong to the first half of the snake, and the block graph recovers them up to reversal. The other three residues use the same basic rule. Reserve the early left tip as the attachment vertex and place both new labels in a separate band. Within each column the new labels decrease in host order. The two columns have distinct residues modulo two or four.

## Residues one and two

Write $n=4m+r$, $r=1,2$, and assume $m\ge64$. Choose $2\le k\le m/16$ and $k$ host positions with spacing at least two in $[2k+2,\lfloor m/2\rfloor]$. Use the reversed Bang pairing for $r=1$ and Hilton's hooked pairing for $r=2$, each listed in decreasing width. Omit the late rows at depths $d=1,3,\ldots,2k-1$, counting backward from the bottom with depth one for the last row. For those depths the cap gap is $2d$, and the width is $c+d$, with $c=6m+2$ for $r=1$ and $c=6m+4$ for $r=2$. [Reversed Bang table](../private/ONE.md) · [Hilton, 1969](https://doi.org/10.7146/math.scand.a-10931) · [Hilton pairing table](../private/hooked-recipes.py)

Move the right and left endpoints alternately, keeping the ordered residual widths. Here $e=m\bmod2$ for $r=1$, and $e=1-(m\bmod2)$ for $r=2$. The early regular rows have the following tips, with $i$ the original zero-based row index. Exclude the listed unit row from these formulas, and omit A from the early regular rows for $r=2$.

| Quantity | $r=1$ | $r=2$ |
|---|---|---|
| Early regular range | $0\le i\le 2m-2$, $i\ne m$ | $1\le i\le 2m-1$, $i\ne m-1$ |
| Left tip $x_i$ | $4m-1-\lceil3i/2\rceil+e\,\mathbf1_{i>m}$ | $4m+1-\lceil3i/2\rceil+e\,\mathbf1_{i\ge m}$ |
| Right tip $y_i$ | $8m+4+\lfloor3i/2\rfloor-(1-e)\mathbf1_{i>m}$ | $8m+5+\lfloor3i/2\rfloor-(1-e)\mathbf1_{i\ge m}$ |
| Smallest early right endpoint | $11m+2+e$ | $11m+5+e$ |
| First late interval | $[m+e,9m+2+e]$ | $[m+e,9m+5+e]$ |
| First late right tip | $5m+2+e$ | $5m+3+e$ |

The unit row is followed by a width drop of two. Its tip is the skipped label on the side that shrinks next, left when $e=1$ and right when $e=0$. If it is on the left it lies within the early left band. If it is on the right it lies strictly above the smallest early right endpoint. Fix the other special tips as follows. For $r=1$, the large-gap row and the next middle row have tips $5m+e$ and $9m+3+e$. For $r=2$, the first row and the last row before the late interval have tips $2m+3$ and $5m+1+e$. These values follow by adding the gap to the left endpoint, except for the residue-one middle row, which takes its right tip.

All late rows take their right tips. Among consecutive retained late rows the gap decreases by twice the decrease in width. Thus the right tips increase strictly regardless of which endpoint moves. They lie below the last right endpoint and above $5m$. The right endpoint at the last retained row is at least $7m+4$, as its width is at least $6m+4$ and its left endpoint is at least $m$.

The maximum left endpoint is at most $2m+e$. For $r=1$, the last unaffected late index is $j=2m-2k$ and its left endpoint is $2m+e-k$. The $k-1$ subsequent width drops have size two and the first moves the left endpoint. Their total left movement is $2\lceil(k-1)/2\rceil\le k$. For $r=2$, the last unaffected late index is $2m-2k+1$ with left endpoint $2m+e-k+1$. The first of the $k-1$ size-two drops moves the right endpoint, so total left movement is $2\lfloor(k-1)/2\rfloor\le k-1$. This proves the bound in both residues. It places the special tip $2m+3$ in residue two above all left endpoints. The other special tips are outside the late endpoint and tip ranges by the displayed bounds and their positions relative to the first late right tip and endpoint.

Use the early left tip unless it coincides with an endpoint or fixed tip. A blocked left tip is at most $2m+e$ for $r=1$ and at most $2m+3$ for $r=2$. It occurs after the unit row, since the early regular tips before it are larger than these bounds. The table gives $y_i\ge10m+1$ at each such row. The right tips $y_i$ are less than the smallest early right endpoint, so those choices avoid the entire endpoint set. They avoid the special and late tips, which are either lower or, for the right unit tip, in the early right endpoint band. The two early sequences are strictly monotone with disjoint ranges.

At a host $i$, use its left tip $x_i$, where the indicator in the table is zero. Such a tip is greater than $3m$. Attach its cap at

$$\{x_i,\ x_i+c-d,\ x_i+c+d\}.$$

Require that $x_i-d$ be constant modulo four as $i$ ranges over the hosts in increasing order, with depths assigned in increasing order. The two high labels differ by $2d\equiv2\pmod4$, giving distinct column residues. Their columns are strictly decreasing because the anchor drops by at least three and successive depths differ by two. Both columns lie above $9m+6$, since $i\le m/2$ and $2k\le m/8$. The largest high label is at the first host and is at most $10m+3-3k<10m+1$, using $i\ge2k+2$. Thus the caps avoid the endpoints, the special tips and the early fallback tips, as well as one another. In residue two the initial width decrease skips the vertex label $3n$.

For $k=\lfloor m/28\rfloor$, use the two sites with offsets zero and eight in each slot starting at $2k+2+12j$, $0\le j<k$. Both choices give the same anchor residue modulo four. The anchor decreases by 18 between slot starts and the depth increases by two, so all $x_i-d$ have the same residue. The last site is at most $14k-2\le m/2$. This gives $2^k$ different graphs at every such order.

## Residue three

Write $n=4s-1$ and assume $s\ge64$. Choose $k=2h$ with $4\le k\le s/16$ and $h\equiv s\pmod3$. Hosts lie in $[\lceil3s/2\rceil,\lfloor5s/3\rfloor]$ and have spacing at least two. Use O'Keefe's hooked pairing. From the nested core withhold its row F and the $k$ regular rows preceding the exceptional last row C. Reattach F at C's private tip so the core remains a snake. The $k$ withheld regular rows are the new branch pendants. [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [Table and pure-snake construction](../pure/THREE.md)

Start at $[0,12s-2]$ and shrink right then left alternately. The initial row and H have fixed right tips $8s-1$ and $7s-1$. In the early B rows, $1\le i\le2s-2$, the candidates are

$$x_i=4s-2-\lceil3i/2\rceil,\qquad y_i=8s-1+\lfloor3i/2\rfloor.$$

Following H, the remaining regular late rows are indexed by $1\le j\le 2s-3-k$. Their endpoints are $3s+\lfloor(j-1)/2\rfloor$ and $11s-3-\lfloor j/2\rfloor$. Take all their left tips. These decrease strictly from $7s-3$ to $4s+1+3h$, lying above the left endpoint band and below the right endpoint bands and the two fixed tips. The last nested row and the postponed F triangle are

$$C=(4s-2-h,\ 4s-1-h,\ 9s-2-h),\qquad
F=(2s-h,\ 4s-1-h,\ 10s-2-h).$$

C shares its first label with the preceding regular row, and F shares only the middle label of C with the core. The low label $2s-h$ on F lies between the two left endpoint bands, $[0,s-1]$ and $[3s,4s-2-h]$. The high label $10s-2-h$ is below the least ordinary late right endpoint $10s-1+h$ and above the right endpoint of C. All of these labels avoid the fixed tips in the nested rows.

In a B row use the left tip if it is fresh relative to all endpoints and the fixed and postponed labels. Since $s+1\le x_i\le4s-4$, a blocked left tip is either at least $3s$ or it equals $2s-h$ from F. In the first case the fallback right tip is between $8s$ and $9s-3$. It avoids C's right endpoint, since $(9s-2-h)-(8s-1)=s-1-h\equiv2\pmod3$ and $\lfloor3i/2\rfloor$ is zero or one modulo three. In the second case the fallback lies in $[10s-4+h,10s-3+h]$, strictly between the largest label of F and the least late right endpoint because $h\ge2$. No fallback collides with any other chosen tip or endpoint.

Every prescribed host has a fresh left tip. Assign increasing depths $d=1,\ldots,k$ to hosts in order. The omitted row at depth $d$ has width $6s+d$ and gap $1+2d$. Its cap labels are

$$\{x_i,\ x_i+6s-1-d,\ x_i+6s+d\}.$$

Both high columns lie strictly between $7s-1$ and $8s-1$, since $3s/2\le i\le5s/3$, $k\le s/16$, and $s\ge64$. They miss the exceptional fixed labels and all fallbacks. Impose the condition that $x_i-d$ has constant parity across the hosts. The two columns then have opposite parities and each decreases strictly by the spacing condition. The first endpoint move skips $3n=12s-3$. The fresh tips, exact cap differences and original pair inventory give the required almost-graceful labeling.

For $s\ge420$, choose the largest $k\le s/42$ with $k$ even and $h\equiv s\pmod3$. This gives $k\ge4$ and $k>s/42-6$. Use slots spaced by six, starting at the least multiple of six at least $\lceil3s/2\rceil$, with offsets zero and one in every slot. Their anchors alternate in parity, and their last site lies at or below $\lfloor5s/3\rfloor$. This gives $2^k$ different graphs. Combining all four residues establishes the stated count at every $n\ge1680$.

## Replay

Run `python -I -B -O check_bulk.py` in this directory. The standard-library checker reconstructs the paired rows and the full edge spectrum, checks the prescribed block path and attachments, and recovers the slot choices independently from the block tree. [Checker](check_bulk.py) · [Verification record](../verification.json)

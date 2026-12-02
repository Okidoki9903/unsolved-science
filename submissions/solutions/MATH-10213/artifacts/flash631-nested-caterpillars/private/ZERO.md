# A pendant triangle at the private vertex of a triangular snake

Let the final order count all triangles, including the pendant. Start with a pure snake of order $4m-1$ and attach one triangle at a vertex occurring in just one specified snake block. Number the snake blocks from zero, and let $i$ be the smaller of the distances from the two end blocks.

**For every $m\ge1$ and every choice of attachment site, the resulting order-$4m$ graph is graceful.** The proof gives direct formulas for $m\ge12$ and exact small witnesses for $1\le m\le11$.

Every labeling in this construction has maximum graph degree four. When the chosen snake block is internal, it contains three cut vertices and the other snake blocks have at most two. The degree-four family concerns attachment at a private vertex. Attaching a triangle at an existing joint creates a degree-six cut vertex. [The decorated-snake question in Alkasasbeh's thesis, Chapter 5, Problem 2](https://files01.core.ac.uk/download/491343147.pdf#page=143)

## The ordinary snake without its last triangle

Use the ordinary Skolem pairing of order $4m$, with pair $(a,b)$ supplying the differences $b-a,4m+a,4m+b$. Order the pairs by decreasing $b$. Hold back the final width $5m+1$ and gap $1$ for the pendant. The remaining widths give nested intervals, starting at $[0,12m]$ and alternately moving one endpoint inward, beginning on the left. A triangle of width $w$ and gap $g$ uses its interval endpoints $L,R$ and one private label $L+g$ or $R-g$. [Skolem, 1957, Theorem 2](https://doi.org/10.7146/math.scand.a-10490)

| Rows | Width $w$ | Gap $g$ | Index |
|---|---:|---:|---|
| Early | $12m-i$ | $4m-2i$ | $0\le i\le 2m-1$ |
| First exception | $10m$ | $4m-1$ | |
| Second exception | $8m-1$ | $2m-1$ | |
| Late, first part | $8m-1-j$ | $4m-1-2j$ | $1\le j\le m-1$ |
| Late, second part | $8m-1-j$ | $4m-3-2j$ | $m\le j\le2m-3$ |

The early row $i$ has $L=\lceil i/2\rceil$ and $R=12m-\lfloor i/2\rfloor$. Its candidate private labels are $4m-\lfloor3i/2\rfloor$ and $8m+\lceil3i/2\rceil$. Use the left choice if it is at most $3m$, and the right choice otherwise. The first exception has endpoints $[m,11m]$ and private label $7m+1$. The second has endpoints $[3m+1,11m]$ and private label $9m+1$. The left alternatives for these exceptions are $5m-1$ and $5m$, respectively.

In the late run $L=3m+1+\lfloor j/2\rfloor$ and $R=11m-\lceil j/2\rceil$. The left and right candidates are

| Range | Left candidate | Right candidate |
|---|---:|---:|
| $1\le j\le m-1$ | $7m-\lceil3j/2\rceil$ | $7m+1+\lfloor3j/2\rfloor$ |
| $m\le j\le2m-3$ | $7m-2-\lceil3j/2\rceil$ | $7m+3+\lfloor3j/2\rfloor$ |

The default late privates are the left candidates. They decrease strictly in $[4m+2,7m-2]$. The early left choices are in $[m+2,3m]$, and the early right choices are in $[8m,9m]$. These ranges and the two exceptions are disjoint from all endpoints: the left endpoints lie in $[0,m]\cup[3m+1,4m-1]$ and the right endpoints are at least $10m+1$. All private labels are therefore distinct and never occur among the endpoints. Each core block meets its neighbors at different endpoints. Changing a private label to an unused alternative keeps these incidences and its three edge differences.

## Attaching at an early left private

At row $i$, write $p=4m-\lfloor3i/2\rfloor$ for a chosen left private. If $2m+2\le p\le3m-2$, take the pendant $(p,p+5m,p+5m+1)$. The added values lie between the first exception and the early right choices, from $7m+2$ through $8m-1$. The same triangle works for $p=3m-1$ or $3m$ after changing the first row's private from $8m$ to $4m$. All other early right choices are at least $8m+2$.

For $p=2m$ or $2m+1$, the same pendant requires the label $7m+1$. Move the first exception to $5m-1$. If this label occurs in the late run, its row lies in the second part and satisfies $\lceil3j/2\rceil=2m-1$. Move that row to its right alternative, $9m+2$ if $j$ is even and $9m+1$ if $j$ is odd. The latter occurs only when $m\equiv0\pmod3$, and then we move the second exception to $5m$. That label is free because $\lceil3j'/2\rceil=2m-2$ is impossible modulo three. The new high labels are below $10m+1$ and exceed the early right choices.

For $p\le2m-1$, use the triangle $(p-1,p,p+5m)$ if $i$ is odd and $(p,p+1,p+5m+1)$ otherwise. The neighbor $p-1$ or $p+1$ falls in a gap of size two in the early left sequence, whose values are $4m-\lfloor3i/2\rfloor$. It is above $m$ and below every other region. The new high label lies in $[6m+2,7m]$. If it is occupied, the collision is in the first part of the late run. Move that late private to its right option. Its $\lceil3j/2\rceil$ is at most $m-2$, so its new value lies in $[7m+2,8m-1]$, which is unused.

## Attaching near the opposite end

For an early row $i$ whose left candidate exceeds $3m$, use the reflected block position. It lies at late index $j=2m-3-i$ in the second part. If its private $p$ is at most $5m-1$, use $(p,p+5m,p+5m+1)$. Its new labels lie in the free interval $[9m+2,10m]$. This condition is equivalent to $j>(4m-4)/3$.

The remaining cases are listed below. The relation $\lfloor3i/2\rfloor<m$ selects the early right choices, and together with $j\le(4m-4)/3$ gives precisely these rows. Within the table, a move of the second exception refers to substituting its left alternative $5m$.

| $m$ | $i$ | Late $j$ | Repair and pendant |
|---|---:|---:|---|
| $3k$ | $2k-1$ | $4k-2$ | Move the host to $9m$, move the second exception, and attach $(4m,9m,9m+1)$. |
| $3k+1$ | $2k-1$ | $4k$ | Move the host from $5m$ to $9m+1$, move the second exception to the vacated $5m$, and attach $(4m,4m+1,9m+1)$. |
| $3k+1$ | $2k$ | $4k-1$ | Use the construction below. |
| $3k+2$ | $2k$ | $4k+1$ | Keep host $5m$. Move the next late private from $5m-1$ to $9m+2$, and attach $(5m-1,5m,10m)$. |
| $3k+2$ | $2k+1$ | $4k$ | Use the construction below. |

In the first repair, the early right maximum is $9m-1$ and $5m$ is unused by the modulo-three check above. The second repair exchanges distinct existing labels before adding $4m,4m+1$, which are in the gap between the highest left endpoint and lowest late private. The last repair uses the displayed late right formula at $j+1$. All additional labels in the table avoid the endpoint ranges.

Every pendant in these cases has the three withheld differences $1,5m,5m+1$ and meets precisely the specified core private.

## The two remaining distances

Keep the width $5m+1$ and gap one as the last core row. Now alternate from the right and withhold a different single late row with index $J$. In the following table the pendant meets the first listed label, the early row's left private at the specified distance.

| $m$ | Chosen site | Withheld late index $J$ | Pendant |
|---|---:|---:|---|
| $3k+1$ | $2k$ | $2m-7$ | $(3m+1,3m+12,9m+7)$ |
| $3k+2$ | $2k+1$ | $4k$ | $(3m,3m+4k+5,3m+20k+15)$ |

In each row of the table, $J$ lies in the second part of the late run. The removed row has width $8m-1-J$ and gap $4m-3-2J$. Those are the width and smallest difference of the displayed pendant, respectively.

The early intervals have $L=\lfloor i/2\rfloor$ and $R=12m-\lceil i/2\rceil$. The two exceptions now have endpoints $[m,11m]$ and $[m,9m-1]$. In the late run before $J$, the endpoints are $L=m+\lceil j/2\rceil$ and $R=9m-1-\lfloor j/2\rfloor$. Omitting $J$ makes the next move of size two. When $J=2m-7$ is odd, for $j>J$ the endpoints are $L=m+1+\lfloor j/2\rfloor$ and $R=9m-\lceil j/2\rceil$. When $J=4k$ is even, for $j>J$ they are $L=m+\lfloor j/2\rfloor$ and $R=9m-1-\lceil j/2\rceil$.

Thus the left endpoints are at most $2m-1$ before the final row, whose left endpoint is $3m$ for $m\equiv1$ and $3m-1$ for $m\equiv2$. In the second case the bound before the final row improves to $2m-2$. The right endpoints all lie at or above $11m$, or in $[8m+1,9m-1]$ for $m\equiv1$ and $[8m,9m-1]$ for $m\equiv2$. The smallest right endpoint is the final one.

Use the right private on every remaining late row. These values increase strictly because the gap decreases by at least two on unit moves and by at least four on the move skipping $J$. They range from $5m+2$ through $8m-2$ or $8m-3$, respectively. The final row's private is its right endpoint minus one, namely $8m$ or $8m-1$. Give the first exception the left private $5m-1$.

For $m\equiv1$ give the second exception the left private $3m-1$. For $m\equiv2$ give it the right private $7m$. In the second case $7m$ cannot occur among the late right choices. Before the omission, the first part would require $\lceil3j/2\rceil=2m$, outside its range. In the second part before the omission it would require $\lceil3j/2\rceil=2m-2$, whose sole solution is $j=4k+1>J$. After the omission it would require $\lfloor3j/2\rfloor=2m-2\equiv2\pmod3$, which is impossible.

In the early rows take the left label $p=4m-\lceil3i/2\rceil$ if it is unused by an endpoint, the new pendant labels or the second exception. Otherwise use the right label $q=8m+\lfloor3i/2\rfloor$. The early left candidates decrease strictly and the right candidates increase strictly. Both are in disjoint ranges. The two new pendant labels are fresh relative to the endpoint and late ranges. The smaller new label cannot equal any early left candidate. For $m\equiv1$ an equality would require $\lceil3i/2\rceil=m-12\equiv1\pmod3$. For $m\equiv2$ that pendant label is greater than $4m$.

If an early left candidate meets one of the small endpoints, then $p\le2m-1$ and $q\ge10m$, since $p+q$ is $12m$ or $12m-1$. In that case $q\le11m-2$, below the early right endpoints and above the new pendant labels. For $m\equiv1$, the final left endpoint $3m$ cannot equal an early left candidate by the same remainder test, and the candidate $3m-1$ used by the second exception has right alternative $9m$. For $m\equiv2$, the final left endpoint $3m-1$ has right alternative $9m+1$. Both alternatives are in the gap above $9m-1$ and avoid the larger pendant label. All selected early right labels therefore avoid the final private, which is at most $8m$. The host's left private is $3m+1$ or $3m$ as needed. This completes both remaining distances.

For all cases the core has a block path and the pendant meets precisely the specified core private. The full edge spectrum and required label range follow from the Skolem partition and the proved disjointness. Reversing the order of the snake blocks exchanges the two sites at a given distance $i$.

## Replays

Run `python -I -B -O ordinary.py` to check every distance at each multiple of four from 4 through 320, including the end cases. The compact small certificates store a withheld row, the endpoint direction and shift, the actual host, the private sides and the pendant labels. [Explicit checker](ordinary.py) · [Small certificates](small-ordinary.json) · [Verification record](../verification.json)

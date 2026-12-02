# Many prescribed branch triangles at degree four

Let $n=4m$, $m\ge32$, and let $k=2h$ satisfy $2\le k\le m/8$ and $h\equiv 2m\pmod3$. Start with a triangular snake on $n-k$ blocks, numbered from zero. Choose any $k$ sites

$$
k\le i_1<i_2<\cdots<i_k\le\lfloor m/2\rfloor,\qquad i_{d+1}-i_d\ge2.
$$

Require the numbers $x_i=4m-\lceil 3i/2\rceil$ at the chosen sites to alternate in parity. Then a graph obtained by attaching one triangle at the private vertex of each chosen block has a graceful labeling. The $k$ host triangles each have three cut vertices. The maximum vertex degree is four.

## Edge inventory and core intervals

Use the ordinary Skolem pairing for $4m$ in decreasing order of the right position $q$. For a pair $(p,q)$, write $w=n+q$ and $g=q-p$. A triangle on interval $[L,R]$ with width $w$ and tip $L+g$ or $R-g$ has edge differences $g,w-g,w$. The pair inventory supplies every difference in $[1,3n]$ once. The table employed here is the one in the ordinary private-pendant proof. [Skolem, 1957](https://doi.org/10.7146/math.scand.a-10490) · [Pairing rows](../private/ordinary.py)

Keep the exceptional last row $(w,g)=(5m+1,1)$. Withhold the $k$ preceding rows, where depth $d=1,\ldots,k$ counts backward from the exceptional row. Their widths and gaps are

$$
w_d=6m+1+d,\qquad g_d=1+2d,\qquad w_d-g_d=6m-d.
$$

Arrange the remaining rows in their original order. Start with $[0,12m]$ and alternately shrink the right and left endpoints to reach each successive width. For the first $2m$ rows $i=0,\ldots,2m-1$, the two choices of tip are

$$
x_i=4m-\lceil3i/2\rceil,\qquad y_i=8m+\lfloor3i/2\rfloor.
$$

At the next two rows the intervals are $[m,11m]$ and $[m,9m-1]$. Take the left tips $5m-1$ and $3m-1$, respectively. In the remaining regular rows, indexed by $1\le j\le J=2m-3-k$, the endpoints and right tips are

$$
L_j=m+\lceil j/2\rceil,\qquad R_j=9m-1-\lfloor j/2\rfloor,\qquad
R_j-g_j=5m+\lceil3j/2\rceil+2\,\mathbf 1_{j\ge m}.
$$

Since $J$ is odd, the exceptional last row leaves the left endpoint $2m-1-h$ and moves the right endpoint to $7m-h$. Use its left tip $2m-h$. The late regular tips increase strictly from $5m+2$ through $8m-2-3h$, below their entire right endpoint band $[8m+1+h,9m-1]$ and above every left endpoint. To check the last right endpoint against those tips, the tips for $j<m$ are below $7m-h$, using $h\le m/16$. For $j\ge m$, equality would require

$$
\lceil3j/2\rceil=2m-h-2\equiv1\pmod3,
$$

whereas the left side is 0 or 2 modulo 3. The three special tips $5m-1,3m-1,2m-h$ avoid all endpoints and the late regular tips. This proves that the fixed tips are available.

## Simultaneous disjointness

For each early row, use $x_i$ if it avoids all endpoints and fixed tips. Otherwise use $y_i$. A blocked $x_i$ is either at most $2m-h$ or equal to $3m-1$. In the first case $y_i=12m-x_i-(i\bmod2)\ge10m+h-1$. In the second it is $9m$ or $9m+1$. Every such $y_i$ lies below $11m$ and above all late regular tips, outside the endpoint bands. The $x_i$ decrease strictly, the $y_i$ increase strictly, and their ranges are disjoint.

Every host in the stated interval has $x_i>3m-1$, so it uses $x_i$. Assign the omitted row of depth $d$ to the host $i_d$, taking the triangle

$$
\bigl(x_{i_d},\;x_{i_d}+6m-d,\;x_{i_d}+6m+1+d\bigr).
$$

Both new labels are greater than $9m+1$, since $x_i\ge13m/4-1$, $d\le m/8$, and $m\ge32$. The high labels in each of the two columns strictly decrease with $d$. Indeed $x_{i_d}-x_{i_{d+1}}\ge3$ and the additive depth increments have absolute value one. The largest high label is therefore at depth one, at most $10m+2-3h$ since $i_1\ge k$. This is strictly below $10m+h-1$ and $11m$. Both columns avoid all endpoint bands, fixed tips, and every fallback $y_i$. They also avoid every $x_i$. Within a column the labels are already distinct, and the columns have opposite parities by the alternating parity assumption on the host anchors. All new labels are therefore distinct.

The nested core has a fresh endpoint at each stage and alternating joints. Each pendant shares just its private anchor with the core, and its two new labels are fresh. Each host has exactly three cut vertices, all other core triangles have two or fewer, and every vertex belongs to at most two triangles. Using every withheld pair once gives the complete graceful edge spectrum.

The residue condition protects a specific label. For example, at $m=84$, $h=2$ it fails and the late tip at $j=109$ equals the last right endpoint. The parity condition prevents cross-column collisions. At $m=84$, $k=6$, a first pair of sites $7,10$ with depths 1 and 2 would make the lower high label at site 7 equal the upper high label at site 10. These are failures of the displayed rule outside its hypotheses.

## Exponentially many shapes

For every $m\ge84$, take the greatest even $k\le m/14$ with $k\equiv4m\pmod6$. Then $k\ge2$ and $k>m/14-6$. Put $b=6\lceil k/6\rceil$, and choose one site independently from each slot

$$
\{b+6(d-1),\ b+6(d-1)+1\},\qquad 1\le d\le k.
$$

All chosen indices lie between $k$ and $7k\le m/2$, with spacing at least five. In each slot both choices give the same anchor parity, and those parities alternate with $d$.

Every triangle is a block, and these are all the three-cycles of the graph. Thus any graph isomorphism induces an isomorphism of the tree that joins intersecting triangle blocks. Its leaves are the two end blocks and the $k$ added triangular pendants. Deleting those leaves once leaves precisely the path of internal snake blocks. The degree-three vertices of that path in the original block tree recover the chosen host positions up to reversing the path. Reversal would place the hosts outside the early slots, so all slot choices give distinct unlabelled graphs. Thus at every $n\equiv0\pmod4$ with $n\ge336$ this gives at least $2^{n/56-6}$ degree-four graceful graphs, each with $k>n/56-6$ triangles with three cut vertices.

[All four residues and replay commands](ALL.md)

# The original possible failures

At order $n=4m+2$ use $c=2m$ and $k=\lfloor(2m-1)/3\rfloor$. The [core admission proof](CORE.md) supplies all ordinary rail separations. The transport only needs the surviving front types.

Name the center R. If a neighboring move agrees, read towards that neighbor and use O'Keefe's construction. Otherwise the middle is LRL. Read one half from the outside towards the center, put $b_j=[w_j=\mathrm R]$ and let $S_j=\#\mathrm R_w[j,c)$. Try both unit forms in [the traded Hilton and O'Keefe constructions](../DENSITY-ONE-TWO.md). Both use the complemented word so that left counts in their front are given by $S_j$. Hilton's two bonuses $B$ are the bits at $m-3,m-2$. O'Keefe's two bonuses $E$ are those at $m-1,m$. Simultaneous failure gives the following necessary equations.

* For every $b\in B$, an index $j$ with $j-S_j-b+5=0,\ 3j\le2m-4$.
* For every $b\in E$, an index $h$ with $2h+S_h+b=2m,\ 3h\le2m-1$.

The two walks $j-S_j$ and $2j+S_j$ are strictly increasing, with steps one or two, and sum to $3j$. As in the cited comparison, simultaneous failure puts each witness $j,h$ between $k-5$ and $k$, with $j\le k-1$. In particular $k-6\le S_k\le k+4$. This holds at both ends of a still-uncovered word.

There is an additional choice in Hilton. Use K's low $u+4m+1$ in place of the high $u+8m+1$, where $u$ is the left endpoint at F. If a late low collides with this choice, switch that late row to its high. Late lows strictly decrease, so there is at most one. At zero-based late index $b$, the low and high are $u+6m+P_b-2b$ and $u+6m+1+P_b+b$, with $P_b$ the number of R's in the following $b$ original letters starting just after the fixed central neighbor. Write $j=2m-1-b$. Then $P_b=S_j$ for the **opposite** half, whose final letter is L. A collision with K's low requires $2j+S_j=2m-1$. This index is unique. The other half's O'Keefe hit bounds it to $[k-6,k]$, since the target differs from the O'Keefe target by at most one.

At the hit the switched high differs from K's original high by $\delta=2m-2-3j\in[-1,19]$. Its only possible obstruction is an early high in the original half. For each Hilton bonus $b$, the differences of the selected early highs from K's original high are
$$
 i-S_i-b+5,\qquad 2i+S_i+b\le2m+1 .
$$
Only $k-6\le i\le k+2$ can matter. A high at $i\le k-7$ is at least two below the original Hilton hit. For $i\ge k+3$, the increasing walk $2i+S_i$ exceeds $2m+1$ by comparison with the O'Keefe hit. Define the type of a half as $(\delta,D)$, where $D$ is the intersection of the preceding sets over both Hilton bonuses and with $[-1,19]$. Thus two halves which still fail must have types $(\delta,D),(\eta,E)$ satisfying $\delta\in E,\ \eta\in D$.


The unchanged core cases and the exact post-deletion O'Keefe front test are used in the [adaptive transport proof](TRANSPORT.md).

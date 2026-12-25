# A degree-six cut path at every order divisible by twelve

Let $n=4m$, $m=3k$. Every triangular cactus on $n$ triangles whose cut vertices form a path and whose maximum degree is at most six has a graceful labeling from a Skolem pairing. The finite cases $m=3,6,9$ have 76, 23,256 and 7,466,468 unlabelled shapes respectively, all covered by the ordinary matching replay with [these small tables](ordinary_pairs.json). Below suppose $m\ge12$.

Use $w$ for the $4m-1$ endpoint moves, indexed from zero. Its runs have lengths one or two. Normalize the center $c=2m-1$ to R. The [ordinary residual argument](../ORDINARY-CRITICAL-REPAIR.md), through its Davies low-private repair, leaves only these possibilities simultaneously in the two reading directions:

* $w_{c-1}w_cw_{c+1}=\mathrm{LRL}$.
* With $i=2k-1$, there are $2k$ right moves in $[i,c)$, the letters at $i-1,i$ are LR, and the letters at $m-2,m-1$ are LL.

The five-letter center test in the earlier proof is unnecessary here. To justify the reduction for degree six, the [individual endpoint bounds](../ORDINARY-INDIVIDUAL.md) apply for $m\ge25$. At $m=18,21,24$ the integer margins in that proof are respectively 2, 3 and 3. At $m=12,15$ the only nonpositive bound is zero, in Table 12's regular row $j=m-3$. Attaining it would require the tail of $c-j=3q+2$ moves before the macro to have precisely $q=k$ left letters. With no triple, the tail is forced to be $(\mathrm{RRL})^q\mathrm{RR}$. In particular its letter at $m-1=j+2$ is L in Table 12's own normalization. The unturned unit row adds one more left displacement there, strictly improving the margin. It covers a center with an equal neighbor in the proper reading direction. At an isolated center, simultaneous failure of the unturned table and Davies forces $\beta=0$ in the earlier critical-index table. In that notation $\beta$ is the right indicator in the opposite normalization, so the actual Table 12 letter $m-1$ must be R. This excludes equality also for the turned unit. Davies has strictly positive margins at both orders. Thus the displayed residual conditions hold without any probabilistic hypothesis.

## Withhold one late row

Erase the L at position $m-2$ and call the compressed word $v$. In this word the center move $v_c$ is L and $v_{c-1}$ is R. In Table 12 omit late row $j_0=m-1$, numbering the late rows $j=0,\ldots,2m-1$. The remaining widths decrease strictly and so admit the prescribed nested placement for $v$. Use the unturned unit. Let $u$ be the left endpoint at the row immediately before the macro, and $H$ the shared right endpoint at the retained L at position $m-2$.

Put $x=\#\mathrm R_w[0,i)$ and $D=\#\mathrm R_w[i,m-2)$; in particular $0\le D\le k-1$. Since $w_{m}=R$ follows from the two preceding L's and the no-triple rule, the unit's extra displacement is on the right. Before the macro the compressed word has $x+2k+1$ right moves. Thus $u=4k-2-x$ and $H=36k-x-D$. The omitted row has width $8m+1-j_0$ and gap $4m-2j_0$. Add the triangle whose labels are
$$
 H,\qquad A=H-(8m+1-j_0)=u+11k-D,\qquad
 B=H-(4m-2j_0)=u+26k-D .
$$
Insert this row between the $m-2$ and $m-1$ rows of the compressed layout. Both neighbors contain $H$. Once $A,B$ are shown to be new marks, this restores the deleted move at exactly its prescribed joint and preserves all three original differences of the withheld row.

## The early and central rows

On regular early rows take the low private when at most $u+2m-2$, and choose the high otherwise. As in Table 12, these streams strictly decrease and strictly increase respectively, also across the unit row. All selected lows lie in the skipped interval $(u,u+2m-1)$. The unit uses the mark skipped in its outgoing width-two step. The two central rows take their right privates $u+8m+2$ and $u+6m+1$, respectively.

Before the unit a regular row $j$ takes its high when $2j+u-L_j\le2m-2$, where $L_j$ is its left endpoint. At $j=i$, $L_i=i-x$, hence $u-L_i=i$, and the left-hand side is $6k-3$. At $i+1$ it is $6k-1$ since $w_i=R$. The low candidates continue strictly downwards, so $i$ is the last selected early high. Its value equals $u+8m+3=u+24k+3$. The preceding high is two below it by $w_{i-1}=L$, leaving the central private $u+8m+2$ unused. Even the smallest early high is at least $8m+3$, exceeding $u+6m+1$ since $u\le4k-2$.

## The late rows

For each retained late row $j$ let $b(j)$ be the rightward amount by which its right endpoint has decreased after the macro. Its endpoints and low private are
$$
 R_j=u+10m-b(j),\quad L_j=u+2m-1+j-b(j),\quad
 P_j=u+6m-1-j-b(j).
$$
The omitted width gives a single step of length two. Its direction is the original letter $w_{6k+j_0}=w_{9k-1}$, which is L by the reverse pair of L's at $m-2,m-1$. The reverse critical count gives $2k$ right letters in $[6k,10k)$, of which the first letter is L. Therefore $b(4k)=2k$ and
$$
 b(4k+t)=2k+b_t,\quad b_t=\#\mathrm R_w[10k,10k+t),\quad 0\le t\le2k-1.
$$
The reverse letter $i-1$ gives $w_{10k}=L$. In particular $b_t\le t-1$ for $t\ge1$. The least right endpoint is $u+28k-b_{2k-1}>u+26k$. The greatest left endpoint is $u+10k-2-b_{2k-1}$, strictly below $A$. The graft high $B$ is above every selected early high since $2k-D>3$, and below every right endpoint. The graft low $A$ exceeds the early low band and is below every early high and both central privates.

The late low privates decrease strictly, lie above the final left endpoint, and are below $u+6m+1$. They also exceed the selected early low band. Hence the sole remaining possible collision is $P_j=A$. A hit requires $j+b(j)=7k-1+D$. This exceeds $4k+b(4k)$ for $k\ge4$, so $j=4k+t$ for $t\ge1$ and
$$
 t+b_t=k+D-1 .
$$
Change only this late private to $R_j-(4m-2j)=u+23k+1-D+3t$. From $b_t\le t-1$ we have $2t\ge k+D$. Here $k+D\ge5$, since $k\ge4$ and $w_i=R$ is included in $D$. Consequently $3t>k+D+2$, putting the new high above $u+24k+3$, the maximum early high. It lies strictly below the last right endpoint as its gap $4m-2j$ exceeds the total remaining width drop $2m-1-j$. Equality with the graft high would require $3t=3k-1$, which is impossible. These inequalities separate every private and every endpoint, including the mark skipped at the unit step. This gives the claimed labeling.

The [literal replay](graft.py) constructs and audits graphs on the residual words in either direction. Its sampler chooses each half from completions of the prescribed letters, exact count and no-triple conditions. The test includes both possibilities for the late switch and checks the full differences, short gaps, label range, number of vertices and ordered joint incidences.

# Exponentially many degree-eight graceful cacti at orders congruent to one

For every integer $m\ge0$, at least $2^{\lfloor m/2\rfloor}$ pairwise nonisomorphic triangular cacti on $4m+1$ triangle blocks have graceful labelings and maximum degree at most $8$. The examples have a path induced by their cut vertices for $m\ge1$. Here the order counts triangle blocks. A graceful labeling uses distinct labels in $[0,3(4m+1)]$ and each edge difference from $1$ to $3(4m+1)$ once.

## Differences from a Skolem pairing

Let $m\ge2$ and $n=4m+1$. A Skolem pairing partitions $[1,2n]$ into pairs $(p,q)$ with the differences $g=q-p$ taking each value in $[1,n]$ once. To each pair assign a width $w=n+q$. Its triangle will supply the differences $g,w-g,w$, since $w-g=n+p$. Thus the widths and gaps of any such pairing partition the target differences.

Use the following widths and gaps, in the displayed order. They come from ordering Bang's pairs by decreasing $q$ in Skolem's proof of Theorem 2. [Skolem, 1957, p. 58](https://www.mscand.dk/article/viewFile/10490/8511#page=2) · [Publisher record](https://doi.org/10.7146/math.scand.a-10490)

| Rows | Width $w$ | Gap $g$ | Index |
|---|---:|---:|---:|
| Initial | $12m+3-j$ | $4m-2j$ | $j=0,\ldots,2m-1$ |
| First exception | $10m+3$ | $4m+1$ | |
| Second exception | $8m+2$ | $2m-1$ | |
| Middle, first part | $8m+2-a$ | $4m+1-2a$ | $a=1,\ldots,m$ |
| Middle, second part | $7m+2-b$ | $2m-1-2b$ | $b=1,\ldots,m-2$ |
| Final | $5m+3$ | $1$ | |

The gaps cover the even values and all odd values in $[1,n]$. The paired endpoints $w-n-g,w-n$ occupy the following intervals. For the initial rows they are $[4m+2,6m+1]$, $[6m+3,8m+2]$. The exceptions give $(2m+1,6m+2)$, $(2m+2,4m+1)$. The middle gives $[1,m]$, $[3m+1,4m]$, then $[m+3,2m]$, $[2m+3,3m]$. The final pair is $(m+1,m+2)$. These ranges partition $[1,8m+2]$, with empty intervals in the second middle part when $m=2$.

## Nesting the triangles

Use a decreasing-width sequence of intervals $[L,R]$, starting with $[0,12m+3]$. When the width decreases, change only the left endpoint for a letter $\mathrm L$, or only the right endpoint for $\mathrm R$. For each interval put the third vertex of its triangle strictly inside, either at $L+g$ or at $R-g$. Those placements give the same three differences.

Choose independently $\mathrm{RLRL}$ or $\mathrm{RRLL}$ in each of $\lfloor m/2\rfloor$ initial groups. Append $\mathrm{RL}$ if $m$ is odd, for a total of $2m$ unit steps through the first exception. Append one $\mathrm L$ jump of size $2m+1$, then $m-1$ copies of $\mathrm{RL}$ for the $2m-2$ unit steps of the middle, then one $\mathrm R$ jump of size $m+1$. The endpoints at the key rows are as follows.

| Stage | $L$ | $R$ |
|---|---:|---:|
| First exception | $m$ | $11m+3$ |
| Second exception | $3m+1$ | $11m+3$ |
| Last middle row | $4m$ | $10m+4$ |
| Final row | $4m$ | $9m+3$ |

For the initial rows, writing $L_j$ for the number of left steps by row $j$, the words guarantee $L_j\le j/2$. The quantity $L_j+4m-2j$ decreases strictly and ends at $m+1$. Use it as the private label if it is at most $3m$. Otherwise use $R-g=8m+3+j+L_j$. The second case has $2j-L_j<m$, so $j+L_j\le2j-L_j<m$. These right placements increase strictly in $[8m+3,9m+2]$.

Use $R-g$ for both exceptions, giving $7m+2$ and $9m+4$. In the middle use $L+g$. After the $c$-th middle step the left endpoint is $3m+1+\lfloor c/2\rfloor$. The gap drops by at least two at each step inside the middle, so the private labels decrease strictly. The first is $7m$, and the last is $4m+3$ if $m\ge3$ or $13$ if $m=2$. Use $L+1=4m+1$ at the end.

The private labels just listed lie in disjoint sets. The left endpoints belong to $[0,m]$ or $[3m+1,4m]$. The right endpoints are all at least $10m+4$ until the last one at $9m+3$. Thus no private label is used as an endpoint. An endpoint changes monotonically on its own side and never enters the range of the opposite side. Each new triangle shares only its retained endpoint with the preceding union and brings two new vertices. The resulting graph is a triangular cactus, and the Skolem calculation proves its graceful spectrum.

## Degree and number of graph types

During a maximal run of $\ell$ identical letters, the unchanged endpoint occurs in exactly $\ell+1$ triangles. The next run retains the other endpoint, so different runs correspond to different cut vertices. Every other vertex occurs in a single block. Consecutive cuts are adjacent in the triangle at the change of direction, and any triangle containing two cuts comes from such a change. The induced path has graph degrees $2(\ell+1)$ in run order, with at most $\ell=3$. This proves the maximum degree bound.

One end of the cut path has $2m-1$ consecutive singleton runs following the long left run that ends at step $2m+1$. If any $\mathrm{RRLL}$ is chosen, the word starts a long run strictly before step $2m$. The other end then has fewer than $2m-1$ consecutive singleton runs. The degrees along the cut path therefore determine its orientation and the entire run-length sequence, which determines the word because its first letter is $\mathrm R$. The all-$\mathrm{RLRL}$ choice has just one long run and is unique even if both ends have the same singleton count. Hence all $2^{\lfloor m/2\rfloor}$ choices give different unlabelled graphs.

For maximum degree six, keep every choice when $m$ is odd. The final fixed $\mathrm{RL}$ keeps the left jump from extending a run of length two. For even $m\ge2$, fix the final binary group as $\mathrm{RLRL}$ to obtain the same protection. This leaves $2^{\lfloor m/2\rfloor-1}$ choices at those orders.

The cases $m=0,1$ require one graph each. Use the triangle $(0,1,3)$ and the five triangles $(0,1,15),(1,14,6),(14,2,4),(2,9,13),(9,3,12)$, respectively.

## Replay

Run `python -I -B check_one.py` in this directory. The checker evaluates the formulas, tests the entire edge spectrum and degree bound, and independently counts graph types using a canonical encoding of the unrooted incidence tree on every binary choice through $m=14$. Larger fixed-seed controls include both parities of $m$ and orders up to $1029$. [Checker](check_one.py) · [Recorded output](verification.json)

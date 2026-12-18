# Every degree-six triangular cactus with a path of cut vertices at orders 4m+1

Let $n\equiv1\pmod4$. Every triangular cactus on $n$ blocks in which the cut vertices induce a path and the maximum graph degree is at most six has a graceful labeling directly from a Skolem pairing. This includes arbitrary positions for leaves along such a path. The singleton and one-cut cases are included by taking the usual empty or one-vertex path convention.

Let the consecutive cut vertices have graph degrees $2(1+\ell_i)$. Then $\ell_i$ is one or two. A triangle cannot contain three cut vertices because they would induce a triangle. At every adjacency on the cut path there is one joining triangle. All other triangles meet the path at one vertex. Thus the path and the ordered $\ell_i$ determine the entire unlabelled graph up to reversal. The sum of the $\ell_i$ is $n-1$, by counting the edges of the block–vertex incidence tree. Choose a word of $n-1$ endpoint moves with successive run lengths $\ell_i$. It suffices to realize this prescribed word or its reversal, with either initial letter. The retained endpoint of each run belongs to exactly one more triangle than the length of that run.

For $m\ge2$, use the reversed Bang pairing of [the pure-snake proof](../pure/ONE.md). Its table and edge differences stay the same. Exchange the names of the two letters if needed to make the large jump immediately after the middle exception move left. Write $u$ for the left endpoint of the middle exception. The first late left endpoint is $u+2m$. Use the following third labels.

* In either early run use $L+g$ when $L+g\le u+2m-2$. Otherwise use $R-g$.
* At the unit exception choose the point one unit inside the endpoint that next moves by two. At the large exception choose $R-g$. At the middle exception choose $u+2m-1$.
* Throughout the last run choose $L+g$.

Before and after the unit exception the possible early left labels strictly decrease and the right ones strictly increase, including across the exception. The gap drops by four across the two steps there, whose total width change is three. The smallest early left label exceeds $u$: on the last early row $g=3$ and the left endpoint moves by at most two before the middle exception. For $m=2$ the continuation is empty and the last early gap is five with at most four units of movement remaining. All chosen early left labels are in $[u+1,u+2m-2]$. The middle exception occupies the next label in that skipped interval. The unit exception lies strictly inside the omitted two-unit step on an endpoint rail.

The late third labels decrease strictly from $u+6m$ to two above the final left endpoint. The large exception is $u+6m+1$ or $u+6m+2$, according to the direction of its one-unit step to the middle exception. The early right labels are at least $8m+4$, above all three of those ranges since $u\le 2m+1$. All left endpoints precede the late third labels. The large exception also lies below the final right endpoint: at most $2m-1$ unit right steps follow the large left jump, starting at $R_C=u+10m+2$. It remains to prove that the early right labels lie strictly below that final right endpoint. This also separates them from any high endpoint hole used by the unit exception.

Number the rows beginning at $i=0$. On an early row put $d=p-1$, $a=u-L$, and let $b$ be the number of right moves after the large left jump. The early row uses a right private label only if $g\ge a+2m-1$. That label is strictly below the final right endpoint whenever

$$g>2m+1-d-a+b.$$

No three consecutive moves are identical. Consequently $a\ge\lfloor(2m-i)/3\rfloor$ and $b\le\lceil2(2m-1)/3\rceil$. The first bound remains valid when a left move accounts for two units. Also $g\le4m+1-2d$ and $g\ge4m-1-2d$. At a right placement $d\le m+1-a/2$. Since $i\le d$, this implies $a\ge\lfloor(m-1)/3\rfloor$. The right private label is at most

$$8m+4+d+L\le u+9m+5-3a/2.$$

The final right endpoint is at least $u+10m+2-\lceil2(2m-1)/3\rceil$. For $m\ge50$ the latter is larger, using $a\ge(m-3)/3$ and $\lceil2(2m-1)/3\rceil\le4m/3$. This proves the construction for every word at all these orders.

For $13\le m<50$, the checker directly substitutes the two integer bounds on $a,b$ at each early row. In every case at least one of $g<a+2m-1$ and $g>2m+1-d-a+b$ is guaranteed. For $2\le m\le12$ it enumerates precisely the words missed by that separation test, now using the exact $a,b$ for each word. To reproduce this enumeration, split the word immediately before the $2m-i$ moves remaining to the middle exception, and again at the large jump. If the middle segment has $k$ left moves then $a=k$, with one extra if it contains the double drop and that drop moves left. List all middle segments with $k\le g-2m+1$. List tails of length $2m-1$ with $b\ge g-(2m+1-d)+a$. Insert the fixed left jump and prepend any prefix of length $i$. Reject strings containing three equal consecutive letters. Taking the union over early rows gives all arrangements where a selected right private could meet the final right rail.

For these remaining words the finite checker seeks distinct allowed private labels for the same intervals: each row may use either of $L+g,R-g$ other than endpoint labels. It also tries the reversed word. At $m=2,3,4,5$ respectively 2, 2, 1 and 4 normalized words still need another pairing. Their explicit small labelings are supplied. The case $m=1$ has explicit small labelings, and $m=0$ uses $(0,1,3)$. The finite audit compares the graph's cut path with the prescribed run lengths, and recovers the Skolem positions from the three edge differences on each triangle. [General checker](prescribed_one.py) · [Finite audit](prescribed_small.py) · [Small labelings](prescribed_small.json)

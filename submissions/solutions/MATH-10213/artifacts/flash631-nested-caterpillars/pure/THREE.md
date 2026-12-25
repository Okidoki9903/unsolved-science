# Pure almost-graceful triangular snakes at orders 4m+3

For every $m\ge0$, the pure triangular snake on $n=4m+3$ blocks has an almost-graceful labeling obtained directly from a hooked Skolem pairing. The labels omit $3n$, and the differences are $[1,3n-1]\cup\{3n+1\}$. Each consecutive pair of triangles shares one vertex, with distinct junctions and no other intersections.

Moulton proved the existence of the desired labelings for triangular snakes. Alkasasbeh later asked for constructions using Skolem-type sequences. The proof below handles the hooked residue $3$ modulo $4$. [Moulton, 1989](https://combinatorialpress.com/ars/vol28/) · [Alkasasbeh, 2021, Chapter 5, Problem 2](https://files01.core.ac.uk/download/491343147.pdf#page=143)

## O'Keefe's pairing

Put $s=m+1$, so $n=4s-1$. A hooked Skolem pairing partitions $[1,2n-1]\cup\{2n+1\}$ into pairs $(p,q)$ with gaps $g=q-p$ taking all the values $1,\ldots,n$. The triangle for a pair has differences $g,n+p,n+q$. In an interval $[L,R]$ of width $n+q$, either $L+g$ or $R-g$ as the third label gives those differences.

For $s\ge3$, the following is O'Keefe's pairing in order of decreasing $q$, grouping the gaps used late. The construction postpones row F until after the smallest-width row C. [O'Keefe, 1961](https://doi.org/10.7146/math.scand.a-10624) · [The same pairing, printed on p. 63](https://jims-a.org/index.php/jimsa/article/download/216/pdf#page=3)

| Rows | Width | Gap | Index |
|---|---:|---:|---|
| A | $12s-2$ | $4s-1$ | |
| B | $12s-3-i$ | $4s-2-2i$ | $1\le i\le2s-2$ |
| H | $10s-2$ | $4s-2$ | |
| F | $8s-2$ | $2s-1$ | |
| Late, first part | $8s-2-j$ | $4s-1-2j$ | $1\le j\le s-1$ |
| Late, second part | $8s-2-j$ | $4s-3-2j$ | $s\le j\le2s-3$ |
| C | $5s$ | $1$ | |

For clarity, in the late rows the parameters $(p,q)$ come from three parts of the published pairing. Rows $1\le j\le s-2$ use $(j,4s-1-j)$, row $j=s-1$ uses $(s-1,3s)$, and rows $s\le j\le2s-3$ use $(s+1+i,3s-i)$ with $i=j-s+1$. The other rows have positions $(4s,8s-1)$, $(4s+i,8s-2-i)$, $(2s+1,6s-1)$, $(2s,4s-1)$, and $(s,s+1)$, for A, B, H, F, and C respectively. Their position sets partition the required hook positions, and the gap list consists of all positive integers through $4s-1$.

## Label construction

Start with the interval $[0,12s-2]$, and move its endpoints inward alternately, starting on the right. Take the widths in the table with F omitted. At B row $i$ the endpoints are

$$L_i=\lfloor i/2\rfloor,\qquad R_i=12s-3-i+L_i.$$

For H they are $[s-1,11s-3]$. The jump to the first late row moves the left endpoint to $3s$, after which each width drops by one across the late rows. At late row $j$ the endpoints are

$$L_j=3s+\lfloor(j-1)/2\rfloor,\qquad R_j=11s-3-\lfloor j/2\rfloor.$$

The last late row is $[4s-2,10s-1]$. Row C moves the right endpoint to $9s-2$ and uses $P=4s-1$ as the third label. Attach F at this third vertex, using the triangle $(2s,4s-1,10s-2)$. Its differences are $2s-1,6s-1,8s-2$, as required. The junction of C with the preceding row is $4s-2$, so attaching F at $P$ keeps the block path.

Use third labels $8s-1$ in A and $7s-1$ in H. In B, take $L_i+g_i$ if it is at most $3s-1$ and differs from $2s$. Otherwise take $R_i-g_i$. Use $L_j+g_j$ in every late row.

## Separation of the labels

The endpoint labels through C are in two disjoint sets. Left endpoints stay in $[0,s-1]\cup[3s,4s-2]$. Right endpoints are at least $10s-1$ until C, whose right endpoint is $9s-2$. After A the right endpoint first decreases by two, from $12s-2$ to $12s-4$, skipping the forbidden $3n=12s-3$.

In B the left candidates decrease strictly to $s+1$, so the chosen ones are distinct in $[s+1,3s-1]\setminus\{2s\}$. The right candidates $8s-1+i+\lfloor i/2\rfloor$ increase strictly. If the left candidate exceeds $3s-1$, then $2i-\lfloor i/2\rfloor\le s-2$. As $i+\lfloor i/2\rfloor\le2i-\lfloor i/2\rfloor$, the right choice is in $[8s,9s-3]$. The only other reason to choose the right candidate is a left value of $2s$. That gives $2i-\lfloor i/2\rfloor=2s-2$, so the chosen right label is $10s-3$ if $i$ is even or $10s-4$ if $i$ is odd. For $s\ge3$ these lie strictly between $9s-2$ and $10s-2$, outside all other selected ranges.

The late private labels decrease strictly from $7s-3$ to $4s+1$. These labels avoid all endpoints and the labels in A, B, H and C. Thus the third labels through C are pairwise distinct and fresh relative to the endpoint sequences. The withheld labels $2s$ and $10s-2$ are distinct and unused before F. Along the nested portion each consecutive pair of triangles shares the unchanged endpoint, and alternation changes that junction at every step. Row F adds two fresh labels and meets C only at $P$, so the result is a pure snake. Every pair of the hook partition supplies its three differences exactly once.

The cases $s=1,2$ use explicit orders three and seven in the checker. The order-seven example uses the same O'Keefe pairing, leaving row C to attach at the end. The order-three example has the hooked pairs $(1,4),(2,3),(5,7)$.

## Exact replay

The common checker verifies the literal edge spectrum, the hook in the vertex labels, the pure block path and the Skolem position pairs. The all-order claim follows from the label ranges above. [Exact checker](check.py)

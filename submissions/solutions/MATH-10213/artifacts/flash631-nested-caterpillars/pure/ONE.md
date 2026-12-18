# A Skolem construction for every pure triangular snake of order 4m+1

For every $m\ge0$, the triangular snake on $n=4m+1$ blocks has a graceful labeling obtained from Skolem pairs. Moulton already proved the existence of the labeling. Alkasasbeh subsequently asked for a construction using Skolem sequences. Here the cut vertices all have degree four and each is shared by exactly two adjacent blocks. [Moulton, 1989](https://combinatorialpress.com/ars/vol28/) · [Alkasasbeh, Chapter 5, Problem 2](https://files01.core.ac.uk/download/491343147.pdf#page=143)

For $m\ge5$, reverse the order of the positions in Bang's Skolem pairing from Skolem's original paper. A pair $(p,p+g)$ becomes $(2n+1-p-g,2n+1-p)$. In order of increasing original lower position $p$, take widths $w=3n+1-p$ and gaps $g$ from the following table. [Skolem, Theorem 2, p. 58](https://www.mscand.dk/article/viewFile/10490/8511#page=2)

| Part | Position $p$ | Gap $g$ |
|---|---|---|
| First | $1,\ldots,m$ | $4m+1-2p$ |
| Short exception | $m+1$ | $1$ |
| First, continued | $m+3,\ldots,2m$ | $4m+3-2p$ |
| Large exception | $2m+1$ | $4m+1$ |
| Middle exception | $2m+2$ | $2m-1$ |
| Last | $4m+2,\ldots,6m+1$ | $12m+4-2p$ |

Start at $[0,3n]$ and make a nested interval of each successive width, shrinking alternately on the left and the right, beginning on the left. In a row with endpoints $L,R$ use a third label $L+g$ or $R-g$. Its edge differences are $g,w-g,w$. The original gaps and the two positions in each reversed pair together give every edge difference $1,\ldots,3n$ exactly once.

Let $L_C=m+e$ be the left endpoint on the middle exception, where $e=1$ for even $m$ and $e=0$ for odd $m$. Up to this row all steps shrink by one except a single step of size two immediately after the short exception. That extra unit comes from the left exactly when $m$ is even. Alternation gives $12m+2\le L+R\le12m+5$ throughout this prefix. On the middle exception $R_C=L_C+10m+2$. The following step moves the left endpoint by $2m$ to $L_*=3m+e$. At the end of the last run the endpoints are $4m+e-1$ and $10m+2+e$. All right endpoints are at least that final value.

On the first part and its continuation use $L+g$ when $L+g\le L_*-2$, and otherwise use $R-g$. The possible left values decrease strictly and the right values increase strictly. Across the intervening short exception the gap drops by four while each endpoint moves by at most three. The smallest possible left value, on $p=2m$, exceeds $L_C$ since the gap is three and the two steps before the middle exception move the left endpoint by just one. Chosen left values are thus inside the large skipped interval on the left. The first possible right value is $8m+4$. Every chosen right value is at most $12m+5-(L_*-1)\le9m+6$, below every right endpoint for $m\ge5$.

On the short exception put the third vertex one unit inside the endpoint that moves by two on the next step. That label lies in the skipped unit gap among the early endpoints. If the step moves on the left this label is at most $L_C$, below the first-part third labels. If the step moves on the right this label is above the final right endpoint, above every other third label. On the large and middle exceptions take $R-g=7m+e+2$ and $L+g=L_*-1$, respectively. On the last run take $L+g$. These third labels decrease strictly from $7m+e$ to two more than the final left endpoint. These ranges are pairwise disjoint and avoid all endpoints. Thus each new triangle joins its predecessor at a different endpoint from the preceding junction. The resulting cactus is a pure triangular snake.

The exact checker handles $m=2,3,4$ by the same formulas. For $m=0,1$ it gives direct labelings. In the order-five example each triangle has one gap in $[1,5]$ and two complementary gaps in $[6,15]$. Subtracting five from the latter two gives a Skolem pair. In the order-one example the differences are $1,2,3$, giving the pair $(1,2)$. [Exact checker](check.py)

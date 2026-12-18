# Independent local switches in fan inflation

Start with the [single-template fan inflation](README.md#base-inflation-and-the-cap) of a gracefully labeled $n$-triangle cactus rooted at label zero. Let $k\ge2$, $s=3k$ and $t=6k+1$. The inflation uses a signed offset set $S$ with $t$ elements and a permutation $P$. The original vertices, now labeled $tx$, are the centers of their cells. Keep a windmill cap at zero. The resulting order is $N=tn+k$.

At each old triangle whose parent is a nonzero label, two disjoint triples of new triangles can be moved independently. Each move turns three vertices in the parent cell into attachment sites and preserves the vertex-label set and every edge difference. There are four choices at each eligible old block, including moving neither triple. Both ordinary and hooked inflation allow these switches.

## Reserving a switchable offset triple

For $k\ge8$, reserve the positive sum triple $(1,2,3)$. For the rest, take a Langford pairing of order $k-1$ and defect 4, with a pair $(p_i,q_i)$ for each $i=4,\ldots,k+2$. Then use the triples

$$(i,k+2+p_i,k+2+q_i).$$

These partition the remaining positive offsets, $[4,3k]$ in the ordinary case and $[4,3k-1]\cup\{3k+1\}$ in the hooked case. The pairing exists by Simpson's theorem. Since the defect is even, the ordinary orders are $k-1\equiv0,3\pmod4$ and the hooked orders are $k-1\equiv1,2\pmod4$. The length condition holds as $k-1\ge7$. In both cases the largest reserved host offset has magnitude 5 and belongs to $S$. [Simpson, *Langford sequences: perfect and hooked*](https://doi.org/10.1016/0012-365X(83)90008-0)

For $2\le k\le7$, the following literal partitions cover the positive offset set. The bold triple $(a,b,c)$ in each row has its three positive host offsets $b-a,c+a,c+b$ in that set. The cap can use any separate compatible labeling of the indicated order, including the ordinary or hooked Skolem windmill.

| $k$ | Sum triples |
|---|---|
| 2 | **(1,3,4)**, (2,5,7) |
| 3 | (1,7,8), **(2,3,5)**, (4,6,10) |
| 4 | **(1,5,6)**, (2,8,10), (3,9,12), (4,7,11) |
| 5 | **(1,5,6)**, (2,10,12), (3,11,14), (4,9,13), (7,8,15) |
| 6 | **(1,4,5)**, (2,12,14), (3,13,16), (6,9,15), (7,10,17), (8,11,19) |
| 7 | **(1,3,4)**, (2,14,16), (5,12,17), (6,13,19), (7,15,22), (8,10,18), (9,11,20) |

## Reattaching three translated rows

Let $(z,x,y)$ be an old rooted triangle with $z\ne0$. On $\Sigma=\{\pm a,\pm b,\pm c\}$ the permutation $P$ follows the six-cycle

$$-a\to-c\to-b\to a\to c\to b\to-a.$$

For a chosen row replace the offsets $(0,u,P(u))$ at the parent and two children by

$$(h,-P(u),-u),\qquad h=-P(u)-u.$$

This adds $h$ to all three labels of the row and therefore preserves its three differences. The possible rows split into two groups.

| Group | Input offsets $u$ | Host offsets $h$ in the same order |
|---|---|---|
| First | $-a,-b,c$ | $c+a,b-a,-c-b$ |
| Second | $-c,a,b$ | $c+b,-c-a,a-b$ |

For either group $B$, $P^3=-\mathrm{id}$ on $\Sigma$ and $B$ is one orbit of $P^4$. The first child column after the move is $-P(B)=P^4(B)=B$. The second is $-B=P^3(B)=P(P^2(B))=P(B)$. Hence each chosen group preserves the set of labels in both child columns. The unchosen rows and the zero-offset row remain as before.

Process old triangles from the root outward. The nonroot parent $z$ has an incoming old triangle, which already created the entire cell $tz+S$. This remains true even if that incoming triangle was switched, since the child columns have the same sets. Each moved row therefore attaches at the existing vertex $tz+h$ and introduces its two new child labels. These new labels are distinct within the row, between rows, and from earlier cells. The six different offsets give six different hosts at $z$. If several eligible old triangles have the same parent, a host can be used repeatedly by different rows, each time attaching a bare triangle. This gives a triangular cactus with the original center rows and cap intact. Its vertex set and spectrum equal those in the original inflation, including the top hole for the hooked case.

## Exponentially many decorated snakes with bounded degree

Fix $k\ge2$ and use a gracefully labeled $n$-triangle snake, with $n\ge4$ and $n\equiv0,1\pmod4$. Every nonroot old cut vertex has one incoming and one outgoing triangle. If $j_v\in\{0,1,2\}$ groups are moved from the outgoing block at $v$, its center $tv$ belongs to $6k+2-3j_v$ triangles. Each noncenter cell vertex belongs to at most two triangles. The remaining private old centers belong to one triangle. The root is recognized by its unique largest triangle count, $7k+1$ if originally private and $13k+2$ if originally a cut vertex. These counts also identify whether it belongs to the old spine.

These intrinsic counts recover all $n-1$ old spine centers. The subgraph induced by them is the path on $n-1$ vertices, because the original center rows are the only rows joining distinct centers. Read $j_v$ at each nonroot spine center from its triangle count. A graph isomorphism can carry the recovered path only to itself or its reversal. There are at least $n-2$ nonroot spine centers, giving at least $3^{n-2}/2$ pairwise nonisomorphic graphs at order $N$. For this bound use a fixed choice of which group moves when $j_v=1$. All graphs have maximum degree at most $26k+4$ and retain the $n-1$ original cut vertices. Moving a group at a nonroot spine center creates three further cut vertices. [Moulton's snake theorem, publisher record](https://combinatorialpress.com/ars/vol28/) · [Statement recorded by Dyer et al.](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=2)

For fixed $k=4$ the output is graceful and has $N=25n+4$ and maximum degree at most 108. For fixed $k=2$ it is almost graceful and has $N=13n+2$ and maximum degree at most 56. Each family reaches both of its respective residue classes as the old order runs through its two graceful residues.

## Exact replay

Run `python -I -B check_trades.py` from this directory. The replay checks the six displayed partitions and literal ordinary and hooked Langford factors for $k=8,9,10,11$. For an end-root snake, an interior-root snake and a windmill rooted at a private vertex it tests every switching choice. It verifies the entire triangle incidence tree, label set, ordinary or hooked spectrum, and recovery of the degree signatures on each tested snake. A root switch and a one-row switch serve as negative controls. [Verification record](verification.json)

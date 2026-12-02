# A lower bound for partitions on the formal ruler marks

At any fixed cap size in the construction, the number of partitions needed to label all profiles on its **formal** marks grows at least linearly with the number of rulers. Allow arbitrary placements and arbitrary partitions of those marks, including placements that use more than one ruler and the cap. The upper bound in the main construction is also linear. This lower bound concerns identities in independent variables. Additional equalities after substituting particular numerical rulers can give other labelings.

## Statement

Take the mark pool in the [five-branch construction](README.md) for order $n=12L+T$. Write $T=3D+r$ with $0\le r\le2$. Use the formal variables $m,1$ and three gap coordinates for each of the $L$ rulers. Each cap mark uses only $m,1$. Each regular mark has a nonzero gap vector on precisely one ruler. The hub has label zero. An edge difference must agree, up to sign, with its assigned mark as a coefficient vector. A partition prescribes the three difference marks used by each triangle, up to reordering triangles and their edges.

Set $X=11+r$. Any collection of such partitions covering all allowed branch profiles has size at least

$$
\left\lceil\frac{4L+D+1}{8X+D+1}\right\rceil .
$$

In particular a constant-size collection cannot cover all orders by this coefficient construction, even if all arms have three triangles apart from at most two bare arms. The estimate uses a uniform upper bound for the number of rulers that the cap can affect. Its numerical constant need not be optimal.

## Counting the affected rulers

Use $r$ bare branches and $4L+D$ doubled branches. Each doubled branch is either split, with pendants at opposite tips, or stacked, with pendants at one tip. Let $p$ be the number of stacks. The $4L+D+1$ possible values of $p$ are distinct rooted profiles.

Two regular vertex marks on distinct rulers cannot be adjacent. Their difference has nonzero gap coordinates on both rulers, whereas every allowed edge mark has at most one. Consequently, each triangle uses regular vertex marks from at most one ruler. Any regular edge mark on that triangle comes from this same ruler, by subtracting the vertex marks. A whole branch with no nonzero cap vertex uses at most one ruler because its nonhub vertices form a connected component.

Call a branch exceptional if it is bare, contains a cap vertex, or has an edge with a cap difference. A branch containing both cap and regular vertices has a nonhub edge between them, by connectedness after deleting the hub. For such an edge, the cap vertex label has the form $R\pm R'$ with $R,R'$ regular marks on the same ruler. Their gap coordinates must cancel, so the cap vertex is a positive multiple of $K$. The largest mark is at most $6m+3T+1<4K$ since $m\ge30$, $T\le19$ and $K\ge2m+5$. Only $K,2K,3K$ can occur. The nonhub vertices of the branches are disjoint, so at most three such branches occur, each touching at most three rulers. A branch entirely on cap vertices touches none.

In a branch with no cap vertex, an edge with a cap difference must join two regular marks with identical signed gap vectors. The positive-gap layers have indices $0,1,2$ and the negative-gap layers have indices $1,2,3$. Thus such an edge has difference $K$ or $2K$. Each difference occurs once, so these branches touch at most two more rulers. The remaining bare branches touch at most $r$ further rulers. In total $x\le3\cdot3+2+r=X$ rulers are touched by exceptional branches. Here a ruler is touched when a vertex or edge difference uses its gap coordinates.

## What a fixed partition determines

Every one of the 36 difference marks on an untouched ruler must occur. Its triangles lie on ordinary doubled branches of that ruler alone. Each branch uses nine distinct differences. Exactly four such branches exhaust the ruler. The exhaustive [regular-group enumeration](../stacked-windmills/obstruction.py) uses no prescribed local partition. It finds eight all-stack partitions, eight all-split partitions, no intersection between those sets, and no packing containing both shapes. The local coordinates $(K,A,B,C)$ used in that check embed injectively in the global coordinates, since $K=2m+4+g$. Thus the same classification applies here.

For any fixed global partition $P$, count the rulers whose own marks are partitioned into exactly one of the eight all-stack partitions. Call this count $Q$. It depends only on $P$. Every untouched ruler counted by $Q$ contributes four stacks, and every other untouched ruler contributes zero. At most $x$ rulers counted by $Q$ can be touched. After removing the four doubled branches from each untouched ruler, exactly $4x+D$ doubled branches remain. Hence every labeling with partition $P$ satisfies

$$
4Q-4X\ \le\ p\ \le\ 4Q+4X+D.
$$

This interval contains at most $8X+D+1$ integers. Covering the $4L+D+1$ possible stack counts proves the bound. Since the twelve cap sizes are fixed and at most 19, the denominator is bounded independently of $L$ in every residue.

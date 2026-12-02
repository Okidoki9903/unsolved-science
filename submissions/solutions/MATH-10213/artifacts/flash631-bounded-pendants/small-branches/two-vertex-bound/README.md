# Four compulsory edge differences per folded ruler

Consider a triangular cactus labeled with the formal vertex marks of the six-band folded construction. The edge differences must use every formal positive mark exactly once, and each vertex must have a different mark. With $L$ rulers, **at least $4L$ distinct triangles contain a vertex labeled $0$ or $3K$**. A vertex counts only if that mark occurs. The four-triangle lower bound for a single ruler and no cap is sharp.

This is a restriction on coefficient identities over the specified alphabet. Rulers may exchange triangle marks or share vertices across groups, and the partition of edge differences into triples can be chosen freely. The result does not test labelings using another alphabet, a different edge multiset, or extra numerical equalities that hold only for selected concrete rulers. [Original folded alphabet and cap construction](../README.md)

## Marks and compulsory triangles

Let $m=6L$, $K=2m+4+g$, and let $A,B,C$ be the formal adjacent gaps of one ruler. Its six gaps are $A,B,C,A+B,B+C,F$, with $F=A+B+C$. For each of these six values $z$ the regular alphabet contains

$$
z,\quad K-z,\quad K+z,\quad 2K-z,\quad 2K+z,\quad 3K-z .
$$

Each other ruler has independent formal gaps. The cap contains only forms $qm+b$, with the particular offsets prescribed by its capacity $T$ and parameter $g$. The underlying difference set has $3n$ elements for $n=12L+T$ triangles. Throughout, equality means equality of all integer coefficients including the constant.

For this ruler take the four positive differences $2K+F$, $3K-A$, $3K-B$, and $3K-C$. For each selected difference $f$, the full list of possible unordered vertex-mark pairs is as follows.

| Difference | Always available | Additional pair if the cap contains $3K$ |
|---|---|---|
| $2K+F$ | $0,2K+F$ | $K-F,3K$ |
| $3K-A$ | $0,3K-A$ | $A,3K$ |
| $3K-B$ | $0,3K-B$ | $B,3K$ |
| $3K-C$ | $0,3K-C$ | $C,3K$ |

To check the regular pairs, the coefficients of another ruler's gaps must vanish. Two marks from an unrelated ruler cannot produce the prescribed gap coefficients. Two nonzero regular marks from the given ruler with layer difference three have form $3K-z-w$ with $z,w$ positive gaps. Their sum cannot be $A,B,$ or $C$. For layer difference two, the possible signed gap parts have form $z-w$, $-z-w$, or $w-z$; none is $F$. These exhaust the regular pairs. A cap form has zero gap coefficients. Matching the gap coefficients and then the layer coefficient with a regular mark restricts the cap endpoint to $0$ or $3K$ for these four differences **when the cap endpoint itself belongs to the alphabet**. The checker below tests the complete cap offsets, including possible other multiples of $K$.

Distinct compulsory differences cannot be edges of the same triangle. Indeed, the third difference would have to be their sum or their absolute difference. Two compulsory differences from distinct rulers would leave coefficients on both rulers, outside the alphabet. Within one ruler the difference of two forms $3K-X,3K-Y$ has mixed coefficients $Y-X$. Subtracting $2K+F$ from $3K-X$ gives $K-X-F$, whose gap part is outside the six permitted signed gaps. Sums of two compulsory forms have layer coefficient at least five and nonzero gap coefficients, outside every regular layer and every cap form. Thus the $4L$ compulsory differences lie in different triangles, each incident to $0$ or $3K$.

Consequently the sum of the numbers of triangles incident to those two vertices is at least $4L$. Their union meets at least $4L$ different triangles even if some triangles contain both. If $3K$ is absent, all $4L$ must contain zero. For one uncapped ruler the replay also checks a concrete symbolic labeling with exactly four triangles at zero. [Tight example and coefficient checker](check.py)

## Bouquets

Suppose the cactus has $H$ branches sharing only their hub, and one triangle in each branch contains the hub. If the hub is labeled zero and each branch has at most $k$ triangles, then

$$
                      4L ≤ H+k-1 .
$$

The $H$ hub triangles account for all triangles containing zero. The vertex $3K$, when present away from the hub, lies in only one branch, which adds at most $k-1$ further triangles. If the hub has another label, the two-vertex bound still applies directly. For example, if neither special vertex is the hub, their union meets at most $2k$ triangles. In the four-block applications below $L ≥ 5$, so $4L>2k$ forces the hub to be one of the two special vertices. If $3K$ is absent, it forces the hub to be zero.

For $r$ branches of four triangles, $r=3L+T/4$ and $H=r$. For any rooted shape with precisely one hub triangle per branch, the bound gives $L ≤ 3+T/4$ when $3K$ is available. If every branch is a four-triangle path rooted at an end, a nonhub vertex lies in at most two triangles, so $L ≤ 2+T/4$. The same two-triangle bound holds if the hub is private in an interior triangle of the four-block path. These conclusions hold for mixed choices of the specified root positions as well.

| Cap $T$ | Does the cap include $3K$? | Necessary bound on $L$, arbitrary four-block shapes | Necessary bound on $L$, four-block paths |
|---|---|---:|---:|
| 8 | No | 2 | 2 |
| 12 | Yes | 6 | 5 |
| 16 | Yes | 7 | 6 |

The defect-three ruler construction requires $L ≥ 5$, so the cap of size 8 cannot give any such bouquet in that construction. Over the three cap choices the bound excludes every formal bouquet with $n>100$ triangles for arbitrary four-block branch shapes and every formal four-block path bouquet with $n>88$. The table gives necessary conditions only.

## Replay

Run `python -I -B check.py` in this directory. The program uses integer coefficient tuples and the Python standard library. It checks all twelve cap alphabets. Three independent copies of the ruler variables suffice for arbitrary $L$: a compulsory difference and two proposed endpoints involve at most three rulers, as do two compulsory differences and a proposed third edge. Renaming these copies leaves each coefficient identity intact. The checker enumerates every representing pair for each of the four differences and both signs in every same-ruler and different-ruler pair. [Verifier](check.py) · [Expected output](replay.json)

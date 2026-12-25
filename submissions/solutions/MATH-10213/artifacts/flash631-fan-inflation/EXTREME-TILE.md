# Extreme-triangle replacement tiles

For ordinary input, there are 14 verified symbolic tiles among the tested pairs $1\le s\le6$, $0\le h\le s$, $h\equiv s\pmod2$. In particular, $h=0$ works at $s=4$ and $s=6$. At $s=6$ the original central triangle survives, and each other block attaches to one of its three vertices. The $s=4$ witness uses different connections among the anchors. The independent check also joins the tiles to complete ordinary cacti and scores the resulting full graphs.

## Affine labels and the joined graph

Let $t=2s+1$, take an ordinarily graceful $n$-block cactus and root it at label zero. Its largest edge belongs to a triangle $(0,d,3n)$. Put $D=td$ and $H=3tn$. A tile uses $t+h$ triangles and labels from

$$A=[0,s],\qquad B=D+[-s,s],\qquad C=H+[-s,3h].$$

For a hooked output replace the top offset $3h$ of $C$ by $3h+1$. The tile contains the anchors $0,D,H$. Its exact difference multiset is the union of the small gaps $[1,s]$, the two complete bands $D+[-s,s]$ and $(H-D)+[-s,s]$, and the terminal band $H+[-s,3h]$, with the same top replacement for a hooked output. The search uses each gap as a pair of a band name and an integer offset. The independent checker verifies every difference as coefficients of $D,H$ and an integer constant.

For the other old blocks choose a permutation $P$ of $[-s,s]$ fixing zero for which $P(i)-i$ also permutes $[-s,s]$. Expand each rooted old triangle $(z,x,y)$ into $(tz,tx+i,ty+P(i))$ over all $i\in[-s,s]$. Each untouched old edge of gap $j$ gives the band $tj+[-s,s]$. These bands are disjoint because adjacent centers differ by $t=2s+1$. The three missing old bands are exactly those supplied by the tile. The tile adds the low and high ends of the required spectrum. Its palette occupies the two cells previously belonging to $d,3n$ and the space at and below $s$, together with the permitted extension above $H$. Other old cells are disjoint. The remaining blocks attach to the tile only at its three anchors, so the block–vertex incidence tree stays a tree.

The new order is $N=tn+h$. When $h\equiv s\pmod2$ and $n\equiv0,1\pmod4$, its graceful or almost-graceful type agrees with the type prescribed by $h\pmod4$. The certificate gives fixed-center permutations for $s=3,4,5,6$, so these verified tiles work on any ordinarily graceful input at the respective fixed multipliers $t=7,9,11,13$. The checker scores complete labelings on five small ordinary cores and their reflections. The $s=1,2$ positives are local tiles. The standard expansion of the remaining blocks would require a fixed-center permutation, which exhaustive small permutation search excludes for those $s$. [Published order-four input, Dyer et al., Figure 2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=3)

Every old cut vertex remains a cut vertex. The scaled old triangles outside the extreme block are the zero-offset rows. Where the tile retains the central triangle, these rows together retain the entire scaled old cactus. The free tiles may change the connections among the three anchors inside the extreme block. For bounded-degree input and fixed $t,h$ the output degree stays bounded. The exponential abundance theorem uses the [separate additive-cap construction](ADDITIVE.md), whose switches come from prescribed six-cycles.

## Witness inventory

All allowed $h$ were tried for each $s=1,\ldots,6$. A single-center entry has the triangle $(0,D,H)$ and all other triangles attached at zero. The three-center entries retain the same triangle, with other triangles attached at any one of the three anchors. Free entries allow any tree of triangle blocks.

| $s$ | $h$ with a single-center witness | $h$ with a three-center witness | $h$ with a free witness |
|---:|---|---|---|
| 1 |  |  | 1 |
| 2 |  |  | 2 |
| 3 | 1, 3 |  |  |
| 4 | 2, 4 |  | 0 |
| 5 | 3, 5 |  | 1 |
| 6 | 4, 6 | 0, 2 |  |

The remaining pair $(2,0)$ is excluded in the full free model. The checker evaluates the affine palette at $D=100,H=1000$, where the four numeric bands are disjoint, and enumerates all candidate triangles for its literal edge covers. Every valid symbolic tile would survive that evaluation. The search visits 266 states and finds 168 complete edge covers. None is connected on all 11 vertices, as required by a five-triangle cactus.

## A uniform family of relaxed stars

The central triangle can be replaced as long as all three old anchors are present. In that case an explicit star at zero works when $h=s$, and under a wider sufficient condition. Define

$$P(b)=\begin{cases}2b+s,&-s\le b\le0,\\2b-s-1,&1\le b\le s.\end{cases}$$

Its two ranges interleave, while $P(b)-b$ runs through $0,\ldots,s$ and $-s,\ldots,-1$. Use the $t$ rows $(0,D+b,H+P(b))$. They give the two full interior bands and the part $H+[-s,s]$ of the terminal band. All three anchors are present. For $h=s$, an ordinary or hooked Skolem pairing of order $s$ in the remaining high positions supplies the gaps $1,\ldots,s$ and all remaining terminal differences.

More generally set $u=(s-h)/2$ and $v=h-u$. Suppose $u\equiv0,1\pmod4$ and $v\ge6u+1$. Add an ordinary $u$-triangle windmill in the low cell, using gaps $1,\ldots,3u$. Then an ordinary or hooked Langford pairing of order $v$ and defect $3u+1$ supplies gaps $3u+1,\ldots,s$ and the remaining high positions with baseline $H+s$. The order test is exactly $v\ge6u+1$. If $u\equiv0$, the defect is odd and $v\equiv h$. If $u\equiv1$, the defect is even and $v\equiv h-1$, giving the required ordinary or hooked pairing in either case. For $u=0$ the low windmill is empty. [Skolem](https://doi.org/10.7146/math.scand.a-10490) · [O'Keefe](https://doi.org/10.7146/math.scand.a-10624) · [Simpson](https://doi.org/10.1016/0012-365X(83)90008-0)

## Limits of this palette and of the shifted near-input attempt

Let $x,y,z$ be the numbers of triangles using respectively three, two and one of the cells. The number of small gaps gives $y+3z=s$, since a triangle using two cells has one same-cell edge. Thus $x=s+1+h+2z$. Every three-cell triangle uses one of the $t$ BC differences, so $x\le t$ and $h+2z\le s$. The cut separating cell A from the other cells has $t+s+3h+1$ edges. It is even, as it must be in a union of triangles, exactly when $h\equiv s\pmod2$. These restrictions apply without degree or topology assumptions on the tile.

The shifted near-input attempt keeps the two interior edge bands centered at $D,H-D$, and moves cell C and the terminal edge band down to $H-t$. In that specified palette, the AC offset in an ABC triangle is the sum of its AB and BC offsets plus $t$. Write $\ell=t-x$. Among the distinct AB offsets used by the $x$ such triangles, the sum is at least $-\ell x/2$, the sum of the smallest $x$ offsets in $[-s,s]$. The same applies to BC. The sum of the AC offsets across ABC triangles is therefore at least $x(t-\ell)=x^2$. However, the $x$ largest allowed AC offsets sum to at most $x(3h-(x-1)/2)+1$, allowing one extra for a hook. The inequality would require $x(3x-6h-1)/2\le1$. Its left side is at least $x>1$, since $x\ge s+h+1$ and $h\le s$. This obstruction holds even when no high anchor is required.

## Replay

Run `python -I -B check_extreme_tile.py` here. The replay checks the 14 positive affine tiles in the certificate, 120 complete joined labelings and seven explicit examples of the uniform star formula. The finite search that found the tiles used PySAT 1.9.dev25 and CaDiCaL195. The replay uses the Python standard library and performs its own exhaustive check of $(2,0)$. The shifted-input impossibility follows from the offset-sum proof above. [Literal tiles and maps](extreme_tiles.json) · [Verification record](verification.json)

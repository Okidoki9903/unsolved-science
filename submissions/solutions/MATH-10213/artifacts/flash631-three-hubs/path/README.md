# Three cut vertices on a path

Let two triangles join three cut vertices in the order $E_1,C,E_2$, and attach arbitrary numbers of bare triangles at the three vertices. Write $m$ for the number at $C$. Each end must have at least one bare triangle. Every such graph has the graceful or near-graceful labeling specified by Rosa. The edge differences are $[1,3n-1]\cup\{3n+\epsilon\}$, with $\epsilon=0$ when $n\equiv0,1\pmod4$ and $\epsilon=1$ otherwise. The uniform construction below covers every order $n\ge101$. An exact certificate inventory and a finite use of the component argument cover the orders below 101.

Choose the following parameters and put $r=(n-1-2s)/3$. The last two columns give the defect $d=p+s+1$ and the residues of the order $r+s-p$ of the ordinary Langford pairing used below. The proof applies whenever $r\ge\max(2s+4,3p+s+1)$, which holds in every row for $n\ge101$.

| Type | $n\bmod3$ | $s$ | $p$ | $d$ | Order mod 4 |
|---|---:|---:|---:|---:|---|
| Ordinary | 0 | 7 | 2 | 10 | 0,3 |
| Ordinary | 1 | 6 | 2 | 9 | 0,1 |
| Ordinary | 2 | 11 | 2 | 14 | 0,3 |
| Hooked | 0 | 7 | 3 | 11 | 0,1 |
| Hooked | 1 | 9 | 2 | 12 | 0,3 |
| Hooked | 2 | 8 | 2 | 11 | 0,1 |

## The pairing and the two bridge triangles

On the smaller positions $x=1,\ldots,2r+1$ form the pairs

$$
(x,3r+2-x+2s)\quad (x\le r),\qquad
(x,5r+3-x+2s)\quad(x>r).
$$

Their differences are precisely $r+2s+1,\ldots,n$. The unoccupied interval between the smaller and larger positions has $2s$ slots. Fill those slots with the appropriate entry in the six terminal seeds. The front now consists of $B=2r+s+1$ pairs on $[1,M]$, $M=2B$. The suffix starts with an ordinary Langford pairing of order $r+s-p$ and defect $p+s+1$, covering $p+s+1,\ldots,r+2s$. Conclude with the indicated terminal pattern, translated to the end of the suffix. [Terminal seeds](terminal_seeds.json) · [Extremal Langford pattern, Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10)

| Type | First bridge pair | Second bridge pair | Remaining local pairs |
|---|---:|---:|---|
| Ordinary | $(2,3)$ | $(1,4)$ | none |
| Hooked, $p=2$ | $(1,3)$ | $(2,5)$ | none |
| Hooked, $p=3$ | $(3,5)$ | $(4,7)$ | $(1,2)$ |

The hole and terminal pattern together cover exactly the differences $1,\ldots,p+s$, as may be checked against the six short lists. Simpson's theorem supplies the variable suffix because its order has the required residue in the table and meets the size condition $r+s-p\ge2(p+s+1)-1$. Consequently the full pairing uses all differences $1,\ldots,n$ and all positions $[1,2n-1]\cup\{2n+\epsilon\}$. [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080)

Label the triangle for positions $x,y$ by $(0,n+x,n+y)$. These labels already give the required edge differences on a windmill. Write $F=3n-1$, $H=3n+\epsilon$ and $e=H-F\in\{1,2\}$. The first bridge has vertices $(0,F-e,F)$, the second has vertex labels $0,H$ and one further high value. Every suffix position outside these two bridge pairs lies strictly below $2n-1$. There are $K=r+s-2$ suffix pairs available after reserving the bridge pairs, and $B+K=n-2$.

## Component counts for choosing front petals

If some front triangles stay at zero and others are reflected by $z\mapsto h-z$, with $h=F$ or $H$, two outer labels from the different groups can meet only when their positions sum to $k=h-2n$. Join distinct owners of complementary positions and move whole components. Distinct outer labels within either group stay distinct. In the following count a set of $l$ reflected smaller positions contributes $\lfloor l/2\rfloor$ size-two components and one singleton if $l$ is odd.

| $k$ | Long component sizes | Three-vertex components | Positions paired by reflection | Additional singletons |
|---|---|---:|---:|---:|
| $n-1$ | $\lfloor r/2\rfloor+2$, $\lceil r/2\rceil+2$ | $s-2$ | $r-2s+3$ | 0 |
| $n-1$, final hole slots paired together | $r+1$ | $s-1$ | $r-2s+3$ | 0 |
| $n$ | $r+2$ | $s-1$ | $r-2s+2$ | 0 |
| $n+1$ | none | $s$ | $r-2s+1$ | $r$ |

For $k=n-1$, the large endpoint of row $x\le r$ is $n+1-x$ and its complement is $x-2$ when positive. This makes two chains on $1,\ldots,r$. The complements of the hole slots are precisely $r-1,\ldots,r+2s-2$. If the final two hole slots have distinct owners, each chain end $r-1,r$ acquires one hole owner and that owner's other partner. Otherwise their common owner links both chains into a single component of size $r+1$. Each remaining hole owner joins two distinct smaller rows. The smaller positions not yet counted are $r+2s-1,\ldots,2r+1$ and pair under $x\mapsto k-x$. For $k=n$ the large endpoints link $x$ to $x-1$, so a single chain ending in $r$ acquires two vertices. The hole complements are $r,\ldots,r+2s-1$. For $k=n+1$ the large-to-small complements are self pairs, the hole complements are $r+1,\ldots,r+2s$ and rows $1,\ldots,r$ are isolated. In all rows the other large endpoints contribute no edges, since they begin at $n+1$.

Every row realizes each size $2,\ldots,B-2$, and also 0 and $B$. Except in the final row the small components include at least two twos and one three. The weights $2,2,3$ cover $0,[2,5],7$, and adding another two or three preserves the property of covering $0,[2,L-2],L$ with the updated total $L$. A singleton, if present, closes the two remaining gaps. Any new weight $g$ in $[2,L-3]$ also preserves that property, because $[2,L-2]$ and $g+[2,L-2]$ meet or are consecutive. The small totals before adding the long components are $r+s-3$, $r+s$ and $r+s-1$ in the first three rows, respectively. Each long weight is in the displayed range since $s\ge6$. In the last row the $r$ singletons and components of size at most three give all sizes.

## Locating the middle vertex

**Place $H$ in the middle** if $m\le K-5$, or if $m\le K-2$ and both end loads are at least two. Translate the first bridge by $e$ to get $(e,F,H)$ and keep the second bridge at zero. This makes a path from $0$ through $H$ to $F$. Assign the smaller end load $b$ to $F$ and the larger to zero. Since $b\le(B+K)/2\le B-2$, every $b\ge2$ is a front component sum at $k=n-1$. Move those front triangles by $F-z$. Choose $m$ nonbridge suffix triangles and reflect them by $H-z$. When choosing, exclude the owners of the first two suffix positions $M+1,M+2$. This ensures no cross-boundary collision: reflected labels from opposite centers could coincide only if a suffix position exceeds a front position by $e$, and $e\le2$. The moving suffix labels are below $n$, and stationary high suffix labels exceed every moved front outer label. Within the suffix, stationary and reflected endpoints cannot meet, since suffix positions exceed $n+1$. Within the front the component rule applies.

If $b=1$, use no front move. Reflect one triangle from the variable Langford part of the suffix to $F$ and exclude from the middle choices the owners of its two positions shifted by $+e$. In total at most five of the $K$ nonbridge choices are excluded, including the extra moved triangle itself. The same $m$ therefore fits. No new outer label meets the translated low value $e$: its possible preimages are $2n-1$ under reflection to $H$ and $2n-1-e$ under reflection to $F$, both positions of the translated bridge. The extra petal lies in the variable suffix, away from the last positions. All moved outer labels are positive and below both named high hubs; stationary outer endpoints are distinct by their slots.

**In all remaining cases place zero in the middle.** Keep both bridges as originally labelled. Put the smaller end load $c$ at $F$ and the larger $b$ at $H$. If $m\ge K-1$, then $b+c\le B+1$, so $b\le B$ and $c\le\lfloor(B+1)/2\rfloor\le K$ since $s\ge6$. Otherwise $K-4\le m\le K-2$, $c=1$ and $b\le B+3$. For $2\le b\le B-2$, reflect $b$ front triangles to $H$ and $c$ nonbridge suffix triangles to $F$. A moved suffix position $q>M$ can meet a larger-hub front reflection only at the front position $q+e$, which is outside the front. Values placed by the suffix lie below the stationary front's outside labels.

For $b=1$ use one extra suffix triangle at $H$. For $b=B-1$ use $B-2$ front triangles and one suffix triangle there. For $b=B$ use the whole front, and for $b>B$ use the whole front and $b-B\le3$ extra suffix triangles. Select all extra triangles from the variable Langford part away from the terminal slots. Exclude each such triangle and the owners of its two positions shifted by $-e$ from the $F$ choices. This costs at most three choices per extra. When $b=1$ or $b>B$ we have $c=1$. When $b=B-1$ we have $c\le2$. Since $K\ge20$, enough choices remain in every case.

The construction gives exactly two links between the three hubs and no direct link between the ends. Absolute differences on every individual triangle are preserved. This proves the claimed labeling for $n\ge101$.

## Finishing the lower orders

The path topology requires $n\ge4$. For $4\le n\le100$, use the same reflection constructions with the actual attainable component sizes at each order. Alongside the six terminal seeds above, the arithmetic replay includes five short terminal patterns that work at additional orders. A pattern is considered only after its short pairs, full position inventory, two bridge slots, and the size and parity conditions for the missing Langford suffix have been checked.

For a valid pattern, let $K$ again count the nonbridge suffix triangles. For a middle vertex at zero, move a front component union to $H$, plus $j$ extra suffix triangles at $H$. If $c$ further suffix triangles go to $F$, it suffices that $c+3j\le K$. The $j$ extra triangles exclude themselves and at most the two owners of shifted positions per triangle. For a middle vertex at $H$, send the front union and its $j$ extras to $F$, then send $c$ suffix triangles to $H$. In this case it suffices that $c+3j+e\le K$, since the owners of the first $e$ suffix slots are reserved. The same interval and edge-difference arguments prove both sufficient conditions for each tested pattern. In particular, the bridge slots are fixed and the only preimages of the translated low label $e$ belong to the translated bridge. The arithmetic replay uses these sufficient conditions to enumerate the load triples that follow from a pattern, using the original hub zero for all remaining petals.

The arithmetic verifies 64,055 profiles across the 43 orders below 101 that have no literal inventory. The other 54 orders have a checked literal labeling for every profile, totaling 15,570 labelings. The arithmetic checker also checks the large-order thresholds in every residue class modulo 12, and the inequalities persist because $r$ increases by four whenever $n$ increases by twelve. Together these verify coverage of every order. [Arithmetic replay](finite_coverage.py) · [Literal inventory](../path-finite/README.md)

## Reproduction

Run `python -I -O -B check.py` here to replay 606 exact component inventories for eligible $r\le120$ and 66 complete labeled graphs at the six orders 205, 228, 320, 274, 255 and 251. The examples exercise the two choices of middle hub, the load-one transfer, the thresholds $K-5$ and $K-2$, and end loads around $B$. For these tests the variable suffix is built by concatenating two elementary extremal Langford pairings. All vertex labels, hub incidences, linking triangles and edge differences are checked directly. [Component and literal controls](check.py)

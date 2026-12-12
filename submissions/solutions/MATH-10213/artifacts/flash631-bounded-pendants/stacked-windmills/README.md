# Windmills with up to two pendants per vane

Start with triangles sharing a hub. A vane can be bare, have one pendant triangle on a tip, have one pendant on each tip, or have two pendants on the same tip. Write their counts as $(b,s,d,p)$, respectively. The number of triangles is $n=b+2s+3d+3p>0$.

**Result.** Every such graph has a labeling with distinct nonnegative vertex labels, the hub labeled zero, and each edge difference used once. For $n\equiv0,1\pmod4$ the differences are $1,\ldots,3n$; for $n\equiv2,3\pmod4$ they are $1,\ldots,3n-1,3n+1$. All positive vertex labels belong to the same set. For $n\ge71$, a list of at most $L+2$ partitions of these differences into triangle triples suffices for every profile at that order, where $L$ is defined below. The partition may depend on the profile. The finite certificates cover every profile through order 70.

The general construction uses the existence of a defect-three perfect difference family of four-mark rulers for each $L\ge5$, proved by [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4). This external theorem is an input; the replays check the explicit local certificates and finite arithmetic, not that existence theorem. The [split-tip construction](../mixed-windmills/README.md) describes the same ruler intervals and their complement in more detail.

## Rulers, marks and the cap

Choose the unique $T$ in the table below with $T\equiv n\pmod {12}$, and set $L=(n-T)/12$, $m=6L$, and $K=2m+4+g$. At every $n\ge71$ this gives $L\ge5$. For example, the largest order with fewer than five rulers is $48+22=70$. Choose $L$ rulers whose six positive differences together are exactly $[3,m+2]$. If one ruler has successive gaps $A,B,C$, its differences are ordered

$$A,\ B,\ C,\ A+B,\ B+C,\ A+B+C.$$

For each difference $x$, the six mark layers are $x,K-x,K+x,2K-x,2K+x,3K-x$. Certificate indices 1 through 36 list **layers first**, then the six ruler differences in the order above; index 0 is the common hub. This order is not numerical order inside each layer. Each ruler supplies one group of 12 triangles. The coefficient checker subtracts marks symbolically and verifies that its triangles use each of the 36 marks once as an edge difference, have the recorded vane incidences, and give one partition for every profile within a selected menu entry.

The six layers form three pairs of intervals

$$[jK+3,jK+m+2],\quad [(j+1)K-m-2,(j+1)K-3],\quad j=0,1,2.$$

The cap uses their complement in the required spectrum. Put $a=4+g$. Its marks, in increasing order, are 1 and 2; the three gaps $(2j+1)m+[ja+3,(j+1)a-3]$ for $j=0,1,2$; the two gaps $jK+[-2,2]$ for $j=1,2$; and the remaining required spectrum above $3K-3$. An empty interval contributes no marks. The cap's certificate indexes these marks in **increasing numerical order**, starting at 1, and uses 0 for the hub. `cap_forms` checks their number and their ordering for all $m\ge30$ by checking the slopes and the value at $m=30$. All nonzero marks are disjoint across groups, so joining their zeros preserves injectivity and the edge spectrum.

| $T$ | $g$ | Certified cap profiles | Coverage |
|---:|---:|---:|:---|
| 9 | 5 | 23 | complete |
| 11 | 7 | 33 | complete |
| 12 | 7 | 42 | complete |
| 13 | 9 | 48 | complete |
| 14 | 9 | 57 | complete |
| 15 | 11 | 69 | complete |
| 16 | 11 | 78 | complete |
| 17 | 11 | 89 of 90 | compact |
| 18 | 13 | 106 | complete |
| 19 | 13 | 118 | complete |
| 20 | 13 | 129 of 134 | compact |
| 22 | 15 | 163 of 170 | compact |

The data keys `(s,d,p)` describe a profile; the number of bare vanes is determined by the group size. Each row is a triangle of mark indices, and its order is retained as recorded. [Regular groups](bulk-menu.json) · [Compact caps](compact-tails.json) · [Symbolic replay](check.py)

## Allocation and the partition bound

The regular menu entries `base` and `1` together cover 35 profiles at weight 12. The replay checks that, for every remaining weight 21 or 23 through 39, one of these groups can be removed while leaving a feasible profile. At weight at least 40, at least one of $b\ge12$, $s\ge6$, $d\ge4$, or $p\ge4$ holds, because the largest weight avoiding all four inequalities is $11+2(5)+3(3)+3(3)=39$. Each inequality gives a homogeneous weight-12 group in the two-entry menu. All intermediate weights $T+12j$ lie in the checked range or are at least 40.

Whenever $d\ge4$, first take four split-tip double vanes using `base`; otherwise take any feasible group from the pair. Repeat until the cap remains. The ordinary caps are complete. Every profile missing from a compact cap has $d\ge4$. Thus, if an omitted profile remains, every group removed previously was four split-tip double vanes. The replay checks that each omitted profile contains one more `base` group and leaves a profile covered by the complete cap of size $T-12$ (5, 8 or 10). Replace the original $L$-ruler construction by $L+1$ rulers and that smaller cap. Recompute $m$, $K$ and the cap gap for this alternate construction: its total order is still $12(L+1)+(T-12)=n$.

Fix the ruler system and its order. In the ordinary construction put `base` on the first $k$ rulers and `1` on the rest, for $k=0,\ldots,L$. The groups can be assigned in that order because whole vanes can be reordered. The same cap partition works for each of its supported profiles. The fallback uses `base` on all $L+1$ new rulers and one complete cap partition. Hence at most $L+2$ global partitions cover all profiles at a given order. This is an upper bound for this construction; no minimality is claimed.

The [whole-graph examples](examples.py) check all six ordinary choices $k=0,\ldots,5$ at order 77 and the fallback at the **same order**, using six explicit rulers for the fallback. They check the full vertex incidence and difference spectrum and find seven distinct partitions. The [main replay](check.py) also checks seven literal special-cap examples using five rulers; those are a separate four-menu construction and are not needed for the $L+2$ argument.

## Finite orders

For $1\le n\le70$, the combined certificates cover all 73,085 profiles: 62,064 with $p>0$, 9,725 with $p=0$ through order 67, and 1,296 with $p=0$ at orders 68–70. The first and third counts are checked by the [stacked finite replay](finite/README.md); the second by the existing [split-tip finite replay](../mixed-windmills/finite/README.md). Both reconstruct the graphs and directly check their incidences, labels and edge spectra. For each finite order the certificates use one common difference partition across these profiles. The examples replay compares the stacked and earlier split-tip partitions at orders 3–67; the stacked finite replay compares them at 68–70. At orders 1 and 2 there are no profiles with $p>0$. The replay and archives are standard-library only.

## A common partition even with same-tip doubles

Write $h=\lfloor p/2\rfloor$. If $b\ge2h$ and $b+2s\ge6h$, the original mixed-windmill partition works for every such profile. At orders below 68 this follows from the finite tables. At larger orders use the original twelve cap choices in the neighboring mixed construction.

Reserve $q=\min(h,L)$ ruler groups for pairs of same-tip doubles. Each of these groups also takes $k$ singles and $6-2k$ bare vanes for any $k=0,1,2$ on its original partition. Across these groups use $J=\min(s,2q)$ singles and $6q-2J$ bare vanes. The two inequalities give enough bare vanes whether $J=s$ or $J=2q$. If this fills all regular groups, the complete cap takes the remaining profile. Otherwise at most one same-tip double remains. Reserve its three triangles in the cap. Its remaining capacity is at least two. The other vanes have weights one, two or three, and the weight-12 packing lemma from the mixed proof fills the remaining regular groups. The cap realizes the final profile on the original partition. [Packing lemma](../mixed-windmills/README.md) · [Group witnesses](bulk-menu.json)

## Restricted obstruction

Among the 42 profiles on one 12-triangle regular group, the four stored menu partitions together cover 39; the remaining profiles are $(s,d,p)=(0,1,3),(0,2,2),(0,3,1)$. Independently, [obstruction.py](obstruction.py) enumerates all 46,656 placements of a doubled vane on the 36 generic marks and all packings of four such vanes using distinct marks and differences. It finds eight packings using four split-tip doubles, eight using four same-tip doubles, and none mixing them. The two sets of eight difference partitions are disjoint.

For an order divisible by three, within this specific grouped construction a full regular group in an all-double profile is therefore pure, and its fixed local partition determines its type. With fixed $T$ and fixed regular partitions, the cap can account for at most $T/3+1$ possible numbers of same-tip doubles. Covering the $n/3+1$ possible totals consequently requires at least $\lceil(n/3+1)/(T/3+1)\rceil$ such grouped partitions. This restriction uses these symbolic groups and their disjoint mark sets. It does **not** rule out a common partition using other placements.

## Run the checks

From this directory, with Python's standard library and the adjacent `mixed-windmills` artifact present:

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
python -I -B obstruction.py
python -I -B examples.py
python -I -B finite/check.py
python -I -B ../mixed-windmills/finite/check.py
```

The finite receipt contains SHA-256 hashes and counts by order. Run without `-O`, since the replays use assertions. The surrounding [bounded-pendant proof](../README.md) and the separate [Lean theorem for one pendant per vane](../windmill-lean/README.md) have their own stated scopes.

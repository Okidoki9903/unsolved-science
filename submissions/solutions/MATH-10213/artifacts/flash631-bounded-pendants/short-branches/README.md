# Split and chain branches at a common hub

Take $r\ge1$ branches that meet only at a common hub. Each branch consists of three triangles arranged as a path, with its two joints at distinct vertices of the middle triangle. The hub belongs either to an end triangle (a **chain branch**) or to the middle triangle (a **split branch**). The graph has $3r$ triangles and $6r+1$ vertices.

**Theorem.** For every $r\ge1$, one partition of the required edge differences into triples works for every choice of split and chain branches. Each graph has distinct nonnegative vertex labels, with the hub at zero. If $3r\equiv0,1\pmod4$, the edge differences are $1,\ldots,9r$; otherwise they are $1,\ldots,9r-1,9r+1$. Every difference occurs once, and every positive vertex label lies in the same set.

The fixed partition at order $3r$ is also the one in the [mixed-windmills construction](../mixed-windmills/README.md), which separately realizes all mixtures of bare, singly decorated, and split-tip double vanes at that order. The present result does not claim that arbitrary combinations of those vane types with chain branches use this partition.

The general construction relies on the existence of a defect-three perfect difference family of four-mark rulers for every $L\ge5$, proved by [Liu, Feng, Wang and Zhang, Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4). This is an external input; the replay checks the group identities and finite cases, not the ruler-existence theorem.

## Ruler groups and caps

Write $r=4L+s$, where $s\in\{3,4,5,6\}$. For $r\ge23$, $L\ge5$. Set $n=3r=12L+t$, where $t=3s\in\{9,12,15,18\}$. Use the six folded layers and the complementary cap in the [mixed-windmills proof](../mixed-windmills/README.md), with cap parameters $(t,g)=(9,5),(12,7),(15,11),(18,13)$.

For each ruler, the [bulk certificate](bulk.json) supplies either four split branches or four chain branches on the same 36 marks and zero. Both choices have exactly the same partition of the 36 edge differences into triangle triples. The [four cap certificates](combined-9.json) contain placements with each possible number $q=0,\ldots,s$ of chain branches; the remaining $s-q$ are split branches. Every placement for a given cap has the same partition of that cap's differences as the neighboring construction. The full lists are [9](combined-9.json), [12](combined-12.json), [15](combined-15.json), and [18](combined-18.json).

Given a desired total $c$ of chain branches, choose $k=\min(\lfloor c/4\rfloor,L)$ regular groups to be all-chain and the remaining groups all-split. Put $q=c-4k$ chains in the cap. If $k<L$, then $q\le3\le s$; otherwise $q=c-4L\le s$. This covers every $c\in\{0,\ldots,4L+s\}$. In interval form, the possible totals from each choice of $k$ are $[4k,4k+s]$, and these intervals cover $[0,4L+s]$ because $s\ge3$.

The ruler groups and cap use disjoint nonzero mark sets, so their placements meet only at zero. Each group retains its fixed difference partition as its branch types change. Their union therefore gives one partition for all profiles at the chosen order. The [symbolic replay](check.py) verifies the local triangle identities for every permitted value of the ruler parameters and reads the branch type from the triangle intersections.

For the regular group, indices 1 through 36 list the six mark layers first, and then the ruler differences in the order $A,B,C,A+B,B+C,A+B+C$; index 0 is the hub. Cap indices list the complementary marks in increasing numerical order, with 0 again the hub. The neighboring proof specifies the mark formulas and shows that the cap order is valid for $m=6L\ge30$.

## Finite and boundary checks

For $1\le r\le22$, the [literal certificates](completed-small.json) supply every $c=0,\ldots,r$: 275 cases in all. Their difference partitions match the [split-tip finite archive](../mixed-windmills/finite/README.md) at order $3r$. The checker compares sorted triangle-difference triples, so it does not require the triangle rows to appear in the same order.

The checker also constructs all 102 mixed profiles at $r=23,24,25,26$ using five explicit rulers. For each it checks the graph incidences, number of chain branches, vertex range, edge spectrum, and the complete partition against the neighboring construction. These finite examples supplement the symbolic group checks; they do not replace the external ruler theorem.

[Moulton's 1989 paper](https://combinatorialpress.com/ars/vol28/) proved the relevant labeling result for triangular snakes. A single three-triangle branch is a triangular snake when the hub is forgotten. For several branches sharing the hub, this family need not be a snake, so that earlier result alone does not establish the theorem above.

## Replay

With the adjacent `mixed-windmills` artifact present, run:

```powershell
. C:\myenv\Scripts\Activate.ps1
python -I -B check.py
```

The replay uses the Python standard library and assertions in the neighboring symbolic checker; run without `-O`. `python -I -B check.py --pure` checks the all-chain subfamily alone.

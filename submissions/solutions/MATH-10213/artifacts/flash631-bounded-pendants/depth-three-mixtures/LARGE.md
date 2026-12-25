# Windmills with four kinds of arm, at orders at least 68

A root triangle has two tips away from the hub. An arm is **bare** if it consists only of this triangle. A **single** has one further triangle at a tip. A **split** has one further triangle at each tip. A **chain** has one further triangle at a tip and a third triangle at a new vertex of the second. Write their respective counts as $(b,s,d,c)$ and put $n=b+2s+3d+3c$.

**Theorem.** For every $n\ge68$, choose a partition of the set

$$D_n=\{1,\ldots,3n-1\}\ \cup\ \{3n+\mathbf 1_{n\equiv2,3\pmod4}\}$$

into triples. One such choice works for every $(b,s,d,c)$ at that order. Give the hub label zero. The other vertices get distinct labels in $D_n$. On each triangle the three absolute edge differences form one triple in the partition, and every triple occurs exactly once.

## Rulers and the gaps they leave

Choose the pair $(t,g)$ according to $n\bmod12$ and write $n=12L+t$.

| Residue | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $t$ | 12 | 13 | 14 | 15 | 16 | 5 | 18 | 19 | 8 | 9 | 10 | 11 |
| $g$ | 7 | 9 | 9 | 11 | 11 | 1 | 13 | 13 | 5 | 5 | 5 | 7 |

Here $L\ge5$ because the largest possible $48+t$ is 67. The defect-three case of the perfect difference family theorem of Liu, Feng, Wang and Zhang supplies $L$ four-mark rulers whose six pairwise differences together use $3,4,\ldots,6L+2$ once each. Set $m=6L$, $a=4+g$ and $K=2m+a$. [Liu et al., Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4)

For a ruler with successive gaps $A,B,C$, write $x$ for any of its six positive differences, in the order $A,B,C,A+B,B+C,A+B+C$. Its 36 marks, ordered by layer and then by $x$, are

$$x,\quad K-x,\quad K+x,\quad 2K-x,\quad 2K+x,\quad 3K-x.$$

In layer order the six ranges over all rulers are the three pairs $jK+[3,m+2]$ and $(j+1)K-[3,m+2]$ for $j=0,1,2$. They are disjoint because $K>2(m+2)$. Each contains $m$ marks, each from just one ruler. The remaining $3t$ elements of $D_n$ belong to the **cap**. They are $1,2$, the intervals $(2j+1)m+[ja+3,(j+1)a-3]$ for $j=0,1,2$, the intervals $jK+[-2,2]$ for $j=1,2$, and the elements of $D_n$ larger than $3K-3$. Empty intervals contribute no marks.

## Using one ruler together with the cap

Fix the rulers and their order. Each ruler has one certified partition of its 36 differences. The cap also has one certified partition. Their union defines the partition of $D_n$ in the theorem. All 36 regular placements and all 625 cap placements in the certificate use the prescribed partition for their group. The checker subtracts integer coefficient vectors on each edge, so these are identities for every admissible choice of the rulers.

Set aside the last ruler and the cap. Together they have $12+t$ triangles. For most profiles a separate placement on each group already gives the required graph. The following are the only exceptions, in the order $(b,s,d,c)$.

| $t$ | Profiles requiring a joint placement |
|---:|---|
| 5 | $(0,1,2,3)$, $(0,1,3,2)$, $(0,4,0,3)$, $(2,0,2,3)$, $(2,0,3,2)$ |
| 8 | $(0,1,3,3)$, $(2,0,3,3)$ |
| 10 | $(0,2,3,3)$ |

At these eight profiles a triangle can use marks from both groups. For example, the $t=10$ chain placement uses the vertices $C,2K-B,3K$. Its last vertex comes from the cap, while its differences $2K-(B+C),K+B,3K-C$ all belong to the ruler. The joint certificate uses five coefficients in the order $(m,A,B,C,1)$. A regular mark with coefficients $(j,u,v,w)$ in $(K,A,B,C)$ becomes $(2j,u,v,w,aj)$. A cap mark $qm+e$ becomes $(q,0,0,0,e)$. Direct subtraction on the listed triangles gives precisely the union of the original partitions. Thus the eight placements leave the prescribed difference triples intact. Their nonzero vertex labels belong only to the cap and the last ruler and are distinct. Joining the other rulers at zero preserves that property.

## Removing one ruler at a time

If a multiset of arms has weight at least 40, it contains 12 bare arms, six singles, four splits, or four chains. Otherwise its total weight is at most $11+2\cdot5+3\cdot3+3\cdot3=39$. Each of the four homogeneous choices is among the regular placements. For weights 23 through 39, the checker enumerates every $(b,s,d,c)$ and verifies that some certified weight-12 profile fits coordinate by coordinate.

Remove regular groups until the last ruler and the cap remain. Immediately before the last removal there are $24+t\ge29$ triangles, so every removal is covered by the preceding argument. At the end use the certified placement for the remaining $12+t$ triangles. The integer coefficients fix the difference partition throughout this procedure, independent of the selected arm counts.

## Replaying the certificate

Run `python -I -B check_large.py` from this directory with Python 3.10 or later. The script needs only the standard library. It recovers the arm type from triangle intersections and checks each listed placement. It verifies all 2,845 profiles on the last ruler and cap, including the eight joint placements. At $L=5$ it also checks the entire difference spectrum for each residue and builds a full graph for each joint exception using four further bare regular groups. The uniform statement in $L$ uses the ruler existence theorem and the coefficient identities. [Checker](check_large.py) · [Certificate](groups.json.gz)

# Rosa labelings for windmills with pendants on either tip

Let $b,s,d$ be nonnegative integers with $n=b+2s+3d>0$. Take $b+s+d$ triangles sharing a vertex $h$. Leave $b$ vanes bare, attach a pendant triangle to one tip of each of $s$ vanes, and attach a pendant triangle to **each** tip of the other $d$ vanes. There are $n$ triangles, $2n+1$ vertices and $3n$ edges.

**Theorem.** At every order $n$, one partition of the required edge differences into triples works for every such $(b,s,d)$. Each graph has distinct nonnegative integer vertex labels with $h$ labeled zero. For $n\equiv0,1\pmod4$, the differences are $1,\ldots,3n$. For $n\equiv2,3\pmod4$, they are $1,\ldots,3n-1,3n+1$. Every difference occurs once, and every positive vertex label belongs to this same set. Each triple in the partition gives the three differences on a triangle.

This includes the cases of one pendant on every vane, two on every vane, and mixtures with bare vanes. Dyer, Payne, Shalaby and Wicks previously treated every two-pendant arrangement. Alkasasbeh, Dyer and Shalaby treated every three-pendant arrangement and a restricted four-pendant case at sufficiently large orders. Their graphs can have attachments outside the family defined here. Our statement allows the number of occupied tips to grow with the number of vanes. [Dyer et al.](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al., §4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=21)

For example, one doubly decorated vane has three triangles. Give them vertex labels $(0,4,10)$, $(4,1,6)$ and $(10,2,3)$. Their difference triples are $\{4,6,10\}$, $\{2,3,5\}$ and $\{1,7,8\}$. Taken together these are exactly $1,\ldots,8,10$, the required near-graceful spectrum.

## Twelve triangles from one ruler

For $L\ge5$, take $L$ four-mark rulers such that the six positive differences on each ruler together partition $[3,6L+2]$. Liu, Feng, Wang and Zhang prove that such a system exists for every $L\ge5$. Write $m=6L$ and choose a positive integer $g$ from the table below. Put $K=2m+4+g$. On a single ruler write the successive gaps as $A,B,C$. Its six differences are $A,B,C,A+B,B+C,A+B+C$. [Liu et al., Theorem 1.6](https://arxiv.org/pdf/2510.20446#page=4) · [Journal article](https://doi.org/10.1016/j.jcta.2026.106199)

For each of the six differences $x$ use six possible marks, in this order,

$$x,\quad K-x,\quad K+x,\quad 2K-x,\quad 2K+x,\quad 3K-x.$$

The certificate numbers these 36 marks by layer first and ruler difference second. Zero represents the common hub. Since $K>2(m+2)$, the six layers occupy disjoint intervals. Within each layer the mark uniquely determines $x$, and each $x$ belongs to a unique ruler. Thus every mark is positive and distinct across all these groups.

For each $(d,s)$ with $3d+2s\le12$, the certificate gives twelve triangles on marks from this ruler and zero. The checker subtracts the four integer coefficients of $(K,A,B,C)$ on each edge. Exactly one orientation is one of the 36 prescribed marks. This proves the edge identity for every permitted ruler because that mark is positive. The checker also requires that every mark occurs exactly once as a difference, that the triples form the same partition in all 19 profiles, and that the triangles have the declared incidence. It reads this incidence from the vertices. Root triangles have disjoint nonzero tips. Each other triangle uses one such tip and two private vertices, and each occupied tip occurs in only one pendant. [Local witnesses](groups.json) · [Coefficient and incidence checks](check.py)

## Filling the gaps between ruler intervals

Write $n=12L+t$. Choose $t$ and $g$ from this table according to $n\bmod12$. The last column counts the feasible local profiles, including the bare windmill.

| $n\bmod12$ | $t$ | $g$ | Profiles |
|---:|---:|---:|---:|
| 0 | 12 | 7 | 19 |
| 1 | 13 | 9 | 21 |
| 2 | 14 | 9 | 24 |
| 3 | 15 | 11 | 27 |
| 4 | 16 | 11 | 30 |
| 5 | 5 | 1 | 5 |
| 6 | 18 | 13 | 37 |
| 7 | 19 | 13 | 40 |
| 8 | 8 | 5 | 10 |
| 9 | 9 | 5 | 12 |
| 10 | 10 | 5 | 14 |
| 11 | 11 | 7 | 16 |

For every $n\ge68$ the chosen $L$ is at least five. Indeed an order in the same residue class below $60+t$ is at most $48+t\le67$. The six ruler intervals each have length $m$. They can be grouped in pairs

$$[jK+3,jK+m+2],\qquad [(j+1)K-m-2,(j+1)K-3],\qquad j=0,1,2.$$

It remains to handle the $3t$ missing differences. Put $a=4+g$, so that $K=2m+a$. First take 1 and 2. For each $j=0,1,2$ the gap inside the pair is $(2j+1)m+[ja+3,(j+1)a-3]$. Between the pairs take $jK+[-2,2]$ for $j=1,2$. After $3K-3$, the upper endpoint of the last used interval, take every remaining member of the required spectrum. For $t=8$ the last used interval already reaches $3n$. Intervals with lower endpoint above their upper endpoint contribute nothing.

These missing marks are the positive values of explicit forms $um+v$. The checker lists them in increasing order, checks their strict ordering at $m=30$ and checks that their slopes never decrease. They remain distinct throughout $m\ge30$. For each $t$ the certificate supplies a placement for every feasible local profile. Marks in these placements are indexed by their rank in the complement. Subtracting the two coefficients proves the edge identities. Within each $t$ all placements give the same partition of the missing differences. The vertex marks for this group lie outside the six ruler intervals, so it can share the hub with all $L$ ruler groups. [Coefficients, profiles and boundary counts](replay.json)

## Dividing the vanes into groups

A bare vane has weight 1, a singly decorated vane weight 2 and a doubly decorated vane weight 3. We need groups of weights $12,\ldots,12,t$ without cutting a vane in two. Every multiset of these weights with total at least 14 has a submultiset of weight 12.

To see this, let $u,v,w$ be the multiplicities of 1, 2 and 3. If $u\ge1$, the ones and twos make all sums from zero through $u+2v$. When $u+2v\ge2$, translating this interval by $0,3,\ldots,3w$ leaves no gaps. If $u+2v=1$, the total bound gives at least four threes. If $u=0$, make packets of three twos or two threes, each of weight 6. Fewer than two such packets would give a total at most $6+4+3=13$, allowing for the remainders. Thus two packets make 12. Five twos and one three show that the threshold 14 is sharp.

Remove a group of weight 12 repeatedly. Before the last removal the remaining weight is $12+t\ge17$. The final weight is exactly $t$. Apply each group's certified profile and join their vertices labeled zero. Different groups use disjoint nonzero marks and differences. This proves the graph has the required labeling. Fix the rulers and their order before choosing a profile. Each group's difference partition is fixed, so the global partition is independent of $(b,s,d)$.

## The finite orders and a diameter corollary

For $1\le n\le67$ the certificate archive supplies all 9,725 rooted profiles. Its separate checker reconstructs the triangles, recovers their shape and verifies the full set of differences with one partition per order. At $n=14,\ldots,18$ the partitions are shared with the earlier universal census. The symbolic checker also reconstructs 5,715 full graphs at the twelve orders $60+t$ using five published rulers. [Finite certificates and checker](finite/README.md) · [Earlier census](https://github.com/Okidoki9903/unsolved-science/pull/3946)

**Corollary.** Every triangular cactus of diameter at most four with at most one vertex of graph degree greater than four has Rosa's labeling. Here diameter counts ordinary graph edges. Make a tree with a node for each original vertex and triangle and join nodes by incidence. Each triangle node has degree three. All leaves are original vertices. Distances between original vertices in this tree are twice their distances in the cactus.

At diameter two or less the graph is a windmill or a single triangle. At diameter three the center of the incidence tree is a triangle node. All cut vertices lie in that central triangle. Choose its high-degree vertex when one exists, or any of its vertices otherwise. At most one additional triangle meets each of the other two central vertices, so at most two triangles miss the chosen vertex. The published two-pendant result applies. At diameter four the incidence tree has diameter eight. Its center is an original vertex $h$ because it is four incidence edges from the endpoints of a longest path. Every original vertex is within two graph edges of $h$. All triangles outside its windmill are pendants at tips of the central vanes. If every noncentral vertex has degree at most four, the main theorem applies. Otherwise let $v$ be the sole vertex of degree greater than four. The center $h$ is in exactly two vanes, since it is a cut vertex of degree at most four. Vertex $v$ must be a tip of one of those vanes. At most four triangles miss $v$ — the opposite vane, up to two pendants on that vane, and up to one on the other tip of $v$'s vane. The four-off-hub theorem and the earlier windmill result for at most three such triangles cover those cases. This last argument gives existence of a Rosa labeling. The fixed partition and prescribed hub in the main theorem apply to the stated mixed-vane family. [Four-off-hub proof](../README.md) · [Two-pendant result](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Published windmill theorem](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=21) · [Diameter-four structure, Dinu and Deepthi, §4](https://doi.org/10.1080/00927872.2025.2451726)

Run `python -I -B check.py` from this directory and `python -I -B check.py` from its `finite` subdirectory. Both use the standard library. The general mixed-vane proof uses the published ruler theorem and the symbolic identities above. The separate Lean theorem treats one pendant per vane. [Lean statement and instructions](../windmill-lean/README.md)

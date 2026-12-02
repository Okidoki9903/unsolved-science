# Rosa labelings when each branch has at most three triangles

Let G be a connected triangular cactus, so each block is a triangle. Choose a vertex h. Suppose every connected component of G with h deleted has at most six vertices. For every positive number n of triangles, G has an injective integer vertex labeling with label zero at h. Each positive vertex label belongs to the set of edge differences. Each member of that set occurs on exactly one edge. The set is 1 through 3n when n is 0 or 1 modulo 4. When n is 2 or 3 modulo 4, it is 1 through 3n−1 together with 3n+1.

For n ≥ 68, write n = 12L + T using the table below. Across all graphs satisfying the hypothesis at that n, at most L+1 partitions of the edge differences into triangle triples suffice.

## The five branches

The incidence tree of a triangular cactus has one node for each vertex and each triangle, with edges recording membership. Each branch at h starts at a different triangle incident with h. Deleting h from G leaves the two other vertices of each such triangle adjacent. A branch of k triangles therefore gives one component with 2k vertices. The root triangle contributes two, and each further triangle contributes two when it attaches at a previous vertex. Thus the six-vertex condition is equivalent to k ≤ 3 in every branch.

A branch of one triangle is bare. A branch of two triangles has one pendant. For three triangles, both extra triangles can meet the root. Their attachment points are then either its two distinct nonhub tips (a split) or one common tip (a stack). In the remaining case the second triangle meets the root, and the third meets the second at a fresh vertex (a chain). Write (b,s,d,p,c) for the respective counts. They have total weight n = b + 2s + 3d + 3p + 3c.

## Rulers and the end cap

Take L four-mark rulers whose positive differences partition the consecutive integers from 3 through 6L+2. Liu, Feng, Wang and Zhang prove their existence for every L ≥ 5. The table has exactly one T per residue modulo 12. Every order in that residue with L ≤ 4 is at most 48+T ≤ 67. [Liu et al., Theorem 1.6](https://arxiv.org/html/2510.20446v1#Thmtheorem1.6)

| n modulo 12 | T | g | Profiles on the cap | Joint profiles needed |
|---:|---:|---:|---:|---:|
| 0 | 12 | 7 | 81 | 0 |
| 1 | 13 | 9 | 94 | 2 |
| 2 | 14 | 9 | 116 | 0 |
| 3 | 15 | 11 | 150 | 0 |
| 4 | 16 | 11 | 172 | 0 |
| 5 | 5 | 1 | 9 | 21 |
| 6 | 18 | 13 | 256 | 0 |
| 7 | 19 | 13 | 290 | 0 |
| 8 | 8 | 5 | 26 | 12 |
| 9 | 9 | 5 | 39 | 2 |
| 10 | 10 | 5 | 46 | 8 |
| 11 | 11 | 7 | 59 | 4 |

Put m = 6L and K = 2m+4+g. For every positive ruler difference x use the marks x, K−x, K+x, 2K−x, 2K+x and 3K−x. For each j from 0 to 2 the two intervals of marks are [jK+3,jK+m+2] and [(j+1)K−m−2,(j+1)K−3]. These six intervals are disjoint because K > 2(m+2) and the minimum ruler difference is three. Within an interval, its mark determines x and hence the ruler. This gives 36 marks for each ruler.

The cap consists of the 3T remaining marks in the target spectrum. Its ordered list starts with 1 and 2. With a = 4+g, the gap inside pair j of intervals is (2j+1)m + [ja+3,(j+1)a−3]. The gap between consecutive pairs is jK + [−2,2] for j=1,2. Take the rest of the spectrum after 3K−3, omitting 3n in the two near-graceful residues. The function `cap_forms` implements these intervals and handles empty gaps. At the twelve listed values of g the intervals stay within the target spectrum. All cap marks are positive, distinct, and outside every ruler's marks.

On each ruler with successive gaps A,B,C the six positive differences are A,B,C,A+B,B+C,A+B+C. A regular placement uses marks with integer coordinates in (K,A,B,C). A cap mark has the form qm+v. On the union of one ruler and its cap the coordinates are in (m,A,B,C,1), using K=2m+4+g. Every recorded edge difference agrees, up to sign, with one prescribed mark as an integer coefficient vector. Positivity of that mark then fixes the absolute difference for any eligible rulers. Distinct nonzero marks remain distinct on evaluation by the interval argument.

## Allocating complete branches

The file `placements.json.gz` supplies two 12-triangle partitions, A and B (keys `base` and `1`). They carry 53 and 37 certified profiles respectively, with 63 in their union. The cap of size T carries every profile of that weight on one fixed partition. All records specify concrete vertex triples. The checker recovers the branch counts from the triples' shared vertices and obtains the edge differences by subtraction.

While two or more regular groups remain unfilled, remove a certified regular profile of weight 12. The current weight is at least 24+T ≥ 29. For current weights from 26 through 48, the checker enumerates all feasible profiles and verifies that each is the sum of one of the 63 regular profiles and a feasible remainder. At weight 49 or greater, at least one of b ≥ 12, s ≥ 6, d ≥ 4, p ≥ 4 or c ≥ 4 holds. Otherwise the weight is at most 11+2·5+3·3·3 = 48. Each of the five homogeneous groups has a certificate.

The remaining weight is T+12. Try to split it into a regular group and a cap. Across the twelve residues there are 49 profiles for which the two certified lists do not give a split. For each, the archive gives a joint placement on one ruler and the cap. Its difference triples still give exactly A or B on that ruler and the same fixed partition on the cap. Its vertex triples can use marks from the two sets. The other L−1 ruler groups use only their own marks. Identifying all vertices labeled zero therefore gives precisely the prescribed cactus. Each positive label belongs to the target spectrum, and all differences occur once.

Fix an order on the L rulers. For each k from zero through L choose A on the first k rulers and B on the rest. Any successful allocation can be reordered to fit this choice for k equal to its number of A groups. A joint placement can use any ruler with its designated partition because its coefficient identities hold for that ruler's own gaps. The resulting list of L+1 partitions works for all profiles of this order.

## Verification

Run `python -I -B check.py` beside `placements.json.gz` with assertions enabled. Python's standard library suffices. The verifier checks 1,338 cap profiles, 49 required joint profiles, both regular banks, and the exact finite allocation identity for each total from 26 through 48. It also reconstructs 61 full graphs on five explicit rulers, one for each cap and one for every exceptional joint profile. Each reconstruction uses both A and B and checks the complete incidence shape, all vertex labels, every edge difference, and every triangle's difference triple. [Checker](check.py) · [Certificate archive](placements.json.gz) · [Replay receipt](replay.json)

The four-arm theorem for bare, single, split, and chain arms covers every positive order and uses one fixed difference partition per order. [Four-arm theorem](../depth-three-mixtures/README.md)

## Orders 1 through 67

One partition at each order works for all five shapes. There are 329,341 rooted profiles in this finite range, counting each tuple once. With neither a stack nor a chain there are 9,725 profiles. The profiles containing only one of these two kinds add 52,338 for each kind. The remaining 214,940 profiles contain both a stack and a chain.

The final archive stores 5,842 seed labelings. For each seed, the verifier detects the branches from incidences and constructs replacements on disjoint sets of labels. A sum of the selected branch counts then describes an actual labeling on the original difference partition. The verifier can output all vertex triples for any requested mixed profile. The partition comparison checks that the four finite archives prescribe the same triples wherever they overlap. [Mixed finite proof and replay](finite/README.md) · [Check the partitions](finite/check_partitions.py)

## How many partitions are needed by this construction?

For the original two regular partitions and the 49 listed joint placements, all L+1 choices are necessary at every residue. With 207 additional joint placements, the number falls to 1+ceil(L/2) in nine of the twelve residues. For the other three residues it stays at L+1. Both numbers are necessary within the augmented placement scheme. [Spacing proof and replay](spacing/README.md)

Even if arbitrary partitions and joint placements are allowed on these formal marks, the number of partitions needed grows at least linearly in L. The proof uses disjoint gap coordinates for different rulers. It does not apply to extra identities from numerical substitutions. [Lower bound for formal ruler marks](FORMAL-PARTITIONS.md)

The same formal marks force at least $4L$ distinct triangles to meet one of two vertices. This limits extensions to four-triangle branches. [Two-vertex bound and coefficient check](two-vertex-bound/README.md)

For a separate positive result with four-triangle paths, see [one-, two- and four-triangle path mixtures](../four-block-mixtures/README.md).

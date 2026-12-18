# Joining two rooted triangular cacti by a long snake

Choose a root vertex in each of two triangular cacti with \(K\ge1\) triangles in total. Join the roots by a pure snake, using one private vertex in each end triangle. Write the final order as \(n=4m+e\), with \(e=-1,0,1,2\). If \(m\ge\max\{432,72(K+2)\}\), the resulting graph has the labeling required by Rosa's conjecture. One rooted piece may be a single vertex, so the same bound gives a long snake extension at any vertex of one cactus. The construction labels the entire graph from scratch and allows any degrees in the rooted pieces. [Two-end proof](two-terminal/README.md)

At ordinary orders the distinct edge differences are 1 through 3n. At hooked orders they are 1 through 3n−1, together with 3n+1, and the vertex labels skip 3n. A triangular snake is a chain in which neighboring triangles meet at one vertex, the two joints on every internal triangle are distinct, and all other pairs of triangles are disjoint.

## Consequences

* **Fixed branching patterns.** Record which branching points are triangles and which are shared vertices, suppress the intervening chains, and fix the resulting tree. If it has \(E\ge2\) segments, the lower limiting fraction of its unlabelled subdivisions with the required labeling is at least \(E/288^{E-1}\) in each order residue. A further count includes subdivisions with two long segments separated by any number of degree-three branching triangles. It gives a positive fraction even when the longest segment is at most five eighths of the total added length. [Several long segments](two-terminal/VOLUME.md) The qualifying family can have all segments growing proportionally to the order. [Counting argument and definition of the denominator](two-terminal/README.md#dominant-segments-on-a-fixed-skeleton)
* **Both ends and selected interior sites.** Put arbitrary rooted pieces at the ends and at any subset of an interval of interior triangles, including consecutive sites. For K added triangles at s active interior sites the sufficient bound is m ≥ max{432, 72(K+2)+24s}. The same difference partition works for every allowed location and every attached shape at that order. The proof counts inequivalent labelings on each fixed graph as well as different unlabelled graphs. [Simultaneous attachment theorem](two-terminal/MIXED.md)
* **Any fixed branching pattern.** On a long connecting chain a shared vertex may carry any prescribed number of offshoots, each leading to its own rooted piece. One extra end triangle removes the remaining parity restriction. For every fixed branching pattern, a positive limiting fraction of its subdivisions have a labeling in each order residue even when every segment grows proportionally to the total size. Each multi-segment path contributes the fraction given in the proof. [Arbitrary-degree theorem and count](two-terminal/HIGH-DEGREE.md) · [Graph checks](two-terminal/group-replay.json) · [End adjustment](two-terminal/absorption-replay.json)
* **Branches at shared vertices.** Two consecutive triangles on the connecting path can share a vertex with an offshoot triangle. Its free tip can carry any rooted triangular cactus. Such junctions can occur together with branches at private triangle vertices under the spacing and parity conditions in the proof. For three chains meeting at one vertex, the resulting lower limiting fraction is 37/27648 in each residue. [Shared-vertex proof and subdivision count](two-terminal/VERTEX.md) · [Independent graph checks](two-terminal/junction-replay.json)
* **Three growing arms.** Suppose three chains meet the three different vertices of a central triangle. A more economical choice of rows gives explicit labelings for a family whose fraction among all such shapes tends to 1/36, in each order residue. A subfamily with all three arms growing proportionally already has limiting fraction 11/1152, using the same denominator. For example, the ordinary construction at order 2,400 gives arms of 1,401, 972 and 26 triangles. [Ordinary orders](ordinary/README.md) · [Orders two modulo four](two/README.md) · [Orders three modulo four](third/README.md)

## Construction

A Skolem pair fixes three differences for each triangle. The proof starts with a bank of pairs whose differences together have the required spectrum. It places most of those triangles in a snake. The remaining triangles must realize the exact intersections of the given cactus. Two separated intervals of labels allow a triangle to share any prescribed old vertex while adding two fresh labels. At each step earlier labels and already-used rows rule out fewer choices than the bank provides. Choosing the sign toward the middle of the interval makes the same estimate work at arbitrary depth. Two additional donated rows create the two attachment points. The first uses the free exterior endpoint of the opening triangle. The second uses the private tip of the last triangle. [Slot inventories and choice of fresh labels](rooted/README.md) · [End placements and tighter donor count](two-terminal/README.md)

## Prior work and scope

Moulton proved the labeling result for pure triangular snakes. Dyer, Payne, Shalaby and Wicks used Skolem-type sequences for windmill families. Alkasasbeh, Dyer and Shalaby discuss further windmill families and the question of using a Skolem construction for snakes. Earlier catalog submissions cover parity, finite orders, specified hubs and cut paths. The statement here concerns a sufficiently long snake between two prescribed roots, including arbitrary branching in both pieces. Rosa's conjecture for an arbitrary cactus at an arbitrary order remains open. [Moulton's result and later work, as discussed in the 2025 paper](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [2012 windmill constructions](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Finite catalog search](https://github.com/Okidoki9903/unsolved-science/pull/2160) · [Cut-path submission](https://github.com/Okidoki9903/unsolved-science/pull/3794) · [Earlier rooted fan extension](https://github.com/Okidoki9903/unsolved-science/pull/3754)

## Verification

Each Python checker uses the standard library and runs on one processor. From this directory the following commands verify vertex identities, prescribed intersections, and the individual and combined edge differences. The two-end replay independently reconstructs incidence and scores 156 graphs totaling 516,254 triangles, including 48 with a single-vertex piece. The earlier single-end construction has its own replay on 22 complete graphs totaling 1,933,463 triangles. The internal replay includes a root of degree 28. The three arm-specific runs check 8,267 complete constructions. [Two-end receipt](two-terminal/replay.json) · [Earlier single-end proof](terminal/README.md) · [Earlier single-end receipt](terminal/replay.json) · [Internal receipt](rooted/replay.json)

```text
python -I -B -O two-terminal/audit.py
python -I -B -O two-terminal/mixed_audit.py
python -I -B -O two-terminal/junction_audit.py
python -I -B two-terminal/high_degree_bounds.py
python -I -B -O two-terminal/group_audit.py
python -I -B -O two-terminal/absorption_audit.py
python -I -B -O two-terminal/count_audit.py
python -I -B -O terminal/check.py
python -I -B -O rooted/check.py
python -I -B -O ordinary/check.py
python -I -B -O two/check.py
python -I -B -O third/check.py
```

Lean checks the signed single-row placements, their interval bounds, distinct joints and tips, and reflection. It also bounds the number of rows surviving the literal filter on low labels, high labels and previously used rows. The proof of the bound uses the spacing of six between candidates. It yields a free donor at each step under the mixed-site size assumption and the stated occupancy counts. The written proofs derive those counts from the graph, check the bank inventories and incidences, and count the unlabelled shapes. [Lean source](ThreeArms.lean)

# Rosa labelings for triangular cactus families

Choose a vertex $h$ of a triangular cactus and delete it. If every component left behind has at most six vertices, the graph has Rosa's labeling at every positive order, with $h$ labeled zero. This covers all five rooted shapes with up to three triangles per branch, in any combination. Through 67 triangles a single partition per order covers all 329,341 rooted profiles. At larger sizes the proof uses two regular ruler partitions and 49 joint placements. [Proof for the five branch shapes](small-branches/README.md)

For paths of one, two or four triangles attached at a common hub, write their counts as $a,s,q$. When $2q\le a+2s$, every such graph has Rosa's labeling with zero at the hub. At each fixed order one partition works for all profiles in this range. The proof also covers every feasible profile through order 67 and a larger range at higher orders. [Four-block path mixtures](four-block-mixtures/README.md)

The five-branch construction above needs at most $1+\lceil L/2\rceil$ partitions in nine of the twelve cap residues; the other three retain the $L+1$ bound within the recorded scheme. A separate coefficient argument forces at least $4L$ distinct triangles to meet zero or $3K$ in the specified formal ruler alphabet. It is an obstruction to that alphabet, not to Rosa labelings in general. [Spacing result](small-branches/spacing/README.md) · [Formal two-vertex bound](small-branches/two-vertex-bound/README.md)

If each vertex other than $h$ belongs to at most two triangles, only four of these branch types occur. For this subfamily, one partition of the differences per order works for every shape, at **every positive order**. The finite certificates cover all 62,063 four-type profiles through 67. [Four-type proof and certificates](depth-three-mixtures/README.md)

Every windmill with **at most two pendant triangles per vane** has Rosa's labeling at every positive order. This includes mixtures where both pendants meet the same tip and others where they meet opposite tips. All 73,085 profiles through order 70 use one partition per order. At larger orders a list of at most $L+2$ partitions suffices, with $L$ defined by the ruler construction. A separate result lets each branch be a path of three triangles with either its end or its middle triangle meeting the common hub. One partition per order works for all such mixtures. [Two pendants in either position](stacked-windmills/README.md) · [Three-triangle paths at a common hub](short-branches/README.md)

Allow a pendant triangle on either or both tips of each hub vane. For every order and every mix of bare, singly decorated and doubly decorated vanes, one partition of the edge differences works for all the shapes of that order. The proof covers all orders from 68 upward by a uniform construction. A separate archive gives all 9,725 smaller rooted labelings. Combining this result with the four-off-hub theorem proves Rosa's labeling for every triangular cactus of diameter at most four with at most one vertex of degree greater than four. [Mixed windmill proof, certificates and diameter corollary](mixed-windmills/README.md)

Take a windmill and attach a pendant triangle to one tip on each of any number of different vanes. For every total of $n$ triangles and every pendant count from zero through $\lfloor n/2\rfloor$, this graph has the labeling predicted by Rosa. At each fixed order the **same partition of edge differences into triangle triples** works for all those counts. The proof gives the construction at every large order and checks all 1,055 smaller cases. [Proof, tables and replay](independent-windmills/README.md)

For the case with one pendant on **every** vane, Lean 4.36.0 checks an all-order proof from the published existence of four-mark difference rulers. The theorem specifies the graph vertices and edges, vertex injectivity, and the exact set of edge lengths. Its only external mathematical premise is Liu, Feng, Wang and Zhang's ruler theorem. [Lean proof and replay](windmill-lean/README.md) · [Construction](equal-arms/README.md) · [Published ruler theorem](https://doi.org/10.1016/j.jcta.2026.106199)

An earlier, stronger structural property holds at two infinite sequences of orders: the labeling preserves the consecutive labels of a tree inside the cactus. At each of the two residues, the ratio of successive certified orders tends to one. [Tree lifting, witnesses and limits](tree-lift/TREE-LIFT.md)


Let $G$ be a triangular cactus with $N$ blocks and choose any vertex $o$ as its hub. If $d$ blocks do not contain $o$ and $N\ge378d+94$, then $G$ has the labeling predicted by Rosa, with $o$ labeled zero. Equivalently, start with any unlabelled rooted triangular cactus and add plain triangles at its chosen hub until the total order reaches the bound. Every larger total order works as well.

The proof assigns three colors to the rooted core and uses the color marks to construct its labeling. If the core has $e$ triangles after removing plain hub triangles, the construction uses an ordinary affine seed of order $S=9p+4$ with $p=4\lceil7e/4\rceil$. This gives the sharper sufficient order $N\ge27p+13$ for that core. Since $e\le2d$, the general bound is linear in $d$. [Linear bound and construction](linear/README.md)

## Keeping the original labels at prescribed attachment sites

Start with any supplied Rosa labeling of a triangular cactus with $q=3n$ edges. At any prescribed positive old label, attach one triangle, and attach the rest at the vertex labeled zero. Every old label can be kept with $K=8q+4$ added triangles for an ordinary input, or $K=26q+13$ for a strict near-graceful input. Every $K$ from $26q+13$ and $80q+40$, respectively, also works. The construction handles a multiset of positive old sites, with a larger bound depending on the number of spaced groups. It also permits finite ordered branches when extra root triangles are allowed.

Any such extension needs at least $2q+1$ added triangles. For an ordinary input, the stronger bound $2q+2$ at a positive site requires **every** new triangle to be pendant at an old vertex. A checked counterexample shows why that condition matters. These are written arguments with finite replays, not new Lean proofs. The root-only preservation case was already considered in [Alkasasbeh et al., preprint, Theorem 4.3](https://arxiv.org/pdf/2006.16396#page=26); the published paper uses [the two row forms](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=19). [Persistence proof and replay](persistence/PERSISTENCE.md) · [Referee report](persistence/REFEREE.md)

## Two prescribed vertices

For any two distinct marked vertices $u,v$, let $d$ count the triangles that contain neither. Then $N\ge1134d+1420$ suffices for Rosa's labeling. More generally, start with any fixed triangular cactus of $e\ge1$ triangles and any two distinct vertices in it. Attach bare triangles at those vertices in any split that brings the total order to $N\ge567e+286$. The construction labels the vertex receiving the larger added fan zero. The two marked vertices may be arbitrarily far apart.

The proof places the second marked vertex in the high band of the affine seed. A Langford pairing fills the middle differences. Reflections preserve the differences of the middle triangles, and a sparse graph records which of them must move together to avoid repeated labels. Its connected components allow every required split. The written proof also shows why at most $2d+2$ triangles need to remain after removing the two bare fans. [Two-marked-vertex proof and replay](two-hubs/README.md)

## Three prescribed vertices

Mark any three distinct vertices. If $d$ counts triangles containing none of them, $N\ge44982d+102601$ suffices for Rosa's labeling. In the fixed-core form, any division of the added triangles among three marked vertices of an $e$-triangle core works at total order $N\ge22491e+12637$. The mark receiving the largest added fan can have label zero.

The affine seed places the second mark in the high band. If the third mark is also high, reflect triangles to both marks. If it is low, translate selected triangles to it and reflect the pairs that would otherwise cause a collision. The proof bounds how many additional pairs must move even when the two smaller fans have nearly equal sizes. [Three-marked-vertex proof and replay](three-hubs/README.md)

## Four or five triangles away from a hub

Let $G$ be a connected graph whose blocks are triangles, and let $N$ be its number of blocks. Suppose there is a vertex $v$ in exactly $N-4$ or $N-5$ blocks. Then $G$ is graceful for $N\equiv0,1\pmod4$ and near graceful for $N\equiv2,3\pmod4$, at every feasible order $N$.

The hub and its incident triangles form a Dutch windmill. The off-hub blocks can attach at any non-hub vertex, including vertices on an earlier off-hub triangle. The result allows multiple attachments on a single vane and chains extending away from it. Here the order is the block count. A graceful labeling assigns distinct vertex labels in $[0,3N]$ with edge differences $1,\ldots,3N$. For near gracefulness, the vertex range ends at $3N+1$ and the edge difference $3N$ is replaced by $3N+1$.

The known result for at most three pendant triangles then implies that any counterexample to Rosa's conjecture has at least six triangles away from each vertex. The full conjecture remains open. [Alkasasbeh, Dyer and Shalaby, Theorem 4.1](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=21)

## Finite list of attachment types

Make an incidence tree whose nodes are the vertices and the triangular blocks, with adjacency given by containment. Root it at $v$. Each block node has two child vertex nodes, and each vertex node has an unordered multiset of child blocks. This tree determines the rooted graph, since making each block's three vertices mutually adjacent recovers its edges. In particular, equality of the recursively sorted incidence descriptions is equivalent to rooted isomorphism.

Remove the root's unadorned vanes, meaning those whose two non-hub vertices have no children. Each remaining vane is a rooted block subtree of size $s\ge2$ that contributes $s-1$ off-hub blocks. The resulting core is the unordered multiset of these subtrees. To enumerate it, build all vertex subtrees of size $k$ by taking multisets of block subtrees whose sizes add to $k$. Build a block subtree of size $s$ from an unordered pair of vertex subtrees with total size $s-1$. The computation alternates these two recurrences in increasing size, starting with an empty leaf vertex. At the root take multisets of nontrivial block subtrees with the sum of the modified weights $s-1$ equal to four or five. The recurrences give every possibility and treat equal subtrees as indistinguishable. Restore plain vanes to reach a given $N$.

| Off-hub blocks | One decorated vane | Two | Three | Four | Five | Total |
|---|---:|---:|---:|---:|---:|---:|
| Four | 21 | 13 | 3 | 1 | 0 | 38 |
| Five | 60 | 42 | 13 | 3 | 1 | 119 |

A core with $k$ decorated vanes is feasible starting at $N=k+s$, where $s$ is the number of off-hub triangles. The enumerator applies to a marked hub. At small orders, a graph with multiple possible hubs can occur under different rooted descriptions. Each description still receives a valid labeling.

## Extending a certified prefix

For every core, the certificate gives a prefix with $r$ blocks, including any extra plain vanes used by the seed. The hub label is zero. Each vertex label is either a fixed integer in $[0,r]$, or has the form $N+h$ for $1\le h\le2r$. The latter label is stored as $-h$. The seed checker verifies distinct symbolic vertex labels and the multiset of symbolic edge lengths

$$
\{1,\ldots,r\}\ \cup\ \{N+1,\ldots,N+2r\}.
$$

This check uses the slope and constant of each difference. For a high–low edge the sign is fixed for every $N\ge r$, since the high label exceeds $r$. These symbolic conditions preserve injectivity and the claimed lengths at every such $N$.

For $N\ge3r+1$ set $m=N-r$ and $d=r+1$. A perfect Langford sequence of order $m$ and defect $d$ pairs the positions $1$ through $2m$ with differences $d$ through $d+m-1$, each once. A hooked sequence instead pairs positions $1$ through $2m+1$ except position $2m$. The perfect existence conditions are $m\ge2d-1$ and $m\bmod4\in\{0,1\}$ for odd $d$, or $\{0,3\}$ for even $d$. The hooked conditions are $m(m-2d+1)+2\ge0$ and the complementary residues. [Simpson 1983](https://doi.org/10.1016/0012-365X(83)90008-0) · [Alkasasbeh, Dyer and Shalaby 2025, Theorem 2.4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=4)

Our size bound gives $m\ge2d-1$ and implies the hooked inequality. Each prefix has $r\equiv0$ or $1\pmod4$. If $r\equiv0$, then $d$ is odd and $m\equiv N\pmod4$. If $r\equiv1$, then $d$ is even and $m\equiv N-1\pmod4$. Thus a perfect suffix exists for $N\equiv0,1$ and a hooked suffix exists for $N\equiv2,3$.

For every suffix pair $(a,b)$, add a triangle with labels $(0,N+2r+a,N+2r+b)$. The new vertices lie above the seed's labels and use every suffix position exactly once. Its non-hub edge has difference $b-a$, and these differences run from $r+1$ through $N$. The hub edge lengths run from $N+2r+1$ through $3N$ in the perfect case. In the hooked case this same interval drops $3N$ and includes $3N+1$, since the hole is $N+2r+2m=3N$. Combining with the symbolic prefix gives exactly the required label ranges and edge lengths. All new triangles are plain vanes, so they preserve the rooted core.

## Certificates and replay

| Off-hub blocks | Prefix orders and frequencies | Uniform extension threshold | Other finite labelings |
|---|---|---:|---:|
| Four | 5 for 19 types, 8 for 19 | 25 | 529 |
| Five | 8 for 115 types, 9 for 3, 12 for 1 | 37 | 2,082 |

Each type has its certified prefix at order $r$ and a literal labeling at each remaining feasible order below $3r+1$. The datasets list the parent vertex of each core triangle in attachment order, the affine seed labels, and literal labels indexed by the exceptional orders. Vertex 0 is the hub. Triangle $i$, starting at index 0, adds vertices $2i+1$ and $2i+2$. Plain vanes are appended in the same convention. The flash631 tables and suffix controls were generated for this work. [Four-triangle certificates](four.json) · [Five-triangle certificates](five.json) · [Suffix controls](suffix-controls.json)

From this directory run the standard-library checker.

~~~sh
python -S -B verify.py
~~~

The checker regenerates the class inventory, rejects invalid parents and duplicate cores, verifies seed ranges and the full edge difference multisets, and checks exact coverage of every exceptional order. It also evaluates each seed with independently generated Langford data at the first four orders from its threshold onward, giving 628 literal checks across all four residues. The general all-order step uses Simpson's theorem. [Verification record](verification.json)

The independent two-vertex replay runs from this directory and uses the same linear seed implementation. It checks 944 marked core histories and constructs 296 literal labelings. [Replay program](two-hubs/check_two.py) · [Exact record](two-hubs/verification.json)

~~~sh
python -I -B two-hubs/check_two.py linear/linear.py
~~~

The three-vertex replay verifies the residue choices and slot selections, plus 60 full both-high and 44 full mixed-high/low labelings. The mixed controls exercise all four order residues. [Three-vertex check commands](three-hubs/README.md#replay) · [Exact record](three-hubs/verification.json)

## Lean proof

The theorem `affineSeed` checks that evaluating valid symbolic seed labels preserves vertex injectivity and gives exactly the required prefix edge differences. The theorem `extension` checks the endpoints, vertex-label range, and exact edge differences after adjoining triangles from any supplied perfect or hooked pairing with the stated properties. The `CactusLinear` lemmas verify the mark intervals, finite choice, replacement edge identities, separation of labels, and threshold arithmetic. The `CactusTwo` lemmas check the two-vertex label ranges, collision equation, edge bound, fan sizes, congruences and thresholds. The `CactusThree` lemmas check the common residue witness, head and suffix parameters, translation bounds and the three-vertex thresholds. The written proofs give the incidence-tree, component and slot-selection arguments and use Simpson's existence theorem. [Lean source](Extend.lean) · [Linear replay](linear/verification.json)

## Earlier work

The 2025 paper proves the case of up to three pendant triangles and handles a restricted four-pendant class in Theorem 4.2. That theorem assumes sufficiently large order and a pendant attached to a vane containing no other pendants. The construction here uses the same Langford extension method. Its prefix and exceptional-order certificates cover every arrangement of four or five off-hub triangles. [Alkasasbeh, Dyer and Shalaby, Corollary 3.4 and Theorems 4.1–4.2](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)

Dyer et al. extend labeled pendant configurations with Langford pairings, and Alkasasbeh's thesis considers extending a labeled graph at a vertex labeled zero. The linear construction builds a starting affine labeling for every rooted core. It uses the extremal pairing pattern given by Bubear and Hall. The executable replay uses Köhler's ordinary Skolem pairing as presented by Dyer et al. [Dyer et al., Corollary 4.1](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=17) · [Alkasasbeh, Theorem 2.4.3](https://files01.core.ac.uk/download/491343147.pdf#page=66) · [Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10) · [Dyer et al., Table 8](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=16)

The separate submission by borisalmonacid reports a finite census of all 45,005 triangular cacti through 13 blocks. It covers more shapes at those orders. The certificates here are independently generated and address an all-order family. [PR #2160](https://github.com/Okidoki9903/unsolved-science/pull/2160)

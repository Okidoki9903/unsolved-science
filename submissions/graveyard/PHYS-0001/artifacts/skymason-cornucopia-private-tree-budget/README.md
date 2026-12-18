# PHYS-0001: Cornucopia simultaneous private-tree weight-reduction screen

The seven input stabilizer matrix pairs are synthesized from the affine permutations and shift parameters of [Lu et al., Quantum error correction at ultra-low overhead](https://arxiv.org/html/2608.02773v2), equations 1 and 3–5 and Extended Data Table 1. The replay checks exact binary ranks and all opposite check overlaps. Each sector has rank 9q-2, check weight 12, and qubit degree three. Distances in the receipt identify the original reported examples; we do not recalculate distance or noise thresholds. No code, matrix dump, or credential from elsewhere is bundled.

## Scope

Choose any independent subset of the canonical rows spanning each original CSS stabilizer space. Split each selected row into a private tree by partitioning its old support over tree vertices. Each edge is a fresh data qubit in precisely its two endpoint generators of that sector. Its opposite-sector compatible incidences can be arbitrary. Mixed auxiliary X/Z measurement and removal recover the same old spaces. Both sectors may be split simultaneously, in either order or interleaved, provided their final groups have this structure. The primary bounds are for ordinary reduced trees: no edge with an empty old-data side and no empty degree-two node. We give explicit weaker corrections for the other trees. Shared edge qubits, noncanonical original row bases, and other recovery maps are not excluded.

For an edge in one sector, sum the final generators on one side of its tree. The only incompatible auxiliary left in that sum is the edge itself. Sum all generators of any selected opposite tree; its incompatible auxiliaries cancel. Their old-data restrictions are the corresponding cut and opposite original row. Commutation forces the summed opposite tree to act on that edge's auxiliary exactly when its original row meets the cut oddly. Each such original row forces at least one opposite compatible incidence. This argument does not assume that a given compatible auxiliary lands at any particular opposite tree vertex.

## Full cut profiles and omitted-row corrections

Every original row has 12 sites. For each row we enumerate the syndrome of all nontrivial subsets on the opposite canonical checks, and retain the minimum at each size 1 through 6; complement gives the rest. For n=900 through 2844 all rows have the strong profile (3,4,5,4,5,4), and all full opposite overlaps are 0 or 2. The n=576 code additionally has 32 weak rows in each sector with profile (3,4,5,4,3,2); it has some four-site overlaps. The n=252 input has more weak profiles and no exclusion is reported for it.

Any reduced tree for a weight-12 original row has at least two edges with at least two data sites on each side. After deleting the one-site leaves, let h be the number of remaining edges. The remaining vertices have 6(h+1) available check incidences. Internal edges use 2h. Each stripped leaf uses an incidence at its attachment vertex, accounting for that leaf's one old site. Hence 12<=4h+6. It follows that with all opposite rows present, a strong-profile tree with e edges costs at least 3e+2 compatible incidences. For a weak-profile tree the only negative surplus relative to 3 is at a balanced size-six cut. Such an edge is unique in a reduced tree: along a path successive cuts strictly differ in subtree data count, because each intervening vertex holds an old site or has a nonempty branch off the path. A weak tree costs at least 3e-1.

Exactly two opposite canonical rows are omitted per sector when a basis is selected. Here is a joint bound on their effects, also covering four-site overlaps. On an edge with cut minimum m, write t for its number of omitted rows meeting the cut oddly (t<=2). When m>=3, the surplus m-3 offsets part of the deletion, leaving a possible deficit of at most t*max(0,1-(m-3)/2) below 3. When m=2, charge the single weak balanced edge's baseline deficit of one separately; then the remaining deletion charge is at most t. For a fixed omitted opposite row with 2s sites on the original check, its odd-cut edges decompose into s edge-disjoint paths pairing those sites. On a reduced tree, each such path sees each cut size at most once, counting a side consistently from its first endpoint. Summing the per-edge deletion charges along sizes 1 through 11 gives at most 4.5 per path for a strong tree and seven for a weak tree. For a strong tree affected by an omission we also discard the otherwise guaranteed +2 baseline, charging it at most once per touching omission as a safe upper bound. Thus an omitted check is charged at most the sum, over its opposite neighbors, of their path budget times half their overlap size, plus two for each strong neighbor. The replay sums the largest two charges in each omitted sector, without assuming which canonical rows are omitted.

Write r=n-k, W for the number of weak original canonical rows (an upper bound on the number retained), and L for the total omitted-row charge. For ordinary reduced trees with a total of a new data qubits, the recovered opposite incidences are at least 3a+2r-3W-L. Comparing this with the final total capacity 6(r+a) and the mandatory 12r+2a original and same-sector incidences gives

    a >= 8r - 3W - L.

For general trees, let e0 count empty-side edges and u count contracted empty degree-two vertices after empty sides are stripped. Repeated nonempty cuts on contracted chains have at least one actual opposite incidence per edge in the strong-only cases (minimum three minus at most two omissions), and at least zero at n=576. Thus the corresponding bounds hold for a+3e0+2u on the strong-only inputs and for a+3e0+3u at n=576. These weaker inequalities do not rule out designs with enough empty structure.

## Results: ordinary reduced trees

| Input n | Logical k | Minimum added | Maximum added for 15% |
|---:|---:|---:|---:|
| 576 | 292 | 1,600 | 1,370 |
| 900 | 454 | 3,100 | 2,126 |
| 1,044 | 526 | 3,676 | 2,462 |
| 1,764 | 886 | 6,556 | 4,142 |
| 2,304 | 1,156 | 8,716 | 5,402 |
| 2,844 | 1,426 | 10,876 | 6,662 |

The six exclusions are finite and rate-based. They do not claim that all Cornucopia parameters or all ways to reduce check weight are excluded. For the 576-qubit control the visible starting rate is 292/576, but the derived final cap is 292/2176 (about 13.42%). The opposite-sector parity cost prevents the simple split despite that initial rate headroom.

    python screen.py | cmp - receipt.json

The script uses only the Python standard library. The overlap census is checked in both directions. Local syndrome maps are built from the actual column incidences; only equivalent renumberings are cached.

# Finite triangular cactus certificates: orders 14–18

## What an arbitrary input table can label

The census uses one selected table for every shape of each checked order. An additional theorem reverses those quantifiers on a restricted family. With K leaf triangles on either or both tips of prescribed windmill vanes, every table works at n ≥ 86K. Allowing arbitrary rooted pieces on one tip of each decorated vane, n ≥ 10,000(K+1) suffices for K off-hub triangles. The proofs preserve each input row's three edge lengths. [Every-table construction](every-table/EVERY-TABLE.md) · [Arbitrary rooted pieces](every-table/ROOTED-FOREST.md)

With leaves on the other tip of each decorated vane, every supplied table still works at n ≥ 24,000(K+1). If each edge of a chosen branching tree on the second tip uses two triangles, every table works at sufficiently large n for fixed K. The latter result uses Szemerédi’s theorem and has no practical cutoff. [Two decorated tips](every-table/SPLIT.md)

The standalone checker enumerates all 686 tables through order eight, and compares its allowed placements with direct calculations on physical labels. The separate rooted-forest replay records both the successful examples and four smaller cases where the chosen search ran out of choices. Lean proves local row identities, candidate recovery, a finite pruning lemma and numerical bounds. The written proofs establish the full graph statements. [Computation and controls](every-table/CHECKS.md) · [Lean scope](every-table/LEAN-CHECK.md) · [Rooted-forest replay](every-table/forest-replay.json)

At each n ≥ 1024(K+1), a single explicit table accepts all shapes with K triangles away from a marked hub, including arbitrary branching at both tips of a vane. For a fixed budget b, at most 1480(b+1)+3 prescribed pairs suffice at n ≥ 4800(b+1). Every valid completion of those pairs works for every shape with K ≤ b. The [earlier one-hub proof](https://github.com/Okidoki9903/unsolved-science/pull/3754) selects pairs for the graph it is given and reaches a smaller order. [Both-tip construction](every-table/UNIFORM.md) · [Sparse prescription](every-table/SPARSE.md)

For a given budget b, a single seed of order M can also be used in larger tables. When M is 4 modulo 12, M ≥ 1024(b+1) and n ≥ 9M+13, at least 2^t distinct tables each label every shape under that budget, with t = 4 floor((n−1−3M)/36). The count distinguishes sets of pairs even after their rows are reordered. The proof uses classical Langford existence and a threefold expansion. [Translated-seed proof and checks](every-table/TEMPLATE.md)

## Complete finite orders

For every unlabelled triangular cactus with 14, 15, 16, 17 or 18 triangles, the recorded computation found a literal Rosa labeling. The inventories contain 98,473, 321,572, 1,063,146, 3,552,563 and 11,982,142 shapes, respectively, for a total of 17,017,896. The general conjecture remains open. The original order-14–16 records and a separate fixed-partition stream for orders 15–18 passed a compiled Lean checker. Lean proves the labels of individual accepted records; the topology, completeness and fixed-partition checks lie outside that proof. The written counting argument and separate Python checks support the graph census. [Lean proofs and replay](LEAN.md)

For a cactus with `n` triangles there are `2n+1` vertices and `3n` edges. At orders 14, 15 and 18 the labels are distinct and lie in `{0, ..., 3n-1, 3n+1}`. The edge differences are exactly `{1, ..., 3n-1, 3n+1}`. This convention excludes vertex label `3n`; it is stricter than the usual near-graceful vertex convention. At orders 16 and 17, labels are distinct and lie in `{0, ..., 3n}`, with edge differences exactly `{1, ..., 3n}`: an ordinary graceful labeling.

## What the checker verifies

Each certificate record lists the triangles and one label for every vertex. The checker builds the triangle–vertex incidence graph and verifies that it is a tree. Each triangle node has degree three; consequently the record is a connected triangular cactus. It checks the label range, the forbidden label where applicable, and every edge difference.

To reject duplicates, the checker finds a diameter of the incidence tree and encodes the rooted tree at its unique center. It uses different delimiters for triangle and vertex nodes and sorts child codes. Equality of these complete codes is equivalent to type-preserving tree isomorphism. The triangles and incidences determine the cactus, so equal codes represent the same unlabelled graph.

For completeness, a separate exact count uses rooted multisets and tree dissymmetry. Let `R(x)` count vertex-rooted cacti by triangle count, including the single vertex, and let `B(x) = x (R(x)^2 + R(x^2))/2`. A branch is a triangle with an unordered pair of rooted cacti attached to it; a rooted cactus is a multiset of branches. Thus `R(x) = product_{j>=1} (1-x^j)^(-[x^j]B(x))`. Marking a triangle, a vertex or an incidence edge gives

```text
U(x) = R(x) + x (R(x)^3 + 3 R(x) R(x^2) + 2 R(x^3))/6 - R(x) B(x).
```

The checker evaluates these finite series with integer arithmetic. The number of distinct valid records equals the corresponding coefficient of `U` for each order. This supplies the completeness argument; see also [Leroux, 2004, section 3.2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v11i1r32/pdf/0#page=20).

| Triangles | Shapes and valid witnesses | Label type | Typed diameter-code SHA-256 |
|---:|---:|---|---|
| 14 | 98,473 | Strict near-graceful | `fdb7fe986b11995d20522c6a810c26fd5608c2bad830edf43c34c1a7a0199432` |
| 15 | 321,572 | Strict near-graceful | `7e7322b4d49dce9af8a9a00549f4335c7846242228adee69ac6b81994fbea9f0` |
| 16 | 1,063,146 | Graceful | `fc8af7134847708da857b60c891d101635485fef39455ffb080eb4dc421d604d` |
| 17 | 3,552,563 | Graceful | `f23387b834080f6e97a26b280f8b5bf089a49b0f275d0c1df308a56dd7799f99` |
| 18 | 11,982,142 | Strict near-graceful | `ef9576550c877bc766ccd12e91e7bb63a80fb482e2e026132cb91f8056aba301` (ordered compact codes) |

Each full audit also ran three positive and ten rejected controls. The [order-14 audit](certificate-replay14.json), [order-15 audit](evidence/audit15.json), [order-16 audit](evidence/audit16.json), [order-17 audit](evidence/audit17.json), and [order-18 audit](evidence/audit18.json) contain the recorded outputs. The earlier [PR #2160](https://github.com/Okidoki9903/unsolved-science/pull/2160), pinned at [commit c1b1110c7138807ecf854a61034f34d81fa0cb66](https://github.com/borisalmonacid/unsolved-science/commit/c1b1110c7138807ecf854a61034f34d81fa0cb66), reports the computation through order 13 under the usual near-graceful vertex convention. That PR is open. Taken with it and subject to review, any counterexample has at least 19 triangles. This statement uses the usual convention for orders through 13 and does not claim the stricter convention was checked at those orders.

## Common difference partitions

For each order from 14 to 18, a single prescribed partition of the edge differences into triangle triples worked for every shape at that order. These are five separate partitions, one per order, and the witnesses may differ from the original census witnesses. Python checked the partition for every triangle. For order 14 Python also checked the topology and labels; for orders 15–18 the native Lean checker accepted every fixed-partition labeling, and the ordered graph hashes match the separately audited inventories. The fixed-partition property itself is checked by Python, not proved in Lean. The files, receipts and commands are in [FIXED.md](FIXED.md).

## Replay

Run these commands from this directory. The checker and generator require Python 3 and its standard library. Replaying orders 15 and 16 also requires a C# compiler: Windows .NET Framework, Mono, or a .NET SDK of version 6 or later. The replay uses one solver process and writes intermediate graph, label and certificate files into a **new** directory; choose a path with enough free space.

```text
python -I -B -O check.py order14.rsc.gz
python -I -B -O generator_controls.py
python -I -B replay.py 15 <new-work-directory-15>
python -I -B replay.py 16 <new-work-directory-16>
```

The first command checks the included order-14 certificate. The second calibrates the direct centroid generator through order 10. For orders 15 and 16, `replay.py` generates the graph inventory, compiles and runs the source search, packs the labels and runs the checker. It verifies the graph hash and the SHA-256 of the **uncompressed** certificate stream. Compressed bytes can vary with the compression library, so the replay uses the uncompressed hash as its portable identity. The two larger compressed archives are not stored in this repository. For orders 17 and 18, use the streaming census commands in [FIXED.md](FIXED.md); its full certificate stream is not stored here.

| Order | Original compressed certificate SHA-256 | Expected uncompressed stream SHA-256 |
|---:|---|---|
| 14 | `cdcaad5fe67a348891902718ead7fbf39653e13e9e300a18c7de8dd2ddc2ef90` | `57b8e59f02a92e789608a780237df97c3c7d95bd7ceca5dc9d297af4087cd8eb` |
| 15 | `581231db4d067ac1ab523d360a55c587885d16f3ca09655785755c2392487700` | `696da9f260e90d5c51e3af13a7f312525541ac20d366fb5dec085ca1fe646925` |
| 16 | `513324158acd3a9f1bf98af3ebf56acc92ddcfdbddf00415e9a82ff2e08e8914` | `dc41b4c60becbf75e0d5495a952522fc34c8f394f7ce5b4aaa4bef0c13dfe05a` |

A successful replay must finish the audit and match the expected stream hash. The original search found two unresolved order-15 records on its first pass and recovered both on a second pass; see [retry receipt](evidence/retry15.json). Search and packing receipts are in [evidence](evidence/). See [GENERATOR.md](GENERATOR.md) for the direct generator and its controls.

## Search filter

The label search grows the cactus from an already labeled root, adding a triangle at an exposed attachment vertex. A candidate row contains one set of three edge differences and its possible triples of vertex labels. A hidden triangle has an unlabeled attachment vertex and two other unlabeled vertices. Any triple eventually assigned to it must therefore use three labels that are all currently unused. If a candidate row has no such triple left, it cannot be assigned to a hidden triangle and must instead go to an exposed triangle. If too few rows have an entirely unused triple for all hidden triangles, that search branch cannot succeed.

The search uses bounded effort and a limited candidate bank. Failure to find a labeling is `UNKNOWN`, not proof that none exists. The final checker verifies literal labelings directly and does not rely on this filter for witness validity.

## Scope and independence

Here “independent” means algorithmically separate within this project: the checker uses diameter-centered typed tree codes and a dissymmetry count, while the direct graph generator uses incidence-tree centroids and the label search uses candidate rows. It does not mean an external team replicated the result. The order-14 archive was produced by leaf augmentation from the order-13 inventory; the order-15–18 replays generate graphs directly from their centroids.

A targeted search of the repository's MATH-10213 pull requests and the graph-labeling survey found the through-13 PR and related infinite-family results, but no comparable higher complete finite census. This limited search cannot establish priority.

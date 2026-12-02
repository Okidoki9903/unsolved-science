# Independent branching choices with one fixed set of triangle differences

For every ordinary graceful pure triangular snake on `m` triangles with zero private in an end triangle, there are at least `70^(m−1)` pairwise nonisomorphic gracefully labeled triangular cacti on `13m+4` triangles. They share their literal vertex-label set and the three indexed directed differences at every triangle. The maximum label belongs to a fixed private cap vertex. The construction also gives the same count with the strict hooked spectrum at `13m+6`. Here a strict hooked labeling at order `N` uses labels in `[0,3N+1]`, omits the vertex mark `3N`, and uses the differences `1,...,3N−1,3N+1`.

On combining the ordinary construction with independent substitutions in the outer columns, the common-label-set, common-partition family at every sufficiently large order `N` has size at least `2^((log₂(70)/13−o(1))N)`. The coefficient is approximately 0.4714833. The argument below gives the local construction, its shape invariant and the order calculation.

## Assigning a row at a vertex of the old cactus

Start with an ordinary gracefully labeled triangular cactus on `m≥1` triangles, with labels `f` in `[0,q]`, where `q=3m`. Root it at zero. Each block has a parent vertex and introduces two new child vertices. Fix their order at every block. The builder puts a continuing child ahead of a private child and breaks ties by label. On a pure snake this places every continuing joint in child A. Let `S={−s,...,s}` and `t=2s+1`. For each index `e∈S`, choose `A_e` and put `B_e=A_e+e`. Both lists must permute `S`. This type of additive permutation system is classical. [Additive sequences of permutations and perfect difference matrices](https://arxiv.org/pdf/2510.20446#page=19)

A local choice is a vector `z` with entries in `S` for which both lists `(A_e+z_e)` and `(B_e+z_e)` permute `S`. The parent digits `z_e` may repeat. If the parent is zero take every `z_e=0`. At any other parent, choose the vector independently for each child block. For the old ordered triangle `(u,v,w)` place the following triangle at index `e`.

```text
(t f(u)+z_e,   t f(v)+A_e+z_e,   t f(w)+B_e+z_e)
```

The directed differences from parent to children are `t(f(v)−f(u))+A_e` and `t(f(w)−f(u))+B_e`. Between the children the directed difference is `t(f(w)−f(v))+e`. Thus changing `z` preserves each indexed triple literally. For an old positive difference `a`, the new positive differences run through `[ta−s,ta+s]`. A negative old directed difference merely reverses the signs of the digit permutation when taking absolute values. The intervals for `a=1,...,q` tile `[s+1,tq+s]`.

Every nonzero old label `f` has exactly one block that introduces it. Both child permutations fill its cell `[tf−s,tf+s]` exactly once. These cells are pairwise disjoint. Their lower ends are at least `s+1`, with equality if the seed contains vertex label 1, and the largest occupied mark is `T=tq+s`. At a later block all prescribed parent digits already exist. In parent-first order each triangle adds two fresh marks and meets the graph at its parent alone. This proves connectivity and the cactus property. The uncapped vertex set is zero together with all the nonzero cells, independently of all local choices.

## Caps and exact finite menus

A high cap uses `s` triangles `(0,T+p,T+q')`. An ordinary Skolem pairing of order `s` partitions the positions `1,...,2s` with gaps `1,...,s`. The cap therefore supplies the missing low band and extends the top to `T+2s=3(tm+s)`. A hooked pairing uses position `2s+1` in place of `2s`; the top becomes `T+2s+1` and `T+2s` is absent. The actual pairs are listed in [the builder](routes.py).

| s | A, in increasing order of e | Valid vectors | Distinct profiles | High-cap order and spectrum |
|---:|---|---:|---:|---|
| 3 | 3, 0, 2, −3, −2, 1, −1 | 7 | 5 | `7m+3`, hooked |
| 4 | 2, 3, −1, 4, −4, 1, −3, −2, 0 | 41 | 16 | `9m+4`, ordinary |
| 5 | 0, 2, 3, 1, 5, −4, 4, −5, −2, −1, −3 | 320 | 36 | `11m+5`, ordinary |
| 6 | 0, 2, 6, −1, 3, −4, 4, 5, −3, −5, 1, −2, −6 | 2,094 | 70 | `13m+6`, hooked |

A profile is the descending list of positive multiplicities of the entries of `z`. For a specified base one enumeration assigns the first child digit `a` at index `e`, retaining it exactly when `a` and `a+e` are unused digits and `a−A_e∈S`. The other enumeration directly assigns `z_e` in increasing index order and removes occupied child digits. They agree on the number of vectors in every profile. The larger bases came from a bounded sample of 12 and 10 base permutations, respectively. No optimality is asserted. [Exact profile multiplicities](replay.json)

Three smaller or differently shaped caps also work.

* At `s=3`, add only `(0,1,3)`. Its differences fill `[1,3]`, giving ordinary order `7m+1`.
* At `s=4`, add `(0,1,4)` and `(0,T+1,T+3)`. The short differences are 1, 3, 4 and 2. The high cap skips `T+2=3N` and ends at `T+3`, giving hooked order `9m+2`.
* At `s=6`, add `(0,2,6)` and three high triangles with offset pairs `(1,6),(2,5),(3,4)`. The low triangle supplies 2, 4, 6. The high rows supply 5, 3, 1 and all six marks immediately above `T`. This gives ordinary order `13m+4`, with the fixed maximum in the row having offsets `(1,6)`.

Each cap touches the lifted graph only at zero. In each cap its nonzero marks are distinct.

## Reading the local choices from the unlabelled graph

Use a pure snake with its old zero private in an end triangle. Such ordinary seeds are supplied by the [explicit pure-snake constructions](https://github.com/Okidoki9903/unsolved-science/pull/3794) for `m≡0,1 mod 4`: the extreme edge is in the first block, and at least one of its endpoints is private in that end block. Reflect the labels about `3m` when necessary. The single triangle also qualifies.

Number the old blocks starting at the rooted end. A child of the first block lies at graph distance one from zero, and induction gives distance `j` for every new child in block `j`. Each lifted child has just its incoming triangle initially. Only copies of the continuing old joint may have further triangles. At distance `j`, for `1≤j<m`, subtract one from each vertex's incident triangle count, discard zeros and sort. This recovers the profile of the parent digits used in old block `j+1`. Each cap vertex and each private tip contributes zero. Distinct sequences of profiles therefore give at least `C^(m−1)` nonisomorphic rooted graphs when the menu has `C` profiles. For unrooted graphs division by `2N+1` always suffices.

For every high cap and for both split caps, the root belongs to `t+c` triangles, with `c≥2` cap triangles, while each other vertex belongs to at most `t+1`. The root is distinguished by incidence count, and all `C^(m−1)` graphs are unrootedly distinct. In particular the `9m+4` and `9m+2` constructions have maximum ordinary graph degrees 26 and 22, respectively. The `13m+4` construction has maximum degree 34.

For the cap at `7m+1`, fix the first free profile at `(3,2,2)` when `m≥2`. Call an incident triangle bare at a vertex if both its other vertices belong to no further triangle. The root has incidence count eight and exactly five bare triangles: the cap, plus the four first-block triangles whose joint copy has no descendants. Any other vertex of incidence count eight has all seven outgoing triangles and one incoming triangle which cannot be bare there. Its bare count is seven at the outer end or seven minus the number of occupied joint digits at the next block. The five possible profiles have lengths 1, 3, 4, 4 and 5. The bare count cannot be five. This distinguishes the root and gives `5^(m−2)` unrooted shapes with the pinned first profile.

## Independent seed substitutions at all large orders

Use the `s=6` ordinary cap to form seeds of order `n=13m+4`. Properly color the old cactus with three colors by coloring the two new vertices of each old block with the two colors different from its parent. Give every label in a nonzero old cell the color of that cell and retain the old color of zero. Properly color the two private tips of each fixed cap triangle. Finally give the unique maximum the fourth color, then reflect every label about `3n` and transport the colors. The new zero is private and is alone in the fourth color. The literal color map is common to all seeds, and their rows have identical ordered colors and directed differences. The most extreme mark lies on a fixed cap row, so the extra color occurs at the same indexed endpoint for every profile sequence.

The [column substitution theorem](../COLUMNS.md) now applies to at least `M=70^(m−1)` distinct rooted seeds. For target order `N`, choose `m=4⌈(log₂ N)²⌉+(N mod 2)`. Then `n≡0,1 mod 4` has the parity of `N`. Use the [existing exact order and cap calculation](../MANY-BRANCHES.md#fitting-the-required-order) with this seed size: take `k` largest below or equal to `(N−n)/(6n+1)` in residue `N−n−2δ mod 8`, where `δ=0` for `N≡0,1 mod 4` and `δ=1` for `N≡2,3 mod 4`. Use a graceful labeling in the first two residues and a strict almost-graceful labeling in the latter two. Put `B=(N−n−(6n+1)k)/2` and `K=6k+1`. Then `4|k`, `0≤B<4(6n+1)`, `B≡δ mod 4` and `N=Kn+k+2B`. Since `N/n²→∞`, the needed cap condition `k≥7B+1` and the required ruler sizes hold for all sufficiently large `N`. Moreover `Kn/N→1` and `log₂ K=o(m)`.

The outer graph has `K` independently assigned seed branches. Removing its unique incidence-tree centroid recovers their unlabelled multiset. In particular every subset of `K` distinct types gives a different graph with the same output vertex set and the same complete indexed triangle-difference partition. The count is at least `(M/K)^K`. Its base-two logarithm divided by `N` has lower limit at least `log₂(70)/13 = 0.4714833089957666...`. This asymptotic coefficient uses branch sizes of order `(log N)²`; the earlier finite bound with branches of order `log N` remains available. The argument does not give an optimal coefficient.

## Replaying the checks

With this directory placed under the outer-column artifact, run `python -I -B -O replay.py`. The `--columns PATH` option selects the same outer checker from another location. The replay uses only Python's standard library and writes its result to stdout.

The four-triangle ordinary seed gives 125 distinct unrooted types at each of orders 29 and 31, and 4,096 at each of orders 38 and 40. These four finite counts use independent unrooted incidence encodings across all profile sequences. Only 25 sequences at order 29 use the first profile fixed in the general proof. At the larger widths the replay constructs rotating selections of every profile and checks the caps on the four- and five-triangle examples listed in the receipt. It compares full literal vertex sets, indexed directed differences, global spectra, cell intervals and the distance profiles. Five controls reject a defective base, a moved root, a collision of child digits and two corrupted caps.

The outer replay compares 49 different reflected seeds of order 56 with a control using 49 copies of one seed. It checks the recovered unlabelled branches, the common vertex set and every directed triangle difference at ordinary order 2,752 and hooked order 2,754. The finite examples do not establish the asymptotic count by sampling. [Builder](routes.py) · [Independent replay](replay.py) · [Recorded output](replay.json)

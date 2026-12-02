# Mixed rooted bouquets with graceful labels

This note gives a labeling construction for graphs formed by gluing unrelated rooted graphs at one vertex. The ordinary theorem is proved in [Heterogeneous.lean](Heterogeneous.lean), subject to the input hypotheses stated there. The [strict near-graceful theorem](HookedLift.lean) has a separate Lean proof. The [four-mark array proof](RulerLayers.lean) also checks the four finite ruler tables. For every integer N at least 2^40, the construction gives exponentially many different triangular cacti that share the same triangle differences. Their branches can have many different shapes at a single vertex. Rosa's conjecture remains open for general cacti. [Every-order theorem and its proof](MANY-BRANCHES.md)

## 1. The ordinary theorem

A graceful labeling of a graph with `q` edges is an injection into `{0,...,q}` for which the absolute differences on the edges are exactly `{1,...,q}`. Fix nonnegative integers `q,r` and put `k=2r+1`. Let `S_a` be pairwise disjoint sets of integers whose union is `{-r,...,r}`. For each layer `a`, let `G_a` be a simple graph with `q` edges, gracefully labeled by `f_a`, and rooted at a vertex labeled `q`. Assume `G_a` with its root removed has a proper coloring with colors 1, 2 and 3. The seeds can differ between layers.

For layer `a`, assume there is a set of columns `I_a` and integer rows `P_{a,0},...,P_{a,3}` with `P_{a,0}=0` such that, for every pair of distinct row indices `b,c`, the map `i ↦ P_{a,c}(i)-P_{a,b}(i)` is a bijection from `I_a` onto `S_a`. Let `H` be any gracefully labeled simple graph with `r` edges, rooted at its maximum label `r`. Glue one copy of `G_a` for each `i` in `I_a` and one copy of `H` at their roots. Then the glued graph has `kq+r` edges and is graceful with its root labeled `kq+r`.

**Proof.** If `v` is a nonroot vertex of color `c` in copy `(a,i)`, label it `k f_a(v)+r+P_{a,c}(i)`. Label each cap vertex `w` by `kq+g(w)`, where `g` is the cap labeling. The root receives `kq+r`.

For every `f<q`, the possible seed labels lie in `[kf,kf+2r]`, disjoint from the bands for other values of `f` and from the cap interval `[kq,kq+r]`. For a fixed `f`, distinct layers have disjoint digit sets. Within one layer, a row is injective across columns, and each seed has distinct `f` labels. Thus all vertex labels are distinct.

Orient a seed edge toward the endpoint with the larger old label, and let `d` be its old difference. Its new difference is `kd+P_{a,c}(i)-P_{a,b}(i)`, where the root uses row zero. The coloring makes `b` and `c` distinct, and `kd-r>0`. For each fixed layer and old difference `d`, the copies use `kd+S_a` exactly once. The layers therefore use all of `[kd-r,kd+r]` exactly once, even though their seeds may be different. As `d` runs from 1 to `q`, these bands partition `[r+1,kq+r]`. The cap supplies `[1,r]`. Distinct positive edge differences also rule out loops and parallel edges in the glued graph. ∎

The singleton layer `{0}` needs just one column of zeros. A layer supported by a four-mark ruler `B={b_0,b_1,b_2,b_3}` has 12 columns indexed by the even permutations of four positions. The three nonzero row values in column `π` are `b_{π(j)}-b_{π(0)}` for `j=1,2,3`. The alternating group on four positions acts sharply transitively on ordered pairs of distinct positions: each ordered pair occurs exactly once. Hence every ordered row difference runs once through the 12 signed differences of the ruler.

For every even `t≥4`, choose `t` four-mark rulers whose positive differences partition `1,...,6t`; these are the blocks of a `(12t+1,4,1)` perfect difference family. For `t=4` the explicit rulers are from Jiang, Wu and Fan; for `t≥6` existence follows from Liu, Feng, Wang and Zhang, Lemma 1.2 and Theorem 1.6. The `t=8` rulers used in the example are the `m=7` rulers in their Appendix A with the extra ruler `{0,1,46,48}` supplied by Lemma 1.2. Add the singleton layer. Put `r=6t` and `k=12t+1`. Thus `t` unrelated `q`-edge seeds each contribute 12 copies, one further seed contributes one copy, and an arbitrary graceful `r`-edge cap can be attached. The perfect difference family and the use of difference matrices come from earlier work.

If all inputs are triangular cacti, their root sum is a triangular cactus: a simple cycle cannot enter and leave a summand through its only shared vertex. Each triangular cactus is 3-colorable by extending colors along its triangle-vertex incidence tree. Consequently, whenever the cap is a graceful cactus with `2t` triangles and the seeds are graceful cacti with `n` triangles, the output is a graceful triangular cactus with `(12t+1)n+2t` triangles. It remains conditional on the given seed and cap labelings.

## 2. A strict near-graceful variant

Call a graph with `m` edges strictly near-graceful if it has an injective vertex labeling in `{0,...,m-1} ∪ {m+1}` and edge differences exactly `{1,...,m-1} ∪ {m+1}`. In this section take `r≥1`, `k=2r+1`, and replace the digit union with

`S = {-(r+1), -(r-1), ..., -1, 0, 1, ..., r-1, r+1}`.

In other words `S=([-r-1,r+1] \ {-r,r}) ∩ Z`. It has `k` elements and is a complete residue system modulo `k`. Keep the same disjoint layer and row-difference hypotheses. Each ordinary graceful seed is now rooted at label **zero**; the cap is strictly near-graceful with `r` edges and root label zero. Label its vertices by their cap labels, identify the roots at zero, and label every nonroot vertex in copy `(a,i)` by `k f_a(v)+P_{a,c}(i)`. The resulting graph is strictly near-graceful with `kq+r` edges.

**Proof.** If two new nonroot labels are equal, their digits are congruent modulo `k`. Since `S` contains one representative of each residue, the digits coincide, then so do their old labels. Disjoint layers and the row bijection give the same layer and column; injectivity of the seed gives the same vertex. The possible nonroot seed labels are positive and at most `kq+r+1`. They cannot equal a cap label: the smallest is `r`, and `r+1` is missing because `-r` is not in `S`. The other cap labels lie in `0,...,r-1`. A lifted vertex cannot use `kq+r`. At old label `q` this would require the missing digit `r`, and the upper bound for any smaller old label is `k(q−1)+r+1 = kq−r`. When `q=0` the result consists of the cap itself.

For an oriented seed edge of old difference `d`, the new difference is positive and belongs to `kd+S`. Each layer supplies its part exactly once, so all seeds together supply one copy of each `kd+S`, for every `d=1,...,q`. The integer intervals enclosing consecutive bands meet at two positions. The digit sets assign each position to exactly one band because the digits `+r` and `-r` are absent. The first band starts with `r` and omits `r+1`; the last ends with `kq+r+1` and omits `kq+r`. Together with the cap differences `{1,...,r-1} ∪ {r+1}`, the full set is `{1,...,kq+r-1} ∪ {kq+r+1}`. This also proves simplicity of the resulting edge set. ∎

For `r=6t`, `t` four-mark rulers with positive differences `{1,...,6t-1,6t+1}` supply the nonzero layers as above. Explicit inputs are included for `t=1` and `t=5`. Abel and Buratti's Theorem 1.1 sends a perfect `(w,4,1)` family to a quasi-perfect `(7w+6,4,1)` family. Taking `w=12j+1` gives `t=7j+1`; in particular the perfect families cited above supply this for even `j≥4`. For these values of `t`, and for `t=1,5`, put `s=2t`, so `s≡2 (mod 4)`. The hooked Skolem existence theorem of O'Keefe gives pairs `(p_i,q_i)` of positions partitioning `{1,...,2s-1,2s+1}` with `q_i-p_i=i` for `i=1,...,s`. The windmill with triangles `(0,s+p_i,s+q_i)` is a strictly near-graceful cap rooted at zero: the differences from the root are `{s+1,...,3s-1,3s+1}` and the other differences are `1,...,s`. Its vertex labels omit `3s`. Thus the infinite family requires ordinary graceful seeds of the same edge order, but no additional cap assumption for these `t`. The two checked hooked examples have 210 and 986 triangles; the infinite claim uses the cited existence results and the written proof, not those examples alone.

## 3. A counted ordinary family

The order-16 witness inventory from [PR #3946](https://github.com/Okidoki9903/unsolved-science/pull/3946) reports 1,063,146 unlabelled cactus shapes with graceful labels. An additional scan of its witness stream recorded `F=749869` shapes whose label 0 or 48 is at a vertex in one triangle, so that reflection if needed puts the maximum at such a vertex. For each of these different unrooted shapes, fix one eligible witnessed root. The bound uses only the validity and distinctness of those shapes. Finding more eligible shapes would increase the bound.

Choose `t=8`, so `r=48` and `k=97`. Select an unordered multiset of eight of the `F` rooted types for the 12-copy layers, and an unordered multiset of two types for the singleton seed and the cap. Each input has 16 triangles and a root in exactly one triangle. Their root sum has `97·16+16=1568` triangles. In its bipartite triangle-vertex incidence tree the common root has 98 branches of equal size (each branch contains 16 triangle nodes and 32 vertex nodes); it is therefore the unique centroid. Removing it recovers each rooted summand. For each rooted type its multiplicity is `12a+b`, where `0≤b≤2`; quotient and remainder recover both multisets. Distinct choices hence give nonisomorphic cacti, at least

`C(F+7,8) C(F+1,2) = 697140440432398731208358297040650217264249078804101250`.

This is an injection argument, not a computer enumeration of that many graphs. The provided example is one graph of 1,568 triangles; its direct checker confirms its incidence structure and labeling, not the count of all inputs or outputs. The complete order-16 stream is a separate dependency; see [PR #3946](https://github.com/Okidoki9903/unsolved-science/pull/3946) and the replay instructions in the accompanying files.

## 4. Sharing a partition across different shapes

For triangular cacti, the twelve columns of each ruler can be matched one triangle at a time. This keeps previously assigned labels consistent at shared vertices. If the input seeds share the same division of their edge differences into triangle triples and the caps do likewise, every choice of shapes has one common output partition. At order 1,568 the single-table seed scan gives at least 1,456,043,634,816,846,293,265,268,822,187,184,267,247,121,688,380,763,462 different shapes sharing one partition. The reproducible seed count is 807,181. [Proof and finite examples](PATTERNS.md)

For every integer N at least 2^40, one partition is realized by at least 2^(N/416) different N-triangle cacti. Each has at least N/(1664 log₂ N) different branches of equal size attached to the unique centroid of its incidence tree. Each chosen branch type appears exactly twelve times. The centroid is the node at which cutting the tree leaves no component containing more than half the original nodes. The order N/log₂ N is best possible up to a constant factor even if branches of different sizes are allowed. These bounds follow from a written proof. The same note includes a check of its integer choices near powers of two. [Every-order lower and upper bounds](MANY-BRANCHES.md)

The switched-snake seeds support a stronger choice. Each copy can take its own seed, even within one ruler. For every N ≥ 2^40, at least 2^(3N/104) different cacti have the same set of vertex labels and the same triangle-difference partition. Each can have at least 3N/(416 log₂ N) different large branches at its centroid, each appearing once. Two complete examples at orders 6,329 and 6,331 have 49 different large branches. The checker compares their vertex labels and every directed triangle difference with a graph using the same seed 49 times. [Proof, assumptions and replay](COLUMNS.md)

A separate local routing construction gives at least `70^(m−1)` nonisomorphic ordinary cacti at order `13m+4` from a suitable `m`-triangle snake. Their vertex-label set and the directed differences at each indexed triangle agree. It also gives strict hooked examples at order `13m+6`. Let `F(N)` be the largest size of a family of pairwise nonisomorphic `N`-triangle cacti sharing one vertex-label set and one triangle-difference partition. Use graceful labelings at orders 0 and 1 modulo four and strict almost-graceful labelings at orders 2 and 3. Independent substitution gives `liminf log₂ F(N)/N ≥ log₂(70)/13 ≈ 0.4714833`. The partition is the set of triples of absolute edge differences; equality of indexed directed triples is a stronger property of the displayed construction. The lower limit runs over all positive orders. [Construction, proof and finite replays](routes/ROUTES.md)

Counting overlapping pairs of local choices improves the asymptotic lower bound to `liminf log₂ F(N)/N ≥ log₂(1459)/13 ≈ 0.8085203`. The denominator is the number `N` of output triangles. The finite integer certificate proves the multiplier 1459. For any smaller exponent, the asymptotic estimate holds at every sufficiently large order. The earlier estimate gives an explicit threshold of `N ≥ 2^40`. [Certificate, proof and replay](routes/ENTROPY.md)

Two separate constructions retain both the literal vertex-label set and the signed differences at each indexed triangle. The [ten-row construction](ten-row/TEN-ROW.md) gives, for every `N ≥ 28`, at least `2^max(0,ceil((N−94)/12))/((2N+1)(2N))` pairwise nonisomorphic cacti of maximum degree six. Thus its exponent is `N/12−O(log N)`. It uses the four pure-snake constructions of [PR #3794](https://github.com/Okidoki9903/unsolved-science/pull/3794), pinned and bundled for replay. This degree bound belongs to the ten-row construction, not the higher-rate routing result above.

The [32-row menu](menu-32/REVIEW.md) improves the degree-six rate. Its exhaustive finite search yields 68,370 nonisomorphic local trees with ordered ports from 68,469 admissible private-mark assignments. Adjacent windows need no buffer. With `k` windows and `32k ≥ N−208`, ordered end marks recover every local choice, so at least `68370^k/((2N+1)(2N))` unmarked shapes share the same literal labels and every indexed signed difference. This gives a lower limit of `log₂(68370)/32 ≈ 0.5019086` bits per triangle for the degree-six family, in every order residue. The four pinned pure-snake constructions and the written placement and decoding proof are dependencies; the finite replay does not prove the unbounded claim on its own.

The [flow construction](flows/FLOWS.md) gives an exact count within a different family: for `m ≡ 0,1 (mod 4)`, integral flows of value four on the complete directed acyclic graph classify its unlabelled shapes, at orders `49m+8` and `49m+10`, with maximum degree 114 and 118 respectively. The classical lattice-point enumeration and recurrence are due to Chan, Robbins and Yuen; the artifact constructs and decodes the cactus family. The count does not enumerate all cacti with those labels and differences.

## 5. Checks and scope

From this artifact directory, run the following with Python 3 and Lean 4.36.0:

```text
python examples.py
python patterns.py
python columns.py
python -I -B -O routes/replay.py
python -I -B routes/pair_count.py
python -I -B routes/overlap.py
python -I -B routes/literal_pairs.py
python -I -B flows/replay.py
python -I -B ten-row/check.py
python check_example.py example1568.json
python check_example.py example210.json
python check_example.py example986.json
lean -j 1 -DwarningAsError=true Heterogeneous.lean
lean -j 1 -DwarningAsError=true HookedLift.lean
lean -j 1 -DwarningAsError=true RulerLayers.lean
```

The three `routes` entropy checks require NumPy and print their receipts without changing the recorded files. The examples command rebuilds the three examples from the bundled ten seed tables and compares the literal output files. To reproduce the additional inventory scan when the complete order-16 witness archive is available, use `python examples.py <order16-archive> --out <new-output-directory>`. This full scan is separate from the small bundled example check; the archive is not bundled here. Recorded prior results are in `example-replay.json` and `independent*.json`.

[LEAN.md](LEAN.md) describes the hypotheses of the ordinary theorem. The hooked theorem uses the swapped endpoint digits, and the ruler proof covers the array construction and the four finite input tables. The general existence of the design inputs, cactus topology and family-size argument use the cited results and written proofs. Mathematical priority remains open to review.

## References and relationship to prior work

- D. G. Rogers, [An arithmetic of complete permutations with constraints, I](https://www.sciencedirect.com/science/article/pii/0012365X88900015) and [II](https://www.sciencedirect.com/science/article/pii/0012365X88900027), studies related integer complete permutations. The local digit conditions here are instances of this established area.
- H. Liu, T. Feng, X. Wang and M. Zhang, [Perfect difference families, perfect systems of difference sets and their applications](https://arxiv.org/pdf/2510.20446), especially Lemma 1.2, Theorem 1.6 and Section 6. The perfect difference-family existence result and homogeneous matrix constructions are theirs.
- X. Sun, H. Yu and D. Wu, [Constructions and applications of perfect difference matrices and perfect difference families](https://arxiv.org/pdf/2110.10367), including a related matrix multiplication construction.
- J. Jiang, D. Wu and P. Fan, [General constructions for `(v,4,1)` optical orthogonal codes via perfect difference families](https://doi.org/10.1587/transfun.E95.A.1921), source of the four `t=4` rulers.
- E. S. O'Keefe, [Verification of a conjecture of Th. Skolem](https://doi.org/10.7146/math.scand.a-10624), for hooked Skolem sequences and the windmill cap above.
- R. J. R. Abel and M. Buratti, [Some progress on `(v,4,1)` difference families and optimal optical orthogonal codes](https://doi.org/10.1016/j.jcta.2004.01.003), Theorem 1.1, for the quasi-perfect transformation.
- R. Mathon, [Constructions for cyclic Steiner 2-designs](https://hdl.handle.net/2433/99708), Theorem 11(2), gives an earlier sevenfold construction related to the quasi-perfect family. J. R. Bell, [Products of graceful bipartite graphs](https://doi.org/10.1007/s00010-019-00649-6), studies other products of gracefully labeled graphs.
- R. M. Figueroa-Centeno, R. Ichishima and F. A. Muntaner-Batle, [Labeling the vertex amalgamation of graphs](https://doi.org/10.7151/dmgt.1190), treats earlier one-vertex constructions, including cycle amalgamations. The hypotheses and the branch families here are different.
- [PR #3783](https://github.com/Okidoki9903/unsolved-science/pull/3783) studies fan inflation and large labeled cactus families. Its operation enlarges fans attached to individual triangles; the present statement allows a different full rooted seed at each digit layer. We do not claim the prior large-family result or difference-matrix method as new.
- [PR #3946](https://github.com/Okidoki9903/unsolved-science/pull/3946) reports the finite order-16 witness inventory used by the numerical example. The inventory, its existence claim and its unlabelled-shape count are not new contributions of this note.
- C. S. Chan, D. P. Robbins and D. S. Yuen, [On the volume of a certain polytope](https://arxiv.org/abs/math/9810154), Section 2, give the lattice-point recurrence used in the flow count. [PR #3794](https://github.com/Okidoki9903/unsolved-science/pull/3794) supplies the four pure-snake constructions used by the degree-six proof.

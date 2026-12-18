# Four cut vertices with two arbitrary fan sizes, at every order

Take any triangular cactus with exactly four cut vertices. A bare triangle at a cut vertex shares that vertex with the rest of the graph and has two private vertices. Starting from the cactus, remove bare triangles as long as all four vertices remain cut vertices. Call the result its minimal core. The order of a cactus is its number of triangles.

**Theorem.** Choose any two distinct cut vertices of any such minimal core. Attach arbitrary numbers of bare triangles at the two chosen vertices. For every resulting order `n`, the graph is graceful when `n ≡ 0,1 (mod 4)` and near-graceful when `n ≡ 2,3 (mod 4)`. The two other cut vertices retain their minimum numbers of bare triangles. Equivalently, this covers every four-cut cactus with at most two cut vertices carrying more bare triangles than required for them to remain cut vertices.

Write `ε=0` in the ordinary case and `ε=1` in the near-graceful case. The injective vertex labels lie in `[0,3n+ε]`, and the edge differences are exactly `[1,3n−1] ∪ {3n+ε}`.

## The three cores

Delete the bare triangles provisionally and consider the tree with one node for each cut vertex and one for each retained triangle. A retained triangle contains either two or three of the four cut vertices. All four cut vertices remain in this tree since each lies on a path to another. If there are `h₂,h₃` retained blocks of the respective sizes, counting the tree edges yields `h₂+2h₃=3`. When `h₃=0`, the three two-vertex links form either a path or a star on four vertices. When `h₃=1`, a triangle contains three cuts and one further triangle links one of them to the fourth. Restore one bare triangle at each vertex which has degree one in this tree. This is sufficient and necessary to keep every one of the four cut vertices. The three minimal cores have orders five (path), six (star) and five (mixed).

Call the vertex receiving the greater number of extra triangles the root. The two active vertices are ordered as root and second vertex, with either order allowed for equal extras. Automorphisms of the cores give six ordered pairs on the path, three on the star and seven in the mixed case, sixteen in total. They are enumerated independently in the checker by all 24 permutations of the four named vertices.

## Two-anchor extension

Let the minimal core have order `e`. For each ordered pair and type of order, [seeds.json](seeds.json) gives a seed of order `R`: the core and `R−e` further bare triangles at the root. For a symbolic integer `T`, its labels are fixed nonnegative lows or highs `T+p`, with positive offsets `p≤2R+ε`. Its root is zero and the second vertex is `T+U`. Every seed low is strictly less than `U`, and `1≤U≤R`. Its differences, as symbolic expressions, are

~~~text
[1,R]  and  T + ([1,2R−1] ∪ {2R+ε}).
~~~

The verifier separately checks every constant and every offset, all vertex coincidences and the graph shape. For ordinary target orders the seeds have `R=8` or `9`. For near-graceful target orders they have `R=6`.

Assume `n≥3R+1` and set `N=n−R` and `T=3n−2R`. An ordinary Langford pairing of order `N` and defect `R+1` partitions `[1,2N]` into pairs `p<q` whose gaps run once through `[R+1,n]`. The size condition is `N≥2R+1`. If `R` is 6 or 8, the defect is odd and `N≡0,1 (mod 4)`. If `R=9`, the defect is even and `N≡3,0 (mod 4)`. These are the requisite congruences. [Simpson, *Langford sequences: perfect and hooked*](https://doi.org/10.1016/0012-365X(83)90008-0)

Each new triangle starts with labels `(0,n+p,n+q)`. Together these triangles fill the missing differences `[R+1,n]` and `[n+1,T]`. Some will be reflected by `x ↦ T+U−x`. This fixes their differences and moves their hub to the second vertex. An unreflected outer label is in `(n,T]`; a reflected outer label is in `[U,T)`. All avoid the fixed seed's labels. Inside either group the outer labels are distinct. A reflected and an unreflected outer label could coincide only at positions with sum

~~~text
K = T+U−2n = n−2R+U ≤ N.
~~~

Make a graph on the `N` free triangles, joining distinct owners of two different slots with sum `K`. There are at most `floor((K−1)/2)` unordered pairs of distinct positive slots with this sum, so `2E<N` for the number of graph edges `E`. Reflecting whole connected components suffices to avoid cross-group collisions.

All component totals from zero through `N` occur. Indeed let `s` be the number of components of size one and `b_i≥2` the other sizes. Then `Σ(b_i−1)≤E` and `Σ(b_i−2)<s`. Thus `s≥1` and each `b_i≤s+1`. Starting from the singleton totals `[0,s]`, adding one component at a time preserves a full integer interval. This gives every target count.

If the extra loads are `a≥b`, then `a+b=n−e`. The root can pay the seed's `R−e` triangles since `n≥3R+1`; also `b≤N`. Reflect precisely `b` free triangles. All `a` remaining additions are at the root and no other cut-vertex load changes. The uniform extension applies from 28 for the ordinary seeds and 19 for the near-graceful seeds, with the congruences selecting the relevant orders.

## Small orders and independent replay

For each oriented core, all admissible orders below its own `3R+1` and all smaller loads `0≤b≤floor((n−e)/2)` are covered by [finite.json](finite.json). A record gives the fixed labelled triangles, a list of remaining root petals, and a bit mask specifying which petals to reflect about the second vertex. The checker reconstructs the entire graph and checks all `2n+1` distinct vertices, the allowed label range, all `3n` edge differences, the four cut vertices with their degrees, and the exact cut-vertex incidence of each bridge. For all finite records it also checks that the list of requested parameters is complete.

In the JSON records, a nonnegative integer denotes a low label. A negative integer `−p` denotes the high label `T+p`, with `T=n` in a literal small-order record. The `labels` map assigns the prescribed core vertices except the private vertices of bare root triangles. The `root` list gives each remaining root triangle as a signed triple. In `finite.json`, the plan for a load is a layout index and a mask indicating which listed triangles move. The names and indices of the four core vertices follow directly from the three block lists in the verifier.

Run `python -I -B -O verify.py` from this directory. The independent verifier reconstructs the labelled graphs directly from the certificates. It passed 32 symbolic seeds, 1,336 finite graphs in 272 core/order groups, and another 302 full graphs made by the infinite construction with an explicit extremal Langford pairing at `n=3R+1`. [Verifier](verify.py)

The companion Lean file proves three parts of the general extension: every new outer label lies in the available interval, two such labels can coincide only at the same slot when the moves agree at complementary slots, and reflection gives the required three edge differences. The pairing existence, the component-size choice, and the finite core and load inventories are supplied by the written proof and the Python replay. [Two-anchor lemmas](TwoAnchor.lean)

Earlier results include windmills with three off-hub triangles and particular families obtained by extending fixed pivot configurations. The present family allows two attachment counts to grow independently at any two cut vertices of the three minimal four-cut topologies. It includes graphs with both counts arbitrarily large. The case where three or four vertices have extra loads remains outside this theorem. [Dyer, Payne, Shalaby and Wicks (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh, Dyer and Shalaby (2025)](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf)

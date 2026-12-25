# An inflated Langford pairing distributes petals among marked vertices

Let a fixed triangular cactus have `e` triangular blocks and `k ≥ 2` distinct marked vertices. The two largest prescribed numbers of added petals are at a low root of label zero and at a high vertex. Either order among tied counts is allowed. The construction below completes a protected seed with explicit parameter and load bounds. The protected seed is an input to this lemma.

## What the seed supplies

Write `z=n+2q`, `A=R+2q`, `m=z−A=n−R`, and `H=z+2m`. At total order `n`, the seed has the specified core and `R−e` further bare petals at the root. It already carries the required edge differences outside `[A+1,H]`. Its low labels are below `z`. Its high labels exceed `H`. Each marked vertex is either low with label `W ≥ 0`, or high with label `H+U`, where `U` exceeds *every* seed low label and `U ≤ z`. Let `Wmax` and `Umax` be the respective maxima. Assume `H` lies within the allowed final vertex-label range. A free triangle with pairing positions `p < t` has ordinary labels `(0,z+p,z+t)`. It can be sent to any low mark by adding `W` to all three labels, or to a high mark by subtracting all three from `H+U`.

Take an odd `g ≥ 3`, put `l=(g−1)/2`, and assume

* `A ≡ z ≡ l (mod g)` and `g` divides every marked `W` and `U`;
* `M=m/g` is a positive multiple of four and `d=(A−l)/g+1 ≥ 1`;
* `v=ceil(Wmax/g)` and `A−Umax ≥ g(v+1)`.

Let `h` be the first multiple of four at least `max(2d−1,v,4)`. Assume `M ≥ 2d+3h`. The ordinary Langford existence theorem supplies a pairing of order `M−h` with defect `d+h`, followed by a pairing of order `h` with defect `d`. Their gap ranges partition `[d,d+M−1]`; both orders are divisible by four and at least twice the respective defect minus one. Every pair touching the last `2h` base slots lies entirely within them. [Simpson, *Langford sequences: perfect and hooked*](https://doi.org/10.1016/0012-365X(83)90008-0)

## Inflating the pairing

Use representatives `1,…,g`. Define the involution `π(a) ≡ l+1−a (mod g)`; it reverses each of the intervals `[1,l]` and `[l+1,g]`. The differences `π(a)−a` in the first interval run from `l−1` to `1−l` in steps of two, and those in the second run from `l` to `−l` in steps of two. Together they give each integer in `[−l,l]` once. Replace a base pair of cells `i<j` by

~~~text
(g(i−1)+a, g(j−1)+π(a)),  a=1,…,g.
~~~

All slots `1,…,2m` occur once. A base gap `D` produces `[gD−l,gD+l]`. These intervals are consecutive, starting at `gd−l=A+1` and ending at `g(d+M−1)+l=z`. The ordinary triangles therefore carry exactly `[A+1,z]` on the opposite edges and `[z+1,H]` on the radial edges. The odd-factor inflation of the order and defect is classical. The chosen involution gives the additional collision restriction used below. [López and Muntaner-Batle, Theorem 3.1](https://doi.org/10.1016/j.ejc.2015.11.004)

The residue orbits of `π` are one singleton and `(g−1)/2` pairs. An orbit of size `u` contains `uM` triangles, each with both endpoints in that orbit. Two low placements, or two high placements, could give the same outer label only at congruent slots. A low placement and a high placement could coincide only at slots with sum

~~~text
K = H+U−W−2z = z−2A+U−W ≡ l+1 (mod g).
~~~

In all three cases conflicting slots lie in the same orbit. Thus choices made in different orbits do not interfere.

## Splitting one orbit between two opposite types

Choose one low and one high hub for this orbit. In its graph on triangles join distinct owners of two distinct slots summing to `K`. Moving whole components ensures that no collision occurs. If `K≤1`, this graph has no edges. For positive `K`, at most half the orbit slots below `K` yield edges. Since

~~~text
K ≤ m−(A−Umax) ≤ g(M−v−1),
~~~

the number `E` of edges satisfies `2E ≤ u(M−v−1)`, since the first `g(M−v−1)` slots contain exactly `u(M−v−1)` slots of the orbit. A high placement's outer range is `[U,H+U−z−1]`, above the seed's low labels and at most `H−1`. A placement at zero always has outer labels in `(z,H]`. For a positive low mark it suffices to exclude owners of slots larger than `2m−Wmax`. At most `uv` triangles of this orbit own such slots, as the final `gv` slots contain `uv` orbit slots. All of these owners belong to the terminal base block and both their slots exceed `2g(M−h) > m`. They are isolated vertices of the graph. Put these triangles at the high hub if the low mark is positive. Equivalently one can reserve them at either type when the low mark is zero.

If `F ≤ uv` isolated vertices are reserved, the remaining graph has `N=uM−F` vertices and satisfies `2E<N`. Every size from zero to `N` occurs as a union of components. Indeed if there are `s` singleton components and the other component sizes are `b_i≥2`, then connectivity gives `E≥Σ(b_i−1)`. Thus `Σ(b_i−2)<s`, whence `s≥1` and `b_i≤s+1`. The singleton sizes realize `[0,s]`; at each step adding one component extends the interval without a gap. Consequently an orbit realizes every count through `u(M−v)` at a secondary hub, with its remainder at an opposite principal hub. For the two principal hubs (zero and high) it realizes every count through `uM` without reserving any vertex. Translation or reflection preserves each triangle's three differences, and the ranges above ensure that the chosen outer labels meet no seed label.

## Allocating the exact loads

Use `g=12000k²+1`. It is coprime to 30. In addition to the seed conditions, a sufficient bound for this argument is

~~~text
n ≥ max(2(378e+94), 1512kR, 6048kgv, R+g max(2d+3h, 2v)).
~~~

Let `a₀≥b` be the original principal loads, and write `a=a₀−(R−e)` for the remaining zero load. Every other load `L_i` is at most `b`. There are at most `e+(k−1)b` triangles not incident to the root. If `n≥378(e+(k−1)b)+94`, the one-hub theorem gives the desired labeling directly. Otherwise `b>n/[756(k−1)]` by the first threshold, and the second threshold gives the inequality below. [One-hub proof at the submitted revision](https://github.com/flash631/unsolved-science/blob/a1f1d56b14ae93cec27e5cadcb5d10e076d7a430/submissions/solutions/MATH-10213/artifacts/flash631-bounded-pendants/linear/README.md)

~~~text
min(a,b) ≥ n/(1512k) ≥ gM/(1512k) > 7kM.
~~~

For secondary hub `i`, use `t_i=ceil(L_i/[2(M−v)])` double orbits, taking no orbits for a zero load. Each can realize every integer from zero to `2(M−v)` there. Their surplus goes to the high principal for a low secondary and to the zero principal for a high secondary. Before assigning real orbits, the total planned surplus obeys

~~~text
D = Σ(2M t_i−L_i)
  ≤ (Σ L_i)v/(M−v) + 2kM
  ≤ 2gv + 2kM ≤ n/(1512k).
~~~

Here `ΣL_i≤gM` and `M≥2v`. The last inequality follows from `4gv≤n/(1512k)` and `4kM≤n/(1512k)` (use `g≥6048k²`). The plan uses at most `gM−a−b+D ≤ gM−M` triangles, so there are enough double orbits. Both principals can pay the entire surplus, hence each can pay its own assigned share. The unused orbits, including the singleton orbit, split freely between these two. Their interval capacities sum to the remaining principal demand. This realizes every original load exactly after counting the root petals already present in the seed.

## An explicit threshold and the cut-vertex case

Suppose the accompanying modular seed gives `R≤A≤6000ge` and `v≤1301e`. Then a sufficient order for all the preceding inequalities is

~~~text
n ≥ 110,000,000,000 e k³.
~~~

Indeed `g≤12001k²`. Thus `1512kR≤108873072000 e k³` and `6048kgv≤94429244448 e k³`. Also `d≤6001e`, `h≤12005e`, and
`M≥n/g−6000e≥9165902ek−6000e`, which exceeds `2d+3h` and `2v`. The remaining term `2(378e+94)` fits since `e≥1`.

Applying the bound after removing bare triangles gives an explicit cutoff at any fixed number of cut vertices and a restriction on possible counterexamples for every chosen set of marks. [Cut-vertex and covering bounds](README.md#consequences-for-possible-counterexamples)

## Finite checks

[check_lift.py](check_lift.py) enumerates all graph component split sizes and checks outer labels from literal integer triangles. It also reconstructs the complete difference interval and the four specified hub loads for three separate examples: 572, 1,020 and 1,612 free triangles, with 9,646 orbit allocations checked across these examples. The examples use explicit extremal base pairings and check the completion independently of seed construction. Run `python -I -B -O check_lift.py`.

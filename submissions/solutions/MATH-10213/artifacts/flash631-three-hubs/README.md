# Rosa labelings for triangular cacti with at most four cut vertices

A triangular cactus is a connected graph whose blocks are all triangles. Here a bare triangle attached at a hub has two new vertices. The order $n$ is the number of triangles, and the graph has $3n$ edges. A graceful labeling is an injection into $[0,3n]$ whose absolute edge differences are $[1,3n]$. A near-graceful labeling is an injection into $[0,3n+1]$ whose differences are $[1,3n-1]\cup\{3n+1\}$. Rosa's conjecture asks for the first spectrum at $n\equiv0,1\pmod4$ and the second at $n\equiv2,3\pmod4$.

**Theorem.** Every triangular cactus with at most four cut vertices has the labeling prescribed by Rosa, at every order.

For exactly four cut vertices the large-order argument covers arbitrary fan sizes from 938 triangles onward. It checks 17,808 choices of smallest load, hub ordering and order residue. A finite integer proof covers orders 5 through 937 on the same three minimal cores. Its input includes 17,484 literal certificates. Each one allows a range of fan counts, verified by applying Hall's marriage theorem to the triangle placements. [Large-order proof](four-independent/ALL_PROFILES.md) · [Finite proof and replay](four-finite/README.md)

For exactly four cut vertices, the same conclusion holds at every order when at most two vertices carry more bare triangles than they need to remain cut vertices. Either of those two vertices may carry arbitrarily many extra triangles, independently of the other. The theorem covers all three shapes of the minimal four-cut core. [Four-cut proof and certificates](four-cut/README.md)

**Three or four growing fans on a four-cut core.** When at most three cut vertices have extra bare triangles, every order from 293 onward is covered. When all four have at least 53 extras each, the counts can be chosen independently, with no further size or ratio condition. A table of small labeled cores and two Langford constructions give these bounds. [Proof and certificates](four-independent/README.md)

## Why two shapes suffice for three cut vertices

The block–cut tree has one node for each triangular block and one for each cut vertex. A block node is joined to the cut vertices it contains. With exactly three cut vertices, take the smallest subtree containing their three nodes. If a block in this subtree has degree three, its triangle contains all three cut vertices. Otherwise every block in the subtree has degree two, since it is on a path between cut vertices. Suppressing these degree-two block nodes gives a tree on three vertices, so there are two linking triangles forming a path. Every other triangle contains exactly one of the cut vertices and has two private vertices. A cactus with one or two cut vertices is a central-triangle case where some loads are zero. A single triangle takes the labels $0,1,3$. The graph with one vertex, if admitted as the zero-order case, takes label zero.

## Results

| Geometry of the three hubs | Covered sizes |
|---|---|
| Three hubs on one central triangle | All nonnegative load triples at all orders. The construction covers all orders from 77 onward and many smaller orders. A literal certificate inventory supplies the residual cases. |
| Three hubs on a path linked by two triangles | All positive end loads and nonnegative middle loads at all feasible orders. A uniform construction covers $n\ge101$. Smaller orders use exact component choices or literal certificates. |

Both constructions start with a Skolem pairing and reserve one or two terminal pairs for the linking triangles. Reflections preserve the differences on each triangle. The sizes of the components of a graph of possible label collisions determine which triangles can be moved together. The path construction chooses the label of the middle vertex according to its load. The equal central loads also have independent formulas that triple the differences of Skolem or Langford pairs. A separate extension gives a bound for adding two fans to a labeled core. The full Rosa conjecture remains open.

## Proofs and replay

The two main proofs describe the labelings in their full parameter ranges. The equal central proofs also give explicit row formulas with exact all-order interval checks. Lean checks the bounds and noncollision conditions for those rows. The written proofs connect the arithmetic to the labeled graphs. [Central triangle proof](irregular/central-midpoint.md) · [Path proof](path/README.md) · [Equal graceful](equal/README.md) · [Equal near-graceful](equal/NEAR.md) · [Extension and padding](irregular/README.md)

~~~bash
python -I -O -B equal/proof.py
python -I -O -B equal/near.py
python -I -O -B equal/audit.py
python -I -O -B irregular/check.py
python -I -O -B irregular/central.py
python -I -O -B irregular/central_all.py
python -I -O -B irregular/central_midpoint.py
python -I -O -B central-finite/check.py
python -I -O -B path/check.py
python -I -O -B path/finite_coverage.py
python -I -O -B path-finite/check.py
python -I -O -B four-cut/verify.py
python -I -O -B four-independent/check.py
python -I -O -B four-independent/four_check.py
python -I -O -B four-independent/four_literal.py
python -I -O -B four-independent/absorb.py
python -I -O -B four-independent/absorb_replay.py
python -I -O -B four-finite/verify.py
~~~

The Python checks use only the standard library. The four-cut finite replay also compiles a C# integer census. The central literal inventory has 3,404 labelings at 30 orders, and the independent construction controls check another 2,827 and 2,112 lists in the two central regimes. The path inventory has 15,570 literal labelings at 54 orders. Exact component arithmetic covers 64,055 profiles at the other 43 orders below 101, while the uniform formulas apply from 101 onward. The large-order checks also include 606 component inventories and 66 literal path examples. [Replay record](verification.json)

For the four-cut theorem, a designated vertex receives label zero and another receives a high label. Moving free triangles between these two vertices gives the two prescribed loads. Lean checks the label range, injectivity under the move rule and the three reflected edge lengths. The mathematical proof shows why the moves can be chosen in every required count. The Python verifier checks 32 symbolic cores, 1,336 cases below the uniform construction and another 302 examples built by that construction. [Four-cut proof](four-cut/README.md) · [Lean lemmas](four-cut/TwoAnchor.lean)

The additional three- and four-load bounds use written proofs and Python verification. The checks inspect 336 three-load seed/residue certificates, verify all 864 named order and residue choices used by the four-load theorem, and rebuild 1,024 complete labeled examples. For the uniform bound, a further replay builds 95 four-cut graphs after absorbing the smallest load, including every explicit prefix word. The existing Lean files concern the earlier equal central and two-anchor arguments. [Independent-load checks](four-independent/README.md)

## Prior work

Dyer, Payne, Shalaby and Wicks proved Rosa's predicted labeling for Dutch windmills with two pendant triangles. Alkasasbeh, Dyer and Shalaby covered all shapes with three pendants and a four-pendant subclass at sufficiently large orders. The ordinary equal-load position pairs are Skolem's construction as displayed in Dyer et al., Tables 1–2. The other constructions use the extremal pattern given by Bubear and Hall, and Simpson's existence theorem supplies their Langford suffixes. [Skolem (1957)](https://doi.org/10.7146/math.scand.a-10490) · [Dyer et al. (2012), Tables 1–2](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=8) · [Simpson (1983)](https://www.sciencedirect.com/science/article/pii/0012365X83900080) · [Bubear and Hall, Theorem 3.6](https://bica.the-ica.org/Volumes/84/Reprints/BICA2018-24-Main-Reprint.pdf#page=10) · [Alkasasbeh et al. (2025), §4](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf#page=22)

The related project submissions report a finite census through order 13, all orders with four or five triangles away from a hub, a linear threshold for padding an arbitrary core at one vertex, and all cacti with at most two cut vertices. When each hub of the central triangle has one petal, this is the split two-pendant windmill for which Dyer et al. reproduce a labeling by Rosa. Two petals per hub fall within the four-off-hub result. With $t$ petals at each hub, $2t$ triangles lie away from any one hub. The coverage here allows all three loads to grow together and allows arbitrary imbalance. [Dyer et al., proof of Theorem 3.4](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf#page=13) · [Finite census #2160](https://github.com/Okidoki9903/unsolved-science/pull/2160) · [Bounded off-hub result #3754](https://github.com/Okidoki9903/unsolved-science/pull/3754) · [Two cut vertices #3756](https://github.com/Okidoki9903/unsolved-science/pull/3756)

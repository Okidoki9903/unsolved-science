# Earlier cubic construction for an arbitrary number of prescribed hubs

This construction gives the original cubic threshold. The [quadratic construction](README.md) gives the current bound. The verification record here describes the original staged snapshot, with its then-current README and submission entry.

Let $G$ be any triangular cactus with $e\ge1$ triangles and $k\ge2$ distinct marked vertices. At each marked vertex attach any prescribed number of bare triangles, each with two new vertices. Put $C=110{,}000{,}000{,}000$. If the final order $n$ satisfies

$$n\ge C e k^3,$$

the resulting cactus has the labeling prescribed by Rosa. The mark receiving the largest added load can have label zero. The marks can be adjacent or far apart, and the added loads can include zeros.

The order counts triangles. The graceful case, $n\equiv0,1\pmod4$, uses distinct vertex labels in $[0,3n]$ and every edge difference in $[1,3n]$ once. The near-graceful case, $n\equiv2,3\pmod4$, uses vertex labels in $[0,3n+1]$ and replaces edge difference $3n$ by $3n+1$.

## How the two constructions fit

Root the original core at the mark receiving the largest load. Give that mark color A and the mark with the second-largest load color C. The other marked vertices can take any colors. The seed puts the low marks and the offsets of the high marks in the zero class modulo $g=12000k^2+1$, and leaves one interval of missing differences. The completion uses a Langford pairing whose slots are expanded into cells of size $g$. The permutation inside each cell makes every possible collision stay within one residue group of size one or two. Assign each group to one low and one high hub. A component argument gives every required split inside the group, and two principal hubs absorb the unused capacity. [Modular seed](SEED.md) · [Inflation and allocation](LIFT.md)

Here is the interface between the proofs. In the seed notation, $D=\max(3e,12)\le12e$, and for our choice of $g$ the bounds

$$A_0\le(27D+279)g+31,\qquad A\le(81D+841)g+93$$

give $R\le A\le6000ge$ and $v=\lceil W_{\max}/g\rceil\le1301e$. All marked low labels are multiples of $g$, so $gv=W_{\max}\le A_0$. The installed high offsets satisfy $U_{\max}\le4r+2+2gD\le2A_0-g$, since $A_0=3r+1$ and the seed choice gives $2r-2gD\ge g$. Thus $A\ge3A_0+1$ gives $A-U_{\max}\ge g(v+1)$. The high offsets also exceed every seed low label and are below $z$ once $n$ reaches the stated bound.

The seed congruences give $A\equiv z\equiv(g-1)/2\pmod g$ and $4g\mid z-A$. Its ordinary or hooked pad supplies the high band ending at $3n$ or $3n+1$, respectively. The companion lift proof verifies that $n\ge C e k^3$ meets the remaining length and allocation bounds. The two largest loads can therefore pay for the fixed root petals and for the unused slots in the groups assigned to smaller loads. For cases in which the second-largest load is too small, the proof uses the single-hub bound of the companion submission. [One-hub proof at the submitted revision](https://github.com/flash631/unsolved-science/blob/a1f1d56b14ae93cec27e5cadcb5d10e076d7a430/submissions/solutions/MATH-10213/artifacts/flash631-bounded-pendants/linear/README.md)

## Consequences for possible counterexamples

For exactly $k\ge2$ cut vertices, mark all of them and remove the bare triangles. The remaining block–cut tree has $k$ marked vertex nodes and $e$ block nodes, each adjacent to at least two marked vertices. Therefore $2e\le e+k-1$ and $e\le k-1$. The theorem covers every cactus of order at least $C(k-1)k^3$. When there is only one cut vertex, the cactus is a windmill, with the classical Skolem or hooked Skolem labeling. The no-cut case is a single triangle. Thus for each fixed number of cut vertices there is an explicit finite range left to check.

There is also a restriction using an arbitrary set $S$ of $k\ge2$ marked vertices. Let $d$ count blocks missing $S$. Remove every bare triangle at a mark whose other vertices are both private and unmarked. The remaining core still contains all marks and all $d$ blocks missing them. Remove the marked vertex nodes from its block–vertex incidence tree and contract each resulting component. Each component meets a positive number $j$ of distinct marks by exactly $j$ edges, and the resulting graph is a tree. Consequently $\sum(j-1)=k-1$. A component meeting one mark can contain only one block containing a mark. If that block was kept, its branch contains at least one block missing the marks, since otherwise the block would have been removed as bare. A component meeting $j\ge2$ marks can contain at most $j$ blocks containing a mark. It follows that the retained order is at most $2d+\sum_{j\ge2}j\le2d+2(k-1)$.

Applying the theorem to that core shows that every counterexample satisfies

$$d>\frac{n}{2Ck^3}-(k-1)$$

for every choice of the $k$ marks. For any fixed $k$, even the $k$ vertices that cover the most triangles must miss a positive fraction of the triangles in a growing sequence of counterexamples. The full Rosa conjecture remains open.

## Independent replay

Run the following commands from this directory with the Python standard library.

~~~sh
python -I -B check_seed.py
python -I -B check_lift.py
python -I -B check_complete.py
~~~

The seed replay checks 2,420 residue cases, literal affine seeds and a hooked padding control. The lift replay checks 9,646 orbit allocations and three complete free-triangle spectra. The integrated example starts with an actual modular seed and constructs a graceful cactus of order 333,509 with seven marked vertices and seven nonzero added loads. It checks every vertex label and edge difference, and rejects two corrupted petals. The example uses a smaller modulus and explicit Langford pairs to keep the replay practical. The same program checks the two pruning bounds on 54,592 arbitrary marked sets and 114 sets of cut vertices, and tests the threshold parameters in 864 cases. [Exact verification record](verification.json)

The Lean file checks that collisions between two low placements, two high placements, or one of each force the claimed congruence of their slots. It also checks placement ranges and the exclusion of terminal collisions. The written proof supplies the graph decomposition, allocation and size arguments, using the ordinary and hooked pairing existence theorems. [Lean arithmetic](Orbits.lean)

## Related work

Dyer, Payne, Shalaby and Wicks give Langford extensions of triangular windmills. Alkasasbeh, Dyer and Shalaby prove the case of three off-hub triangles, including configurations that extend away from a vane. López and Muntaner-Batle give odd-factor inflation of the order and defect of a Langford pairing. Here the chosen involution confines collisions to residue groups, and the modular seed and terminal guard let the groups be assigned to arbitrary prescribed hubs. [Dyer et al. (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al. (2025), Theorem 1.1](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [López and Muntaner-Batle (2016), Theorem 3.1](https://doi.org/10.1016/j.ejc.2015.11.004)

The companion reduction gives substantially smaller bounds for one, two or three marked vertices, while the all-order three-cut-vertex result handles that entire class directly. The modular construction here treats any number of marked vertices with one formula. [One to three marked vertices, #3754](https://github.com/Okidoki9903/unsolved-science/pull/3754) · [At most three cut vertices, #3765](https://github.com/Okidoki9903/unsolved-science/pull/3765)

# Rosa labelings with an arbitrary number of prescribed hubs

Let a triangular cactus with $e\ge1$ triangles have $k\ge2$ distinct marked vertices. At each mark, attach any prescribed number of bare triangles, each with two new vertices. Write $n$ for the final number of triangles. The resulting graph has the Rosa labeling whenever

$$n\ge 36{,}000{,}000\,e k^2.$$

Any mark tied for the largest number of added triangles can receive label zero. The marks can be adjacent or far apart, and the added counts can include zeros. At $n\equiv0,1\pmod4$ the vertex labels are distinct members of $[0,3n]$ and the edge differences are $1,\ldots,3n$. At $n\equiv2,3\pmod4$ the vertex range extends to $3n+1$ and the difference $3n+1$ replaces $3n$.

## Proof of the quadratic bound

Write $W=n-e$ for the total number of added triangles and $p$ for the largest individual count. Root the graph at a mark of weight $p$. There are at most $e+W-p$ triangles missing the root. If $n\ge378(e+W-p)+94$, use the one-hub construction there. Otherwise, since $n\ge379(378e+94)$, we have

$$W-p>\frac{n-(378e+94)}{378}\ge\frac{n}{379}.$$

The one-hub result is the only fallback used here. Its proof is pinned to the corresponding submission revision. [One-hub construction](https://github.com/flash631/unsolved-science/blob/a1f1d56b14ae93cec27e5cadcb5d10e076d7a430/submissions/solutions/MATH-10213/artifacts/flash631-bounded-pendants/linear/README.md)

Take a proper three-coloring that minimizes the largest total weight of a color. Swapping two colors on one connected two-color component shows that the largest color weight is at most $(W+p)/2$. Give the root color A and call the heavier of the other colors C. Its weight is at least $(W-p)/4$. The two other colors together weigh at least $(W-p)/2$. Thus the C marks have weight greater than $n/1516$ and the other marks have weight greater than $n/758$. [Weighted coloring proof and sharp example](quadratic/BALANCE.md)

Choose $g=3060k+1$, so $g\equiv1\pmod{60}$. Construct the modular core with the A and B marks low and the C marks high. Prepend an ordinary Langford block, shift the old high labels, and pivot the pairs starting in the first $W_{\max}$ new slots, where $W_{\max}$ is the largest marked low label. The pivot keeps all edge differences and makes these high slots vacant. Append the terminal ordinary or hooked pairing. This seed has $R\le5722ge$ triangles, includes the original core, and uses $R-e$ of the root's new petals. The ordinary bulk pairing exists if $n\ge17167ge$. Since $g\le3061k$, this inequality follows from $n\ge36{,}000{,}000\,e k^2$ for $k\ge2$. [Modular core](SEED.md) · [Vacant-slot construction and pairing bound](quadratic/GUARD.md)

The seed fits at the root because $n\ge e+2kR$. Indeed $2kR\le2\cdot5722\cdot3061\,e k^2$, and the remaining margin is at least $e$. Hence $p\ge(n-e)/k\ge2R$, so the seed uses at most $p/2$ of the root's weight. The residual low-side total is at least half its original weight, and the high-side total is unchanged. Each side therefore has more than $n/1516$ remaining triangles to receive.

Write $m=n-R=gM$. Inflating the ordinary bulk pairing gives one residue orbit of $M$ triangles and $(g-1)/2$ of $2M$. A residue orbit is one or two classes of slot numbers modulo $g$. Within any orbit, the triangles can be split in every integer proportion between any one low and one high mark. The vacant slots let low translations use even the last bulk slot. Distinct orbits place their outer vertices without collisions. Since $g>3032k$, the residual total on each side exceeds $n/1516\ge m/1516>2kM$. The bipartite tree allocation assigns all orbit sizes exactly under this condition. Together with the seed, these placements realize the prescribed counts and the full edge-difference spectrum. [Inflation](LIFT.md#inflating-the-pairing) · [Bipartite tree allocation proof](quadratic/TREE.md)

## Consequences for possible counterexamples

Put $C=36{,}000{,}000$. For exactly $k\ge2$ cut vertices, mark them all and remove the bare triangles. The remaining block–cut tree has $k$ marked vertex nodes and $e$ block nodes, each adjacent to at least two marks. Thus $2e\le e+k-1$, so $e\le k-1$. Every such cactus of order at least $C(k-1)k^2$ has the Rosa labeling. The one-cut case is a windmill and the no-cut case is a single triangle. For each fixed number of cut vertices, the possible exceptions lie in an explicit finite range.

For any set $S$ of $k\ge2$ distinct vertices, let $d$ count the triangles avoiding $S$. Prune bare triangles at $S$, then delete the marked vertex nodes from the remaining block–vertex incidence tree and contract its components. A component adjacent to $j$ marks has $j$ distinct edges to them. Since the contracted graph is a tree, $\sum(j-1)=k-1$. A component with $j=1$ has at most one marked block, and such a block survives pruning only if the component also contains a block missing all marks. A component with $j\ge2$ has at most $j$ marked blocks. The retained core therefore has at most $2d+\sum_{j\ge2}j\le2d+2(k-1)$ triangles. Applying the theorem shows that every counterexample satisfies

$$d>\frac{n}{2Ck^2}-(k-1).$$

For a fixed $k$, even the $k$ vertices that cover the most triangles must miss a positive fraction of the triangles in any growing sequence of counterexamples. The full Rosa conjecture remains open.

## Replay

Run from this directory with the Python standard library.

~~~sh
python -I -B quadratic/check_balance.py
python -I -B quadratic/check_tree.py
python -I -B quadratic/check_guard.py
python -I -B quadratic/check_threshold.py
~~~

The coloring replay exhausts small instances and checks the sharp fixed-root example. The integer allocation replay reconstructs the individual orbit assignments. The graph replay checks every vertex label and edge difference, including a five-hub labeling that uses the vacant strip and the tree allocation together. Its explicit pairings use a smaller modulus than the uniform theorem. The threshold replay checks the arithmetic and endpoint conditions in the proof. [Quadratic verification record](quadratic/verification.json)

The earlier $110{,}000{,}000{,}000\,e k^3$ method and its original checkers remain available. The shared Lean file checks the residue-collision and placement-range identities. The written proofs establish the existence and graph arguments, including the new coloring, vacant-slot construction, and tree allocation. [Earlier proof and replay](CUBIC.md) · [Lean arithmetic](Orbits.lean)

## Related work

Dyer, Payne, Shalaby and Wicks give Langford extensions of triangular windmills. Alkasasbeh, Dyer and Shalaby prove the case of three off-hub triangles, including configurations that extend away from a vane. López and Muntaner-Batle give odd-factor inflation of the order and defect of a Langford pairing. The modular construction here uses an involution to confine collisions, then the vacant slots and the tree allocation let it handle any number of prescribed hubs. [Dyer et al. (2012)](https://ajc.maths.uq.edu.au/pdf/53/ajc_v53_p151.pdf) · [Alkasasbeh et al. (2025), Theorem 1.1](https://ajc.maths.uq.edu.au/pdf/91/ajc_v91_p242.pdf) · [López and Muntaner-Batle (2016), Theorem 3.1](https://doi.org/10.1016/j.ejc.2015.11.004)

The companion reduction has smaller bounds for one, two or three marked vertices. The three-cut-vertex result covers that entire class at all orders. [One to three marks, #3754](https://github.com/Okidoki9903/unsolved-science/pull/3754) · [At most three cut vertices, #3765](https://github.com/Okidoki9903/unsolved-science/pull/3765)

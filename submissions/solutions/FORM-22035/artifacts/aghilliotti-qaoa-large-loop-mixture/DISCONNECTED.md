# A disjoint-union counterexample to the QAOA large-loop conjecture

The Large Loop Conjecture of [Wurtz and Lykov (2021), p. 3](https://doi.org/10.1103/PhysRevA.104.052419) predicts that the worst optimized approximation ratio at a fixed QAOA depth is achieved on bipartite regular graphs of sufficiently large girth. [Binkowski (2026), Conjecture 1](https://arxiv.org/abs/2609.27703v2) states the inequality for arbitrary regular graphs and compares graph-specific optima. We disprove that inequality at depth $2$ and degree $9$ using a finite bipartite regular graph. The graph is disconnected, as permitted by the literal arbitrary-regular-graph statement. The cubic case and a connected-only formulation are outside this result.

## Use a tree-objective component as an anchor

Let $f$ be the depth-two, degree-nine tree objective per edge, and let $s=\max f$. Let $g$ be the corresponding per-edge objective for $K_{9,9}$. Both are functions of the same four QAOA angles. The maximum exists since the QAOA functions are continuous and periodic. Also $g\le1$ because each edge term of the MaxCut Hamiltonian is a $0$–$1$ projection.

Take $X$ to be the bipartite incidence graph on two disjoint copies of $\mathbb F_{11}^2$, with point $(x,y)$ adjacent to line $(a,b)$ if $y=ax+b$ and $a-x$ is in $\{0,\ldots,8\}$. Both sides have degree nine. For a fixed point, each of the nine shifts determines one slope and one intercept. For a fixed line, each shift determines one abscissa and one ordinate. Distinct points have at most one common line even before the shift condition. Therefore the graph is simple, bipartite and has no cycles shorter than six. It has 1,089 edges.

At depth two each edge of $X$ has the tree objective, by the standard QAOA light-cone calculation in the source, equivalently Binkowski's Corollary 3. Since $X$ is bipartite its maximum cut is its full edge count, so its approximation ratio at every angle vector is exactly $f$.

Form $G$ as the disjoint union of $10^{15}$ copies of $X$ and one $K_{9,9}$. The circuit uses one common angle vector for the entire graph. The initial state factors across components, and the mixer and cost Hamiltonians are sums of operators on disjoint tensor factors, so the resulting state also factors and the expected cut is the sum of component expectations. The full edge count is the maximum cut, and the approximation ratio at any angles is
$$
F_G=(1-\varepsilon)f+\varepsilon g,
\qquad \varepsilon=\frac{81}{81+1089\cdot 10^{15}}.
$$

## Strict loss at all choices of angles

Binkowski’s Theorem 8(ii) proves a strict loss on $K_{9,9}$ at every angle vector with $f\ge b_0$, where the printed cutoff is approximately $0.6391275408952286$. Its certified loss exceeds $1/400$. We take the rational cutoff $B=0.6391275408952287$, above both his printed decimal and the exact dyadic cutoff in his accompanying code. Thus if $f\ge B$, then
$$
F_G=f+\varepsilon(g-f)\le s-\varepsilon/400.
$$

For $f<B$, use $g\le1$ to obtain
$$
F_G\le B+\varepsilon(1-B)<0.63912754089522875<s.
$$
The first strict inequality is rational arithmetic. The second is checked by evaluating the tree formula at Binkowski's disclosed dyadic witness angles. The included checker applies rational Taylor bounds for sine and cosine, with outward rounding on a fixed rational grid, to Marwaha's closed formula for the tree objective. The certified lower endpoint is greater than $0.6391275408952287655$. Both angle regions have a uniform positive gap below $s$. Hence the optimized approximation ratio of $G$ is strictly below the large-girth bipartite optimum, disproving the stated large-loop inequality.

Binkowski's Corollary 9 already refutes the fixed-angle conjecture. His Corollary 11 shows that $K_{9,9}$ on its own has an optimized ratio above the tree optimum. Our graph refutes the large-loop inequality because optimizing one angle vector for the union is different from separately optimizing the components. Theorem 8 supplies the cited global Arb inequality. Our exact replay separately checks the anchor, rational inequalities and strict tree lower bound. The supporting Lean file checks the all-angle mixture argument and the finite-field incidence identities.

## Connectedness

The printed large-loop statements do not impose connectedness. Joining the components by degree-preserving switches changes the short cycles in the exceptional component and does not preserve its QAOA objective automatically. A connected cover of $K_{9,9}$ cannot preserve all its four-cycles locally unless it is degree one. To see this, take the spanning tree consisting of the star of a fixed left vertex and the star of a fixed right vertex. Its fundamental cycles each have length four. If all four-cycles lift closed, every fundamental cycle acts trivially on the covering fibers, so the cover is a disjoint union of copies. The connected counterexample and its additional local circuit analysis appear in [SOLUTION.md](SOLUTION.md).

## Reproduction

From the artifact directory run `python3 verify.py`. The tree expression is the depth-two expression of [Marwaha (2021)](https://arxiv.org/abs/2101.05513), also specified in [Binkowski's reproducibility code](https://github.com/MarkAureli/wl-counterexample). The checker uses the disclosed witness angles as exact dyadic fractions and needs no third-party numerical library.

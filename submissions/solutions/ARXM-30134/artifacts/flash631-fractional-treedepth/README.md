# Computing fractional graph packing numbers

A fractional packing is a random proper colouring of the entire graph. Every vertex must use each of its available colours equally often. The problem asks how large the lists must be for this to work for every choice of lists. In the correspondence version, each edge has its own matching of forbidden pairs of colours.

The workshop asks for an algorithm on graphs of fixed treewidth. The source paper also asks the question for treedepth and pathwidth. Kashima, Maezawa and Zhu have resolved the integral list-packing question at fixed treewidth. The two reductions here concern fractional packing. [Workshop problem 2.11](https://arxiv.org/html/2411.10046v1#S2) · [Question 7.3 and note added, p. 17](https://arxiv.org/pdf/2410.02695#page=17) · [Integral algorithm](https://arxiv.org/abs/2603.26187)

| Graph class | Result for ordinary lists and correspondence covers |
| --- | --- |
| Treedepth at most $d$ | Compute both numbers in $f(d)(|V|+|E|)$ time. For each tested list size the algorithm picks one bounded induced subgraph before the lists or matchings are supplied. [Proof and size bound](fractional-treedepth.md) |
| At most $b$ vertices of degree at least three within each block | Compute both numbers in $g(b)(|V|+|E|)$ time. At list size three, each block needs at most $b+\binom b2$ vertices for lists and $b+4\binom b2$ for correspondence covers, apart from the directly decided bridges and cycles. At larger list sizes $b$ vertices suffice. [Block reduction](branch-kernel/proof.md) |

The kernels preserve whether every assignment of the tested size packs. An individual assignment may pack on the kernel but fail on the original graph. The treedepth checker includes such an example.

For $t$ shared vertices and lists of size $k$, at most $k^t-t(k-1)$ interchangeable pieces suffice. The same argument bounds **any minimal failing graph** of treedepth $d$ by $d\,k^{d(d-1)/2}$ vertices. It works with pieces of different shapes for this last statement. The proof uses the dimension of the joint distribution on the shared vertices.

Both parameter functions are computable. The second row allows arbitrarily long paths inside a block. A graph of treewidth three can have unbounded treedepth and arbitrarily many branch vertices in one block. The general fractional treewidth and pathwidth cases remain open.

## Reproduce the checks

Run these commands from this directory using Python 3 and its standard library.

```sh
python -I -B check_treedepth.py
python -I -B branch-kernel/check.py
python -I -B solve.py --vertices 3 --edge 0 1 --edge 1 2 --edge 0 2 --mode correspondence --k 2
python -I -B solve.py --vertices 2 --edge 0 1 --mode list --k 3
```

The triangle example returns `NO` with its obstructing assignment and a rational separating vector. The single edge returns `YES` after eight representative list assignments. The reference program tests a supplied list size exhaustively. Its enumeration can be expensive even on a small graph. [Solver](solve.py)

The treedepth checker compares 180 palette assignments, 729 binary list instances and 1,024 binary correspondence instances. It also checks eight induced-subgraph reductions, exact linear feasibility on 121 examples, and marginals after copying subtrees. For infeasible inputs the linear solver verifies a separating vector against every proper colouring. [Exact checker](check_treedepth.py)

The Lean proof covers preservation of a balanced finite sample by slot-preserving maps, equality-preserving list renaming, and deletion of interchangeable sibling copies given a complete finite catalogue of allowed decorations. A finite rational probability distribution is represented by repeating each colouring according to its weight with a common denominator. The written proofs supply the graph constructions, the sharper Helly bound used by the program, the catalogue bounds, the branch-vertex result and the time bounds. From the repository root run the following check. [Formal proof](Packing.lean)

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/ARXM-30134/artifacts/flash631-fractional-treedepth/Packing.lean
```

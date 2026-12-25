# MATH-10206 · No coloring-game monotonicity counterexample through nine vertices

I checked every palette size for every unlabeled simple graph through order nine. No graph let Alice force a complete coloring with k colors and then lose with k+1. This excludes all 288,266 graphs through nine vertices, including disconnected graphs and the trivial one-vertex case. The general question remains open. The k = 2 implication for arbitrary graph size is already established in the literature. [Zhu’s question](https://doi.org/10.1006/jctb.1998.1878) · [Borowiecki and Sidorowicz, Section 4](https://doi.org/10.1016/j.disc.2005.11.060) · [Prior Lean reduction](https://github.com/Okidoki9903/unsolved-science/pull/1296)

| Vertices | Graphs | Palettes evaluated by minimax | Win-to-loss transitions |
| ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 |
| 2 | 2 | 0 | 0 |
| 3 | 4 | 2 | 0 |
| 4 | 11 | 12 | 0 |
| 5 | 34 | 65 | 0 |
| 6 | 156 | 417 | 0 |
| 7 | 1,044 | 3,639 | 0 |
| 8 | 12,346 | 52,250 | 0 |
| 9 | 274,668 | 1,361,531 | 0 |

## Rules and exact search

Alice moves first. Both players must legally color one uncolored vertex with an available color, and neither can pass. Alice wins if all vertices are colored. A vertex that has already lost every available color can never be colored, so the solver may immediately give Bob the win at that node. The game tree is finite. Alice’s node is winning if at least one legal child is winning. Bob’s node is winning for Alice if every legal child is winning. The solver evaluates each palette independently, so it makes no monotonicity assumption. [The standard alternating game](https://arxiv.org/abs/2412.17668)

The solver memoizes a partial coloring after renaming colors by first occurrence in vertex order. The turn is fixed by the number of colored vertices. At any step all unused colors are interchangeable, so one unused color suffices among the legal options. A state can also be accepted early when every uncolored vertex has fewer than k possibly distinct neighbor colors, counted by adding its distinct currently observed neighbor colors to its uncolored neighbor count. No later legal move can violate that bound. On the initially empty board, one color is enough only for an edgeless graph, and more colors than the maximum degree make blocking impossible. These rules cover the remaining palettes analytically, including all palette sizes above the graph order.

The search read McKay’s complete graph6 files, which contain one representative of every simple graph isomorphism class at each order. It checked all 1,100 selected graph–palette decisions from 237 graphs against a separate direct minimax implementation without color canonicalization or early blocking, including fixed-seed larger samples at orders seven through nine. The order-nine line records 753,978,293 evaluated search states across all its nontrivial palettes. [McKay’s graph data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

## Reproduce

The program needs a C++20 compiler. From the artifact directory, download the same graph6 files and run the search. The results file is comma-separated text, with semicolon-delimited wins by palette in the last column. The one-vertex graph follows directly from the game rules.

```bash
for n in 2 3 4 5 6 7 8 9; do
  curl -fsSLo "graph$n.g6" "https://users.cecs.anu.edu.au/~bdm/data/graph$n.g6"
done
c++ -O3 -std=c++20 siddsg7-coloring-game-search.cpp -o coloring-game-search
./coloring-game-search graph[2-9].g6 > coloring-replayed.txt
diff -u siddsg7-coloring-game-results.txt coloring-replayed.txt
```

Input SHA-256 values, in increasing graph order

```text
b7cd2a004ade86133158ffa94292f1d79a1fa154874706bf33b9e841cd3fa4cb  graph2.g6
aefbaa12a956ed1f415fa897c455185134275a89a57ce1ef7d38f771c0d9129e  graph3.g6
c98e9d5ed38843ff55effb40b3ccc33e348027626268109e4811b64f4d7455ff  graph4.g6
9481bb6227eb9eb8e3de2a9d98ba29428dce99fb640bdb8f5752914b40ddc0fb  graph5.g6
3e854c54447bbde07316b94338a0b39ddb7d2c094dd63fb8867df829fdcc8043  graph6.g6
5a878f1a46606da4733df250bf9a412d6ae0b3c73c2112e25d66ba00ae565b56  graph7.g6
546a249902101c97d3aa590f93e53366854bd0a6f405aa59bdb32d25c57f845a  graph8.g6
839f67ecc73b1f539128694badebe27adf4f0fb1ee6d0663b7ad9868100d5123  graph9.g6
```

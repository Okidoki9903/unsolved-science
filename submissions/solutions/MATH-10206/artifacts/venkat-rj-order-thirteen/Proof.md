# Three-to-four color monotonicity in three 13-vertex families

We use the ordinary game on a finite simple graph. Alice moves first from an empty board. Each player colors any uncolored vertex with any color absent from its colored neighbors. Alice wins if every vertex gets colored. Bob wins as soon as an uncolored vertex has no legal color, since a legal color cannot return later. [Problem statement](https://unsolvedscience.org/problems/#MATH-10206) · [Zhu](https://doi.org/10.1006/jctb.1998.1878) · [Hollom](https://arxiv.org/abs/2308.03528)

## Results

With three colors, every Alice win in the following populations stays a win at four colors. In the second and third rows, the first vertex is prescribed and its color has been fixed. Bob is next in both games.

| Population | Graphs or uncolored bodies | Comparisons after degree and symmetry filters | Three-color wins in those comparisons | Reversals |
| --- | ---: | ---: | ---: | ---: |
| 13-vertex bipartite graphs, from the empty board | 2,527,712 | 2,515,245 | 370,657 | 0 |
| Connected 11-vertex bipartite body and one isolate, after an opening | 25,598 | 36,432,748 | 401,659 | 0 |
| 12-vertex tree, after an opening | 551 | 1,220,832 | 148,945 | 0 |

For the first row, we omit graphs of maximum degree at most three, since Alice automatically wins with four colors. The graph count includes disconnected graphs. In the other two rows, the body is the connected part of the uncolored graph. We omit the 11-cycle and the 12-vertex path because every uncolored vertex has at least three legal colors and at most two uncolored neighbors. The comparisons in these rows count choices of the opener's neighbors after identifying choices related by swaps of twin vertices. Further graph symmetries can produce repeated positions in those counts. The opener's adjacency is unrestricted, so the full graph in these rows can contain triangles.

## Why the computation covers the stated cases

For a partial coloring, form the legal-color list at each uncolored vertex. A state with no vertices left is an Alice win. An uncolored vertex with an empty list gives a Bob win. Otherwise an Alice turn is winning exactly when at least one legal move leads to an Alice win. A Bob turn is winning for Alice exactly when every legal move leads to an Alice win. Each recursion colors one vertex. If every remaining vertex already has more legal colors than uncolored neighbors, all future moves are safe.

The empty-board search uses this recurrence, identifying states related by a global permutation of colors. Two uncolored vertices with the same neighbors outside their pair are interchangeable when their legal colors agree. The search also tries a marking-game bound. If Alice can keep every unplayed vertex below three marked neighbors, that vertex always has a legal color at both palettes. This bound certifies a win without searching the two coloring games. The remaining three-color winners are compared with four independently. No state cap is used. [Ordinary solver](OrdinaryGame.cpp)

For a prescribed opening, fix the name of its color. Its neighbors alone lose access to that color initially. The solver enumerates every neighborhood of the opener in the connected body. A swap of two body vertices with identical neighborhoods outside their pair exchanges the corresponding two bits of an opener neighborhood, so one ordering of those bits suffices. The isolate, when present, is an always-legal move with no effect on the body. It behaves identically whether it is adjacent to the opener. The search groups 64 neighborhoods in a machine word and applies the same minimax recurrence separately to each bit. Its memo records the bits already decided for each partial state. The initial state cap is a performance cutoff. Every capped search is retried without a cap, and every shard finishes. [Rooted solver](RootedMaskCensus.cpp)

## Reproduction

Use a C++17 compiler, Python 3.10 or later for the audit, and `geng` from nauty 2.9.3. The graph generator enumerates nonisomorphic graphs. The tree generator selects connected graphs on twelve vertices with eleven edges. Each replay compares its final output with the corresponding recorded shard. [nauty](https://pallini.di.uniroma1.it/) · [McKay and Piperno](https://doi.org/10.1016/j.jsc.2013.09.003) · [Recorded shard summaries](recorded/)

```sh
for shard in 0 1 2 3 4 5 6 7; do
  bash replay.sh empty-bipartite "$shard"
  bash replay.sh rooted-bipartite "$shard"
done
for shard in 0 1 2 3; do
  bash replay.sh rooted-tree "$shard"
done
```

For the separate audit, build both solvers and run the direct named-color checks. The audit also checks every retained neighborhood of two sample bodies with the expanded ordinary solver and compares the smaller-palette win counts against the batched recurrence.

```sh
c++ -std=c++17 -O3 -Wall -Wextra -Werror OrdinaryGame.cpp -o /tmp/math10206-ordinary
c++ -std=c++17 -O3 -Wall -Wextra -Werror RootedMaskCensus.cpp -o /tmp/math10206-rooted
python3 audit.py /tmp/math10206-ordinary /tmp/math10206-rooted
```

The smaller-order exact searches and the odd-order prescribed-opening reduction are separate contributions. The latter also covers certain high-degree roots. The scope here is the three populations in the table, and the unrestricted question above these cases remains open. [Through order nine](https://github.com/Okidoki9903/unsolved-science/pull/2684) · [Order ten](https://github.com/Okidoki9903/unsolved-science/pull/3696) · [Prescribed-opening reduction](https://github.com/Okidoki9903/unsolved-science/pull/3692)

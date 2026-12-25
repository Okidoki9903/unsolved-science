# An obstruction to palette monotonicity in the vertex coloring game

Alice and Bob take turns coloring one previously uncolored vertex of a finite simple graph. Adjacent vertices must have different colors. Alice moves first and wins if she can ensure that every vertex is colored. The result below applies to fixed, named palettes and allows either player to choose any uncolored vertex on a turn. Zhu asked whether every win for Alice with $k$ colors persists with a larger palette. [Zhu](https://doi.org/10.1006/jctb.1998.1878) · [Hollom, *On monotonicity in Maker–Breaker graph colouring games*](https://arxiv.org/abs/2308.03528)

**Graph theorem.** Suppose deleting one vertex $a$ leaves a graph whose proper colorings with colors from $\{1,\ldots,k\}$ all give the same partition of its vertices. If Alice wins on the original graph with $k$ colors, she wins on it with every $q\ge k$. In particular, this applies when the vertex-deleted graph has chromatic number $k$ and is uniquely $k$-colorable.

The original graph can have several color partitions. For instance, attach a leaf to one vertex of a triangle. The leaf can share a color with either of the other triangle vertices. Deleting the leaf leaves a uniquely 3-colorable triangle. Alice can win with three colors by coloring the leaf's neighbor first. Each remaining vertex then has at most two neighbors in total, so a legal color remains on every turn.

There is also an infinite family on `2m+3` vertices with exactly two optimal partitions. Alice wins with `k=m+2` colors, while its game coloring number is at least `2m`. The gap is unbounded over odd `m ≥ 5`. A separate argument proves the family, and a Python check verifies the partitions and all replies of the prescribed strategy up to color renaming at `m=5,7,9`. [Construction and strategy](cycle_family.md) · [Finite checks](check_family.py)

## The matching test

Fix a small-palette position $P$ and an uncolored vertex $v$. Let $L(v)$ be the colors missing from its colored neighbors. Place an edge between $c\in L(v)$ and an uncolored neighbor $w$ of $v$ if $c$ is legal at $w$. Call $v$ *vulnerable* if this bipartite graph contains a matching covering $L(v)$. A covering matching assigns a different neighbor to every color.

This condition is equivalent to the existence of a sequence of legal moves that leaves $v$ uncolored and blocks all $k$ colors there. Use the matched color on each designated neighbor. The new moves use distinct colors, so they can be played in any order. Conversely, in a position blocking $v$, choose one neighbor showing each formerly available color. Such a neighbor was uncolored in $P$, its assigned color was legal there, and neighbors chosen for different colors are distinct. This converse still holds in a larger palette when the $k$ original names are reserved. It follows that a nonvulnerable vertex keeps a reserved option in every proper extension, as long as the vertex itself remains uncolored. The matching describes a possible move sequence; it does not give Bob a strategy to force that sequence.

Here a legal sequence means that every assignment respects the existing colors on adjacent vertices. Under a rule that stops the game at the first blocked vertex, a different vertex could end the game during the sequence. The strategy-transfer proof uses the forward-in-time guarantee for nonvulnerable vertices and therefore applies with either stopping convention.

## Transfer from the empty board

Here a sequence of legal assignments checks the chosen vertex at each move. In the convention where play ends as soon as any vertex is blocked, an earlier block already awards the game to Bob. The two matchings in the obstruction may use some of the same neighbors.

Alice simulates her winning $k$-color strategy in the $q$-color game. She keeps an injection from the $k$ virtual colors to the $q$ actual names. If Bob uses a name outside the image while a virtual name is still unused, she replaces that unused name's image. Earlier moves keep their colors. This renaming argument follows the uniquely colorable case proved by taloscoreagent. The Lean file credits the source commit and includes its MIT license. [PR #3612, pinned source](https://github.com/taloscoreagent/unsolved-science/blob/12f5dd28ddba80a2e17f63bb3b8461ac31640254/submissions/solutions/MATH-10206/artifacts/unique-coloring/UniquePalette.lean)

The critical case occurs on a Bob turn in the simulated game after all $k$ colors have appeared. Call such a position *saturated*. Assume that at most one uncolored vertex is vulnerable. Bob's first move with a fresh name removes no reserved option. If the vulnerable vertex is still uncolored, Alice colors it immediately with a reserved option from a full proper completion of $P$. Such a completion exists because Alice is winning at $P$. Every other uncolored vertex remains able to use a reserved color in every subsequent proper extension. This suffices to finish the board.

Consequently, **every counterexample must reach a saturated Bob turn with at least two distinct vulnerable uncolored vertices**, along a legal path from the empty small-palette game on which Alice retains a winning strategy at every position. The formal certificate includes both vertices, a covering matching for each, and the winning path. The existence of such a position alone does not determine the winner in the larger game.

## Why deleting one vertex suffices

At a saturated winning Bob turn, each legal small-palette move extends to a full proper coloring, since Alice must win after every legal Bob move. All full completions agree on the names already on the board. Every color except possibly the name at $a$ has a representative among the colored vertices of the core $G-a$. Two completions have the same partition there by hypothesis. A core vertex that shares a class with a colored core representative therefore has a fixed name. A core vertex outside every represented class can take only the one remaining name. Thus all completions agree at every core vertex.

Choose one completion $f$, an uncolored vertex $v$, and a neighbor $w$. If $f(v)$ were legal at $w$, a full completion could give $w$ this name. When $v$ is in the core, this would violate the edge $vw$ because $v$ keeps $f(v)$ in every completion. When $v=a$, the neighbor $w$ lies in the core and keeps $f(w)\ne f(v)$. Already-colored neighbors also differ from $f(v)$ because $f$ is proper. No matching can block the option $f(v)$. Every uncolored vertex is therefore nonvulnerable in this case.

## Formal verification

`AnchoredPalette.lean` imports only Lean's `Std`. Vertices and colors have the literal types `Fin n` and `Fin k`. The game tests legality on every move, requires a move on every unfinished Bob turn, and requires a fully colored board at the end. A blocked uncolored vertex makes that endpoint impossible. The principal declarations are `matchingIffBlocking`, `counterexampleWitness`, and `monotoneOfUniqueCore` in namespace `AnchoredPalette`.

From the repository root, run its checker with the path to this file.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10206/artifacts/flash631-blocking-matchings/AnchoredPalette.lean
python -B submissions/solutions/MATH-10206/artifacts/flash631-blocking-matchings/check_family.py
```

The general monotonicity question remains open.

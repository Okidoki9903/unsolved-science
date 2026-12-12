# Palette monotonicity for uniquely colorable graphs

**Theorem.** Suppose Alice can win the ordinary vertex coloring game on a finite simple graph $G$ with $k$ colors. If all proper $k$-colorings induce the same partition of the fixed vertex set, she can win with every palette of size $q\ge k$.

In particular, a counterexample to Zhu's monotonicity question must admit two proper $k$-colorings that give different partitions of the vertices. Renamings of the same color classes count as one partition. The theorem allows disconnected graphs and covers every palette size. The general question for graphs admitting several partitions remains open. [Zhu's original paper](https://doi.org/10.1006/jctb.1998.1878) · [Hollom's discussion of the unrestricted and ordered games](https://doi.org/10.1016/j.dam.2024.01.007)

## Proof

Alice and Bob alternate assigning a legal color to one uncolored vertex. Alice starts and wins if all vertices receive colors. Consider a game on $q$ named colors in which the two players may use at most $k$ distinct names over the whole play. Alice can follow her strategy for the ordinary $k$-color game under this rule. Maintain an injection from the $k$ virtual names to the $q$ actual names. If Bob introduces a name outside its image, some virtual name is still unused. Swap the new actual name into that slot before simulating his move. Previously played moves keep their names, and adjacency depends only on equalities of colors. Alice plays the image of the move in her virtual strategy.

Now lift this strategy to play with all $q$ colors. Until a Bob turn at which $k$ different names have already appeared, every legal Bob move can be simulated by this rule. Alice's own simulated moves always remain legal. If the game ends during this stage, Alice wins.

Suppose such a Bob turn is reached, and let $S$ be the current partial coloring. The winning strategy with the color budget implies that $S$ extends to a full proper coloring $f$ using at most $k$ names. Every such extension uses the same $k$ names already present on the board. By the uniqueness hypothesis these extensions have the same partition, and each of its classes has a colored representative in $S$. Thus there is only one extension as a **named** coloring.

At this Bob turn, a legal move using one of the $k$ names must give the chosen vertex $v$ its color $f(v)$. Otherwise Bob could make the move in the budgeted game, leaving a board with no completion and contradicting Alice's winning strategy. In particular, each uncolored vertex already has a colored neighbor of each reserved color other than its prescribed color. Its own prescribed color remains available because $f$ extends $S$ properly.

This condition persists. The neighbors excluding a reserved color stay on the board throughout play. Any future legal use of a reserved color is therefore in its prescribed class. Colors outside the reserved palette have no effect on availability of prescribed colors. Since every prescribed class is independent, $f(v)$ stays legal at each still-uncolored $v$. Alice can finish the unrestricted game by using prescribed colors on her turns. This proves the theorem.

## An infinite family outside the marking-game bound

For $r\ge3$, start with the crown graph $K_{r,r}$ minus a perfect matching and add a vertex adjacent to all $2r$ crown vertices. The sides of the connected bipartite crown and the singleton apex are its unique three color classes. Alice wins with three colors. First she colors the apex. When Bob colors a crown vertex, she colors its unique nonneighbor on the other side with the remaining color. Every other vertex of either side now sees the first two prohibited colors, forcing the completion at all subsequent moves.

The theorem gives wins on this family with every palette of size $q\ge3$. Its minimum degree is $r$. Whichever vertex is marked last in the marking game has at least $r$ already marked neighbors, so the game coloring number is at least $r+1$. For $r\ge4$, the sufficient condition that Alice win the four-color marking game therefore cannot establish the three-to-four implication on these graphs. The gap grows with $r$. The earlier repository reduction uses the marking game, and a separate finite search covers all graphs through nine vertices. Borowiecki and Sidorowicz established the unrestricted two-color implication. [Earlier marking-game reduction](https://github.com/Okidoki9903/unsolved-science/pull/1296) · [Finite search](https://github.com/Okidoki9903/unsolved-science/pull/2684) · [Borowiecki and Sidorowicz](https://doi.org/10.1016/j.disc.2005.11.060)

## Verification

`UniquePalette.lean` proves the theorem for distinct, fixed palettes `Fin k` and `Fin q` and quantifies over every legal Bob move. The statement `uniquely_colorable_monotone` uses uniqueness of the vertex partition of ordinary `Fin k` colorings. Its proof implements the renaming of unused colors, the uniqueness of a named extension when the budget is saturated, and the preservation of prescribed colors after arbitrary new colors are admitted. It was checked with Lean 4.36.0 and Mathlib. The reported axioms are `propext`, `Classical.choice`, and `Quot.sound`.

Run `python3 check_small.py` with Python 3.10 or later for an independent finite sanity check. It constructs all unlabeled simple graphs of orders 1 through 6 by vertex augmentation, counts their chromatic partitions, and runs direct minimax with literal palette names. Among 208 graphs, 58 have a unique partition at the chromatic number, and Alice can win at that number on 24 of them. The check verifies all 15 larger-palette instances with $q\le\Delta(G)$ on these winning graphs. Larger palettes than $\Delta(G)$ win by the degree bound.

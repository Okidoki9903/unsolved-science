# Decomposing even positions with Bob to move

## Statement

Fix a nonempty finite palette. A position is a proper partial coloring of a finite simple graph together with the player to move. On a turn a player colors one uncolored vertex legally. Alice wins on completing the coloring. Bob wins when an uncolored vertex has no legal color, since future moves cannot restore a color at that vertex.

Partition the uncolored vertices into pieces with no edges between pieces. The induced connected components are one choice. A piece retains the edges inside it and the restrictions imposed by all already colored neighbors. These restrictions are fixed lists of initially available colors. For a piece \(P\), let \(P^+\) be its isolated local game with one extra uncolored isolated vertex if its number of uncolored vertices is odd, and with its original vertices alone if that number is even. The extra vertex has the full palette.

**Theorem.** Suppose the full position has an even number of uncolored vertices and Bob is next. Alice wins if and only if she wins each padded local game \(P^+\) with Bob next.

The theorem concerns game outcomes at a fixed palette. The proof works with any fixed initial lists on the actual vertices.

## Necessity

Fix a piece \(P\) and replace all \(t\) uncolored vertices outside it by \(t\) uncolored isolated vertices with the full palette. The game in \(P\) keeps exactly its original restrictions. Suppose Bob can win this projected game. He can play the same strategy in the original game as follows.

- An actual move in \(P\) is played identically in the projected game, with its named color.
- An Alice move outside \(P\) consumes one of the projected isolates. The color at an isolate can be chosen arbitrarily.
- If the projected strategy tells Bob to color an isolate, he makes an arbitrary legal move outside \(P\) in the actual game. If an outside vertex is already blocked, Bob has already won. Otherwise every uncolored outside vertex has at least one legal color.

At corresponding turns, the board in \(P\) agrees in both games, and the number of unused projected isolates equals the number of uncolored actual vertices outside \(P\). The latter guarantees an outside vertex whenever the strategy calls for one. A block in the projected game must be in \(P\), so it is also a block in the actual game. Thus a full Alice win implies an Alice win in the projection.

Adding **two** uncolored isolated vertices does not change either player's winning status, for either specified starter. The winner on the original board follows that strategy on original vertices. Whenever the opponent takes the first untouched vertex of the extra pair, the winner replies at the other one. These two moves leave the original board and its next player unchanged. If Alice wins by filling the original board before the pair is used, the extra vertices can be colored freely. Any original Bob win is permanent. Therefore the projected winner depends on \(t\) only modulo two. The full open count is even, so \(t\) has the same parity as the open count of \(P\). This reduces the projection to \(P^+\).

## Sufficiency

An even piece with an Alice-winning Bob-next strategy can be played by answering Bob in the same piece. At the start of every local round it has an even number of uncolored vertices and matches a winning local Bob-next position. If it is unfinished, at least two vertices remain before Bob enters it, and the winning strategy provides the ensuing Alice reply. Every complete round preserves the invariant. Any family of disjoint even pieces with this property can be played in this way.

Pair the pieces of odd open count, which occur in even number. Consider one pair \(P,Q\). In each local simulation keep its own virtual isolate and fix a winning Bob-next strategy. Initially both actual open counts are odd. Until a virtual isolate is used, each actual move by Bob is mirrored in his chosen piece, and Alice uses that simulation's legal reply whenever it is an actual vertex. Thus at the start of each round both simulations are winning Bob-next positions with both virtual isolates still available. Both actual open counts remain odd.

Suppose Bob plays in \(P\) and the simulated Alice reply first calls for the virtual isolate in \(P\). In the simulation of \(P\), take that reply. The actual remainder of \(P\) now has even open count and is Alice-winning with Bob next, with its virtual isolate gone.

In the simulation of \(Q\), Bob was still next before this round because no actual move of the round was made there. Have simulated Bob color the unused isolate of \(Q\). This legal Bob move must leave an Alice-winning position. Use the simulated winning reply on an actual vertex of \(Q\) as Alice's real move for the round. Such a vertex exists because the actual open count of \(Q\) was positive and odd. After this one actual Alice move, \(Q\) also has even open count and a winning local strategy with Bob next, with its isolate gone. If Bob had just filled \(P\), its virtual isolate necessarily supplies the simulated reply and the same transfer works with \(P\) complete.

From then on both pieces can be played as even pieces. Before the transfer, neither can disappear at a round boundary because its open count stays odd and positive. The description therefore supplies a legal real Alice reply in every unfinished round. An actual block would also be a block in one of the winning simulations at that point. The pair is even and Alice-winning with Bob next. Treating each such pair as an even unit and combining it with the original even pieces proves sufficiency.

## Consequences for a counterexample search

For an even-order uncolored graph with Bob starting, any palette reversal already occurs on one connected component padded by at most one isolate. In particular, a smallest even-order Bob-start reversal is connected or consists of one odd connected component and a single isolate. For components through order eight, every padded Bob-start game is an even graph through order eight. Coloring one additional isolated vertex turns it into a designated-opening position through order nine, where the exact three-to-four-color sweep excludes reversal. This rules out the entire disjoint-union route with those component sizes, independently of the sampled union trials. [Designated-opening sweep](https://github.com/Okidoki9903/unsolved-science/pull/3696) · [Rooted reduction, PR #3692](https://github.com/Okidoki9903/unsolved-science/pull/3692)

The separate exact order-ten Bob-start sweep, together with the designated-opening sweep for smaller orders, also excludes three-to-four reversals for even Bob-start unions whose largest component has order at most ten. An odd component of order at most ten needs at most one isolate and consequently pads to an even graph of order at most ten. Thus a counterexample along this route needs a connected component with at least eleven vertices. [Order-ten Bob-start audit](https://github.com/Okidoki9903/unsolved-science/pull/3696)

More generally, at any even board position with Bob next, a fixed partial coloring can separate the uncolored graph into several pieces. A reversal then requires a padded local reversal in at least one such piece, with the boundary colors represented by its lists. This focuses the next search on connected graphs, or on the interactions that survive before a separator is colored.

**Odd graph with a prescribed opening.** Let Alice color the prescribed root \(v\) on an odd-order graph. The residual open count is even and Bob is next. If the two palettes reverse the winner, every padded component of \(G-v\) is Alice-winning at the smaller palette and at least one padded component \(P\) is Bob-winning at the larger one. Keep \(P\), the root, and all edges from the root to \(P\). If \(|P|\) is odd, add one isolate. For palettes of at least two colors, the pad may instead be a leaf adjacent only to the already colored root. It still has a legal color at every turn and affects no uncolored neighbor. The resulting graph has odd order and the same prescribed-opening reversal. Its order never increases, since an odd \(|P|\) leaves at least one open vertex outside \(P\) in the original position. When the original graph is connected, \(P\) meets the root's neighborhood and the leaf option keeps the reduced graph connected.

**Odd graph with Alice starting.** To test a particular first move at \(v\) in a connected component \(C\), use the residual piece \(C-v\) with the restrictions imposed by the color of \(v\). It can be treated as one piece even when it splits internally. The opening wins exactly when this piece and each other original component, taken separately with Bob next, all win after padding every odd open count by one isolate. In particular the parity of the chosen piece is \(|C|-1\), whereas the other parities are their full component orders. The empty-board Alice-first position wins exactly when some legal first move passes these tests.

## Independent finite checks

The direct named-color checker exhausts all proper partial assignments in the specified small atlas families. It solves the whole board directly and then separately solves the parity-padded projections. It agreed on 372,326 proper even Bob-next positions across pairs and triples, including 372,254 with precolors and 144,560 with two odd open pieces. Both game outcomes occur in the odd-odd controls. It also agreed on 4,320 comparisons for adding two isolates with either starter and on 1,445 connected-graph positions where already colored vertices separated the open pieces. The latter check builds fixed boundary lists explicitly. These are finite checks of the proof and its edge cases. [Check results](checks.json) · [Named-color checker](check.py)

From this directory, with Python and NetworkX 3.6.1 installed, run `python -B check.py`.

## Lean check

Run `lean -j 1 EvenDecomposition.lean` from this directory. The file imports only Lean's `Std` library. The standalone proof uses Lean 4.36.0. [Lean source](EvenDecomposition.lean)

`evenJoinIff` proves both implications for two ranked games, including the transfer of Alice's reply between two odd pieces. `piecesEvenIff` extends the result to any finite nonempty family. `graphPiecesEvenIff` proves the result for actual disjoint graph unions with fixed color lists. Its correspondence preserves the number of uncolored vertices and matches all legal moves in both directions. Legal moves preserve proper partial colorings. `fixedBoundaryEmbeds` checks the rule for removing already colored vertices and adding their restrictions to the lists. `blockedCannotWin` checks that a blocked vertex cannot become available again through moves elsewhere.

`singlePadWinIff` matches an uncolored vertex with no open neighbors and a nonempty list to one neutral move. `pendantColorAvailable` proves that at least two colors leave a choice on a leaf adjacent only to the fixed root. `oddOpeningLocalIff` states the post-opening test for a given decomposition. Selecting the reversing connected component and preserving connectedness under reconstruction are the graph consequences proved above. The Lean file presents the disjoint union using tagged vertices, so it does not require an algorithm to find connected components or enumerate graph orders.

## Related arguments and scope

Zhu's Lemma 1 uses disjoint copies, isolated vertices, and parity replies to compare the Alice-start and Bob-start game chromatic numbers of whole graph classes. Borowiecki, Sidorowicz and Tuza also use replies in the component Bob entered in their work on list coloring. The statement above is a fixed-palette equivalence for individual partial positions. The targeted literature check identified these related arguments. [Zhu, *Game coloring the Cartesian product of graphs*, Lemma 1](https://doi.org/10.1002/jgt.20338) · [Borowiecki, Sidorowicz and Tuza, *Game List Colouring of Graphs*](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r26)

From the repository root, run `python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10206/artifacts/flash631-rooted-reduction/components/EvenDecomposition.lean`. Running `python -B check.py` in this directory with NetworkX regenerates the named-color checks.

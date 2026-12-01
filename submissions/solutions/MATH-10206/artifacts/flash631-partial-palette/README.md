# Adding a color can change the winner after a legal prefix

In the ordinary vertex-coloring game, Alice and Bob alternate assigning a legal color to any uncolored vertex. Alice starts. She wins if everyone is colored, and Bob wins as soon as some uncolored vertex has no legal color.

Fix a literal partial coloring reached after a legal opening. The graph, assigned colors, and player to move are the same in both games. For every `k ≥ 3`, Alice can win from such a position with `k` colors while Bob wins with `k+1`. For `k = 1, 2`, a win for Alice from any partial position carries over to every larger palette. This gives a sharp threshold for monotonicity after a legal prefix. The empty-board question remains open. [Hollom, Question 1.1](https://arxiv.org/html/2308.03528v2)

The losing interval can be arbitrarily long on one graph with the same opening. For each positive integer `s`, a graph with `s²+7s+9` vertices gives Alice a win at three colors and Bob a win at every palette size from four through `3+s`. For example, the 39-vertex graph gives Bob wins at four, five and six colors after the same two moves. The argument also covers a three-move opening with Bob next. The construction and interval argument are written proofs. A separate checker exercises the strategies through `s=3`. [Construction, proof and finite checks](palette-window.md)

## A 10-vertex example

Use anchors `a,b,d` forming a triangle. The other seven vertices are an isolate `A`, a vertex `Z`, and a complete bipartite graph with sides `{B,U,V}` and `{W,Y}`. Join all five bipartite vertices to `d`. Join `Z` to `a,b,U,V,W,Y`.

Starting from the empty board, Alice, Bob, and Alice color anchors `a,b,d` with their namesake colors, in that order. This history is legal with either palette. Bob moves next. With the palette `{a,b,d}`, the bipartite vertices can use `a` and `b`, and `Z` can only use `d`. Add the color `x` for the four-color game.

### Three colors

If Bob plays `A`, Alice plays `Z=d`. If he plays `Z=d`, she plays `A`. These moves leave both old colors available in the bipartite graph. When Bob first enters that graph, Alice plays the other color on the opposite side. Each remaining bipartite vertex then has a forced color, and the two sides have different colors. Any remaining moves on `A` or `Z` are harmless.

### Four colors

Bob plays `Z=x`. The only bipartite vertex that still allows `x` is `B`. If Alice plays `A`, Bob takes `B=x`. If Alice takes `B=x`, Bob plays `A`. In either case, Alice must then enter the remaining complete bipartite graph with two vertices on each side and just the colors `a,b` available.

Whenever Alice first plays an old color in the bipartite graph, Bob can play the other old color at a different vertex on the same side. An untouched vertex on the opposite side other than `B` then has no legal color. This applies both immediately after `Z=x` and after `A` and `B` are played.

Independent minimax on named colors confirms both outcomes. It used 447 boards for three colors and 1,425 for four.

### Larger palettes

To treat `k ≥ 3`, add `k−3` mutually adjacent anchors, each adjacent to every vertex of the 10-vertex graph. Precolor them in distinct added old colors before playing the original three anchors. They forbid the added old colors at every uncolored vertex. When `k` is even, precolor one additional isolated vertex to keep Bob next. The same two strategies apply.

## A 19-vertex example with two colored vertices

Use one anchor triangle and two separate copies of the seven open vertices above. In each copy, add a vertex on the side `{B,U,V}`, adjacent to `W,Y,d,Z`. The two open sides now have four and two vertices. Keep the same anchor edges for the original vertices. There are no edges between open vertices in different copies. Starting from the empty board, Alice colors anchor `a` with `a` and Bob colors anchor `d` with `d`. This two-move prefix is legal with either palette. Alice is next.

With three colors, Alice completes the anchor triangle with `b=b`. Thereafter, she pairs each `A` with its own `Z`. When Bob enters a fresh bipartite graph, she responds with the other color on the opposite side. The four remaining bipartite vertices in that copy each have a forced color, so she groups those four into two pairs. A future Bob move in any pair gets a reply in that pair. These replies remain legal because the different copies interact only through the already colored anchors.

With four colors, at least one copy remains untouched after Alice's first move. Bob chooses any color `x` unused on the colored anchors and plays `Z=x` in that copy. Since anchor `d` is already colored, `B` can use any color except `d` and the other five bipartite vertices can use exactly the two colors outside `{d,x}`. If anchor `b` is still open, its only edge into the target copy goes to `Z`, which is already colored.

After `Z=x`, a move with either of the two colors outside `{d,x}` in that copy's bipartite graph admits the same blocking reply as in the 10-vertex example. Otherwise Alice can play `B=x` or move outside the target bipartite graph. There are nine open outside vertices at this point, since four of the 19 vertices have been colored and the target has six open vertices. If Alice plays `B=x`, Bob moves outside. If Alice moves outside, Bob plays `B=x`. Eight outside vertices now remain and it is Alice's turn. On each further outside move by Alice, Bob answers with another outside move. If no such move is possible, an outside vertex is already blocked and Bob has won. Every edge leaving the target bipartite graph goes to already colored `d` or `Z`, so the outside moves preserve its available colors. When the outside vertices run out, Alice must enter the target, where Bob can block a vertex on the opposite side.

For the 19-vertex graph, the verifier checks the lower reply pairs, all 52 possible Alice openings at four colors, and 1,144 local blocking replies. The parity argument handles the later outside moves. This check verifies the described strategies. The 10-vertex check computes both winners by full minimax.

The same construction works for each larger old palette. Join the entire graph to a precolored clique of `k−3` new vertices, one for each extra old name. If this changes the next player, add one precolored isolated vertex. The remaining legal moves in both games then coincide with those in the example.

## Why one or two colors cannot reverse

For one color, a smaller-palette Alice win implies that the entire graph can be colored with one color, so it has no edges. Every larger palette also gives Alice a win.

Suppose Alice has a winning strategy with two colors from a fixed partial board. Use that strategy in a shadow game whose colored vertices always have the same locations as in the real game. In each connected component separately, reserve two distinct real colors as names for the two shadow colors. At the beginning, use the original names for components that contain already colored vertices. In any untouched component, the first real Bob move can be assigned either shadow color, with the chosen real color becoming its reserved name. If Alice enters that component first, choose any two distinct real names. Names can differ between components since there are no edges between them.

At a Bob turn of the winning shadow game, consider a component with at least one painted vertex and at least one blank. Because the connected component admits a proper two-coloring, its colored vertex fixes which shadow color each bipartition side must take in every completion. Any legal shadow Bob move must extend to a full coloring, since otherwise Bob could refute the shadow strategy. It follows that on this Bob turn, every uncolored vertex in the component already has only its prescribed shadow color available. Otherwise Bob could play the wrong color on that vertex. In particular, each blank already has a colored neighbor of the opposite prescribed name.

Use this observation on the first Bob turn with any color in a component. Until this turn, moves in that component have been copied without changing their reserved names. Thus each blank already has a real neighbor using the opposite reserved name. That name stays forbidden forever. Any legal real Bob move uses either the prescribed reserved name or a color outside both reserved names. Copy the move by playing the prescribed color in the shadow game. Such real moves never forbid the prescribed reserved name at any neighbor, and Alice can still use the shadow strategy's prescribed color on each of her moves. The same argument applies on the first Bob turn if the initial position already has colored vertices, including after an initial Alice turn. The isolated-vertex case has no constraints on either board. This simulates the winning shadow strategy to completion for every palette of size at least two.

Borowiecki and Sidorowicz treated the two-color implication from the empty board. The proof here starts from any proper partial board and covers either player moving next. It uses a separate name assignment in each component. A related catalog contribution uses virtual color names on uniquely colorable graphs. [Borowiecki and Sidorowicz](https://doi.org/10.1016/j.disc.2005.11.060) · [Earlier palette-transfer proof](https://github.com/Okidoki9903/unsolved-science/pull/3612)

## Reproduce the checks

`PartialFloor.lean` proves the one- and two-color implications for arbitrary finite simple graphs. `ThreeToFour.lean` checks the shared prefix and computes both winners for the ten-vertex graph from the adjacency list and legal named moves. The general interval theorem is formalized in [Interval.lean](Interval.lean). Its theorem PaletteGap.ordinaryInterval checks both players' outcomes for every width, from the two legal named openings on the same graph. The file also verifies the vertex count. All three files import only Lean's standard library. From the repository root, run each file through the pinned kernel checker.

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10206/artifacts/flash631-partial-palette/PartialFloor.lean
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10206/artifacts/flash631-partial-palette/ThreeToFour.lean
python tools/lean_check.py --require-compile --require-kernel-recheck submissions/solutions/MATH-10206/artifacts/flash631-partial-palette/Interval.lean
```

Run the following from the package directory with standard Python 3. The verifier reconstructs both edge sets and checks the literal precoloring histories from empty boards. It uses only the standard library.

```text
python -B verify.py
```

Expected output

```text
10 vertices, Bob next: Alice wins at 3 (447 boards), Bob wins at 4 (1425 boards)
19 vertices, Alice next: checked the lower pairs, 52 openings, and 1144 upper blocking replies
```

Hollom gives a palette reversal in the ordered game. Charpentier, Hocquard, Sopena and Zhu give reversals for the connected game. Both variants constrain vertex choice. Game list coloring studies the effect of vertex-specific colors. Here the available lists result from actual prior legal moves, and the only palette change is one new color initially legal at every open vertex. [Hollom, Section 3](https://arxiv.org/html/2308.03528v2#S3) · [Connected coloring game](https://arxiv.org/abs/1907.12276) · [Game list coloring](https://doi.org/10.37236/944)

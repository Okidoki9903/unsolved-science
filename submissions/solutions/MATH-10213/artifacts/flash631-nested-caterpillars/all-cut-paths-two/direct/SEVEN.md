# Completing the seven isolated-center orders

Every cut-path triangular cactus has an almost-graceful Skolem labeling at each of the seven remaining orders below. The certificate covers the isolated middles. The [all-orders repeated-middle construction](REPEATED.md) covers the other words. Together with the [preceding results](../README.md), this proves the claim for every order of the form `4m+2`.

| m | Triangles | Verified fronts | Literal grafts |
|---:|---:|---:|---:|
| 13 | 54 | 18 | 79 |
| 14 | 58 | 27 | 117 |
| 15 | 62 | 6 | 21 |
| 16 | 66 | 32 | 156 |
| 17 | 70 | 29 | 126 |
| 19 | 78 | 42 | 176 |
| 20 | 82 | 43 | 201 |

Normalize the old word so its three middle letters are LRL. Write `c=2m` and let `Y(i)` count old R letters before index `i`. The [original isolated-center argument](ISOLATED.md) gives necessary early and late collisions in the O’Keefe and exchanged Hilton layouts. For each order the checker runs the [exact localization test](supplement.py) with that order and retains these collisions on both readings of one word.

Also test the [unexchanged Hilton layout](../HALF-ADVANCED.md#original-hilton) on each reading, with both placements of the gap-one unit. In that layout physical L means old L. Write `u` for the left endpoint before the large right move, `U` for the final left endpoint and `J=u+8m+5` for the first late right endpoint. Use A-low `2m+3` when it exceeds `U`. Use A-high `10m+4` when it exceeds `J`, inside the gap of the large right move. Test either opening that meets its inequality. An early row takes its low above `U` if it differs from the chosen A. Otherwise it takes its high above `J` if that also differs from A. The early lows strictly decrease below F-low, the late highs strictly increase above F-low and below the final right rail, and all early highs are below the last early right endpoint. The unit and hook use their skipped positions. These are the original Hilton comparisons with either admissible opening choice.

## One late triangle at a right joint

The certificate selects a reading, a position `1 ≤ p ≤ 2m−2`, two identical consecutive old letters at `p`, and a physical reading in which that letter is L. Delete one copy. The O’Keefe macro at shortened index `c+1` must move right. Its incoming move at `c` determines E-low or E-high. The right endpoint held by the surviving L move is the original joint `H`. The positions may range beyond the two earlier windows.

Let `X(i)` count physical L moves in the shortened word, `f=X(1)`, and `b=X(m−t+1)−X(m−t)` for unit choice `t`. Then `u=X(c+1)+f+b`, `J=u+8m+3`, and E is `u+2m` for an incoming L or `J+1` for an incoming R. For an ordinary early row `i ≠ m` put `e=[i>m]` and `h=X(i)+f+eb`. Its two candidates are `h+4m+1−2i` and `h+8m+5+i−e`. A *front* records the selected position, physical reading and unit. The front predicate requires the repeated physical L move, the right macro, and that each early low coinciding with E-low has an upper alternative above `J`. This last condition only selects branches. The donor test independently checks the labels actually used.

Omit late row `1 ≤ z ≤ 2m−2` and replace the deleted letter by its donor triangle at `H`. Put `W=8m+3−z` and `g=4m−2z`. Its new labels are `H−W` and either `H−g` or `H−(W−g)`. All three differences of the row are preserved. The omitted row repeats the left increment on the incoming move, so the final left endpoint is

    U = u + X(4m) − X(c+2) + X(c+2+z) − X(c+1+z).

The final right endpoint is `R=U+6m+4`. For the graft joint use `e=[p>m−t]` and `H=X(p)+f+eb+12m+6−p−e`. These formulas also apply when the retained move is at the gap-one unit.

Keep every retained late private at its high. These highs increase strictly from the band starting at `u+4m+3` and are below the final right rail. Require each new donor mark to exceed `U`, lie below `u+10m+4`, and avoid A, E and F. It must either be below both `u+4m+3` and `R`, or above `J`. Thus it clears all fixed rails and every late private. Take an early low if it exceeds `U` and avoids E and both donor marks. Otherwise its high must exceed `J` and avoid E and both donor marks. The early lows strictly decrease, each is at most `4m+1`, and the early highs strictly increase below the early right rails. The checks `2 ≤ u < 2m+2` and `U < 4m+2` give the standard fixed A, F and E separations. Inserting the triangle at the held joint restores the original equal run. A reflection after an initial physical L move puts the missing vertex label at `3n`.

## Exact checks

The entries in [the certificate](seven.json) give the deletion position, reading and unit placement, followed by the donor choices and their sample words. A reading value of 0 makes physical L equal to old R, and a value of 1 makes physical L equal to old L. Bit `i` of each hexadecimal sample equals 1 for an old R at position `i`.

For each supplied front the integer solver asks for an old word that passes its front test and fails every listed donor. A second query asks for an old word that evades every verified front in each reading. The checker requires UNSAT in all of these queries. An unknown answer or timeout fails verification. For every donor entry it also reconstructs and scores a complete graph from its sample word, checking the vertex labels, hook, every edge difference, every triangle’s short gap and the complete cut-vertex run signature. Four further raw graphs per order check both original Hilton opening labels with both unit placements. In each order the scorer must reject a duplicated donor vertex, an occupied hook and an incorrect cut-vertex signature.

Run `python -I -B -O seven.py` from this directory. Supply one or more values of `m` to replay individual orders. The checker reads the certificate and source tables and writes no files.

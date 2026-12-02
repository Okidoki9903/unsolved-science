# Two decorated tips from every supplied Skolem table

Fix a hub vertex at zero. A hub vane is one of the triangles containing zero. Let `n` be the total number of triangles and let `K` be the number away from zero. Each prescribed hub vane can carry an arbitrary rooted triangle cactus on its first tip. The second tip has either of the following permissions.

1. **A fan of leaves.** Any number of leaf triangles is permitted at each second tip. Every supplied table works for `n ≥ 24000(K+1)`.
2. **A branching tree of arbitrary depth.** Choose any finite rooted tree at the second tip. Replace each edge from a parent to a child by two triangles. They share one new vertex. The first also contains the parent and a private tip, and the second contains the child and a private tip. At each original tree vertex add any chosen number of leaf triangles. There is no limit on its number of children. For each fixed `K`, every supplied table works for all `n ≥ N(K)`. The proof does not give a practical numerical threshold in this case.

The choice of the two pieces on each vane is prescribed before labeling. At ordinary orders the labeling is graceful. At hooked orders it omits vertex label `3n` and gives the differences `1,...,3n−1,3n+1`. Each input row keeps all three of its differences. The bare windmill works with every table when `K=0`.

## The first tip and the explicit fan bound

For a supplied row `(p,q)` write `g=q−p`. Start from the vane `(0,n+p,n+q)`. Use the existing [rooted-forest core](ROOTED-FOREST.md). Its marks are lows in `[1,n]` and highs of the form `n+p`. Its candidates are triples with one high and two lows, each labeled by its donor row. Its minimum degree `d` is at least `n/576−19/12`. There are at least `d` distinct left highs because any one low has that many distinct high neighbors. At any fixed parent a donor occurs at most twice, and two distinct marks occur together at most once.

Call an anchor good if at least `t=4K` pairs satisfy `q<s≤p+n`. There are at most `7t−1` bad **right** endpoints. Before rank `n+2` a bad right endpoint must be one of the first `t` right endpoints, since each earlier right endpoint already completes a donor. The later range contains at most `6t−1` bad positions of either kind by the [two-window bound](EVERY-TABLE.md). Thus at least `d−7t+1` core highs have a good right partner. The stated order bound supplies at least `K` such vanes.

Fix all decorated vanes, then place the right-tip leaves first. With `i<K` placements, at most `K+i` protected rows and `2i` used lows exclude candidates at the specified high. One low determines a donor endpoint and excludes at most one donor there. A fresh pair supplies the two new lows `s−q,s−p`. This leaves a legal choice since `K+3i<4K`.

Now grow the left pieces in parent-first order. At an introduced high `n+p` free its owner row by replacing its original vane with `(0,g,n+q)`, as in the core proof. Already used right-root marks cannot be new marks of a core triangle. At stage `j<K`, counting all off-hub triangles so far, protected rows number at most `r+2j`, where `r≤K` counts the decorated hub vanes. The occupied marks relevant to a new core candidate number at most `r+3j`, and at most `2j` are lows. In fact each high-parent core step adds two lows and each low-parent core step adds a low and an owner gap. The right leaves add two lows apiece. The four exclusions in the core proof therefore cost at most `2(r+2j)+(r+3j)+(r+2j)+2j=4r+11j<16K`. The minimum degree exceeds this. These checks prevent every extra incidence.

## A progression of possible right roots

Choose `w=⌊n/4096⌋` and take `n` large. Among the at least `d` rows whose left marks are in the core, discard the at most `w` gaps larger than `n−w`. At least `n/800` rows remain for all sufficiently large `n`. Divide `[1,2n+1]` into consecutive bins of length `w`, apart from the last shorter bin. There are at most 9000 bins for all sufficiently large `n`. One bin contains at least `n/7200000` of the remaining right endpoints. This gives a positive density independent of the table. Every two selected endpoints in that bin differ by at most `w`, so every displacement in the construction stays within the available gap clearance.

For any fixed `L` this set contains an `L`-term arithmetic progression on which the integer color `F(q)=q−2p_q` is either constant or takes distinct values at all terms. Here `p_q` is the left partner of `q`. To see this, first use Szemerédi’s theorem to find a sufficiently long progression of length `M` entirely in the set. On its index interval, if some color has density at least `ε=1/(100L³)`, another application of the theorem gives a monochromatic `L`-term progression for sufficiently large `M`. Otherwise the number of ordered equal-color pairs is at most `εM²`. Giving their two indices in a proposed length-`L` progression determines its start and step, so repeated colors spoil at most `L² εM²` progressions. At least `M²/(8L)` increasing progressions exist for `M≥8L`, by using starts up to half the interval and differences up to `⌊M/(2L)⌋`. A progression with distinct colors remains. [Szemerédi, 1975](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27132.pdf)

## Growing a branching second piece

Put `J=12(K+1)` and `L=(K+4)J+K+1`. Use the preceding progression of right slots with common difference `D>0`. Assign the `r≤K` decorated hub vanes distinct right slots from the last `r` terms. Protect these rows for their two original roots. Grow all right pieces first. A tree vertex currently at `n+s` may start any number of child edges. For each try `δ=jD` with `1≤j≤J` and let `h=s−δ`. The row `A=(p_A,h)` supplies the first triangle
```text
(n+s, δ, δ+g_A).
```
It thereby releases its own original high `n+h`, which will become the child vertex. Every child lowers the progression index by at most `J`. Depth is at most `K`, so even the index three steps of size `J` below the current one stays in range and clears the first `J` terms reserved for leaves.

* For distinct colors use row `B=(p_B,s−2δ)` and the second triangle `(δ,δ+g_B,n+h)`. The two triangles share `δ`. The three lows are pairwise distinct since `g_A` and `g_B` are different positive gaps. At fixed `s`, each of the three low coordinates is an injective function of `j`. The second is `s−p_A`, and twice the third is `s+F(s−2δ)`.
* For a constant color use `B=(p_B,s−3δ)`. The color equality gives `p_B=p_A−δ` and `g_B=g_A−δ>0`. Use the second triangle `(δ+g_A,2δ,n+h)`, sharing `δ+g_A` with the first. Its two long differences are `n+p_B` and `n+s−3δ`. Its short difference is `g_A−δ=g_B`. The lows `δ,2δ,s−p_A` are pairwise distinct, and each is injective in `j`. Using the distinct-color formula in this case would give the same third low for all siblings.

All displayed lows lie in `[1,n]` because the progression span is at most `w` and both gaps are at most `n−w`. At most `2K` occupied lows exclude at most `6K` choices of `j`. Up to `r+K≤2K` protected rows exclude at most `4K` more choices, since each of A and B varies injectively. Thus `J>10K` suffices. A and B are distinct. The only newly introduced right high belongs to A, which was unused and now leaves the hub. This also prevents collisions with prior right highs. Protect A and B after each step. The root row of an internal child high need never supply another triangle, so the same high can start several branches. Leaf fans use donors among the first `J` terms. Each protected row or previously occupied low eliminates at most one donor at the current high.

Each two-row step uses three fresh lows and one new right high for two off-hub triangles. All right highs can be omitted from the occupied-mark count when the left core pieces are subsequently embedded. The bounds from the explicit fan argument therefore still apply: there are at most two already occupied lows per previously placed triangle and at most one protected donor per right-side triangle. The same core embedding completes the graph.

This construction leaves a structural restriction on the second piece. At its intermediate joint only the two edge triangles meet, and each edge triangle has a private tip. In particular it does not prove that both new tips of every right-side triangle can independently continue. Prior primary sources treat windmills with three pendant triangles and various variable windmills. No priority claim is made here. [Alkasasbeh, Dyer and Shalaby](https://arxiv.org/abs/2006.16396) · [Alkasasbeh, Dyer and Howell](https://arxiv.org/abs/2112.04265)

## Literal checks

Run `python -I -B split_audit.py` in this directory. The four ordinary and hooked examples have seven off-hub triangles on one tip and eleven on the other. A separate order-14 case tests the constant-color choice at two siblings. Each graph is checked against its named tip shapes and complete edge differences. [Replay](split_audit.py) · [Recorded graphs](split-replay.json)

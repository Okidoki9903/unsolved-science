# When a prescribed first move suffices for a palette reversal

On finite graphs of odd order, an empty-board palette reversal exists if and only if a reversal exists after a single prescribed first move. The forward implication records Alice's winning first move. The reverse implication constructs a graph on $3N-2$ vertices from a rooted graph on $N$ vertices. Its proof is formalized in [Bouquet.lean](Bouquet.lean). The existence of a graph satisfying either condition remains open.

Alice and Bob alternately give one blank vertex any name absent from its neighbors. Alice moves first and aims to color the entire graph. A *reversal at $k,q$* means that Alice wins with $k$ colors and Bob wins with $q>k$. For a prescribed move, both games start with the same vertex colored with the same name, and Bob moves next. The usual monotonicity question takes $q=k+1$. Hollom records Zhu's question for this game and gives counterexamples for a variant with prescribed vertex order. [Hollom, A note on monotonicity in Maker-Breaker graph colouring games](https://arxiv.org/abs/2308.03528)

## Three copies sharing one vertex

Let $G$ have odd order $N$, with a first move at vertex $r$ that gives a reversal at $k,q$. Make three copies of $G$ and identify their vertices $r$. Only the root is shared.

With $k$ colors Alice plays her designated first move at the root. Each copy then has an even number of blank vertices. Whenever Bob plays in a copy, Alice answers in it using her rooted strategy. She has a reply because Bob entered a copy with at least two blanks. Other copies have no edges to either played vertex. These paired moves finish the graph.

With $q$ colors Bob can win in a fresh copy whose only colored vertex is the root, irrespective of its color, by permuting the names in his given strategy. If Alice opens at the root, Bob starts in any copy. If she opens elsewhere, he colors the root. At most one name is forbidden there and $q\ge2$. After her next move, one of the three copies still has only its root colored. Bob starts in it.

In either case the two other copies have an even total number of blanks outside the selected copy, either $2(N-1)$ or $2(N-1)-2$. Whenever Alice plays outside, Bob can play outside and restore evenness. A blank outside vertex that already lacks a legal color settles the game for Bob. Whenever Alice plays inside, Bob follows his rooted strategy. The finite outside cannot occupy every turn, so Alice cannot finish the graph. This proves the construction. Conversely, an empty-board reversal on an odd-order graph gives a prescribed reversal by fixing the first move of Alice's smaller-palette winning strategy. Bob's larger-palette strategy defeats every opening on that graph.

Odd order matters to the smaller-palette argument. For instance, after coloring an isolated root, Bob moves first in a remaining $K_{2,3}$. With two colors Alice replies on the opposite side using the other name and wins. Add a single blank isolated vertex and Bob can spend it first. Alice must open $K_{2,3}$, and Bob uses the second name on a second vertex of her side, blocking the opposite side.

## Reducing the number of connected pieces

After a first move on an odd graph, Bob is next and an even number of vertices remain. In any such position, Alice wins exactly when she can win in each independent piece, with one extra isolated vertex in each piece of odd size. This lets a rooted-counterexample search retain a single connected component after deleting the root. An odd-sized component needs one neutral move, which can be supplied by a leaf attached only to the colored root. The links below give the component proof, its game rules in Lean and a check on 372,326 partial positions. [Component theorem and checks](components/README.md)

## A necessary neighborhood when the smaller palette has three colors

Suppose Alice can win with three colors after giving $r$ the name $d$. Write $N(r)$ for its neighbors and $a,b$ for the other names. In any full completion, an edge-containing component of the graph on $N(r)$ can only use $a,b$. It is connected and bipartite, so assigning one vertex fixes the two sides.

**Each such component is a complete bipartite graph with a matching removed, possibly an empty matching.** Choose a vertex $v$ on a side $X$ of size at least three. Bob may start with $v=a$, forcing $X$ to use $a$ and the opposite side $Y$ to use $b$. After one Alice reply some vertex of $X$ besides $v$ is still blank. It must see $b$, since otherwise Bob can legally give it $b$ and make full completion impossible. Thus Alice has played $b$. All still-blank vertices of $Y$ must see $a$ for the same reason. Only $v$ has that name. Hence $v$ misses at most one vertex $w$ in $Y$. If it misses $w$, Alice must have just played $w=b$, and this sole $b$ must be adjacent to every vertex of $X$ other than $v$. Each missing edge from $X$ therefore shares neither endpoint with another missing edge. This covers both sides whenever at least one has size three or more. For sides of sizes at most two the conclusion follows directly from connectedness.

This local test and the external-neighbor tests in [the enumeration notes](enumeration.md) exclude a three-to-four reversal on 11 or 13 vertices whenever the prescribed root has at most two nonneighbors. A *rooted representative* is counted once up to graph isomorphism carrying its specified first vertex to the other specified vertex. Distinct choices in one unrooted graph can therefore contribute multiple representatives. The counts are not multiplied by the number of equivalent vertices or by the number of names for the first move.

| Graph order | Rooted representatives passing the structural tests | Bob wins at three | Alice wins at three and four | Unresolved |
|---:|---:|---:|---:|---:|
| 11 | 16,698 | 12,272 | 4,426 | 0 |
| 13 | 80,805 | 64,917 | 15,888 | 0 |

## Verification and related results

The formal theorem is `Bouquet.designatedToEmpty`. Its graph representation separates the root from $n=N-1$ other vertices. The hypothesis `n % 2 = 0` is exactly the odd-order assumption. The statement refers to legal moves on the three-copy graph, with its shared root initially blank. The short converse, the neighborhood proof, and the enumeration are supplied separately as written or computational arguments.

The repository checker compiled the file with Lean 4.36.0 and independently replayed the proof in the kernel. Its audit of 194 declarations found only `propext`, `Classical.choice`, and `Quot.sound`. The run used the local checker without its optional sandbox. To repeat the kernel check from a catalog checkout, substitute the path to this package in the command below. [Enumeration commands and expected digests](enumeration.md)

```sh
python tools/lean_check.py --require-compile --require-kernel-recheck --json path/to/Bouquet.lean
```

Earlier catalog contributions formalized the ordinary game and its relation to the marking game, searched all empty boards through nine vertices, and established transfer for uniquely colorable graphs. A separate submission gives partial positions after two or more prescribed moves with palette reversals. Those examples explain why reducing the number of prescribed moves to one matters. [Formal game and marking comparison, #1296](https://github.com/Okidoki9903/unsolved-science/pull/1296) · [Empty boards through nine vertices, #2684](https://github.com/Okidoki9903/unsolved-science/pull/2684) · [Uniquely colorable graphs, #3612](https://github.com/Okidoki9903/unsolved-science/pull/3612) · [Partial-position thresholds, #3685](https://github.com/Okidoki9903/unsolved-science/pull/3685)

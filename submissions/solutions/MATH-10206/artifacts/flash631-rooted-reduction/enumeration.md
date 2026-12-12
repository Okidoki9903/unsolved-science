# Finite checks for roots with at most two nonneighbors

A candidate is a finite simple graph with a specified root $r$. The search permits disconnected graphs. Let $N=N(r)$ and call the vertices other than $r$ outside $N$ *exterior*. The tested orders are 11 and 13, and the search covers every root having zero, one, or two exterior vertices.

## Restrictions on the exterior vertices

In a winning three-color position after $r=d$, every legal Bob move must allow a full proper completion. The same applies again after Alice's winning reply. In each edge-containing component of $N$ a completion colors the two sides uniformly with $a,b$.

* An exterior vertex $z$ can see at most one side of each component. Otherwise Bob's legal move $z=a$ precludes both orientations.
* Suppose $z$ touches side $X$ of a component, whose opposite side $Y$ has at least two vertices. Bob starts $z=a$, forcing $X$ to use $b$ and $Y$ to use $a$. At least one $Y$ vertex remains blank after Alice replies, so it must already see $b$, or Bob can give it the wrong name. Thus Alice played $b$. Every blank $X$ vertex must see the only $a$, at $z$. If $z$ misses any $x\in X$, that vertex must be Alice's move. It is the unique omission, and every $Y$ must see it.
* Suppose $z$ touches at least two edge-containing components, on sides $X_i$, with opposite sides $Y_i$. After $z=a$, at least one vertex in the union of the $Y_i$ remains blank even after Alice's reply. Again she must play $b$. Her vertex must see *every* $Y_i$ vertex. It cannot belong to $N$, since no vertex of $N$ touches two of its components. Thus it is another exterior vertex. All $X_i$ vertices are still blank and must see $z$. The other exterior vertex cannot see any $X_i$ by the first restriction. When only two exterior vertices exist these facts specify its entire neighborhood within all components touched by $z$. Applying the same argument with the two exterior vertices interchanged enforces the reverse condition as well.

## Complete generation

Every component on $N$ is either an isolate or a $K_{p,q}$ with $k$ disjoint edges removed, by the [neighborhood proof](README.md). For each component order the generator tries all $1\le p\le q$ and $0\le k\le p$ that leave a connected graph. For $p=1$, any removal disconnects the graph. For $p=q=k=2$ the result is two disjoint edges. All other cases with $p,q\ge2$ remain connected. Indeed, if $q\ge3$ every two vertices on the $p$ side share a neighbor, and every $q$-side vertex still has a neighbor. The remaining cases have four vertices.

The generator labels the exterior vertices temporarily. In each component it tries every possible subset of either side for each exterior vertex, subject to the restrictions proved above. An isolate permits any exterior neighborhood. The search then takes every multiset of such components whose sizes sum to $|N|$. With two exterior vertices it also tries both possibilities for their mutual edge.

An isomorphism of an edge-containing component preserves or exchanges its two sides. Up to a choice of orientation, its other allowed permutations permute missing-edge endpoint pairs together and permute the unmatched vertices on each side independently. The code keeps the sorted lists of exterior-neighbor labels within these groups. For equal side sizes it minimizes over the two orientations. Sorting the final component descriptions and allowing the simultaneous exchange of the two exterior labels leaves exactly one representative per rooted isomorphism class. Graphs discarded before minimax have a smaller-palette Bob win by the proved restrictions.

| Graph order | Zero exterior vertices | One exterior vertex | Two exterior vertices |
|---:|---:|---:|---:|
| 11 | 227 | 1,413 | 15,058 |
| 13 | 652 | 5,067 | 75,086 |

## Game decisions

The root receives color zero. The compiled solver computes the exact finite minimax recurrence. It remembers results up to permutation of color names and explores one representative of globally unused names. A blank vertex seeing all names certifies a loss. If every blank vertex has fewer blank neighbors than remaining legal names, all vertices will stay playable regardless of future moves. On Bob's turn an immediate block also certifies a loss. Remaining cases use every relevant legal move, with no search budget. The four sorted sets of colored vertices occupy at most 52 bits at the tested orders. Their union determines the occupied vertices and the player to move. Only smaller-palette Alice wins need a larger-palette decision.

For orders one through seven, the additional check reads every graph and every qualifying vertex from the NetworkX graph atlas. It computes the component descriptions from actual adjacency and compares the full set against the generator's output. A separate minimax with literal color names tests every excluded atlas root at three, then compares all relevant decisions on the surviving graphs with the compiled solver row by row. [NetworkX graph atlas](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html)

## Running the checks

Run these commands from this package with Python 3.10 or newer and PowerShell 7 on the path as `pwsh`. The atlas option additionally requires NetworkX. The Python program streams adjacency rows to the compiled .NET solver, generating the inputs as it runs. No graph catalog download or intermediate data file is needed. The output includes SHA-256 of the ordered adjacency-mask rows and their decisions. Timing varies by machine.

```sh
python -B dense_roots.py 11 --solve --atlas
python -B dense_roots.py 13 --solve
```

| Order | Outcome digest |
|---:|---|
| 11 | `1b3cd16c142a1c3e0a1c9e44e9a878c06fd2c117b7490768aaa91c2c32c0c70b` |
| 13 | `4b308b42f821ec56a4158f410083eca5fc6a0a8e7cf70d1f420ef9ef37e9be81` |

The complete summaries are [dense11.json](dense11.json) and [dense13.json](dense13.json). These two finite results leave lower-degree roots and other graph orders outside their scope.

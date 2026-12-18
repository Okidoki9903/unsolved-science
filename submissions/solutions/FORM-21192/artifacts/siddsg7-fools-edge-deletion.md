# Connected graphs whose fool’s solitaire number drops after one edge deletion

Beeler and Rodriguez ask whether the number of graphs with a decreasing edge deletion is eventually zero, how large a single decrease can be, and what fraction of graphs have a decreasing deletion. The construction below gives a decrease at every order from four onward and at least `2^(n²/4 − O(n log n))` affected isomorphism classes at order `n`. An exhaustive search shows that the maximum decrease through order nine is one. The construction uses the graph peg-solitaire rules in the source. [Beeler and Rodriguez, §5](https://doi.org/10.2140/involve.2012.5.473), [Beeler’s slides, p. 22](https://faculty.etsu.edu/beelerr/cumberlandtalk.pdf#page=22).

## Conventions and a general construction

All graphs are finite, simple and connected, including after the tested deletion. Start with one hole and pegs on every other vertex. A jump along `x–y–z` requires pegs at `x,y` and a hole at `z`. It removes the two pegs and fills the hole. The edge `xz` can be present. A terminal state has no legal jump and `F(G)` is the largest terminal peg count over all initial hole choices and legal sequences.

In a connected graph a proper occupied set is terminal exactly when it is independent. In fact, any occupied component with an edge has a vertex adjacent to a hole and that vertex has an occupied neighbor in its component. Reversing a jump and taking the complement of both positions gives a legal jump in the same direction along the same ordered triple. Consequently, an independent set `T` can be reached from a single-hole start exactly when its complement can be reduced to a single peg. This is the duality used by Beeler and Rodriguez. [Proposition 1.1 in Loeb and Wise’s presentation](https://arxiv.org/pdf/1402.7105#page=2).

Let `H` be connected and bipartite with parts `A,B`, where `|A|=a` and `|B|≥2`. Suppose two vertices of `A`, called `r,s`, are adjacent to every vertex of `B`. Suppose every maximum independent set of `H` is an entire part. In the application below the maximum independent set is unique and equal to `A`. For the complete bipartite application either part may be maximum when the sizes are equal. Take `a≥|B|` and choose distinct `u,v` in `B`. Let `G` add the single edge `uv` to `H`.

- In `H`, the complement of each maximum independent set is independent and has at least two vertices. No such complement reduces to a singleton, so `F(H)≤a−1`. To reach `a−1`, start the complement with all of `B` and a single peg on `r`. Jump alternately from `r` to `s` and from `s` to `r` over the remaining `B` pegs until one peg remains. The corresponding terminal set is `A` minus `r`.
- In `G`, `A` stays independent and `α(G)=a`. Start its complement with all of `B` occupied and jump `u–v–r`, using the added edge. Alternate again between `r` and `s` over the remaining `B` pegs, reducing the complement to one peg. Thus `F(G)=a`.

In particular, take `H=K_(n−2,2)` for each `n≥4`. The order-by-order existence statement is also a consequence of the published complete bipartite and join formulas. The direct proof applies to a much larger family. [Complete bipartite and join formulas](https://arxiv.org/pdf/1402.7105#page=3).

## Counting affected graphs

On a fixed labelled vertex set of size `n≥6`, set `b=floor((n−2)/2)` and `a=n−b`. Fix parts of sizes `a,b`. Make `r,s` adjacent to all of `B`. Prescribe edges matching each `B` vertex to a distinct vertex in `A−{r,s}`, which is possible since `a−2≥b`. For each of the remaining vertices of `A`, prescribe one edge to a fixed vertex of `B`. This ensures connectivity. All other cross edges are free, giving `2^((a−2)(b−1))` distinct labelled graphs `H`.

For any nonempty subset `S` of `B`, its neighbors in `A` include `r,s` and at least `|S|` matched vertices. An independent set containing exactly `S` in `B` therefore has size at most `a−2`. Hence `A` is the unique maximum independent set. Add the same edge inside `B` to every labelled graph. The resulting graphs `G` remain distinct and still have `A` as their unique maximum independent set. Any isomorphism between two labelled graphs in the family must preserve the parts, so there are at most `a!b!` labelled graphs in each isomorphism class. If `E(n)` counts connected isomorphism classes with a decreasing edge deletion that preserves connectivity, then

```text
E(n) ≥ 2^((a−2)(b−1)) / (a! b!)
log2 E(n) ≥ n²/4 − O(n log n).
```

This count establishes abundance in absolute terms. The limiting fraction and the unrestricted maximum decrease remain open in this contribution.

## Exhaustive finite check

McKay’s graph6 files supply one representative per isomorphism class. The C++ search starts a breadth-first traversal from every single-hole state. Each edge of that state graph removes one peg, so the first terminal state has maximum size. For each graph the program checks every deletion that preserves connectivity. Deletion counts count individual edges in the representative, which can include multiple edges in the same automorphism orbit. [McKay’s graph files](https://users.cecs.anu.edu.au/~bdm/data/graphs.html).

| Order | Connected graphs | Connected deletions | Affected graphs | Decreasing deletions | Largest drop |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 2 | 1 | 0 | 0 | 0 | 0 |
| 3 | 2 | 3 | 0 | 0 | 0 |
| 4 | 6 | 18 | 1 | 1 | 1 |
| 5 | 21 | 108 | 3 | 3 | 1 |
| 6 | 112 | 847 | 11 | 11 | 1 |
| 7 | 853 | 8,933 | 50 | 50 | 1 |
| 8 | 11,117 | 154,532 | 336 | 363 | 1 |
| 9 | 261,080 | 4,671,639 | 2,240 | 2,790 | 1 |

The scan covers 273,192 connected graphs and 4,836,080 connectivity-preserving deletions. It finds 15 affected classes through order six, compared with the three reported in the source paper. A direct four-vertex check is the diamond with nonadjacent tips 0 and 1. Start with a hole at 0 and jump `3–2–0` to leave tips 0 and 1. Deleting edge `2–3` gives a four-cycle, whose two maximum independent sets have independent complements and whose number is one. [Small-order comparison in §5](https://doi.org/10.2140/involve.2012.5.473).

An independent Python check generates explicit jump triples and searches backward from candidate independent terminal sets by complement duality. It reproduces all 3,218 listed decreasing deletions. It also verifies every deletion through order six, fixed-seed samples at orders seven through nine, and all 332 labelled instances of the counted construction at orders six through nine.

## Replay

Save the graph6 files for orders 2–9 from McKay’s page as `graph2.g6` through `graph9.g6`. Decompress order 9 first if downloaded as gzip. Run these commands next to the artifacts. The two generated CSVs should match the committed witnesses and counts.

```bash
c++ -std=c++20 -O3 -Wall -Wextra -Werror siddsg7-fools-edge-deletion.cpp -o scan
./scan replay-witnesses.csv graphs/graph{2,3,4,5,6,7,8,9}.g6 > replay-counts.csv
cmp replay-witnesses.csv siddsg7-fools-edge-deletion-witnesses.csv
cmp replay-counts.csv siddsg7-fools-edge-deletion-counts.csv
python3.10 siddsg7-fools-edge-deletion-check.py graphs replay-witnesses.csv
```

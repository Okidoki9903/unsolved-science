# Finite labelings for a path of three hubs

Two triangles share the middle hub. Each contains one of the end hubs and one private vertex. Attach `a ≥ 0` petals to the middle hub and `1 ≤ b ≤ c` petals to the ends. A petal is a triangle with two private vertices. The number of triangles is `n = 2 + a + b + c`.

The file `path.json` supplies all 15,570 load triples at the following 54 orders. There are 6,853 triples at orders 4 through 45 and 8,717 at orders 46, 48, 49, 51, 53, 54, 55, 56, 58, 63, 65 and 68. Sorting only the end loads retains the distinction between the end and middle hubs. For each order the number of triples is `floor((n−2)²/4)`.

Run `python -I -O -B check.py` here. The verifier uses the Python standard library and reconstructs every triangle. It checks the distinct vertex labels in the allowed range and counts every edge difference. For `n ≡ 0,1 (mod 4)` the differences are precisely 1 through `3n`. For `n ≡ 2,3 (mod 4)` they are 1 through `3n−1` and `3n+1`. The greatest label allowed equals the largest required edge difference. Each graph has `2n+1` vertices and `3n` edges. The verifier also enumerates the possible loads directly and checks that each occurs once. [Verifier](check.py) · [Finite labels](path.json)

## Data format

Each order stores a short collection of source pairings. For gap `d = 1,…,n`, the entry `p` in a start list represents the pair `(p,q)=(p,p+d)`. Its source triangle has labels `(0,n+p,n+q)`. The endpoints of the pairs fill `1,…,2n` in the graceful cases. The near-graceful cases replace endpoint `2n` by `2n+1`.

A layout is `[pairing, [middle,end1,end2], [i,u], [j,v]]`, where the indices start at zero. The linking triangles are `(middle,end1,u)` and `(middle,end2,v)`. Their edge differences must agree with source triangles `i` and `j`, respectively. The remaining triangles use the remaining pairs in gap order.

A plan is `[a,b,layout,word]`. It puts `a` petals on the middle hub and assigns the unordered counts `b,c=n−2−a−b` to the ends. Each symbol in `0123456789ABCDEFGH` encodes `6h+2k+f`. Index `h` selects the hub. Index `k` selects one of the three source marks to place there. If the chosen mark is `s` and the hub has label `H`, each remaining source mark `x` is placed at `H+(−1)^f(x−s)`. These maps preserve all three absolute differences.

We found the plans by assigning one placement per source pair with a single-threaded SAT solver. The verifier reads the stored placements directly and uses integer arithmetic. The structural proof covers the rest of the orders. [Path proof](../path/README.md)

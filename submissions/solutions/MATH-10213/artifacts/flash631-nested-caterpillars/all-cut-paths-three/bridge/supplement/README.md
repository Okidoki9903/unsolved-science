# Supplement for the finite opposite-center orders

For a triangular cactus whose cut vertices induce a path, let \(n=4s-1\) be the number of triangles. Consider words with opposite middle moves. The earlier two-pivot result covered every \(s\ge38\) and all \(1\le s\le16\). This supplement verifies the additional parameter values \(17,32,33,34,35,36,37\). The resulting ranges, for both center patterns, are \(n\le67\) and \(n\ge127\) in this residue class. Opposite-center orders \(71,75,\ldots,123\) remain outside these ranges.

The old integer queries and scalar bounds certify many cell intervals at the intervening parameters. For each new order the inventory recomputes every earlier scalar cutoff and removes exactly those cells covered by the earlier complete intervals. It requires the new list to contain every remaining cell exactly once.

| \(s\) | Cells requiring a new proof |
|---:|---:|
| 17 | 122 |
| 32 | 69 |
| 33 | 65 |
| 34 | 63 |
| 35 | 49 |
| 36 | 46 |
| 37 | 40 |

At order 17 the original split-boundary criteria work directly. A second implementation separately factorized the half words into the two nearly constant pieces and narrowed the rectangles before full matching. The two implementations count compatible half pairs in the same units.

At the six larger orders, an empty signed bank discards the cell. A full matching runs on every combination of the two remaining banks. A few integer clauses repeat the previous layout inequalities at a fixed parameter. A paired-donor clause uses the gap lengths of the opposite inner piece to decide which R runs can supply regular donors. It groups bank entries with identical tests and sends every remaining pair to the full matcher. The [paired-donor proof](PAIRED.md) explains this last reduction.

The complete word scored by the native finite matcher is formed from \(A,\mathrm{rc}(D),C,\mathrm{rc}(B)\), exactly as in the previous bridge. Its additional input mode reads a list of group pairs and visits the specified Cartesian products. Every underlying row placement, hooked-label check, matching and terminal repair uses the original code. The Python driver computes the total count represented by the group pairs before invoking the native replay. It checks that the native matcher accepts exactly that many words.

## Replay

In the installed packet, run the following from this directory. The development copy accepts **--base PATH** for the original bridge directory. The Python, Z3 and C# requirements are the same as for the earlier bridge.

~~~text
python -I -B -O verify.py inventory
python -I -B -O control.py
python -I -B -O verify.py low 17
python -I -B -O verify.py high 32 33 34 35 36 37
~~~

The [certificate](certificate.json) records each earlier cell index, the proof method, and expected exact counts. A partial replay can select indices using **--only**. A solver timeout, an oversized positive bank, an unchecked pairing or any literal mismatch fails the command.

Run **python -I -B -O verify.py mirror 35** for a direct independent check of the largest symmetric bank at \(s=35\). Its 8,856 entries give 39,218,796 unordered pairs, including the diagonal. Reversing and interchanging the two letters covers the opposite order of each pair, and all source layouts test both directions. A direct full-word census labeled every pair, including 75,078 by terminal donation. This cross-check did not use any paired-donor bound.

The [supplement receipt](receipt.json) gives the per-order counts, the five replay commands, and the SHA-256 digest of each source and input.

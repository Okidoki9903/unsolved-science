# Finite coverage through 51 triangles

For \(n=4s-1\), the shortest witness generation in [native.py](native.py) checks all 25 explicit repaired graphs in [repairs.json](repairs.json). The native replays are separate. The [record](receipt.json) records the executed counts. Each finite bank in [pairings.json](pairings.json) is checked for exact hooked slots and gaps before it is used. It contains a direct three-row bank, adaptations of the O’Keefe and Bang tables, and a bank from Hilton’s construction as reproduced by Alkasasbeh, Dyer and Howell. [Hooked source table, Appendix A, Table 15](https://combinatorialpress.com/article/ars/graceful-labellings-of-variable-windmills-using-skolem-type-sequences.pdf#page=20)

## Full shape census for \(1\le s\le8\)

Every cut path with \(n\ge2\) triangles is determined up to isomorphism by the sequence of lengths of its alternating rail moves, up to reversal. A maximal run of length \(r\) gives \(r+1\) triangles at its cut vertex, including its linking triangles. Endpoint joints have one incident linking triangle and internal joints two. This also determines the pure windmill when there is just one run. Complementing a word preserves its runs; reversal reverses them. With \(h=2^{2s-1}\), the number of word orbits is \((h^2+2h)/4\) by the four transformations. The fixed word totals for reversal and reversed complementation are both \(h\), and complementation has none.

The small enumerator keeps one canonical word from each orbit. A width schedule fixes the rail placement and leaves at most two private candidates per triangle. The C# search rejects forbidden vertices, then checks if all triangles can choose distinct privates by exact bipartite matching. A successful matching therefore places the entire cut path. It tries finite subsets of the hooks and turns until one succeeds. The expected sequence is 2, 20, 272, 4,160, 65,792, 1,049,600, 16,781,312 and 268,451,840. The code's count and absence of unresolved words are both required. [Enumerator](Small.cs)

## Half signatures for \(9\le s\le15\)

The native bridge scans the two halves independently, carrying first, core-neighbor and end bits, and known half L counts. For equal centers normalize the two seam bits to L and place two forward-oriented halves as \(h_1\,\operatorname{rev}(h_2)\). For opposite centers normalize to RL, and combine \(h_1\,\overline{\operatorname{rev}(h_2)}\). Both half banks in this second normalization end in R. Reversing a physical word changes the bank order, with complement when its seam differs. There is therefore no shape omitted by identifying pairs under interchange. Each half is allowed every run length.

The half rejection is a direct test of the original shifted Bang and shifted O bounds. It drops a half only when the bounds already provide a complete labeling in that reading. For each tuple of L counts, all possible outside boundary bits are represented in the reciprocal bank keys. The compact front test is evaluated with those boundary bits and with the prospective opposite count. It exchanges keys in the other reading, so precisely the compatible terms are compared. Every compatible pair that survives both readings is tried in the native literal matcher. Groups that occur symmetrically are canonicalized before matching, and the two counters distinguish group-pair counts from actual graphs. The final unresolved **word set** must equal the archive for that order and seam, and each archive entry has its own full labeling and the two specific row turns.

The opposite censuses at \(s=13,14,15\) use two proven reductions in [FOUR-PIECES.md](FOUR-PIECES.md). Absolute imbalance greater than two is handled by low K. In the nonextreme half case with \(a\le2s-4,b\ge5\), a failure requires an early high to reach the final rail at some \(p<s\), so \(T-P(p)\le p+2-g+e+2z\) and \(2p+a-P(p)+g\le2s+1\). During the half walk, \(P(p)\) is exact if seen, or is bounded above by the currently seen L count plus remaining positions, capped by the prescribed half total. Even before the necessary bonus bits are known, their universal bounds give \(T-P(p)\le p+5\) and \(2p+a-P(p)\le2s+1\). The prewalk test drops a prefix only if it cannot meet the necessary inequality at any \(p<s\). Extreme half counts are handled by the original exact native front/matcher and also by the separate symbolic proof for \(s\ge12\). At \(s=9,\ldots,12\) the half inventory admits every half total without the prewalk restriction. [Enumerator](Bridge.cs)

| \(s\) | Centers | Actual candidate graphs matched or certified | Extra turn certificates used |
|---:|---|---:|---:|
| 9 | equal | 960,995 | 22 |
| 9 | opposite | 461,621 | 0 |
| 10 | opposite | 2,655,946 | 0 |
| 11 | opposite | 5,214,002 | 3 |
| 12 | opposite | 21,591,427 | 0 |
| 13 | opposite | 69,077,199 | 0 |
| 14 | opposite | 136,659,503 | 0 |
| 15 | opposite | 356,445,542 | 0 |

These numbers are after the half filters and are distinct from full shape totals. The finite equal checks at \(s=10,\ldots,13\) are part of the [equal-center solver proof](EQUAL.md), rather than another long word census.

Portable one-processor wall times on an Intel Core i5-8300H, using Python 3.12.14 and Windows .NET Framework C#, were 185.4 s for the full s=8 count, 3.9 s for equal s=9, 2.2, 26.9, 73.6, 270.3, and 793.9 s for the opposite cases at s=9 through 13. These measurements include Python preparation and the order's native execution, while the shared initial native compilation is counted in the command totals. The 25 saved graph certificates can be checked separately without rerunning a census.

The separate [order-16 boundary proof](bridge/BOUNDARY.md) extends the complete small range to 63 triangles.

# Opposite central moves at the fourteen remaining orders

For each integer $18\le s\le31$, every cut-path triangular cactus of order $4s-1$ whose two center moves differ has an almost-graceful labeling. The [preceding supplement](../supplement/README.md) covers the neighboring ranges; the original proof covers all sufficiently large orders. This completes the opposite-center part of residue three. Its combination with the separate equal-center result applies only to triangular cacti whose cut vertices induce a path.

The published cutoffs and interval results leave 1,464 fixed-order count cells in this range. The [index](index.json) records a completed proof method used for each cell. Physical-half filtering covered 287, signed lists were empty in 211, full signed-list matching covered 138 and six fixed-order integer queries were unsatisfiable. Four-piece matching covered 822. Those 822 runs counted 4,275,390,090 ordered combinations after the list intersections. The paired donor covered 4,045,167,542. Literal labeling covered the other 230,222,548.

The last cell has $s=23$ and both records $(2,1,5,1)$. Its signed lists each contain 102,512 entries. After the four-piece intersection, 205,922,500 ordered combinations remain. The original two-pivot donor criterion covers 196,775,476. The complete graph matcher checked every one of the other 9,147,024 ordered combinations, including 63,196 terminal-triangle repairs. No unexamined or unmatched combinations remained.

## Reproduction

The following commands run from this directory. The first checks that the complete lists of required cell IDs agree with the original proof. The second replays each indexed method, with the source physical-half traversal used in the lower-order cells. Omitting `--recorded` asks for a separate four-piece matching pass on every cell. The third replays the last cell as a full ordered matching calculation.

```text
python -I -B -O run.py 18 19 20 21 22 23 24 25 26 27 28 29 30 31 --inventory
python -I -B -O run.py 18 19 20 21 22 23 24 25 26 27 28 29 30 31 --recorded
python -I -B -O run.py 23 --only 113
python -I -B -O literal_witness.py
```

The jobs can be divided by order or cell with `--only`. The literal control checks the complete edge differences and the cut-path shape for 1,050 graphs, including 350 examples of each of the three native matching methods. It also rejects seven deliberately corrupted vertex lists.

## Four-piece verification

For a fixed order `n = 4s − 1`, the checker recomputes which opposite-center count cells still need proof from the [original bridge](../PIVOTS.md). It uses the four-piece reduction and the signed donor criterion from the [first supplement](../supplement/PAIRED.md). The [four-piece matching proof](FOUR-WAY.md) explains how to intersect the two ways of partitioning a word.

A cell records the lengths and exceptional-letter counts of the four pieces, together with the two starting bits. The native code forms products using the six physical half-word obstruction tests from the original bridge. Independently, the signed test either certifies the entire word or leaves two ordered pieces in a finite list. The checker intersects both kinds of lists. To handle a large signed list, it may keep every candidate from the appropriate physical rectangle on that side. This enlarges the set still to be tested. Every retained candidate then receives a signed donor test using its own letters.

If two entries have the same donor thresholds and the same run lengths, they give identical results in both directions of the signed donor test. The checker groups them by those exact integer vectors. When a pair of groups passes this test, the product of their sizes counts the certified words. For each other pair, the checker visits every actual word and attempts the labelings in the source tables, including the terminal-triangle repair and permitted one-row turns. The run fails on an unexamined word, an unmatched word, a resource limit, or a mismatch between these counts.

From this directory, replay a single cell with:

```text
python -I -B -O run.py 20 --only 11
```

A second mode directly evaluates the six original obstruction tests on complete sampled halves. It compares this answer, pair by pair, with joint membership in the projected products. It also checks the native donor threshold for each sampled entry against the independently computed Python threshold. For example:

```text
python -I -B -O run.py 18 24 31 --only 11 63 --control
```

The Python wrapper uses the same C# compiler interface as the original bridge. It reads the original tables and their edge-spectrum checks from that bridge. The optional `--base` and `--supplement` switches allow a replay before these directories are placed side by side.
## Reading the index

The first two entries of each row give the count-cell ID and its original proof method. A `join` row then gives the physical pair count, the joined pair count, the signed donor count, the ordered literal count, terminal repairs, and other signed-row turns. A `physical` row gives the physical pairs, the number removed by the signed-list check after the boundary test, the literal residual, terminal repairs, and other turns. A `whole` row gives the full signed-list product and its terminal repairs. An `integer` row names the last family of constraints used. An `empty` row has no count fields.
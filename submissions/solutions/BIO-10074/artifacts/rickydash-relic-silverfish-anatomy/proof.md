# A bound for every winged-insect tree

Let M denote the outgroup *Machilis*, T the relic silverfish, S the other sampled silverfish, and W the 26 sampled winged insects. Assume W is a clade. When S has three members, assume S is a clade and allow any of its three rooted binary trees. Allow every rooted binary tree within W. Use equally weighted, unordered characters with unit cost for a state change. Treat a question mark or an inapplicable entry as an unknown state, as specified in this reanalysis.

Three placements give the unrooted splits TS|MW, MT|SW and MS|TW. With M as the outgroup, the first puts T next to the other silverfish, the second makes T the earlier branch, and the third puts T next to W.

For one character and a fixed subtree, let F be its Fitch root set. If the state of the parent is x, the cheapest contribution of that subtree and the edge to its parent is the internal minimum plus one exactly when x lies outside F. If x lies outside F, assigning a root state from F costs one change along the connecting edge. Assigning x to the root would cost at least one additional change within the subtree. This proves the formula.

For a resolved binary tree, each merge takes the intersection of the child sets when nonempty or takes their union and adds one change. Consequently, if any W leaf has a recorded state, its root set is a nonempty subset of the states observed in W. A wholly unknown child can be dropped at a merge with an informative child. If all W leaves are unknown, its root set contains all states. Thus enumerating **every** nonempty subset of the observed W states covers the root set of every possible W tree. Including extra, unattainable sets only weakens the bound.

For the split AB|CD and endpoint state sets A, B, C and D, subtract the common internal subtree minima and enumerate the six possibilities for each of the two central states. The remaining score is

```text
min over x,y of  [x outside A] + [x outside B] + [x differs from y]
               + [y outside C] + [y outside D].
```

For each character the code computes the difference between two splits with the same candidate W root set, then takes the smallest such difference. Summing the 140 lower bounds allows different W trees for different characters, so the sum is also a valid lower bound for any single W tree. Three-member S is evaluated under each internal rooting. Grouping identical W character patterns under state relabeling provides an additional check and yields the same lower bounds for these files.

| Data | Earlier branch minus silverfish sister | Sister to W minus silverfish sister |
|---|---:|---:|
| NEXUS | ≥ 1 | ≥ 1 |
| Either spreadsheet tab, matched or full taxa | ≥ 3 | ≥ 6 |

These are guaranteed margins. The calculation does not establish whether a single W topology attains them. Since each bound holds for every shared W and S topology, take a tree minimizing the rival placement. Reattaching T beside S on that tree saves at least the stated margin. Optimizing the silverfish-sister placement can only reduce its score further. This proves the comparison even if the competing placements optimize their internal trees separately.

The computation is replayable from the original files. Unordered parsimony and the fixed-tree scoring recurrence follow Fitch’s method. [Fitch (1971)](https://doi.org/10.1093/sysbio/20.4.406)

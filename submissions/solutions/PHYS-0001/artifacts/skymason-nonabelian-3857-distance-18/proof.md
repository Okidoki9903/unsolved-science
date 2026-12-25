# A connected weight-six [[3857,609,18]] CSS code

This finite regular cover has encoding rate $609/3857=3/19$, Z distance 18 and X distance 20. Its two 1624-row check matrices each have full row rank over GF(2). Every listed check generator has weight six and each qubit participates in at most three checks per sector. The combined check incidence graph is connected.

## Construction and provenance

The unlabelled 8-by-19 sparse X and Z patterns and their pair-partition structure come from brunosag's cyclic [[1577,249,15]] record. That record supplies the template. This contribution supplies a different group, edge labels, physical check matrices and distance certificates. The labels were found by fixing spanning-tree edges to the identity in the paired template, solving the rotational parts of its square relations modulo 7, and solving their translation parts modulo 29 with those rotations fixed. The explicit labels in `construction.json` suffice to regenerate the code. [Source template and prior finite results](https://github.com/Okidoki9903/unsolved-science/pull/2114)

Use the group of order 203 given by

$$
G = C_{29}\rtimes C_7,\qquad (i,j)(a,b)=(i+7^j a\bmod 29,\ j+b\bmod 7).
$$

The multiplier 7 has order 7 modulo 29. There are 19 data blocks indexed by $u$ and eight check blocks in each sector. Within every block the group element $(i,j)$ has position $29j+i$. For an edge entry $[u,a,b]$ in an X or Z base row, its check at $g\in G$ meets the qubit $(u,g(a,b))$. Its physical index is $203u+29((j+b)\bmod 7)+((i+7^j a)\bmod 29)$. The 19 data blocks give 3857 qubits. Lifting the eight base rows gives 1624 checks per sector.

For base rows with common block $u$, let $x_u,z_u$ be its X and Z labels. The lifted checks at $g,h$ share that qubit exactly when $g^{-1}h=x_u z_u^{-1}$. For each of the 64 X/Z base-row pairs, every relative label has even multiplicity. `replay.py` checks those multiplicities and directly checks all 2,637,376 binary row-pair commutators. It also performs GF(2) elimination on both expanded matrices and a union-find component count over all qubits joined by a common check.

The same sufficient construction applies to any finite group $G$ and edge labels satisfying these relative-multiplicity conditions. Each listed generator still touches six distinct block columns. Right multiplication is a permutation, so per-sector qubit degrees are those of the base template. The two matrices jointly contain $16|G|$ rows on $19|G|$ data qubits and consequently encode at least $3|G|$ qubits. Thus the rate floor and check-weight ceiling hold for every such label assignment. Distance and circuit performance require separate evidence for the chosen lifts.

## Why the searches certify the minimum

A Z logical support is a binary vector in the kernel of $H_X$ outside the row space of $H_Z$. Interchanging X and Z gives the X logical supports. A mixed CSS logical has at least one nontrivial pure component whose support is contained in the mixed support. Therefore the smaller pure-sector distance is the code distance.

A minimum-weight nontrivial logical cannot contain a proper, nonempty subset with zero syndrome. If that subset is a logical, it is smaller. If it is a stabilizer, deleting it gives a smaller representative of the original logical. Both searches can therefore stop a branch as soon as a partial support has zero syndrome and test its membership in the stabilizer row space by exact GF(2) elimination.

Simultaneous left multiplication by any group element permutes the checks within each block since $h(g\ell)=(hg)\ell$. It preserves block indices and acts transitively on the 203 positions inside each block. For any nonempty minimum logical, choose a point in its least occupied block and move it to position zero by this action. For the reversed ordering, choose a point in its greatest occupied block and move it to position 202. Each convention covers every minimum support up to symmetry using one root per block.

The programs use different partitions of the remaining possibilities.

1. `logical_search.cpp` starts at the position-zero root of the least block. At an odd check a completion has to add at least one available qubit. It branches on the first chosen qubit of that check in its stored order and forbids earlier siblings in later branches. This exhausts the possibilities for that check and does not require a unique repair.
2. `parity_search.cpp` starts at the position-202 root of the greatest block. At an odd check it assigns all of that check's undecided qubits together. It explores every odd-cardinality subset that fits the remaining weight, assigning its complement zero. These assignments are disjoint and cover all ways to repair the check. This implementation sorts the support lists, stores syndromes as packed words, and checks stabilizer membership independently of the first implementation.

Two elementary lower bounds prune each tree. If $r$ qubits may still be added and their maximum degree is $\Delta$, at most $r\Delta$ currently odd checks can be repaired. A collection of odd checks with pairwise disjoint available repair sets needs at least one distinct added qubit per check. An odd check with no available qubit makes completion impossible. Both bounds are necessary for a possible completion. Neither program has a time, random-sampling or node-count cutoff. The weight bound of 17 is the one needed to certify distance 18. The reported node counts are checked after the traversal completes.

| Search through weight 17 | Z sector, checked against $H_X$ | X sector, checked against $H_Z$ |
| --- | ---: | ---: |
| Single-qubit branching | 45,630,082 | 31,673,983 |
| Whole-check parity assignments | 83,721,651 | 107,197,192 |

Both traversals returned no nontrivial logical. `evidence.json` supplies the explicit weight-18 Z witness and a weight-20 X witness. They commute with the respective opposite-type checks and intersect only at qubit zero, so they anticommute and are both nontrivial. The upper and lower bounds establish $d=18$. The additional single-qubit search through weight 19 for the X sector visited 276,790,837 nodes and returned no logical. Coupled to the weight-20 witness this gives $d_X=20$.

## Replay

The matrix generator uses the Python standard library. The two complete searches compile with a C++20 compiler. `CXX` can select a compiler, including Apple Clang on macOS. Run from this artifact directory.

```sh
python3 replay.py --payload solution.json --search none
python3 replay.py --search both --sector-distance
```

From an Unsolved Science checkout, run the repository verifier on that generated file.

```sh
python3 tools/unsolved.py verify PHYS-0001 /path/to/solution.json
```

The registered adapter reports `verified: true`, `meets_spec_targets: true` and `distance_status: upper_bound_only`. Its sampled upper bound for this ordering is 42. The two complete searches and explicit witnesses supply the exact distance. This is a finite nonabelian CSS construction. Its asymptotic distance scaling and circuit-level threshold remain open.

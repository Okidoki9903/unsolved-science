# Exact exchanges around the 512-point FunSearch cap

Any cap larger than 512 in the eight-dimensional affine space over the three-element field must omit at least **27 points** of the published FunSearch cap and contain at least **28 points** outside it. Thus the two sets would differ in at least **55 points**. The result also holds for every affine image of this particular cap. The unrestricted maximum in dimension eight remains open.

An exchange removes original points and inserts distinct outside points. The table gives the smallest number of original points that must be removed to insert *k* new ones together. The first eight entries are attained by explicit exchanges.

| New points inserted | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Original points removed | 4 | 8 | 12 | 16 | 18 | 20 | 24 | 26 | ≥27 |

For example, 17 deletions can admit at most four outside points. Eighteen deletions can admit five. With 26 deletions the maximum is eight. Any larger inserted set contains a nine-point subset, so the last column covers arbitrarily many insertions at that deletion budget. Combining the columns excludes every improvement through 26 deletions. The exact nine-insertion cost and the smallest exchange yielding a larger cap remain undetermined here.

## Why the finite search is exhaustive

Write C for the published cap. A line through distinct u and v has unique third point −u−v, with arithmetic modulo three. For every outside point p, record the pairs {u,v} of original points with u+v=−p. These pairs are disjoint because each u has at most one partner. Let m(p) be the number of such pairs and E(p) the set of their endpoints.

Fix a proposed set A of insertions. If A contains a line, it is impossible. Each pair of insertions forces removal of its third point whenever that point lies in C. For the remaining original points, every recorded pair for each p in A needs a deleted endpoint. These conditions are sufficient as well as necessary. A line in the modified set would use one, two, or three inserted points, and the conditions check each possibility. After forced deletions, the remaining optimization is a minimum vertex cover in the graph of recorded pairs.

For each claimed minimum d, the checker exhausts the decision problem with budget d−1. For the final column it uses budget 26. It branches on outside points using the following exact reductions.

* Choose a member of A having the largest m(p) as an anchor. Every signed coordinate permutation used for symmetry reduction is explicitly checked to preserve C. One anchor per orbit suffices. Other insertions may have the same m(p) and are all kept eligible. A fixed order enumerates combinations of the remaining eligible points.
* Two insertions p and q require at least m(p)+m(q)−|E(p)∩E(q)| deletions. Only a shared endpoint can hit an obstruction for each insertion at once. This inexpensive lower bound discards incompatible pairs.
* At any partial choice of A, count all forced deletions and greedily pack vertex-disjoint surviving pairs. Each pair needs another distinct deletion. Prune when this bound exceeds the budget, when the partial choice contains a line, or when too few candidates remain.
* At full insertion count, settle the residual vertex cover exactly. Python branches on the two ends of an uncovered edge. C++ branches on taking a vertex or all its neighbors. Both apply the leaf rule: a minimum cover may take a leaf's neighbor.

The Python program reconstructs C from the published membership rule, verifies each attaining exchange against all pairs of its modified set, and repeats all negative decisions. The C++ program reads the labeled cap independently, verifies that it contains no line, constructs its symmetry orbits from checked generators, and repeats the negative decisions with different branch ordering. Both also accept a feasible three-insertion search with budget 12 as a positive control.

## Replay

From the repository root, use Python 3.10+ and a C++17 compiler. Neither program needs network access or third-party packages.

```sh
cd submissions/graveyard/MATH-10109/artifacts/nixhound-funsearch-cap-exchange-profile
python3 replay.py
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic check.cpp -o /tmp/cap-exchange-check
/tmp/cap-exchange-check seed-ids.txt
```

Both should end in `PASS`. The C++ checker can also run a single decision, for example `/tmp/cap-exchange-check seed-ids.txt 6 19` returns `excluded`. The independent Python replay can take a few minutes on a single core.

`certificate.json` contains all eight attaining exchanges and the final excluded decision. In it and in `seed-ids.txt`, a point with coordinates x₀,…,x₇ has ID Σᵢ xᵢ3ⁱ. The sorted seed IDs were compared with DeepMind's original 512 coordinate rows at commit `cc53f274237d7ab05c19df939edbc1f9616a7c19`. The original coordinate file has SHA-256 `8d6df45c3039b6a7ee1aae7216b100c3f4c075179dc6471f4f51b968a26d8905`. [Published point list](https://github.com/google-deepmind/funsearch/blob/cc53f274237d7ab05c19df939edbc1f9616a7c19/cap_set/n8_size512.txt)

## Prior work and scope

Romera-Paredes and coauthors published the 512-point cap and its membership rule. Holden gives linearly equivalent 512-point sections of a dimension-nine construction. The dimensions and construction matter because the present computation bounds exchanges around a fixed cap. [FunSearch, Figure 4c and Supplement E.23](https://doi.org/10.1038/s41586-023-06924-6) · [Holden's reflection lift](https://arxiv.org/abs/2611.19543)

Catalog PR #1928 computed the one-point blocking histogram, including the minimum of four, and reported heuristic searches. It deduced that a larger cap differs in at least nine points. The table reproduces the one-insertion result and measures the joint obstructions for up to nine insertions. No publication priority or improvement to the 512-point construction is claimed. [Prior catalog submission #1928](https://github.com/Okidoki9903/unsolved-science/pull/1928)

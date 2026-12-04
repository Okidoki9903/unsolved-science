# Nine finite lower bounds for tripod packing

A set of 127 integer centers gives **f(24) ≥ 127**, improving the lower bound of 126 in Table 1 of Östergård and Pöllänen. Eight further coordinate sets improve finite constructions reported in open catalog pull requests. At side 35 the increase is from 211 to 219 tripods. Here f(n) is the largest number of disjoint positive-axis tripods whose centers lie in the integer cube of side n. The exact maxima at these orders and the asymptotic growth rate remain open in this work. [Östergård and Pöllänen, Table 1](https://doi.org/10.1007/s00454-018-0012-2) · [PR #3647](https://github.com/Okidoki9903/unsolved-science/pull/3647) · [PR #3655](https://github.com/Okidoki9903/unsolved-science/pull/3655)

| Cube side | Previous lower bound used for comparison | Verified packing | Increase | Comparison source |
|---:|---:|---:|---:|---|
| 24 | 126 | 127 | 1 | Published Table 1 |
| 27 | 148 | 150 | 2 | PR #3647 |
| 28 | 156 | 159 | 3 | PR #3647 |
| 29 | 161 | 167 | 6 | PR #3647 |
| 30 | 169 | 174 | 5 | PR #3647 |
| 32 | 186 | 192 | 6 | PR #3647 |
| 33 | 194 | 200 | 6 | PR #3647 |
| 34 | 208 | 210 | 2 | PR #3655 |
| 35 | 211 | 219 | 8 | PR #3647 |

## Check the nine bounds

From this directory, run `python3 verify.py`. The checker reads the nine coordinate lists in `packings.json` and uses only the Python standard library. All coordinates are zero-based. The first test requires that every pair of centers is strictly ordered in the same direction in at least two coordinates. This is the 2-comparability criterion for a packing. [Aronov et al., §4.3](https://doi.org/10.37236/7224)

The second test constructs the occupied unit cells. For each center (x,y,z), it includes (x+k,y,z), (x,y+k,z), and (x,y,z+k) for integers 0 ≤ k < n. The three arms share their center and occupy 3n−2 distinct cells. A center lies inside the specified cube and its arms may extend outside it. Each set of arms must be disjoint from all previously accepted sets. At side 35 the tests check 23,871 pairs of centers and 22,557 distinct occupied cells. The coordinate lists by themselves suffice to verify all nine lower bounds.

The accompanying Lean 4 certificate proves nine `Valid n k centers` theorems. Each one asserts list length k, all coordinates less than n, and pairwise comparability in at least two strictly ordered coordinates. Type `Nat` enforces nonnegative coordinates. The generic `allPairs_sound` theorem proves the boolean recursion implies the mathematical pairwise relation. Run `python3 generate_lean.py --check` to check the Lean coordinate source against the JSON byte for byte. From the repository root, run `python3 tools/lean_check.py --require-compile --require-kernel-recheck <artifact-directory>/TripodBounds.lean` for Lean compilation, kernel replay and axiom auditing.

## Reconstruct the coordinates

Run `python3 replay.py` with GCC and libstdc++ on Linux. It validates the hashes of the five parents in `parents.json`, builds both C++17 programs in a temporary directory, reconstructs all nine packings, and compares each complete coordinate set. The search uses seeded shuffles, whose order can depend on the C++ standard library. The direct checker is independent of shuffle order and the search programs.

To increase the cube side by one, insert a vacant level on each axis. To decrease it by one, delete one level on each axis together with all centers on those levels, then close the gaps. A trial replaces the points in successive coordinate planes. Within one plane the two other coordinates of retained points must form a strictly increasing chain. A fixed outside center restricts the allowed cells in its own row and column. The one-plane search uses dynamic programming to find a longest chain of allowed cells and randomizes ties. Some trials remove a few centers from the best packing to explore other configurations. PR #3655 also used one-plane chain optimization. [Earlier plane search](https://github.com/Okidoki9903/unsolved-science/pull/3655)

The two-plane search jointly frees two parallel planes. It builds a compatibility graph on centers which fit the retained packing and looks for a clique large enough to improve or preserve the number freed. A coloring bound prunes the search. A cap of 14,000 search nodes per call and a 127-candidate limit make this a heuristic for finding witnesses. The caps play no part in the packing certificate.

## Data attribution and prior work

- The order-23 and order-26 parents are transcriptions of the nonempty cells of the `<r,o>` and `<r,op>` matrices, respectively, in Patric Östergård and Antti Pöllänen's *Dataset for New Results on Tripod Packings*. A matrix entry gives (row, column, base-36 value). The source file `matrices.txt` has SHA-256 `9fa26b9a1120afd6b4baa7d75a5c2dc9d001f2315027ab82d4ae7d5a4a8cc99a`. The order-23 transcription is also included in PR #3655. [Original dataset](https://doi.org/10.5281/zenodo.1230276) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- The order-27 parent with 148 centers is by `siddsg7`, based on that dataset. The order-31 and order-34 parents with 184 and 208 centers are by `flash631`, based on `siddsg7`'s larger constructions. The nine witnesses adapt the parent data through the search steps above. Input order is preserved in `parents.json`. [Pinned order-27 data](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/submissions/solutions/MATH-10170/artifacts/siddsg7-expanded-cubes/n27.txt) · [Pinned order-31 and order-34 data](https://github.com/flash631/unsolved-science/tree/aaa174d44e16249b605663dd93ff9eb7becba92f/submissions/solutions/MATH-10170/artifacts/flash631-tripod-planes) · [Repository data license, CC BY 4.0](https://github.com/Okidoki9903/unsolved-science/blob/54eb6fadbcfe91be45dd7965fd867428c14969ba/LICENSE-DATA)
- The catalog search at commit `54eb6fadbcfe91be45dd7965fd867428c14969ba` found a merged result at side 20 and no matching graveyard entry. A search of open and closed PRs on 2026-12-02 found the finite constructions used in the table, a growth-exponent construction, and finite upper bounds. The table compares against named witnesses and makes no claim of publication priority. [Side-20 construction](https://github.com/Okidoki9903/unsolved-science/pull/549) · [Growth exponent](https://github.com/Okidoki9903/unsolved-science/pull/3663) · [Upper bounds](https://github.com/Okidoki9903/unsolved-science/pull/3665)

# Tripod packings of sizes 184 and 208

These integer coordinates give the finite lower bounds `f(31) >= 184` and `f(34) >= 208`. Here `f(n)` is the largest number of disjoint tripods with centers in the integer cube `[0, n)^3`.

| Cube side | Count in PR #3647 | Count here | Pairs checked | Occupied cells checked |
| ---: | ---: | ---: | ---: | ---: |
| 31 | 175 | 184 | 16,836 | 16,744 |
| 34 | 202 | 208 | 21,528 | 20,800 |

The comparison is with the coordinate witnesses in [PR #3647](https://github.com/Okidoki9903/unsolved-science/pull/3647). The optimum for each order and the asymptotic growth of `f(n)` remain open.

## Check the coordinates

Run these commands in this directory with Python 3. They use the standard library and work offline.

```sh
python3 -B verify.py 31 n31_f184.txt --expected-size 184 --baseline 175
python3 -B verify.py 34 n34_f208.txt --expected-size 208 --baseline 202
```

Each nonempty line in a witness gives one center as three integers. For a center `p`, the verifier enumerates the cells `p + t e_i` for the three positive coordinate unit vectors `e_i` and all integers `0 <= t < n`. This gives `3n - 2` distinct cells per tripod, counting the common center once. The arms may extend past the center cube. If infinite positive arms meet, a common cell exists at the later center for parallel arms or at coordinates from the centers for perpendicular arms. These coordinates are in `[0, n)^3`, so a length-`n` prefix captures a collision whenever one exists.

The verifier also checks that all centers are distinct and in `[0, n)^3`. Separately from the cell enumeration, it checks all pairs using the 2-comparability criterion of [Östergård and Pöllänen](https://doi.org/10.1007/s00454-018-0012-2). Two centers are compatible when at least two corresponding coordinates increase strictly in the same direction. Both checks must pass.

## Reduction and construction

Fix one coordinate at level `k` and remove the centers at that level. Call the two remaining coordinates `u` and `v`. Consider a retained center with fixed coordinate below `k`. If it shares the candidate's `u`, 2-comparability requires the candidate's `v` to be greater. If it shares the candidate's `v`, the analogous requirement holds for `u`. A retained center above `k` gives strict upper bounds under the same conditions. A center that shares neither free coordinate needs no additional bound because all three comparisons are strict and two must point in the same direction.

Intersect the upper and lower bounds to get the legal candidates. Any two centers on the plane already share the fixed coordinate. They are compatible exactly when both free coordinates increase strictly after ordering by `u`. A largest legal replacement is therefore a longest strictly increasing chain of the legal `(u, v)` pairs. The implementation queries the best previous chain with a smaller `v`, and defers updates until it finishes all candidates with the same `u`. This enforces both strict inequalities. Integer seed-derived weights break equal-length ties. The score for one extra center exceeds any possible sum of the tie weights.

For order 31, start from the 186-center order-32 parent. Merge adjacent levels 9 and 10 on the first axis, 27 and 28 on the second, and 29 and 30 on the third. Ten centers are removed across the merges. Then replace two centers with three to obtain the 177-center start for the plane search. For order 34, replace four centers in the 202-center parent with five to obtain the 203-center start. The exact coordinates at each step are in [reproduce.py](reproduce.py).

The search visits all `3n` planes in a seeded order per sweep. Equal-size replacements can change the legal choices in subsequent planes. After the first restart, a seeded perturbation removes up to eight centers from one plane and skips it for the first sweep. The replay uses eight restarts for order 31 and two for order 34, with 60 sweeps per restart and seeds `10170 + n`. Each replacement is optimal with its outside centers fixed. The full sequence of replacements is a heuristic for finding large packings.

Run the offline replay and the small brute-force controls from this directory. The replay checks the parent and intermediate digests, verifies the packings, and compares the rebuilt witnesses byte for byte. This was tested with Python 3.12.

```sh
python3 -B reproduce.py
python3 -B reproduce.py --self-test
```

| File | SHA-256 |
| --- | --- |
| `n31_f184.txt` | `a2214350aa6d213b628f2303332906e30c185f183959dc8c0f7b5027eebbf3e5` |
| `n34_f208.txt` | `fdee09cda436b896190a2fbe4e4d3934ef8ba19703fbb399ea7e770710132e27` |

## Sources and credit

- The two bundled parent files are byte-identical copies of the order-32 and order-34 coordinates contributed by `siddsg7` to Unsolved Science in [PR #3647](https://github.com/Okidoki9903/unsolved-science/pull/3647), pinned to [commit b177696](https://github.com/siddsg7/unsolved-science/commit/b177696839f735db66337d4e85edbfed6aee3f0f). The sources are [n32.txt](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/submissions/solutions/MATH-10170/artifacts/siddsg7-expanded-cubes/n32.txt) and [n34.txt](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/submissions/solutions/MATH-10170/artifacts/siddsg7-expanded-cubes/n34.txt). The parent filenames were changed and the coordinates were preserved. The two new witnesses are adapted from the parents by the construction above. The repository's [data license](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/LICENSE-DATA) is [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
- PR #3647 traces its parent chain to the order-26 packing in Östergård and Pöllänen's [New Results on Tripod Packings](https://doi.org/10.1007/s00454-018-0012-2) and its [Zenodo dataset](https://doi.org/10.5281/zenodo.1230276). The earlier coordinate-level merge construction for order 20 is credited to `aghilliotti` in [PR #549](https://github.com/Okidoki9903/unsolved-science/pull/549).
- Submission by `flash631`, with assistance from Codex and a Python search.

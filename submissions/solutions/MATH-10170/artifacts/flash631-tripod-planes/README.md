# Tripod packings for cube sides 19, 22, 31, and 34

These integer coordinates give four finite lower bounds on `f(n)`, the largest number of disjoint tripods with centers in the integer cube `[0, n)^3`.

| Cube side | Comparison source | Prior count | Verified count | Pairs checked | Occupied cells checked |
| ---: | --- | ---: | ---: | ---: | ---: |
| 19 | Table 1 | 87 | 88 | 3,828 | 4,840 |
| 22 | Table 1 | 110 | 111 | 6,105 | 7,104 |
| 31 | PR #3647 | 175 | 184 | 16,836 | 16,744 |
| 34 | PR #3647 | 202 | 208 | 21,528 | 20,800 |

The comparisons for orders 19 and 22 use Table 1 of Östergård and Pöllänen. The comparisons for orders 31 and 34 use the coordinate witnesses in PR #3647. [Published table](https://doi.org/10.1007/s00454-018-0012-2) · [PR #3647](https://github.com/Okidoki9903/unsolved-science/pull/3647)

## Check the coordinates

Run these commands in this directory with Python 3. They use the standard library and work offline.

```sh
python3 -B verify.py 19 n19_f88.txt --expected-size 88 --baseline 87
python3 -B verify.py 22 n22_f111.txt --expected-size 111 --baseline 110
python3 -B verify.py 31 n31_f184.txt --expected-size 184 --baseline 175
python3 -B verify.py 34 n34_f208.txt --expected-size 208 --baseline 202
```

Each nonempty line in a witness gives one center as three integers. For a center `p`, the verifier enumerates the cells `p + t e_i` for the three positive coordinate unit vectors `e_i` and all integers `0 <= t < n`. This gives `3n - 2` distinct cells per tripod, counting the common center once. The arms may extend past the center cube. If infinite positive arms meet, a common cell exists at the later center for parallel arms or at coordinates from the centers for perpendicular arms. These coordinates are in `[0, n)^3`, so a length-`n` prefix captures a collision whenever one exists.

The verifier also checks that all centers are distinct and in `[0, n)^3`. Separately from the cell enumeration, it checks all pairs using the 2-comparability criterion of [Östergård and Pöllänen](https://doi.org/10.1007/s00454-018-0012-2). Two centers are compatible when at least two corresponding coordinates increase strictly in the same direction. Both checks must pass.

## Reduction and construction

Fix one coordinate at level `k` and remove the centers at that level. Call the two remaining coordinates `u` and `v`. Consider a retained center with fixed coordinate below `k`. If it shares the candidate's `u`, 2-comparability requires the candidate's `v` to be greater. If it shares the candidate's `v`, the analogous requirement holds for `u`. A retained center above `k` gives strict upper bounds under the same conditions. A center that shares neither free coordinate needs no additional bound because all three comparisons are strict and two must point in the same direction.

Intersect the upper and lower bounds to get the legal candidates. Any two centers on the plane already share the fixed coordinate. They are compatible exactly when both free coordinates increase strictly after ordering by `u`. A largest legal replacement is therefore a longest strictly increasing chain of the legal `(u, v)` pairs. The implementation queries the best previous chain with a smaller `v`, and defers updates until it finishes all candidates with the same `u`. This enforces both strict inequalities. Integer seed-derived weights break equal-length ties. The score for one extra center exceeds any possible sum of the tie weights.

The four starts build on verified parent packings. The replay lists all deleted and added coordinates. [reproduce.py](reproduce.py)

- **Order 19.** Start from the 95-center order-20 packing in PR #549. Merge levels 3 and 4, 9 and 10, and 18 and 19 on the respective axes. A merge with lower level `k` reduces each coordinate above `k` by one. Omit nine original centers that cover every conflicting pair in the compressed coordinates, leaving an 86-center start. [Parent construction](https://github.com/Okidoki9903/unsolved-science/pull/549)
- **Order 22.** Start from the published 121-center `<r,o>` matrix of order 23. Discard every center with first coordinate 2, second coordinate 13, or third coordinate 9. Shift down the coordinates above each removed level. This preserves every strict coordinate comparison among the 110 surviving centers. [Parent dataset](https://doi.org/10.5281/zenodo.1230276)
- **Order 31.** Start from the 186-center order-32 parent. Merge adjacent levels 9 and 10 on the first axis, 27 and 28 on the second, and 29 and 30 on the third. Remove ten centers across the merges. Then replace two centers with three to obtain the 177-center start. [Parent construction](https://github.com/Okidoki9903/unsolved-science/pull/3647)
- **Order 34.** Replace four centers in the 202-center parent with five to obtain the 203-center start. [Parent construction](https://github.com/Okidoki9903/unsolved-science/pull/3647)

The search visits all `3n` planes in seeded order per sweep. Equal-size replacements can change the legal choices in subsequent planes. Each later restart can remove a few centers from one plane and skip that plane in the first sweep. Each replacement is optimal with its outside centers fixed. The full sequence of replacements is a heuristic for finding large packings.

| Cube side | Seed | Restarts | Sweeps per restart | Maximum centers removed in a perturbation |
| ---: | ---: | ---: | ---: | ---: |
| 19 | 89344 | 6 | 40 | 8 |
| 22 | 62370 | 3 | 25 | 6 |
| 31 | 10201 | 8 | 60 | 8 |
| 34 | 10204 | 2 | 60 | 8 |

Run the offline replay and the small brute-force controls from this directory. The replay checks the parent and intermediate digests, verifies the packings, and compares the rebuilt witnesses byte for byte. This was tested with Python 3.12.

```sh
python3 -B reproduce.py
python3 -B reproduce.py --self-test
```

| File | SHA-256 |
| --- | --- |
| `n19_f88.txt` | `2774dc245bf9fb27173b10ea1dab3510ee87e5e7b1013f45202dafb6f79a4fbd` |
| `n22_f111.txt` | `0be6010b5bc1610f50fbaabaf6c53220978db4eb43612250249803bb5c256655` |
| `n31_f184.txt` | `a2214350aa6d213b628f2303332906e30c185f183959dc8c0f7b5027eebbf3e5` |
| `n34_f208.txt` | `fdee09cda436b896190a2fbe4e4d3934ef8ba19703fbb399ea7e770710132e27` |

## Sources and credit

- `parent_n20_f95.txt` is a renamed, byte-identical copy of the order-20 witness that `aghilliotti` contributed to Unsolved Science in PR #549. The order-19 witness adapts those coordinates. [PR #549](https://github.com/Okidoki9903/unsolved-science/pull/549) · [Pinned coordinates](https://github.com/Okidoki9903/unsolved-science/blob/b231a40392d075b91d40dd7efcff91d44e111b7e/submissions/solutions/MATH-10170/artifacts/aghilliotti-tripod-layer-merge/n20_f95.txt) · [Data license](https://github.com/Okidoki9903/unsolved-science/blob/b231a40392d075b91d40dd7efcff91d44e111b7e/LICENSE-DATA)
- `parent_n23_f121.txt` transcribes the order-23 matrix in the `<r,o>` section of Östergård and Pöllänen's `matrices.txt`, SHA-256 `9fa26b9a1120afd6b4baa7d75a5c2dc9d001f2315027ab82d4ae7d5a4a8cc99a`. A nonempty matrix cell gives the center `(row, column, value)` with zero-based row and column and a base-36 symbol for the value. The order-22 witness adapts those coordinates. [Zenodo dataset](https://doi.org/10.5281/zenodo.1230276) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
- `parent_n32_f186.txt` and `parent_n34_f202.txt` are renamed, byte-identical copies of the coordinates that `siddsg7` contributed to Unsolved Science in PR #3647. That PR traces its parent chain to the order-26 coordinates in the same Zenodo dataset. The order-31 and order-34 witnesses adapt those coordinates. [PR #3647](https://github.com/Okidoki9903/unsolved-science/pull/3647) · [Pinned order-32 coordinates](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/submissions/solutions/MATH-10170/artifacts/siddsg7-expanded-cubes/n32.txt) · [Pinned order-34 coordinates](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/submissions/solutions/MATH-10170/artifacts/siddsg7-expanded-cubes/n34.txt) · [Data license](https://github.com/siddsg7/unsolved-science/blob/b177696839f735db66337d4e85edbfed6aee3f0f/LICENSE-DATA)
- Submission by `flash631`, with assistance from Codex and a Python search.

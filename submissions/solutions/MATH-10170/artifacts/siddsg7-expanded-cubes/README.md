# Tripod packing witnesses for orders 27–35

These nine explicit sets of integer centers prove lower bounds for the unrestricted tripod packing function \(f(n)\). The constructions extend the order-26 packing of Östergård and Pöllänen. Each exceeds the baseline obtained by taking sums and products of verified packings through order 26. [Östergård and Pöllänen, Table 1](https://doi.org/10.1007/s00454-018-0012-2) · [Published packing data](https://doi.org/10.5281/zenodo.1230276)

| Cube order | Sum-and-product baseline | Verified centers |
| ---: | ---: | ---: |
| 27 | 145 | 148 |
| 28 | 152 | 156 |
| 29 | 153 | 161 |
| 30 | 160 | 169 |
| 31 | 161 | 175 |
| 32 | 184 | 186 |
| 33 | 190 | 194 |
| 34 | 191 | 202 |
| 35 | 209 | 211 |

The baseline starts with the paper's Table 1 and uses the repository's updated order-20 packing of 95. Two certified configurations can be placed in disjoint diagonal subcubes to add their sizes and counts. For a product construction on sides \(a,b\), use centers \(b p+q\) with \(p\) in the order-\(a\) packing and \(q\) in the order-\(b\) packing. If two coarse centers differ, two strictly ordered coarse coordinates keep their order after refinement. If the coarse centers coincide, the fine coordinates alone certify compatibility. The script recursively takes the best bound obtained by these two operations from the stated inputs. The baseline is specific to those operations and inputs. The certified packing sizes are lower bounds on the optimum.

## Construction

Start with the published 144-center order-26 matrix in symmetry group `⟨r,op⟩`. Embed it one order larger by inserting a coordinate level on each axis. The search constructs a collision graph of all candidate centers in the larger cube. At each step it chooses a candidate with one, two, or three conflicts with the current packing, removes its conflicting centers, adds it, and greedily fills available positions. The included seeds and iteration counts give the witnesses in the table. For the order-33 search the chain uses the earlier 183-center order-32 intermediate, which the replay rebuilds before running the separate 186-center order-32 search. The order-26 text file is a coordinate transcription of the original CC BY 4.0 dataset. Its source `matrices.txt` has SHA-256 `9fa26b9a1120afd6b4baa7d75a5c2dc9d001f2315027ab82d4ae7d5a4a8cc99a`. [Dataset and license](https://doi.org/10.5281/zenodo.1230276)

## Exact verification

For each pair of different centers, the first check requires at least two corresponding coordinates to be strictly ordered in the same direction. This is the compatibility condition for the three positive coordinate rays. Independently, the second check generates all \(3n-2\) occupied unit cells of each length-\(n\) tripod and checks their disjointness. Any shared cell of two infinite tripods with centers in the order-\(n\) cube has a witness within length \(n\): parallel arms first meet at the later center, and perpendicular arms meet at coordinates supplied by the two centers. Thus the finite-cell check also suffices for the infinite-ray version. `results.json` records the witness digests and occupied-cell totals.

Run `python3 verify.py` to check the nine witnesses and the original seed with the Python standard library. Run `python3 reproduce.py` with a C++17 compiler to replay the search and compare the exact witness files. Neither check requires network access. The packing sizes follow from the witness checks regardless of search behavior. The asymptotic exponent remains open. [Asymptotic lower bounds of Gowers and Long](https://arxiv.org/abs/1609.08688)

# CS-0001 · Unrestricted one-product lifts for six binary schemes

An exhaustive exact computation rules out every modulo-4 repair consisting of the original 47 terms plus one extra rank-one term that vanishes modulo 2, for six published decompositions of 4×4 matrix multiplication. This removes the restriction to sparse and previously occurring masks from the earlier search.

The stronger result holds in all three tensor modes. For every nonzero 16-bit factor \(a\), there is no repair whose extra contribution divided by two has the form \(a\otimes M\) in that mode, even for an arbitrary binary \(16\times16\) matrix \(M\). The search eliminated **1,179,630 first-factor cases**, covering 65,535 factors in each of three modes for each of six schemes. None reached the subsequent rank-one test. As a result, any repair retaining the 47 base terms modulo 2 and adding even products would need to span at least two dimensions in every mode.

| Decomposition | Number of modes checked | Nonzero factors checked per mode | Cases passing the arbitrary-matrix relaxation |
|---|---:|---:|---:|
| AT47 | 3 | 65,535 | 0 |
| KM47 | 3 | 65,535 | 0 |
| C3 | 3 | 65,535 | 0 |
| C4 | 3 | 65,535 | 0 |
| C5 | 3 | 65,535 | 0 |
| Gamma47 | 3 | 65,535 | 0 |

## Exact test

Let the archived binary factors be \((u_r,v_r,w_r)\) and let \(T\) be the matrix-multiplication tensor. The degree-one correction terms in a lift to modulo 4 span the image of a binary linear map \(J\). Its columns correspond to corrections of the form \(u_r + 2x_r\), \(v_r + 2y_r\) or \(w_r + 2z_r\). The residual is \(d=(T-\sum_r u_r\otimes v_r\otimes w_r)/2\bmod 2\). An additional tensor \(2F\) can repair the scheme exactly when \(d+F\) lies in the image of \(J\).

For every published representative, the emitter verifies 1,979 linear relations that annihilate the image of \(J\), with the right-hand sides obtained by applying them to \(d\). Fixing one mode to a factor \(a\) leaves a binary linear system in the 256 entries of \(M\). The checker enumerates the masks by Gray code and uses Gaussian elimination with exact binary arithmetic. A factor of zero cannot help because the original residual has a nonzero right-hand side.

An extra rank-one term that reduces to zero modulo 2 has at least one all-even factor. Its contribution modulo 4 is twice a binary rank-one tensor and is therefore covered by the search. The same reasoning applies to any sum of even terms sharing one common binary factor. The proof leaves other reductions of a 48-term algorithm and independent 48-term constructions open.

## Reproduce

Run with Python 3.11 or newer and a C++17 compiler. There are no third-party software requirements.

```sh
python run_checks.py . --jobs 2
```

The script checks a satisfiable toy input in every tensor orientation and reproduces the saved output. A separate native-XOR SAT encoding found the rank-one rescue unsatisfiable for AT47, KM47, C3 and C5 within the time limit. Two SAT runs timed out. The exhaustive linear test establishes all six results independently of those SAT runs.

The five text inputs come from Tejasvi Singh Tomar’s v2.0 archive. Gamma47 is a format-only conversion of Nadim F. Zaru’s published JSON. [Tomar’s paper](https://hexagonmath.org/2611.00375v2) · [Pinned scheme archive](https://zenodo.org/records/23652770) · [Gamma47 source](https://github.com/big-brain-zaru/FastMatrixF2/blob/5fd32f680acf2a7708ea6a2d40d10f7e7537957c/results/records/gamma47_B_rank47.json) · [Prior Hensel-lifting work](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers23f.pdf)

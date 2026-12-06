# A 350-cell improvement to the Erdős minimum-overlap bound

Adjusting 350 of the 301,056 heights in J. P. Samar’s construction gives the upper bound

```text
5732943707163289800862436075684109959 / 15052800000000000000000000000000000000
= 0.38085563530793538749351855307212677767591411564625850…
```

Samar’s input gives exactly `45863549657311634054951521347561961 / 120422400000000000000000000000000000`. The decrease is `110742667750682126855861 / 2508800000000000000000000000000000000`, approximately 4.41417 × 10⁻¹⁴. This compares two explicit witnesses. The optimal value remains open. [Samar’s construction](https://github.com/jsamar/erdos-min-overlap-record/blob/5cd7386e2bc0f1e9729e5ac0a41319918dd1e51d/c1b_301056/construction.json) · [Samar’s submitted bound](https://github.com/teorth/optimizationproblems/pull/494)

## Why the finite check proves the bound

Write `N = 301056` and `D = 10^16`. On cell `i` of a uniform partition of [0,2), set `f = q[i]/D` and `g = 1-f`. Extend both functions by zero outside [0,2). Each integer height lies between zero and D, and `2 sum(q) = N D`, so the integral of f is one. The step-function formulation gives an upper bound for the asymptotic discrete minimum-overlap problem. [Definition of the constant](https://teorth.github.io/optimizationproblems/constants/1b.html) · [Haugland, *The minimum overlap problem revisited*](https://arxiv.org/abs/1609.08000)

For a grid shift `x = 2s/N`, the integral of `f(t) g(t+x)` equals `2 C(s)/(N D²)`, where

```text
C(s) = sum q[i] (D - q[i+s]) over 0 <= i < N and 0 <= i+s < N.
```

Between grid shifts s and s+1, each first cell overlaps the two corresponding translated cells in proportions 1−u and u for 0≤u≤1. The integral there is the same convex combination of the two endpoint integrals. It vanishes at and beyond shifts ±N. Checking the 602,111 signed shifts from 1−N to N−1 therefore checks the maximum over all real translations. Our convention places the parent’s unique maximum at s=−55,072. The edited witness has a unique maximum at s=−94,272, where `C(s) = 5732943707163289800862436075684109959`.

## Reproduce the result

Run these commands in this directory with Python 3. The input is pinned to a specific public commit. The checker verifies the SHA-256 digest before reading it.

```sh
curl -fLsS https://raw.githubusercontent.com/jsamar/erdos-min-overlap-record/5cd7386e2bc0f1e9729e5ac0a41319918dd1e51d/c1b_301056/construction.json -o parent.json
python3 -I -O check_exact.py parent.json
```

`edits.json` lists zero-based indices and signed integer height changes. The standard-library checker reconstructs both witnesses and scores every shift by a single integer product per witness, using a positional base larger than every correlation coefficient. It checks the maximizing shift by a direct dot product.

A second implementation uses four prime moduli, number-theoretic transforms and Chinese remaindering. It checks that the modulus product exceeds `D sum(q)`, an upper bound on every coefficient. Build with Clang or GCC supporting unsigned 128-bit integers.

```sh
c++ -O3 -std=c++17 overlap_ntt.cpp -o overlap_ntt
python3 verify_overlap.py parent.json --binary ./overlap_ntt
python3 verify_overlap.py parent.json edits.json --binary ./overlap_ntt
```

## Search

The optional search chooses 350 interior heights with random seed 26 and solves linear programs for simultaneous changes that preserve the total mass. It adds violated shift constraints after checking the actual quadratic overlap change. Each step is at most 8 × 10⁻⁹ in normalized height before integer rounding and mass correction. On Python 3.12 with NumPy 2.5.5 and SciPy 1.18.1, the following reproduced all 350 published edits. Both verifiers use only the integer witness.

```sh
OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python3 search_sparse.py parent.json > regenerated.json
python3 -c "import json; a=json.load(open('regenerated.json')); b=json.load(open('edits.json')); print(a['changes'] == b['changes'])"
```

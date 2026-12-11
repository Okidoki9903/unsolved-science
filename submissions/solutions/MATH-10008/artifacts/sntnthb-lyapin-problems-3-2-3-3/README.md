# Disproof of Lyapin's Notebook Problems 3.2 and 3.3 (S. Kublanovsky)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the complete negative resolution of **Problems 3.2 and 3.3** (posed by **S. Kublanovsky**) from *The Lyapin's Notebook: a collection of unsolved problems in Semigroup Theory* (`arXiv:2604.04763`, April 2026, Section 3 *Endomorphisms*; continuation of *The Sverdlovsk Notebook*, `MATH-10008`).

## Problem Statements (Verbatim, Section 3)

For a class $K$ of semigroups, its **endomorphic function** $`f_K(n)`$ is the minimal number of endomorphisms among all finite semigroups in $K$ having at least $n$ elements; $K$ is **endomorphic** if $`f_K(n)`$ is unbounded.

> **Problem 3.2 (S. Kublanovsky).** Is it true that for every variety of commutative semigroups its endomorphic function is identical?
>
> **Problem 3.3 (S. Kublanovsky).** Is it true that for any endomorphic variety of semigroups its endomorphic function is identical?

## Main Result

**Answer: NO for both Problem 3.2 and Problem 3.3**, under every mathematical reading of "identical" (identity function $`f_K(n) = n`$, uniformity $`f_{K_1} = f_{K_2}`$ across varieties, or asymptotic equivalence):
1. **Zero-semigroup variety $`\mathcal{Z} = [xy = zw]`$** (commutative, endomorphic): exact endomorphic function $`f_{\mathcal{Z}}(n) = n^{n-1}`$ for all $n \ge 1$ (`zeroVariety_endomorphicFn`, `zeroVariety_isEndomorphic`), refuting $`f_K(n) = n`$ at $n = 3$ ($`f_{\mathcal{Z}}(3) = 9 \neq 3`$, `lyapin_3_2_and_3_3_disproof_readingA`).
2. **Semilattice variety $`\mathcal{SL} = [x^2 = x, xy = yx]`$** (commutative): $`f_{\mathcal{SL}}(2) = 3 \neq 2 = f_{\mathcal{Z}}(2)`$ (`lyapin_3_2_disproof_readingB_SL`), refuting uniformity for Problem 3.2 already at $n = 2$.
3. **All commutative semigroups $`\mathbf{Comm} = [xy = yx]`$**: cyclic groups $`C_n`$ give $`f_{\mathbf{Comm}}(n) \le n < n^{n-1} = f_{\mathcal{Z}}(n)`$ for all $n \ge 3$ (`lyapin_3_2_disproof_readingB_Comm`), giving a super-exponential separation.
4. **Left-zero variety $`\mathcal{L} = [xy = x]`$** (endomorphic): exact endomorphic function $`f_{\mathcal{L}}(n) = n^n > n^{n-1} = f_{\mathcal{Z}}(n)`$ for all $n \ge 2$ (`lyapin_3_3_disproof_readingB`), refuting uniformity for Problem 3.3.

## Repository Contents

- `LyapinProblems3_2_3_3.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 788 lines) formalization from finite-cardinality bijections through all four main disproof theorems; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking brute-force endomorphism counts and static hygiene.
- `REPORT.md` — Full mathematical exposition, literature audit, proof, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean LyapinProblems3_2_3_3.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

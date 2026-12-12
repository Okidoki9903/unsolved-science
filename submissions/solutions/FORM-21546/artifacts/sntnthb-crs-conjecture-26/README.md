# Complete Proof of Cvetković–Rowlinson–Simić Conjecture 26 (2007)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) unconditional proof — including the full equality characterization — of **Conjecture 26** from Dragoš Cvetković, Peter Rowlinson, and Slobodan K. Simić, *"Eigenvalue bounds for the signless Laplacian"*, *Publications de l'Institut Mathématique (Beograd)*, Nouvelle Série, tome **81(95)** (2007), pp. 11–27:

> **Conjecture 26.** For any connected graph $G$ of order $n \ge 4$ with independence number $\alpha$,
>
> $$
> q_1(G) + q_n(G) + 2\alpha \le 3n - 2
> $$
>
> with equality if and only if $G$ is a complete split graph $\mathrm{CS}(n, n - \alpha)$, where $`q_1(G)`$ and $`q_n(G)`$ are the largest and smallest eigenvalues of the signless Laplacian $Q(G) = D(G) + A(G)$.

## Main Results

1. **Inequality (`Conjecture26.conjecture26_ineq`):** Embedding $G$ as a spanning subgraph of the complete split graph $H = \mathrm{CS}(n, n - \alpha)$ induced by a maximum independent set $I$ of size $\alpha$, signless Laplacian quadratic-form monotonicity $x^T Q(G) x \le x^T Q(H) x$ combined with exact sum-of-squares bounds $`\lambda_- \|x\|^2 \le x^T Q(H) x \le \lambda_+ \|x\|^2`$ (where $`\lambda_\pm = \frac{1}{2}(3n - 2\alpha - 2 \pm \sqrt{(n-2)^2 + 4\alpha(n-\alpha)})`$, $`\lambda_+ + \lambda_- = 3n - 2\alpha - 2`$) yields $`q_1(G) \le \lambda_+`$ and $`q_n(G) \le \lambda_-`$, hence $`q_1(G) + q_n(G) + 2\alpha \le 3n - 2`$.
2. **Exact Spectrum of Complete Split Graphs (`Conjecture26.completeSplit_has_extreme_eigenvalues`):** Both bounds $`\lambda_+`$ and $`\lambda_-`$ are attained by explicit nonzero eigenvectors of $Q(H)$ uniformly for all $1 \le \alpha \le n - 1$.
3. **Complete Equality Characterization (`Conjecture26.conjecture26_equality_iff`):** Equality holds if and only if $G = \mathrm{CS}(n, n - \alpha)$, proved via the PSD kernel lemma on $`q_1(G) I - Q(G)`$, nonnegativity of $`u = |v_1|`$, connectivity forcing $`u_i > 0`$ everywhere, and strict quadratic-form monotonicity.

## Repository Contents

| File | Description |
|---|---|
| `SignlessLaplacianConjecture26.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 3,865 lines) constructing `RatQ`, Cauchy `Real`, bisection `Real.exists_sqrt`, `SimpleGraph`, and all three main theorems |
| `verify_all.py` | Independent Python 3 (stdlib-only, 224 lines) exhaustively verifying all 27,470 connected labeled graphs of orders $n = 4, 5, 6$, 832 random connected graphs of orders $n = 7 \dots 10$, and exact spectra of $\mathrm{CS}(n, n-\alpha)$ up to $n = 14$ |
| `REPORT.md` | Complete mathematical exposition, literature audit through December 2026, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean SignlessLaplacianConjecture26.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

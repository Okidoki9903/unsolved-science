# Resolution of Problem 14 from Bandura & Skaskiv (2015)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) resolution of **Problem 14** (p. 108) from A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, *Matematychni Studii* **43**(1), 2015, pp. 103–109 (DOI: `10.15330/ms.43.1.103-109`):

> **Problem 14.** For given $`\mathbf{b}_1 \nparallel \mathbf{b}_2`$ construct an entire function with 'planar' zeros of bounded $L$-index in the direction $`\mathbf{b}_1`$ and of unbounded $L$-index in the direction $`\mathbf{b}_2`$.

## Main Results

For arbitrary dimension $n \ge 2$, arbitrary non-parallel nonzero directions $`\mathbf{b}_1, \mathbf{b}_2 \in \mathbb{C}^n \setminus \{0\}`$, and **every** positive function $`L : \mathbb{C}^n \to \mathbb{R}_+`$ (without even requiring continuity or lower bounds on $L$), we construct two explicit genus-$0$ canonical products with planar zeros:

1. **Single-Ray Genus-$0$ Canonical Product (`PlanarZeros.problem14_single_ray_resolution`):**
   Using the Hermitian orthogonal projection $`u_2 \perp \mathbf{b}_1`$ with $`\langle \mathbf{b}_2, u_2 \rangle = |m_2| > 0`$, define $`a^k = 2^{\mathrm{block}(k)} u_2`$ (repeating $`2^j u_2`$ with multiplicity $j$) and

   $$
   \pi(z) = \prod_{k=0}^{\infty} \left(1 - \frac{\langle z, a^k \rangle}{|a^k|^2}\right) = \prod_{j=1}^{\infty} \left(1 - \frac{\langle z, u_2 \rangle}{2^j}\right)^j.
   $$

   Then $\sum |a^k|^{-1} = 2 < \infty$, $\pi$ is entire in every direction, $`N_{\mathbf{b}_1}(\pi, L) = 0`$ (bounded $L$-index in $`\mathbf{b}_1`$), and at $`z^{(M)} = 2^M u_2`$ the slice $`t \mapsto \pi(z^{(M)} + t\mathbf{b}_2)`$ has a zero of exact multiplicity $M$ for every $M \ge 1$, giving $`N_{\mathbf{b}_2}(\pi, L) = +\infty`$ (unbounded $L$-index in $`\mathbf{b}_2`$).

2. **Non-Degenerate Two-Ray Canonical Product (`PlanarZeros.problem14_nonconstant_resolution`):**
   Prepending one orthogonal hyperplane $`\tilde{a}^0 = |m_1| u_1`$ (where $`u_1 \perp \mathbf{b}_2`$, $`\langle \mathbf{b}_1, u_1 \rangle = |m_1| > 0`$) yields

   $$
   \tilde{\pi}(z) = \left(1 - \frac{\langle z, u_1 \rangle}{|m_1|}\right) \pi(z),
   $$

   which is **non-constant in both directions** $`\mathbf{b}_1`$ and $`\mathbf{b}_2`$, satisfies $`N_{\mathbf{b}_1}(\tilde{\pi}, L) \le 1`$ (bounded $L$-index in $`\mathbf{b}_1`$), and satisfies $`N_{\mathbf{b}_2}(\tilde{\pi}, L) = +\infty`$ (unbounded $L$-index in $`\mathbf{b}_2`$) for every positive function $`L : \mathbb{C}^n \to \mathbb{R}_+`$.

## Repository Contents

| File | Description |
|---|---|
| `PlanarZerosBoundedIndex.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 5,336 lines) constructing $\mathbb{Q}$, Cauchy $\mathbb{R}$, $\mathbb{C}$, $\mathbb{C}^n$, $\varepsilon$-$\delta$ complex calculus, genus-$0$ canonical products, and both Problem 14 resolutions |
| `verify_all.py` | Independent Python 3 (stdlib-only) verification of Hermitian projections, telescoping sums, elementary symmetric bounds, Bernoulli cofactor bounds, directional indices, and hygiene |
| `REPORT.md` | Complete mathematical exposition, 2015–Dec 2026 literature audit, and Lean 4 formalization map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean PlanarZerosBoundedIndex.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

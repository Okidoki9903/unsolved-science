# Resolution of Cvetković–Rowlinson–Simić (2007) Conjecture 14 (Upper Bound)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) unconditional proof — including the full equality characterization — of the **Upper Bound of Conjecture 14** from Dragoš Cvetković, Peter Rowlinson, and Slobodan K. Simić, *"Eigenvalue bounds for the signless Laplacian"*, *Publications de l'Institut Mathématique (Beograd)* **81(95)** (2007), pp. 11–27:

> **Conjecture 14 (Upper Bound).** For every connected simple graph $G$ on $n \ge 7$ vertices,
>
> $$
> q_2(G) - \bar{d}(G) \le n - 6 + \frac{8}{n},
> $$
>
> with equality if and only if $`G \cong K_{2, n-2}`$, where $`q_2(G)`$ is the second-largest eigenvalue of the signless Laplacian $Q(G) = D(G) + A(G)$ and $\bar{d}(G) = 2|E(G)|/n$ is the average degree.

## Main Results

1. **Master Analytic Inequality (`CRSConj14.Psi_ge_master`):** For all $n \ge 8$ and all $z \in \mathbf{1}^\perp \setminus \{0\}$, $`\Psi(z) = \sum_{u < v} \min((z_u + z_v)^2, 2\|z\|_2^2 / n) \ge (4 - 8/n)\|z\|_2^2`$, proved over any `LinearOrderedField K` via a universal quartic lower bound and exact degree-4 polynomial positivity.
2. **Upper Bound & Equality Characterization for $n \ge 8$ (`crs_conj14_upper_n_ge_8`, `K2nMinus2_attains`, `crs_conj14_equality_iff_K2nMinus2`):** Every simple graph on $n \ge 8$ vertices satisfies $`\lambda_2 - \bar{d}(G) \le n - 6 + 8/n`$, and for connected graphs on $n \ge 8$` vertices equality holds **if and only if** `$`G \cong K_{2, n-2}`$ (ruling out disconnected $`K_4 \cup K_4`$ at $n = 8$).
3. **Complete Resolution of $n = 7$ (`crs_conj14_upper_n7_m_ge_10` + exact-rational Sylvester inertia):** All $m \ge 10$ cases are proved algebraically in Lean 4 (strict for $m \ge 11$), and all 350 non-isomorphic connected 7-vertex graphs with $6 \le m \le 10$ are exhaustively certified over exact $\mathbb{Q}$ in `verify_all.py` (unique equality at $`K_{2, 5}`$).

## Repository Contents

| File | Description |
|---|---|
| `CRSConjecture14Upper.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 8,246 lines) formalizing `LinearOrderedField`, `SimpleGraph`, `Psi_ge_master`, `crs_conj14_upper_n_ge_8`, `crs_conj14_upper_n7_m_ge_10`, `K2nMinus2_attains`, and `crs_conj14_equality_iff_K2nMinus2` |
| `verify_all.py` | Independent Python 3 (stdlib-only, 397 lines) exact-rational verification of $`K_{2, n-2}`$ ($n = 7 \dots 25$), 4,500-vector checks, and exhaustive exact-rational Sylvester inertia certification of all 350 connected 7-vertex graphs ($6 \le m \le 10$) |
| `REPORT.md` | Complete mathematical exposition, literature audit through December 2026, and formalization summary |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean CRSConjecture14Upper.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

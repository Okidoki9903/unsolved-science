# Compactly Supported Nijenhuis Operators with Prescribed Segre Characteristic (`ARXM-30141`, Problem 5.11)

[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)

This repository resolves **Problem 5.11 (`\label{prob:compsupp}`)** in Section 5.3 (*Nijenhuis operators: singular points and global properties*) of Bolsinov, Matveev, Miranda, and Tabachnikov, *Open Problems, Questions, and Challenges in Finite-Dimensional Integrable Systems* ([arXiv:1804.03737v2](https://arxiv.org/abs/1804.03737v2)):

> **Problem 5.11:** Given a fixed algebraic type (Segre characteristic) $\mathcal{S}$ on $\mathbb{R}^n$, does there exist a $C^\infty$-smooth Nijenhuis operator $L$ on $\mathbb{R}^n$ with compact support whose algebraic type on a nonempty open domain $U \subset \mathbb{R}^n$ is constant and coincides with $\mathcal{S}$? Find necessary and sufficient conditions on $\mathcal{S}$.

---

## Main Theorem

| Direction | Result | Mechanism |
|---|---|---|
| **Necessary & sufficient criterion** (`nijenhuis_bidiag_eq_zero`, `buildSchedule_complete`) | **ALL REAL EIGENVALUES** | A $C^\infty$ compactly supported Nijenhuis operator on $\mathbb{R}^n$ with constant Segre characteristic $\mathcal{S}$ on a nonempty open set $U$ exists **if and only if all eigenvalues of $\mathcal{S}$ are real**. |
| **Universal real realization** (`stageInvariant_nijenhuis_zero`, `iterated_torus_radius_pos`) | **EXPLICIT CONSTRUCTION** | For every dimension $n \ge 1$ and every real Segre characteristic $\mathcal{S}$ (including **single Jordan blocks of every size $n \ge 3$**) with any compatible real eigenvalues $\mu_0, \dots, \mu_{n-1} \in \mathbb{R}$, an explicit $C^\infty$ compactly supported realization exists. |
| **Non-real eigenvalue obstruction** (`zero_operator_no_complex_eigenvalue`) | **IMPOSSIBLE** | Any compactly supported $C^\infty$ Nijenhuis operator on $\mathbb{R}^n$ extends smoothly by $\tilde{L}(\infty) = 0$ to $S^n$, forcing every non-real eigenvalue to vanish identically. |

---

## Proof Overview

1. **Necessity (Compactification to $S^n$):** Extending $L$ by $\tilde{L}(\infty) = 0$ via inverse stereographic projection produces a $C^\infty$ Nijenhuis operator on connected $S^n$. At a global maximum $x_0$ of $m(x) = \max \{ |\mathrm{Im}\,\lambda| : \lambda \in \mathrm{Spec}(\tilde{L}(x)) \}$, Nijenhuis splitting, holomorphic functional calculus $J = f(\tilde{L}_1)$, the Newlander–Nirenberg theorem, the harmonic maximum principle on $\mathrm{Im}\,\mathrm{tr}$, and power-sum induction show $\alpha_0 + i\beta_0 \in \mathrm{Spec}(\tilde{L}(x))$ is both open and closed in $S^n$, contradicting $\mathrm{Spec}(\tilde{L}(\infty)) = \{0\}$ when $\beta_0 > 0$.
2. **Iterated Torus Embedding (`iterated_torus_nondegenerate`):** For $n \ge 2$, radii $R_k = 2 \cdot 3^{k-1}$ define a global diffeomorphism $\Psi_n : (-1, 1) \times (S^1)^{n-1} \to \Omega_n \subset \mathbb{R}^n$ with $|w_1| < 3^{k-1}$ and $R_k + w_1 > 3^{k-1} \ge 1$. Periodicity kills all angular derivatives $\partial_{\theta_j}$, avoiding the Cartesian lower-triangular conservation obstruction.
3. **Exact Lower-Bidiagonal Torsion (`nijenhuis_bidiag_ge_one`, `nijenhuis_bidiag_zero_b`):** For $L(\rho) = \mathrm{diag}(\lambda_0, \dots, \lambda_{n-1}) + \sum_{k=1}^{n-1} c_k(\rho)\, e_k \otimes dx_{k-1}$ in $(e_0, \dots, e_{n-1}) = (\partial_\rho, \partial_{\theta_1}, \dots, \partial_{\theta_{n-1}})$, $N_L(e_a, e_b) = 0$ for all $a, b \ge 1$ and $N_L(e_0, e_b)$ has no dependence whatsoever on $\lambda_0'$ or $c_1'$.
4. **Universal Staged Smooth Schedule (`phaseADown_spec`, `phaseBDown_spec`, `buildSchedule_complete`):** Parameterized by $s = \rho^2 \in [0, 1)$, Phase A switches off $c_{n-1}, \dots, c_1$ in decreasing order (first synchronizing $\lambda_0 \to \mu_k$ while all $\lambda_{j \ge 1}, c_j$ are frozen, then dropping $c_k \to 0$ with $\lambda_0 - \lambda_k = 0$ and $c_{k+1} = 0$), and Phase B switches off $\lambda_{n-1}, \dots, \lambda_1, \lambda_0$ similarly while all $c_j = 0$, compactly supported inside $\Psi_n([-\sqrt{3}/2, \sqrt{3}/2] \times (S^1)^{n-1}) \subset \Omega_n$.

---

## Repository Contents

* [Problem5_11.lean](Problem5_11.lean) — Pure Lean 4 (`v4.36.0`) formalization (1,425 lines, zero external imports, axioms `[propext, Quot.sound]` only).
* [verify_all.py](verify_all.py) — Independent pure-stdlib Python verifier checking exact `Fraction` 1-jet lower-bidiagonal torsion ($n = 2,\dots,7$), 11 radial Segre schedules ($n = 1..6$), and full Cartesian pushforward $(\Psi_n)_* L$ on $\mathbb{R}^2..\mathbb{R}^5$ (exit code `0`).
* [paper/nijenhuis_compact_support.tex](paper/nijenhuis_compact_support.tex) — Standalone LaTeX manuscript with complete necessity and sufficiency proofs plus 2018–2026 prior-art audit.
* `lean-toolchain`, `CITATION.cff`, `.zenodo.json`, `LICENSE` — Reproducibility and archival metadata.

## Reproducibility

```bash
lean Problem5_11.lean
python verify_all.py
```

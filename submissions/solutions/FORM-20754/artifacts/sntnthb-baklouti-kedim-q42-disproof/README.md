# Disproof of Question 4.2 of Baklouti & Kedim (2013) in Pure Lean 4

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

## Overview

This repository contains a complete, standalone, pure Lean 4 (`Init`-only) formalization **disproving Question 4.2** of Ali Baklouti and Imed Kedim, *"Open problems in deformation theory of discontinuous groups acting on homogeneous spaces"* (*Int. J. Open Problems Comput. Math.*, Vol. 6, No. 1, March 2013, pp. 115–131, p. 126; catalog ID `FORM-20754`).

> **Question 4.2 (Baklouti & Kedim, 2013, p. 126):** Let $G$ be an exponential Lie group, $H$ a connected Lie subgroup of $G$, and $\Gamma$ a non-trivial discontinuous subgroup for $G/H$. Is it true that $\mathcal{R}(\Gamma, G, H)$ admits a locally rigid homomorphism if and only if $G \cong \mathrm{Aff}(\mathbb{R})$ and $H$ is maximal and non-normal in $G$?

While the answer was previously proved positive when $H$ is maximal non-normal (Abdelmoula–Baklouti–Kédim 2012) or when $\Gamma$ is abelian (Baklouti–Kedim 2013), we prove that the answer is **NO** in general by constructing an explicit 4-dimensional (minimum possible dimension) counterexample with a non-abelian cocompact discontinuous subgroup $\Gamma$:

- **Exponential Lie group:** $G = \mathrm{Aff}_0(\mathbb{R}) \times \mathrm{Aff}_0(\mathbb{R})$ ($\dim G = 4$, $G \not\cong \mathrm{Aff}_0(\mathbb{R})$ even as abstract groups).
- **Connected subgroup:** $H = \{((s, 0), (s, 0)) \mid s > 0\} = \exp(\mathbb{R}(E_1 + E_2)) \subset G$ (1-dimensional, neither normal nor maximal in $G$).
- **Discontinuous subgroup:** $\Gamma = \mathbb{Z} \ltimes_A \mathbb{Z}^2$ with $A = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} \in \mathrm{SL}_2(\mathbb{Z})$, embedded via $\iota : \Gamma \hookrightarrow L = \mathrm{SOL} \subset G$ using the golden ratio $\phi = (1 + \sqrt{5})/2$, yielding a compact solvmanifold Clifford–Klein form $\Gamma \backslash G/H$.
- **Local rigidity:** Every homomorphism $\rho \in \mathrm{Hom}(\Gamma, G)$ in the explicit open neighborhood $U = \{ b_1(\rho_1) > 0,\; a_0(\rho_1) > 1,\; b_1(\rho_2) > 0,\; a_0(\rho_2) < 1 \}$ of $\iota$ is conjugate to $\iota$ by an explicit element $g \in G$ (with $H^1(\mathfrak{sol}_3, \mathfrak{g}) = 0$).

## Main Formalized Theorems (`DisproofQ42.lean`)

All results are proved in `DisproofQ42.lean` (3,274 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports, zero custom axioms):

| Theorem | Summary | `#print axioms` |
|---|---|---|
| `Form20754.disproof_question_4_2` | Full 9-part disproof over any ordered field $K$ containing $\phi$ (in particular $\mathbb{R}$) | `[propext, Classical.choice, Quot.sound]` |
| `Form20754.disproof_question_4_2_concrete` | Concrete instantiation on `QSqrt5` ($\mathbb{Q}(\sqrt{5})$) constructed from scratch | `[propext, Classical.choice, Quot.sound]` |
| `Form20754.L_acts_properly_on_G_mod_H` | $L = \mathrm{SOL}$ acts freely and properly on $G/H$ | none |
| `Form20754.iota_discrete` | $\iota(\Gamma)$ is discrete in $G$ (explicit isolating box) | `[propext, Classical.choice, Quot.sound]` |
| `Form20754.H_not_maximal` | $H$ is not maximal in $G$ ($H \subsetneq K_1 \subsetneq G$) | none |

## Repository Structure

- `DisproofQ42.lean` — Complete standalone pure Lean 4 (`v4.36.0`) formalization.
- `verify_all.py` — Portable Python 3 stdlib-only exact verification script ($\mathbb{Q}(\sqrt{5})$ arithmetic, $\Gamma$ presentation, discreteness box, 50 exact conjugacy trials, and exact RREF proof of $H^1(\mathfrak{sol}_3, \mathfrak{aff}_2 \times \mathfrak{aff}_2) = 0$).
- `REPORT.md` — Full mathematical report, literature audit through December 2026, and partial progress on Conjecture 4.1.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean DisproofQ42.lean
python3 verify_all.py
```

## License

MIT License. See [LICENSE](LICENSE).

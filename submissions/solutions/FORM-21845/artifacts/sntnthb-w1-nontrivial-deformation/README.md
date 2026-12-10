# Nontrivial Deformation of the Resolved Conifold $W_1$ in Pure Lean 4

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

## Overview

This repository contains a complete, from-scratch, pure Lean 4 (`Init`-only) formalization **resolving Question 10** (and documenting the resolution of **Question 12**) of Edoardo Ballico, Elizabeth Gasparim, and Francisco Rubilar, *"20 Open questions about deformations of compactifiable manifolds"* (`arXiv:2004.11299`, *São Paulo J. Math. Sci.* **15** (2021), 661–681; catalog ID `FORM-21845`).

> **Question 10 (`arXiv:2004.11299`, p. 16):** Decide whether there exist nontrivial deformations of $W_1 = \mathrm{Tot}(\mathcal{O}_{\mathbb{P}^1}(-1) \oplus \mathcal{O}_{\mathbb{P}^1}(-1))$. Note that [GKRS] proved that $W_1$ is formally rigid.

**Answer: YES.** Using the fiberwise Fubini–Study Hermitian norm squared $\rho(z, u_1, u_2) = (1 + |z|^2)(|u_1|^2 + |u_2|^2) = (1 + |w|^2)(|v_1|^2 + |v_2|^2)$ on $W_1$, the open subset

$$
\widetilde{\mathcal{W}} = \{(p, t) \in W_1 \times \mathbb{C} : |t|^2 \rho(p) < 1\}, \qquad \pi(p, t) = t
$$

is a globally $C^\infty$-trivial holomorphic deformation of $W_1$ over $\mathbb{C}$ (via explicit inverse fiberwise radial diffeomorphisms $\Phi$ and $\Psi$, proved $C^\infty$ of all orders $k \in \mathbb{N}$ in $\mathbb{R}^8$) with central fiber $\pi^{-1}(0) \cong W_1$, such that **every fiber $X_t = \pi^{-1}(t)$ ($t \neq 0$) admits no surjective holomorphic map from $W_1$** (in particular $X_t \not\cong W_1$): every bounded holomorphic function on $W_1$ is constant by Liouville's Theorem, whereas $g(z, u_1, u_2) = u_1 = w v_1$ is a nonconstant bounded holomorphic function on $X_t$ ($|g(p)| < |t|^{-1}$).

## Self-Contained Lean 4 Formalization (`W1NontrivialDeformation.lean`)

`W1NontrivialDeformation.lean` (7,937 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports, zero custom axioms) builds every analytic and geometric ingredient from first principles:

- Exact rationals `Q`, Cauchy reals `Real`, Dedekind completeness, `Real.sqrt`, EVT, MVT, equispaced Riemann integral, FTC, and Leibniz rule.
- Complex field `C` and a 100% from-scratch proof of **Liouville's Theorem** via rescaled square-contour integrals.
- Multivariable $C^\infty$ smoothness (`SmoothOn` of all orders `k : Nat` on open subsets of $\mathbb{R}^n$).
- Exact quotient construction of $W_1$, global $C^\infty$-triviality of $\widetilde{\mathcal{W}} \to \mathbb{C}$, and main theorem `W1Deformation.question10_W1_nontrivial_deformation` (`#print axioms`: `[propext, choice, Quot.sound]`).

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean W1NontrivialDeformation.lean
python3 verify_all.py
```

## License

MIT License. See [LICENSE](LICENSE).

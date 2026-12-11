# Disproof of Dniester Notebook Problem 2.104 (A. A. Tuganbaev)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the negative resolution of **Problem 2.104** (posed by **A. A. Tuganbaev**) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th ed., 1993; English translation, 2006; `MATH-10009`).

## Problem Statement (Verbatim)

> **2.104 (A. A. Tuganbaev).** Can every right Noetherian ring with a distributive lattice of right ideals be decomposed as a direct sum of a right Artinian ring and a semiprime ring?

## Main Result

**Answer: NO** (`Dniester2104.dniester_2_104_disproved`) — disproved for both external ring-product decompositions and internal direct-sum decompositions into two-sided ideals.

### Explicit Counterexample (Twisted Trivial Extension $R = V \ltimes K$)
Let $`P = \mathbb{F}_2[t_0, t_1, t_2, \dots]`$ be the multivariate polynomial ring over $`\mathbb{F}_2`$, $K = \operatorname{Frac}(P)$ its field of fractions, and $`V = \{a/b \in K : a = 0 \lor v_{t_0}(b) \le v_{t_0}(a)\}`$ the $`t_0`$-adic discrete valuation ring inside $K$. Equip $K$ with:
- the natural inclusion $\rho : V \hookrightarrow K$ (injective ring homomorphism), and
- the residue-and-shift map $\pi : V \twoheadrightarrow K$ setting $`t_0 = 0`$ and shifting $`t_{i+1} \mapsto t_i`$ (surjective ring homomorphism).

Define $R = V \times K$ with multiplication $(f, a) \cdot (g, b) = (fg, \rho(f) b + a \pi(g))$. Every right ideal of $R$ is one of
$$0 \subsetneq N = \{0\} \times K \subsetneq \cdots \subsetneq t_0^2 V \times K \subsetneq t_0 V \times K \subsetneq V \times K = R.$$
Therefore $R$ is:
1. a **right chain ring** (hence has a **distributive lattice of right ideals**),
2. **right Noetherian** (right ideals have order type $1 + 1 + \omega^*$),
3. **not right Artinian** ($`t_0^n V \times K`$ is an infinite strictly descending chain),
4. **not semiprime** ($N$ is a nonzero two-sided ideal with $N^2 = 0$, and $(0, 1) \cdot r \cdot (0, 1) = 0$ for all $r \in R$),
5. **directly indecomposable**, ruling out any external or internal direct-sum decomposition into a right Artinian ring and a semiprime ring.

## Repository Contents

- `Dniester2104.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 3,101 lines) formalization from multivariate polynomials over $`\mathbb{F}_2`$ and the DVR $V$ through `Dniester2104.dniester_2_104_disproved`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking ring axioms, ideal classification, static hygiene, and Lean 4 compilation.
- `REPORT.md` — Full mathematical exposition, literature audit, proof, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester2104.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

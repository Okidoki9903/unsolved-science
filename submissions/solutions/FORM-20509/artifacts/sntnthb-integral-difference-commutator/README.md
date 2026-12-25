# FORM-20509: Non-Existence of Commuting Linear Differential Operators for Integral-Difference Operators $K\sb \varphi$

## Overview

This directory contains a complete, machine-checked negative resolution of the **commuting differential operator open problem** posed in:

> Yuri B. Melnikov, *"Spectral analysis for a class of integral-difference operators: known facts, new results, and open problems"*, *Discrete Dynamics in Nature and Society* **2004**:1 (2004), 221–249. DOI: `10.1155/S1026022604401022`.

For the integral-difference collision operator

$$
(K\sb \varphi u)(x) = \int\sb I \frac{u(x)\varphi(s) - u(s)\varphi(x)}{|x - s|}\,ds,
$$

Melnikov proved that when $\varphi$ is constant on $[-1, 1]$, $K\sb 0$ commutes with the Legendre second-order differential operator $L\sb {\mathrm{Leg}} = (x^2 - 1)\partial\sb x^2 + 2x\partial\sb x$, and asked in Section 5 (p. 247) whether a commuting differential or pseudodifferential operator exists for some other equilibrium distribution $\varphi$.

**Main Result (Negative Resolution for All Finite-Order Differential Operators):**
For **every** finite order $m \ge 1$, the off-diagonal commutator kernel

$$
\mathcal{C}\sb m(a, \varphi)(x, s) := L\sb x\!\left(\frac{\varphi(x)}{x - s}\right) - \varphi(x)\,L\sb s^\dagger\!\left(\frac{1}{x - s}\right) \qquad (x > s)
$$

of $L = \sum\sb {j=0}^m a\sb j(x)\partial\sb x^j$ with $K\sb \varphi$ (or $\mathscr{K}\sb \varphi$) satisfies the exact leading asymptotic limit

$$
\lim\sb {s \to x^-} (x - s)^m\,\mathcal{C}\sb m(a, \varphi)(x, s) = (-1)^{m-1} m!\,a\sb m(x)\,\varphi'(x).
$$

Consequently:
1. Any commuting linear differential operator of order $m \ge 1$ must satisfy $a\sb m(x)\varphi'(x) = 0$ identically on $I$.
2. If $\varphi$ is non-vanishing and nowhere locally constant on an open interval $I = (p, q)$ (e.g., any non-constant real-analytic equilibrium distribution such as a Gaussian, polynomial, exponential, or rational distribution), then **no non-trivial linear differential operator of any finite order $m \ge 0$ commutes with $K\sb \varphi$ (or $\mathscr{K}\sb \varphi$)**: necessarily $a\sb j \equiv 0$ for all $1 \le j \le m$ and $a\sb 0 \equiv \mathrm{const}$ ($L = c \cdot I$).
3. The non-constancy hypothesis is sharp: when $\varphi \equiv c$ is constant, $\mathcal{C}\sb 2(L\sb {\mathrm{Leg}}, c)(x, s) = 0$ identically for all $x \neq s$.

## Files

- [`IntegralDifferenceNoCommutingDiffOp.lean`](IntegralDifferenceNoCommutingDiffOp.lean) — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 2,898 lines) formalizing the ordered-field $\varepsilon$-$\delta$ calculus from scratch, the exact Leibniz rule for $\partial\sb x^j(\varphi(x)/(x-s))$ and $\partial\sb s^j(a\sb j(s)/(x-s))$, the five main theorems, and a concrete `OrderedField RatQ` witness.
- [`verify_all.py`](verify_all.py) — Portable Python stdlib-only exact-rational (`fractions.Fraction`) verification script checking the leading limit for $m = 1, \dots, 5$, Legendre sharpness, exact polynomial commutation $[L\sb {\mathrm{Leg}}, K\sb 0](x^k) = 0$, and non-commutation for non-constant $\varphi$.
- [`REPORT.md`](REPORT.md) — Complete technical report with verbatim problem statements, December 2026 literature audit, full mathematical proof, scope boundaries, and `#print axioms` record.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean IntegralDifferenceNoCommutingDiffOp.lean
python3 verify_all.py
```

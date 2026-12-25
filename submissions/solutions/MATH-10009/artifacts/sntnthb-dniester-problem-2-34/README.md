# Disproof of Dniester Notebook Problem 2.34 (A. N. Grishkov)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the negative resolution of **Problem 2.34** (posed by **A. N. Grishkov**) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th ed., 1993; English translation, 2006; `MATH-10009`).

## Problem Statement (Verbatim)

> **2.34.** (A. N. Grishkov) Assume that the annihilator of every non-central element of a Lie algebra, which is nilpotent of index 2 over an algebraically closed field, is finite dimensional modulo the center. Prove that the algebra is residually finite dimensional.

## Main Result

**Answer: FALSE** — disproved over **every field $k$ of characteristic $0$** (`Dniester234.dniester_2_34_disproved`), and in particular over **every algebraically closed field of characteristic $0$** (`Dniester234.dniester_2_34_disproved_algClosed`).

### Explicit Counterexample (Wronskian Lie Algebra)
Let $K = k(t)$ be the rational function field over $k$ with formal derivation $D = d/dt$. Endow $L = K \times K$ with the Wronskian Lie bracket
$$[(f_1, w_1), (f_2, w_2)] = \bigl(0,\; f_1 D(f_2) - D(f_1) f_2\bigr).$$
1. $L$ is a non-abelian class-2 nilpotent Lie algebra over $k$ ($[[x, y], z] = 0$, while $[(1, 0), (t, 0)] = (0, 1) \neq (0, 0)$).
2. The center is $Z(L) = \{0\} \times K$, and for every non-central $x \in L \setminus Z(L)$, $`\operatorname{Ann}_L(x) = k \cdot x + Z(L)`$ (dimension $1$ modulo $Z(L)$).
3. Every ideal $I \triangleleft L$ of finite codimension contains $(0, 1) \neq (0, 0)$ (proved via a two-step collapse in the polynomial ideal $`J_0 = \{h \in k[t] \mid \forall q \in k[t], (0, hq) \in I\}`$ using the Leibniz–Wronskian identity $[(f, 0), (fQ, 0)] = (0, f^2 D(Q))$). Hence $L$ is **not** residually finite dimensional.

## Repository Contents

- `Dniester234.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 2,544 lines) formalization from characteristic-$0$ fields, polynomials, and rational functions through `dniester_2_34_disproved` and `dniester_2_34_disproved_algClosed`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking exact Wronskian/Leibniz/collapse identities, static hygiene, and Lean 4 compilation.
- `REPORT.md` — Full mathematical exposition, literature audit, proof, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester234.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

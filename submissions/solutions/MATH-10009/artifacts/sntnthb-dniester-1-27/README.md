# Negative Resolution of Dniester Notebook Problem 1.27 (A. T. Gainov)

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) negative resolution of **Problem 1.27** (A. T. Gainov) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th edition, 1993):

> **Problem 1.27** (A. T. Gainov): *Is it possible to define by a finite number of identities the variety of power-commutative algebras over a field of characteristic 0?*

**Answer: No.** Over **every** field $F$ of characteristic $0$, the variety of power-commutative $F$-algebras cannot be defined by any finite set of polynomial identities.

## Main Results

For every integer $n \ge 2$ and every field $F$ of characteristic $0$ (`CharZeroField F`), we construct an explicit non-associative $F$-algebra $A_n = (\mathcal{T} \to F) \times F$ with multiplication $(a, \alpha) \cdot (b, \gamma) = (\mu_n(a, b), \beta_n(a, b))$, where $\mu_n$ is a commutative binary-tree product truncated at degree $2n$ and $\beta_n$ is a skew-symmetric bilinear form built recursively from linear functionals $D_m, S_m$:

1. **Master Identity (`master_identity`, `beta_x_xx`):** $\beta_n(x, \mu_n(x, v)) = x(\mathrm{leaf})\,\beta_{n-1}(x, L^{\ast}(v))$ when $v(\mathrm{leaf}) = 0$, and $\beta_n(x, \mu_n(x, x)) = 0$.
2. **Degree-$2n$ Power-Commutativity (`An_power_comm_upto`):** For every $a \in A_n$ and every pair of single-variable binary trees $T_1, T_2$ with $\deg(T_1) + \deg(T_2) \le 2n$, $T_1(a) \cdot T_2(a) = T_2(a) \cdot T_1(a)$.
3. **Failure at Degree $2n + 1$ (`An_not_power_comm`):** On the generator $e_1 = (\delta_{\mathrm{leaf}}, 0)$, $\beta_n(P_n(e_1), P_{n+1}(e_1)) = 4 \neq -4 = \beta_n(P_{n+1}(e_1), P_n(e_1))$, since $8 \neq 0$ in characteristic $0$.
4. **No Finite Basis (`dniester_1_27_disproved`):** Via first-principles finite-difference homogeneity extraction (`extract_poly_coeffs`, `inTIdeal_homogPart`), T-ideal truncation (`inTIdeal_G_PC_trunc`), and the free power-commutative algebra `FreePC`, any putative finite basis $B$ of maximum degree $M$ would hold in $A_{M+2}$, contradicting `An_not_power_comm`.

## Repository Contents

| File | Description |
|---|---|
| `Dniester127.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 4,127 lines) formalization of $A_n$, Theorems A–D, T-ideal truncation, `FreePC`, and `dniester_1_27_disproved` |
| `verify_all.py` | Independent Python 3 (stdlib-only) verification of exact rational evaluations of $A_n$ ($n = 2 \dots 6$), hygiene checks, and Lean 4 compilation + axiom audit |
| `REPORT.md` | Complete mathematical exposition, 1969–2026 literature audit, and Lean 4 theorem map |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean Dniester127.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

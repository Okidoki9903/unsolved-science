# Complete Resolution of Smarandache's Unsolved Problem 34 (Case 12) in Pure Lean 4

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

This repository contains a complete, machine-verified resolution of **Unsolved Problem 34, Case (12)** (and a correction to Case 5) from Florentin Smarandache, *"Thirty-Six Unsolved Problems in Number Theory"* (`arXiv:math/0010143`, pp. 30–33; catalog ID `FORM-21610`).

## Problem Statement (Verbatim)

> **UNSOLVED PROBLEM: 34**
> `*Find all real solutions of the equation x^y - ⌊x⌋ = y, where ⌊x⌋ is the greatest integer less than or equal to x.`
>
> *(12) `y = m/n ∈ Q \ Z, m ≠ 1.`*
> `* The author is not able to solve the equation in this case.*`

## Main Result

We completely classify all real solutions $x \in \mathbb{R}$ of $x^{m/n} - \lfloor x \rfloor = m/n$ for every reduced rational exponent $y = m/n \in \mathbb{Q} \setminus \mathbb{Z}$ ($n \ge 2$, $m \neq 0$, $\gcd(|m|, n) = 1$), constructing the real numbers $\mathbb{R}$ (via Cauchy sequences of exact rationals $\mathbb{Q}$), the floor function $\lfloor \cdot \rfloor : \mathbb{R} \to \mathbb{Z}$, and positive $k$-th roots from scratch in pure standalone Lean 4 (`Init`-only, zero external imports).

We also verify that Smarandache's Case (5) ($y = 2$) omitted the third real solution $x = 2$ (alongside $\sqrt{3}$ and $-1$).

## Files

- `SmarandacheP34.lean` — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, 3,509 lines, 0 imports, 0 incomplete proofs, 0 custom axioms).
- `verify_all.py` — Independent stdlib-only Python verification script cross-checking exact integer inequalities and floating-point roots across 758 reduced rational exponents in $\mathbb{Q} \setminus \mathbb{Z}$.
- `REPORT.md` — Full mathematical report, literature audit of the 36 problems, theorem index, and axiom verification.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean SmarandacheP34.lean
python3 verify_all.py
```

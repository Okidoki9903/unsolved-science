# FORM-20394: Complete Proof of Problem 8 (2D Shift Radix System Region)

## Overview

This directory contains a complete, machine-verified proof of **Problem 8** from Shigeki Akiyama's 2009 survey of open problems:

> **Source:** Shigeki Akiyama, *"Finiteness and periodicity of beta expansions – number theoretical and dynamical open problems"*, *Actes des rencontres du C.I.R.M.*, Vol. 1, no. 1 (2009), pp. 3–9. DOI: [10.5802/acirm.2](https://doi.org/10.5802/acirm.2) (Numdam Diamond Open Access).

> **Verbatim Problem 8 (p. 5):**
> "Prove (or disprove) that $\{(x, y) \mid 0 < 2x < y < x + 1\}$ is a SRS region."

**Disjointness from PR `#2386`:** PR `#2386` addresses Problem 13 (*Dynamical Norm Conjecture*, p. 8). This work targets and completely resolves **Problem 8** (p. 5), a strictly disjoint open problem on two-dimensional shift radix systems (SRS).

## Main Result

We **prove affirmatively** that for every $(x, y) \in \mathbb{R}^2$ satisfying $0 < 2x < y < x + 1$, every integer sequence $\{a\sb n\}\sb {n \ge 0}$ defined by the 2D shift radix system recurrence

$$0 \le x a\sb n + y a\sb {n+1} + a\sb {n+2} < 1 \qquad (\forall n \in \mathbb{N})$$

eventually enters the trivial zero cycle $(0, 0) \to (0, 0)$ (i.e., $\exists N \in \mathbb{N}$ such that $a\sb n = 0$ for all $n \ge N$).

In particular, our proof resolves the previously unsettled neighborhood of the critical corner $(1, 2)$ uniformly across the entire open triangle $R = \{(x, y) \mid 0 < 2x < y < x + 1\}$ without finite witness sets, matrix norms, or spectral arguments.

## Deliverables

- `AkiyamaProblem8.lean` (2,974 lines): Pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms). Proves:
  - `AkiyamaProblem8.akiyama_problem8_srs` over any Archimedean linearly ordered commutative ring `R`,
  - `AkiyamaProblem8.akiyama_problem8_srs_rat` over a self-contained construction of $\mathbb{Q}$ (`RatQ`),
  - `AkiyamaProblem8.akiyama_problem8_srs_real` directly over a self-contained Cauchy-sequence construction of $\mathbb{R}$ (`Real`).
- `verify_all.py` (181 lines): Portable Python 3 standard-library-only verifier checking 3,014 exact rational SRS orbits (including extreme near-$(1,2)$ and near-$(y=2x)$ stress tests), 1,926 descent zero-crossings against every step of the proof's master induction invariant, and explicit boundary-sharpness cycles.
- `REPORT.md`: Full technical report including verbatim problem statements, December 2026 literature audit of all 13 problems in Akiyama (2009), complete proof exposition, and verification logs.

## Reproduction

### Lean 4 Formal Verification

```bash
elan run leanprover/lean4:v4.36.0 lean AkiyamaProblem8.lean
```

Expected output (exit code `0`, zero warnings):

```text
'AkiyamaProblem8.akiyama_problem8_srs' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkiyamaProblem8.akiyama_problem8_srs_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
'AkiyamaProblem8.akiyama_problem8_srs_real' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Independent Python Verification

```bash
python verify_all.py
```

Expected output (exit code `0`):

```text
PASS: Verified 3014 SRS orbits and 1926 descent zero-crossings
PASS: All master induction invariants (boundB + parityDelta) and strict peak decay verified.
PASS: Boundary sharpness verified (7-cycle below y=2x; 2-cycle on y=x+1).
```

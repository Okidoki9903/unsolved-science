# Disproof of Conjecture 3.1 and Resolution of Question 13 of Bao–Hanany–He–Hirst (2022) in Pure Lean 4

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Zero Dependencies](https://img.shields.io/badge/dependencies-Init%20only-brightgreen)](#verification)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

## Problem Source

J. Bao, A. Hanany, Y.-H. He, and E. Hirst, *"Some Open Questions in Quiver Gauge Theory"*, Proyecciones J. Math. 41(2) (2022), 355–386, DOI `10.22199/issn.0717-6279-5274`, [arXiv:2108.05167](https://arxiv.org/abs/2108.05167).

This directory contains a complete, machine-checked disproof of **Conjecture 3.1** and a complete resolution of **Question 13** from Section 3.1 ("Minimized Volumes and Their Bounds").

## Summary of Main Results

1. **Infinite Family of Non-Reflexive Counterexamples to Conjecture 3.1 (`s * Delta_16`, $s \ge 1$):**
   We construct an explicit centrally symmetric smooth 2D lattice 16-gon $\Delta_{16}$ (and its scaled family $s \cdot \Delta_{16}$ for every integer $s \ge 1$) whose inner normal fan is smooth with $\chi(\tilde{X}) = 16$ and $\int_{\tilde{X}} c_1(\tilde{X})^2 = -4 = 12 - \chi(\tilde{X})$. Using a purely algebraic antipodal-pairing sum-of-squares identity (zero calculus), we prove that its exact Martelli–Sparks–Yau minimized volume is

   $$V_{3,\min}(s \cdot \Delta_{16}) = \frac{14}{4617 s^2} > 0.$$

   Consequently, for every $s \ge 1$:
   - For **every** positive constant $m_3 > 0$, $V_{3,\min}(s \cdot \Delta_{16}) > 0 > -4 m_3 = m_3 \int_{\tilde{X}} c_1(\tilde{X})^2$, refuting the upper bound of Conjecture 3.1.
   - $\frac{1}{\chi(\tilde{X})} = \frac{1}{16} > \frac{14}{4617 s^2} = V_{3,\min}(s \cdot \Delta_{16})$, refuting the lower bound of Conjecture 3.1 for $\chi = \chi(\tilde{X})$.
   - Both failures persist under the face-fan resolution as well ($\chi_{\mathrm{face}} \ge 32$, $12 - \chi_{\mathrm{face}} \le -20 < 0$, $1/32 > 14/4617$).

2. **Refutation of the Strict Upper Bound in Reflexive Cases:**
   Even for reflexive polygons, the strict inequality $V_{3,\min} < 3^{-3} \int c_1^2$ fails: we prove algebraically (via a cubic AM–GM sum-of-squares identity) that $\mathbb{P}^2$ achieves $V_{3,\min}(\mathbb{P}^2) = \frac{1}{3} = 3^{-3} \cdot 9$, and $dP_3$ achieves $V_{3,\min}(dP_3) = \frac{2}{9} = 3^{-3} \cdot 6$. (The sharp weak inequality $V_{n,\min} \le n^{-n} \int c_1^{n-1}$ for reflexive polytopes was established by Moraga and Süß, arXiv:2111.01738.)

3. **Exact Connection Between Upper Bounds (3.1) and (3.2):**
   For every $A > 0$ (in particular all 16 reflexive polygons $3 \le A \le 9$) and any lower bound $p > 3$ for $\pi$:

   $$\frac{12 - A}{27} \le \frac{4}{3A} < \frac{4 p^2}{27 A},$$

   with equality $\frac{12 - A}{27} = \frac{4}{3A}$ if and only if $A = 6$ (attained by $dP_3$). Thus the reflexive Chern-number upper bound (3.1) (with weak inequality and $m_3 = 3^{-3}$) is strictly tighter than Gulotta's Blaschke–Santaló bound (3.2) throughout the reflexive regime, while (3.1) fails completely once $\chi(\tilde{X}) \ge 12$ in the non-reflexive regime.

## Files

- `Conjecture31Disproof.lean` — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms, zero incomplete proofs).
- `verify_all.py` — Independent stdlib-only Python exact-rational verification script.
- `REPORT.md` — Full mathematical report, verbatim catalogue of all open questions in arXiv:2108.05167, literature audit through December 2026, and formalization summary.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Conjecture31Disproof.lean
python verify_all.py
```

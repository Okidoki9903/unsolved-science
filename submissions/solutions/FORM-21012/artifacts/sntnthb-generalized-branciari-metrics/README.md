# FORM-21012: Generalized Branciari Metrics — Resolution of Open Problem 5 and Open Problem 6 (Part 1)

This directory contains a complete, machine-checked resolution of **Open Problem 5** and **Open Problem 6 (Part 1)** from:

> A. Kostić, *Generalized Branciari Metrics: Fixed Point Results and Open Problems*,
> European Journal of Pure and Applied Mathematics **18** (4) (2025), Article 7116, pp. 1–10.
> DOI: `10.29020/nybg.ejpam.v18i4.7116`

## Summary of Results

For any integer $\nu \ge 2$, a **$\nu$-generalized Branciari metric space** ($\nu$-g.B.m.s.) is a pair $(X, d)$ with $d : X \times X \to [0, \infty)$ satisfying $d(x, y) = 0 \iff x = y$, $d(x, y) = d(y, x)$, and the extended polygonal inequality

$$2\, d(x_0, x_{\nu+1}) \le \sum_{i=0}^{\nu} \sum_{j=i+1}^{\nu+1} d(x_i, x_j)$$

for all $x\sb 0, x\sb 1, \dots, x_\nu, x\sb {\nu+1} \in X$ with $x\sb 1, \dots, x_\nu$ pairwise distinct and $x\sb 1, \dots, x_\nu \in X \setminus \{x\sb 0, x\sb {\nu+1}\}$.

1. **Open Problem 5 (Completely Resolved):**
   - **Banach Fixed Point Theorem (`banach_fixed_point_nu_gbms`):** Holds on every complete $\nu$-g.B.m.s. ($\nu \ge 2$) for every contractive constant $q \in [0, 1)$, yielding a unique fixed point $a \in X$ with $T^n x \to a$ for all $x \in X$.
   - **Kannan Fixed Point Theorem — Positive Regime (`kannan_fixed_point_nu_gbms`):** Holds on every complete $\nu$-g.B.m.s. ($\nu \ge 2$) for every contractive constant $q \in [0, 1/\nu)$, yielding a unique fixed point $a \in X$ with $T^n x \to a$ for all $x \in X$. (For $\nu = 2$, this recovers Kostić's Theorem 3.2.)
   - **Kannan Fixed Point Theorem — Sharp Failure for $q \ge 1/\nu$ (`kannan_counterexample_nu_gbms`):** For every $\nu \ge 3$ and every $q \in [1/\nu, 1/2)$ (in fact every $q \in [1/\nu, 1)$), there exists an explicit complete $\nu$-g.B.m.s. and a Kannan contraction with constant $q$ that has **no fixed point**. Thus $q < 1/\nu$ is the exact sharp threshold, and the theorem fails at the boundary $q = 1/\nu$.

2. **Open Problem 6, Part 1 (Disproved):**
   - **Non-Metrizability of 3-g.B.m.s. and $\nu$-g.B.m.s. (`nu_gbms_non_unique_limits`, `nu_gbms_not_metrizable`, `three_gbms_not_metrizable`):** In contrast to Suzuki–Alamri–Kikkawa (2015) for 3-generalized metric spaces, **not every 3-g.B.m.s. is metrizable**. For every $\nu \ge 2$, we exhibit an explicit $\nu$-g.B.m.s. on $\mathbb{N}$ in which the sequence $a\sb n = n + 2$ converges simultaneously to both $0$ and $1$, ruling out any compatible metric (or Hausdorff topology).

## Deliverables

- `GeneralizedBranciariMetrics.lean`: Self-contained pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 2,822 lines) formalizing all theorems polymorphically over any `ArchimedeanOrderedField R` together with a concrete inhabitant `QRat`.
- `verify_all.py`: Portable Python 3 standard-library verification script checking all counterexamples with exact rational arithmetic (`fractions.Fraction`) and auditing file hygiene.
- `REPORT.md`: Full mathematical report, literature audit through December 2026, proof outlines, and axiom audit.

## Reproduction

```bash
elan run leanprover/lean4:v4.36.0 lean GeneralizedBranciariMetrics.lean
python3 verify_all.py
```

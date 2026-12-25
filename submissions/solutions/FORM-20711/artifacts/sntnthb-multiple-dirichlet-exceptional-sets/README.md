# FORM-20711: Resolutions of Open Problems on Wiman's Inequality and Multiple Dirichlet Series

This directory contains complete, formally verified resolutions of three open problems from:

> A. I. Bandura, T. M. Salo, O. B. Skaskiv, *"Erdős-Macintyre type theorem's for multiple Dirichlet series: exceptional sets and open problems"*, *Matematychni Studii* **58**(2) (2022/2023), pp. 212–221, DOI `10.30970/ms.58.2.212-221`.

## Summary of Results

1. **Problem 1 (I. V. Ostrovskii, 1995) — COMPLETELY RESOLVED (Negative for all $\varepsilon > 0$):**
   - We prove a universal tail bound for the exceptional set $E\sb f(\varepsilon) = \{r \ge 1 : M\sb f(r) > \mu\sb f(r)(\ln \mu\sb f(r))^{1/2+\varepsilon}\}$ of any entire function $f$:
     $$\int_{E_f(\varepsilon) \cap [R, +\infty)} \frac{dr}{r} = o\left(\frac{1}{(\ln R)^\varepsilon}\right) \qquad (R \to +\infty).$$
   - Consequently, the explicit universal set $E = \bigcup\sb {n=1}^\infty [e^{2^{2^n}},\, e^{2^{2^n} + \frac{1}{n(n+1)}}]$ of pairwise disjoint closed intervals has finite logarithmic measure ($\int\sb E d\ln r = 1 < +\infty$), yet cannot be an exceptional set (nor even contained in $E\sb f(\varepsilon)$) for **any** entire function $f$ and **any** $\varepsilon > 0$.

2. **Question 1 (Bandura–Salo–Skaskiv, 2022/2023) — RESOLVED IN THE NEGATIVE for all $\varepsilon > 1/2$:**
   - The explicit set $E = \bigcup\sb {n=1}^\infty [e^{2^{2n}},\, e^{2^{2n} + \frac{1}{2^n n(n+1)}}]$ satisfies $\int\sb E (\ln r)^{1/2} d\ln r < 2 < +\infty$, yet cannot be contained in $E\sb f(\varepsilon)$ for **any** entire function $f$ and **any** $\varepsilon > 1/2$. This refutes the universal claim of Question 1 ("for given $\varepsilon > 0$"). The sub-range $0 < \varepsilon \le 1/2$ remains open.

3. **Conjecture 2 (Bandura–Salo–Skaskiv, 2022/2023) — COMPLETELY DISPROVED for all $p \ge 2$:**
   - For every $p \ge 2$ and the exponent system $\lambda\sb k^{(j)} = k^3$ (which satisfies condition (4): $\sum\sb {k=0}^\infty \frac{1}{(k+1)^3 - k^3} < 2 < +\infty$), the entire multiple Dirichlet series
     $$F(z_1, \dots, z_p) = \prod_{j=1}^p \sum_{k=0}^\infty 2^{-k^4} e^{z_j k^3} \in D^p(\lambda^p)$$
     forces every measurable exceptional set $E \subset \mathbb{R}^p$ for $M(x, F) = (1 + o(1)) \mu(x, F)$ (and likewise for $M(x, F) = (1 + o(1)) m(x, F)$) to satisfy
     $$\lim_{r \to +\infty} \frac{\operatorname{meas}_p(E \cap B_p(r))}{r^{p-1}} = +\infty.$$
   - Hence $\operatorname{meas}\sb p(E \cap B\sb p(r)) = O(r^{p-1})$ fails under the conditions of Theorem 1, and the factor $\varphi(r) \uparrow +\infty$ in Theorem 1 cannot be removed.

## Files

- `MultipleDirichletExceptionalSets.lean` — Pure `Init`-only Lean 4 (`v4.36.0`) formalization (2,616 lines, zero external imports, zero custom axioms, zero incomplete proofs).
- `verify_all.py` — Independent Python 3 standard-library verification script.
- `REPORT.md` — Full technical report with verbatim problem statements, December 2026 literature audit, complete proofs, and `#print axioms` record.

## Verification

```powershell
elan run leanprover/lean4:v4.36.0 lean MultipleDirichletExceptionalSets.lean
python verify_all.py
```

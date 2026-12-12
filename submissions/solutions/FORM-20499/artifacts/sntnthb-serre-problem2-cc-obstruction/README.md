# FORM-20499: Exact Obstruction to Symmetric-Matrix Quadratic Compensated Compactness (Serre 2013, Problem #2 Preliminary Step)

This directory contains a complete, machine-checked refutation (in pure standalone Lean 4 `v4.36.0`, `Init`-only, zero external imports) and independent exact-rational Python verification of an exact obstruction to the preliminary step of **Problem #2** in:

> **Denis Serre**, *Five open problems in compressible mathematical fluid dynamics*, Methods and Applications of Analysis **20**(2), 197–210 (2013). DOI: `10.4310/maa.2013.v20.n2.a6`.

## Main Result

For the 2D maximally non-degenerate (genuinely nonlinear) scalar conservation law
$$\partial_t u + \partial_{x_1}\left(\frac{u^2}{2}\right) + \partial_{x_2}\left(\frac{u^3}{3}\right) = 0,$$
Denis Serre (2013, Section 2, pp. 200–202) proposed applying Murat–Tartar Compensated Compactness to the single symmetric matrix $S(u) \in \operatorname{Sym}\sb 3(\mathbb{R})$ defined by $s'\sb {\alpha\beta}(u) = f'_\alpha(u) f'_\beta(u)$ ($f\sb 0(u) \equiv u$), yielding the family of inequalities
$$\langle \nu, Q(S(u)) \rangle \ge Q(\langle \nu, S(u) \rangle) \quad \Longleftrightarrow \quad \langle \nu \otimes \nu, Q(S(v) - S(u)) \rangle \ge 0$$
for every quadratic form $Q$ in the Murat–Tartar cone
$$\mathcal{C}_3 := \left\{ Q : \operatorname{Sym}_3(\mathbb{R}) \to \mathbb{R} \text{ quadratic form} \;\middle|\; \det(M) = 0 \implies Q(M) \ge 0 \right\}.$$

We prove that **the entire cone $\mathcal{C}\sb 3$ cannot reduce Young measures $\nu$ to Dirac masses**:
1. **Continuous non-Dirac measure (`murat_tartar_obstruction_uniform_interval`):** For $\nu = \operatorname{Uniform}[-2, 2]$ (and by congruence scaling, $\operatorname{Uniform}[-R, R]$ for all $R > 0$), $\langle \nu, Q(S(u)) \rangle \ge Q(\langle \nu, S(u) \rangle)$ for **every** $Q \in \mathcal{C}\sb 3$.
2. **Explicit 6-point discrete non-Dirac measure (`murat_tartar_obstruction_discrete_6pt`):** For
   $$\nu_6 = \frac{2}{25}\left(\delta_{-93/50} + \delta_{93/50}\right) + \frac{9}{50}\left(\delta_{-33/25} + \delta_{33/25}\right) + \frac{6}{25}\left(\delta_{-12/25} + \delta_{12/25}\right),$$
   $\langle \nu\sb 6, Q(S(u)) \rangle \ge Q(\langle \nu\sb 6, S(u) \rangle)$ for **every** $Q \in \mathcal{C}\sb 3$.
3. **Genuine nonlinearity & 2-point contrast (`serreS_chord_det_identity`):** Every chord $S(b) - S(a)$ ($a < b$) is strictly positive definite with exact determinant $\det(S(b) - S(a)) = \frac{(b - a)^9}{2160} > 0$, so 2-point oscillations are ruled out by $\mathcal{C}\sb 3$ ($Q\sb {A^{-1}}(A) = -3 < 0$), whereas 6-point and continuous oscillations lie strictly inside the dual cone $\mathcal{C}\sb 3^\ast $.

## Files

- `SerreProblem2Obstruction.lean` — Pure standalone Lean 4 (`v4.36.0`, `Init`-only, 1355 lines, zero incomplete proofs, zero custom axioms).
- `verify_all.py` — Portable Python stdlib-only exact-rational verifier (`fractions.Fraction`).
- `REPORT.md` — Full verbatim problem statements, December 2026 literature audit of all five problems, mathematical proof, and verification records.

## Verification

```powershell
# 1. Lean 4.36.0 formal verification (exit 0)
& ". "attacks/form-20499-compressible-fluid-dynamics/SerreProblem2Obstruction.lean"

# 2. Independent exact-rational Python verification (exit 0)
python attacks/form-20499-compressible-fluid-dynamics/verify_all.py
```

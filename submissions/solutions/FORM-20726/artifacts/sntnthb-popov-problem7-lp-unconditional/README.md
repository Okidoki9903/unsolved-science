# FORM-20726: Affirmative Resolution of Problem 7 in M. M. Popov (2020)

This directory contains a complete affirmative resolution of **Problem 7** from:

> M. M. Popov, On two long standing open problems on $L\sb p$-spaces, Carpathian Mathematical Publications **12** (1) (2020), 229–241. DOI: `10.15330/cmp.12.1.229-241`.

## Problem 7 (Verbatim, Section 3.5, p. 237)

Let $E\sb p = L\sb p[0, 1]^2$ be the $L\sb p$-space over the Lebesgue measure space of Borel subsets of the square $[0, 1]^2$, and let $F\sb p$ be the subspace of $E\sb p$ consisting of all functions depending only on the first variable.

> **Problem 7.** Let $1 \le p < \infty$, $p \ne 2$. Does there exist an unconditional basis $(f\sb n) \cup (g\sb n)$ in $E\sb p$ consisting of two parts such that $[f\sb n] = F\sb p$ and the unconditional constant of $(f\sb n)$ equals the unconditional constant of the entire basis $(f\sb n) \cup (g\sb n)$?

(Note: For $p = 1$, $L\sb 1[0,1]^2$ possesses no unconditional basis at all by Pełczyński (1961), so the genuine open problem is $1 < p < \infty$, $p \ne 2$, matching the paper's abstract.)

## Main Result

**Answer: YES, for every $1 < p < \infty$ (including all $p \ne 2$).**

Starting from the tensor-product Haar basis $\{h\sb n(x) h\sb m(y)\}\sb {n,m \ge 1}$ of $E\sb p$ (where $(h\sb n(x))\sb {n \ge 1}$ spans $F\sb p$, with $h\sb 1 = \mathbf{1}$ and $h\sb 2(x) = r\sb 1(x) \in \{-1, 1\}$), replace **only** the first two basis elements $h\sb 1, h\sb 2 \in F\sb p$ by:

$$
u\sb 1 = h\sb 1 + \varepsilon h\sb 2, \qquad u\sb 2 = h\sb 1 - \varepsilon h\sb 2.
$$

Then $[u\sb 1, u\sb 2, h\sb 3, \dots] = F\sb p$, and for every sufficiently small $\varepsilon \in (0, \varepsilon\sb 0(p)]$, the unconditional constant of **both** the $F\sb p$-subbasis $(u\sb 1, u\sb 2, h\sb 3, \dots)$ and the full $E\sb p$-basis $(u\sb 1, u\sb 2, h\sb 3, \dots) \cup (h\sb n(x) h\sb m(y))\sb {n \ge 1, m \ge 2}$ equals **exactly** $1/\varepsilon$, attained at $h\sb 2 \in F\sb p$.

## Deliverables

- `PopovProblem7.lean` — 1,834-line pure standalone Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) formalizing the exact two-sided $\phi\sb {2k}$-bounds, Jensen inequality, expectation comparison theorem, full operator-norm upper bounds (both sign cases $\theta\sb 1 = -\theta\sb 2$ and $\theta\sb 1 = \theta\sb 2$), exact attainment at $h\sb 2 \in F\sb p$, explicit existence of $\varepsilon > 0$ for all even $p = 2k \ge 2$ on every uniform space $\mathrm{Fin}(2n)$, the truncation-interpolation decomposition lemma for $1 < p < 2$, and concrete $4 \times 4$ 2D tensor Haar orthogonality and $L\sb 2$-isometry.
- `verify_all.py` — Portable Python 3 stdlib-only verification suite checking exact rational bounds, general $p \in (1,2) \cup (2,\infty)$ bounds, $4 \times 4$ 2D tensor Haar orthogonality/$L\sb 2$-isometry, operator-norm inequalities, and Lean hygiene.
- `REPORT.md` — Full mathematical proof, December 2026 literature audit of all seven problems in Popov (2020), and formal verification record.

## Quick Verification

```bash
# Lean 4 v4.36.0 standalone verification
elan run leanprover/lean4:v4.36.0 lean PopovProblem7.lean

# Independent Python stdlib verification
python verify_all.py
```

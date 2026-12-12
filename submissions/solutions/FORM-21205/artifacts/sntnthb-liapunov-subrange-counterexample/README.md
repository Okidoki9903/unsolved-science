# Negative Resolution of Problem 2.23 (`FORM-21205`): Non-Convex Subrange Closure of a Liapunov Vector Measure

This repository contains a complete, machine-verified disproof of **Problem 2.23** (p. 1043) from:

> M. A. Sofi, *"On some open problems involving range of vector measures"*, *Filomat* **26**:5 (2012), 1037–1044. DOI: `10.2298/FIL1205037S` (Diamond Open Access).

---

## Verbatim Problem Statement

> **Problem 2.23.** Let $\mu : \Sigma \to X$ be a Liapunov measure (a c.a. nonatomic measure having a range which has convex closure) and let $p \in X$. Define the subrange of $\mu$ (relative to $p$) by
>
> $$R\sb {\mu}^p = \{ x \in X : x \in rg\sb Y(\mu),\; Y \in \Sigma,\; p = \mu(Y) \}, \qquad rg\sb Y(\mu) = \{ \mu(E) : E \subset Y,\; E \in \Sigma \}.$$

>
> Is it true that $R\sb {\mu}^p$ has a convex closure?

## Main Result

**Answer: No.**

We construct an explicit countably additive, nonatomic, bounded-variation ($tv(\mu) = 1$) Liapunov vector measure $\mu : \Sigma \to c\sb 0(\mathbb{N})$ on Cantor space $\Omega = \{0, 1\}^{\mathbb{N}} = \Omega\sb 0 \sqcup \Omega\sb 1$ using Walsh functions $w\sb n$ on the tail coordinates:

$$\mu(E)\sb 0 = m(E), \qquad \mu(E)\sb {2k+1} = 2^{-(k+1)} \int\sb {E \cap \Omega\sb 0} w\sb {k+1}\, dm, \qquad \mu(E)\sb {2k+2} = 2^{-(k+1)} \int\sb {E \cap \Omega\sb 1} w\sb {k+1}\, dm.$$

1. **Liapunov property (`counterMu_liapunov`):** Dyadic sub-cylinder approximation proves $\overline{rg(\mu)}$ is convex.
2. **Level-set dichotomy (`walsh_zero_measure_dichotomy`):** For $p = \mu(\Omega\sb 0) = \mu(\Omega\sb 1) = (1/2, 0, 0, \dots) \in rg(\mu)$, finite Walsh orthogonality forces every $Y \in \Sigma$ with $\mu(Y) = p$ to satisfy $m(Y \cap \Omega\sb 0) = 0$ or $m(Y \cap \Omega\sb 1) = 0$.
3. **Non-convex closure (`counterMu_subrange_closure_not_convex`, `sofi_problem_2_23_disproof`):** Every $x \in R\sb {\mu}^p$ has $x\sb 1 = 0$ or $x\sb 2 = 0$, whereas $x^{(1)} = \mu(\mathrm{Cyl}[0, 0])$ and $x^{(2)} = \mu(\mathrm{Cyl}[1, 0])$ lie in $R\sb {\mu}^p$ with midpoint $z = \frac{1}{2}(x^{(1)} + x^{(2)})$ satisfying $z\sb 1 = z\sb 2 = 1/16$, so $\|z - x\|\sb \infty \ge 1/16 > 0$ for all $x \in R\sb {\mu}^p$. Hence $z \notin \overline{R\sb {\mu}^p}$ and $\overline{R\sb {\mu}^p}$ is not convex.

---

## Files

| File | Description |
| --- | --- |
| [`Form21205.lean`](Form21205.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 6,009 lines) formalizing $\mathbb{Q}$, Dedekind reals $\mathbb{R}$, $c\sb 0(\mathbb{N})$, Carathéodory Cantor measure, Walsh orthogonality, the Liapunov vector measure $\mu$, and `Form21205.sofi_problem_2_23_disproof`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verification script independently checking Walsh orthogonality ($L \le 6$), exact rational coordinates, exhaustive level-set uniqueness at depth $L = 3$, and constructive Liapunov approximation. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, complete inventory of Sofi (2012), December 2026 literature audit, complete proof, and theorem map. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Form21205.lean
python verify_all.py
```

Both commands exit with code `0`, and `#print axioms Form21205.sofi_problem_2_23_disproof` reports exclusively `[propext, Classical.choice, Quot.sound]`.

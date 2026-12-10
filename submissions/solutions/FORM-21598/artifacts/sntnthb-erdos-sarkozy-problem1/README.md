# Resolution of Problem 1 from Erdős and Sárközy (1993)

This directory contains a complete, constructive resolution and machine-checked Lean 4 formalization of **Problem 1** from:

> P. Erdős and A. Sárközy, *"Some solved and unsolved problems in combinatorial number theory, II"*, Colloquium Mathematicum, Vol. LXV (1993), Fasc. 2, pp. 201–211.

## Verbatim Problem Statement (Problem 1, p. 203)

> **Problem 1.** Denote the area of the triangle $PQR$ by $A(P, Q, R)$, and denote the distance from the real number $x$ to the closest integer by $\|x\|$ so that $\|x\| = \min(x - [x], [x] + 1 - x)$. Does there exist a positive number $\varepsilon$ and an infinite sequence of points $P_1, P_2, \dots$ in the plane so that $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $(1 \le)\ i < j < k$? Moreover, for $\varepsilon > 0$ and $N \to \infty$, estimate the maximal number $t = t(\varepsilon, N)$ of points $P_1, \dots, P_t$ in a circle of radius $N$ with the property that $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $1 \le i < j < k \le t$. Note that this problem is closely related to a problem of Heilbronn; see [29] and [30].

## Summary of Results

1. **Affirmative and Sharp Resolution of the Existence Question:**
   For **every** $\varepsilon \in (0, 1/2)$ (which is sharp since $\|x\| \le 1/2$ for all $x \in \mathbb{R}$), there exists an explicit infinite sequence of rational points on the hyperbola $x y = 1/M$,
   $$P_k = \left(M^k,\ M^{-(k+1)}\right) \qquad (k = 0, 1, 2, \dots),$$
   for any odd integer $M \ge 3$, such that for all $0 \le i < j < k$:
   $$\|A(P_i, P_j, P_k)\| \ge \frac{1}{2} - \frac{2M - 1}{2M^3} > \frac{1}{2} - \frac{1}{M^2}.$$
   Choosing $M = 2q + 3$ for $\varepsilon = p/q < 1/2$ (or any odd $M \ge 3$ with $\frac{2M-1}{2M^3} < \frac{1}{2} - \varepsilon$) yields $\|A(P_i, P_j, P_k)\| > \varepsilon$ for all $i < j < k$.

2. **Two-Sided Quantitative Estimates on $t(\varepsilon, N)$:**
   - **Lower bound:** Applying the area-preserving scaling $(x, y) \mapsto (M^{-r} x, M^r y)$ and adjoining the origin $(0, 0)$ places $2r + 1$ points inside the circle of radius $M^r$ with all triangle areas satisfying $\|A(P_i, P_j, P_k)\| \ge \frac{1}{2} - \frac{2M - 1}{2M^3}$. Hence for every $\varepsilon \in (0, 1/2)$ and $N \ge 1$,
     $$t(\varepsilon, N) \ge 2 \lfloor \log_M N \rfloor + 1,$$
     where $M \ge 3$ is the least odd integer with $\frac{2M - 1}{2M^3} < \frac{1}{2} - \varepsilon$.
   - **Upper bound:** Since $\|A\| \le A$ for $A \ge 0$, every valid configuration in the disk of radius $N$ satisfies $\min_{i<j<k} A(P_i, P_j, P_k) > \varepsilon$. By an elementary $x$-ordering and pigeonhole argument formalized in Lean 4,
     $$(t - 2)\,\varepsilon < 4 N^2 \implies t(\varepsilon, N) < \frac{4 N^2}{\varepsilon} + 2.$$
     (Via rescaling to Heilbronn's triangle problem in the unit disk, Cohen–Pohoata–Zakharov (2023) further gives $t(\varepsilon, N) \ll (N^2 / \varepsilon)^{6/7 - c}$.)

## Verification

### Lean 4 (`v4.36.0`, `Init`-only, zero external imports)

```bash
elan run leanprover/lean4:v4.36.0 lean ErdosSarkozyProblem1.lean
```

### Independent Python Verification (stdlib-only)

```bash
python3 verify_all.py
```

## Files

- `ErdosSarkozyProblem1.lean` — Standalone pure Lean 4 (`v4.36.0`) formalization (1,427 lines, `Init`-only, zero warnings, standard axioms `[propext, Classical.choice, Quot.sound]`).
- `verify_all.py` — Independent stdlib-only Python exact rational verification script.
- `REPORT.md` — Full mathematical proof, literature audit through December 2026, and formalization summary.
- `paper.pdf` — Open-access verbatim source PDF from IMPAN.

# FORM-20064 — Maximal Angle of $\mathcal{PSD}\sb n + \mathcal{N}\sb n$ and $\mathcal{COP}\sb 4$

Formalized resolution of open questions from **Section 3.3** of:

> A. Berman, M. Dür, and N. Shaked-Monderer, *"Open problems in the theory of completely positive and copositive matrices"*, Electronic Journal of Linear Algebra **29** (2015), pp. 46–58. DOI: `10.13001/1081-3810.2943`.

**Disjointness from PR `#3068`:** PR `#3068` addresses Section 4.1 (existence of rational CP-factorizations for integer completely positive matrices, $n \ge 8$). This work is strictly disjoint and targets Section 3.3 (maximal angles of the cones $\mathcal{COP}\sb n$ and $\mathcal{PSD}\sb n + \mathcal{N}\sb n$).

## Main Results

1. **Theorem 1 (Attainment for All $n \ge 2$):** For every $n \ge 2$,
   

$$
\theta\sb {\max}(\mathcal{PSD}\sb n + \mathcal{N}\sb n) = \theta\sb {\max}(\mathcal{PSD}\sb n, \mathcal{N}\sb n) := \max\{\arccos\langle P, N \rangle : P \in \mathcal{PSD}\sb n,\, N \in \mathcal{N}\sb n,\, \|P\|\sb F = \|N\|\sb F = 1\}.
$$

   In particular, $\theta\sb {\max}(\mathcal{PSD}\sb n + \mathcal{N}\sb n)$ is **always attained at a pair of matrices $P \in \mathcal{PSD}\sb n$ and $N \in \mathcal{N}\sb n$**. More generally, for any two acute convex cones $\mathcal{P}, \mathcal{N}$ in any real inner product space, $\theta\sb {\max}(\mathcal{P} + \mathcal{N}) = \theta\sb {\max}(\mathcal{P}, \mathcal{N})$.
2. **Corollary 2 (Exact Maximal Angle of $\mathcal{COP}\sb 4$):** Combining Theorem 1 with Diananda's theorem ($\mathcal{COP}\sb 4 = \mathcal{PSD}\sb 4 + \mathcal{N}\sb 4$) and $\theta\sb {\max}(\mathcal{PSD}\sb 4, \mathcal{N}\sb 4) = 3\pi/4$ (Goldberg–Shaked-Monderer 2014),
   

$$
\theta\sb {\max}(\mathcal{COP}\sb 4) = \theta\sb {\max}(\mathcal{PSD}\sb 4 + \mathcal{N}\sb 4) = \frac{3\pi}{4}.
$$

   This also provides a 6-line proof of $\theta\sb {\max}(\mathcal{COP}\sb 3) = 3\pi/4$.
3. **Corollary 3 (Exact Maximal Angle of $\mathcal{PSD}\sb 5 + \mathcal{N}\sb 5$):** Combining Theorem 1 with Q. Zhang's theorem (2021) that $\theta\sb {\max}(\mathcal{PSD}\sb 5, \mathcal{N}\sb 5) = \arccos\left(-\frac{1+\sqrt{5}}{2\sqrt{5}}\right)$,
   

$$
\theta\sb {\max}(\mathcal{PSD}\sb 5 + \mathcal{N}\sb 5) = \arccos\left(-\sqrt{\frac{3 + \sqrt{5}}{10}}\right) = \arccos\left(-\frac{1 + \sqrt{5}}{2\sqrt{5}}\right) \approx 136.353073^\circ.
$$

## Files

| File | Description |
| :--- | :--- |
| `MaximalAngleSPN.lean` | Self-contained `Init`-only Lean 4 (`v4.36.0`) formalization (1,753 lines, zero external imports, zero custom axioms). |
| `verify_all.py` | Portable stdlib-only Python verification script for exact algebraic identities, witnesses, and eigenvalue bounds. |
| `REPORT.md` | Full mathematical report, verbatim problem statement, Dec 2026 literature audit, complete proof, and verification logs. |

## Reproduction

```powershell
# Verify Lean 4 formalization (v4.36.0, Init-only)
elan run leanprover/lean4:v4.36.0 lean MaximalAngleSPN.lean

# Run independent Python verification (stdlib-only)
python verify_all.py
```

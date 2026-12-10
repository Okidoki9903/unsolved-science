# FORM-20199: Resolution of Problems 8 and 9 of Bandura & Skaskiv (2015)

Complete affirmative resolution and machine-checked Lean 4 formalization of **Problem 8** (p. 106) and **Problem 9** (p. 107) from:

> A. I. Bandura, O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, Matematychni Studii **43** (2015), no. 1, 103–109. DOI: `10.15330/ms.43.1.103-109`.

## Disjointness from PR `#2365`

PR `#2365` addresses "Characterize testing sets for the directional index" (Problems 10 and 12 of Bandura & Skaskiv 2015). This work is **strictly disjoint**: it resolves **Problem 8** (domain-localized directional $L$-index on disjoint unbounded domains $G\sb 1, G\sb 2$ with $\overline{G\sb 1} \cup \overline{G\sb 2} = \mathbb{C}^n$) and **Problem 9** (non-invariance of bounded $L$-index in a fixed direction under coordinate-wise affine maps $(z\sb 1, z\sb 2) \mapsto (a\sb 1 z\sb 1 + c\sb 1, a\sb 2 z\sb 2 + c\sb 2)$).

## Summary of Results

1. **Problem 8 — Resolved in the affirmative.**
   - Entire function: $F(z\sb 1, z\sb 2) = e^{z\sb 1 z\sb 2}$ on $\mathbb{C}^2$.
   - Weight function: $L(z\sb 1, z\sb 2) = \min(|z\sb 1|, |z\sb 2|) + 1$ (positive, continuous, and in $Q^2\sb {\mathbf{b}}$ for every $\mathbf{b} \in \mathbb{C}^2 \setminus \{0\}$).
   - Directions: $\mathbf{b}\sb 1 = (1, 0)$, $\mathbf{b}\sb 2 = (0, 1)$.
   - Disjoint unbounded domains: $G\sb 1 = \{(z\sb 1, z\sb 2) \in \mathbb{C}^2 : |z\sb 2| < |z\sb 1|\}$ and $G\sb 2 = \{(z\sb 1, z\sb 2) \in \mathbb{C}^2 : |z\sb 1| < |z\sb 2|\}$, with $G\sb 1 \cap G\sb 2 = \varnothing$ and $\overline{G\sb 1} \cup \overline{G\sb 2} = \mathbb{C}^2$.
   - $F$ has bounded $L$-index ($m\sb 0 = 0$) in $\mathbf{b}\sb 1$ on $G\sb 1$ and in $\mathbf{b}\sb 2$ on $G\sb 2$, while having unbounded $L$-index in $\mathbf{b}\sb 2$ on $G\sb 1$ and in $\mathbf{b}\sb 1$ on $G\sb 2$.

2. **Problem 9 — Resolved in the affirmative.**
   - Weight function: $L(z\sb 1, z\sb 2) \equiv 1$ (positive, continuous, in $Q^2\sb {\mathbf{b}}$ for every $\mathbf{b} \neq 0$).
   - Direction: $\mathbf{b} = (1, 1)$; affine parameters: $a\sb 1 = 1, a\sb 2 = 2, c\sb 1 = 0, c\sb 2 = 0$.
   - Entire function: $F(z\sb 1, z\sb 2) = e^{(z\sb 1 - z\sb 2)^2}$.
   - $F$ has bounded $1$-index in $\mathbf{b} = (1, 1)$ with $N\sb {\mathbf{b}}(F, 1) = 0$ (since $\partial\sb {\mathbf{b}}^m F \equiv 0$ for all $m \ge 1$), whereas $G(z\sb 1, z\sb 2) = F(z\sb 1, 2 z\sb 2) = e^{(z\sb 1 - 2 z\sb 2)^2}$ has unbounded $1$-index in the same direction $\mathbf{b} = (1, 1)$ (proved via exact diagonal reduction $G(t, t) = e^{t^2}$ and Hermite-type polynomial bounds $(2R)^m \le P\sb m(R) \le (m+1)! R^m$).

## Files

- `BanduraSkaskiv2015.lean` — Standalone pure Lean 4 (`v4.36.0`, `Init`-only, 1498 lines, zero external imports, zero custom axioms, zero warnings).
- `verify_all.py` — Portable Python stdlib-only exact verifier (`fractions.Fraction` + arbitrary-precision integers).
- `REPORT.md` — Full mathematical proofs, verbatim problem statements, December 2026 literature audit, and `#print axioms` record.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean BanduraSkaskiv2015.lean
python verify_all.py
```

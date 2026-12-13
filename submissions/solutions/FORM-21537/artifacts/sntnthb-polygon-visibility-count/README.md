# Super-Exponential Lower Bound on Non-Isomorphic Visibility Graphs of Simple Polygons

[![Lean 4](https://img.shields.io/badge/Lean%204-v4.36.0-blue)](https://lean-lang.org/)
[![Dependencies](https://img.shields.io/badge/Dependencies-Init--only%20(zero%20external)-brightgreen)](#verification)

A complete, standalone Lean 4 (`v4.36.0`, `Init`-only) resolution of the **Counting Visibility Graphs** open problem from Subir Kumar Ghosh and Partha P. Goswami, *Unsolved problems in visibility graphs of points, segments, and polygons*, *ACM Computing Surveys* **46**(2), 2013, Article 22 (`arXiv:1012.5187`, Section 4.7):

> *Open Problem (Section 4.7):** Improve the lower and upper bounds on the number of non-isomorphic visibility graphs of simple polygons. *(Prior state: $2^{n-4} \le V(n) \le 2^{O(n \log n)}$.)

## Main Result

We construct an explicit integer-coordinate family of $x$-monotone simple $n$-gons ($n = 4m + r$, $m \ge 3$, $r \ge 0$, coordinates of polynomial magnitude $O(n^3)$) whose vertex visibility graphs are pairwise non-isomorphic (`main_counting_theorem`):

$$
2 \cdot V(4m + r) \ge (m - 1)^m \implies V(n) \ge \left\lceil \frac{(\lfloor n/4 \rfloor - 1)^{\lfloor n/4 \rfloor}}{2} \right\rceil = 2^{\frac{1}{4} n \log_2 n - O(n)}.
$$

- **`beats_any_exponential`:** Strictly exceeds $c^n$ for every constant $c \ge 1$ and all sufficiently large $n$.
- **`beats_ghosh_bound`:** Strictly improves Ghosh's $2^{n-4}$ lower bound for every $n \ge 72$.
- **Asymptotic tightness:** Combined with the $2^{O(n \log n)}$ Warren-theorem upper bound, this determines the exact asymptotic growth rate $V(n) = 2^{\Theta(n \log n)}$.

## Repository Contents

| File | Description |
|---|---|
| `PolygonVisibilityCount.lean` | Standalone Lean 4 (`v4.36.0`, `Init`-only, 5,258 lines) formalizing exact rationals `RatQ`, simplicity `IsSimplePolygon`, exact vertical ray-casting visibility, automorphism rigidity, `main_counting_theorem`, `beats_any_exponential`, and `beats_ghosh_bound` |
| `verify_all.py` | Independent Python 3 (stdlib-only, 327 lines) exact-rational verification of polygon simplicity, exact visibility, exhaustive non-isomorphism checks, and quantitative comparison against $2^{n-4}$ |
| `REPORT.md` | Complete mathematical exposition, literature audit through December 2026, and formalization summary |
| `lean-toolchain` | Pinned Lean 4 toolchain (`leanprover/lean4:v4.36.0`) |

## Verification

```bash
lean PolygonVisibilityCount.lean
python3 verify_all.py
```

Both commands exit with code `0` with zero warnings and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

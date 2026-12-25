# Complete Resolution of Lyapin's Notebook Problem 2.9 (`MATH-10008`, V. A. Makaridina): Varieties of Ordered Semigroups with Only the Trivial Order

This repository contains a complete, machine-verified resolution of **Problem 2.9** (V. A. Makaridina) from:

> *The Lyapin's Notebook: a collection of unsolved problems in Semigroup Theory* (`arXiv:2604.04763`, April 2026, Section 2; continuation of *The Sverdlovsk Notebook*).

**Scope & Disjointness:** Strictly disjoint from PR `#4897` (Sverdlovsk Notebook Problem T37) and PR `#4901` (Lyapin's Notebook Problem 5.3).

---

## Verbatim Problem Statement

> **Problem 2.9 (V. A. Makaridina).** *Describe all varieties of ordered semigroups in which every semigroup has only the trivial order.*

## Main Theorem

For any system $\Sigma \subseteq X^+ \times X^+$ of semigroup identities and identical inequalities defining a variety $\mathcal{V}(\Sigma)$ of ordered semigroups (`LyapinProblem2_9.lyapin_problem_2_9`):

> Every ordered semigroup $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$ has only the trivial (discrete) partial order ($\forall a, b \in S, \; a \le b \implies a = b$) **if and only if** $\mathcal{V}(\Sigma)$ is a **variety of periodic groups** (equivalently, there exists $n \ge 1$ such that $\mathcal{V}(\Sigma)$ satisfies the semigroup identities $x^n y = y$ and $y x^n = y$).

Moreover (`LyapinProblem2_9.lyapin_problem_2_9_structure`):
1. Every defining identical inequality $(u \le v) \in \Sigma$ holds as a semigroup identity $u = v$ throughout $\mathcal{V}(\Sigma)$.
2. Every nonempty member of $\mathcal{V}(\Sigma)$ is a group of finite exponent dividing $n$ carrying only the trivial order.
3. Necessity is forced by just **four** 2-element ordered-semigroup obstructions ($N\sb 2, Y\sb 2, L\sb 2, R\sb 2$ with $\mathrm{false} < \mathrm{true}$).

---

## Files

| File | Description |
| --- | --- |
| [`LyapinProblem2_9.lean`](LyapinProblem2_9.lean) | Standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, 807 lines) proving `lyapin_problem_2_9`, `lyapin_problem_2_9_structure`, `allTrivial_implies_periodic_group`, and `periodic_group_implies_all_trivial`. |
| [`verify_all.py`](verify_all.py) | Portable Python stdlib-only verifier checking all 4 two-element obstructions, all 8 order-2 and all 113 order-3 semigroups, all 14 finite groups of order $\le 8$, and the idempotent-collapse lemma. |
| [`REPORT.md`](REPORT.md) | Full technical report: verbatim problem statement, December 2026 literature audit, complete proof, and verification summary. |

---

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean LyapinProblem2_9.lean
python verify_all.py
```

Both commands exit with code `0`, zero warnings, and `#print axioms` confirms exclusively `[propext, Classical.choice, Quot.sound]` (with `periodic_group_implies_all_trivial` using zero axioms).

# Affirmative Resolution of Dniester Notebook Problem 3.38 (A. E. Zalessky)

Standalone, first-principles **Lean 4 (`v4.36.0`, `Init`-only, zero external imports)** formalization and Python verification of the affirmative resolution of **Problem 3.38** (posed by **A. E. Zalessky**) from *The Dniester Notebook: Unsolved Problems in the Theory of Rings and Modules* (4th ed., 1993; English translation, 2006; `MATH-10009`), proved in strictly greater generality for **arbitrary finite groups** (not necessarily Abelian).

## Problem Statement (Verbatim)

> **3.38. (A. E. Zalessky)** Let $P$ be a field of characteristic $p > 0$, and $A$ an associative algebra over $P$ graded by a finite Abelian group of order $k$. Assume that the zero component $`A_0`$ is commutative. Is it true that $A$ satisfies the standard identity of degree $kp$? This is the case for the matrix algebra $`M_k(P)`$.

## Main Result

**Answer: YES** — proved for **any** finite group $G$ of order $k \ge 1$ (not necessarily Abelian) and **any** associative (not necessarily unital) $G$-graded $P$-algebra $A$ over a field $P$ of characteristic $p > 0$ whose identity component $`A_e`$ is commutative (`Dniester338.dniester_3_38_general`), with exact specialization to finite Abelian groups (`Dniester338.dniester_3_38`).

### Proof Idea
1. By multilinearity of the standard polynomial $`S_{kp}`$, reduce to homogeneous tuples $`(x_1, \dots, x_{kp})`$ with $`x_i \in A_{g_i}`$.
2. For each permutation $`\sigma \in S_{kp}`$, the $kp + 1$ prefix products in $G$ visit some element at least $p + 1$ times by the Pigeonhole Principle. Choosing the canonically smallest such $h(\sigma) \in G$ decomposes $\sigma$ uniquely into a prefix $P$, $m \ge p$ nonempty primitive-return blocks $`B_1, \dots, B_m`$ (each of $G$-degree $e$), and a suffix $Q$.
3. Permuting $`(B_1, \dots, B_m)`$ preserves the multiset of prefix products (hence preserves $h(\sigma)$, $P$, $Q$, and the unordered block set), partitioning $`S_{kp}`$ into exact $`S_m`$-orbits on which the algebra product is constant by commutativity of $`A_e`$.
4. On each orbit: if at least two blocks have odd length, swapping two odd blocks gives a sign-reversing involution so the integer sign sum is $0$; otherwise all block permutations have the same sign so the sign sum is $\pm m!$, divisible by $p$ since $m \ge p$. Hence every orbit sum vanishes in characteristic $p$.

## Repository Contents

- `Dniester338.lean` — Complete standalone Lean 4 (`v4.36.0`, `Init`-only, 2,782 lines) formalization from algebraic structures and permutation enumeration through `dniester_3_38_general` and `dniester_3_38`; standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- `verify_all.py` — Portable stdlib-only Python verifier checking $`S_{kp} = 0`$ in free $G$-graded algebras over $`\mathbb{F}_p`$ modulo $`[A_0, A_0]`$, canonical orbit partitions (including non-Abelian $`S_3`$), $`M_2(\mathbb{F}_2)`$ sharpness, static hygiene, and Lean 4 compilation.
- `REPORT.md` — Full mathematical exposition, literature audit, proof, and Lean 4 theorem map.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean Dniester338.lean
python verify_all.py
```

Both commands exit `0` with zero warnings, zero external imports, and standard axioms only.

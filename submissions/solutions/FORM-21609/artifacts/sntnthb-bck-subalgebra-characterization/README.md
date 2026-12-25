# FORM-21609: Complete Structural Resolution of Open Problems 6, 7, 8, 9, and 11 in Dudek (2001)

This directory contains a complete, machine-checked resolution of **Open Problems 6, 7 (both subalgebra and ideal parts), 8, 9, and 11** from:

> W. A. Dudek, *Unsolved Problems in BCK-Algebras*, East Asian Mathematical Journal **17** (2001), No. 1, pp. 115–128.

## Main Results

Let $(G, \cdot, 0)$ be an algebra of type $(2, 0)$. Define an **isolated covering matching** $R \subseteq G \times G$ on a pointed poset $(G, \le, 0)$ (with least element $0$) by requiring:
1. For every $(x, y) \in R$, $0 < y < x$;
2. **Upper isolation:** for every $(x, y) \in R$ and $z < x$, $z \le y$ (so $y$ is the unique maximal element strictly below $x$);
3. **Lower isolation:** for every $(x, y) \in R$ and $y < z$, $x \le z$ (so $x$ is the unique minimal element strictly above $y$);
4. **No 2-step chain:** there are no $x, y, z \in G$ with $(x, y) \in R$ and $(y, z) \in R$ (together with (2)–(3), this implies distinct pairs in $R$ are pairwise vertex-disjoint).

We prove the following sharp necessary-and-sufficient characterizations:

- **Problems 6, 7 (subalgebra part), and 11:** $(G, \cdot, 0)$ is a BCK-algebra (equivalently, a BCC-algebra) in which every subset containing $0$ is a subalgebra—equivalently, for finite order $n \ge 2$, $N(i) = \binom{n-1}{i-1}$ for all $i = 2, \dots, n$—**if and only if** it is induced by a pointed poset $(G, \le, 0)$ and an isolated covering matching $R$ via
  $$x \cdot y = \begin{cases} 0 & \text{if } x \le y, \\ y & \text{if } (x, y) \in R, \\ x & \text{otherwise.} \end{cases}$$
- **Problem 7 (ideal part):** A BCK-algebra $(G, \cdot, 0)$ has the property that every subset containing $0$ is an ideal **if and only if** it is the flat (discrete-order) implicative BCK-algebra given by $x \cdot y = 0$ if $x = y$ and $x \cdot y = x$ if $x \neq y$ (equivalently, every subset containing $0$ is a subalgebra and the algebra is implicative).
- **Problems 8 and 9 (bounded BCK-algebras):** In any bounded BCK-algebra $(G, \cdot, 0, 1)$, every subset containing $0$ and $1$ is a subalgebra—equivalently, for finite order $n \ge 3$ with $0 \neq 1$, $N_e(i) = \binom{n-2}{i-2}$ for all $i = 3, \dots, n$—**if and only if** every subset containing $0$ is a subalgebra, and hence **if and only if** it arises from a bounded poset $(G, \le, 0, 1)$ and an isolated covering matching $R$.
- **Structural corollaries:** Within the characterized class, positive implicativity holds iff $R = \emptyset$; the class is not closed under direct products (witnessed by $G_2 \times G_2$), hence is neither a variety nor a quasivariety; and on the $n$-element chain, the number of distinct algebras in the class is the Fibonacci number $F_n$.

## Files

- `BCKSubalgebraCharacterization.lean`: Self-contained Lean 4 (`v4.36.0`, `Init`-only, 919 lines) formalization of all definitions, main equivalences, finite counting bridges, and structural corollaries.
- `verify_all.py`: Independent Python 3 (stdlib-only) exhaustive computational verification suite.
- `REPORT.md`: Detailed mathematical report, literature audit through December 2026, theorem inventory, and axiom checks.

## Verification

```bash
elan run leanprover/lean4:v4.36.0 lean BCKSubalgebraCharacterization.lean
python3 verify_all.py
```

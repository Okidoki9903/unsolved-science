# Technical Report: FORM-21609 ("Unsolved Problems in BCK-Algebras")

- **Status:** `SOLVED_PART` (Complete resolution of **5 numbered open problems**: Problems 6, 7, 8, 9, and 11 of Dudek 2001)
- **Source Paper:** W. A. Dudek, *Unsolved Problems in BCK-Algebras*, East Asian Mathematical Journal **17** (2001), No. 1, pp. 115–128 (downloaded verbatim via KoreaScience archive `JAKO200110736856824`).
- **Lean 4 Formalization:** `BCKSubalgebraCharacterization.lean` (919 lines, Lean `v4.36.0`, `Init`-only, 0 warnings, 0 errors, standard axioms only).
- **Independent Verification:** `verify_all.py` (Python 3 stdlib-only, exit code 0).

---

## 1. Literature Audit Through December 2026

Dudek (2001) poses 12 numbered open problems (plus one unnumbered question on weak BCC-algebras). A thorough literature audit through December 2026 yields the following status map:

| Problem | Verbatim Topic (Dudek 2001) | Prior Status (through Dec 2026) | Action Taken |
| :--- | :--- | :--- | :--- |
| **1** | Necessary & sufficient condition for all BCK-chains to terminate at finite step (p. 118) | Open-ended characterization | Skipped |
| **2, 3** | Prolongability of Traczyk's inequality sequences (12)–(13) (pp. 118, 121) | **Already disproved** by D. Zelent, *On Traczyk's BCK-sequences*, Ann. Univ. Paedagog. Crac. Stud. Math. **21** (2022), 145–156 (arXiv:2306.12426) | Skipped (already resolved) |
| **4** | Termination of sequences (12)–(13) (p. 123) | Premise disproved by Zelent (2022) | Skipped |
| **5*" | Whether $V_n$ ($n$-commutative BCK-algebras) is determined by $x_n = y_n$ (p. 123) | "*Already disproved** for $n \ge 3$ by D. Zelent (2022) | Skipped (already resolved) |
| **6*" | Describe the structure of finite BCK-algebras in which $N(i) = C_{n-1}^{i-1}$ for all $i = 2, 3, \dots, n$ (p. 124) | "*Genuinely open*" (only Dudek Prop. 4.1 / Cor. 4.2 reducing to $N(3)$ existed) | "*SOLVED COMPLETELY** |
| **7*" | Describe the class of BCK-algebras in which every subset containing $0$ is a subalgebra (an ideal) (p. 124) | "*Genuinely open** (both subalgebra and ideal parts) | **SOLVED COMPLETELY** |
| **8*" | Describe the class of bounded BCK-algebras in which every subset containing $0$ and $1$ is a subalgebra (p. 125) | "*Genuinely open** | **SOLVED COMPLETELY** |
| **9*" | Describe the structure of finite BCK-algebras in which $N_e(i) = C_{n-2}^{i-2}$ for every $i = 3, 4, \dots, n$ (p. 125) | "*Genuinely open** | **SOLVED COMPLETELY** |
| **10** | Characterize proper BCC-algebras in which all (proper) subalgebras are BCK-algebras (p. 126) | Open (critical proper BCC-algebras) | Not targeted |
| **11*" | Characterize BCC-algebras of finite order $n$ in which $N(i) = C_{n-1}^{i-1}$ for all $i = 1, 2, \dots, n$ (p. 126) | "*Genuinely open** (Dudek Prop. 5.1 showed they must be BCK, leaving the structural characterization open) | **SOLVED COMPLETELY** |
| **12** | Describe the class of special BCC-algebras (p. 127) | Open | Not targeted |

---

## 2. Exact Verbatim Statements Resolved

1. **Problem 6 (p. 124):** "Describe the structure of finite BCK-algebras in which $N(i) = C_{n-1}^{i-1}$ for all $i = 2, 3, \dots, n$."
2. **Problem 7 (p. 124):** "Describe the class of BCK-algebras in which every subset containing $0$ is a subalgebra (an ideal)."
3. **Problem 8 (p. 125):** "Describe the class of bounded BCK-algebras in which every subset containing $0$ and $1$ is a subalgebra."
4. **Problem 9 (p. 125):** "Describe the structure of finite BCK-algebras in which $N_e(i) = C_{n-2}^{i-2}$ for every $i = 3, 4, \dots, n$."
5. **Problem 11 (p. 126):** "Find a characterization of BCC-algebras of finite order $n$ in which $N(i) = C_{n-1}^{i-1}$ for all $i = 1, 2, \dots, n$."

---

## 3. Main Mathematical Theorems

### Definition (Isolated Covering Matching)
Let $(G, \le, 0)$ be a partially ordered set with least element $0$. A binary relation $R \subseteq G \times G$ is an **isolated covering matching** on $(G, \le, 0)$ if:
1. For all $(x, y) \in R$: $0 < y < x$;
2. (Upper isolation) For all $(x, y) \in R$ and $z \in G$: $z < x \implies z \le y$;
3. (Lower isolation) For all $(x, y) \in R$ and $z \in G$: $y < z \implies x \le z$;
4. (No 2-step chain) For all $x, y, z \in G$: $\neg(R(x, y) \land R(y, z))$.

Note that (1)–(4) automatically force distinct pairs in $R$ to be pairwise vertex-disjoint (`isolated_matching_vertex_disjoint`), so the graph of all isolated covering pairs of $(G, \le, 0)$ has maximum in-degree $\le 1$ and out-degree $\le 1$ (a disjoint union of directed paths), and $R$ is any matching in this graph.

### Theorem 1 (Problems 6, 7 [subalgebra], and 11)
For any algebra $(G, \cdot, 0)$ of type $(2, 0)$, the following are equivalent:
1. $(G, \cdot, 0)$ is a BCK-algebra in which every subset containing $0$ is a subalgebra.
2. $(G, \cdot, 0)$ is a BCC-algebra in which every subset containing $0$ is a subalgebra.
3. There exist a pointed poset $(G, \le, 0)$ and an isolated covering matching $R$ on $(G, \le, 0)$ such that for all $x, y \in G$:
   $$x \cdot y = \begin{cases} 0 & \text{if } x \le y, \\ y & \text{if } R(x, y), \\ x & \text{otherwise.} \end{cases}$$

For finite algebras of order $n \ge 2$ on `Fin n`, these are further equivalent to the counting condition $N(i) = \binom{n-1}{i-1}$ for all $i = 2, \dots, n$ (and $i = 1, \dots, n$ in the BCC case).

### Theorem 2 (Problem 7 [ideal])
For any BCK-algebra $(G, \cdot, 0)$, the following are equivalent:
1. Every subset of $G$ containing $0$ is an ideal.
2. For all $x, y \in G$, $x \cdot y = 0$ if $x = y$ and $x \cdot y = x$ if $x \neq y$ (the flat/discrete-order implicative BCK-algebra).
3. Every subset of $G$ containing $0$ is a subalgebra and $(G, \cdot, 0)$ is implicative (i.e., $x \cdot (y \cdot x) = x$).

### Theorem 3 (Problems 8 and 9)
In any bounded BCK-algebra $(G, \cdot, 0, 1)$, every subset containing $0$ and $1$ is a subalgebra **if and only if*" every subset containing $0$ is a subalgebra (because $x \cdot y \le x \le 1$ implies $x \cdot y = 1 \implies x = 1$). Consequently, $(G, \cdot, 0, 1)$ satisfies the hypothesis of Problem 8—and for finite order $n \ge 3$ with $0 \neq 1$, satisfies $N_e(i) = \binom{n-2}{i-2}$ for all $i = 3, \dots, n$ (Problem 9)—"*if and only if** it arises from a bounded poset $(G, \le, 0, 1)$ and an isolated covering matching $R$ via the rule of Theorem 1.

### Theorem 4 (Structural Corollaries)
1. **Positive implicative subclass:** Within the characterized class, $(x \cdot y) \cdot y = x \cdot y$ holds identically if and only if $R = \emptyset$.
2. **Non-variety / non-quasivariety:** The class is not closed under direct products: $G_2$ lies in the class, whereas $G_2 \times G_2$ fails it since $(1, 1) \cdot (1, 0) = (0, 1) \notin \{(0, 0), (1, 1), (1, 0)\}$.
3. **Fibonacci enumeration on chains:** On the $n$-element chain $0 < 1 < \dots < n-1$ ($n \ge 2$), the isolated covering pairs form a single path on $n - 1$ vertices, so the number of distinct BCK-algebras in the class on this chain equals the Fibonacci number $F_n$ (verified computationally for $n = 2, \dots, 7$: $1, 2, 3, 5, 8, 13$).

---

## 4. Lean 4 Formalization and Axiom Audit

Compiled with `leanprover/lean4:v4.36.0` (exit code 0, 0 warnings, 0 errors, `Init`-only, 919 lines):

| Theorem in `BCKSubalgebraCharacterization.lean` | Resolved Problem | Axioms Reported by `#print axioms` |
| :--- | :--- | :--- |
| `problem7_subalgebra_iff` | Problem 7 (subalgebra) | `[propext, Classical.choice, Quot.sound]` |
| `bcc_everyZeroSubsetIsSubalgebra_iff_bck` | Dudek Prop. 5.1 / Problem 11 | `[propext, Classical.choice, Quot.sound]` |
| `problem7_ideal_iff` | Problem 7 (ideal) | `[propext, Classical.choice, Quot.sound]` |
| `problem7_ideal_iff_implicative_subalgebra` | Problem 7 (ideal = implicative + subalg) | `[propext, Classical.choice, Quot.sound]` |
| `problem8_bounded_collapse` | Problem 8 (extremal $\iff$ zero) | `[propext]` |
| `problem8_bounded_iff` | Problem 8 (full characterization) | `[propext, Classical.choice, Quot.sound]` |
| `problem6_problem11_finite_iff` | Problems 6 & 11 (finite $N(i)$) | `[propext, Classical.choice, Quot.sound]` |
| `problem9_finite_iff` | Problem 9 (finite $N_e(i)$) | `[propext, Classical.choice, Quot.sound]` |
| `posImplicative_iff_matching_empty` | Structural corollary | `[propext, Classical.choice, Quot.sound]` |
| `class_not_closed_under_direct_product` | Non-variety / non-quasivariety | `[propext]` |

---

## 5. Independent Python Verification Summary

Running `verify_all.py` (stdlib-only, exit code 0) independently confirms:
- Exact equivalence between BCK-algebras with $N(i) = \binom{n-1}{i-1}$, BCC-algebras with $N(i) = \binom{n-1}{i-1}$, and isolated covering matchings across all non-isomorphic pointed posets for $n = 2, 3, 4, 5$ (1, 2, 5, 16 posets yielding 1, 3, 8, 30 valid `(poset, R)` pairs, 0 mismatches).
- Exhaustive verification over all labeled BCC-algebras of order 4 with $x \cdot y \in \{0, x, y\}$: 37 BCC = 37 BCK, 0 proper BCC, and exactly 1 algebra where every 0-subset is an ideal (the flat implicative BCK-algebra).
- Exhaustive verification of the bounded collapse (Problems 8 & 9) for $n = 2, 3, 4$ (1, 2, 7 bounded algebras, 0 discrepancies).
- Fibonacci counts $F_n$ on $n$-element chains for $n = 2, \dots, 7$ ($1, 2, 3, 5, 8, 13$).
- Direct-product counterexample $G_2 \times G_2$.

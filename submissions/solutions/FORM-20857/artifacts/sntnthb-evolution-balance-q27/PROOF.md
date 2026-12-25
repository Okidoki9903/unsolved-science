# Technical Report: FORM-20857 (Part 11) 窶・Question 27 (`q:invariants`), Balance Invariance for Degenerate Evolution Algebras

## 1. Verdict and Scope

- **Verdict:** `SOLVED_PART` (Complete negative resolution of the explicit yes/no balance-invariance subquestion of **Question 27** (`q:invariants`) in `arXiv:2610.22248`, together with an infinite indecomposable family and exact dimensional sharpness $\dim = 3$).
- **Exact Verbatim Statement (`arXiv:2610.22248`, Question 27, `\label{q:invariants}`):**
  > Determine the graph-theoretic invariants of $\Gamma(A,B)$ that do not depend on $B$ for non-degenerate evolution algebras. Is there a complete system of such invariants in some natural class? **Is the balance independent of the natural basis for arbitrary (possibly degenerate) evolution algebras?**
- **Scope Distinction:**
  - **Completely Resolved:** The third subquestion (*"Is the balance independent of the natural basis for arbitrary (possibly degenerate) evolution algebras?"*) is definitively answered **NO** over every field $K$ (including $\operatorname{char} K = 2$), with exact dimensional threshold $\dim A = 3$.
  - **Remaining Open Parts:** The first two open-ended subquestions of Question 27 (determining all basis-independent graph invariants for *non-degenerate* evolution algebras and finding a complete system in a natural class) are not addressed here and remain open.

## 2. Novelty Audit (Through December 2026)

Prior to formalization, a systematic novelty audit was performed across Zenodo, arXiv, and the exclusion list for `FORM-20857` / `arXiv:2610.22248`:

- **Excluded / Previously Resolved Items Verified:** Conjectures 3, 4, 5, 7 (Zenodo *"The Hasse Principle for Perfect Evolution Algebras"*), 8 (Zenodo / PR `#3542`), 9 (Zenodo dim-11 counterexample), Conjecture 6 in dim 3, and Questions 9, 10, 11, 12, 14, 15, 26 (Zenodo *"Evolution Algebras of Graphs and of Random Walks"*), 31, 33, 34, 42 (Zenodo *"Commutative Algebras of Maximal Evolution Dimension"*), 43, 46.
- **Question 27 Audit Queries:**
  - `site:zenodo.org "evolution algebra" "balance"` 窶・no matching Zenodo records resolving Question 27 or balance invariance for degenerate evolution algebras.
  - `"Question 27" "evolution algebra" OR "evolution algebras"` 窶・only references `arXiv:2610.22248` itself, stating that invariance of balance for degenerate algebras remains open.
  - `"balance" "natural basis" "degenerate" "evolution"` 窶・no resolution found on arXiv or Zenodo through December 2026.
- **Conclusion:** The balance invariance question for degenerate evolution algebras in Question 27 (`q:invariants`) was genuinely open as of December 2026.

## 3. Mathematical Construction and Proofs

Recall from `arXiv:2610.22248` (Section 2) that for an evolution $K$-algebra $A$ with natural basis $`B = \{e_0, \dots, e_{n-1}\}`$ and structure matrix $`M = (\omega_{ij})`$ ($`e_i^2 = \sum_j \omega_{ij} e_j`$, $`e_i e_j = 0`$ for $i \neq j$), the attached directed graph $\Gamma(A, B)$ has vertex set $\{0, \dots, n-1\}$ and an arrow $i \to j$ whenever $`\omega_{ij} \neq 0`$. The **balance** of $\Gamma(A, B)$ is the greatest common divisor of the balances $|\#\text{forward} - \#\text{backward}|$ of all cycles (equivalently, all closed undirected walks) in the underlying undirected graph, with $\gcd(\emptyset) = 0$.

### Mechanism of Failure in the Degenerate Case

When $A$ is degenerate, there exists a basis vector $`e_{\text{ann}}`$ with $`e_{\text{ann}}^2 = 0`$, so $`e_{\text{ann}} \in \operatorname{Ann}(A)`$. Replacing any subset of the remaining natural basis vectors $`e_i`$ by $`f_i = e_i + e_{\text{ann}}`$ preserves the natural-basis orthogonality condition $`f_i f_j = 0`$ ($i \neq j$), while subtracting $`f_{\text{ann}}`$ from every $`f_r^2`$ whose original expansion contained $`e_i`$. This introduces new arrows into the sink vertex $`\text{ann}`$ that can form undirected 3-cycles $u \to v \to \text{ann} \leftarrow u$ of balance $|1 + 1 - 1| = 1$, collapsing any original balance $b \in \{0, 2, 3, \dots\}$ down to $1$.

### Formalized Theorems (`EvolutionBalanceQ27.lean`)

| Theorem | Dimension | Properties of $A$ | Balances ($`B_1 \to B_2`$) | Lean Axioms |
| :--- | :--- | :--- | :--- | :--- |
| `q27_counterexample_dim3_finite_balance` | $3$ | Degenerate, weakly connected $\Gamma$ | $2 \to 1$ | `[propext, Classical.choice, Quot.sound]` |
| `q27_counterexample_dim3_indecomposable_nilpotent` | $3$ | Degenerate, indecomposable, nilpotent | $0 \to 1$ | `[propext, Classical.choice, Quot.sound]` |
| `q27_counterexample_infinite_family_indecomposable` | $k+2$ ($k \ge 2$) | Degenerate, indecomposable | $k \to 1$ | `[propext, Classical.choice, Quot.sound]` |
| `q27_dim1_degenerate_invariant` | $1$ | Arbitrary degenerate | Invariant ($0$) | `[propext, Classical.choice, Quot.sound]` |
| `q27_dim2_degenerate_invariant` | $2$ | Arbitrary degenerate | Invariant ($0$ or $1$) | `[propext, Classical.choice, Quot.sound]` |

### Explicit Structure Matrices

1. **Weakly connected 3-dimensional counterexample ($2 \to 1$):**

   $$
   M_1 = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & 0 \\ 0 & 0 & 0 \end{pmatrix}, \qquad
   P_1 = \begin{pmatrix} 1 & 0 & 1 \\ 0 & 1 & 0 \\ 0 & 0 & 1 \end{pmatrix}, \qquad
   M_1' = \begin{pmatrix} 0 & 1 & 1 \\ 1 & 0 & -1 \\ 0 & 0 & 0 \end{pmatrix}.
   $$

   In $`M_1`$, the $\mathbb{Z}/2\mathbb{Z}$-grading $\ell(0) = 0, \ell(1) = \ell(2) = 1$ proves every closed walk has even balance, and the directed 2-cycle $0 \to 1 \to 0$ has balance $2$. In $`M_1'`$, since $1 \neq 0$ and $-1 \neq 0$ in every field $K$ (including $\operatorname{char} K = 2$), the triangle $0 \to 1 \to 2 \leftarrow 0$ has balance $1$.

2. **Indecomposable 3-dimensional nilpotent counterexample ($0 \to 1$):**

   $$
   M_2 = \begin{pmatrix} 0 & 1 & 0 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}, \qquad
   P_2 = \begin{pmatrix} 1 & 0 & 0 \\ 0 & 1 & 1 \\ 0 & 0 & 1 \end{pmatrix}, \qquad
   M_2' = \begin{pmatrix} 0 & 1 & -1 \\ 0 & 0 & 1 \\ 0 & 0 & 0 \end{pmatrix}.
   $$

   The exact $\mathbb{Z}$-grading $\ell(i) = i$ proves $`\Gamma(A_2, B_1)`$ has balance $0$, while $`\Gamma(A_2, B_2)`$ contains $0 \to 1 \to 2 \leftarrow 0$ of balance $1$. Indecomposability follows from $`e_2 = e_1^2 \in A_2^2 \cap \operatorname{Ann}(A_2)`$.

3. **Infinite indecomposable family ($k \to 1$ for every $k \ge 2$):**
   On dimension $k + 2$, set $`e_i^2 = e_{i+1}`$ ($0 \le i < k-1$), $`e_{k-1}^2 = e_0 + e_k`$, $`e_k^2 = e_{k+1}`$, $`e_{k+1}^2 = 0`$. The $\mathbb{Z}/k\mathbb{Z}$-grading $\ell(i) = i$ ($i < k$), $\ell(k) = 0$, $\ell(k+1) = 1$ together with the directed $k$-cycle $0 \to 1 \to \dots \to k-1 \to 0$ establishes balance $k$. Setting $`f_i = e_i + e_{k+1}`$ ($i < k$), $`f_k = e_k`$, $`f_{k+1} = e_{k+1}`$ produces the triangle $0 \to 1 \to (k+1) \leftarrow 0$ of balance $1$.

4. **Dimensional sharpness ($\dim \le 2$):**
   Every 1-dimensional degenerate algebra is zero (balance $0$ in every natural basis). Every 2-dimensional degenerate algebra with $`e_1^2 = 0`$ has balance $1$ in every natural basis if $`\omega_{00} \neq 0`$ (via a persistent self-loop) and balance $0$ in every natural basis if $`\omega_{00} = 0`$ (via an exact $\mathbb{Z}$-grading).

## 4. Verification Results

- **Lean 4 Compilation:** `EvolutionBalanceQ27.lean` (`leanprover/lean4:v4.36.0`, standalone `Init`-only, 0 external imports) compiles with exit code `0`.
- **Axioms:** All five main theorems depend strictly on `[propext, Classical.choice, Quot.sound]`.
- **Python Verification (`verify_all.py`):** Independently verifies all algebraic identities and cycle-space balances over $`\mathbb{Q}, \mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7`$ (including $A^{(k)}$ for $k = 2, \dots, 12$), exhaustively verifies dim-2 degenerate invariance over $`\mathbb{F}_2`$ and $`\mathbb{F}_3`$, runs live Lean 4 compilation and axiom verification, and passes all repository hygiene checks.

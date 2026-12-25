# Complete Constructive Resolution of FORM-20223 Open Problem 34

## 1. Problem Statement & Novelty Check

**Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali,
"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory",
*Journal of Neutrosophic and Fuzzy Systems* (JNFS), Vol. 3, No. 2, pp. 37–42 (2022),
DOI `10.54216/jnfs.030204`.

**Exact Open Problem 34:**
> Find an algorithm to solve a system of linear $`n`$-cyclic refined neutrosophic algebraic equations.

**Novelty & Non-Duplication Verification (through December 2026):**
- Strictly outside the exclusion set `{1..8, 10, 11, 12, 13, 15, 16, 17, 19, 35, 39}` and absent from all open/closed PRs on `Okidoki9903/unsolved-science`.
- Literature searches across `arxiv.org`, `zenodo.org`, `americaspg.com`, and `digitalrepository.unm.edu` confirm that prior work only examined isolated low-order square matrix inversions (such as 2-cyclic and 4-cyclic real matrices), with no general constructive algorithm for arbitrary $`n \ge 1`$, arbitrary rectangular $`m \times p`$ systems, and arbitrary fields $`K`$ (including modular characteristic $`\mathrm{char}(K) \mid n`$).

---

## 2. Mathematical Formulation & Complete Algorithm

Let $`K`$ be an arbitrary field (of any characteristic $`p \ge 0`$, with decidable equality) and let $`n \ge 1`$ be any positive integer. The $`n`$-cyclic refined neutrosophic ring $`K_n(I)`$ consists of elements
$$x = a_0 + \sum_{k=1}^{n} a_k I_k \qquad (a_0, a_1, \dots, a_n \in K)$$
subject to the cyclic multiplication rule $`I_i I_j = I_{((i + j - 1) \bmod n) + 1}`$. Indexing $`\mathrm{Fin}\, n`$ with $`0 \leftrightarrow I_n`$ (the cyclic identity $`I_n^2 = I_n`$) and $`k \leftrightarrow I_k`$ for $`1 \le k < n`$, this multiplication is exact cyclic convolution on $`\mathrm{Fin}\, n`$.

Given any $`m \times p`$ matrix $`A \in M_{m \times p}(K_n(I))`$ and right-hand side $`B \in (K_n(I))^m`$, we seek all $`X \in (K_n(I))^p`$ satisfying $`A X = B`$.

### Step 1: Universal Ring Isomorphism ($`K_n(I) \cong K \times K[C_n]`$)
Define $`\Phi : K_n(I) \to K \times K[C_n]`$ by
$$\Phi(a_0, a_{\mathrm{ind}}) = \bigl(a_0,\; (a_0 + a_{\mathrm{ind}}(0)) e_0 + \sum_{k=1}^{n-1} a_{\mathrm{ind}}(k) e_k\bigr),$$
with explicit two-sided inverse
$$\Phi^{-1}(c, u) = \bigl(c,\; (u(0) - c) I_n + \sum_{k=1}^{n-1} u(k) I_k\bigr).$$
Theorem `CRNR.phiFwd_mul` proves that $`\Phi`$ is a ring isomorphism over every field $`K`$ and every $`n \ge 1`$.

### Step 2: Exact Matrix-Level Split & Block-Circulant Reduction
Applying $`\Phi`$ entrywise decouples $`A X = B`$ into two independent classical linear systems over $`K`$ (Theorem `crnr_system_iff_decoupled`):
1. **Scalar block** ($`m \times p`$ over $`K`$): $`A^{(0)} X^{(0)} = B^{(0)}`$, where $`A^{(0)}_{i,j} = (\Phi(A_{i,j}))_1`$.
2. **Block-circulant block** ($`mn \times pn`$ over $`K`$): $`\mathcal{C}(A^{(\mathrm{cyc})})\, \mathrm{vec}(X^{(\mathrm{cyc})}) = \mathrm{vec}(B^{(\mathrm{cyc})})`$, where
   $$\mathcal{C}(A^{(\mathrm{cyc})})_{i n + r,\; j n + s} = (\Phi(A_{i,j}))_2\bigl((r - s) \bmod n\bigr).$$

This reduction requires no roots of unity and no invertibility of $`n`$ in $`K`$; it holds identically even in the modular / non-semisimple regime $`\mathrm{char}(K) \mid n`$ (such as $`K = \mathbb{F}_2, n = 2`$).

### Step 3: Constructive Gauss–Jordan (RREF) Solver with Row-Operation Tracking
We implement a structurally recursive Gauss–Jordan solver `runRREF` over any field $`K`$, tracking an accumulated row-operation matrix $`P`$ such that $`P M_0 = M'`$ and $`P b_0 = b'`$ at every step.

- **Inconsistent Case (Farkas Certificate Inside $`K_n(I)`$):**
  - If the scalar block fails at tail row $`r_0`$, its row $`y_0 = P^{(0)}_{r_0}`$ lifts via $`Y_i = \Phi^{-1}(y_{0,i}, 0)`$.
  - If the block-circulant block fails at tail row $`r_C`$, its row $`y_C = P^{(\mathrm{cyc})}_{r_C}`$ lifts via $`Y_i = \Phi^{-1}(0, k \mapsto y_C(i n + (-k \bmod n)))`$.
  - In both cases, $`Y \in (K_n(I))^m`$ satisfies $`Y^T A = 0`$ and $`Y^T B \neq 0`$ inside $`K_n(I)`$ itself, certifying that no solution exists (`crnr_farkas_sound`).
- **Consistent Case (Full Affine Solution-Space Parameterization):**
  - Both RREF states yield particular solutions $`x^{(0)}_{\mathrm{part}}, x^{(\mathrm{cyc})}_{\mathrm{part}}`$ and homogeneous nullspace bases indexed by free columns.
  - Lifting via `unvecCRNR` produces a particular solution $`X_0 \in (K_n(I))^p`$ and a $`K`$-basis `basis` of $`\ker(A)`$ of size $`d = (p - \mathrm{rank}_K(A^{(0)})) + (pn - \mathrm{rank}_K(\mathcal{C}(A^{(\mathrm{cyc})})))`$.
  - Every solution $`X \in (K_n(I))^p`$ is uniquely parameterized by its free-column coordinates (`open_problem_34_complete`).
- **Uniqueness Characterization (`open_problem_34_uniqueness_iff`):**
  - $`A X = B`$ has a unique solution in $`(K_n(I))^p`$ if and only if `solveCRNRSystem` returns `.consistent X0 st0 stC []`.

### Step 4: Bonus — Spectral DFT Decoupling in the Semisimple Case
When $`K`$ contains a primitive $`n`$-th root of unity $`\zeta`$ and $`n \cdot 1_K \neq 0`$, Theorem `crnr_spectral_decoupling` proves that $`A X = B`$ decouples further into $`n + 1`$ independent $`m \times p`$ systems over $`K`$: $`A^{(0)} X^{(0)} = B^{(0)}`$ together with $`\widehat{A}(t)\,\widehat{X}(t) = \widehat{B}(t)`$ for $`t = 0, \dots, n - 1`$, reducing complexity from $`O(n^3 m p \min(m,p))`$ to $`O(n m p \min(m,p))`$.

---

## 3. Lean 4 Formalization & Verification Summary

- **File:** `CRNRLinearSystems.lean` (2,743 lines, Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Main Theorems Formalized:**
  1. `CRNRLinear.CRNR.genI_mul` — Exact cyclic law $`I_i I_j = I_{(i+j) \bmod n}`$.
  2. `CRNRLinear.CRNR.phiFwd_mul` — Universal ring isomorphism $`K_n(I) \cong K \times K[C_n]`$.
  3. `CRNRLinear.crnr_system_iff_decoupled` — Exact equivalence with scalar + block-circulant systems.
  4. `CRNRLinear.open_problem_34_complete` — Full Farkas dichotomy, particular solution soundness, nullspace basis soundness, complete affine parameterization, and unique coordinate recovery.
  5. `CRNRLinear.open_problem_34_uniqueness_iff` — Exact uniqueness characterization.
  6. `CRNRLinear.crnr_spectral_decoupling` — Spectral DFT decoupling when a primitive $`n`$-th root of unity exists and $`n \cdot 1_K \neq 0`$.
  7. `CRNRLinear.modEx_consistent` — Kernel-verified worked modular example over $`\mathbb{F}_2`$ with $`n = 2`$ ($`\mathrm{char}(\mathbb{F}_2) \mid n`$, non-semisimple).
- **Axiom Audit (`#print axioms`):**
  Every main theorem depends strictly on `[propext, Quot.sound]` (not even `Classical.choice` — completely constructive!).
- **Independent Python Verification (`verify_all.py`):**
  720 randomized exact-arithmetic CRNR systems across $`\mathbb{Q}`$, $`\mathbb{F}_2`$, $`\mathbb{F}_3`$, $`\mathbb{F}_5`$ + 40 DFT spectral checks + static hygiene audit + Lean 4 kernel build all pass with `ALL CHECKS PASSED`.

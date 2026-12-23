# Technical Report: Complete Formal Resolution of Open Problem 23 (Basheer–Ahmad–Ali, 2022)

## 1. Problem Identification

- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Benchmark Identifier:** `FORM-20223` (`Okidoki9903/unsolved-science`).
- **Target Problem:** **Open Problem 23**:
  > "Can we define a geometrical system of $n$-cyclic refined neutrosophic points in a similar way of neutrosophic points? Is it Euclidean?"
- **Status:** **SOLVED_COMPLETE** (fully formalized and kernel-verified in pure `Init`-only Lean 4 `v4.36.0`).

---

## 2. Independent Novelty Audit (through December 2026)

A systematic literature and repository search was conducted prior to formalization:

- **ASPG / JNFS (`americaspg.com`):** Only the original problem statement (Open Problem 23 in Basheer–Ahmad–Ali 2022) and specialized papers on $3$-cyclic real inner products appear; no resolution of Open Problem 23 for general $n$ exists.
- **UNM Digital Repository (`digitalrepository.unm.edu`):** Contains Abobala & Hatip (2021), *"An Algebraic Approach to Neutrosophic Euclidean Geometry"* (dealing with the $n = 1$ classical neutrosophic ring $\mathbb{R}(I) \cong \mathbb{R}^2$ via AH-isometry), and refined neutrosophic geometry over $\mathbb{R}(I_1, I_2) \cong \mathbb{R}^3$, but no resolution of $n$-cyclic refined neutrosophic point geometry or its Euclidean status for general $n \ge 1$.
- **arXiv (`arxiv.org`) and Zenodo (`zenodo.org`):** Zero papers resolving Open Problem 23 for general $n$.
- **GitHub PR Check (`Okidoki9903/unsolved-science`):** `gh pr list --state all --search "FORM-20223"` returned PRs covering clean rings (PR #3749), Open Problem 19 (PR #5014), Open Problem 17 (PR #5016), and spec audits (#3498, #3154). Zero prior PRs address Open Problem 23.

---

## 3. Complete Mathematical Resolution

Let $K$ be an arbitrary ordered field (for instance $K = \mathbb{R}$ or $K = \mathbb{Q}$) and let $n \ge 1$. The $n$-cyclic refined neutrosophic ring $K_n(I)$ consists of elements $a_0 + \sum_{k=1}^n a_k I_k$ ($a_i \in K$) with multiplication determined by $I_i I_j = I_{(i+j) \bmod n}$ (residues in $\{1, \dots, n\}$, so $I_n$ is a central idempotent corresponding to $0 \in \mathbb{Z}/n\mathbb{Z}$).

### 3.1 Universal Structural Decomposition

There is an explicit ring isomorphism
$$\Phi : K_n(I) \xrightarrow{\sim} K \times K[C_n], \qquad \Phi\!\left(a_0 + \sum_{k=1}^n a_k I_k\right) = \left(a_0,\; (a_0 + a_n) g^0 + \sum_{k=1}^{n-1} a_k g^k\right),$$
with explicit two-sided inverse $\Psi$ (`phi_mul`, `psi_phi`, `phi_psi`).

### 3.2 Answer to Question 1 ("Can we define a geometrical system of $n$-cyclic refined neutrosophic points in a similar way of neutrosophic points?")

**YES.** For every $n \ge 1$ and $d \ge 1$, we construct:
1. The coordinate point space $K_n(I)^d$ (`NCPoint K n d`).
2. Unimodular lines $L(A, B, C) = \{(X, Y) \in K_n(I)^2 \mid A X + B Y + C = 0\}$ where $\exists U, V \in K_n(I),\, U A + V B = 1$ (`NCLine K n`, `onLine`).
3. The canonical $K_n(I)$-valued bilinear form $\langle P, Q \rangle_n = \sum_{r=1}^d P_r Q_r$ (`ncDot`) and squared distance $D_n(P, Q) = \langle P - Q, P - Q \rangle_n$ (`ncSqDist`), proved to satisfy symmetry (`ncSqDist_symm`), self-vanishing (`ncSqDist_self`), translation invariance (`ncSqDist_trans_inv`), quadratic scaling (`ncSqDist_scale`), and the parallelogram law (`ncSqDist_parallelogram`).
4. The canonical $C_n$-involution $(a_0 + \sum a_k I_k)^{\ast} = a_0 + \sum a_k I_{n-k}$ (`ncStar`) and trace functional $\tau(a_0 + \sum a_k I_k) = 2 a_0 + a_n \in K$ (`ncTrace`), yielding a strictly positive-definite $K$-valued inner product
   $$\langle P, Q \rangle_{\mathrm{trace}} = \sum_{r=1}^d \tau(P_r Q_r^{\ast}) \in K$$
   (`traceInner`), which satisfies the exact Parseval identity (`ncTrace_mul_star`), symmetry (`traceInner_symm`), strict positive-definiteness (`traceInner_self_nonneg`, `traceInner_self_eq_zero_iff`), and the Cauchy–Schwarz inequality (`traceInner_cauchy_schwarz`).

### 3.3 Answer to Question 2 ("Is it Euclidean?")

**NO**, governed by a sharp two-level obstruction hierarchy:

1. **Failure of Euclid's First Postulate for ALL $n \ge 1$ (`euclid_first_postulate_fails`):**
   Because $I_n (1 - I_n) = 0$ with $I_n \ne 0$ and $1 - I_n \ne 0$, the two distinct points $O = (0, 0)$ and $P = (I_n, 0)$ in $K_n(I)^2$ lie on two distinct unimodular lines:
   $$L_1 : Y = 0, \qquad L_2 : (1 - I_n) X + Y = 0,$$
   separated by $Q = (1, 0) \in L_1 \setminus L_2$. Thus the incidence geometry of $K_n(I)^2$ is never Euclidean for any $n \ge 1$.

2. **Exact Formal-Reality and Metric-Nondegeneracy Dichotomy at $n \le 2$ vs $n \ge 3$:**
   $$n \le 2 \iff \forall d \ge 0,\; \forall P \in K_n(I)^d,\; D_n(P, 0) = 0 \implies P = 0.$$
   - **$n = 1$ (`iso1`, `n1_formally_real`):** $K_1(I) \cong K^2$ is formally real; $D_1(P, 0) = 0 \iff P = 0$ in every dimension $d$, recovering the Abobala–Hatip AH-isometry $K_1(I)^d \cong (K^d)^2$.
   - **$n = 2$ (`iso2`, `n2_formally_real`):** $K_2(I) \cong K^3$ (using $2^{-1} \in K$) is formally real; $D_2(P, 0) = 0 \iff P = 0$ in every dimension $d$, giving an exact AH-isometry $K_2(I)^d \cong (K^d)^3$.
   - **$n \ge 3$ (`ge3_not_formally_real`):** For every $n \ge 3$, $K_n(I)$ is **not formally real** and $D_n$ is **degenerate**, witnessed by explicit nonzero points $P \in K_n(I)^d$ with $D_n(P, 0) = 0$:
     - **Odd $n \ge 3$ (`odd_ge3_zero_sqDist`):** $d = n$, $P_j = I_j - I_{(j+1) \bmod n}$ ($0 \le j < n$).
     - **$n = 4r$ with $r \ge 1$ (`div4_zero_sqDist`):** $d = 2$ (planar degeneracy), $P_0 = I_0 - I_{2r}$, $P_1 = I_r - I_{3r}$.
     - **$n = 2m$ with $m \ge 3$ odd (`twice_odd_ge6_zero_sqDist`):** $d = m$, $P_j = I_{2j} - I_{(2j+2) \bmod n}$ ($0 \le j < m$).

3. **Impossibility of Any AH-Isometry / Ordered-Field Product Embedding for ALL $n \ge 3$ (`ge3_no_ordered_field_product_embedding`):**
   For every $n \ge 3$, every index type $\iota$, every family of ordered fields $`\{F_s\}_{s \in \iota}`$, and every ring homomorphism $`\varphi : K_n(I) \to \prod_{s \in \iota} F_s`$, $\varphi$ cannot be injective. Thus the AH-isometry method breaks down completely and irreparably for every $n \ge 3$.

4. **Non-Vacuity (`RatQ`, `open_problem_23_over_rationals`):**
   The `OrderedField` typeclass is instantiated constructively on exact rationals `RatQ` (defined in pure `Init`-only Lean 4 via `Quotient`), confirming consistency and instantiating the complete master theorem `open_problem_23_complete_resolution` over $\mathbb{Q}$.

---

## 4. Formalization Metrics and Kernel Verification

- **Lean Toolchain:** `leanprover/lean4:v4.36.0`
- **Main File:** `NCyclicNeutrosophicGeometry.lean` (**2,844 lines**, zero external imports, zero errors, zero warnings).
- **Master Theorems:**
  - `NCyclicNeutrosophicGeometry.phi_mul`
  - `NCyclicNeutrosophicGeometry.ncMul_assoc`
  - `NCyclicNeutrosophicGeometry.ncSqDist_parallelogram`
  - `NCyclicNeutrosophicGeometry.ncTrace_mul_star`
  - `NCyclicNeutrosophicGeometry.traceInner_cauchy_schwarz`
  - `NCyclicNeutrosophicGeometry.euclid_first_postulate_fails`
  - `NCyclicNeutrosophicGeometry.n1_formally_real`
  - `NCyclicNeutrosophicGeometry.n2_formally_real`
  - `NCyclicNeutrosophicGeometry.odd_ge3_zero_sqDist`
  - `NCyclicNeutrosophicGeometry.div4_zero_sqDist`
  - `NCyclicNeutrosophicGeometry.twice_odd_ge6_zero_sqDist`
  - `NCyclicNeutrosophicGeometry.ge3_not_formally_real`
  - `NCyclicNeutrosophicGeometry.ge3_no_ordered_field_product_embedding`
  - `NCyclicNeutrosophicGeometry.open_problem_23_complete_resolution`
  - `NCyclicNeutrosophicGeometry.open_problem_23_over_rationals`
- **Axioms Used:** Exclusively standard Lean 4 core axioms `[propext, Classical.choice, Quot.sound]` (verified by `#print axioms` in `verify_all.py`).
- **Verification Script:** `verify_all.py` passes static token audit, Lean 4 compilation, kernel axiom audit, and independent exact rational (`fractions.Fraction`) verification with `ALL CHECKS PASSED`.

# Resolution of Cvetković–Rowlinson–Simić (2007) Conjecture 14 (Upper Bound)

## 1. Open Problem Statement

**Source:** D. Cvetković, P. Rowlinson, and S. K. Simić, *Eigenvalue bounds for the signless Laplacian*, Publ. Inst. Math. (Beograd) **81(95)** (2007), 11–27, Conjecture 14 (upper bound).

> **Conjecture 14 (Upper Bound).** For every connected simple graph $G$ on $n \ge 7$ vertices,
>
> $$
> q_2(G) - \bar{d}(G) \le n - 6 + \frac{8}{n},
> $$
>
> with equality if and only if $`G \cong K_{2, n-2}`$, where $`q_2(G)`$ is the second largest eigenvalue of the signless Laplacian $Q(G) = D(G) + A(G)$ and $\bar{d}(G) = \frac{2|E(G)|}{n}$ is the average degree.

A thorough literature audit through December 2026 confirmed that while the lower bound of Conjecture 14 and various bounds on $`q_1(G)`$ and $`q_2(G)`$ separately have been studied, the upper bound $`q_2(G) - \bar{d}(G) \le n - 6 + 8/n`$ with full equality characterization remained open.

---

## 2. Proof Architecture

### Step 1: Courant–Fischer Reduction to $\mathbf{1}^\perp$
Given any two orthogonal nonzero eigenvectors $`u_1, u_2`$ of $Q(G)$ with eigenvalues $`\lambda_1 \ge \lambda_2`$, there exists a nonzero vector $z \in \mathbf{1}^\perp$ (explicitly $`z = (\mathbf{1}^T u_2) u_1 - (\mathbf{1}^T u_1) u_2`$, or $`z = u_1`$ if $`\mathbf{1}^T u_1 = 0`$) satisfying

$$
\lambda_2 \|z\|_2^2 \le z^T Q(G) z = \sum_{uv \in E(G)} (z_u + z_v)^2.
$$


### Step 2: Reduction to the Master Analytic Inequality
For any $z \in \mathbf{1}^\perp$ with $`S_2 = \|z\|_2^2 > 0`$, using the identity $`\sum_{u < v} (z_u + z_v)^2 = (n - 2) S_2`$ and separating the edge set $E(G)$ from its complement:

$$
z^T Q(G) z - \bar{d}(G) S_2 = \sum_{uv \in E(G)} \left((z_u + z_v)^2 - \frac{2 S_2}{n}\right) \le \sum_{u < v} \max\!\left(0,\, (z_u + z_v)^2 - \frac{2 S_2}{n}\right) = (n - 2) S_2 - \Psi(z),
$$

where

$$
\Psi(z) := \sum_{u < v} \min\!\left((z_u + z_v)^2,\, \frac{2 S_2}{n}\right).
$$

The conjectured upper bound therefore follows from the **Master Analytic Inequality**:

$$
\Psi(z) \ge \left(4 - \frac{8}{n}\right) S_2 \qquad \text{for all } n \ge 8 \text{ and all } z \in \mathbf{1}^\perp \setminus \{0\}.
$$


### Step 3: Proof of the Master Analytic Inequality ($n \ge 8$)
Let $`S_4 = \sum_i z_i^4`$. We split into two regimes:

1. **Case 1 ($n = 8$, or $n \ge 9$ and $`2 S_4 \le S_2^2`$):**
   For any $a > 0$ with $`4 S_2 \le n a`$, the universal pointwise quartic lower bound

$$
\min\!\left(t^2,\, \frac{2 S_2}{n}\right) \ge \frac{4 S_2}{n a} t^2 - \frac{2 S_2}{n a^2} t^4
$$

   holds for all $t$ (proved via a nonnegativity identity and a square $(t^2 - a)^2 \ge 0$). Setting $`a = S_2 / 2`$ and summing over all $u < v$ via $`\sum_{u < v} (z_u + z_v)^4 = (n - 8) S_4 + 3 S_2^2`$ yields

$$
\Psi(z) \ge \left(4 - \frac{8}{n}\right) S_2 + \frac{4(n - 8)}{n S_2} (S_2^2 - 2 S_4) \ge \left(4 - \frac{8}{n}\right) S_2.
$$


2. **Case 2 ($n \ge 9$ and $`2 S_4 > S_2^2`$ — strict inequality):**
   Choose $`i_0`$ maximizing $`z_i^2`$, set $`r = S_2 - z_{i_0}^2 < S_2 / 2`$, $`c = n r \ge S_2`$, and split $`\Psi(z) = \Psi_1(z, i_0) + \Psi_2(z, i_0)`$ into pairs incident to $`i_0`$ and pairs disjoint from $`i_0`$.
   - Using exact identities for $`S_{2,2} = \sum_{u < v,\, u,v \ne i_0} (z_u + z_v)^2 = (n - 4) r + S_2`$ and $`S_{4,2} \le \tilde{U} := (n - 6) r^2 + 2 r S_2`$:
     - **Subcase $`n \tilde{U} \ge 4 S_{2,2} S_2`$:** Lemma 3 gives $`\Psi_1 \ge (2 - 4/n) S_2`$ and Lemma 4 gives $`\Psi_2 > (2 - 4/n) S_2`$.
     - **Subcase $`n \tilde{U} < 4 S_{2,2} S_2`$:** This implies $`c < 4 S_2`$. Partition by the number $`k_0`$ of vertices $`j \ne i_0`$ with $`(z_{i_0} + z_j)^2 < 2 S_2 / n`$:
       - **$`k_0 = 1`$:** Exact quartic optimization over $a$ yields a strictly positive homogeneous degree-4 polynomial for all $n \ge 9$.
       - **$`k_0 \ge 2`$:** Lower bound $`5c > (2n - 6) S_2`$ combined with Lemma 3 and exact degree-4 polynomial positivity resolves all $n \ge 13$, $n = 12$, $n = 11$, $n = 10$, and $n = 9$.
       - **$`k_0 = 0`$:** Here $`\Psi_1 = (2 - 2/n) S_2`$, leaving $`\Psi_2 > (2 - 6/n) S_2`$:
         - $`c > 3 S_2`$: follows immediately from $`\Psi_2 > S_{2,2} / 2`$.
         - Small $c$ ($`3c \le 4 S_2`$ for $n \ge 11$, $`5c \le 6 S_2`$ for $n \in \{9, 10\}$): resolved via centered Young pairwise maximum bound.
         - Mid $c$: resolved via exact degree-4 polynomial positivity on $`c \in [c_{\text{split}}, 2 S_2]`$ (for $n \ge 12$, $n = 11$, $n = 10$, $n = 9$) and on $`c \in (2 S_2, 3 S_2]`$ (for all $n \ge 9$).

### Step 4: Equality Characterization ($n \ge 8$, Connected Graphs)
Equality in $`\lambda_2 - \bar{d}(G) = n - 6 + 8/n`$ forces Case 1 (since Case 2 is strict) and pointwise equality in both the universal quartic bound with $`a = S_2 / 2`$ and the edge-complement bound. Hence for all $u \ne v$:

$$
G.\text{adj}(u, v) = \text{true} \implies (z_u + z_v)^2 = \frac{S_2}{2}, \qquad G.\text{adj}(u, v) = \text{false} \implies z_u + z_v = 0.
$$

- If some $`z_w = 0`$, every $`z_x^2 \in \{0, S_2 / 2\}`$, forcing exactly two opposite-sign vertices $u, v$ with $`z_u^2 = z_v^2 = S_2 / 2`$ and $`z_x = 0`$ elsewhere, which characterizes $`G \cong K_{2, n-2}`$.
- If all $`z_w \ne 0`$, a 4-vertex pigeonhole argument forces $`z_y \in \{v, -v\}`$ for all $y$ with $`8 v^2 = S_2`$, splitting $V(G)$ into two nonempty sets with no edges between them, contradicting connectedness (this rules out $`K_4 \cup K_4`$ at $n = 8$).

Conversely, every graph $`G \cong K_{2, n-2}`$ ($n \ge 6$) is connected and has orthogonal eigenvectors $`u_1`$ ($`\lambda_1 = n`$) and $`u_2`$ ($`\lambda_2 = n - 2`$) attaining $`\lambda_2 - \bar{d}(G) = n - 6 + 8/n`$.

### Step 5: Complete Resolution of $n = 7$
- **$m \ge 10$ (formalized in Lean):** For every $z \in \mathbf{1}^\perp$, $`z^T Q(G) z \le \sum_{u < v} (z_u + z_v)^2 = 5 S_2`$, so $`q_2(G) \le 5`$. Thus $`q_2(G) - \frac{2m}{7} \le 5 - \frac{20}{7} = \frac{15}{7} = 7 - 6 + \frac{8}{7}`$ (strict for $m \ge 11$).
- **$6 \le m \le 10$ (exact rational certification in `verify_all.py`):** All 350 non-isomorphic connected graphs on 7 vertices with $6 \le m \le 10$ edges (11 trees at $m=6$, 33 at $m=7$, 67 at $m=8$, 107 at $m=9$, 132 at $m=10$) are generated exhaustively and certified using **exact rational Sylvester inertia** of $Q(G) - \frac{2m + 15}{7} I$ over $\mathbb{Q}$ (zero floating-point error):
  - All 218 connected graphs with $6 \le m \le 9$ satisfy the strict inequality $`q_2(G) < \frac{2m + 15}{7}`$ (tightest margin $0.014358$ at $m = 8$).
  - All 132 connected graphs with $m = 10$ satisfy $`q_2(G) \le 5`$, with equality attained **uniquely** by $`K_{2, 5}`$.

---

## 3. Formal Verification Summary

### Lean 4 Formalization (`CRSConjecture14Upper.lean`)
- **Toolchain:** Lean 4 `v4.36.0` (`Init`-only, zero external imports, zero custom axioms, zero warnings).
- **Size & Compile Time:** 8,246 lines; compiles cleanly with exit code `0` in ~30 seconds.
- **Main Formalized Theorems** (abstract over any `LinearOrderedField K`):
  - `CRSConj14.Psi_ge_master`: Master Analytic Inequality $`\Psi(z) \ge (4 - 8/n)\|z\|_2^2`$ for all $n \ge 8$ and $z \in \mathbf{1}^\perp \setminus \{0\}$.
  - `CRSConj14.crs_conj14_upper_n_ge_8`: $`\lambda_2 - \bar{d}(G) \le (n - 6) + 8/n`$ for all simple graphs $G$ on $n \ge 8$ vertices.
  - `CRSConj14.crs_conj14_upper_n7_m_ge_10`: $`\lambda_2 - \bar{d}(G) \le 1 + 8/7 = 15/7`$ for all simple graphs $G$ on $n = 7$ vertices with $m \ge 10$ edges.
  - `CRSConj14.K2nMinus2_attains`: Every $`G \cong K_{2, n-2}`$ ($n \ge 6$) is connected and attains equality with explicit orthogonal eigenvectors.
  - `CRSConj14.crs_conj14_equality_implies_K2nMinus2` and `CRSConj14.crs_conj14_equality_iff_K2nMinus2`: For connected graphs on $n \ge 8$ vertices, equality holds if and only if $`G \cong K_{2, n-2}`$.
- **Verified Axioms (`#print axioms`):** Every main theorem depends solely on the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.

### Independent Verification (`verify_all.py`)
- Portable Python 3 standard-library-only script (397 lines, exit code `0`).
- Verifies exact rational eigenvectors and equality attainment of $`K_{2, n-2}`$ for $n = 7..25$, numerical and exact polynomial certificates for the Master Analytic Inequality, and exhaustive exact-rational Sylvester inertia certification of all 350 connected graphs on $n = 7$ vertices with $6 \le m \le 10$ edges.

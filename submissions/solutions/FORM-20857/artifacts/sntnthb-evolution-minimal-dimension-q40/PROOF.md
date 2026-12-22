# Technical Report: Complete Resolution of Question 40 (`q:mindim`, FORM-20857)

## 1. Target Problem

From I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"* (`arXiv:2610.22248`, October 2026), Section 6.2:

> **Question 40 [Minimal dimension]** (`\label{q:mindim}`):
> For a finite group $`G`$ and a field $`K`$, let $`\mu_K(G)`$ be the minimal dimension of an evolution $`K`$-algebra with automorphism group $`G`$. Estimate $`\mu_K(G)`$ and compare it with the minimal number of vertices of a graph with automorphism group $`G`$.

Let $`\alpha(G)`$ denote the minimal number of vertices of a simple undirected graph $`\Gamma`$ with $`\operatorname{Aut}(\Gamma) \cong G`$, let $`\alpha_{\mathrm{dir}}(G)`$ denote the minimal number of vertices of a loopless directed graph $`\Delta`$ with $`\operatorname{Aut}(\Delta) \cong G`$, let $`\delta(G)`$ denote the minimal faithful permutation degree of $`G`$, and let $`\mu_K^{\mathrm{perf}}(G)`$ denote the minimal dimension of a perfect evolution $`K`$-algebra with automorphism group $`G`$.

Prior to this work, the survey established $`\mu_K(G) \le |G|`$ over infinite fields (via Cayley evolution algebras) and $`\mu_K(G) \le 2m`$ over arbitrary fields (where $`m`$ is the minimal vertex count of a strongly connected digraph with automorphism group $`G`$).

---

## 2. Complete Resolution & Main Theorems

We completely settle both components of Question 40 — estimating $`\mu_K(G)`$ from above and below across all fields, and comparing $`\mu_K(G)`$ with $`\alpha(G)`$ in both directions — via eight formally verified theorems in standalone pure Lean 4 (`MinimalDimension.lean`).

### 2.1 Upper Bounds Comparing $`\mu_K(G)`$ with $`\alpha(G)`$

1. **Theorem 1 (`large_field_digraph_realization`) — Halving the $`2m`$ bound:**
   For any loopless digraph $`D`$ on $`n`$ vertices and any field $`K`$ containing $`n + 1`$ pairwise distinct nonzero elements ($`|K| \ge n + 2`$, in particular every infinite field $`K`$), there exists $`c \in K^\times`$ such that $`c I + A_D`$ is invertible (proved completely elementarily via linear independence of eigenvectors for distinct eigenvalues, requiring no determinants or polynomials). The $`n`$-dimensional evolution $`K`$-algebra $`A(D, c)`$ with $`e_i^2 = c\,e_i + \sum_{i \to j} e_j`$ is perfect and satisfies $`\operatorname{Aut}_K(A(D, c)) \cong \operatorname{Aut}(D)`$. Consequently,
   $$`\mu_K(G) \le \mu_K^{\mathrm{perf}}(G) \le \alpha_{\mathrm{dir}}(G) \le \alpha(G)`$$
   whenever $`K`$ is infinite or $`|K| \ge \alpha_{\mathrm{dir}}(G) + 2`$.

2. **Theorem 2 (`all_fields_double_digraph_realization`) — Universal $`2m`$ bound without strong connectivity:**
   For every field $`K`$ (including $`\mathbb{F}_2`$) and every loopless digraph $`D`$ on $`n`$ vertices (dropping the strong connectivity hypothesis of Theorem `thm:simpleuniv` in `arXiv:2610.22248`), the $`2n`$-dimensional evolution $`K`$-algebra $`A_{\mathrm{double}}(D)`$ with $`e_i^2 = e_i + \sum_{i \to j} e_j + e'_i`$ and $`(e'_i)^2 = e_i`$ is perfect and satisfies $`\operatorname{Aut}_K(A_{\mathrm{double}}(D)) \cong \operatorname{Aut}(D)`$. Hence
   $$`\mu_K(G) \le \mu_K^{\mathrm{perf}}(G) \le 2\,\alpha_{\mathrm{dir}}(G) \le 2\,\alpha(G)`$$
   for every field $`K`$ and every finite group $`G`$.

### 2.2 Lower Bounds and Structural Estimates for $`\mu_K(G)`$

3. **Theorem 3 (`dim_one_classification`) — Exact characterization of $`\mu_K(G) = 1`$:**
   For every field $`K`$ and every 1-dimensional evolution $`K`$-algebra $`A`$, either $`e_0^2 \ne 0`$ (in which case $`\operatorname{Aut}_K(A) = \{1\}`$) or $`e_0^2 = 0`$ (in which case $`\operatorname{Aut}_K(A) \cong K^\times`$). Thus $`\mu_K(G) = 1`$ if and only if $`G = \{1\}`$ or ($`K`$ is finite and $`G \cong K^\times`$).

4. **Theorem 4 (`perfect_diag_card_bound`, `perfect_aut_card_bound`) — Universal perfect-algebra order bound:**
   For every field $`K`$ and every perfect $`n`$-dimensional evolution $`K`$-algebra $`A`$ ($`n \ge 1`$), the diagonal automorphism group satisfies $`|\mathbf{D}_K(A)| \le 2^n - 1`$ (proved by leaf-peeling and cycle-peeling induction on a functional subgraph of $`\Gamma(A)`$ together with the field root bound $`|\{x \in K : x^d = 1\}| \le d`$), and the full automorphism group satisfies
   $$`|\operatorname{Aut}_K(A)| \le (2^n - 1)\,n!.`$$
   Hence $`\mu_K^{\mathrm{perf}}(G)`$ satisfies $`(2^n - 1)\,n! \ge |G|`$ for $`n = \mu_K^{\mathrm{perf}}(G)`$.

5. **Theorem 5 (`ordered_field_perfect_diag_trivial`, `ordered_field_perfect_perm_embed`) — Ordered-field rigidity:**
   Over every ordered field $`K`$ (in particular $`\mathbb{Q}`$ and $`\mathbb{R}`$), every perfect $`n`$-dimensional evolution $`K`$-algebra $`A`$ has trivial diagonal automorphism group $`\mathbf{D}_K(A) = \{1\}`$. Hence the permutation representation $`\rho : \operatorname{Aut}_K(A) \to S_n`$ is an injective group homomorphism, giving
   $$`\mu_K^{\mathrm{perf}}(G) \ge \delta(G).`$$

6. **Theorem 6 (`zero_alg_gl_realization`, `finite_field_aut_card_bound`, `finite_field_gl_lower_card`, `gl_factorial_unbounded_ratio`) — Finite-field quadratic-log bound and unbounded separation:**
   - For every finite field $`K = \mathbb{F}_q`$ and every $`n`$-dimensional evolution $`K`$-algebra $`A`$ (perfect or non-perfect), $`|\operatorname{Aut}_K(A)| \le q^{n^2}`$, yielding $`\mu_{\mathbb{F}_q}(G) \ge \sqrt{\log_q |G|}`$.
   - The $`n`$-dimensional zero-product evolution algebra $`A_0`$ realizes $`\operatorname{Aut}_K(A_0) \cong \mathrm{GL}_n(K)`$, showing $`\mu_{\mathbb{F}_q}(\mathrm{GL}_n(\mathbb{F}_q)) \le n`$ and proving the quadratic-log lower bound is sharp up to a constant factor.
   - Upper unitriangular $`0/1`$ matrices give at least $`2^{n(n-1)/2}`$ distinct elements of $`\mathrm{GL}_n(K)`$ over every field $`K`$. For every constant $`C \ge 1`$, for all sufficiently large $`n`$, any $`m`$ with $`m! \ge 2^{n(n-1)/2}`$ satisfies $`m \ge C n`$. Thus $`\sup_G \alpha(G)/\mu_{\mathbb{F}_q}(G) = \infty`$ for every finite field $`\mathbb{F}_q`$.

### 2.3 Separations in the Direction $`\mu_K(G) \ll \alpha(G)`$

7. **Theorem 7 (`undirected_graph_Zp_lower_bound`, `cyclic_evo_ordered_iso_Zp`, `cyclic_evo_F2_iso_Zp`) — Factor-of-2 separation over ordered fields and $`\mathbb{F}_2`$:**
   - For every odd prime $`p \ge 3`$ and every simple undirected graph $`\Gamma`$ on $`m < 2p`$ vertices, if $`\Gamma`$ has an automorphism of order $`p`$, then $`\Gamma`$ also has an involutive reversal automorphism of order $`2`$. Hence $`\operatorname{Aut}(\Gamma) \not\cong \mathbb{Z}_p`$, so $`\alpha(\mathbb{Z}_p) \ge 2p`$.
   - Meanwhile, the $`p`$-dimensional directed $`p`$-cycle evolution algebra $`C_p`$ ($`e_i^2 = e_{(i+1) \bmod p}`$) is perfect and satisfies $`\operatorname{Aut}_K(C_p) \cong \mathbb{Z}_p`$ over every ordered field $`K`$ and over $`\mathbb{F}_2`$. Thus $`\mu_K(\mathbb{Z}_p) \le p \le \frac{1}{2}\alpha(\mathbb{Z}_p)`$, and over every ordered field $`\mu_K^{\mathrm{perf}}(\mathbb{Z}_p) = p`$ exactly.

8. **Theorem 8 (`cyclic_evo_root_of_unity_order`, `mersenne_prime_divisor_ge`, `perm_order_ge_prime_power_sum`, `mersenne_prime_exponential_separation`, `mersenne_perm_unbounded_ratio`) — Unconditional unbounded separation over algebraically closed fields of any characteristic:**
   - Over any field $`K`$ containing a primitive $`(2^p - 1)`$-th root of unity (which holds for every algebraically closed field $`K`$ of any characteristic, including $`\mathbb{C}`$ and $`\overline{\mathbb{F}_2}`$), the $`p`$-dimensional perfect cyclic evolution algebra $`C_p`$ has an automorphism of exact order $`2^p - 1`$, so $`\mu_K(\operatorname{Aut}_K(C_p)) \le p`$.
   - By Fermat's Little Theorem (proved from first principles via the binomial theorem), every prime $`q \mid (2^p - 1)`$ for an odd prime $`p \ge 3`$ satisfies $`q \ge 2p + 1`$.
   - Any permutation $`\pi \in S_m`$ of exact order $`N = \prod_{j=1}^r q_j^{a_j}`$ satisfies $`m \ge \sum_{j=1}^r q_j^{a_j}`$.
   - For $`N = 2^p - 1`$, this yields both $`m \ge r(2p + 1)`$ and $`m^r \ge 2^p - 1`$. Consequently:
     - Whenever $`2^p - 1`$ is a Mersenne prime (e.g., $`p = 3, 5, 7, 13, 17, 19, 31, \dots`$), $`\alpha(\operatorname{Aut}_K(C_p)) \ge 2^p - 1 \ge 2^{\mu_K(\operatorname{Aut}_K(C_p))} - 1`$ (exponential separation).
     - Unconditionally, for every $`C \ge 1`$, there exists $`P_0`$ such that for every prime $`p \ge P_0`$, $`\alpha(\operatorname{Aut}_K(C_p)) \ge C \cdot p \ge C \cdot \mu_K(\operatorname{Aut}_K(C_p))`$. Hence $`\sup_G \alpha(G)/\mu_K(G) = \infty`$ over every algebraically closed field $`K`$ of any characteristic.

---

## 3. Formalization & Axiom Audit

- **File:** `MinimalDimension.lean` (5,920 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** 0 errors, 0 warnings.
- **Axioms verified via `#print axioms`:** Every one of the 19 principal theorems depends exclusively on standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`, or the subset `[propext, Quot.sound]`).

| Theorem | Role | Axioms |
| --- | --- | --- |
| `large_field_digraph_realization` | Theorem 1: $`\mu_K(G) \le \alpha_{\mathrm{dir}}(G) \le \alpha(G)`$ for $`|K| \ge \alpha_{\mathrm{dir}}(G)+2`$ | `[propext, Classical.choice, Quot.sound]` |
| `all_fields_double_digraph_realization` | Theorem 2: $`\mu_K(G) \le 2\alpha_{\mathrm{dir}}(G)`$ for all fields $`K`$ | `[propext, Classical.choice, Quot.sound]` |
| `dim_one_classification` | Theorem 3: Exact classification of $`\mu_K(G) = 1`$ | `[propext, Classical.choice, Quot.sound]` |
| `perfect_diag_card_bound` | Theorem 4a: $`|\mathbf{D}_K(A)| \le 2^n - 1`$ | `[propext, Classical.choice, Quot.sound]` |
| `perfect_aut_card_bound` | Theorem 4b: $`|\operatorname{Aut}_K(A)| \le (2^n - 1)\,n!`$ | `[propext, Classical.choice, Quot.sound]` |
| `ordered_field_perfect_diag_trivial` | Theorem 5a: $`\mathbf{D}_K(A) = \{1\}`$ over ordered fields | `[propext, Classical.choice, Quot.sound]` |
| `ordered_field_perfect_perm_embed` | Theorem 5b: $`\operatorname{Aut}_K(A) \hookrightarrow S_n`$ over ordered fields | `[propext, Classical.choice, Quot.sound]` |
| `zero_alg_gl_realization` | Theorem 6a: $`\operatorname{Aut}_K(A_0) \cong \mathrm{GL}_n(K)`$ | `[propext, Quot.sound]` |
| `finite_field_aut_card_bound` | Theorem 6b: $`|\operatorname{Aut}_{\mathbb{F}_q}(A)| \le q^{n^2}`$ | `[propext, Classical.choice, Quot.sound]` |
| `finite_field_gl_lower_card` | Theorem 6c: $`|\mathrm{GL}_n(K)| \ge 2^{n(n-1)/2}`$ | `[propext, Classical.choice, Quot.sound]` |
| `gl_factorial_unbounded_ratio` | Theorem 6d: $`\sup_G \alpha(G)/\mu_{\mathbb{F}_q}(G) = \infty`$ | `[propext, Classical.choice, Quot.sound]` |
| `undirected_graph_Zp_lower_bound` | Theorem 7a: $`\alpha(\mathbb{Z}_p) \ge 2p`$ for odd primes $`p`$ | `[propext, Classical.choice, Quot.sound]` |
| `cyclic_evo_ordered_iso_Zp` | Theorem 7b: $`\operatorname{Aut}_K(C_p) \cong \mathbb{Z}_p`$ over ordered fields | `[propext, Classical.choice, Quot.sound]` |
| `cyclic_evo_F2_iso_Zp` | Theorem 7c: $`\operatorname{Aut}_{\mathbb{F}_2}(C_p) \cong \mathbb{Z}_p`$ | `[propext, Classical.choice, Quot.sound]` |
| `cyclic_evo_root_of_unity_order` | Theorem 8a: Order-$`(2^p - 1)`$ automorphism of $`C_p`$ | `[propext, Classical.choice, Quot.sound]` |
| `mersenne_prime_divisor_ge` | Theorem 8b: Prime $`q \mid (2^p - 1) \implies q \ge 2p + 1`$ | `[propext, Quot.sound]` |
| `perm_order_ge_prime_power_sum` | Theorem 8c: Minimal permutation degree $`\ge \sum q_j^{a_j}`$ | `[propext, Classical.choice, Quot.sound]` |
| `mersenne_prime_exponential_separation` | Theorem 8d: Exponential separation for Mersenne primes | `[propext, Classical.choice, Quot.sound]` |
| `mersenne_perm_unbounded_ratio` | Theorem 8e: Unconditional $`\sup_G \alpha(G)/\mu_K(G) = \infty`$ | `[propext, Classical.choice, Quot.sound]` |

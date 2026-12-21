# Technical Report: Complete Resolution of Question 45 (`q:reduction`, `arXiv:2610.22248`)

## 1. Target Open Problem

**Source:** I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026), **Question 45** (`\label{q:reduction}`):

> For a perfect evolution $`\mathbb{Q}`$-algebra, describe the primes $`p`$ for which a $`\mathbb{Z}_{(p)}`$-model reduces to a perfect evolution $`\mathbb{F}_p`$-algebra with the same graph, and compare the automorphism groups and idempotents before and after reduction.

**Resolution Status:** **SOLVED_COMPLETE** — all three clauses (good-reduction primes, automorphism groups, and idempotents) are completely characterized for arbitrary dimension $`n \ge 1`$ and arbitrary prime $`p`$, with sharp explicit witnesses for all boundary phenomena, formalized from first principles in standalone pure Lean 4 (`v4.36.0`, `Init`-only).

---

## 2. Mathematical Results

Let $`A`$ be a perfect $`n`$-dimensional evolution $`\mathbb{Q}`$-algebra with natural basis $`B = (e_1, \dots, e_n)`$, structure matrix $`M = (\omega_{ij}) \in \mathrm{GL}_n(\mathbb{Q})`$ ($`e_i^2 = \sum_{j=1}^n \omega_{ij} e_j`$, $`e_i e_k = 0`$ for $`i \neq k`$), and directed graph $`\Gamma = \Gamma(A, B)`$ with arrow $`i \to j \iff \omega_{ij} \neq 0`$.

### Part 1: Primes of Good (Graph-Preserving, Perfect) Reduction

Under any natural-basis rescaling $`e'_i = c_i e_i`$ ($`c_i \in \mathbb{Q}^\times`$), the rescaled structure matrix is $`M'_{ij} = (c_i^2 / c_j)\,\omega_{ij}`$, and $`\det(M') = \left(\prod_{i=1}^n c_i\right) \det(M)`$.

- **Theorem 1 (`good_reduction_iff`):** A prime $`p`$ possesses a natural-basis $`\mathbb{Z}_{(p)}`$-model $`L = \bigoplus_{i=1}^n \mathbb{Z}_{(p)} e'_i`$ reducing modulo $`p`$ to a perfect evolution $`\mathbb{F}_p`$-algebra with the same graph $`\Gamma`$ **if and only if** there exists an integer vector $`k = (k_1, \dots, k_n) \in \mathbb{Z}^n`$ satisfying:
  1. $`k_j - 2 k_i = v_p(\omega_{ij})`$ for every edge $`i \to j`$ ($`\omega_{ij} \neq 0`$), and
  2. $`v_p(\det M) + \sum_{i=1}^n k_i = 0`$.
- **Theorem 1A (`edge_valuation_unique`):** Because every row of $`M \in \mathrm{GL}_n(\mathbb{Q})`$ is nonzero, any difference $`\delta = k^{(1)} - k^{(2)}`$ of two solutions satisfies $`\delta_j = 2 \delta_i`$ along every edge $`i \to j`$, forcing $`\max_i |\delta_i| = 0`$. Hence the edge-valuation system has **at most one** solution $`k \in \mathbb{Z}^n`$, and the good-reduction $`\mathbb{Z}_{(p)}`$-lattice $`L`$ is **unique** whenever it exists.
- **Theorem 1B (`good_reduction_of_all_units`):** Every prime $`p`$ for which all nonzero entries $`\omega_{ij}`$ and $`\det M`$ lie in $`\mathbb{Z}_{(p)}^\times`$ is a good-reduction prime (with $`k = 0`$); in particular, all but finitely many primes have good reduction.
- **Sharp Boundary Witnesses:**
  - `witness_rescaled_good`: For every prime $`p`$, $`M = \begin{pmatrix} 0 & p \\ p & 0 \end{pmatrix}`$ has $`v_p(\omega_{01}) = v_p(\omega_{10}) = 1`$ and $`v_p(\det M) = 2`$ in the initial basis, yet $`k = (-1, -1)`$ yields a good-reduction $`\mathbb{Z}_{(p)}`$-model.
  - `witness_valuation_obstruction_p2` & `isGoodModel_matTwoCycle2_odd`: For $`M = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}`$, $`p = 2`$ fails the edge-valuation system ($`-3 k_0 = 1`$ has no integer solution), whereas every odd prime $`p \ge 3`$ is a good-reduction prime.
  - `witness_det_obstruction`: For every prime $`p`$, $`M = \begin{pmatrix} 1 & 1 \\ 1 & 1 + p \end{pmatrix}`$ has unique edge-valuation solution $`k = (0, 0)`$, yet $`v_p(\det M) = v_p(p) = 1 \neq 0`$, so $`p`$ is a bad-reduction prime.

### Part 2: Automorphism Groups Before and After Reduction

- **Theorem 2A (`diag_aut_Q_trivial`):** For every perfect evolution $`\mathbb{Q}`$-algebra $`A`$, the diagonal automorphism group $`\mathbf{D}_A(\mathbb{Q})`$ is trivial. Indeed, $`d_j = d_i^2`$ along every edge $`i \to j`$; since every column is nonzero, $`d_j > 0`$ for all $`j`$, and since every row is nonzero, neither $`\max_i d_i > 1`$ nor $`\min_i d_i < 1`$ is possible.
- **Theorem 2B (`aut_Q_auto_unit`, `redAut_id`, `redAut_comp`, `redAut_injective`):** At any good-reduction model $`M`$ at prime $`p`$, every $`\varphi = (\sigma, d) \in \mathrm{Aut}_{\mathbb{Q}}(A)`$ automatically satisfies $`v_p(d_i) = 0`$ (i.e., $`d_i \in \mathbb{Z}_{(p)}^\times`$) for all $`i`$. Reduction modulo $`p`$ therefore yields a well-defined **injective** group homomorphism
  $$\mathrm{red}_p : \mathrm{Aut}_{\mathbb{Q}}(A) \hookrightarrow \mathrm{Aut}_{\mathbb{F}_p}(\overline{A}_p)$$
  for **every** good-reduction prime $`p`$ (including $`p = 2`$), commuting with the Elduque–Labra permutation projection. In particular, $`|\mathrm{Aut}_{\mathbb{Q}}(A)| \le |\mathrm{Aut}_{\mathbb{F}_p}(\overline{A}_p)|`$ always holds.
- **Theorem 2C (`witness_everywhere_strict_aut_growth` — Universal Local-Global Failure of Surjectivity):** For $`M = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}`$, we have $`\mathrm{Aut}_{\mathbb{Q}}(A) = \{\mathrm{id}\}`$ (trivial, since a swap requires $`2 d_0^3 = 1`$, impossible by $`v_2`$), yet for **every** odd prime $`p`$ (every good-reduction prime), $`\mathrm{Aut}_{\mathbb{F}_p}(\overline{A}_p)`$ contains a nontrivial automorphism: by finite pigeonhole on $`x \mapsto x^3`$ over $`\mathbb{F}_p^\times`$, either cubing is non-injective (yielding a nontrivial cube root of unity $`\zeta \neq 1`$ and a diagonal automorphism) or cubing is surjective (yielding $`d_0^3 = 2^{-1}`$ and a swap automorphism).

### Part 3: Idempotents Before and After Reduction

- **Theorem 3A (`idemp_Q_auto_integral`, `redIdemp_isIdemp`, `redIdemp_equivariant`):** At any good-reduction model $`M`$ at prime $`p`$, $`M^{-1} \in M_n(\mathbb{Z}_{(p)})`$ (via the adjugate formula `inv_isZp_of_unit_det`), and the inverse idempotent equation $`x_i^2 = \sum_j x_j (M^{-1})_{ji}`$ forces $`\min_i v_p(x_i) \ge 0`$ by the ultrametric inequality. Thus every $`\mathbb{Q}`$-idempotent automatically lies in $`\mathbb{Z}_{(p)}^n`$, giving a canonical $`\mathrm{red}_p`$-equivariant reduction map
  $$\mathrm{red}_p^{\mathrm{idemp}} : \mathrm{Idemp}(A) \to \mathrm{Idemp}(\overline{A}_p).$$
- **Theorem 3B (`idemp_collision_jacobian_singular`):** If two distinct $`\mathbb{Q}`$-idempotents $`x \neq y`$ collide modulo $`p`$ ($`\mathrm{red}_p^{\mathrm{idemp}}(x) = \mathrm{red}_p^{\mathrm{idemp}}(y)`$), rescaling $`y - x`$ by $`p^{-r}`$ where $`r = \min_i v_p(y_i - x_i) \ge 1`$ and reducing modulo $`p`$ produces a **nonzero** vector $`v \in \mathbb{F}_p^n`$ satisfying $`\sum_i (2 \overline{x}_i \overline{M}_{ij}) v_i = v_j`$ for all $`j`$, i.e., the Jacobian $`2\,\mathrm{diag}(\overline{x})\,\overline{M} - I`$ is singular over $`\mathbb{F}_p`$.
- **Theorem 3C (`witness_idemp_matTwoCycle2`, `witness_idemp_decrease_collision` — All Three Cardinality Regimes):**
  - *Strict increase:* $`M = \begin{pmatrix} 0 & 1 \\ 2 & 0 \end{pmatrix}`$ has $`|\mathrm{Idemp}(A)| = 1`$ (only $`0`$), while at $`p = 5`$ it has the nonzero idempotent $`(2, 4) \in \mathbb{F}_5^2`$ ($`|\mathrm{Idemp}(\overline{A}_5)| = 2 > 1`$).
  - *Exact bijection:* The same algebra at $`p = 7`$ has $`\mathrm{Idemp}(\overline{A}_7) = \{(0, 0)\}`$ ($`|\mathrm{Idemp}(\overline{A}_7)| = 1 = |\mathrm{Idemp}(A)|`$).
  - *Strict decrease via collision:* $`M = \begin{pmatrix} 13 & 11 \\ -9 & -7 \end{pmatrix}`$ ($`\det M = 8`$, good reduction at $`p = 5`$) has three distinct $`\mathbb{Q}`$-idempotents $`(0, 0)`$, $`(1/4, 1/4)`$, and $`(-9/4, 11/4)`$, whereas $`\overline{A}_5`$ has **exact** idempotent set $`\{(0, 0), (4, 4)\}`$ (size $`2 < 3`$), with $`(1/4, 1/4)`$ and $`(-9/4, 11/4)`$ colliding modulo $`5`$ to $`(4, 4)`$.

---

## 3. Formalization Architecture & Axiom Audit

- **File:** `EvolutionReductionModP.lean` (standalone pure Lean 4, `leanprover/lean4:v4.36.0`, zero imports beyond `Init`).
- **Self-contained components built from scratch:**
  1. Prime numbers, Bézout's identity, and Euclid's lemma (`IsPrime`, `bezout_nat`, `IsPrime.dvd_mul_nat`).
  2. Exact $`p`$-adic valuation on `Nat`, `Int`, and `RatQ` (`vpNat`, `vpInt`, `vpQ`, multiplicativity, ultrametric inequality).
  3. Exact ordered field `RatQ` via `Quotient` and local ring `isZp` / unit group `isZpUnit`.
  4. Finite field `Fp p` and exact ring homomorphism `redMod : Z_(p) → Fp p` with `redMod_ne_zero_iff`.
  5. Parametric `CommField` linear algebra: `det`, `adj`, Laplace expansion along arbitrary rows (`det_row_expand`), alternating property in all characteristics including char $`2`$ (`det_eq_zero_of_eq_rows`), adjugate identity (`matMul_adj`), multiplicativity of `det` via Gaussian elimination (`det_mul`), and invertibility criterion (`det_ne_zero_iff_invertible`).
  6. All 16 main theorems and sharp explicit witnesses for Parts 1, 2, and 3 of Question 45.
- **Axioms verified via `#print axioms`:** Every theorem depends exclusively on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`, with zero custom axioms, zero warnings, and zero errors.

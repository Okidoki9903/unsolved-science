# Technical Report: Resolution of Open Problems 12 and 35 in FORM-20223 (Basheer–Ahmad–Ali, 2022)

## 1. Target Problem Specification and Novelty Audit

- **Source:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, "On Some Open Problems About $`n`$-Cyclic Refined Neutrosophic Rings And Number Theory", Journal of Neutrosophic and Fuzzy Systems (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Open Problems (strictly outside the excluded set $`\{1..8, 10, 11, 13, 15, 16, 17, 19, 39\}`$):**
  - **Open Problem 12:** Find an algorithm to solve congruencies / linear congruencies in the $`n`$-cyclic refined neutrosophic ring of integers $`\mathbb{Z}_n(I)`$.
  - **Open Problem 35:** Find an algorithm for division in the $`n`$-cyclic refined neutrosophic ring of integers $`\mathbb{Z}_n(I)`$.
- **Novelty and Prior-Art Check (through December 2026):**
  - Web and repository checks across `arxiv.org`, `zenodo.org`, `americaspg.com`, and `digitalrepository.unm.edu` confirmed zero prior proof or general-$`n`$ algorithmic resolution of Open Problem 12 or Open Problem 35 for $`\mathbb{Z}_n(I)`$. (Abobala and Ibrahim 2021 treated only the non-cyclic refined ring $`\mathbb{Z}(I_1, I_2) \cong \mathbb{Z}^3`$, where coordinates decouple completely over $`\mathbb{Z}`$; in contrast, $`\mathbb{Z}_n(I) \cong \mathbb{Z} \times \mathbb{Z}[C_n]`$ does not split into copies of $`\mathbb{Z}`$ for any $`n \ge 2`$.)
  - GitHub PR check on `Okidoki9903/unsolved-science` for `FORM-20223` confirmed zero duplicate PRs covering Open Problems 12 or 35.

## 2. Mathematical Architecture

### 2.1 Exact Ring Structure and Universal Isomorphism

For any positive integer $`n \ge 1`$, an element of $`\mathbb{Z}_n(I)`$ is represented by a pair $`(a_0, a)`$ with $`a_0 \in \mathbb{Z}`$ and $`a : \mathrm{Fin}\, n \to \mathbb{Z}`$, corresponding to
```math
a_0 + a(0) I_n + \sum_{k=1}^{n-1} a(k) I_k,
```
with cyclic indeterminacy law $`I_i I_j = I_{(i+j) \bmod n}`$ (where index $`0 \in \mathrm{Fin}\, n`$ corresponds to the idempotent $`I_n`$). Multiplication is given by
```math
(a_0, a) \cdot (b_0, b) = \bigl(a_0 b_0,\; k \mapsto a_0 b(k) + b_0 a(k) + (a * b)(k)\bigr),
```
where $`(u * v)(k) = \sum_{j \in \mathrm{Fin}\, n} u((k - j) \bmod n)\, v(j)`$ is cyclic convolution in the integral group ring $`\mathbb{Z}[C_n]`$.

We prove that the maps
```math
\Phi(a_0, a) = (a_0, \tilde{a}), \qquad \tilde{a}(k) = \begin{cases} a_0 + a(0) & \text{if } k = 0, \\ a(k) & \text{if } k \ne 0, \end{cases}
```
and
```math
\Psi(c, u) = (c, a), \qquad a(k) = \begin{cases} u(0) - c & \text{if } k = 0, \\ u(k) & \text{if } k \ne 0 \end{cases}
```
form a commutative unital ring isomorphism $`\mathbb{Z}_n(I) \xrightarrow{\sim} \mathbb{Z} \times \mathbb{Z}[C_n]`$.

### 2.2 Circulant Matrix Representation and Why Naive Methods Fail

For any $`u \in \mathbb{Z}[C_n]`$, multiplication by $`u`$ is exact left-multiplication by the $`n \times n`$ integer circulant matrix $`C(u)_{i, j} = u((i - j) \bmod n)`$. Unlike the non-cyclic refined ring $`\mathbb{Z}(I_1, I_2) \cong \mathbb{Z}^3`$, the integral group ring $`\mathbb{Z}[C_n]`$ is neither a principal ideal domain nor a product of copies of $`\mathbb{Z}`$ for $`n \ge 2`$. For example, in $`\mathbb{Z}_2(I)`$, both $`a = I_2 + I_1`$ and $`m = I_2 - I_1`$ are zero-divisors with singular circulant matrices, yet the linear congruence $`a \cdot x \equiv 2 I_2 \pmod{m}`$ has solutions (e.g., $`x = I_2`$, $`y = -I_2`$) while $`a \cdot x \equiv I_2 \pmod{m}`$ has none.

### 2.3 Constructive Unimodular Integral Matrix Diagonalization

To solve arbitrary integral linear systems $`A z = b`$ over $`\mathbb{Z}`$ without any nonsingularity or invertibility assumptions, we implement a constructive unimodular diagonalization algorithm `diagDecomp` in pure Lean 4 (`Init`-only):

Given any integer matrix $`A \in M_{r \times c}(\mathbb{Z})`$, `diagDecomp A` computes unimodular matrices $`U, U^{-1} \in M_{r \times r}(\mathbb{Z})`$ and $`V, V^{-1} \in M_{c \times c}(\mathbb{Z})`$ together with a diagonal matrix $`D \in M_{r \times c}(\mathbb{Z})`$ satisfying
```math
U U^{-1} = U^{-1} U = I_r, \qquad V V^{-1} = V^{-1} V = I_c, \qquad U A V = D, \qquad D_{i, j} = 0 \text{ for } i \ne j.
```
Termination of each pivot reduction step is proved constructively by well-founded recursion on the natural-number measure $`|D_{k, k}| \in \mathbb{N}`$ using Euclidean remainder reduction (`Int.ediv` / `Int.emod`).

This immediately yields a sound, complete, and fully parametrized solver `solveIntLinear A b` for every integer linear system $`A z = b`$, deciding solvability by checking $`D_{i, i} \mid (U b)_i`$ (when $`i < c`$ and $`D_{i, i} \ne 0`$) and $`(U b)_i = 0`$ (otherwise), returning a particular solution $`z_0 = V w`$ when solvable, and characterizing the complete affine solution set $`\{ z_0 + V u \mid u \in \ker_{\mathbb{Z}}(D) \}`$.

### 2.4 Resolution of Open Problem 35 (Division in $`\mathbb{Z}_n(I)`$)

1. **Exact Divisibility and Quotient Computation (`divideZNI`):** For arbitrary $`a, b \in \mathbb{Z}_n(I)`$, $`a \mid b`$ in $`\mathbb{Z}_n(I)`$ holds if and only if $`a_0 \mid b_0`$ in $`\mathbb{Z}`$ and $`C(\tilde{a}) \vec{q} = \tilde{b}`$ is solvable over $`\mathbb{Z}^n`$. We prove soundness (`divideZNI_sound`), completeness (`divideZNI_complete`), decidability (`divideZNI_iff`), and the full affine parametrization of all quotients (`divideZNI_all_quotients`).
2. **Non-Zero-Divisor Characterization (`nonZeroDivisor_iff`):** An element $`a \in \mathbb{Z}_n(I)`$ is a non-zero-divisor if and only if $`a_0 \ne 0`$ and every diagonal entry $`D_{i, i}`$ of `diagDecomp (circMat (phi hn a).2)` is nonzero.
3. **Canonical Division with Remainder (`divRemZNI`):** For every non-zero-divisor $`a \in \mathbb{Z}_n(I)`$ and every $`b \in \mathbb{Z}_n(I)`$, `divRemZNI` computes $`(q, r)`$ with $`b = a \cdot q + r`$ (`divRemZNI_eq`), canonical remainder bounds $`0 \le r_0 < |a_0|`$ and $`0 \le (U \tilde{r})_i < |D_{i, i}|`$ (`divRemZNI_bounds`), exact divisibility equivalence $`r = 0 \iff a \mid b`$ (`divRemZNI_rem_zero_iff`), and uniqueness of $`(q, r)`$ (`divRemZNI_unique`).

### 2.5 Resolution of Open Problem 12 (Linear Congruences in $`\mathbb{Z}_n(I)`$)

1. **Single Linear Congruence (`solveLinCongZNI`):** For arbitrary $`a, b, m \in \mathbb{Z}_n(I)`$, the congruence $`a \cdot x \equiv b \pmod{m}`$ (defined by $`m \mid (a \cdot x - b)`$) is equivalent to the existence of $`x, y \in \mathbb{Z}_n(I)`$ such that $`a \cdot x - m \cdot y = b`$. Under $`\Phi`$, this decomposes into the $`1 \times 2`$ scalar system $`[a_0, -m_0] (x_0, y_0)^T = b_0`$ and the $`n \times 2n`$ circulant block system $`[C(\tilde{a}) \mid -C(\tilde{m})] (\tilde{x}, \tilde{y})^T = \tilde{b}`$. We prove soundness (`solveLinCongZNI_sound`), completeness (`solveLinCongZNI_complete`), decidability (`solveLinCongZNI_iff`), and the full affine lattice parametrization of all solutions (`solveLinCongZNI_all_solutions`).
2. **Simultaneous Systems of Linear Congruences (`solveSystemLinCongZNI`):** For any finite family $`a_r \cdot x \equiv b_r \pmod{m_r}`$ ($`r \in \mathrm{Fin}\, k`$), we construct the $`k \times (1 + k)`$ scalar block matrix and the $`(kn) \times ((1 + k)n)`$ circulant block matrix and prove soundness (`solveSystemLinCongZNI_sound`), completeness (`solveSystemLinCongZNI_complete`), and decidability (`solveSystemLinCongZNI_iff`).

## 3. Lean 4 Formalization and Axiom Audit

- **File:** `Form20223CongruenceDivision.lean` (2,833 lines)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports, zero warnings, zero errors)
- **Headline Theorems Audited with `#print axioms`:**

| Theorem | Role | Axioms |
| :--- | :--- | :--- |
| `Form20223.divideZNI_sound` | Open Problem 35: exact division soundness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divideZNI_complete` | Open Problem 35: exact division completeness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divideZNI_iff` | Open Problem 35: divisibility decidability | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divideZNI_all_quotients` | Open Problem 35: full quotient parametrization | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.nonZeroDivisor_iff` | Open Problem 35: non-zero-divisor characterization | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divRemZNI_eq` | Open Problem 35: canonical division equation | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divRemZNI_bounds` | Open Problem 35: canonical remainder bounds | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divRemZNI_rem_zero_iff` | Open Problem 35: zero-remainder divisibility criterion | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.divRemZNI_unique` | Open Problem 35: uniqueness of canonical quotient & remainder | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveLinCongZNI_sound` | Open Problem 12: linear congruence soundness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveLinCongZNI_complete` | Open Problem 12: linear congruence completeness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveLinCongZNI_iff` | Open Problem 12: linear congruence decidability | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveLinCongZNI_all_solutions` | Open Problem 12: full affine solution parametrization | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveSystemLinCongZNI_sound` | Open Problem 12 (generalized): system soundness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveSystemLinCongZNI_complete` | Open Problem 12 (generalized): system completeness | `[propext, Classical.choice, Quot.sound]` |
| `Form20223.solveSystemLinCongZNI_iff` | Open Problem 12 (generalized): system decidability | `[propext, Classical.choice, Quot.sound]` |

## 4. Independent Python Verification

Running `python verify_all.py` executes:
1. Static hygiene audit over all `.lean`, `.py`, and `.md` files (zero banned tokens, zero forbidden Lean constructs).
2. Full Lean 4.36.0 compilation and `#print axioms` verification with 0 errors and 0 warnings.
3. Independent pure-Python implementation tested across $`n = 1, 2, 3, 4, 5, 6`$ (including zero-divisor edge cases, 960 exact division checks, 396 canonical division-with-remainder checks, 960 linear congruence checks, and 100 simultaneous system checks).

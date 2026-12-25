# Formal Resolution Report: Question 24 (`q:autotopy`) of `arXiv:2610.22248` (`FORM-20857`)

**Status:** **SOLVED_COMPLETE**

## 1. Problem Statement

From I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"* (`arXiv:2610.22248`, October 2026):

> **Question 24 (Autotopy group schemes, `\label{q:autotopy}`).** Describe the autotopy group scheme of a perfect evolution algebra by an exact sequence analogous to `\eqref{eq:EL}` with terms depending only on the graph, and relate it to the group scheme of ternary automorphisms.

Here `\eqref{eq:EL}` is the Elduque–Labra exact sequence for the automorphism group scheme of a perfect finite-dimensional evolution algebra $`A`$ over a field $`\mathbb{K}`$:
$$1 \longrightarrow \mathbf{D} \longrightarrow \mathbf{Aut}(A) \longrightarrow \mathbf{S},$$
where $`\mathbf{D}`$ is a finite diagonalizable group scheme and $`\mathbf{S}`$ is a constant group scheme of vertex permutations of the associated directed graph $`\Gamma(A, B)`$.

## 2. Literature Verification (through December 2026)

- Web, arXiv, and Zenodo searches confirm no prior resolution of Question 24 (`q:autotopy`) through December 2026.
- All open and closed pull requests on `Okidoki9903/unsolved-science` matching `FORM-20857` were audited; Question 24 is completely untouched.
- The cited reference `[MRS26]` (C. Martín González, J. Rabie, and J. Sánchez-Ortega, *Ternary mappings of some evolution algebras*, Afr. Mat. **37** (2026), Paper No. 7; `arXiv:2405.10241`) computed the representing algebra of $`\mathbf{Taut}(A)`$ as $`\mathbb{K}[x^\pm]^{\otimes 2n} \otimes \mathbb{K}^{n!}`$ via prime ideal decomposition and stated a direct product $`\mathbf{Taut}(A) \cong \mathbf{G}_m^{2n} \times \underline{S_n}`$ in Theorem 3.6. Our resolution both establishes the exact functor-of-points split short exact sequence for $`\mathbf{Atp}(A)`$ and corrects Theorem 3.6 of `[MRS26]`: the isomorphism is a **semidirect product** $`\mathbf{G}_m^{2n} \rtimes \underline{S_n}`$, not a direct product, for every $`n \ge 2`$.

## 3. Complete Mathematical Resolution

Let $`R`$ be any commutative unital ring (in particular any commutative unital $`\mathbb{K}`$-algebra over an arbitrary field $`\mathbb{K}`$ of any characteristic), and let $`A`$ be an $`n`$-dimensional perfect evolution algebra over $`R`$ with natural basis $`B = \{e_1, \dots, e_n\}`$ and invertible structure matrix $`M = (w_{ki}) \in \mathrm{GL}_n(R)`$, so that $`e_i \cdot e_j = \delta_{ij} \sum_{k=1}^n w_{ki} e_k`$.

### 3.1. Autotopies and Ternary Automorphisms

- An $`R`$-point of the **autotopy group scheme** $`\mathbf{Atp}(A)`$ is a triple $`(f, g, h) \in \mathrm{GL}_n(R)^3`$ satisfying $`f(u) \cdot g(v) = h(u \cdot v)`$ for all $`u, v \in R^n`$, under componentwise multiplication.
- An $`R`$-point of the **ternary automorphism group scheme** $`\mathbf{Taut}(A)`$ (in the convention of `[MRS26]`) is a triple $`(f_1, f_2, f_3) \in \mathrm{GL}_n(R)^3`$ satisfying $`f_1(u \cdot v) = f_2(u) \cdot f_3(v)`$ for all $`u, v \in R^n`$.

**Theorem 1 (`atpToTaut_mul`, `atpToTaut_left_inv`, `atpToTaut_right_inv`).** The cyclic coordinate permutation $`(f, g, h) \mapsto (h, f, g)`$ is a natural isomorphism of affine group schemes:
$$\mathbf{Atp}(A) \xrightarrow{\;\sim\;} \mathbf{Taut}(A).$$

### 3.2. Matrix Characterization via Perfection

**Theorem 2 (`atp_ortho`, `atp_h_eq`, `atp_compat_of_ortho_h`).** A triple $`(f, g, h) \in \mathrm{GL}_n(R)^3`$ belongs to $`\mathbf{Atp}(A)(R)`$ if and only if:
1. $`f_{ki} g_{kj} = 0`$ for all $`k, i, j \in \{1, \dots, n\}`$ with $`i \neq j`$; and
2. $`h = M (f \circ g) M^{-1}`$, where $`(f \circ g)_{ki} = f_{ki} g_{ki}`$ is the Hadamard (entrywise) product.

### 3.3. Determinant-Free Constructive Idempotent Decomposition

For any commutative unital ring $`R`$, the $`R`$-points of the constant symmetric group scheme $`\underline{S_n}`$ are canonically realized as the group $`\mathrm{PermMat}(R, n)`$ of $`n \times n`$ matrices $`P = (p_{ki})`$ over $`R`$ whose entries are idempotents ($`p_{ki}^2 = p_{ki}`$) with all row sums and column sums equal to $`1`$ and distinct entries in the same row or same column orthogonal ($`p_{ki} p_{kj} = 0`$ for $`i \neq j`$, $`p_{ki} p_{li} = 0`$ for $`k \neq l`$).

Given $`X, Y \in \mathrm{GL}_n(R)`$ with $`X_{ki} Y_{kj} = 0`$ for $`i \neq j`$, define $`p_{ki} := X_{ki} (X^{-1})_{ik}`$ and $`q_{ki} := Y_{ki} (Y^{-1})_{ik}`$. Using only elementary ring identities (no determinants, no prime ideals, no localization):
1. Row sums of $`p`$ and $`q`$ equal $`1`$, and $`p_{ki} q_{kj} = 0`$ for $`i \neq j`$, whence $`p_{ki} = p_{ki} q_{ki} = q_{ki}`$, so $`p_{ki}^2 = p_{ki}`$ and $`p_{ki} p_{kj} = 0`$ for $`i \neq j`$.
2. Absorption gives $`X_{ki} p_{ki} = X_{ki}`$ and $`X_{kj} p_{ki} = 0`$ for $`i \neq j`$.
3. Multiplying $`0 = (X X^{-1})_{kl} = \sum_j X_{kj} (X^{-1})_{jl}`$ ($`k \neq l`$) by $`p_{ki}`$ isolates the $`j = i`$ term, giving $`X_{ki} (X^{-1})_{il} = 0`$. Multiplying by $`(X^{-1})_{ik} X_{li}`$ immediately yields column orthogonality $`p_{ki} p_{li} = 0`$ for $`k \neq l`$.
4. Setting $`a_k := \sum_i X_{ki}`$ and $`b_k := \sum_i Y_{ki}`$ (with explicit inverses $`\sum_j (X^{-1})_{jk}`$ and $`\sum_j (Y^{-1})_{jk}`$), we obtain the unique factorization $`X = D_a P`$, $`Y = D_b P`$, and $`X \circ Y = D_a D_b P`$.

### 3.4. Split Short Exact Sequence and Semidirect Product Isomorphism

**Theorem 3 (`semidirectToAtp_mul`, `semidirectToAtp_atpToSemidirect`, `atpToSemidirect_semidirectToAtp`, `semidirectToAtp_natural`) and Theorem 4 (`atpIota_injective`, `atpPi_surjective`, `atpPi_section`, `atp_exact_at_middle`).**
For every $`n \in \mathbb{N}`$, every commutative unital ring $`R`$, and every perfect $`n`$-dimensional evolution algebra $`A`$ over $`R`$, there is a natural **split short exact sequence** of affine group schemes
$$1 \longrightarrow \mathbf{G}_m^n \times \mathbf{G}_m^n \xrightarrow{\;\iota\;} \mathbf{Atp}(A) \xrightarrow{\;\pi\;} \underline{S_n} \longrightarrow 1,$$
where $`\iota(D_a, D_b) = (D_a, D_b, M D_a D_b M^{-1})`$, $`\pi(f, g, h) = P`$, and the canonical group-scheme section is $`s(P) = (P, P, M P M^{-1})`$. This yields a natural isomorphism of affine group schemes:
$$\Phi_A : (\mathbf{G}_m^n \times \mathbf{G}_m^n) \rtimes \underline{S_n} \xrightarrow{\;\sim\;} \mathbf{Atp}(A) \cong \mathbf{Taut}(A), \qquad (a, b, P) \longmapsto (D_a P,\; D_b P,\; M D_a D_b P M^{-1}).$$
Both terms $`\mathbf{G}_m^{2n}`$ and $`\underline{S_n}`$ depend only on the vertex count $`|V(\Gamma)| = n`$ of the associated graph $`\Gamma(A, B)`$ (a fortiori, only on the graph, and in fact are completely independent of the edges of $`\Gamma`$ and the invertible structure matrix $`M`$). Unlike `\eqref{eq:EL}`, the autotopy exact sequence **always splits**.

### 3.5. Strong Autotopies and Compatibility with Elduque–Labra

**Theorem 5 (`semidirectToSAtp_satpToSemidirect`, `satpToSemidirect_semidirectToSAtp`) and Theorem 6 (`aut_diag_kernel_char`).**
Restricting to $`f = g`$ gives the strong autotopy group scheme $`\mathbf{SAtp}(A) \cong \mathbf{G}_m^n \rtimes \underline{S_n}`$ with split exact sequence $`1 \to \mathbf{G}_m^n \to \mathbf{SAtp}(A) \to \underline{S_n} \to 1`$. The closed-subgroup-scheme embeddings $`\mathbf{Aut}(A) \hookrightarrow \mathbf{SAtp}(A) \hookrightarrow \mathbf{Atp}(A)`$ commute with $`\pi`$, and the kernel $`\ker(\mathbf{Aut}(A)(R) \to \underline{S_n}(R))`$ consists precisely of the diagonal matrices $`D_a`$ satisfying the Elduque–Labra graph equations
$$M_{rk} \cdot a_k^2 = a_r \cdot M_{rk} \qquad (\forall r, k).$$

### 3.6. Refutation of the Direct-Product Claim in `[MRS26]`

**Theorem 7 (`atp_torus_not_central`, `atp_dim2_not_abelian`).**
For every $`n \ge 2`$, every commutative ring $`R`$ having a unit $`u \neq 1`$ (in particular any field $`\mathbb{K}`$ with $`|\mathbb{K}| \ge 3`$, or the Laurent ring $`R = \mathbb{K}[t, t^{-1}]`$ over **any** field $`\mathbb{K}`$, including $`\mathbb{F}_2`$), and every perfect $`n`$-dimensional evolution algebra $`A`$ over $`R`$:
- The transposition $`s((0\;1))`$ and the torus element $`\iota((u, 1, \dots, 1), 1)`$ **do not commute** in $`\mathbf{Atp}(A)(R) \cong \mathbf{Taut}(A)(R)`$.
- Hence the torus $`\ker(\pi) = \mathbf{G}_m^{2n}`$ is **not central** in $`\mathbf{Atp}(A)`$, whereas it is central in the direct product $`\mathbf{G}_m^{2n} \times \underline{S_n}`$.
- In particular, for $`n = 2`$ and any connected ring $`R`$ with a unit $`u \neq 1`$, $`\mathbf{G}_m^4(R) \times \underline{S_2}(R)`$ is abelian while $`\mathbf{Atp}(A)(R)`$ is non-abelian. Thus $`\mathbf{Taut}(A) \cong \mathbf{G}_m^{2n} \times \underline{S_n}`$ holds only as an isomorphism of underlying affine schemes, **not** as affine group schemes, for all $`n \ge 2`$.

### 3.7. Infinitesimal / Lie Algebra Consequence

**Theorem 8 (`permMat_dual_trivial`) and Theorem 9 (`tder_iff`).**
Over the dual numbers $`R[\varepsilon]/(\varepsilon^2)`$, every $`P \in \underline{S_n}(R[\varepsilon]/(\varepsilon^2))`$ reducing to $`I_n`$ modulo $`\varepsilon`$ equals $`I_n`$ (characteristic-free, including characteristic $`2`$), so $`\mathrm{Lie}(\underline{S_n}) = 0`$. Consequently, a triple $`(d_1, d_2, d_3) \in M_n(R)^3`$ is a ternary derivation ($`d_1(uv) = d_2(u)v + u d_3(v)`$) of a perfect evolution algebra $`A`$ if and only if $`d_2, d_3`$ are diagonal matrices and $`d_1 = M (d_2 + d_3) M^{-1}`$.

## 4. Formalization and Verification Summary

- **File:** `AutotopyGroupScheme.lean` (1,998 lines, pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Axioms:** All 16 audited theorems depend exclusively on `[propext, Quot.sound]` (not even `Classical.choice`).
- **Independent Verification (`verify_all.py`):**
  - Hygiene audit: zero banned tokens, zero external imports, zero custom axioms.
  - Lean 4 compilation: exit code 0, 0 errors, 0 warnings.
  - Exhaustive finite-ring enumeration over $`\mathbb{Z}/2\mathbb{Z}`$, $`\mathbb{Z}/3\mathbb{Z}`$, $`\mathbb{Z}/4\mathbb{Z}`$ (nilpotents), $`\mathbb{Z}/5\mathbb{Z}`$, and $`\mathbb{Z}/6\mathbb{Z}`$ (disconnected spectrum with $`4`$ idempotent permutation matrices), confirming exact group orders $`|\mathbf{Atp}(A)(R)| = |R^\times|^4 \cdot |\underline{S_2}(R)|`$ and $`|\mathbf{SAtp}(A)(R)| = |R^\times|^2 \cdot |\underline{S_2}(R)|`$.
  - Exhaustive dual-number check over $`\mathbb{F}_2[\varepsilon]/(\varepsilon^2)`$ confirming $`\mathrm{Lie}(\underline{S_2}) = 0`$ in characteristic $`2`$.

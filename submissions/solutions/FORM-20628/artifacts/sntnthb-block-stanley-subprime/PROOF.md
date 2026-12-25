# FORM-20628: Complete Resolution of the Section 11 Subprimeness Open Problems in *Block Stanley Decompositions II*

## 1. Source Paper & Verbatim Verification

- **Title:** *Block Stanley Decompositions II. Greedy Algorithms, Applications, and Open Problems*
- **Authors:** James Murdock and Theodore Murdock
- **Publication:** *Bulletin of the Iranian Mathematical Society*, Vol. 45, pp. 127–172 (2019; online 2018), DOI: `10.1007/s41980-018-0123-9`
- **Verbatim Open-Access Source Retrieved:** Iowa State University Digital Repository (`https://dr.lib.iastate.edu/server/api/core/bitstreams/da71f548-fb2a-4496-a6fd-30a33df69eb4/content`, saved locally as `paper2.pdf`, 54 pages).

## 2. Literature Audit (Through December 2026)

Web and arXiv literature searches across 2018–2026 (`"Block Stanley Decompositions II"`, `10.1007/s41980-018-0123-9`, `"organized decomposition" "subprime" "Murdock"`, `"stacked decomposition" "Murdock"`) found **zero** subsequent papers resolving any of the open problems posed in Murdock & Murdock (2019).

## 3. Exact Open Problems Addressed (Section 11, p. 44 / PDF p. 45)

Immediately following Example 11.5 (the 3-dimensional McLagan–Smith non-subprime decomposition), Murdock & Murdock (2019) state verbatim (p. 44):

> "It does not seem possible to find an organized decomposition in 3 dimensions having the same geometry as the twisted cube and McLagan-Smith examples. Neither have we found a $(\boldsymbol \pi, \boldsymbol \sigma)$-organized decomposition in higher dimensions having that geometry and also satisfying $\boldsymbol \pi = \boldsymbol \sigma$. (We have not ruled this out, only failed to find one after a few tries in dimensions 4 and 5). The next example shows that an organized decomposition with this geometry does exist in dimension 4 with $\boldsymbol \pi \ne \boldsymbol \sigma$."

### Complete Resolution

We **completely rule out** non-subprime $(\boldsymbol{\pi}, \boldsymbol{\pi})$-organized decompositions in **all** dimensions $n \ge 1$ (for cycles of any length, not merely the 3-cycle McLagan–Smith geometry), and we **completely rule out** non-subprime $(\boldsymbol{\pi}, \boldsymbol{\sigma})$-organized decompositions in 3 dimensions for **all** permutation pairs $(\boldsymbol{\pi}, \boldsymbol{\sigma}) \in S_3 \times S_3$ (even with $\boldsymbol{\pi} \neq \boldsymbol{\sigma}$):

1. **Theorem 1 (All Dimensions $n \ge 1$, $\boldsymbol{\pi} = \boldsymbol{\sigma}$):**
   For every dimension $n \ge 1$, every monomial ideal $I = \langle \mathbf{x}^{\mathbf{m}^1}, \dots, \mathbf{x}^{\mathbf{m}^r} \rangle \subset K[x_1, \dots, x_n]$ (lower set $L = \mathbb{N}^n \setminus \langle G \rangle$), and every permutation $\boldsymbol{\pi}$ of $\{1, \dots, n\}$, the $(\boldsymbol{\pi}, \boldsymbol{\pi})$-organized block decomposition $\mathcal{D} = (B^1, \dots, B^s)$ of $L$ (Algorithm 10.2) **always has an acyclic intersection graph $\Gamma(\mathcal{D})$ and always admits a subprime re-ordering** (satisfying all three equivalent Soleyman–Jahan conditions of Theorem 11.1).

   **Key Structural Invariant (Master Lemma):**
   Define the interleaved corner key $\Phi_{\boldsymbol \pi}(B) = (b_{\pi_1}, a_{\pi_1}, b_{\pi_2}, a_{\pi_2}, \dots, b_{\pi_n}, a_{\pi_n}) \in (\mathbb N^* \times \mathbb N)^n$ with lexicographic order $>_{\mathrm{lex}}$ ($\infty > m$ for all $m \in \mathbb N$). Then for every pair of distinct blocks $B^u, B^v \in \mathcal D$ ($u \ne v$):

$$
\mathbf a^u \preceq \mathbf b^v \implies \Phi_{\boldsymbol \pi}(B^u) >_{\mathrm{lex}} \Phi_{\boldsymbol \pi}(B^v).
$$

   In particular, sorting $\mathcal D$ in strictly decreasing order of $\Phi_{\boldsymbol \pi}$ always produces a valid subprime re-ordering of $\mathcal D$.

   **Proof Sketch (Strong Induction on First Differing Coordinate $h$):**
   Let $h \in \{1, \dots, n\}$ be the first coordinate (under $\boldsymbol \pi$) where $(b^u_{\pi_h}, a^u_{\pi_h}) \ne (b^v_{\pi_h}, a^v_{\pi_h})$.
   - **Case 1 ($b^u_{\pi_h} < b^v_{\pi_h}$):** Step $h$ of directional $\boldsymbol \pi$-extension (Algorithm 9.3) yields a generator $\mathbf m \in G \cup H^u$ stopping $B^u$ at $m_{\pi_h} = b^u_{\pi_h} + 1$, and $\mathbf m \preceq \mathbf b^v$. If $\mathbf m \in G$, Lemma 3.2 contradicts $B^v \subseteq L$. If $\mathbf m = \mathbf p^{\ell u} = \max(\mathbf a^\ell, \mathbf a^u) \in H^u$ ($\ell < u$), then $\mathbf a^\ell \prec_\pi \mathbf a^u$ while $a^\ell_{\pi_h} = b^u_{\pi_h} + 1 > a^u_{\pi_h}$, forcing a first coordinate $t < h$ with $a^\ell_{\pi_t} < a^u_{\pi_t} = a^v_{\pi_t}$. Applying the induction hypothesis to $(\ell, v)$ at their first differing coordinate $q \le t < h$ forces $b^\ell_{\pi_q} > b^v_{\pi_q} = b^u_{\pi_q}$; since $\mathbf a^u \preceq \mathbf p^{\ell u} \preceq \mathbf b^\ell$, this contradicts the induction hypothesis on $(u, \ell)$ at $q < h$.
   - **Case 2 ($b^u_{\pi_h} = b^v_{\pi_h}$ and $a^u_{\pi_h} < a^v_{\pi_h}$):** Let $\mathbf y = \max(\mathbf a^u, \mathbf a^v) \in B^v \subseteq L$, and let $\mathbf q$ be obtained from $\mathbf y$ by replacing coordinate $\pi_h$ with $a^u_{\pi_h}$. Then $\mathbf q \prec \mathbf y \in L$ (so $\mathbf q \in B^w$ for some $w$) and $\mathbf q \prec_\pi \mathbf a^v$ (so $w < v$, $w \ne v$), with $\mathbf a^w \preceq \mathbf b^v$ and $\mathbf a^u \preceq \mathbf b^w$. At the first differing coordinate $q^* \le h$ of $B^w$ and $B^v$: if $q^* < h$, the induction hypothesis on $(w, v)$ and $(u, w)$ gives a contradiction; if $q^* = h$, Case 1 at $h$ forces $b^w_{\pi_h} = b^v_{\pi_h}$, whence $\mathbf y \in B^w \cap B^v$, contradicting disjointness.

2. **Theorem 2 (3 Dimensions, All $\boldsymbol{\pi}, \boldsymbol{\sigma} \in S_3$):**
   For $n = 3$, every monomial ideal $I \subset K[x_1, x_2, x_3]$, and every pair of permutations $\boldsymbol{\pi}, \boldsymbol{\sigma} \in S_3$ (including $\boldsymbol{\pi} \neq \boldsymbol{\sigma}$), the $(\boldsymbol{\pi}, \boldsymbol{\sigma})$-organized block decomposition $\mathcal{D}$ of $L$ **always has an acyclic intersection graph $\Gamma(\mathcal{D})$ and always admits a subprime re-ordering**.

   **Proof Sketch:**
   - *Zero First Coordinate Lemma* (proved for all $n \ge 1$ and all $\boldsymbol{\pi}, \boldsymbol{\sigma}$): every block $B^k \in \mathcal{D}$ satisfies $a^k_{\pi_1} = 0$.
   - Dropping coordinate $\pi_1$ projects $\mathcal{D}$ to a pairwise disjoint family of blocks in $\mathbb{N}^2$.
   - *Elementary 2D Disjoint-Block Acyclicity* (6-line pure $\mathbb{N}$ minimum-cycle proof): for any finite pairwise disjoint family of blocks in $\mathbb{N}^2$, the relation $(u \neq v \land \mathbf{a}^u \preceq \mathbf{b}^v)$ has no directed cycles (picking $k_2$ in a minimum-length cycle maximizing $a^{k_2}_1$ forces $b^{k_2}_2 < a^{k_3}_2$ and yields the shortcut $k_1 \to k_3$).
   - Topological sorting of this acyclic 2D relation directly yields a subprime re-ordering of $\mathcal{D}$.

### Remaining Open Problems in the Paper (Not Claimed Solved)
For complete mathematical honesty, the following other open questions mentioned in the paper remain open:
- General (non-special) organized decompositions in 3 dimensions via Procedure 7.4 (where blocks are not formed by directional extension; computational testing of 3,000 random 3D trials found 0 cycles).
- Box-product and $\mathfrak sl_2$ invariant-theory questions in Remark 2.3 (informal Cushman–Sanders test cancellation) and Remark 2.8 items 3, 5, 6, 7 (3×3 Jordan block diagram rules, classification of the method of tokens, matching factoring orders with Gröbner term orders, and incompressibility-preserving box products).

## 4. Formal Verification & Independent Testing

### Lean 4 Formalization (`BlockStanleySubprime.lean`)
- **File:** `BlockStanleySubprime.lean`
- **Toolchain:** Lean `v4.36.0` (`Init`-only, zero external imports, 1,514 lines, zero warnings, zero banned tokens).
- **Verified Main Theorems & `#print axioms`:**
  - `BlockStanley.master_lemma`: `[propext, Classical.choice, Quot.sound]`
  - `BlockStanley.pi_pi_gamma_acyclic`: `[propext, Classical.choice, Quot.sound]`
  - `BlockStanley.pi_pi_organized_always_subprime_reorderable`: `[propext, Classical.choice, Quot.sound]`
  - `BlockStanley.zero_first_coord_lemma`: `[propext, Classical.choice, Quot.sound]`
  - `BlockStanley.dim2_disjoint_blocks_acyclic`: `[propext, Quot.sound]`
  - `BlockStanley.dim3_pi_sigma_gamma_acyclic`: `[propext, Classical.choice, Quot.sound]`
  - `BlockStanley.dim3_pi_sigma_organized_always_subprime_reorderable`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification (`verify_all.py`)
- **File:** `verify_all.py` (portable stdlib-only Python 3).
- **Results:**
  - Exact reproduction of Paper Examples 10.3, 10.5, 10.6, and 11.6 (including the 4D $(\boldsymbol{\varepsilon}, \boldsymbol{\varepsilon}')$ McLagan–Smith 3-cycle).
  - Non-vacuity and exact faithfulness check of all `PiSigmaOrganized` specification fields against Algorithm 10.2 outputs.
  - Theorem 1 verified on 1,599 random $(\boldsymbol{\pi}, \boldsymbol{\pi})$ ideals across $n \in \{2, 3, 4, 5\}$ (13,672 ordered pairs, 0 violations, explicit $\Phi_{\boldsymbol{\pi}}$-descending re-ordering always subprime).
  - Theorem 2 verified on 5,400 3D $(\boldsymbol{\pi}, \boldsymbol{\sigma})$ runs covering all 36 permutation pairs in $S_3 \times S_3$ (0 cycles).

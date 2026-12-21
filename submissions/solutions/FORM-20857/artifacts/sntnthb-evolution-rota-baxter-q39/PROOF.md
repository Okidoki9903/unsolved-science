# Technical Report: Resolution of Question 39 Part 1 (`q:rb`) of `arXiv:2610.22248`

## 1. Problem Statement & Resolution Status

**Source:** I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026), Question 39 (`q:rb`):

> Classify Rota--Baxter operators of arbitrary weight on perfect evolution algebras in terms of the graph and describe the variety of such operators. For which evolution algebras are all local (resp. $`2`$-local) derivations derivations, and all local automorphisms automorphisms?

**Resolution Status:** **SOLVED_PART** — **Complete resolution of Part 1** (Rota--Baxter operators of arbitrary weight on perfect evolution algebras). Part 2 (local/$`2`$-local derivations and local automorphisms) remains open and is not claimed here.

For a finite-dimensional evolution algebra $`A`$ over a field $`K`$ with natural basis $`\{e_1, \dots, e_n\}`$ and structure matrix $`M = (m_{ki})`$ (so $`e_i^2 = \sum_k m_{ki} e_k`$ and $`e_i e_j = 0`$ for $`i \neq j`$), $`A`$ is **perfect** ($`A^2 = A`$) if and only if $`M`$ is invertible. A linear operator $`R : A \to A`$ is a **Rota--Baxter operator of weight $`\lambda \in K`$** if

$$R(x) R(y) = R\big(R(x)y + x R(y) + \lambda xy\big) \qquad \forall x, y \in A.$$

By Elduque--Labra's theory, both the automorphism group scheme and the derivation algebra of a perfect evolution algebra are governed by its directed graph $`\Gamma(A)`$. Our results show that **Rota--Baxter operators behave fundamentally differently**: for **every** weight $`\lambda \in K`$ (both $`\lambda = 0`$ and $`\lambda \neq 0`$), the variety $`\mathrm{RB}_\lambda(A)`$ is **not** determined by the directed graph $`\Gamma(A)`$ — neither its isomorphism type, nor its cardinality, nor its Krull dimension — even among 2-dimensional **absolutely simple** evolution algebras with the complete digraph $`K_2^\circ`$. We also provide the conceptual spectral explanation, complete classification for the entire 1-parameter symmetric $`K_2^\circ`$ family, all-dimension lifting for every $`n \ge 2`$, and a sharp weight-0 rigidity theorem for all permutation-graph perfect evolution algebras.

---

## 2. Summary of Formalized Theorems

All theorems are formally verified in `EvolutionRotaBaxter.lean` (`leanprover/lean4:v4.36.0`, `Init`-only, zero external imports, zero custom axioms).

| # | Lean Theorem | Mathematical Content |
|---|---|---|
| 1 | `rank1_weight0_iff` | Exact spectral characterization of rank-1 weight-0 Rota--Baxter operators on any $`n`$-dimensional perfect evolution algebra ($`\operatorname{char} K \neq 2`$): $`R(x) = \phi(x) v`$ lies in $`\mathrm{RB}_0(A)`$ iff $`v^2 = c v`$ ($`c \neq 0`$) and $`\phi(v \cdot x) = \frac{c}{2} \phi(x)`$ for all $`x`$. |
| 2 | `rank1_weight0_square_zero` | Every rank-1 weight-0 Rota--Baxter operator on a perfect evolution algebra satisfies $`R^2 = 0`$. |
| 3 | `symEvo_weight0_classification_line` | For $`A(a, b)`$ ($`a, b, a+b, a-b \neq 0`$, $`\operatorname{char} K \neq 2`$) with $`2\gamma = 1`$ ($`\gamma = (a-b)/(a+b)`$, i.e. $`a = 3b`$), $`\mathrm{RB}_0(A(a, b)) = \{ t \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix} : t \in K \} \cong \mathbb{A}^1_K`$. |
| 4 | `symEvo_weight0_classification_trivial` | For $`A(a, b)`$ with $`2\gamma \neq 1`$ (i.e. $`a \neq 3b`$), $`\mathrm{RB}_0(A(a, b)) = \{ 0 \}`$. |
| 5 | `symEvo_nonzero_weight_size2` | For $`A(a, b)`$ with $`2\gamma = 1`$ and any $`\lambda \neq 0`$, $`\mathrm{RB}_\lambda(A(a, b)) = \{ 0, -\lambda I \}`$ (exact cardinality $`2`$, even over algebraically closed fields). |
| 6 | `symEvo_nonzero_weight_size8` | For $`A(a, b)`$ with $`2\gamma - 1 = c^2`$ ($`c \neq 0`$) and any $`\lambda \neq 0`$, $`\mathrm{RB}_\lambda(A(a, b))`$ consists of exactly $`8`$ pairwise distinct operators (`symRB8 lam c`). |
| 7 | `non_graphicality_all_weights` | Over any field $`K`$ with $`\operatorname{char} K \notin \{2, 3, 5\}`$, $`A_1 = A(3, 1)`$ and $`A_2 = A(3, -2)`$ are perfect with identical complete graph $`K_2^\circ`$, yet at $`\lambda = 0`$ we have $`\dim \mathrm{RB}_0(A_1) = 1`$ vs $`\mathrm{RB}_0(A_2) = \{0\}`$, and at every $`\lambda \neq 0`$ we have $`|\mathrm{RB}_\lambda(A_1)| = 2`$ vs $`|\mathrm{RB}_\lambda(A_2)| = 8`$. |
| 8 | `non_graphicality_weight0_all_dim` | All-dimension lifting ($`n = m + 2 \ge 2`$): $`A_1 \oplus K^m`$ and $`A_2 \oplus K^m`$ are $`n`$-dimensional perfect evolution algebras with identical directed graphs, yet $`\mathrm{RB}_0(A_1 \oplus K^m)`$ contains a 1-dimensional line of nonzero operators while $`\mathrm{RB}_0(A_2 \oplus K^m) = \{0\}`$. |
| 9 | `perm_graph_weight0_rigidity` | For any $`n`$-dimensional permutation-graph perfect evolution algebra ($`e_i^2 = c_i e_{\sigma(i)}`$, $`c_i \neq 0`$), if $`2^L \neq 1`$ in $`K`$ on every cycle of $`\sigma`$, then $`\mathrm{RB}_0(A) = \{0\}`$. |
| 10 | `diag_weight0_rigidity` | Every diagonal perfect evolution algebra $`K^n`$ ($`e_i^2 = c_i e_i`$, $`c_i \neq 0`$) satisfies $`\mathrm{RB}_0(K^n) = \{0\}`$ in every characteristic (including $`\operatorname{char} K = 2`$). |
| 11 | `char3_twoCycle_nonzero_rb0` | Sharpness witness for Theorem 9: over $`\mathbb{F}_3`$ (where $`2^2 = 1`$), the perfect 2-cycle $`e_0^2 = e_1, e_1^2 = e_0`$ has the nonzero weight-0 Rota--Baxter operator $`\operatorname{diag}(1, 2)`$. |

---

## 3. Proof Strategy

1. **Eigenbasis Reduction for the Symmetric $`K_2^\circ`$ Family:**
   For $`M = \begin{pmatrix} a & b \\ b & a \end{pmatrix}`$ with $`a, b, a+b, a-b \neq 0`$ and $`\operatorname{char} K \neq 2`$, the basis change $`U = (a+b)^{-1}(e_1 + e_2)`$, $`W = (a+b)^{-1}(e_1 - e_2)`$ puts the multiplication into canonical form:
   $$U^2 = U, \qquad W^2 = U, \qquad U W = W U = \gamma W, \qquad \gamma = \frac{a - b}{a + b} \notin \{0, 1, -1\}.$$
   Writing $`R(U) = p U + q W`$ and $`R(W) = r U + s W`$, the $`(W, W)`$ Rota--Baxter equation immediately yields the factored constraint $`(2s + \lambda) q = 0`$, splitting the entire variety $`\mathrm{RB}_\lambda(A(a, b))`$ cleanly into $`q = 0`$ and $`q \neq 0`$ with no Groebner basis computation required. The arithmetic invariant $`2\gamma - 1`$ completely controls the variety:
   - When $`2\gamma - 1 = 0`$ ($`\gamma = 1/2`$, realized by $`A_1 = A(3, 1)`$), the eigenvalue $`1/2`$ of $`L_U`$ produces a 1-dimensional line of rank-1 operators at $`\lambda = 0`$, while collapsing $`\mathrm{RB}_\lambda(A_1)`$ to just $`\{0, -\lambda I\}`$ at every $`\lambda \neq 0`$.
   - When $`2\gamma - 1 = c^2`$ with $`c \in K^\times`$ (realized by $`A_2 = A(3, -2)`$ with $`\gamma = 5, c = 3`$), $`\mathrm{RB}_0(A_2) = \{0\}`$ while $`\mathrm{RB}_\lambda(A_2)`$ has $`8`$ explicit pairwise distinct operators ($`2`$ trivial, $`4`$ rank-1, $`2`$ invertible) for every $`\lambda \neq 0`$.

2. **All-Dimension Lifting ($`n \ge 2`$):**
   For $`B = A \oplus K^m`$ ($`A`$ perfect of dimension $`2`$ with $`\mathrm{RB}_0(A) = \{0\}`$), the diagonal weight-0 equations for $`j \ge 2`$ force $`r_{kj} = 0`$ for all $`k \ge 2`$; perfection of $`A`$ then forces $`r_{kj} = 0`$ for $`k < 2, j \ge 2`$; the top-left $`2 \times 2`$ block satisfies $`\mathrm{RB}_0(A)`$ and hence vanishes; finally the remaining bottom-left entries satisfy $`r_{ki}^2 = 0`$ and vanish.

3. **Permutation-Graph Rigidity:**
   The $`(e_i, e_i)`$ weight-0 identity gives $`r_{ki}^2 c_k = 2 r_{ii} c_i r_{\sigma(k), \sigma(i)}`$. Taking $`k = i`$ gives $`r_{ii}(r_{ii} - 2 r_{\sigma(i), \sigma(i)}) = 0`$; iterating around any cycle of length $`L`$ forces $`(2^L - 1) r_{ii} = 0`$, hence $`r_{ii} = 0`$ and consequently $`r_{ki} = 0`$ for all $`k, i`$.

---

## 4. Verification & Axiom Audit

- **Lean 4 version:** `leanprover/lean4:v4.36.0` (standalone `Init`-only, zero external imports).
- **Line count (`EvolutionRotaBaxter.lean`):** ~3,100 lines.
- **Axioms verified via `#print axioms`:**
  - `char3_twoCycle_nonzero_rb0`: `[propext, Quot.sound]`
  - All other 10 main theorems: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification (`verify_all.py`):**
  - Exact rational ($`\mathbb{Q}`$) checks of $`A_1, A_2`$, all $`8`$ operators for $`\lambda \in \{1, 2, -5/3\}`$, and lifts in dimensions $`3, 4`$.
  - Exhaustive finite-field enumeration over $`\mathbb{F}_7`$ confirming exact counts $`(|\mathrm{RB}_0(A_1)|, |\mathrm{RB}_1(A_1)|, |\mathrm{RB}_0(A_2)|, |\mathrm{RB}_1(A_2)|) = (7, 2, 1, 8)`$, plus $`\mathbb{F}_3`$ 2-cycle witness and $`\mathbb{F}_5`$ 2-cycle rigidity.
  - Automated hygiene audit and Lean 4 build check: `ALL CHECKS PASSED`.

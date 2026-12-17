# Technical Report: Resolution of Question 12 (`q:hered`) in `arXiv:2610.22248`

## 1. Target Problem & Novelty Audit

**Source:** I. Kaygorodov, C. Martín González, and A. Viruel, *Evolution algebras: a survey of results and a list of open problems*, `arXiv:2610.22248` (October 2026), Section 2.2.2, **Question 12 (`q:hered`)**:

> **Question 12 (Hereditary evolution algebras).** Characterise the evolution algebras all of whose subalgebras are evolution algebras. Is this property detected by the graphs? Is it preserved by tensor products and direct sums? What about ideals?

**Prior literature:** Camacho, Khudoyberdiyev, and Omirov (2019) classified nilpotent evolution algebras whose subalgebras all have extendable natural bases; García-Martínez and Pérez-Rodríguez (2026) settled two of their conjectures; Ladra and Pérez-Rodríguez (2025) proved that every regular (perfect) evolution algebra is hereditary. A literature and repository audit through December 2026 confirmed that Question 12 had no prior resolution for direct sums, tensor products, graph detectability, ideal-heredity vs. heredity separation, or the low-dimensional equivalence hierarchy.

## 2. Main Results

Throughout, $K$ denotes an arbitrary field (of any characteristic unless explicitly stated), and an $n$-dimensional evolution $K$-algebra is given by a structure matrix $`M \in M_n(K)`$ with product $`(x * y)_j = \sum_{i=0}^{n-1} x_i y_i M_{ij}`$ on $K^n$. A subspace $S \subseteq K^n$ is an evolution subspace if it has a basis $`\{b_0, \dots, b_{k-1}\}`$ with $`b_i * b_j = 0`$ for all $i \ne j$.

We call $E = (K^n, M)$:
- **hereditary** if every subalgebra of $E$ is an evolution algebra;
- **ideal-hereditary** if every ideal of $E$ is an evolution algebra.

### Theorem 1 (Perfect Implies Hereditary, `hereditary_of_perfect`)
For every field $K$ (including $\operatorname{char} K = 2$), every $n \in \mathbb{N}$, and every invertible structure matrix $`M \in GL_n(K)`$, the evolution algebra $(K^n, M)$ is hereditary.

*Proof outline:* Given any subalgebra $S \subseteq K^n$, construct a reduced row echelon form (RREF) basis $`v_0, \dots, v_{k-1}`$ of $S$ with pivot coordinates $`p_0, \dots, p_{k-1}`$ satisfying $`(v_a)_{p_b} = \delta_{ab}`$. Because $M$ is invertible, the Hadamard product $`x \odot y = (x_i y_i)_i`$ maps $S \times S$ into the $k$-dimensional space $`S \cdot M^{-1} = \mathrm{span}\{v_a M^{-1}\}`$. For any $i \ne j$, applying the linear dependence lemma to the $k+1$ vectors $`v_0 \odot v_0, \dots, v_{k-1} \odot v_{k-1}, v_i \odot v_j \in S \cdot M^{-1}`$ and evaluating at each pivot coordinate $`p_b`$ forces all coefficients of $`v_a \odot v_a`$ to vanish, yielding $`v_i \odot v_j = 0`$ and hence $`v_i * v_j = 0`$.

### Theorem 2 (Low Dimension, `hereditary_dim_le_two`)
For every field $K$ and every $n \le 2$, every $n$-dimensional evolution $K$-algebra is hereditary.

### Theorem 3 (Failure under Direct Sums, `directSum_not_idealHereditary`, `directSum_not_hereditary`)
Over **every** field $K$, neither heredity nor ideal-heredity is preserved by direct sums.

*Witness:* Let $`A_2`$ be the 2-dimensional nilpotent evolution algebra with $`e_0^2 = e_0 + e_1`$, $`e_1^2 = -(e_0 + e_1)`$. By Theorem 2, $`A_2`$ is hereditary (and ideal-hereditary). In $`A_2 \oplus A_2`$, the 3-dimensional subspace

$$S = \{x \in K^4 : x_0 - x_1 = x_2 - x_3\} = \mathrm{span}\{u, v, w\},$$

with $`u = e_0 + e_1`$, $`v = e_2 + e_3`$, $`w = e_0 + e_2`$, contains $`(A_2 \oplus A_2)^2 = \mathrm{span}\{u, v\}`$ and is therefore an **ideal**. Its multiplication table is

$$u^2 = v^2 = uv = 0, \qquad uw = u, \qquad vw = v, \qquad w^2 = u + v.$$

By our general obstruction lemma `not_evol_S3`, $S$ has no natural basis over $K$ (for any characteristic).

### Theorem 4 (Failure under Tensor Products, `tensorProd_not_idealHereditary`, `tensorProd_not_hereditary`)
Over **every** field $K$, neither heredity nor ideal-heredity is preserved by tensor products — even when both factors are indecomposable and one factor is simple.

*Witness:* Take $`A_2`$ (indecomposable, hereditary) and the 2-dimensional simple cyclic evolution algebra $`C_2`$ ($`f_0^2 = f_1`$, $`f_1^2 = f_0`$, hereditary). In $`A_2 \otimes C_2`$, the 3-dimensional ideal

$$S = \mathrm{span}\{(e_0 + e_1) \otimes f_0,\; (e_0 + e_1) \otimes f_1,\; e_0 \otimes f_0 + e_0 \otimes f_1\}$$

satisfies $u^2 = v^2 = uv = 0$, $uw = v$, $vw = u$, $w^2 = u + v$, and by `not_evol_S3` has no natural basis over $K$.

### Theorem 5 (Sharp Graph-Detection Dichotomy, `not_graph_detected_of_card_ge_three`, `graph_detected_of_card_eq_two`)
- **If $|K| \ge 3$:** Neither heredity nor ideal-heredity is detected by the associated digraph $\Gamma(E, B)$, already in **minimal dimension 3**. Fix $\alpha \in K \setminus \{0, 1\}$ and compare:

  $$E_3 : \begin{pmatrix} 1 & 1 & 0 \\ -1 & -1 & 0 \\ 0 & -1 & 1 \end{pmatrix}, \qquad E_3'(\alpha) : \begin{pmatrix} 1 & 1 & 0 \\ 1 & \alpha & 0 \\ 0 & -1 & 1 \end{pmatrix}.$$

  Both have the exact same support digraph. $`E_3'(\alpha)`$ has explicit inverse with determinant $\alpha - 1 \ne 0$, hence is perfect and hereditary by Theorem 1. By contrast, $`E_3^2 = \mathrm{span}\{e_0 + e_1, e_0 + e_2\}`$ is a 2-dimensional ideal isomorphic to $`U_2`$ ($v^2 = 0$, $vw = v$, $w^2 = w$), which has no natural basis over any field $K$ (`not_evol_U2`).
- **If $|K| = 2$:** Any two evolution algebras over $`\mathbb{F}_2`$ with the same support digraph have identical structure matrices, so heredity and ideal-heredity are trivially determined by the graph.

### Theorem 6 (Strict Separation of Ideal-Hereditary and Hereditary, `idealHereditary_not_hereditary_dim4`)
Over **every** field $K$, ideal-heredity is strictly weaker than heredity, witnessed in **minimal dimension 4** by:

$$E_4 : \quad e_0^2 = e_0 + e_1, \quad e_1^2 = -(e_0 + e_1), \quad e_2^2 = e_2 + e_3, \quad e_3^2 = -e_1.$$

- **Ideal-hereditary:** Every ideal $`I \subseteq E_4`$ is proved to be one of $`E_4`$, $`\mathrm{span}\{e_0, e_1, e_2 + e_3\}`$, $`\mathrm{span}\{e_0, e_1, e_3\}`$, $`\mathrm{span}\{e_0, e_1\}`$, a 1-dimensional subspace, or $\{0\}$ — each explicitly possessing a natural basis over $K$.
- **Not hereditary:** The 2-dimensional non-ideal subalgebra $`S = \mathrm{span}\{e_0 + e_1, e_0 + e_2 + e_3\}`$ is isomorphic to $`U_2`$ and has no natural basis over $K$ (`not_evol_U2`).

### Theorem 7 (Complete Dimension-3 Characterization & Dimension-4 Threshold, `dim3_hereditary_iff_idealHereditary_iff_square_evol`, `square_evol_not_idealHereditary_dim4`)
Consider the hierarchy:

$$(1)\; E \text{ is hereditary} \;\Longrightarrow\; (2)\; E \text{ is ideal-hereditary} \;\Longrightarrow\; (3)\; E^2 \text{ is an evolution algebra}.$$

- **Dimension $\le 3$ ($\operatorname{char} K \ne 2$):** All three conditions are **equivalent**. In particular, a 3-dimensional evolution algebra over $K$ ($\operatorname{char} K \ne 2$) is hereditary if and only if $E^2$ is an evolution algebra.
- **Dimension $4$ (every field $K$):** Both reverse implications fail: $`E_4`$ satisfies (2) and (3) but not (1), while $`A_2 \oplus A_2`$ satisfies (3) (since $`(A_2 \oplus A_2)^2`$ is a 2-dimensional zero algebra) but not (2).

## 3. Formal Verification & Audit Summary

- **File:** `HereditaryEvolutionAlgebras.lean` (2,829 lines, pure `Init`-only Lean 4 `v4.36.0`, zero external imports).
- **Compilation:** `lean HereditaryEvolutionAlgebras.lean` exits with code 0, zero errors, zero warnings.
- **Axioms verified via `#print axioms`:**
  - `HereditaryEvolution.hereditary_of_perfect`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.hereditary_dim_le_two`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.directSum_not_idealHereditary`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.directSum_not_hereditary`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.tensorProd_not_idealHereditary`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.tensorProd_not_hereditary`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.not_graph_detected_of_card_ge_three`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.graph_detected_of_card_eq_two`: `[Quot.sound]`
  - `HereditaryEvolution.idealHereditary_not_hereditary_dim4`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.square_evol_not_idealHereditary_dim4`: `[propext, Classical.choice, Quot.sound]`
  - `HereditaryEvolution.dim3_hereditary_iff_idealHereditary_iff_square_evol`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification:** `verify_all.py` passes with exit code 0, independently verifying all counterexamples over $\mathbb{Q}$ and finite fields $`\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7`$ (including exhaustive ideal enumeration of $`E_4`$ over $`\mathbb{F}_2, \mathbb{F}_3, \mathbb{F}_5`$) and checking static hygiene.

## 4. Remaining Open Scope

While all structural yes/no questions of Question 12 (direct sums, tensor products, graph detection across all field cardinalities, ideal-heredity vs. heredity separation, and complete characterization in dimensions $\le 3$) are resolved and machine-verified, an intrinsic classification of all hereditary evolution algebras in arbitrary dimension $n \ge 4$ remains open.

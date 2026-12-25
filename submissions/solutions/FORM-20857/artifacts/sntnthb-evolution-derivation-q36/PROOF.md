# Resolution Report: Question 36 (`q:der`, Nilpotent & Solvable Realization) in `arXiv:2610.22248`

## 1. Status & Target Open Problem

- **Verdict:** `SOLVED_PART` (explicit yes/no subquestion of Question 36 completely resolved with a sharp structural theorem and sharpness witness; the remaining open-ended classification subquestions of Question 36 are clearly delineated).
- **Source paper:** I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026).
- **Target problem (verbatim from `arXiv:2610.22248`, Question 36 / `q:der`, Realisation of derivation algebras):**

> Which finite-dimensional Lie algebras are isomorphic to $\operatorname{Der}(A)$ for an evolution algebra $A$? **Can every nilpotent or solvable Lie algebra be realised?** Which semisimple ones?

- **Resolution of the explicit yes/no subquestion:** **NO**, for **both** nilpotent and solvable Lie algebras. Over any algebraically closed field $K$ of characteristic $0$ (and hence over every field of characteristic $0$ by flat base change), **every nilpotent derivation algebra $\operatorname{Der}(A)$ of a finite-dimensional evolution algebra $A$ has nilpotency class at most $3$**. In particular, the $5$-dimensional nilpotent (hence solvable) filiform Lie algebra $`\mathfrak{f}_5`$ of nilpotency class $4$ cannot be realized as $\operatorname{Der}(A)$ for any finite-dimensional evolution algebra $A$. Moreover, the bound $\le 3$ is **sharp** over every field of characteristic $0$, witnessed by an explicit $8$-dimensional $\mathbb{Q}$-rational evolution algebra whose derivation algebra is nilpotent of exact nilpotency class $3$.

## 2. Novelty Audit (Through December 2026)

Prior to formalization, systematic web searches were conducted across `arxiv.org` and `zenodo.org` through December 2026 for:

- `site:arxiv.org "Realisation of derivation algebras" "evolution algebra"`
- `site:zenodo.org "evolution algebra" "derivation" "nilpotent"`
- `"solvable Lie algebra" "derivation algebra" "evolution algebra"`
- `"algebraic Lie algebra" "derivation" "evolution algebra"`
- `"Heisenberg" "derivation" "evolution algebra"`
- `"nilpotency class" "derivation algebra" "evolution algebra"`

**Findings:**
- Conjecture 5 (`c:so`, semisimple derivation algebras) is a separate item already addressed in prior work (PR `#4215`, excluded).
- No prior paper, preprint, or Zenodo deposit through December 2026 resolves the nilpotent/solvable realization subquestion of Question 36 (`q:der`) or establishes the sharp nilpotency-class bound $\le 3$ for nilpotent derivation algebras of evolution algebras.

## 3. Mathematical Proof Overview

Let $K$ be an algebraically closed field of characteristic $0$, and let $A$ be an $n$-dimensional evolution $K$-algebra with natural basis $`\{e_1, \dots, e_n\}`$ and multiplication $`e_i^2 = \sum_k M_{ik} e_k`$, $`e_i e_j = 0`$ for $i \ne j$. Suppose $\operatorname{Der}(A)$ is nilpotent (in fact, the proof only requires the weaker Engel-type condition `IsNilpotentDer A`: for every $D \in \operatorname{Der}(A)$ there exists $k \ge 1$ such that $`\operatorname{ad}(D)^k = 0`$ on $\operatorname{Der}(A)$).

### Step 1: Spectral / Jordan–Chevalley Decomposition Inside $\operatorname{Der}(A)$

For any $D \in \operatorname{Der}(A)$, the minimal/annihilating polynomial of $D$ splits over $K$ into linear factors. By Bézout's identity for coprime polynomials, the spectral projections onto the generalized eigenspaces $`V_\lambda = \ker((D - \lambda I)^m)`$ are polynomials in $D$. Using the shifted Leibniz identity

$$
(D - (\lambda + \mu) I)^N (x y) = \sum_{r=0}^{N} \binom{N}{r} \bigl((D - \lambda I)^r x\bigr)\bigl((D - \mu I)^{N-r} y\bigr),
$$

one obtains $`V_\lambda \cdot V_\mu \subseteq V_{\lambda + \mu}`$, which forces the semisimple part $`D_s = \sum_\lambda \lambda P_\lambda`$ and nilpotent part $`D_n = D - D_s`$ to both lie in $\operatorname{Der}(A)$. Because $\operatorname{Der}(A)$ is Engel-nilpotent, $`\operatorname{ad}(D_s)`$ is both diagonalizable (on $\operatorname{End}(A)$) and nilpotent on $\operatorname{Der}(A)$, hence $`\operatorname{ad}(D_s) = 0`$ on $\operatorname{Der}(A)$: **$D_s$ is central in $\operatorname{Der}(A)$**. Consequently, all commutators depend only on the nilpotent parts $`D_n`$.

### Step 2: Block Lower-Triangular Structure and Vanishing Diagonal Scalars

Partition the basis indices into the annihilator $`Z = \{i : e_i^2 = 0\}`$ and collinearity classes $`I_1, \dots, I_r`$ of nonzero squares (where $`i \sim j \iff e_j^2 = \lambda_{ij} e_i^2`$ with $`\lambda_{ij} \ne 0`$). For any $D \in \operatorname{Der}(A)$:
- $`D_{ij} = 0`$ whenever $j \in Z$ and $i \notin Z$ (`der_zero_row_col`);
- $`D_{ij} = 0`$ whenever $i, j \notin Z$ lie in distinct collinearity classes (`der_non_collinear_zero`);
- On each collinearity class $C$ with fixed reference index $`i_0 \in C`$ and scalars $`\lambda_i \ne 0`$ ($`e_i^2 = \lambda_i e_{i_0}^2`$), the diagonal entries $`D_{ii}`$ are all equal to a common scalar $`s_C`$ (`der_collinear_diag_eq`), and the off-diagonal entries satisfy $`\lambda_i D_{ij} + \lambda_j D_{ji} = 0`$ (`der_collinear_skew`).

For a **nilpotent** derivation $D \in \operatorname{Der}(A)$, its diagonal block $B$ on $C$ satisfies $`B + B^{T_\lambda} = 2 s_C I_C`$, where $`B^{T_\lambda}`$ is the $\lambda$-adjoint. Hence $B$ and $`B^{T_\lambda}`$ commute and are both nilpotent, so $`2 s_C I_C = B + B^{T_\lambda}`$ is nilpotent, forcing $`s_C = 0`$ (`nilp_der_diag_zero`).

### Step 3: Left-Ideal Lemma on the Annihilator Block $Z$

For any derivation $D \in \operatorname{Der}(A)$, the matrix obtained by zeroing all rows outside $Z$ is again a derivation (`der_split_bot`). Moreover, for any $a \in Z$ and any $D \in \operatorname{Der}(A)$, moving row $a$ of $D$ to another row $b \in Z$ (and zeroing all other rows) produces a derivation (`der_bot_row_move`). If $D$ is a nilpotent derivation with $`D_{ab} \ne 0`$ for some $a, b \in Z$, then moving row $a$ to row $b$ yields a derivation $E$ supported on row $b$ with diagonal entry $`E_{bb} = D_{ab} \ne 0`$; then $`E^2 = E_{bb} E`$ is non-nilpotent and acts non-nilpotently on $\operatorname{Der}(A)$ via $`\operatorname{ad}(E)`$, contradicting nilpotency of $\operatorname{Der}(A)$. Thus **$D_{ab} = 0$ for all $a, b \in Z$ and all nilpotent $D \in \operatorname{Der}(A)$** (`nilp_der_Z_block_zero`).

### Step 4: Orthogonal Stabilizer Triple-Zero Lemma on Each Collinearity Class

On each collinearity class $C$, equip $K^C$ with the nondegenerate symmetric bilinear form $`\langle u, v \rangle_\lambda = \sum_{i \in C} \lambda_i u_i v_i`$. For any $u, v \in K^C$ annihilating the projection $W_C$ of $`A^2`$ onto $K^C$, the rank-$2$ skew-adjoint operator $`R(u, v)(w) = \langle v, w \rangle_\lambda u - \langle u, w \rangle_\lambda v`$ extends by zero to a derivation of $A$. Since $\operatorname{Der}(A)$ is nilpotent, the Lie subalgebra $`\mathfrak{h}_C = \{X \in \mathfrak{so}(K^C, \lambda) : X(W_C) = 0\}`$ is nilpotent. Analyzing the orthogonal complement $`W_C^\perp`$ yields that $`\dim(W_C^\perp / \operatorname{rad}(W_C^\perp)) \le 1`$ (otherwise $`\mathfrak{so}_3`$ or non-nilpotent semidirect products embed in $`\mathfrak{h}_C`$), which forces **$X Y Z = 0$ for all nilpotent $X, Y, Z \in \mathfrak{h}_C$** (`nilp_der_block_triple_zero`).

### Step 5: 4-Fold Associative Product Vanishing and Class $\le 3$

Combining Steps 2–4: for any four nilpotent derivations $`N_1, N_2, N_3, N_4 \in \operatorname{Der}(A)`$, each $`N_t`$ is strictly block lower-triangular with zero $(Z, Z)$-block and $(C, C)$-blocks whose $3$-fold products vanish. Expanding the $4$-fold matrix product $`N_1 N_2 N_3 N_4`$ therefore produces only terms containing either a $3$-fold product inside some collinearity class $C$ or a $(Z, Z)$ transition, all of which vanish (`nilp_der_quad_mul_zero`). Since every commutator of derivations equals the commutator of their nilpotent parts (Step 1), expanding the $4$-fold commutator $`[[[D_1, D_2], D_3], D_4]`$ into $8$ signed $4$-fold associative products of nilpotent parts gives **$[[[D_1, D_2], D_3], D_4] = 0$** (`der_nilpotent_class_le_three`).

### Step 6: Counterexample $`\mathfrak{f}_5`$ and Sharpness Witness `classThreeEvoAlg`

- **Non-realizability of $`\mathfrak{f}_5`$ (`filiform5_not_realizable`):** The $5$-dimensional filiform Lie algebra $`\mathfrak{f}_5`$ with nonzero brackets $`[e_0, e_1] = e_2`$, $`[e_0, e_2] = e_3`$, $`[e_0, e_3] = e_4`$ is nilpotent of class $4$ (hence solvable), with $`[[[e_0, e_1], e_0], e_0] = e_4 \ne 0`$. Any isomorphism $`\mathfrak{f}_5 \cong \operatorname{Der}(A)`$ forces $\operatorname{Der}(A)$ to be nilpotent, contradicting Theorem 1.
- **Sharpness (`classThreeEvoAlg_exact_class_three`):** Define the $8$-dimensional $\mathbb{Q}$-rational evolution algebra $`A_3`$ (`classThreeEvoAlg K`) with basis $`e_0, \dots, e_7`$ and squares:
  - $`e_i^2 = \lambda_i (e_0 + e_1 + e_5)`$ for $`i \in \{0, 1, 2, 3, 4\}`$, where $`(\lambda_0, \lambda_1, \lambda_2, \lambda_3, \lambda_4) = (1, -1, 1, -1, 1)`$;
  - $`e_5^2 = e_2 + e_3 + e_5 + e_6`$;
  - $`e_6^2 = 0`$ (annihilator $Z = \{6\}$);
  - $`e_7^2 = e_2 + e_3 + e_5 + 2 e_6`$.

  Over any field $K$ of characteristic $0$, every $4$-fold associative product $`D_1 D_2 D_3 D_4`$ of derivations of $`A_3`$ vanishes (hence every $4$-fold commutator vanishes), while the explicit derivations $`B_1, B_2, B_6 \in \operatorname{Der}(A_3)`$ satisfy $`[[B_1, B_2], B_6]_{6,0} = 1 \ne 0`$. Over $\mathbb{Q}$, $\dim \operatorname{Der}(A_3) = 8$ with lower central series dimensions $8 > 4 > 2 > 0$.

## 4. Lean 4 Formalization & Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (`lean-toolchain`).
- **Standalone Lean 4 file:** `EvolutionDerivationObstruction.lean` (`Init`-only, zero external imports, zero custom axioms, zero metaprogramming/unsafe declarations, 5,412 lines).
- **Formalized main theorems & `#print axioms` audit:**
  1. `EvolutionDerivationObstruction.der_nilpotent_class_le_three` — axioms: `[propext, Classical.choice, Quot.sound]`.
  2. `EvolutionDerivationObstruction.filiform5_not_realizable` — axioms: `[propext, Classical.choice, Quot.sound]`.
  3. `EvolutionDerivationObstruction.classThreeEvoAlg_exact_class_three` — axioms: `[propext, Classical.choice, Quot.sound]`.
- **Independent Python verification (`verify_all.py`):**
  - Pure Python 3 stdlib (`fractions.Fraction` exact arithmetic): verified $\dim \operatorname{Der}(A_3) = 8$, LCS `[8, 4, 2, 0]`, `[[B1, B2], B6][6][0] = 1`; verified $6$-dimensional Heisenberg witness $\dim \operatorname{Der} = 3$, LCS `[3, 1, 0]`; verified $`\mathfrak{f}_5`$ Jacobi identity and LCS `[5, 3, 2, 1, 0]`.
  - Hygiene check: zero banned tokens across all workspace files, zero forbidden Lean declarations.
  - Live Lean 4 compilation: exit code `0`, `0` errors, `0` warnings, standard axioms only.

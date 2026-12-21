# Technical Report: Complete Resolution of Question 17 (`q:radicals`) of `arXiv:2610.22248`

## 1. Target Problem

From I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026):

> **Question 17 (`q:radicals`, Radicals and combinatorial detectability):** Which algebraic properties of a non-perfect evolution algebra (semiprimeness, primeness, regularity, existence of non-trivial radicals) can be read off from a single natural basis, which from the family of all graphs, and which from neither?

Prior work by Cabrera Casado et al. (`[CCGMMR26]`, `arXiv:2404.08752`) established that semiprimeness and perfection cannot be read off from a *single* associated graph (via 2-dimensional examples), that under semiprimeness primeness is equivalent to downward directedness of any associated graph, and that von Neumann regularity and zero annihilator are characterized by a single graph. However, in dimension $`2`$, a non-degenerate non-perfect evolution algebra with $`\dim A^2 = 1`$ has $`\mathcal{G}(A) = \{[K_2^\circ]\}`$ when $`(A^2)^2 = 0`$ (not semiprime) and contains the graph $`\{1 \to 1, 2 \to 1\} \not\cong K_2^\circ`$ in $`\mathcal{G}(A)`$ when $`(A^2)^2 \neq 0`$ (prime/semiprime). Thus, 2-dimensional examples do not separate the *family of all graphs* $`\mathcal{G}(A)`$.

## 2. Main Mathematical Results

### Part I: Single-Natural-Basis Detectable Properties (Arbitrary Field $`K`$, Arbitrary Dimension $`n`$)

For every $`n \in \mathbb{N}`$, every finite-dimensional evolution algebra $`A = (K^n, \Omega)`$ over an arbitrary field $`K`$, and every natural basis $`B' = (P, Q)`$ of $`A`$ with associated directed graph $`\Gamma(A, B')`$:

1. **Zero annihilator (`zeroAnnihilator_iff_noSinks`):**
   $`\operatorname{Ann}(A) = 0 \iff \Gamma(A, B')`$ has no sinks ($`\forall k, \exists i, k \to i`$).
2. **Absorption radical (`absorptionRadical_trivial_iff_noSinks`):**
   $`\operatorname{rad}_{\mathrm{abs}}(A) = 0 \iff \operatorname{Ann}(A) = 0 \iff \Gamma(A, B')`$ has no sinks. Hence existence of a non-trivial absorption radical is detected from any single natural basis.
3. **von Neumann regularity (`vonNeumannRegular_iff_isolatedLoops`, `vonNeumannRegular_implies_perfect`):**
   $`A`$ is von Neumann regular ($`\forall x, \exists y, (xy)x = x`$) $`\iff \Gamma(A, B')`$ consists exclusively of isolated loops ($`\forall k, i, (k \to i) \leftrightarrow i = k`$). In particular, every von Neumann regular evolution algebra is perfect, so no non-perfect evolution algebra is von Neumann regular.
4. **Unitality (`hasUnit_iff_isolatedLoops`):**
   $`A`$ has a unit element $`\iff \Gamma(A, B')`$ consists exclusively of isolated loops.

### Part II: Neither-Detectable Properties via the 4D Triple $`(A_1, A_2, A_3)`$ ($`\operatorname{char}(K) \neq 2`$)

Define three 4-dimensional evolution $`K`$-algebras with standard basis $`\{e_0, e_1, e_2, e_3\}`$:

- **$`A_1`$ (non-perfect, $`\dim A_1^2 = 2`$):** $`e_0^2 = u_1`$, $`e_1^2 = -u_1`$, $`e_2^2 = w_1`$, $`e_3^2 = -w_1`$, where $`u_1 = (1, 1, 1, 1)`$ and $`w_1 = (1, 1, -1, -1)`$.
- **$`A_2`$ (non-perfect, $`\dim A_2^2 = 2`$):** $`e_0^2 = u_2`$, $`e_1^2 = -u_2`$, $`e_2^2 = w_2`$, $`e_3^2 = -w_2`$, where $`u_2 = (1, 1, 1, 1)`$ and $`w_2 = (1, -1, 1, -1)`$.
- **$`A_3`$ (perfect, $`\dim A_3^2 = 4`$):** $`\Omega_{A_3}(i, j) = -1`$ if $`i = j \neq 0`$, and $`1`$ otherwise (with explicit inverse over any field of characteristic $`\neq 2`$).

**Theorem (4D Graph-Family Collapse, `sameGraphFamily_A1_A2`, `sameGraphFamily_A1_A3`):**
For every field $`K`$ with $`\operatorname{char}(K) \neq 2`$, every natural basis of $`A_1`$, $`A_2`$, or $`A_3`$ has associated graph $`K_4^\circ`$ (the complete directed graph with loops on $`4`$ vertices). Hence
$$\mathcal{G}(A_1) = \mathcal{G}(A_2) = \mathcal{G}(A_3) = \{[K_4^\circ]\}.$$

*Proof sketch:* For $`A_1`$ and $`A_2`$, the natural-basis condition $`f_k f_l = 0`$ ($`k \neq l`$) reduces to simultaneous orthogonality of the four columns of $`P \in \operatorname{GL}_4(K)`$ for the two non-degenerate 2-dimensional bilinear forms $`x_0 y_0 - x_1 y_1`$ and $`x_2 y_2 - x_3 y_3`$. By `orthog_2x4_no_iso` and `orthog_2x4_at_most_two`, no column can be non-zero isotropic in either block, and at most $`2`$ columns are non-zero in each block; hence $`P`$ and $`Q = P^{-1}`$ are block-diagonal (up to column permutation), with all row sums and row differences $`Q_{i,0} \pm Q_{i,1} \neq 0`$ (on block 1) and $`Q_{i,2} \pm Q_{i,3} \neq 0`$ (on block 2). Thus every entry of $`\Omega' = Q \Omega (P \odot P)`$ is non-zero. For $`A_3`$, invertibility of $`\Omega_{A_3}`$ forces every natural basis to be monomial.

**Algebraic Separations on $`(A_1, A_2, A_3)`$:**
- **Perfection (regularity = $`A^2 = A`$):** $`A_1, A_2`$ are non-perfect; $`A_3`$ is perfect.
- **Semiprimeness & Primeness:** In $`A_1`$, the ideal $`I = A_1^2 = \{v : v_0 = v_1 \land v_2 = v_3\} \neq 0`$ satisfies $`I^2 = 0`$, so $`A_1`$ is neither semiprime nor prime. In $`A_2`$, every non-zero ideal contains both $`u_2`$ and $`w_2`$, and $`u_2 w_2 = 2(u_2 + w_2) \neq 0`$, so $`A_2`$ is prime (and hence semiprime).
- **Prime/Baer radical:** $`u_1 \in \operatorname{Rad}_{\mathrm{prime}}(A_1) \neq 0`$, whereas $`\{0\}`$ is a prime ideal of $`A_2`$, so $`\operatorname{Rad}_{\mathrm{prime}}(A_2) = 0`$.
- **Solvable & Nilpotent radicals:** $`(A_1^2)^2 = 0`$ so $`A_1`$ is solvable of index $`2`$ (and has non-zero square-zero ideal $`A_1^2`$). In $`A_2`$, every non-zero ideal contains the non-zero idempotent $`v = (2^{-1}, 0, 2^{-1}, 0)`$ (since $`v^2 = v`$), so $`A_2`$ has no non-zero solvable or nilpotent ideal.

### Part III: Reductive Radical $`\mathfrak{M}(A)`$ Strictly Among Non-Perfect Algebras via $`(B_1, B_2)`$ ($`\operatorname{char}(K) \neq 2, 3`$)

Define two 5-dimensional **non-perfect** evolution $`K`$-algebras:
- **$`B_1 = A_3 \oplus K e_5`$** ($`e_5^2 = 0`$).
- **$`B_2 = C_2 \oplus K e_5`$** ($`e_5^2 = 0`$), where $`C_2`$ has columns $`e_0^2 = (1,1,1,1)`$, $`e_1^2 = (1,-1,1,1)`$, $`e_2^2 = 2 e_0^2 + e_1^2 = (3,1,3,3)`$, and $`e_3^2 = (1,1,-1,1)`$.

**Theorem (`sameGraphFamily_B1_B2`, `reductiveRadical_trivial_B1`, `reductiveRadical_nontrivial_B2`):**
For every field $`K`$ with $`\operatorname{char}(K) \neq 2, 3`$:
1. Both $`B_1`$ and $`B_2`$ are non-perfect.
2. In both $`B_1`$ and $`B_2`$, the top $`4`$ rows of any natural basis matrix $`P \in \operatorname{GL}_5(K)`$ are monomial (for $`B_2`$, proved via a 3-column ratio contradiction over any field of characteristic $`\neq 2`$). Using five explicit integer shift bases $`f_j = e_j + \mu_j e_5`$ ($`j < 4`$), $`f_5 = e_5`$, both algebras realize the exact same $`5`$-element graph family:
   $$\mathcal{G}(B_1) = \mathcal{G}(B_2) = \{ [\text{K4PlusSinkEdges}(k)] : k \in \{0, 1, 2, 3, 4\} \}.$$
3. $`\mathfrak{M}(B_1) = 0`$ (witnessed by the two maximal ideals $`M_1 = \{x : x_4 = 0\}`$ and $`M_2 = \{x : x_0 = x_1 = x_2 = x_3 = 0\}`$ with $`M_1 \cap M_2 = \{0\}`$).
4. $`\mathfrak{M}(B_2) \neq 0`$ (specifically $`e_0^2 = (1, 1, 1, 1, 0) \in \mathfrak{M}(B_2)`$, because every maximal ideal of $`B_2`$ contains $`C_2^2`$).

## 3. Lean 4 Formalization Summary

- **File:** `Question17RadicalsDetectability.lean` (3,713 lines, standalone `Init`-only Lean 4 `v4.36.0`, zero external imports).
- **Master Theorem:** `EvoQ17.question17_complete_resolution`.
- **Axioms verified by `#print axioms`:** `[propext, Classical.choice, Quot.sound]` (standard axioms only; zero custom axioms, zero incomplete proofs).
- **Independent Python verification (`verify_all.py`):** Confirms all algebraic identities over $`\mathbb{Q}`$, exhaustively enumerates all natural bases of $`(A_1, A_2, A_3)`$ over $`\mathbb{F}_3, \mathbb{F}_5, \mathbb{F}_7`$ and of $`C_2`$ over $`\mathbb{F}_5`$, checks all $`5`$ explicit shift bases for $`B_1`$ and $`B_2`$, runs static hygiene audit, and compiles `Question17RadicalsDetectability.lean`.

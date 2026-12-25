# Technical Report: Non-Noetherianity of the Grothendieck Ring of Non-Degenerate Evolution Algebras

## 1. Problem Identification & Scope

- **Source:** I. Kaygorodov, C. Martﾃｭn Gonzﾃ｡lez, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026).
- **Problem:** **Question 6** (`\label{q:groth}`, *The Grothendieck ring*).
- **Verbatim Statement:**
  > "Find generators and relations, the Krull dimension and the nilradical of the Grothendieck ring of non-degenerate evolution $k$-algebras, **decide whether it is Noetherian**, and describe all its zero-divisors and its dependence on $k$."
- **Verdict:** **`SOLVED_PART`** 窶・Complete, unconditional resolution of the explicit yes/no subquestion *"decide whether it is Noetherian"*. The answer is **NO** over **every** field $K$ (arbitrary characteristic, finite or infinite). The remaining descriptive subquestions of Question 6 (full presentation by generators and relations, Krull dimension, nilradical, complete zero-divisor classification, and field dependence) remain open.

## 2. Novelty Audit

A systematic literature search through December 2026 across `arXiv.org` and `Zenodo.org` was conducted prior to formalization:

- Searched `site:arxiv.org` and `site:zenodo.org` for `"Grothendieck ring" "evolution" "Noetherian"`, `"Question 6" "Noetherian" "evolution"`, `"2607.15154"`, and `"2610.22248"`.
- The Grothendieck ring of finite-dimensional non-degenerate evolution algebras was introduced by Alshatnawi, Costoya, and Viruel (`arXiv:2607.15154`, July 2026), who established basic invariants (such as the balance invariant) and motivated Question 6 in the October 2026 survey `arXiv:2610.22248`.
- No prior proof or disproof of Noetherianity of $`K_0(\mathsf{Evo}^{\mathrm{nd}}_K)`$ was found on `arXiv`, `Zenodo`, or in the exclusion list.

## 3. Mathematical Proof

Let $K$ be an arbitrary field. A finite-dimensional non-degenerate evolution $K$-algebra $E$ has a natural basis $`\{e_i\}_{i \in V}`$ such that $`e_i e_j = 0`$ for $i \neq j$ and $`e_i^2 = \sum_{j \in V} \omega_{ij} e_j \neq 0`$ for every $i \in V$. Its associated digraph $\Gamma(E)$ has vertex set $V$ and directed edges $i \to j$ whenever $`\omega_{ij} \neq 0`$.

### Step 1: Direct Summand Partition and Krull窶鉄chmidt Multiplicity

Because $E$ is non-degenerate, $\mathrm{Ann}(E) = 0$. Given any algebra isomorphism $A \oplus B \simeq E$, decomposing each natural basis vector $`e_k = p_k + q_k`$ into its $A$- and $B$-components yields:

- $`p_k p_l = 0`$ and $`q_k q_l = 0`$ for all $k \neq l$;
- $`p_k \neq 0 \implies p_k^2 \neq 0`$ (since $`p_k \in \mathrm{Ann}(A) = 0`$ otherwise), and similarly for $`q_k`$.

Hence the nonzero vectors among $`\{p_k\}`$ are linearly independent in $A$, and the nonzero vectors among $`\{q_k\}`$ are linearly independent in $B$. Since every $`e_k \neq 0`$, the sum of the counts of nonzero $`p_k`$ and nonzero $`q_k`$ is at least $\dim E = \dim A + \dim B$. By Steinitz exchange (`linIndep_le_dim`), equality holds and no $k$ can have both $`p_k \neq 0`$ and $`q_k \neq 0`$. Thus $V$ partitions into two adjacency-closed subsets $P$ and $`V \setminus P`$ with $`A \simeq E|_P`$ and $`B \simeq E|_{V \setminus P}`$ (`direct_summand_partition`).

By strong induction on $\dim A$, splitting off connected components gives isomorphism-invariance and direct-sum additivity of the multiplicity function `countComp` for any isomorphism-invariant property of connected non-degenerate evolution algebras (`countComp_directSum`, `countComp_congr`).

### Step 2: The Obstruction Family $`P_d`$ ($d \ge 3$)

For every integer $d \ge 3$, define $`P_d`$ on $`V = \{0, 1, \dots, d-1\}`$ by

$$
u_0^2 = u_0 + u_1, \qquad u_k^2 = u_{k+1} \;\; (1 \le k < d - 1), \qquad u_{d-1}^2 = u_0.
$$

Then $`P_d`$ is connected and non-degenerate. Moreover, if $`u, v \in P_d`$ satisfy $uv = 0$, then inspecting coordinates $1, 2, \dots, d-1$ immediately gives $`u_j v_j = 0`$ for all $0 \le j < d-1$, and then inspecting coordinate $0$ (using $`u_0 v_0 = 0`$) gives $`u_{d-1} v_{d-1} = 0`$. Consequently, any algebra isomorphism $`\varphi : A \xrightarrow{\sim} P_d`$ maps each natural basis vector of $A$ to a nonzero scalar multiple of a unique natural basis vector of $`P_d`$, inducing a digraph isomorphism $`\Gamma(A) \simeq \Gamma(P_d)`$ (`algIso_algP_graph_iso`).

### Step 3: Four-Case Digraph Obstruction in Tensor Products

Suppose $A$ and $B$ are connected with $\dim A \ge 2$ and $\dim B \ge 2$, and suppose some connected component $C$ of $A \otimes B$ is isomorphic to $`P_d`$ ($d \ge 3$). Let $`k_0 = (i_0, j_0)`$ be the vertex of $C$ corresponding to $`0 \in V(P_d)`$.

- Since $0$ has a self-loop in $`P_d`$, both $`i_0`$ in $A$ and $`j_0`$ in $B$ carry self-loops.
- Since $A, B$ are connected of dimension $\ge 2$, there exist adjacent vertices $`i_1 \neq i_0`$ in $A$ and $`j_1 \neq j_0`$ in $B$.

Checking the four possible orientations of the edges between $`\{i_0, i_1\}`$ and $`\{j_0, j_1\}`$:

1. **$`i_0 \to i_1`$ and $`j_0 \to j_1`$:** Both $`(i_1, j_0)`$ and $`(i_0, j_1)`$ are distinct non-self out-neighbors of $`k_0`$ in $C$, contradicting that $0$ has only one non-self out-neighbor ($1$) in $`P_d`$.
2. **$`i_1 \to i_0`$ and $`j_1 \to j_0`$:** Both $`(i_1, j_0)`$ and $`(i_0, j_1)`$ are distinct non-self in-neighbors of $`k_0`$ in $C$, contradicting that $0$ has only one non-self in-neighbor ($d - 1$) in $`P_d`$.
3. **$`i_0 \to i_1`$ and $`j_1 \to j_0`$:** The vertex $`(i_1, j_0)`$ must map to $1$ and $`(i_0, j_1)`$ must map to $d - 1$, yet $`(i_0, j_1) \to (i_1, j_0)`$ is an edge in $A \otimes B$, contradicting that $`P_d`$ ($d \ge 3$) has no edge $d - 1 \to 1$.
4. **$`i_1 \to i_0`$ and $`j_0 \to j_1`$:** Symmetrically, $`(i_1, j_0)`$ maps to $d - 1$ and $`(i_0, j_1)`$ maps to $1$, with edge $`(i_1, j_0) \to (i_0, j_1)`$, again impossible for $d \ge 3$.

Similarly, if $A$ is connected with $\dim A \ge 2$, no connected component of $A \otimes B$ has dimension $1$ (`tensorProd_no_dim_one_left`).

### Step 4: Point Derivations on $`K_0(\mathsf{Evo}^{\mathrm{nd}}_K)`$ and Non-Noetherianity

Let $`\operatorname{mult}_1(A)`$ count connected components of $A$ of dimension $1$ (all isomorphic to the unit algebra $`I_1`$), and let $`\operatorname{mult}_{P_d}(A)`$ count connected components of $A$ isomorphic to $`P_d`$. By Step 3 and distributivity of $\otimes$ over $\oplus$:

$$
\operatorname{mult}_1(A \otimes B) = \operatorname{mult}_1(A)\,\operatorname{mult}_1(B),
$$

$$
\operatorname{mult}_{P_d}(A \otimes B) = \operatorname{mult}_1(A)\,\operatorname{mult}_{P_d}(B) + \operatorname{mult}_{P_d}(A)\,\operatorname{mult}_1(B).
$$

Passing to the Grothendieck ring $`K_0(K)`$ yields a ring homomorphism $`\varepsilon : K_0(K) \to \mathbb{Z}`$ and, for every $d \ge 3$, an additive point derivation $`\varphi_d : K_0(K) \to \mathbb{Z}`$ at $\varepsilon$:

$$
\varphi_d(xy) = \varepsilon(x)\,\varphi_d(y) + \varphi_d(x)\,\varepsilon(y).
$$

Since $`\varepsilon([P_m]) = 0`$ and $`\varphi_d([P_m]) = \delta_{d,m}`$:

- **Failure of ACC (`grothendieck_ring_not_acc`):** For $`I_k = ([P_3], \dots, [P_{k+2}])`$, the derivation $`\varphi_{k+3}`$ vanishes identically on $`I_k`$ while $`\varphi_{k+3}([P_{k+3}]) = 1`$, so $`I_k \subsetneq I_{k+1}`$ for every $k \ge 0$.
- **Failure of finite generation of $`\ker(\varepsilon)`$ (`kerEps_not_finitely_generated`):** Every $`x = [A] - [B] \in K_0(K)`$ satisfies $`\varphi_d(x) = 0`$ for all $d > \dim A + \dim B$. Hence for any finite list $`g_1, \dots, g_n \in \ker(\varepsilon)`$, there exists $B \ge 3$ such that $`\varphi_B(g_i) = 0`$ for all $i$. Every $`K_0(K)`$-linear combination $`\sum r_i g_i`$ then has $`\varphi_B(\sum r_i g_i) = 0`$, whereas $`[P_B] \in \ker(\varepsilon)`$ has $`\varphi_B([P_B]) = 1`$.
- **Non-Noetherianity (`grothendieck_ring_not_noetherian`):** Immediate from `kerEps_not_finitely_generated`.

## 4. Lean 4 Formalization & Verification Summary

- **Toolchain:** `leanprover/lean4:v4.36.0` (`Init`-only, zero external imports).
- **File:** `GrothendieckRingNotNoetherian.lean` (4,869 lines).
- **Compilation:** Exit code `0`, **0 errors, 0 warnings**.
- **Axioms verified via `#print axioms`:**
  - `GrothendieckNotNoetherian.grothendieck_ring_not_noetherian` 窶・`[propext, Classical.choice, Quot.sound]`
  - `GrothendieckNotNoetherian.grothendieck_ring_not_acc` 窶・`[propext, Classical.choice, Quot.sound]`
  - `GrothendieckNotNoetherian.kerEps_not_finitely_generated` 窶・`[propext, Classical.choice, Quot.sound]`
- **Independent Verification (`verify_all.py`):**
  - Live Lean 4 compilation + axiom check + source/GFM hygiene check.
  - Exhaustive combinatorial verification across 169 tensor products of connected non-degenerate digraphs of dimension $\ge 2$, derivation identities on mixed direct sums, and coordinate orthogonality of $`P_3, P_4`$ over $`\mathbb{F}_2`$ and $`\mathbb{F}_3`$.

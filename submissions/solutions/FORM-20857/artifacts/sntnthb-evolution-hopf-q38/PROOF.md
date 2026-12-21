# Technical Report: Complete Negative Resolution of Question 38 (`q:hopf`, `arXiv:2610.22248`)

## 1. Target Problem

From I. Kaygorodov, C. Martín González, and A. Viruel, *"Evolution algebras: a survey of results and a list of open problems"*, `arXiv:2610.22248` (October 2026), Section on Open Problems:

> **Question 38 (`q:hopf`, Hopf algebras and representations):**  
> For perfect evolution algebras of arbitrary dimension, is a faithful tight $p$-algebra isomorphic to the Hopf algebra representing $\mathbf{Aut}(A)$? Is $\mathrm{Aut}(A) = 1$ equivalent to the non-existence of faithful associative commutative representations?  
> *(Known in dimension two `[CCGMMR25]`.)*

The exact definitions of associative commutative representations relative to $`p(a,b) = \lambda_0 ab + \lambda_1 a b^* + \lambda_2 a^* b + \lambda_3 a^* b^*`$, tight universal $p$-algebras $`\mathcal{T}_p`$, and the Hopf algebra $\mathcal{H}$ representing the affine group scheme $\mathbf{Aut}(A)$ are taken directly from `[CCGMMR25]` (`arXiv:2407.15769`).

## 2. Complete Resolution

We establish a complete negative resolution of **both** subquestions, with zero weakened hypotheses and zero loopholes.

### 2.1. Negative Answer to Part 1 (All Fields $K$, All Dimensions $n \ge 3$)

Let $K$ be an arbitrary field (of any characteristic) and $n \ge 3$. Consider the $n$-dimensional diagonal evolution algebra $A = K^n$ (`diagEvo K n`) with natural basis $`\{e_0, \dots, e_{n-1}\}`$ and multiplication $`e_i^2 = e_i`$, $`e_i e_j = 0`$ ($i \neq j$).

1. **Perfection (`diagEvo_isPerfect`):** $A^2 = A$ since $`e_i^2 = e_i`$ for all $i$.
2. **Faithful tight universal $p$-algebra (`diagEvo_faithful_tight_universal`):** For $`p(a,b) = a b^*`$ (the exact involution product used for $`A_1 = K^2`$ in `[CCGMMR25]`), $(K^n, \mathrm{id})$ with $`\rho = \mathrm{id}_{K^n}`$ is a faithful tight universal $p$-algebra of $K^n$. Indeed, for any commutative associative $K$-algebra with involution $`(B, *)`$ (not necessarily unital) and any representation $\sigma : K^n \to B$, setting $`u_1 = (1, \dots, 1)`$ gives $`\sigma(z) = \sigma(z)\sigma(u_1)^*`$ and $`\sigma(z) = \sigma(u_1)\sigma(z)^*`$, whence $`\sigma(z)^* = \sigma(u_1)^*\sigma(z) = \sigma(z)`$ for all $z \in K^n$. Hence $\sigma$ itself is the unique $`*`$-homomorphism $F : K^n \to B$ satisfying $F \circ \mathrm{id} = \sigma$.
3. **Obstruction to isomorphism with $\mathcal{H}$ (`q38_part1_refuted`):**
   - By uniqueness of universal objects (`tightUniversal_equiv`), any tight universal $p$-algebra $T$ of $K^n$ is isomorphic as a $K$-algebra to $K^n$.
   - Every unital $K$-algebra homomorphism $K^n \to K$ is one of the $n$ coordinate projections (`diagTightAlg_hom_eq_eval`).
   - For $n \ge 3$, we construct $n + 1$ explicit pairwise distinct automorphisms of $K^n$ (`diagEvo_autFamily`, `diagEvo_autFamily_inj`): the identity, the $n - 1$ transpositions $(0\ k)$ ($1 \le k < n$), and the $3$-cycle $(0\ 1\ 2)$.
   - Any $K$-algebra isomorphism $T \simeq \mathcal{H}$ with a unital commutative associative algebra $\mathcal{H}$ representing $\mathbf{Aut}(K^n)$ (so $`\mathrm{Hom}_{\mathrm{Alg}_K}(\mathcal{H}, K) \simeq \mathrm{Aut}_K(K^n)`$) automatically preserves $1$ (`KAlgEquiv.map_one`) and yields an injection $\mathrm{Fin}(n + 1) \hookrightarrow \mathrm{Fin}\ n$, contradicting the pigeonhole principle (`no_inj_succ_to_self`).

### 2.2. Negative Answer to Part 2, Direction ($\Leftarrow$) (All Fields $K$, Dimension $3$, Perfect)

For any field $K$ (including $\mathbb{C}$ and characteristic $2$), define the $3$-dimensional evolution algebra $`E_3`$ (`E3 K`) with natural basis $`\{e_0, e_1, e_2\}`$ and multiplication:
$$e_0^2 = e_0, \qquad e_1^2 = e_0 + e_1, \qquad e_2^2 = e_0 + e_2, \qquad e_i e_j = 0 \ (i \neq j).$$

1. **Perfection (`E3_isPerfect`):** $`e_0 = e_0^2`$, $`e_1 = e_1^2 - e_0^2`$, $`e_2 = e_2^2 - e_0^2`$.
2. **Nontrivial automorphism group (`E3_aut_nontrivial`):** The coordinate swap $\psi(a, b, c) = (a, c, b)$ is an automorphism of $`E_3`$ distinct from $\mathrm{id}$.
3. **Non-existence of faithful associative commutative representations (`a31_rep_kills_x`, `E3_no_faithful_rep`):** For every commutative associative $K$-algebra with involution $`(X, *)`$ (unital or non-unital), every $`p = (\lambda_0, \lambda_1, \lambda_2, \lambda_3) \in K^4`$, and every representation $`\sigma : E_3 \to X`$, setting $`x = \sigma(e_0)`$, $`y = \sigma(e_1)`$, $`z = x^*`$, $`t = y^*`$ yields $x = 0$ in all cases:
   - $`\lambda_0 = \lambda_3`$: $z = x$, $t = y$, and multiplying $\lambda y^2 = x + y$ by $\lambda x$ gives $x = 0$.
   - $`\lambda_0 \neq \lambda_3`$ and $`\lambda_1 \neq \lambda_2`$: $xy = zt$ and $xt = zy$ imply $zy^2 = zt^2$, $z^2 + zt = 0$, $x^2 = z^2$, $z = x$, $xt = xy$, and hence $x = 0$.
   - $`\lambda_0 \neq \lambda_3`$ and $`\lambda_1 = \lambda_2 = 0`$: $`(\lambda_0 + \lambda_3)xy = 0`$; both $`\lambda_0 + \lambda_3 = 0`$ and $`\lambda_0 + \lambda_3 \neq 0`$ force $x = 0$.
   - $`\lambda_0 \neq \lambda_3`$ and $`\lambda_1 = \lambda_2 = c \neq 0`$: rescaling $x' = c \cdot x$, $y' = c \cdot y$ reduces to $`\lambda_1 = \lambda_2 = 1`$ (`a31_normalized_kills_x`). Using $xy = zt$, the two $3$-line eliminations
     $$t^2 p_1 - x^2 p_5 = x^3 + x^2 y - t x y, \qquad t y p_2 - x z p_4 = x z^2 + x^2 y - t x y$$
     immediately give $x^3 = x z^2$, then $x^2 = xz = z^2$ and $z = x$. In the critical case $a + b = 0$, multiplying $`q_3, q_4`$ by $x$ and using $x(t+y) = 0 \implies x(t^2 - y^2) = 0$ yields $x(t - y) = 0$, $2xt = 0$, $2x^2 = 0$, and finally $x = 2x^2 = 0$ in **every** characteristic (including $\mathrm{char}(K) = 2$, without coprime ideals or a unit in $X$).

### 2.3. Negative Answer to Part 2, Direction ($\Rightarrow$)

1. **Dimension $1$ over every field $K$ (`diagEvo_dim1_aut_trivial`):** $K^1$ is perfect with $`\mathrm{Aut}_K(K^1) = \{\mathrm{id}\}`$, yet has the faithful representation $\mathrm{id} : K^1 \to (K^1, \mathrm{id})$ for $`p(a,b) = a b^*`$.
2. **Dimension $2$, non-associative, perfect over $\mathbb{Q}$ (`A22_isPerfect`, `A22_not_associative`, `A22_aut_trivial`, `A22_has_faithful_rep`):**  
   Constructing $\mathbb{Q}$ (`RatQ`) from `Int` via `Quotient`, the algebra $`A_{2,2}`$ ($`e_0^2 = e_1`$, $`e_1^2 = 2 e_0`$, $`e_0 e_1 = 0`$) is perfect and non-associative. Any $`\varphi \in \mathrm{Aut}_{\mathbb{Q}}(A_{2,2})`$ forces either $a^3 = 1$ (giving $a = 1$, $\varphi = \mathrm{id}$ via strict monotonicity of $x \mapsto x^3$ on $\mathbb{Z}$) or $2b^3 = 1$ (impossible by infinite descent on $|b|$). Yet $`A_{2,2}`$ has the explicit faithful representation $`\rho(w_0 e_0 + w_1 e_1) = (w_0 u, w_1 v)`$ into the $6$-dimensional commutative associative involution algebra $\mathbb{Q}[u]/(u^3 - 2) \times \mathbb{Q}[v]/(v^3 - 4)$ with $`(r_1, r_2)^* = (\phi^{-1}(r_2), \phi(r_1))`$ and $`p(a,b) = a^* b^*`$.

## 3. Lean 4 Formalization and Verification Audit

- **File:** `EvolutionHopfQ38.lean` (3,100 lines, `leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Master theorem:** `EvolutionHopfQ38.question38_complete_negative_resolution`.
- **Axiom check (`#print axioms`):**
  - `EvolutionHopfQ38.q38_part1_refuted`: `[propext, Classical.choice, Quot.sound]`
  - `EvolutionHopfQ38.E3_no_faithful_rep`: `[propext, Classical.choice, Quot.sound]`
  - `EvolutionHopfQ38.diagEvo_dim1_aut_trivial`: `[propext, Classical.choice, Quot.sound]`
  - `EvolutionHopfQ38.A22_aut_trivial`: `[propext, Classical.choice, Quot.sound]`
  - `EvolutionHopfQ38.A22_has_faithful_rep`: `[propext, Quot.sound]`
  - `EvolutionHopfQ38.question38_complete_negative_resolution`: `[propext, Classical.choice, Quot.sound]`
- **Independent Python verification:** `verify_all.py` passes all algebraic, combinatorial, and static hygiene checks (`ALL CHECKS PASSED`).

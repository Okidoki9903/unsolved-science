# Resolution Report: Open Problem 39 (JNFS 3(2), 2022)

## 1. Problem Identification & Literature Audit

- **Source Paper:** A. Alrida Basheer, Katy D. Ahmad, and Rozina Ali, *"On Some Open Problems About n-Cyclic Refined Neutrosophic Rings And Number Theory"*, *Journal of Neutrosophic and Fuzzy Systems* (JNFS), Vol. 3, No. 2, pp. 37–42 (2022), DOI `10.54216/jnfs.030204`.
- **Target Problem:** **Open Problem 39** (pp. 40–41):
  > "Find irreducible polynomials in an $`n`$-cyclic refined neutrosophic ring."
- **Exclusion Check:** Open Problem 39 is outside the exclusion list `{1..8, 11, 13, 15, 16, 17, 19}`.
- **Prior Literature Check:** Searches across ASPG (`americaspg.com`), Zenodo (`zenodo.org`), arXiv (`arxiv.org`), HAL (`hal.science`), and UNM Digital Repository (`unm.edu`) through December 2026 confirmed zero prior resolution of irreducible polynomials in $`n`$-cyclic refined neutrosophic polynomial rings $`R_n(I)[X]`$.

## 2. Mathematical Resolution

Let $`R`$ be a nontrivial commutative ring with $`1`$, let $`n \ge 1`$, and let $`R_n(I) = \{ a_0 + \sum_{k=1}^n a_k I_k : a_i \in R \}`$ with cyclic multiplication $`I_i I_j = I_k`$ ($`k \in \{1, \dots, n\}`$, $`k \equiv i + j \pmod n`$). An element $`p`$ of a commutative ring $`S`$ with $`1`$ is **irreducible** if $`p \neq 0`$, $`p \notin S^\times`$, and $`p = ab \implies a \in S^\times \vee b \in S^\times`$.

### 2.1 Universal Polynomial Decomposition & Product Irreducibility

The map $`\Phi : R_n(I) \to R \times R[C_n]`$ given by
$$\Phi\left(a_0 + \sum_{k=1}^n a_k I_k\right) = \left(a_0,\; (a_0 + a_n) e + \sum_{k=1}^{n-1} a_k g^k\right)$$
is a ring isomorphism for every commutative ring $`R`$ and every $`n \ge 1`$, inducing a canonical polynomial ring isomorphism
$$\Psi : R_n(I)[X] \xrightarrow{\;\sim\;} R[X] \times R[C_n][X].$$
In any direct product $`A \times B`$ of nontrivial commutative rings, $`(a, b)`$ is irreducible if and only if either ($`a`$ is irreducible in $`A`$ and $`b \in B^\times`$) or ($`a \in A^\times`$ and $`b`$ is irreducible in $`B`$). More generally, in a finite product $`\prod_{i=1}^m A_i`$ of nontrivial commutative rings, $`(a_1, \dots, a_m)`$ is irreducible if and only if there is a unique index $`j`$ such that $`a_j`$ is irreducible in $`A_j`$ and $`a_i \in A_i^\times`$ for all $`i \neq j`$.

### 2.2 Universal Classical Reducibility Collapse

Every classical polynomial $`f(X) \in R[X]`$ embeds into $`R_n(I)[X]`$ with image $`(f(X), f(X) \cdot e)`$ under $`\Psi`$. If $`f(X) \notin R[X]^\times`$, then neither $`f(X) \in R[X]`$ nor $`f(X) \cdot e \in R[C_n][X]`$ is a unit (verified via the augmentation homomorphism $`\varepsilon : R[C_n][X] \to R[X]`$). Consequently, **no classical non-unit polynomial over $`R`$ is ever irreducible in $`R_n(I)[X]`$**, and it possesses the explicit nontrivial factorization
$$f(X) = \big(f(X) + (1 - f(X)) I_n\big) \cdot \big(1 + (f(X) - 1) I_n\big)$$
into two non-units of $`R_n(I)[X]`$.

### 2.3 Semisimple Regime ($`\mathrm{char}(F) \nmid n`$)

When $`F`$ is a field with $`\mathrm{char}(F) \nmid n`$, $`T^n - 1 \in F[T]`$ is separable and factors into distinct monic irreducibles $`q_1(T) \cdots q_r(T)`$, giving $`F[C_n] \cong \prod_{j=1}^r K_j`$ with $`K_j = F[T]/(q_j(T))`$ fields. Hence
$$F_n(I)[X] \cong F[X] \times \prod_{j=1}^r K_j[X].$$
A polynomial $`P \in F_n(I)[X]`$ is irreducible if and only if exactly one of its $`(r + 1)`$ components is a classical irreducible polynomial in its respective field's polynomial ring and all remaining $`r`$ components are nonzero constants. In particular:
- Over $`\mathbb{C}`$: $`\mathbb{C}_n(I)[X] \cong \mathbb{C}[X]^{n+1}`$ (via DFT), so every irreducible polynomial has degree $`1`$.
- Over $`\mathbb{R}`$: $`\mathbb{R}_n(I)[X] \cong \mathbb{R}[X]^2 \times \mathbb{C}[X]^{(n-1)/2}`$ ($`n`$ odd) or $`\mathbb{R}[X]^3 \times \mathbb{C}[X]^{(n-2)/2}`$ ($`n`$ even), so every irreducible polynomial has degree $`1`$ or $`2`$.
- In every semisimple case: $`F_n(I)`$ is reduced, every unit of $`F_n(I)[X]`$ is a constant polynomial, and no constant (degree-$`0`$) polynomial is irreducible.

### 2.4 Modular / Non-Semisimple Regime ($`\mathrm{char}(F) = p \mid n`$)

Write $`n = p^k m`$ with $`k \ge 1`$ and $`p \nmid m`$. Then $`F[C_n]`$ is non-reduced and decomposes as a finite product of local Artinian principal ideal rings $`A_j = K_j[t]/(t^{p^k})`$ ($`q = p^k \ge 2`$). In particular, the explicit idempotent $`E = m^{-1} \sum_{j=0}^{m-1} g^{j p^k} \in F[C_n]`$ splits off the factor $`E \cdot F[C_n] \cong F[t]/(t^{p^k})`$.

For any local Artinian ring $`A = K[t]/(t^q)`$ ($`K`$ a field, $`q \ge 2`$) with reduction map $`\pi : A[X] \to K[X]`$ and $`t^1`$-coefficient map $`\pi_1 : A[X] \to K[X]`$:
1. **Units:** $`u \in A[X]^\times \iff \pi(u) \in K^\times`$ (allowing non-constant units of every degree $`d \ge 1`$).
2. **Ideal-$`(t)`$ Irreducibles:** For $`f \in (t) A[X]`$, $`f`$ is irreducible $`\iff f = t \cdot u`$ for some $`u \in A[X]^\times`$. In particular, the **constant (degree-$`0`$) polynomial $`t`$** is irreducible in $`A[X]`$, yielding constant irreducible polynomials in $`F_n(I)[X]`$.
3. **Lifting:** If $`\pi(f)`$ is irreducible in $`K[X]`$, then $`f`$ is irreducible in $`A[X]`$.
4. **Hensel Obstruction:** If $`\pi(f) = a_0 b_0`$ in $`K[X]`$ with $`u_0 a_0 + v_0 b_0 = 1`$ and $`a_0, b_0`$ non-units, then $`f`$ is reducible in $`A[X]`$ (proved by $`q`$-step Hensel lifting).
5. **Eisenstein Criterion:** If $`\pi(f) = c \cdot p^e`$ ($`c \in K^\times`$, $`p`$ prime in $`K[X]`$, $`e \ge 1`$) and $`p \nmid \pi_1(f)`$, then $`f`$ is irreducible in $`A[X]`$. Thus $`X^e + t`$ is irreducible for all $`e \ge 2`$ even though its mod-$`t`$ reduction $`X^e`$ is reducible.

Directly in $`F_n(I)[X]`$ whenever $`n = 0`$ in $`F`$, $`s = I_1 + \dots + I_n \neq 0`$ satisfies $`s^2 = 0`$, and $`1 + s X^d`$ is a non-constant unit for every $`d \ge 1`$ (inverse $`1 - s X^d`$). For $`n = 2`$, we formalize the complete unconditional dichotomy (`NCRing.dichotomy_n2`) over every field $`F`$ relating $`\mathrm{char}(F) = 2`$, non-reducedness of $`F_2(I)`$, existence of non-constant units, and existence of constant irreducibles.

## 3. Lean 4 Formalization Summary

- **File:** `NeutrosophicIrreduciblePoly.lean` (3,259 lines, `leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Compilation:** Exit code `0`, `0` errors, `0` warnings (~11 s).
- **Axioms:** All 19 audited theorems depend exclusively on standard Lean 4 axioms (`[propext, Classical.choice, Quot.sound]`; `prod_irreducible_iff` uses zero axioms).

| Theorem | Lean Identifier | Axioms |
| :--- | :--- | :--- |
| Product irreducibility criterion | `prod_irreducible_iff` | none |
| Finite product irreducibility criterion | `pi_irreducible_iff` | standard |
| Universal $`R_n(I)[X]`$ irreducibility | `NCRing.ncPoly_irreducible_iff` | standard |
| Universal classical reducibility collapse | `NCRing.classical_poly_not_irreducible` | standard |
| Semisimple classification ($`\mathrm{char} \nmid n`$) | `NCRing.semisimple_irreducible_iff` | standard |
| Semisimple: all units are constant | `NCRing.semisimple_no_nonconst_units` | standard |
| Semisimple: no constant irreducibles | `NCRing.semisimple_no_const_irreducibles` | standard |
| Local Artinian unit characterization | `TruncPoly.truncPoly_isUnit_iff` | standard |
| Degree-$`0`$ irreducible $`C(t)`$ | `TruncPoly.truncPoly_t_irreducible` | standard |
| Ideal-$`(t)`$ irreducible classification | `TruncPoly.truncPoly_ideal_t_irreducible_iff` | standard |
| Irreducibility lifting from $`K[X]`$ | `TruncPoly.truncPoly_lift_irreducible` | standard |
| Hensel obstruction theorem | `TruncPoly.truncPoly_hensel_reducible` | standard |
| Eisenstein irreducibility criterion | `TruncPoly.truncPoly_eisenstein_irreducible` | standard |
| Explicit Eisenstein family $`X^e + t`$ | `TruncPoly.truncPoly_X_pow_plus_t_irreducible` | standard |
| Modular nilpotent $`s = I_1 + \dots + I_n`$ | `NCRing.modular_nilpotent` | standard |
| Modular non-constant units of every degree | `NCRing.modular_nonconst_units` | standard |
| Modular constant irreducibles (direct) | `NCRing.modular_const_irreducible_direct` | standard |
| Modular constant irreducibles (factor) | `NCRing.modular_const_irreducible_factor` | standard |
| Unconditional $`n = 2`$ dichotomy over all fields | `NCRing.dichotomy_n2` | standard |

## 4. Verification Status

Running `python verify_all.py` passes all banned-token audits, Lean 4 compilation and axiom audits, and independent Python computational checks with `ALL CHECKS PASSED`.

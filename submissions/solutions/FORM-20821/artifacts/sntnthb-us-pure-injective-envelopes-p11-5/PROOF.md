# Technical Report: Resolution of Problem 11.5 (Part 1) of Pandey & Pandey (2026)

## 1. Target Problem & Novelty Audit

- **Source paper**: R. J. Pandey and A. K. Pandey, *Purity in Module Theory and Its Relatives: A Survey of Foundations, Recent Advances and Open Problems*, Scholars Journal of Physics, Mathematics and Statistics **13**(10) (2026), 331–349, DOI: [10.36347/sjpms.2026.v13i10.002](https://doi.org/10.36347/sjpms.2026.v13i10.002).
- **Target**: **Section 11, Problem 11.5 (A Spectrum for Uniform $S$-Purity)**, p. 344:
  > Develop a theory of $u$-$S$-pure-injective modules. Do $u$-$S$-pure-injective envelopes exist? Is there a topological space whose closed subsets correspond to the classes closed under products, direct limits and $u$-$S$-pure submodules?
- **Exclusions respected**: Problems 11.1, 11.2 (both parts), 11.9, and 11.10 were excluded.
- **Novelty audit**: Systematic literature searches across arXiv, Zenodo, and mathematical publishing indices through December 2026 confirmed zero prior proof or disproof of the existence of $u$-$S$-pure-injective envelopes (and zero prior theory establishing the product-closure obstruction for $u$-$S$-pure-injective modules).
- **Scope Summary**: The foundational theory of $u$-$S$-pure-injective modules and the explicit question "Do $u$-$S$-pure-injective envelopes exist?" are resolved in the negative (even preenvelopes fail to exist over $R = \mathbb{Z}[x]$ with $S = \{x^n : n \in \mathbb{N}\}$). The third question (topological space / Ziegler-spectrum correspondence for classes closed under products, direct limits, and $u$-$S$-pure submodules) remains open.

---

## 2. Mathematical Resolution

### 2.1 Definitions and Three-Way Equivalence

Let $R$ be a commutative associative ring with $1$, and let $S \subseteq R$ be a multiplicatively closed subset with $1 \in S$. A monomorphism $f : A \hookrightarrow B$ of $R$-modules is **Cohn-pure** if it satisfies the equational criterion (P3) (Pandey & Pandey, Section 2.1): every finite system of linear equations $`\sum_{j=1}^n r_{ij} x_j = f(a_i)`$ ($1 \le i \le m$, $`r_{ij} \in R`$, $`a_i \in A`$) solvable in $B^n$ is solvable in $A^n$.

For a fixed $s \in R$, call an $R$-module $E$ **$s$-pure-injective** if for every pure monomorphism $f : A \hookrightarrow B$ and every homomorphism $h : A \to E$, the scaled map $s \cdot h$ extends to a homomorphism $g : B \to E$ with $g \circ f = s \cdot h$. Call $E$ **$u$-$S$-pure-injective** if there exists $s \in S$ such that $E$ is $s$-pure-injective.

**Theorem 1 (`usPureInjective_iff_pext_and_factors`).** Let $u : E \hookrightarrow PE$ be any pure monomorphism into a pure-injective module $PE$ (e.g., the pure-injective hull of $E$). The following three conditions are equivalent:
1. $E$ is $u$-$S$-pure-injective (pure-extension form);
2. $\exists s \in S$ such that for every pure monomorphism $f : E \hookrightarrow B$, there exists $r : B \to E$ with $`r \circ f = s \cdot \mathrm{id}_E`$ (annihilation of $`\operatorname{Pext}_R^1(-, E)`$ by $s$);
3. $\exists s \in S$ such that $`s \cdot \mathrm{id}_E`$ factors through $u : E \hookrightarrow PE$ (the characterization proposed in the Approach to Problem 11.5).

### 2.2 Closure Properties and the Fixed-$s$ vs. Uniform-$S$ Dichotomy

**Theorem 2.**
- Every pure-injective module is $u$-$S$-pure-injective (witness $s = 1$, `isPureInjective_imp_usPureInjective`).
- Every $u$-$S$-torsion module ($s E = 0$ for some $s \in S$) is $u$-$S$-pure-injective (`isUSTorsion_imp_usPureInjective`).
- The class of $u$-$S$-pure-injective modules is closed under direct summands (`usPureInjective_of_directSummand`) and finite direct sums (`usPureInjective_directSum2`, witness $`s_1 s_2 \in S`$).
- For any **fixed** $s \in R$, the class of $s$-pure-injective modules is closed under arbitrary direct products (`fixedSPureInjective_directProd`).
- Consequently, if $S$ has a weakly absorbing element $`s_0 \in S`$ (meaning $`\forall s \in S, \exists r \in R, s_0 = r s`$), then the class of $u$-$S$-pure-injective modules is closed under arbitrary direct products (`usPureInjective_directProd_of_weaklyAbsorbing`).

### 2.3 General Preenvelope Obstruction

**Theorem 3 (`preenveloping_imp_closed_under_prod`).** Let $\mathcal{C}$ be any class of $R$-modules closed under direct summands. If $\mathcal{C}$ is preenveloping, then $\mathcal{C}$ is closed under arbitrary direct products.

*Proof.* Given a family $`(F_i)_{i \in I}`$ in $\mathcal{C}$, let $`\varphi : \prod_{i \in I} F_i \to U`$ be a $\mathcal{C}$-preenvelope. Each projection $`\pi_i : \prod_j F_j \to F_i`$ factors as $`\pi_i = g_i \circ \varphi`$ for some $`g_i : U \to F_i`$. The induced product morphism $`g = (g_i)_{i \in I} : U \to \prod_i F_i`$ satisfies $g \circ \varphi = \mathrm{id}$, so $`\prod_i F_i`$ is a direct summand of $U \in \mathcal{C}$ and hence belongs to $\mathcal{C}$. $\square$

### 2.4 Explicit Counterexample over $R = \mathbb{Z}[x]$, $S = \{x^n : n \in \mathbb{N}\}$

Let $R = \mathbb{Z}[x]$ (a commutative Noetherian UFD) and $S = \{x^n : n \in \mathbb{N}\}$ (a multiplicative subset consisting of non-zero-divisors). For each $n \in \mathbb{N}$, define the truncated module $`T_n = \mathbb{Z}[x]/(x^{n+1})`$ and the countable direct sum

$$E_n = T_n^{(\mathbb{N})} = \bigoplus_{j \in \mathbb{N}} \mathbb{Z}[x]/(x^{n+1}).$$

1. **Every $`E_n`$ is $u$-$S$-pure-injective (`E_isUSTorsion`, `E_isUSPureInjective`)**: Since $x^{n+1} \in S$ annihilates $`T_n`$, $`x^{n+1} E_n = 0`$, so $`E_n`$ is $u$-$S$-torsion and hence $u$-$S$-pure-injective.
2. **Purity of the canonical inclusion (`sumToProd_isPureMono`)**: For every $R$-module $M$, the canonical inclusion $\iota : M^{(\mathbb{N})} \hookrightarrow M^{\mathbb{N}}$ is Cohn-pure: given any finite system $`\sum_j r_{ij} x_j = \iota(a_i)`$ ($i < m$) in $M^{\mathbb{N}}$, all $`a_i`$ vanish above a common index $K \in \mathbb{N}$, and truncating each $`x_j`$ to $0$ for $k \ge K$ produces a solution in $M^{(\mathbb{N})}$.
3. **Obstruction at every $m \in \mathbb{N}$ (`not_fixedSPureInjective_E`)**: $`E_m`$ is **not** $x^m$-pure-injective. Indeed, suppose $`g : T_m^{\mathbb{N}} \to E_m`$ satisfies $`g \circ \iota = x^m \cdot \mathrm{id}_{E_m}`$. Consider the element $`w \in T_m^{\mathbb{N}}`$ defined by $`w_j = 2^j \cdot 1 \in \mathbb{Z}[x]/(x^{m+1})`$. Since $`g(w) \in E_m`$ has finite support, there exists $M \in \mathbb{N}$ such that $`(g(w))_j = 0`$ for all $j \ge M$. Decompose

   $$w = \iota(v) + 2^{M+1} u$$

   where $`v_j = w_j`$ for $j \le M$ ($0$ otherwise) and $`u_j = 0`$ for $j \le M$ ($`u_j = 2^{j-(M+1)} \cdot 1`$ for $j \ge M + 1$). Applying $g$ yields

   $$g(w) = x^m v + 2^{M+1} g(u).$$

   Evaluating at coordinate $j = M$ and extracting the coefficient of $x^m$ in $\mathbb{Z}[x]/(x^{m+1})$ gives

   $$0 = 2^M + 2^{M+1} c = 2^M (1 + 2c) \quad \text{in } \mathbb{Z}$$

   for $`c = (g(u))_M[x^m] \in \mathbb{Z}`$, contradicting $2^M > 0$ and $1 + 2c \neq 0$.
4. **Main Negative Theorems (`counterexample_prod_not_usPureInjective`, `not_preenveloping_usPureInjective`, `not_enveloping_usPureInjective`)**: Let $`P = \prod_{n \in \mathbb{N}} E_n`$. If $P$ were $u$-$S$-pure-injective with witness $x^m \in S$, then its direct summand $`E_m`$ would be $x^m$-pure-injective, contradicting Step 3. Hence $P$ is not $u$-$S$-pure-injective. By Theorem 3, the class of $u$-$S$-pure-injective $\mathbb{Z}[x]$-modules is neither preenveloping nor enveloping.
5. **Definition-Robustness (`not_enveloping_any_sandwiched_class`)**: For **any** summand-closed class $\mathcal{C}$ of $\mathbb{Z}[x]$-modules satisfying

   $$\{\text{$u$-$S$-torsion modules}\} \subseteq \mathcal{C} \subseteq \{\text{$u$-$S$-pure-injective modules}\},$$

   $\mathcal{C}$ is neither preenveloping nor enveloping. This covers both Pandey & Pandey's $\operatorname{Pext}^1$ definition and any stronger $u$-$S$-pure-extension definition simultaneously.

---

## 3. Lean 4 Formalization & Independent Verification

- **File**: `UspureInjectiveEnvelopes.lean` (1,165 lines)
- **Toolchain**: `leanprover/lean4:v4.36.0` (standalone `Init`-only, zero external imports, zero custom axioms, zero macros/elab/unsafe/opaque).
- **Verified theorem inventory**:
  - `USPureInjective.usPureInjective_iff_pext_and_factors`
  - `USPureInjective.isPureInjective_imp_usPureInjective`
  - `USPureInjective.isUSTorsion_imp_usPureInjective`
  - `USPureInjective.usPureInjective_of_directSummand`
  - `USPureInjective.usPureInjective_directSum2`
  - `USPureInjective.fixedSPureInjective_directProd`
  - `USPureInjective.usPureInjective_directProd_of_weaklyAbsorbing`
  - `USPureInjective.preenveloping_imp_closed_under_prod`
  - `USPureInjective.sumToProd_isPureMono`
  - `USPureInjective.not_fixedSPureInjective_E`
  - `USPureInjective.counterexample_prod_not_usPureInjective`
  - `USPureInjective.not_preenveloping_usPureInjective`
  - `USPureInjective.not_enveloping_usPureInjective`
  - `USPureInjective.not_enveloping_any_sandwiched_class`
- **Axioms**: Every theorem depends exclusively on the standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]` (or a subset thereof).
- **Python verification**: `verify_all.py` independently checks the $\mathbb{Z}[x]$ and $\mathbb{Z}[x]/(x^n)$ ring/module arithmetic, equational purity truncation, $2$-adic decomposition and parity obstruction, positive weakly absorbing case, and static hygiene across all deliverables.

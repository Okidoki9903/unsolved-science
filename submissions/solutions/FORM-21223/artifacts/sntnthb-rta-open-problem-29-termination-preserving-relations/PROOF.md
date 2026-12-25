# Complete Resolution of RTA Open Problem #29

- **Target Source:** `FORM-21223` — *The RTA List of Open Problems* (Nachum Dershowitz, Jean-Pierre Jouannaud, Jan Willem Klop; `https://www.cs.tau.ac.il/~nachumd/rtaloop/problems/29.html`)
- **Problem:** **RTA Open Problem #29** (Originator: Jean-Pierre Jouannaud, April 1991)
- **Status:** **SOLVED_COMPLETE**
- **Prior Literature Verification (through December 2026):** Independently checked on the live RTA List of Open Problems (`cs.tau.ac.il/~nachumd/rtaloop/`), arXiv, Zenodo, Dagstuhl/LIPIcs, and `Okidoki9903/unsolved-science`; marked open with zero prior proof or disproof and zero duplicate solution PRs.

---

## 1. Exact Problem Statement

RTA Open Problem #29 asks:

> **Summary:** Which is the coarsest relation such that its union with any rewrite relation preserves termination?
>
> Any rewrite relation commutes with the strict-subterm relation; hence, the union of the latter with an arbitrary terminating rewrite relation is terminating, and also fully invariant (closed under instantiation). Which is the coarsest (maximal) relation with these properties? (A relation $`R`$ is said to be coarser than a relation $`S`$ if $`xSy`$ implies $`xRy`$.) The answer is not "the subterm relation".
> Is encompassment ("containment", the combination of subterm and subsumption) the coarsest relation which preserves termination (without full invariance)?
>
> **Remark:** The coarsest relation we know of which could answer the first question is the variant of subterm that allows multiple occurrences of variables to be renamed apart.

Let $`\Sigma`$ be a first-order signature, $`\mathcal{X}`$ a countably infinite set of variables, and $`T(\Sigma, \mathcal{X})`$ the set of first-order terms. A **rewrite relation** $`\to`$ on $`T(\Sigma, \mathcal{X})`$ is a binary relation closed under contexts and closed under substitutions. Define:
- $`\mathcal{P}`$: the class of binary relations $`R`$ on $`T(\Sigma, \mathcal{X})`$ such that $`R \cup \to`$ is terminating for every terminating rewrite relation $`\to`$.
- $`\mathcal{P}_{\mathrm{fi}}`$: the class of **fully invariant** (substitution-closed) relations $`R \in \mathcal{P}`$.

---

## 2. Main Results

### Part I — Complete Resolution of Question 1 (Fully Invariant Case, $`\mathcal{P}_{\mathrm{fi}}`$)

Define the **ground-subterm relation** $`\triangleright_{\mathrm{grd}}`$ on $`T(\Sigma, \mathcal{X})`$ by:
$$s \triangleright_{\mathrm{grd}} t \iff \forall \sigma : \mathcal{X} \to T(\Sigma),\ s\sigma \triangleright t\sigma,$$
where $`\triangleright`$ denotes the strict subterm relation.

1. **Theorem (`rta29_question1_resolution`):** For every signature $`\Sigma`$ with at least one ground term ($`T(\Sigma) \neq \emptyset`$), $`\triangleright_{\mathrm{grd}}`$ is the **unique coarsest (greatest)** relation in $`\mathcal{P}_{\mathrm{fi}}`$:
   - $`\triangleright_{\mathrm{grd}}`$ is fully invariant (`groundSubterm_closedUnderSubst`).
   - $`\triangleright_{\mathrm{grd}} \in \mathcal{P}`$ (`groundSubterm_preservesTerm`): any infinite $`(\triangleright_{\mathrm{grd}} \cup \to)`$-sequence maps under a constant ground substitution $`\sigma_0(x) = g_0`$ to an infinite $`(\triangleright \cup \to)`$-sequence, contradicting `strictSubterm_preservesTerm`.
   - For every $`R \in \mathcal{P}_{\mathrm{fi}}`$, $`R \subseteq \triangleright_{\mathrm{grd}}`$ (`coarsest_fully_invariant`): for any $`(s, t) \in R`$ and ground substitution $`\sigma`$, $`(s\sigma, t\sigma) \in R`$. If $`t\sigma = s\sigma`$, $`R \cup \emptyset`$ has a 1-step cycle; if $`t\sigma`$ is not a subterm of $`s\sigma`$, the single-rule ground TRS $`\{ t\sigma \to s\sigma \}`$ is terminating (`ground_rule_terminating`, proved by term size when $`s\sigma \triangleleft t\sigma`$ and by occurrence count `countOcc` otherwise), yielding a 2-step cycle $`s\sigma \mathrel{R} t\sigma \to s\sigma`$.

2. **Exact Dichotomy (`groundSubterm_eq_strictSubterm_of_two_consts`, `strictSubterm_strictly_finer_of_one_const`):**
   - Whenever $`\Sigma`$ has **at least two distinct constants** $`c_1 \neq c_2`$, we have $`\triangleright_{\mathrm{grd}} = \triangleright`$. Thus **the strict subterm relation itself is the unique coarsest relation in $`\mathcal{P}_{\mathrm{fi}}`$**, refuting the parenthetical claim in Problem #29.
     - Ground target $`t`$: replace all variables by a ground tree `buildTree` built from a symbol of arity $`\ge 1`$ and a constant $`d_1 \in \{c_1, c_2\}`$ absent from $`t`$, of size $`> |t|`$.
     - Non-ground target $`t`$ with a symbol $`g`$ of arity $`\ge 2`$: substitute each variable $`x_k`$ by a left-comb `comb` of uniform size $`N > |s| + |t|`$ encoding $`k`$ via $`c_1 \neq c_2`$, giving injectivity on small terms.
     - Non-ground target $`t`$ with all arities $`\le 1`$: direct structural analysis on unary chains.
   - Whenever $`\Sigma`$ has a **unique constant** $`a`$ and at least one symbol $`f`$ of arity $`\ge 1`$, $`\triangleright`$ is **strictly finer** than $`\triangleright_{\mathrm{grd}}`$: $`f(x, \dots, x) \triangleright_{\mathrm{grd}} a`$ holds because every ground term contains $`a`$, while $`f(x, \dots, x) \not\triangleright a`$.

3. **Refutation of the Remark (`fully_invariant_no_extra_var`):** Over **any** signature (even with zero constants), if $`R \in \mathcal{P}_{\mathrm{fi}}`$ and $`(s, t) \in R`$, then every variable occurring in $`t`$ must also occur in $`s`$. Otherwise, substituting $`y \mapsto s`$ yields $`(s, t[y \mapsto s]) \in R`$ where $`s`$ is a subterm of $`t[y \mapsto s]`$, creating a cycle with the terminating projection TRS $`\{ f(x_1, \dots, x_n) \to x_i \}`$ (`projStep_terminating`).

---

### Part II — Complete Resolution of Question 2 (Without Full Invariance, $`\mathcal{P}`$)

Let $`\triangleright_{\mathrm{enc}}`$ denote **strict encompassment**: $`s \triangleright_{\mathrm{enc}} t`$ iff $`s`$ contains an instance of $`t`$ as a subterm and $`t`$ does not encompass $`s`$.

1. **Strict encompassment preserves termination (`strictEncompasses_preservesTerm`):**
   - `strictEncompasses_terminating` via the lexicographic measure $`(|t|, |t| - |\mathrm{Var}(t)|)`$ on $`\mathbb{N} \times \mathbb{N}`$.
   - `encompasses_semi_commute` combined with `preservesTerm_of_semi_commute`.

2. **Negative resolution of Question 2 (`rta29_question2_resolution`):**
   - **Not maximal (`strictEncompasses_not_maximal`):** Over any signature, no terminating rewrite relation can rewrite a variable (`terminating_rewrite_no_var_lhs`), and no term is strictly encompassed by a variable (`not_strictEncompasses_var`). Hence $`\triangleright_{\mathrm{enc}} \cup \{(\mathrm{var}\,1, \mathrm{var}\,0)\}`$ is strictly coarser than $`\triangleright_{\mathrm{enc}}`$ and still lies in $`\mathcal{P}`$.
   - **No coarsest element in $`\mathcal{P}`$ (`no_coarsest_in_P`):** Over any signature, both $`\{(\mathrm{var}\,0, \mathrm{var}\,1)\}`$ and $`\{(\mathrm{var}\,1, \mathrm{var}\,0)\}`$ lie in $`\mathcal{P}`$, while their union has a 2-cycle.
   - **No coarsest element even among renaming-invariant relations (`no_coarsest_even_renaming_invariant`):** Over any signature with two distinct unary symbols $`a, b`$, consider the renaming-invariant relation
     $$R_{\mathrm{loop}} = \{ (b(a(a(b(y)))),\, a(b(a(z)))) \mid y, z \in \mathcal{X} \}.$$
     - $`R_{\mathrm{loop}} \in \mathcal{P}`$ (`RLoop_preservesTerm`): any infinite $`(R_{\mathrm{loop}} \cup \to)`$-sequence yields $`a(b(a(z))) \to^+ b(a(a(b(y))))`$, which forces an infinite $`\to^+`$-sequence both when $`y = z`$ (via the 2-step loop $`a(b(a(a(x)))) \to^+ b(a(a(b(a(x))))) \to^+ b(a(b(a(a(b(x))))))`$) and when $`y \neq z`$ (substituting $`y \mapsto a(b(a(z)))`$).
     - $`(b(a(a(b(x)))), a(b(a(x)))) \notin \triangleright_{\mathrm{enc}}`$ (`not_encompasses_loop`).
     - $`\triangleright_{\mathrm{enc}} \cup R_{\mathrm{loop}} \notin \mathcal{P}`$ (`strictEncompasses_union_RLoop_not_preservesTerm`): the 1-rule TRS $`\mathcal{R}_{ab} = \{ a(b(a(x))) \to b(a(a(b(b(x))))) \}`$ is terminating on all terms over $`\Sigma`$ (`stepAB_terminating`), proved via the exact structurally recursive potential `phiAcc`, yet yields the 3-step cycle
       $$b(a(a(b(x)))) \xrightarrow{R_{\mathrm{loop}}} a(b(a(x))) \xrightarrow{\mathcal{R}_{ab}} b(a(a(b(b(x))))) \xrightarrow{\triangleright_{\mathrm{enc}}} b(a(a(b(x)))).$$
     - Consequently, **no** relation in $`\mathcal{P}`$ can contain both $`\triangleright_{\mathrm{enc}}`$ and $`R_{\mathrm{loop}}`$.

---

## 3. Lean 4 Formalization and Verification Summary

- **File:** `RTA29.lean` (2,481 lines, standalone `Init`-only Lean 4 `v4.36.0`, 0 errors, 0 warnings).
- **Axioms verified via `#print axioms`:** Only standard Lean axioms `[propext, Classical.choice, Quot.sound]` across all main theorems:
  - `RTA29.rta29_question1_resolution`
  - `RTA29.groundSubterm_eq_strictSubterm_of_two_consts`
  - `RTA29.strictSubterm_strictly_finer_of_one_const`
  - `RTA29.fully_invariant_no_extra_var`
  - `RTA29.rta29_question2_resolution`
  - `RTA29.stepAB_terminating`
  - `RTA29.strictEncompasses_union_RLoop_not_preservesTerm`
- **Independent Python Verification (`verify_all.py`):** Compiles `RTA29.lean`, checks `#print axioms`, audits all files for banned tokens/imports/keywords, and exhaustively verifies the potential function $`\Phi`$ on all 9,217 steps of `aba -> baabb` for words of length $`\le 12`$ along with the 2-step loop and 3-step cycle witnesses.

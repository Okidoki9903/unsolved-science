# Complete Resolution of RTA Open Problem #49

- **Target Problem:** `FORM-21223` — *The RTA List of Open Problems*, **Problem #49** (Miki Hermann, December 1991).
- **Status:** **SOLVED_COMPLETE** (both the body question and the abstract question are resolved completely with minimal counterexamples, formally proved from first principles in standalone pure Lean 4 `v4.36.0`).
- **Prior Literature Verification:** Independently checked against the live RTA List of Open Problems (`cs.tau.ac.il/~nachum/rtaloop/problems/49.tex`), `problembook.org`, `arxiv.org`, `drops.dagstuhl.de`, `zenodo.org`, and `Okidoki9903/unsolved-science` through December 2026: Problem #49 remained explicitly `Open` with zero prior proof or disproof.

---

## 1. Exact Problem Statement (RTA Open Problem #49)

Verbatim from `49.tex` (Miki Hermann, December 1991):

- **Abstract:** *"Can completion always be made terminating when limiting the depth of occurrences of critical pairs?"*
- **Body:** *"Suppose ordinary completion (as in [DJ90:htcs], for example) is non-terminating for some initial set of equations $`E`$, completion strategy, and reduction ordering. Must there be a finite depth $`N`$ for $`E`$ such that for any $`n > N`$ restricting the generation of critical pairs to overlaps at positions that are no deeper than $`n`$ in the overlapped left-hand side (but otherwise not changing the strategy) also produces a non-terminating completion sequence?"*

Both questions have the exact answer **NO**:
1. **Body (NO):** There exists a divergent completion instance $`(E_1, >_1)`$ that terminates for **every** finite overlap-depth bound $`n \in \mathbb{N}`$ (so no threshold $`N`$ exists above which divergence persists).
2. **Abstract (NO):** There exists a divergent completion instance $`(E_2, >_2)`$ that remains divergent for **every** finite overlap-depth bound $`n \ge 2`$ (so limiting overlap depth cannot always force completion to terminate).

---

## 2. Mathematical Construction and Proof

### 2.1 Counterexample 1: Negative Resolution of the Body

Let $`\Sigma_1 = \{ a/1, b/1, c/1, d/1 \}`$ be a signature of four unary symbols, and take the 2-equation initial system:
$$E_1 = \{\, a(b(x)) = b(a(x)),\quad c(a(x)) = d(x) \,\}.$$

Define the linear polynomial interpretation $`\mathrm{eval}_1 : \mathrm{Term}(\Sigma_1) \times (\mathbb{N} \to \mathbb{N}) \to \mathbb{N}`$ by:
- $`\mathrm{eval}_1(x_v, \rho) = \rho(v)`$,
- $`\mathrm{eval}_1(a(t), \rho) = 2\,\mathrm{eval}_1(t, \rho) + 1`$,
- $`\mathrm{eval}_1(b(t), \rho) = \mathrm{eval}_1(t, \rho) + 1`$,
- $`\mathrm{eval}_1(c(t), \rho) = 2\,\mathrm{eval}_1(t, \rho) + 1`$,
- $`\mathrm{eval}_1(d(t), \rho) = \mathrm{eval}_1(t, \rho)`$,

with $`s >_1 t \iff \forall \rho,\; \mathrm{eval}_1(s, \rho) > \mathrm{eval}_1(t, \rho)`$. Because every unary slope is $`\ge 1`$, $`>_1`$ is a well-founded reduction ordering (closed under substitutions and contexts).

Define the infinite rule family:
- $`B : a(b(x)) \to b(a(x))`$,
- $`R_k : c(b^k(a(x))) \to d(b^k(x))`$ for $`k \ge 0`$,
and let $`R_1(m) = \{ B, R_0, R_1, \dots, R_m \}`$ (size $`m + 2`$).

**Key Structural Theorems (all formalized in `RTA49.lean`):**
1. **Orientation (`gt1_ruleB`, `gt1_ruleR`):** $`B`$ and every $`R_k`$ are strictly oriented by $`>_1`$ since $`2(x+1)+1 = 2x+3 > 2x+2`$ and $`2(2x+1+k)+1 = 4x+2k+3 > x+k`$.
2. **Interreducedness (`e1_interreduced`):** For every $`m \in \mathbb{N}`$, $`R_1(m)`$ is completely interreduced: no RHS is reducible by any rule in $`R_1(m)`$, and no LHS is reducible by any other rule in $`R_1(m)`$. Thus `Compose` and `Collapse` never fire.
3. **Exact Overlap Classification (`e1_cp_exists`, `e1_cp_classify`):** Every critical pair between two rules in $`R_1(m)`$ arises uniquely from overlapping $`R_k`$ ($`0 \le k \le m`$) with $`B`$ at the **exact** position $`0^{k+1}`$ (whose depth is $`k + 1`$), yielding an instance of $`R_{k+1}`$:
   $$\langle\, c(b^{k+1}(a(t))),\quad d(b^{k+1}(t)) \,\rangle.$$
4. **Unbounded Divergence (`e1_unbounded_diverges`):** Under unbounded Dershowitz–Jouannaud completion (`bound = none`), every state $`(\emptyset, R_1(m))`$ is reachable and is **never** terminal, because the critical pair at depth $`m + 1`$ between $`R_m`$ and $`B`$ is not joinable in $`R_1(m)`$.
5. **Universal Depth-Bounded Termination (`e1_depth_bounded_terminates`):** For **every** $`n \in \mathbb{N}`$, under depth-$`n`$-bounded completion (`bound = some n`), the state $`(\emptyset, R_1(n))`$ is reachable in finitely many steps and **is terminal**: $`E = \emptyset`$, $`R_1(n)`$ is interreduced, and every critical pair of $`R_1(n)`$ at depth $`\le n`$ has $`k + 1 \le n`$ and is already joined in one step by $`R_{k+1} \in R_1(n)`$. The unique non-joinable critical pair sits at depth $`n + 1 > n`$ and is excluded.

### 2.2 Counterexample 2: Negative Resolution of the Abstract

Let $`\Sigma_2 = \{ a/1, b/1 \}`$ and take the 1-equation initial system:
$$E_2 = \{\, a(b(a(x))) = b(a(x)) \,\}.$$

Define $`\mathrm{eval}_2`$ as the count of $`a`$-symbols (`a(t) ↦ eval₂(t) + 1`, `b(t) ↦ eval₂(t)`), giving a well-founded reduction ordering $`>_2`$. Define $`A_k : a(b^{k+1}(a(x))) \to b^{k+1}(a(x))`$ for $`k \ge 0`$, and $`R_2(m) = \{ A_0, \dots, A_m \}`$.

**Key Theorem (`e2_cp_depth2`, `e2_depth_ge2_diverges`):**
For every $`k \ge 0`$, overlapping $`A_0 : a(b(a(x))) \to b(a(x))`$ with $`A_k`$ at **fixed position** $`[0, 0]`$ (**depth 2**) produces the critical pair
$$\langle\, a(b^{k+2}(a(x))),\quad b(a(b^{k+1}(a(x)))) \,\rangle,$$
which simplifies via $`A_k`$ to $`\langle A_{k+1}.\mathrm{lhs}, A_{k+1}.\mathrm{rhs} \rangle`$ and orients to $`A_{k+1}`$. Moreover, the critical pair is never joinable in $`R_2(k)`$. Therefore, for **every** depth bound $`n \ge 2`$ (as well as unbounded completion), completion diverges forever.

---

## 3. Formal Verification Summary

- **Lean 4 File:** `RTA49.lean` (standalone pure Lean 4 `v4.36.0`, `Init`-only, zero external imports).
- **Master Theorem:** `RTA49.rta_open_problem_49_resolved`.
- **Axioms:** `#print axioms RTA49.rta_open_problem_49_resolved` reports strictly standard axioms:
  ```
  'RTA49.rta_open_problem_49_resolved' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent Python Verification:** `verify_all.py` independently simulates Dershowitz–Jouannaud Knuth–Bendix completion (with full unification, MGU normalization, interreducedness checks, and depth bounds) on $`E_1`$ for $`n = 0, \dots, 12`$ and $`E_2`$ for $`n = 0, \dots, 10`$, runs a static anti-loophole audit, and invokes `lean RTA49.lean` checking 0 errors and 0 warnings.

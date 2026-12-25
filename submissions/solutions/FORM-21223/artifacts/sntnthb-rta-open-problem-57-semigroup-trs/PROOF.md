# Resolution Report: RTA Open Problem #57 (`FORM-21223`)

## 1. Problem Identification and Open-Status Verification

- **Source Collection:** The RTA List of Open Problems (`FORM-21223`, Dershowitz, Jouannaud, Klop; archived at `https://www.cs.tau.ac.il/~nachum/rtaloop/problems/57.html`).
- **Target Problem:** **RTA Open Problem #57** (Originator: Franz Baader, June 1993; based on F. Baader, *Rewrite systems for varieties of semigroups*, CADE-10, LNCS 449, pp. 381–395, 1990).
- **Exact Statement:**
  > *Does there exist a semigroup theory (without constants in the equations) for which there is a reduced canonical term-rewriting system (with the right-hand side and subterms of the left in normal form) that is not length decreasing?*
- **Prior-Art Verification (through December 2026):**
  - Marked **Open** on the official RTA List of Open Problems (`problems/summary.html` and `problems/57.html`).
  - Literature searches across `arxiv.org`, `drops.dagstuhl.de`, `zenodo.org`, and general web/academic indices through December 2026 confirm zero prior proof or disproof of RTA Problem #57.
  - Repository check on `Okidoki9903/unsolved-science` confirms zero solution PRs for `FORM-21223`.

## 2. Complete Mathematical Resolution

**Answer:** **No.** No such reduced canonical term-rewriting system exists, under either of the two standard formalizations of semigroup term rewriting without constants (associative/modulo-$`A`$ word rewriting over $`X^+`$, or plain term rewriting over the binary signature $`\{\cdot\}`$).

### 2.1 Theorem A — Associative (Modulo-$`A`$) Word Rewriting Systems

Let $`R \subseteq X^+ \times X^+`$ be any associative (modulo-$`A`$) term-rewriting system over non-empty words of variables (finite or infinite, without constants). If $`R`$ is terminating, then **every** rule $`l \to r \in R`$ is strictly length-decreasing ($`|l| > |r|`$).

**Proof:** Suppose $`|l| \le |r|`$ and set $`d = |r| - |l| \ge 0`$. Under the uniform unary substitution $`\sigma(v) = x_0`$ for all $`v \in X`$, we have $`\sigma(l) = x_0^{|l|}`$ and $`\sigma(r) = x_0^{|r|} = x_0^{|l|} x_0^d`$. Hence for every $`n \in \mathbb{N}`$,
$$x_0^{|l| + n d} \to_R x_0^{|l| + (n+1) d},$$
yielding an infinite reduction sequence and contradicting termination.

### 2.2 Theorem B — Plain Term Rewriting Systems over $`\{\cdot\}`$

Let $`R`$ be any reduced canonical plain term-rewriting system over the pure binary signature $`\{\cdot\}`$ (finite or infinite, without constants) whose conversion relation $`\leftrightarrow^*_R`$ satisfies associativity:
$$(x_0 \cdot x_1) \cdot x_2 \leftrightarrow^*_R x_0 \cdot (x_1 \cdot x_2).$$

First, by termination, no rule can have a variable as its left-hand side: if $`x \to r \in R`$, let $`y`$ be the leftmost variable of $`r`$; then under $`\sigma(v) = y`$, $`y \to_R \sigma(r)`$ where $`y`$ occurs as a subterm of $`\sigma(r)`$, generating an infinite reduction via context iteration. Thus every variable is in $`R`$-normal form.

We perform a complete case split on the reducibility of $`x_0 \cdot x_1`$, $`(x_0 \cdot x_1) \cdot x_2`$, and $`x_0 \cdot (x_1 \cdot x_2)`$:

1. **Case 1 ($`x_0 \cdot x_1`$ is reducible):**
   Since $`x_0`$ and $`x_1`$ are normal forms, $`x_0 \cdot x_1`$ must reduce at the root by a rule $`x \cdot y \to r_0 \in R`$ with $`x \ne y`$. Since $`r_0`$ is in $`R`$-normal form, $`r_0`$ cannot be a product (else $`x \cdot y`$ matches $`r_0`$), so $`|r_0| = 1`$. By left-reducedness, no other rule can have a product as its left-hand side, and no rule has a variable left-hand side. Hence every rule in $`R`$ has $`|l| = 2 > 1 = |r|`$ (left-zero or right-zero projection semigroups).

2. **Case 2 ($`x_0 \cdot x_1`$ is irreducible):**
   By renaming, $`x_1 \cdot x_2`$ is also irreducible. Since $`(x_0 \cdot x_1) \cdot x_2 \leftrightarrow^*_R x_0 \cdot (x_1 \cdot x_2)`$ and $`R`$ is confluent, they cannot both be normal forms. Any step from $`(x_0 \cdot x_1) \cdot x_2`$ (resp. $`x_0 \cdot (x_1 \cdot x_2)`$) must occur at the root by a rule with left-hand side $`(x \cdot y) \cdot z`$ (resp. $`x \cdot (y \cdot z)`$) with $`x, y, z`$ pairwise distinct.
   - **Subcase 2a-L ($`(x_0 \cdot x_1) \cdot x_2`$ reducible, $`x_0 \cdot (x_1 \cdot x_2)`$ irreducible):**
     By confluence and right-reducedness, the rule must be $`(x \cdot y) \cdot z \to x \cdot (y \cdot z)`$. For every other rule $`l \to r \in R`$, reducedness implies that both $`l`$ and $`r`$ are irreducible by $`(x \cdot y) \cdot z \to x \cdot (y \cdot z)`$, hence both are **right-associated** binary trees. Applying the uniform unary substitution $`\sigma(v) = x_0`$ maps $`l`$ to the right-associated chain $`R_{|l|}`$ and $`r`$ to $`R_{|r|}`$. If $`|l| \le |r|`$, then $`R_{|l|}`$ is a subterm of $`R_{|r|}`$, contradicting termination. Thus $`|l| > |r|`$ for every rule other than associativity.
   - **Subcase 2a-R ($`x_0 \cdot (x_1 \cdot x_2)`$ reducible, $`(x_0 \cdot x_1) \cdot x_2`$ irreducible):**
     Completely symmetric: $`x \cdot (y \cdot z) \to (x \cdot y) \cdot z \in R`$, and every other rule has left-associated $`l, r`$ with $`|l| > |r|`$.
   - **Subcase 2b (Both $`(x_0 \cdot x_1) \cdot x_2`$ and $`x_0 \cdot (x_1 \cdot x_2)`$ reducible):**
     Every $`R`$-normal form is simultaneously right-associated and left-associated, hence has length $`\le 2`$. Thus for every rule $`l \to r \in R`$, $`|r| \le 2`$. If $`|l| \ge 3`$, then $`|l| > |r|`$ immediately. If $`|l| = 2`$ and $`|r| = 2`$, applying $`\sigma(v) = x_0`$ yields the 1-step loop $`x_0 \cdot x_0 \to_R x_0 \cdot x_0`$, contradicting termination. Thus $`|l| > |r|`$ for every rule in $`R`$.

Since $`\mathrm{size}(t) = 2|t| - 1`$, all length inequalities hold identically for term size as well.

### 2.3 Theorem C — Dropping Left-Reducedness

Even if left-reducedness is dropped and only right-reducedness ($`\forall l, r,\; R\; l\; r \implies \mathrm{NormalForm}\; R\; r`$) is assumed alongside canonicity and associativity, every rule $`l \to r \in R`$ still satisfies $`|l| \ge |r|`$. In Subcase 2a-L, for any rule $`l \to r \in R`$, normalizing $`l`$ by associativity yields a right-associated term $`\mathrm{toRightAssoc}(l)`$ of length $`|l|`$; by confluence and right-reducedness, $`\mathrm{toRightAssoc}(l) \to^*_R r`$. Applying $`\sigma(v) = x_0`$ gives $`R_{|l|} \to^*_R R_{|r|}`$. If $`|l| < |r|`$, then $`R_{|l|} \ne R_{|r|}`$, so $`R_{|l|} \to^+_R R_{|r|}`$ where $`R_{|l|}`$ is a subterm of $`R_{|r|}`$, contradicting termination.

### 2.4 Theorem D — Tightness of Both Hypotheses

Both hypotheses in Baader's problem are strictly necessary:
1. **With constants (dropping "without constants"):** Over $`\{a, b\}^+`$, the single-rule string-rewriting system $`R_{\text{const}} = \{ba \to abb\}`$ is strictly length-increasing ($`2 < 3`$), right-reduced, and terminating via the strictly monotone left-to-right interpretation $`a : x \mapsto 3x`$, $`b : x \mapsto x + 1`$ (since $`3(x+1) = 3x + 3 > 3x + 2`$).
2. **Without associativity (dropping "semigroup theory"):** Over $`\{\cdot\}`$ without constants, the single-rule plain TRS $`R_{\text{nonassoc}} = \{(x \cdot x) \cdot x \to x \cdot (x \cdot (x \cdot x))\}`$ is strictly length-increasing ($`3 < 4`$), reduced, terminating via the polynomial interpretation $`\Phi(v) = 1`$, $`\Phi(a \cdot b) = 3\Phi(a) + \Phi(b)`$ ($`13\Phi(x) > 10\Phi(x)`$), and locally confluent (hence confluent by Newman's Lemma).

## 3. Formalization and Verification Summary

- **File:** `RTA57.lean` (standalone pure Lean 4, `leanprover/lean4:v4.36.0`, `Init`-only, zero external imports).
- **Verified Top-Level Theorems & Axioms:**
  - `RTA57.assoc_trs_strictly_length_decreasing` — `[propext, Classical.choice, Quot.sound]`
  - `RTA57.rta57_plain_trs_structural` — `[propext, Classical.choice, Quot.sound]`
  - `RTA57.rta57_plain_trs_reduced` — `[propext, Classical.choice, Quot.sound]`
  - `RTA57.rta57_plain_trs_right_reduced` — `[propext, Classical.choice, Quot.sound]`
  - `RTA57.with_constants_length_increasing_witness` — `[propext, Classical.choice, Quot.sound]`
  - `RTA57.non_assoc_length_increasing_witness` — `[propext, Classical.choice, Quot.sound]`
- **Verification Script:** `python verify_all.py` passes with `ALL CHECKS PASSED`, 0 errors, and 0 warnings.

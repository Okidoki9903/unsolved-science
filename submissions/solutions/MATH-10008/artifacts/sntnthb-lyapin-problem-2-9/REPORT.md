# Complete Resolution of Problem 2.9 (V. A. Makaridina) from *The Lyapin's Notebook* (`arXiv:2604.04763`)

## Problem Statement

From *The Lyapin's Notebook: a collection of unsolved problems in Semigroup Theory* (edited by S. Bershadsky, S. Kublanovsky, G. Mashevitzky, `arXiv:2604.04763`, April 2026), Section 2 (*Varieties: structure problems and finiteness conditions*), **Problem 2.9 (V. Makaridina)**:

> **Problem 2.9 (V. Makaridina).** *Describe all varieties of ordered semigroups in which every semigroup has only the trivial order.*

Here an ordered semigroup is a semigroup $(S, \cdot)$ equipped with a partial order $\le$ compatible with multiplication ($a \le b \implies ca \le cb \text{ and } ac \le bc$), the trivial order is the discrete order ($a \le b \implies a = b$), and a variety of ordered semigroups $\mathcal{V}(\Sigma)$ is the class of all ordered semigroups satisfying a given system $\Sigma$ of identities and identical inequalities (precedence relations) $u \le v$, where an identity $u = v$ is encoded as the pair $\{u \le v, \, v \le u\}$.

## Main Result

**Theorem (Complete Classification — Resolution of Problem 2.9).**
Let $\Sigma \subseteq X^+ \times X^+$ be any system of identical inequalities (encoding identities and identical inequalities), and let $\mathcal{V}(\Sigma)$ be the variety of ordered semigroups defined by $\Sigma$. The following are equivalent:

1. Every ordered semigroup $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$ has only the trivial order ($\forall a, b \in S, \; a \le b \implies a = b$).
2. $\mathcal{V}(\Sigma)$ is a **variety of periodic groups** (equivalently, a variety of groups of finite exponent): there exists an integer $n \ge 1$ such that every $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$ satisfies the semigroup identities

   $$x^n y = y \qquad \text{and} \qquad y x^n = y.$$

Moreover, when these equivalent conditions hold:
- Every defining identical inequality $(u \le v) \in \Sigma$ holds as a semigroup identity $u = v$ throughout $\mathcal{V}(\Sigma)$, so $\mathcal{V}(\Sigma)$ coincides with an ordinary variety of groups of finite exponent dividing $n$, each endowed necessarily with the trivial order.
- Every nonempty $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$ is a group of exponent dividing $n$ (with unique two-sided identity $e = x^n$ and two-sided inverses) carrying only the trivial order.

## Proof Outline

### 1. Sufficiency ($\Leftarrow$)
Suppose there exists $n \ge 1$ such that every $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$ satisfies $x^n y = y$ and $y x^n = y$. Let $a, b \in S$ satisfy $a \le b$.
- If $n = 1$, then $a = a b = b$ directly from $x y = y$ and $y x = y$.
- If $n \ge 2$, let $e = a^n$ and $g = a^{n-1} b$. Then $e$ is a two-sided identity of $S$, and left-compatibility yields $e = a^{n-1} a \le a^{n-1} b = g$. By induction on $k \ge 1$, right-compatibility with $e \le g$ gives $g \le g^k$. Taking $k = n$ yields $g \le g^n = g^n e = e$. By antisymmetry, $g = e$, and multiplying on the left by $a$ gives $b = e b = a^n b = a g = a e = a$.

### 2. Necessity ($\Rightarrow$)
Assume every ordered semigroup in $\mathcal{V}(\Sigma)$ has only the trivial order.

1. **Free ordered semigroup and collapse to identities.** Define the semantic preorder $u \preceq\sb \Sigma v$ on $X^+$ by $\forall O \in \mathcal{V}(\Sigma), \; O \models (u \le v)$, and let $\equiv\sb \Sigma \, := \, (\preceq\sb \Sigma \cap \succeq\sb \Sigma)$. The quotient $F = X^+ / {\equiv\sb \Sigma}$ with induced multiplication and partial order is an ordered semigroup belonging to $\mathcal{V}(\Sigma)$. Since every member of $\mathcal{V}(\Sigma)$ has only the trivial order, $F$ has only the trivial order, so every $(u \le v) \in \Sigma$ holds as a semigroup identity $u = v$ in $F$. Consequently, any ordered semigroup $(S, \cdot, \le)$ whose underlying semigroup satisfies $\Sigma_= := \{u = v \mid (u \le v) \in \Sigma\}$ automatically lies in $\mathcal{V}(\Sigma)$ by reflexivity of $\le$, and hence cannot carry a nontrivial compatible partial order.

2. **Periodicity of index $1$ via the single 2-element null obstruction $N\sb 2$.** Let $x\sb 0 = [\mathrm{var}\sb 0] \in F$. We claim $x\sb 0^{n+1} = x\sb 0$ for some $n \ge 1$. Suppose to the contrary that $x\sb 0^{k+1} \ne x\sb 0$ for all $k \ge 1$. Consider the 2-element null semigroup $N\sb 2 = (\{\text{false}, \text{true}\}, \, (a,b) \mapsto \text{false})$ equipped with the nontrivial compatible partial order $\text{false} < \text{true}$. For any $(u, v) \in \Sigma$:
   - If $|u| \ge 2$ and $|v| \ge 2$, both sides evaluate to $\text{false}$ in $N\sb 2$.
   - If $|u| = 1$ and $|v| \ge 2$ (or symmetrically $|u| \ge 2, |v| = 1$), evaluating $u = v$ in $F$ at the constant assignment $\text{var}\sb i \mapsto x\sb 0$ yields $x\sb 0 = x\sb 0^{|v|}$, contradicting $x\sb 0^{k+1} \ne x\sb 0$ for all $k \ge 1$.
   - If $u = \mathrm{var}\sb i$ and $v = \mathrm{var}\sb j$ with $i \ne j$, evaluating $u = v$ in $F$ at $\mathrm{var}\sb i \mapsto x\sb 0$, $\mathrm{var}\sb k \mapsto x\sb 0^2$ ($k \ne i$) yields $x\sb 0 = x\sb 0^2$, again a contradiction.
   Thus $N\sb 2 \models \Sigma_=$, so $N\sb 2 \in \mathcal{V}(\Sigma)$, contradicting that every member of $\mathcal{V}(\Sigma)$ has only the trivial order. Hence $F \models x = x^{n+1}$ for some $n \ge 1$.

3. **Uniqueness of idempotents via the three 2-element band obstructions $Y\sb 2, L\sb 2, R\sb 2$.** In $F$, every element $x$ satisfies $(x^n)^2 = x^n$, so $x^n$ is idempotent. Suppose $e, f \in F$ are arbitrary idempotents ($e^2 = e$, $f^2 = f$). Let $g = (ef)^n$; then $g^2 = g$, $eg = g$, and $gf = g$.
   - Set $h = ge$. Then $h^2 = g(eg)e = g^2 e = ge = h$, $eh = (eg)e = ge = h$, and $he = ge^2 = ge = h$. If $h \ne e$, then $\{h, e\}$ is an embedded copy of the 2-element semilattice $Y\sb 2$ in $F$, forcing $Y\sb 2 \in \mathcal{V}(\Sigma)$ with its nontrivial order $\text{false} < \text{true}$, contradiction. Hence $ge = e$.
   - Now $eg = g$ and $ge = e$. If $g \ne e$, then $\{g, e\}$ is an embedded copy of the 2-element right-zero semigroup $R\sb 2$ in $F$, forcing $R\sb 2 \in \mathcal{V}(\Sigma)$ with $\text{false} < \text{true}$, contradiction. Hence $g = e$.
   - Symmetrically, setting $k = fg$ gives $k^2 = k$ and $fk = kf = k$, so $Y\sb 2 \notin \mathcal{V}(\Sigma)$ forces $fg = f$; then $fg = f$ and $gf = g$ with $L\sb 2 \notin \mathcal{V}(\Sigma)$ forces $g = f$.
   Therefore $e = g = f$.

4. **Group identities.** Applying uniqueness of idempotents in $F$ to $e = [\mathrm{var}\sb 0]^n$ and $f = [\mathrm{var}\sb 1]^n$ yields the identity $x^n = y^n$ in $F$ and hence throughout $\mathcal{V}(\Sigma)$. Combining $x^n = y^n$ with $y^{n+1} = y$ yields $x^n y = y^n y = y$ and $y x^n = y y^n = y$ in every $(S, \cdot, \le) \in \mathcal{V}(\Sigma)$.

## Verification Artifacts

### 1. Pure Lean 4 Formalization (`LyapinProblem2_9.lean`)
- **Compiler:** Lean 4 `v4.36.0`, standalone `Init`-only (zero external imports, zero custom axioms, zero macros, zero warnings).
- **Main Formalized Theorems:**
  - `LyapinProblem2_9.lyapin_problem_2_9`: `AllTrivialOrder Sys ↔ IsPeriodicGroupVariety Sys`
  - `LyapinProblem2_9.lyapin_problem_2_9_structure`: explicit equivalence to pure identities and full group structure (two-sided identity, two-sided inverses, finite exponent $n + 1$, trivial order) for every nonempty member of $\mathcal{V}(\text{Sys})$.
  - `LyapinProblem2_9.periodic_group_implies_all_trivial`: constructive proof (depends on **no axioms**).
  - `LyapinProblem2_9.allTrivial_implies_periodic_group`: depends only on standard core axioms `[propext, Classical.choice, Quot.sound]`.

### 2. Independent Python Verification (`verify_all.py`)
- Pure Python standard library, zero external dependencies.
- Independently verifies:
  1. All four 2-element obstructions ($N\sb 2, Y\sb 2, L\sb 2, R\sb 2$) are valid ordered semigroups with nontrivial compatible partial orders.
  2. Exhaustive enumeration of all 8 labeled semigroups of order 2 and all 113 labeled semigroups of order 3: every group allows only the trivial compatible partial order, while every non-group allows a nontrivial compatible partial order.
  3. All 14 isomorphism classes of finite groups of order $\le 8$ ($C\sb 1, C\sb 2, C\sb 3, C\sb 4, C\sb 2 \times C\sb 2, C\sb 5, C\sb 6, S\sb 3, C\sb 7, C\sb 8, C\sb 4 \times C\sb 2, C\sb 2^3, D\sb 4, Q\sb 8$) allow only the trivial compatible partial order.
  4. Direct verification of the idempotent-collapse lemma across all 113 order-3 semigroups.

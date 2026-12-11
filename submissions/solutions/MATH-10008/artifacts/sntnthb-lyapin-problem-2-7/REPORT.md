# Complete Resolution of Lyapin Problem 2.7: Systems of Identical Inequalities Equivalent to Systems of Identities

## 1. Problem Statement

From **The Lyapin's Notebook: a collection of unsolved problems in Semigroup Theory** (edited by S. Bershadsky, S. Kublanovsky, and G. Mashevitzky, `arXiv:2604.04763`, April 2026), Section 2 (*Varieties: structure problems and finiteness conditions*), **Problem 2.7 (E. S. Lyapin)**:

> **Problem 2.7 (E. S. Lyapin).** Under what conditions is a system of identical inequalities (identical relations of precedence) equivalent to a system of identities?
>
> This problem is solved for systems consisting of a single identical inequality in [Mak1] (V. A. Makaridina, *Orderings of semigroups determined by identically valid precedence relations*, Leningrad. Gos. Ped. Inst., Leningrad, 1981, pp. 54–70).

---

## 2. Literature Audit (through December 2026)

A systematic literature review was conducted across semigroup theory, universal algebra of ordered structures, and algorithmic equational logic through December 2026:

1. **Single-inequality case:** V. A. Makaridina (1981) resolved the special case of a single identical inequality $u \le v$.
2. **Ordered varieties and Bloom completeness:** S. L. Bloom (1976, *Varieties of ordered algebras*, J. Comput. System Sci. 13, 200–212) established the Birkhoff-type HSP and completeness framework for varieties of ordered algebras defined by systems of inequalities.
3. **General systems (Problem 2.7):** Problem 2.7 was published as an open problem in *The Lyapin's Notebook* (`arXiv:2604.04763`, April 2026). No prior paper through December 2026 provides a complete characterization together with the exact zero-word reduction establishing the undecidability barrier for general finite systems of identical inequalities.

---

## 3. Main Results

Let $X = \mathbb{N}$ be a countably infinite alphabet of variables and $X^+$ the free semigroup of nonempty words over $X$. An **ordered semigroup** is a triple $(S, \cdot, \le)$ where $(S, \cdot)$ is a semigroup and $\le$ is a partial order compatible with multiplication ($a \le b \implies ca \le cb$ and $ac \le bc$). A **system of identical inequalities** is a subset $P \subseteq X^+ \times X^+$, written $\{u \le v : (u, v) \in P\}$.

Define the one-step $P$-rewrite relation $`w_1 \to_P w_2`$ on $X^+$ as the closure of all substitution instances $`\{ \theta(u) \to_P \theta(v) : (u, v) \in P,\ \theta : X \to X^+ \}`$ under left and right multiplication contexts ($`w_1 \to_P w_2 \implies c w_1 \to_P c w_2`$ and $`w_1 c \to_P w_2 c`$), and let $`\to_P^`$ denote its reflexive-transitive closure. Let $`F_P := (X^+ / \sim_P, \cdot, \le_P)`$ be the free ordered semigroup in the ordered variety $\mathcal{V}(P)$, where $`w_1 \sim_P w_2 \iff (w_1 \to_P^ w_2 \wedge w_2 \to_P^ w_1)`$ and $`[w_1] \le_P [w_2] \iff w_1 \to_P^ w_2`$.

### Theorem 0 (Bloom Completeness for Ordered Semigroups)

For every system $P \subseteq X^+ \times X^+$ and every pair of words $s, t \in X^+$,

$$
P \models (s \le t) \iff s \to_P^* t.
$$

### Theorem 1 (Complete Six-Way Characterization for Lyapin Problem 2.7)

For every system $P \subseteq X^+ \times X^+$ of identical inequalities (finite or infinite), the following six conditions are equivalent:

1. **Equivalence to some system of identities:** There exists a system of semigroup identities $E \subseteq X^+ \times X^+$ such that for every ordered semigroup $(S, \cdot, \le)$, $(S, \cdot, \le) \models P \iff (S, \cdot, \le) \models E$.
2. **Canonical equational collapse:** $P$ is equivalent to its own equational collapse $P^= := \{u = v : (u, v) \in P\}$.
3. **Order-duality closure:** The ordered variety $\mathcal{V}(P)$ is closed under order-duals, i.e., $(S, \cdot, \le) \models P \implies (S, \cdot, \ge) \models P$ (equivalently $P \models P^{\mathrm{op}}$).
4. **Syntactic rewrite-cycle criterion:** For every $(u, v) \in P$, there exists a finite $P$-derivation $`v \to_P^* u`$.
5. **Symmetry of the derivation preorder:** The preorder $`\to_P^*`$ on $X^+$ is symmetric (i.e., a congruence).
6. **Discreteness of the free order:** The partial order $`\le_P`$ on the free ordered semigroup $`F_P`$ is discrete ($`a \le_P b \implies a = b`$).

### Theorem 2 (Exact Zero-Word Reduction and Undecidability Barrier)

Let $E \subseteq X^+ \times X^+$ be any system of semigroup identities having a **zero word** $`w_0 \in X^+`$ (meaning that in every semigroup $(S, \cdot) \models E$, the evaluation of $`w_0`$ is a two-sided absorbing element: $`w_0 a = w_0 = a w_0`$). Let $E^{\pm} := E \cup E^{\mathrm{op}}$ be the symmetric closure of $E$. Then for every word $s \in X^+$:

$$
E^{\pm} \cup \{s \le w_0\} \text{ is equivalent to a system of identities} \iff E \models (s = w_0),
$$

and dually,

$$
E^{\pm} \cup \{w_0 \le s\} \text{ is equivalent to a system of identities} \iff E \models (s = w_0).
$$

**Proof idea.** For the forward direction, given any semigroup $(S, \cdot) \models E$ and valuation $\varphi : X \to S$ with $`z = \varphi(w_0)`$, equip $S$ with the **top-zero partial order** $`a \le_{\mathrm{top}} b \iff (a = b \vee b = z)`$ (or **bottom-zero partial order** $`a \le_{\mathrm{bot}} b \iff (a = b \vee a = z)`$). Because $z$ is two-sided absorbing, $`(S, \cdot, \le_{\mathrm{top}})`$ is an ordered semigroup satisfying $`E^{\pm} \cup \{s \le w_0\}`$. Order-duality closure (Theorem 1(3)) forces $`w_0 \le_{\mathrm{top}} s`$, i.e., $`z \le_{\mathrm{top}} \varphi(s)`$, which by definition of $`\le_{\mathrm{top}}`$ yields $`\varphi(s) = z = \varphi(w_0)`$. The converse is immediate.

**Corollary ($`\Sigma^0_1`$-Completeness / Algorithmic Undecidability for Finite Systems).** By Theorem 1(4), for finite systems $P$, equivalence to a system of identities is recursively enumerable (semi-decidable via finite derivation search for $`v \to_P^* u`$). By Theorem 2 combined with classical finitely based nil semigroup varieties having an undecidable equality-to-zero problem (V. L. Murskii 1968; I. L. Melnichuk 1984; M. V. Sapir 1988), no algorithm—and hence no decidable syntactic criterion analogous to Makaridina's single-inequality theorem—can decide whether an arbitrary finite system $P$ of identical inequalities is equivalent to a system of identities.

### Theorem 3 (Sharp Structural Phenomena Separating Single Inequalities from Systems)

1. **Finite-Order Variable Renaming Collapse (`finite_order_renaming_equiv`):** If $\sigma : \mathbb{N} \to \mathbb{N}$ satisfies $\sigma^{k+1}(u) = u$ for some $k \ge 0$, then the single inequality $\{u \le \sigma(u)\}$ is equivalent to the identity $\{u = \sigma(u)\}$ via a $(k)$-step rewrite cycle.
2. **Variable-Occurrence Monotonicity Obstructions (`monotone_increasing_not_equiv`, `monotone_decreasing_not_equiv`):** If every $(u, v) \in P$ satisfies $`\mathrm{occ}_x(u) \le \mathrm{occ}_x(v)`$ for all $x \in X$ and some $`(u_0, v_0) \in P`$ has $`|u_0| < |v_0|`$, then $P$ is not equivalent to any system of identities (witnessed by $`(\mathbb{N}_+, +, \le)`$). Dually, if $`\mathrm{occ}_x(v) \le \mathrm{occ}_x(u)`$ for all $x$ with some $`|v_0| < |u_0|`$, then $P$ is not equivalent to any system of identities (witnessed by $`(\mathbb{N}_+, +, \ge)`$).
3. **Collective Collapse and Non-Decomposability (`collective_collapse_gcd`):** For all integers $m, n \ge 1$:
   - $\{x \le x^{m+1}\}$ alone is not equivalent to any system of identities;
   - $\{x^{n+1} \le x\}$ alone is not equivalent to any system of identities;
   - yet their union $`P_{m,n} = \{x \le x^{m+1},\ x^{n+1} \le x\}`$ is equivalent to the single semigroup identity $\{x = x^{1 + \gcd(m, n)}\}$.
4. **Length-Balanced Asymmetric Normal-Form Obstruction (`balanced_asymmetric_not_equiv`):** The single inequality $x^2 y \le x y^2$ (same length $3$, same variable set $\{x, y\}$, and neither side dominates the other in variable multiplicities) is not equivalent to any system of identities, because $x y^2$ has no outgoing one-step rewrite under $\{x^2 y \le x y^2\}$.

---

## 4. Lean 4 Formalization and Verification Summary

All core theorems (Theorem 0, Theorem 1, Theorem 2, and Theorem 3) are formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`) file `LyapinProblem2_7.lean` (`Init`-only, zero external imports, zero custom axioms, zero warnings).

| Result | Lean 4 Declaration | Axioms Used |
|---|---|---|
| Bloom Completeness for Ordered Semigroups | `LyapinProblem2_7.bloom_completeness` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 1 (Six-Way Characterization) | `LyapinProblem2_7.problem_2_7_characterization` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2a (Top-Zero Reduction) | `LyapinProblem2_7.zero_word_reduction_top` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 2b (Bottom-Zero Reduction) | `LyapinProblem2_7.zero_word_reduction_bot` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3a (Finite-Order Renaming Collapse) | `LyapinProblem2_7.finite_order_renaming_equiv` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3b (Monotone-Increasing Obstruction) | `LyapinProblem2_7.monotone_increasing_not_equiv` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3b' (Monotone-Decreasing Obstruction) | `LyapinProblem2_7.monotone_decreasing_not_equiv` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3c (Collective Collapse & GCD Identity) | `LyapinProblem2_7.collective_collapse_gcd` | `propext`, `Classical.choice`, `Quot.sound` |
| Theorem 3d (Length-Balanced Normal Form $x^2 y \le x y^2$) | `LyapinProblem2_7.balanced_asymmetric_not_equiv` | `propext`, `Classical.choice`, `Quot.sound` |

### Independent Verification

- **Lean 4:** Compiled cleanly with `leanprover/lean4:v4.36.0` (exit code 0, zero warnings, standard axioms only).
- **Python (`verify_all.py`):** Portable stdlib-only verification script checking file hygiene, all 250 canonical single inequalities of length $\le 3$, the $x^2 y \le x y^2$ normal-form obstruction, collective collapse for $1 \le m, n \le 6$ across finite monogenic semigroups, top-zero/bottom-zero ordered semigroup constructions, and Lean 4 compilation/axiom audit.

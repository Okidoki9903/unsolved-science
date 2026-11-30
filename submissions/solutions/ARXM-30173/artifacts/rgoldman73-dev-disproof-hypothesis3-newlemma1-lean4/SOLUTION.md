# Formal Disproof of Hypothesis 3 and Refutation of Lemma `newlemma1` for ARXM-30173
*(Apoloniusz Tyszka, "A common approach to three open problems in number theory", `arXiv:1506.08655v61`)*

All theorems below are machine-checked in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) in `ARXM30173.lean` with zero `sorry`, zero `native_decide`, and only the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Unconditional Disproof of Hypothesis 3 (`ARXM30173.not_hypothesis3`)

**Statement (`arXiv:1506.08655v61`, §3, Hypothesis 3).** Let
$$\mathcal{C} = \{x_i \cdot x_j = x_k : i,j,k \in \{1,\dots,6\},\ i \ne j\} \cup \{x_j! = x_k : j,k \in \{1,\dots,6\},\ j \ne k\}.$$
Tyszka conjectures that if a subsystem $\mathcal{S} \subseteq \mathcal{C}$ has at most finitely many solutions in positive integers $x_1, \dots, x_6$, then every such solution satisfies $x_1, \dots, x_6 \le 720!$.

**Disproof.** Consider the explicit 6-equation subsystem $\mathcal{S}_3 \subseteq \mathcal{C}$:
$$\mathcal{S}_3 = \{\, x_1! = x_2,\quad x_2! = x_1,\quad x_1 \cdot x_2 = x_3,\quad x_3! = x_4,\quad x_4! = x_5,\quad x_5! = x_6 \,\}.$$
1. **Membership in $\mathcal{C}$:** Every equation satisfies the strict distinct-index condition: $1 \ne 2$ in $x_1! = x_2$, $x_2! = x_1$, and $x_1 \cdot x_2 = x_3$; $3 \ne 4$ in $x_3! = x_4$; $4 \ne 5$ in $x_4! = x_5$; and $5 \ne 6$ in $x_5! = x_6$. (Although $\mathcal{C}$ excludes $x_1 \cdot x_1 = x_3$, the involution equations $x_1! = x_2$ and $x_2! = x_1$ already force $x_1 = x_2$, so $x_1 \cdot x_2 = x_3$ produces $x_3 = x_1^2$ inside $\mathcal{C}$.)
2. **Exact 2-element solution set (`solSetC_counterexampleS3`):** For any positive integers $a, b$ with $a! = b$ and $b! = a$, we cannot have $a \ge 3$ (since $n < n!$ for all $n \ge 3$ implies $a < b < a$, contradiction). Hence $(x_1, x_2) \in \{(1, 1), (2, 2)\}$, uniquely determining the remaining variables. Thus $\mathcal{S}_3$ has **exactly two** positive-integer solutions (finite!):
   $$(1, 1, 1, 1, 1, 1) \quad\text{and}\quad (2, 2, 4, 24, 24!, (24!)!).$$
3. **Bound violation (`fact_720_lt_fact_fact_24`):** Because $720 = 6! < 24!$ and $n \mapsto n!$ is strictly increasing on $\mathbb{N}_{\ge 1}$, the second solution has
   $$x_6 = (24!)! > 720!.$$

**Consequences:** Hypothesis 3 is unconditionally false. Consequently, Theorem 3 of `arXiv:1506.08655v61` (that Hypothesis 3 implies Erdős's equation $x(x+1) = y!$ has only the solutions $(1,2),(2,3)$ if it has finitely many solutions) holds only vacuously, and Tyszka's semi-algorithm ${\tt sem}_3$ prints only finitely many integers.

---

## 2. Refutation of Section 5's `newlemma1` (`ARXM30173.not_newlemma1`)

In Definition 1 (`arXiv:1506.08655v61`, §5), the 20-digit encoding of $\mathcal{S}_k \subseteq \mathcal{A}$ adds at most one equation for each index $i \in \{0, 4, 8, 16\}$ (omitting $i = 12$). Because $|\{0, 4, 8, 16\}| = 4$, every generated system satisfies $|\mathcal{S}_k| \le 4$ and therefore can never equal any 5-equation subsystem of $\mathcal{A}$—in particular, it never equals Tyszka's own 5-equation witness system `witnessS1` (which has cardinality 5).

---

## 3. Formal Verification of Tyszka's Supporting Results

To ensure faithful, complete coverage of the paper's framework, `ARXM30173.lean` also formally proves:
- **`ARXM30173.lemma1`**: $\forall x, y \in \mathbb{N},\ x + 1 = y \iff 2^{2^x} \cdot 2^{2^x} = 2^{2^y}$.
- **`ARXM30173.lemma2`**: $\forall x, y \ge 1,\ x! \cdot y = y! \iff x + 1 = y \lor (x = 1 \land y = 1)$.
- **`ARXM30173.witnessS1_unique`**: Tyszka's 5-equation witness system $\{x_1^2 = x_2, x_2^2 = x_3, 2^{2^{x_1}} = x_3, x_4 x_5 = x_2, x_6 x_7 = x_2\}$ in $\mathcal{A}$ has the unique solution $(2, 4, 16, 2, 2, 2, 2)$ in $(\mathbb{N} \setminus \{0, 1\})^7$.
- **`ARXM30173.theorem1_of_hypothesis1`**: `Hypothesis1` implies that infinitely many Fermat numbers $2^{2^n} + 1$ ($n \ge 2$) are composite (formalizing Euler's factorization $641 \cdot 6700417 = 2^{32} + 1$).
- **`ARXM30173.theorem2_of_hypothesis2`**: `Hypothesis2` implies that if $x! + 1 = y^2$ has finitely many positive-integer solutions, then every solution $(x, y)$ belongs to $\{(4, 5), (5, 11), (7, 71)\}$ (including exhaustive Lean verification for $1 \le x \le 23$).

## Honest Scope
Hypothesis 1 (which implies infinitely many composite Fermat numbers) and Hypothesis 2 (which implies the Brocard–Ramanujan conjecture assuming finiteness) remain open; this submission completely refutes Hypothesis 3 and `newlemma1` and formally verifies the supporting lemmas and conditional Theorems 1–2 in Lean 4.

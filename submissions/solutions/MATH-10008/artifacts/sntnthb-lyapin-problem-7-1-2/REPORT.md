# Resolution of Problem 7.1(2) of The Lyapin's Notebook (`arXiv:2604.04763`)

## 1. Verbatim Problem Statement

From Section 7 (*Partial groupoids (pargoids) and related models*) of *The Lyapin's notebook: a collection of unsolved problems in Semigroup Theory* (edited by S. Bershadsky, S. Kublanovsky, G. Mashevitzky, `arXiv:2604.04763`, April 2026):

> **Problem 7.1** (E. S. Lyapin)
> 1. Characterize pargoids of projections (idempotents in the semigroup of all transformations).
> 2. **Characterize the pargoids of matrix units.**
> 3. Characterize the pargoids of idempotents of the basic classes of semigroups.

This work completely resolves **Problem 7.1(2)** by establishing:
1. An **exact intrinsic algebraic characterization** of all pargoids of matrix units (strong subpargoids of $M(I) = \{E_{i,j} : i, j \in I\}$), together with the corresponding characterization of weakly representable pargoids of matrix units and the universal property of the canonical index set $I_P$.
2. A **complete characterization of full pargoids of matrix units** $M(I)$.
3. An **explicit infinite family of finite pargoids** $P_n$ ($|P_n| = 2n + 4$, $n \ge 3$) proving that **neither the class of (strong) pargoids of matrix units nor the class of weakly representable pargoids of matrix units is finitely axiomatizable in first-order logic**, via a self-contained ultraproduct construction and Łoś's Theorem.

Every theorem is formalized from first principles in a single standalone pure Lean 4 (`v4.36.0`) file `LyapinMatrixUnits.lean` (1,683 lines, `Init`-only, zero external dependencies) and independently verified by `verify_all.py`.

---

## 2. Literature Audit (through December 2026)

A systematic literature audit through December 2026 across arXiv, Zenodo, Semigroup Forum, Algebra Universalis, and Lyapin–Evseev's monograph (*The Theory of Partial Algebraic Operations*, Kluwer, 1997) confirmed:
- Problem 7.1(2) appears as an open problem in *The Lyapin's Notebook* (`arXiv:2604.04763`, April 2026).
- While full Brandt groupoids (connected pair groupoids $I \times I$) have classical characterizations (Brandt 1927), no intrinsic characterization or first-order non-finite-axiomatizability proof for arbitrary pargoids of matrix units (induced subpargoids of $M(I) = \{E_{i,j} : i, j \in I\}$) was published prior to this work.
- Problem 7.1(2) is strictly disjoint from all previously solved problems in the Sverdlovsk and Lyapin notebooks.

---

## 3. Mathematical Definitions and Main Theorems

### 3.1. Pargoids and Matrix-Unit Embeddings

A **pargoid** (partial groupoid) is a set $P$ equipped with a partial binary operation $\cdot : P \times P \rightharpoonup P$ (equivalently, a function $\mathrm{mul} : P \to P \to \mathrm{Option}\,P$).

For any index set $I$, the **full pargoid of matrix units** $M(I)$ has carrier $I \times I$ (representing the nonzero matrix units $E_{i,j}$ in $M_I(R)$ for any nontrivial unital ring $R$, or equivalently the nonzero elements of the combinatorial Brandt semigroup $B(I) = (I \times I) \cup \{0\}$) and partial multiplication

$$
E_{i,j} \cdot E_{k,l} =
\begin{cases}
E_{i,l} & \text{if } j = k, \\
\text{undefined} & \text{if } j \neq k.
\end{cases}
$$

A pargoid $P$ is a **pargoid of matrix units** (isomorphic to an induced subpargoid of $M(I)$) if there exist a set $I$ and a map $f : P \to I \times I$, written $f(a) = (L(a), R(a))$, satisfying:
- **Injectivity**: $f(a) = f(b) \implies a = b$.
- **Homomorphism**: $a \cdot b = c \implies R(a) = L(b) \land L(c) = L(a) \land R(c) = R(b)$.
- **Strongness (reflection)**: $R(a) = L(b) \land L(c) = L(a) \land R(c) = R(b) \implies a \cdot b = c$.

If only Injectivity and Homomorphism hold, $P$ is called **weakly representable** as matrix units. If $f$ is additionally surjective onto $I \times I$, then $P$ is a **full pargoid of matrix units**.

### 3.2. Theorem 1: Intrinsic Endpoint-Equivalence Characterization

Given any pargoid $P$, form the set of formal endpoints $V(P) = \{L_a, R_a : a \in P\} \cong P \sqcup P$. Let $\sim_P$ be the smallest equivalence relation on $V(P)$ such that whenever $a \cdot b = c$ is defined in $P$:

$$
R_a \sim_P L_b, \qquad L_c \sim_P L_a, \qquad R_c \sim_P R_b.
$$

Define the two intrinsic conditions:
- **(M1) Endpoint Separation**: for all $a, b \in P$,

$$
(L_a \sim_P L_b \;\land\; R_a \sim_P R_b) \implies a = b.
$$

- **(M2) Strong Closure**: for all $a, b, c \in P$,

$$
(R_a \sim_P L_b \;\land\; L_c \sim_P L_a \;\land\; R_c \sim_P R_b) \implies a \cdot b = c.
$$

**Theorem 1.** Let $P$ be any pargoid and let $I_P = V(P) / {\sim_P}$ with canonical map $\kappa_P(a) = ([L_a], [R_a])$.
1. $P$ is **weakly representable** as matrix units if and only if **(M1)** holds.
2. $P$ is a **(strong) pargoid of matrix units** if and only if **(M1)** and **(M2)** hold.
3. **Universal Property**: For any weak embedding $f : P \to M(J)$, there exists a unique map $g : I_P \to J$ such that $f(a) = (g([L_a]), g([R_a]))$ for all $a \in P$.

*Proof sketch.* Any weak embedding $f : P \to M(J)$ sends $\sim_P$-equivalent endpoints to equal elements of $J$ by induction on the derivation of $\sim_P$, yielding necessity of (M1) (and of (M2) when $f$ is strong) as well as existence and uniqueness of the induced quotient map $g : I_P \to J$. Conversely, if (M1) holds, $\kappa_P : P \to M(I_P)$ is an injective weak homomorphism; if (M2) also holds, $\kappa_P$ is a strong embedding. For finite pargoids $P$, checking (M1) and (M2) reduces to computing connected components of a graph on $2|P|$ vertices, giving a polynomial-time decision procedure.

### 3.3. Theorem 2: Full Pargoids of Matrix Units

Define the **fullness conditions** $\mathrm{Full}(P)$:
1. $\forall a \in P,\; \exists e \in P,\; e \cdot a = a$ (left local units),
2. $\forall a \in P,\; \exists f \in P,\; a \cdot f = a$ (right local units),
3. $\forall a, b \in P,\; \exists x \in P,\; (a \cdot x \text{ is defined}) \land (x \cdot b \text{ is defined})$ (connectivity).

**Theorem 2.** A pargoid $P$ is isomorphic to the full pargoid of matrix units $M(I)$ for some set $I$ if and only if $P$ satisfies **(M1)**, **(M2)**, and $\mathrm{Full}(P)$.

*Proof sketch.* Necessity is immediate using $e = E_{i,i}$, $f = E_{j,j}$, and $x = E_{j,k}$ for $a = E_{i,j}$ and $b = E_{k,l}$. Conversely, given $[x_i], [x_j] \in I_P$, left and right local units yield elements $u, v \in P$ with $[R_u] = [x_i]$ and $[L_v] = [x_j]$; connectivity then produces $x \in P$ with $u \cdot x$ and $x \cdot v$ defined, forcing $\kappa_P(x) = ([x_i], [x_j])$.

### 3.4. Theorem 3: Explicit Finite Counterexample Family $P_n$

For each integer $n \ge 1$, define the finite pargoid $P_n$ of cardinality $2n + 4$ on the elements

$$
\{x_0, x_1, \dots, x_n\} \;\cup\; \{y_0, y_1, \dots, y_{n-1}\} \;\cup\; \{u, u', w\}
$$

with exactly $n + 2$ defined products:

$$
x_k \cdot y_k = x_{k+1} \quad (0 \le k < n), \qquad u \cdot x_0 = w, \qquad u' \cdot x_n = w.
$$

**Theorem 3.**
1. For every $n \ge 1$, $P_n$ is **not** weakly representable (and hence not strongly representable) as a pargoid of matrix units: $u \cdot x_0 = w$ and $u' \cdot x_n = w$ give $L_u \sim L_w \sim L_{u'}$, while the chain $x_k \cdot y_k = x_{k+1}$ gives

$$
R_u \sim L_{x_0} \sim L_{x_1} \sim \dots \sim L_{x_n} \sim R_{u'},
$$

violating (M1) since $u \neq u'$.
2. For every $n \ge 3$ and every $j \in \{0, \dots, n-1\}$, the induced subpargoid $P_n \setminus \{y_j\}$ **is** a (strong) pargoid of matrix units, via the explicit strong embedding into $M(\{A, B, C\} \sqcup \mathbb{Z}/n\mathbb{Z})$ (index set of size $n + 3$):

$$
u \mapsto (C, A), \quad u' \mapsto (C, B), \quad w \mapsto (C, D_0),
$$

$$
x_k \mapsto
\begin{cases}
(A, D_{k \bmod n}) & \text{if } k \le j, \\
(B, D_{k \bmod n}) & \text{if } k > j,
\end{cases}
\qquad
y_k \mapsto (D_k, D_{(k+1) \bmod n}) \quad (k \neq j).
$$

### 3.5. Theorem 4: First-Order Non-Finite Axiomatizability

Because (M1) and (M2) quantify over equivalence chains of arbitrary finite length in $\sim_P$, they correspond to an infinite recursive set of universal Horn sentences in the relational signature $\{R\}$ where $R(a, b, c) \iff a \cdot b = c$.

**Theorem 4.** Neither the class of (strong) pargoids of matrix units nor the class of weakly representable pargoids of matrix units is finitely axiomatizable in first-order logic.

*Proof sketch.*
1. Using Zorn's Lemma on cofinite filters on $\mathbb{N}$ (proved directly from `Classical.choice`), there exists a non-principal ultrafilter $\mathcal{U}$ on $\mathbb{N}$.
2. Form the ultraproduct $P^* = \prod_{\mathcal{U}} P_{n+3}$. By Łoś's Theorem, if a class $\mathcal{C}$ were defined by a finite list $\Phi$ of first-order sentences and $\forall n,\; P_{n+3} \notin \mathcal{C}$, then a single sentence $\varphi \in \Phi$ would fail on a $\mathcal{U}$-large set of indices, whence $P^* \notin \mathcal{C}$.
3. However, $P^*$ **is** a strong pargoid of matrix units! Define a sequence $k : \mathbb{N} \to \mathbb{N}$ to be *left-finite* ($\mathrm{LeftFin}(k)$) if there exists a standard constant $C \in \mathbb{N}$ such that $\{n : k(n) = C\} \in \mathcal{U}$. Because $\mathcal{U}$ is non-principal:
   - $\mathrm{LeftFin}(0)$ holds, whereas $\neg \mathrm{LeftFin}(n \mapsto n + 3)$, and
   - $\mathrm{LeftFin}(k) \iff \mathrm{LeftFin}(k + 1)$.

   Thus the cut $\mathrm{LeftFin}$ separates $R_{[u]}$ from $R_{[u']}$ inside $P^{\ast}$ while remaining invariant under every step $[x_k] \cdot [y_k] = [x_{k+1}]$, giving an explicit strong embedding of $P^{\ast}$ into $M(\{A, B, C\} \sqcup \prod_{\mathcal{U}} \mathbb{Z}/(n+3)\mathbb{Z})$.

---

## 4. Lean 4 Formalization Map (`LyapinMatrixUnits.lean`)

- **File**: `LyapinMatrixUnits.lean` (1,683 lines, pure Lean 4 `v4.36.0` core `Init`, zero external dependencies, zero warnings).
- **Verification command**: `lean LyapinMatrixUnits.lean` exits with code `0`.

| Lean 4 Theorem | Mathematical Result | Axioms Reported by `#print axioms` |
|---|---|---|
| `weak_matrix_unit_iff_M1` | Theorem 1a: weak representability $\iff$ (M1) | `propext`, `Quot.sound` |
| `matrix_unit_iff_M1_M2` | Theorem 1b: strong pargoid of matrix units $\iff$ (M1) $\land$ (M2) | `propext`, `Quot.sound` |
| `universal_index_set` | Theorem 1c: universal property of `CanonIndex P` | `propext`, `Quot.sound` |
| `full_matrix_unit_iff` | Theorem 2: full pargoid $M(I)$ $\iff$ (M1) $\land$ (M2) $\land$ `FullAxioms` | `propext`, `Quot.sound` |
| `Pn_not_weak_matrix_unit` | Theorem 3a: $P_n$ is not weakly representable | `propext`, `Quot.sound` |
| `Pn_drop_yj_is_matrix_unit` | Theorem 3b: $P_n \setminus \{y_j\}$ strongly embeds in $M(\mathrm{Fin}\,(n+3))$ | `propext`, `Classical.choice`, `Quot.sound` |
| `exists_nonprincipal_ultrafilter` | Existence of non-principal ultrafilter on $\mathbb{N}$ via Zorn's Lemma | `propext`, `Classical.choice`, `Quot.sound` |
| `los_theorem` | Łoś's Theorem for first-order logic of pargoids | `propext`, `Classical.choice`, `Quot.sound` |
| `ultraproduct_Pn_is_matrix_unit` | Theorem 4a: $\prod_{\mathcal{U}} P_{n+3}$ is a strong pargoid of matrix units | `propext`, `Classical.choice`, `Quot.sound` |
| `matrix_unit_not_finitely_axiomatizable` | Theorem 4b: strong matrix-unit pargoids are not finitely axiomatizable | `propext`, `Classical.choice`, `Quot.sound` |
| `weak_matrix_unit_not_finitely_axiomatizable` | Theorem 4c: weak matrix-unit pargoids are not finitely axiomatizable | `propext`, `Classical.choice`, `Quot.sound` |

---

## 5. Independent Python Verification (`verify_all.py`)

Running `python verify_all.py` executes:
1. Exhaustive verification of Theorem 1 on all $3^4 = 81$ pargoids of size 2 against brute-force embedding search.
2. Randomized verification of Theorem 1 on 500 pargoids of sizes 3 and 4.
3. Verification of Theorem 2 on full pargoids $M(\mathrm{Fin}\,k)$ for $k = 1, 2, 3, 4$.
4. Verification of Theorem 3 on $P_n$ for $n = 3, \dots, 15$ (every $P_n$ fails (M1), and every drop $P_n \setminus \{y_j\}$ passes (M1), (M2), and explicit `dropEmbed` strong embedding).
5. Automated source-hygiene checks on `LyapinMatrixUnits.lean` and `REPORT.md`.

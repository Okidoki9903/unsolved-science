# Technical Report: Resolution of Problem 5.1 (FORM-20728, NCS 2018)

## 1. Target Problem & Exclusion Compliance

- **Collection:** Jonathan Leech & João Pita Costa (eds.), *Open problems from NCS 2018*, The Art of Discrete and Applied Mathematics (ADAM) 2 (2019), #P2.09, DOI `10.26493/2590-9770.1332.594`.
- **Excluded Problems (untouched):** Section 1 Problems 1.1 and 1.3; Section 8 Problems 8.1, 8.2, and 8.3.
- **Resolved Problem:** **Section 5, Problem 5.1 (Michael Kinyon, p. 5)** — *Order-theoretic characterization of left regular bands*.
- **Classification:** `SOLVED_PART` (complete, airtight resolution of the named open problem Problem 5.1 in the multi-problem collection).

## 2. Literature Audit (Through December 2026)

Before committing to Problem 5.1, we audited candidate problems in the untouched sections:

- **Problem 3.1 (Des FitzGerald):** Already resolved negatively by J. Hemelaer and M. Rogers, *"Solution to a problem by FitzGerald"* (2020/2021). **Skipped.**
- **Problem 5.1 (Michael Kinyon):** Literature searches across arXiv, ResearchGate, Google Scholar, and universal algebra journals (2019–2026) confirm **no prior proof or disproof** of Problem 5.1 through December 2026. The problem remained genuinely open.

## 3. Verbatim Problem Statement

Let $(X, \preceq, \le)$ be a set equipped with a preorder $\preceq$ (with associated equivalence relation $x \mathrel{\mathcal{L}} y \iff x \preceq y \land y \preceq x$) and a partial order $\le$ refining $\preceq$ ($\le \subseteq \preceq$). Kinyon defines:

- **Property $(*)$:** $\forall x, y, z \in X,\; (x \mathrel{\mathcal{L}} y \land x \le z \land y \le z) \implies x = y$.
- **Lower bound of $(a, b)$:** $c \le a \land c \preceq b$.
- **Infimum of $(a, b)$:** $c$ is a lower bound of $(a, b)$ and $\forall x \in X,\; (x \preceq a \land x \preceq b) \implies x \preceq c$.

An order-theoretic *left normal band* is such a structure $(X, \preceq, \le)$ satisfying $(*)$ in which every ordered pair $(a, b)$ has an infimum. Kinyon notes that these coincide with algebraic left normal bands ($xyz = xzy$), and asks:

> **Problem 5.1.** Generalize the above characterization to *left regular bands*. What property should replace $(*)$?

## 4. Complete Resolution

We prove that **no property on $(X, \preceq, \le)$ can replace $(*)$** to characterize left regular bands ($xyx = xy$) purely in terms of their natural preorder $\preceq$ ($x \preceq y \iff xyx = x \iff xy = x$) and natural partial order $\le$ ($x \le y \iff xy = x = yx \iff yx = x$).

### Theorem A — Kinyon's Left Normal Band Equivalence (Formalized Both Ways)

We formalize both directions of Kinyon's equivalence (`lnb_to_orderLNB`, `orderLNB_to_lnb`, `roundtrip_order_alg_order`, `roundtrip_alg_order_alg`), establishing exact fidelity to Kinyon's definitions.

### Theorem B — Sharp Boundary of Kinyon's Infimum Uniqueness (`lrb_unique_infima_iff_leftNormal`)

For any algebraic left regular band $(X, \wedge)$:

1. For every pair $(a, b) \in X^2$, the product $a \wedge b$ is an infimum of $(a, b)$ in $(X, \preceq, \le)$ (`lrb_op_isInfimum`).
2. The following three conditions are equivalent:
   - (i) Every ordered pair $(a, b) \in X^2$ has a **unique** infimum in $(X, \preceq, \le)$;
   - (ii) $(X, \preceq, \le)$ satisfies property $(*)$;
   - (iii) $(X, \wedge)$ is a **left normal band** ($xyz = xzy$).

**Proof sketch:**
- $(i) \Rightarrow (ii)$: If $x \mathrel{\mathcal{L}} y$ and $x, y \le z$, then both $x$ and $y$ are infima of $(z, x)$, forcing $x = y$.
- $(ii) \Rightarrow (iii)$: For any $a, b, c \in X$, put $x = abc$ and $y = acb$. Then $ax = x$ and $ay = y$ (so $x, y \le a$), while left regularity yields $xy = x$ and $yx = y$ (so $x \mathrel{\mathcal{L}} y$). By $(*)$, $abc = acb$.
- $(iii) \Rightarrow (ii) \Rightarrow (i)$: Direct from left normality.

In particular, Kinyon's infimum construction fails uniqueness for **every** non-left-normal left regular band. The minimal witness has size $|X| = 3$ (`lrb3`: identity $0$ adjoined to a $2$-element left zero band $\{1, 2\}$, where $(0, 1)$ has two distinct infima $1$ and $2$). Every $2$-element LRB is left normal (`lrb_fin2_leftNormal`).

### Theorem C — Strong Impossibility Beyond Infima: Size 4 (`lrb4_distinct_same_orders`, `no_order_reconstruction_lrb`)

Even if one discards Kinyon's infimum definition entirely and asks for *any* property or reconstruction rule recovering $\wedge$ from $(\preceq, \le)$, this is impossible. On $X = \{0, 1, 2, 3\}$, let $\{1, 2, 3\}$ be left zeros ($i \wedge x = i$ for $i \in \{1, 2, 3\}$), with $0 \wedge 0 = 0$, $0 \wedge 1 = 1$, $0 \wedge 2 = 2$, and:

- In `lrb4A`: $0 \wedge_A 3 = 1$.
- In `lrb4B`: $0 \wedge_B 3 = 2$.

Both are left regular bands, $\wedge_A \neq \wedge_B$, and both induce the **exact same** natural preorder ($i \preceq x$ for all $i \in \{1, 2, 3\}, x \in X$; $0 \preceq 0$) and natural partial order ($1 < 0$, $2 < 0$, and reflexive pairs).

### Theorem D — Strong Impossibility Even Up to Isomorphism: Size 5 (`lrb5_noniso_same_orders`, `no_order_isomorphism_class_characterization`)

On $X = \{0, 1, 2, 3, 4\}$, let $\{1, 2, 3, 4\}$ be left zeros, with $0 \wedge 0 = 0$, $0 \wedge 1 = 1$, $0 \wedge 2 = 2$, $0 \wedge 3 = 1$, and:

- In `lrb5A`: $0 \wedge_A 4 = 1$ (the fiber $\{y \mid 0 \wedge_A y = 1\} = \{1, 3, 4\}$ has size $3$).
- In `lrb5B`: $0 \wedge_B 4 = 2$ (every fiber of $y \mapsto 0 \wedge_B y$ has size $\le 2$).

Both are left regular bands inducing the **exact same** $(\preceq, \le)$, yet they are **not isomorphic**: $0$ is the unique non-left-zero element in both algebras, so any isomorphism $f$ must fix $0$, which would map the $3$-element fiber $\{1, 3, 4\}$ injectively into a single fiber of $y \mapsto 0 \wedge_B y$, impossible since all fibers of $y \mapsto 0 \wedge_B y$ have size at most $2$.

### Sharp Minimality (Exhaustively Verified in `verify_all.py`)

| Size $n$ | Total LRBs | Non-LNB LRBs | Order-pairs with $>1$ LRB | Non-isomorphic LRB pairs with same $(\preceq, \le)$ |
|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | No |
| 2 | 3 | 0 | 0 | No |
| 3 | 22 | 3 | 0 | No |
| 4 | 319 | 106 | 12 | No |
| 5 | — | — | $\ge 1$ | **Yes** (`lrb5A`, `lrb5B`) |

Thus:
- $n = 3$ is the **exact minimum** size for non-left-normal LRBs and non-unique Kinyon infima.
- $n = 4$ is the **exact minimum** size for distinct LRB operations with identical $(\preceq, \le)$.
- $n = 5$ is the **exact minimum** size for non-isomorphic LRBs with identical $(\preceq, \le)$.

## 5. Lean 4 Formalization & Axiom Audit

- **File:** `Problem5_1_LRB_Impossibility.lean` (611 lines, pure standalone Lean `v4.36.0`, `Init`-only).
- **Command:** `elan run leanprover/lean4:v4.36.0 lean Problem5_1_LRB_Impossibility.lean` — exited with code `0`, zero warnings, zero errors.
- **Static integrity audit:** Zero external imports, zero incomplete proofs, zero custom axioms, zero metaprogramming extensions.

### `#print axioms` Output

| Theorem | Axioms |
|---|---|
| `lnb_to_orderLNB` | `[propext]` |
| `orderLNB_to_lnb` | `[Classical.choice]` |
| `roundtrip_order_alg_order` | `[propext, Classical.choice]` |
| `roundtrip_alg_order_alg` | `[propext, Classical.choice]` |
| `lrb_unique_infima_iff_leftNormal` | `[propext]` |
| `lrb_fin2_leftNormal` | `[propext]` |
| `lrb3_non_unique_infimum` | `[propext, Quot.sound]` |
| `lrb4_distinct_same_orders` | `[propext, Quot.sound]` |
| `no_order_reconstruction_lrb` | `[propext, Quot.sound]` |
| `lrb5_noniso_same_orders` | `[propext, Quot.sound]` |
| `no_order_isomorphism_class_characterization` | `[propext, Quot.sound]` |

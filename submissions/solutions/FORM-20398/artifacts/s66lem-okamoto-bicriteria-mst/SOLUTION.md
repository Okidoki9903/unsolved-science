# An $O^*(1.7765^{|E|})$ Exact Algorithm for Yoshio Okamoto's Bicriteria Minimum-Cost Spanning Tree Problem (`FORM-20398`), Below the Spanning-Tree Enumeration Barrier

## 1. Target Problem & Verbatim Primary Source

- **Catalog ID:** `FORM-20398` (`unsolvedscience.org` / `Okidoki9903/unsolved-science`, umbrella entry for the Dagstuhl Seminar 08431 open-problem collection; this submission specifically addresses **Yoshio Okamoto's Bicriteria Minimum-Cost Spanning Tree sub-problem** on p. 7)
- **Primary Source:** Fedor V. Fomin, Petteri Kaski, Mikko Koivisto, Łukasz Kowalik, Dieter Kratsch, Yoshio Okamoto, Johan van Rooij, and Ryan Williams, *Open Problems — Moderately Exponential Time Algorithms (Dagstuhl Seminar 08431)*, Dagstuhl Seminar Proceedings 08431, Schloss Dagstuhl — Leibniz-Zentrum für Informatik, 2008, DOI: `10.4230/DagSemProc.08431.3`, p. 7.
- **Direct PDF:** `https://drops.dagstuhl.de/storage/16dagstuhl-seminar-proceedings/dsp-vol08431/DagSemProc.08431.3/DagSemProc.08431.3.pdf`
- **Problem Author:** Yoshio Okamoto

### Verbatim Problem Statement (Dagstuhl Seminar Proceedings 08431, p. 7)

> **Bicriteria Minimum-Cost Spanning Tree Problem.**
> - **Input:** A connected undirected graph $G = (V, E)$, two non-negative edge costs $c_1, c_2 : E \to \mathbb{R}$, and two non-negative real numbers $b_1, b_2 \in \mathbb{R}$.
> - **Output:** Yes if there exists a spanning tree $T$ of $G$ such that $\sum_{e \in T} c_1(e) \le b_1$ and $\sum_{e \in T} c_2(e) \le b_2$; No otherwise.
> - **Question:** Devise an algorithm for the problem above running in $O^*(c^{|E|})$ with $c < 2$.
> - **Remark:** The problem itself is known to be NP-complete (via the reduction of the partition problem) [P. Camerini, G. Galbiati, and F. Maffioli, in *Theory of Algorithms*, North-Holland, Amsterdam]. There are a pseudo-polynomial-time algorithm using the idea from Barahona and Pulleyblank [*Disc. Appl. Math.* 1987], and a polynomial-time approximation scheme by Goemans and Ravi [*SWAT* 1996] (for the definition of a polynomial-time approximation scheme for bicriteria problems, see their paper). As far as I know, the problem has not been studied in the context of moderately exponential-time algorithms. We only know the trivial algorithm that enumerates all spanning trees of a given graph.

*(Here $O^*(f(|E|))$ suppresses factors polynomial in $|V| + |E|$, following standard exact exponential-time algorithm notation.)*

---

## 2. Main Results

**Relation to Recent Prior Art (`Majchrzak 2026`):** On 2026-11-24 (v2 Lean-formalized 2026-11-25), F. Majchrzak (*Spanning Trees per Edge: A Sharp Bound and a Question of Kenyon*, Zenodo `10.5281/zenodo.24504455` / `24523144`) proved the sharp universal upper bound $\tau(G) < (27/8)^{|E|/2} \approx 1.83712^{|E|}$ for every multigraph $G$. Although Majchrzak's deposit does not mention Okamoto's problem, combining it with standard polynomial-delay, polynomial-space spanning-tree enumeration (Gabow–Myers / Kapoor–Ramesh) already implies an $O^*(1.8372^{|E|})$ polynomial-space algorithm for Okamoto's $c < 2$ question.

Our main result (**Theorem 1**) directly solves Okamoto's Bicriteria Minimum-Cost Spanning Tree problem in deterministic time **$O^*(1.7765^{|E|})$** (using exponential space), breaking below the sharp spanning-tree enumeration barrier $\sup_G \tau(G)^{1/|E|} = \sqrt{27/8} \approx 1.83712$ (attained asymptotically by $4$-regular high-girth graphs, and also below the $5$-regular asymptotic rate $\approx 1.80984$, McKay 1983).

### Theorem 1 (Breaking Below the Spanning-Tree Enumeration Barrier)
There exists a deterministic exact algorithm (using exponential space $O^*(1.7765^{|E|})$) that, given any connected undirected multigraph $G = (V, E)$ with $m = |E|$ edges, arbitrary real edge costs $c_1, c_2 : E \to \mathbb{R}$, and real thresholds $b_1, b_2 \in \mathbb{R}$, decides whether $G$ contains a spanning tree $T$ satisfying $\sum_{e \in T} c_1(e) \le b_1$ and $\sum_{e \in T} c_2(e) \le b_2$ — and constructs such a spanning tree (or minimizes $\sum_{e \in T} c_1(e)$ subject to $\sum_{e \in T} c_2(e) \le b_2$) — in time
$$O^*\!\left(1.7765^{|E|}\right).$$

### Proposition 6.1 (Elementary Alternative Bound $\tau(G) \le 1.9178^{|E|}$)
As a secondary, self-contained illustration of the same unified branching recursion (Section 6), a linear-tail Measure-and-Conquer potential yields the elementary bound $\tau(G) \le 1.9178^{|E|}$ for every connected loop-free multigraph. This bound and its polynomial-space enumeration corollary $O^*(1.9178^{|E|})$ are strictly weaker than Majchrzak's sharp bound $\tau(G) < (27/8)^{|E|/2} \approx 1.83712^{|E|}$ (which yields $O^*(1.8372^{|E|})$ in polynomial space via Gabow–Myers / Kapoor–Ramesh) and are retained only as a self-contained elementary proof.

### Why Classical Spanning-Tree Bounds Collide at $2^{|E|}$
Both elementary universal bounds on $\tau(G)$ fail to break $2^{|E|}$:
1. The subset bound $\tau(G) \le \binom{m}{n-1}$ reaches $\Theta(m^{-1/2} 2^m)$ whenever $m = 2(n - 1)$ (e.g., $4$-regular graphs).
2. Grimmett's bound $\tau(G) \le \frac{1}{n}\left(\frac{2m}{n-1}\right)^{n-1}$ reaches $\Theta(n^{-1} 2^m)$ at $m = 2(n-1)$ and exceeds $2^m$ for sparser graphs (peaking at $(e^{2/e})^m \approx 2.0871^m$ when $(n-1)/m = 2/e$).

Moreover, even knowing the sharp asymptotic spanning-tree count of $d$-regular high-girth graphs (McKay, 1983),
$$c_{\mathrm{McKay}}(d) = \left(\frac{(d-1)^{d-1}}{(d^2 - 2d)^{d/2 - 1}}\right)^{2/d},$$
yields $c_{\mathrm{McKay}}(3) \approx 1.74716$, $c_{\mathrm{McKay}}(4) = \sqrt{27/8} \approx 1.83712$, $c_{\mathrm{McKay}}(5) \approx 1.80984$, and $c_{\mathrm{McKay}}(6) \approx 1.75715$. Any algorithm that enumerates all spanning trees requires $\Omega(1.83711^{|E|})$ time on $4$-regular high-girth graphs. Theorem 1 strictly beats $c_{\mathrm{McKay}}(4)$ and $c_{\mathrm{McKay}}(5)$ simultaneously by avoiding explicit enumeration of spanning-tree leaves and parallel-bundle choices, resolving them instead through balanced Horowitz–Sahni meet-in-the-middle 2D dominance sweeps coupled to a split-potential Kirchhoff–Hadamard Measure-and-Conquer analysis.

---

## 3. Seven-Layer Prior-Art Clearance Audit

| Layer | Scope Checked | Queries / Sources Inspected | Findings & Attribution |
| :--- | :--- | :--- | :--- |
| **1. Local Git Branches** | `D:\conjectures_tmp\unsolved-science-fork`, `C:\Users\s6lem\.t3\projects\conjectures` | `git branch -a` in both repositories (77 existing IDs scanned) | **Clear.** Zero branches touch `FORM-20398`, Dagstuhl 08431, Okamoto, or Bicriteria MST. |
| **2. GitHub PRs (`Okidoki9903/unsolved-science`)** | Open & closed PRs by ID, author, and keywords | `gh api search/issues` for `FORM-20398`, `Okamoto`, `Bicriteria`, `08431` | **Okamoto sub-problem untouched.** `FORM-20398` is the Dagstuhl 08431 collection (catalog statement marked missing): PR `#1809` submits a solution to a different sub-problem (edge-colorings), and PRs `#3109`, `#3500` are spec audits. Zero PRs address Okamoto's Bicriteria MST sub-problem. |
| **3. Verbatim Primary Source** | Dagstuhl Seminar Proceedings 08431 (2008) | Downloaded and inspected `DagSemProc.08431.3.pdf` directly from `drops.dagstuhl.de` (pp. 1–8) | **Verified verbatim.** Exact input, output, $O^*(c^{|E|})$ ($c < 2$) question, and references on p. 7 confirmed. |
| **4. Literature Search (2000–2026)** | arXiv, DBLP, zbMATH Open API, web search | Queries for Bicriteria / Constrained MST exact exponential algorithms and spanning-tree edge-count bounds | Prior work covers NP-completeness (Camerini–Galbiati–Maffioli 1989), pseudo-polynomial algorithms (Barahona–Pulleyblank 1987), PTAS (Goemans–Ravi 1996), $\{0, 1\}$-length constrained MST (Yao–Guo, *J. Comb. Optim.* 2022), regular-graph asymptotics (McKay 1983), and degree-sequence bounds (Grimmett 1976; Kostochka 1995). No prior direct exact algorithm beats $O^*(2^{|E|})$ or the enumeration barrier $\sqrt{27/8}^{|E|}$ for general real-cost Bicriteria MST. |
| **5. DataCite Zenodo Check** | `api.datacite.org/dois?prefix=10.5281` | Queried bicriteria MST and spanning-trees-per-edge bounds | **Prior art credited:** F. Majchrzak (*Spanning Trees per Edge: A Sharp Bound and a Question of Kenyon*, Zenodo `10.5281/zenodo.24504455` [2026-11-24] / `24523144` [2026-11-25], Lean-formalized) proves the sharp bound $\tau(G) < (27/8)^{|E|/2} \approx 1.83712^{|E|}$ for all multigraphs, which implicitly gives $O^*(1.8372^{|E|})$ in polynomial space via standard spanning-tree enumeration (and strictly supersedes Proposition 6.1). Theorem 1 improves strictly below this sharp enumeration barrier to $O^*(1.7765^{|E|})$. |
| **6. Separation of Prior Work vs. New Results** | Explicit attribution | Known tools & prior art credited: Majchrzak (2026, sharp $\tau(G) < (27/8)^{|E|/2}$ bound implicitly answering $c < 2$ via enumeration), Kirchhoff's Matrix-Tree Theorem, PSD Hadamard inequality, Bareiss elimination, Horowitz–Sahni meet-in-the-middle, Measure-and-Conquer (Fomin–Grandoni–Kratsch), McKay (1983). | **New contribution (Theorem 1):** Unified minimum-degree vertex branching with deferred leaf/bundle stacks + balanced Horowitz–Sahni 2D dominance sweeps + split-potential ($W_1, W_2$) logarithmic-tail Kirchhoff–Hadamard Measure-and-Conquer, achieving deterministic $O^*(1.7765^{|E|})$ time (exponential space) — strictly below the sharp spanning-tree enumeration barrier $\sqrt{27/8} \approx 1.83712$. (Proposition 6.1 is an elementary alternative bound weaker than Majchrzak 2026.) |
| **7. Independent Computational Verification** | Edge cases, multigraph contractions, self-loops, disconnected branches, analytic tail bounds, 50-digit verification | Checked all edge cases ($n = 1, 2$, bridges, $t = 1$ parallel bundles, contraction self-loops, pruned disconnected calls, analytic tail monotonicity for $a_i \ge M_S$); verified all 8,341 configurations in 50-digit `Decimal` arithmetic plus 113 end-to-end instances vs. brute force in [`verify.py`](verify.py). | All inequalities hold with strict margin ($\le 0.9989 < 1$). |

---

## 4. Preliminaries and Core Structural Lemmas

Throughout, a *multigraph* $G = (V, E)$ may have parallel edges between distinct vertices; self-loops can never appear in any spanning tree and are always removed immediately whenever formed. Let $\mathcal{T}(G)$ denote the set of spanning trees of $G$, and $\tau(G) = |\mathcal{T}(G)|$. For a vertex $v \in V(G)$, let $E_G(v)$ be the set of edges incident to $v$, $\deg_G(v) = |E_G(v)|$, and $\delta(G) = \min_{v \in V(G)} \deg_G(v)$.

### Lemma 1 (Kirchhoff–Hadamard Bound for Loop-Free Multigraphs)
Let $G = (V, E)$ be a connected loop-free multigraph on $n \ge 1$ vertices. Then
$$\tau(G) \le \prod_{v \in V} \max(1, \deg_G(v)).$$
In particular, if $n \ge 2$, then
$$\log_2 \tau(G) \le \sum_{v \in V} \log_2(\deg_G(v)), \qquad \log_2 \sqrt{\tau(G)} \le \sum_{v \in V} \tfrac{1}{2}\log_2(\deg_G(v)).$$

**Proof.** If $n = 1$, then $\tau(G) = 1$ and the product is $1$. Assume $n \ge 2$. Let $L \in \mathbb{Z}^{n \times n}$ be the combinatorial Laplacian of $G$, with diagonal entries $L_{vv} = \deg_G(v)$ and off-diagonal entries $L_{uv} = -m_{uv}$, where $m_{uv}$ is the number of parallel edges between $u$ and $v$. Orienting each edge arbitrarily gives the vertex-edge incidence matrix $B \in \{-1, 0, 1\}^{n \times |E|}$ satisfying $L = B B^\top$. By Kirchhoff's Matrix-Tree Theorem (via Cauchy–Binet applied to the reduced incidence matrix $B'$ obtained by deleting row $n$), the principal minor $L' = B' (B')^\top \in \mathbb{Z}^{(n-1)\times(n-1)}$ satisfies $\tau(G) = \det(L')$.

For every nonzero vector $y \in \mathbb{R}^{n-1}$, writing $x = (y, 0)^\top \in \mathbb{R}^n$, we have
$$y^\top L' y = x^\top L x = \sum_{e = uv \in E} (x_u - x_v)^2 > 0$$
because $G$ is connected and $x_n = 0$ while $y \neq 0$. Thus $L'$ is symmetric positive definite and admits a Cholesky factorization $L' = R^\top R$ with upper-triangular $R$ having positive diagonal entries $R_{ii} > 0$. Consequently,
$$\tau(G) = \det(L') = \prod_{i=1}^{n-1} R_{ii}^2 \le \prod_{i=1}^{n-1} \sum_{j=1}^i R_{ji}^2 = \prod_{i=1}^{n-1} L'_{ii} = \prod_{i=1}^{n-1} \deg_G(v_i) \le \prod_{i=1}^{n} \deg_G(v_i),$$
where the final inequality uses $\deg_G(v_n) \ge 1$ (since $G$ is connected and $n \ge 2$). Taking $\log_2$ (and dividing by $2$) yields the stated logarithmic bounds. $\square$

---

### Lemma 2 (Exact Weight-Additive Spanning-Tree Partition Bijection)
Let $G = (V, E)$ be a connected loop-free multigraph with $|V| \ge 2$, and let $v \in V$ be any vertex of degree $d = \deg_G(v) \ge 1$. Let $u_1, \dots, u_t$ be the distinct neighbors of $v$ in $G$, and for each $i \in \{1, \dots, t\}$ let $E_i = E_G(v, u_i)$ be the bundle of $m_i = |E_i| \ge 1$ parallel edges between $v$ and $u_i$, so $\sum_{i=1}^t m_i = d$ and $E_G(v) = \bigsqcup_{i=1}^t E_i$.

1. **Bridge ($d = 1$):** Letting $E_G(v) = \{e\}$, the map $T \mapsto T \setminus \{e\}$ is a bijection $\mathcal{T}(G) \to \mathcal{T}(G / e)$ with $c_r(T) = c_r(T \setminus \{e\}) + c_r(e)$ for $r \in \{1, 2\}$.
2. **Single neighbor ($d \ge 2, t = 1$):** The map $T \mapsto (T \setminus E_G(v),\; e_T)$, where $\{e_T\} = T \cap E_G(v)$, is a bijection
   $$\mathcal{T}(G) \;\xrightarrow{\;\sim\;}\; \mathcal{T}(G - v) \times E_G(v)$$
   satisfying $c_r(T) = c_r(T \setminus E_G(v)) + c_r(e_T)$ for $r \in \{1, 2\}$.
3. **Multiple neighbors ($d \ge 2, t \ge 2$):** For each subset $I \subseteq \{1, \dots, t\}$ with $|I| \ge 2$, let $G_I$ be the loop-free multigraph obtained from $G$ by deleting $E_G(v)$, identifying the vertices $\{v\} \cup \{u_i : i \in I\}$ into a single vertex $w_I$, and deleting all resulting self-loops at $w_I$. Then $\mathcal{T}(G)$ decomposes as the disjoint union
   $$\mathcal{T}(G) \;=\; \mathcal{T}_{\mathrm{leaf}}(G, v) \;\sqcup\; \bigsqcup_{\substack{I \subseteq \{1,\dots,t\} \\ |I| \ge 2}} \mathcal{T}_I(G, v),$$
   together with weight-additive bijections:
   $$\mathcal{T}_{\mathrm{leaf}}(G, v) \;\xrightarrow{\;\sim\;}\; \mathcal{T}(G - v) \times E_G(v), \qquad \mathcal{T}_I(G, v) \;\xrightarrow{\;\sim\;}\; \mathcal{T}(G_I) \times \prod_{i \in I} E_i.$$
   *(If $G - v$ or $G_I$ is disconnected, its spanning-tree set is empty, matching the empty component of the partition.)*

**Proof.** Every $T \in \mathcal{T}(G)$ is connected and acyclic, so $F = T \cap E_G(v)$ satisfies $|F| \ge 1$ (since $|V| \ge 2$) and $|F \cap E_i| \le 1$ for every $i \in \{1, \dots, t\}$ (since any two parallel edges form a $2$-cycle).

- If $d = 1$, $F = \{e\}$ is forced and $T \setminus \{e\} \in \mathcal{T}(G / e)$, proving (1).
- If $d \ge 2$ and $t = 1$, then $1 \le |F| = |F \cap E_1| \le 1$, so $F = \{e_T\}$ for a unique $e_T \in E_G(v)$. Deleting the leaf $v$ gives $T' = T \setminus \{e_T\} \in \mathcal{T}(G - v)$. Conversely, for any $T' \in \mathcal{T}(G - v)$ and any $e \in E_G(v)$, $e$ attaches $v$ to $u_1 \in V(G - v)$, so $T' \cup \{e\} \in \mathcal{T}(G)$. This proves (2).
- If $d \ge 2$ and $t \ge 2$, partition $\mathcal{T}(G)$ by the set of neighbors $N_T(v) = \{u_i : T \cap E_i \neq \emptyset\}$ of $v$ in $T$.
  - **Case $|N_T(v)| = 1$ ($\mathcal{T}_{\mathrm{leaf}}(G, v)$):** Here $F = \{e_T\}$ for a unique $e_T \in E_G(v)$, so $v$ is a leaf of $T$. Hence $T' = T \setminus \{e_T\}$ spans $V \setminus \{v\}$ and is acyclic, i.e., $T' \in \mathcal{T}(G - v)$. Conversely, for any $T' \in \mathcal{T}(G - v)$ and any $e \in E_G(v)$, $T' \cup \{e\} \in \mathcal{T}_{\mathrm{leaf}}(G, v)$.
  - **Case $N_T(v) = \{u_i : i \in I\}$ with $|I| \ge 2$ ($\mathcal{T}_I(G, v)$):** Here $F = \{e_i : i \in I\}$ with a unique $e_i \in E_i$ for each $i \in I$. Notice that $F$ is a star spanning $S_I = \{v\} \cup \{u_i : i \in I\}$, hence a tree on $S_I$. For any edge set $T' \subseteq E(G) \setminus E_G(v)$, $T' \cup F$ is a spanning tree of $G$ if and only if $T'$ contains no edge with both endpoints in $S_I$ (which would close a cycle with $F$) and contracting the tree $F$ (i.e., identifying $S_I$ into $w_I$ and removing resulting self-loops) turns $T'$ into a spanning tree of $G_I$. Crucially, the contracted multigraph $G_I$ depends **only** on $I$, not on the specific edges $(e_i)_{i \in I} \in \prod_{i \in I} E_i$. Thus $(T', (e_i)_{i \in I}) \mapsto T' \cup \{e_i : i \in I\}$ is a weight-additive bijection $\mathcal{T}(G_I) \times \prod_{i \in I} E_i \xrightarrow{\sim} \mathcal{T}_I(G, v)$. $\square$

---

## 5. Algorithm and Proof of Theorem 1 ($O^*(1.7765^{|E|})$)

### 5.1 Algorithm Description (Cutoff $D_{\mathrm{stop}} = 6$)

Given a connected multigraph $G = (V, E)$, costs $c_1, c_2 : E \to \mathbb{R}$, and thresholds $b_1, b_2 \in \mathbb{R}$, we first remove all self-loops (which never belong to any spanning tree). The recursive procedure $\mathrm{Solve}(G, \mathcal{L}, C_1, C_2, F_{\mathrm{fixed}})$ takes:
- a loop-free multigraph $G$ on $n$ vertices,
- a list $\mathcal{L} = (E^{(1)}, \dots, E^{(\ell)})$ of deferred disjoint edge sets (each with $2 \le |E^{(j)}| \le D_{\mathrm{stop}} = 6$),
- accumulated costs $C_1, C_2 \in \mathbb{R}$ and fixed edge set $F_{\mathrm{fixed}}$ already committed to the tree.

It executes the following steps:
1. **Connectivity check:** If $G$ is disconnected, prune (return `False`).
2. **Base case ($\delta(G) \ge 7$ or $|V(G)| = 1$):** Call $\mathrm{SolveLeaf}(G, \mathcal{L}, C_1, C_2, F_{\mathrm{fixed}}, b_1, b_2)$ (Lemma 3 below).
3. **Reduction Rule 1 ($\delta(G) = 1$):** Pick a vertex $v$ of degree $1$ with unique incident edge $e = vu$. Recurse on $(G / e, \mathcal{L}, C_1 + c_1(e), C_2 + c_2(e), F_{\mathrm{fixed}} \cup \{e\})$.
4. **Unified Minimum-Degree Vertex Branching ($2 \le \delta(G) \le 6$):** Pick a vertex $v$ of minimum degree $d = \delta(G)$, with distinct neighbors $u_1, \dots, u_t$ and parallel bundles $E_1, \dots, E_t$ ($|E_i| = m_i$, $\sum_{i=1}^t m_i = d$).
   - **If $t = 1$:** Recurse on $(G - v, \mathcal{L} \cup (E_G(v),), C_1, C_2, F_{\mathrm{fixed}})$.
   - **If $t \ge 2$:**
     - **Leaf branch:** Recurse on $(G - v, \mathcal{L} \cup (E_G(v),), C_1, C_2, F_{\mathrm{fixed}})$.
     - **Non-leaf branches:** For every subset $I \subseteq \{1, \dots, t\}$ with $|I| \ge 2$, form $G_I$ (Lemma 2). For each $i \in I$: if $m_i = 1$ with $E_i = \{e_i\}$, add $e_i$ to $F_{\mathrm{fixed}}$ and $(c_1(e_i), c_2(e_i))$ to $(C_1, C_2)$; if $m_i \ge 2$, append $E_i$ to $\mathcal{L}$. Recurse on $(G_I, \mathcal{L}_I, C_{1,I}, C_{2,I}, F_{\mathrm{fixed},I})$.
   Return `True` (with witness tree) if any recursive call succeeds, else `False`.

*(To solve the constrained minimization problem $\min\{c_1(T) : c_2(T) \le b_2\}$, retain the global minimum $c_1$ across all leaves instead of stopping at the first feasible witness.)*

### 5.2 Correctness and Leaf Solver Complexity

#### Lemma 3 (Balanced Horowitz–Sahni Leaf Solver & Recursion Overhead)
Let $(G', \mathcal{L}, C_1, C_2, F_{\mathrm{fixed}})$ be a connected leaf node of the recursion tree, with $A = \tau(G') \ge 1$ and $B(\mathcal{L}) = \prod_{E \in \mathcal{L}} |E|$. Then $\mathrm{SolveLeaf}$ decides feasibility (and constructs a feasible spanning tree, or optimal $c_1$ subject to $c_2 \le b_2$) deterministically in time
$$O\!\left(\mathrm{poly}(m) \cdot \max\!\left(A,\; \sqrt{A \cdot B(\mathcal{L})}\right)\right) \;\le\; O\!\left(\mathrm{poly}(m) \cdot \left(A + \sqrt{A \cdot B(\mathcal{L})}\right)\right).$$
Moreover, the total number of internal and pruned (disconnected) calls in the entire recursion tree is $O(m \cdot T_1(G))$, where
$$T_1(G) = \sum_{\text{connected leaves } (G', \mathcal{L})} \tau(G'), \qquad T_2(G) = \sum_{\text{connected leaves } (G', \mathcal{L})} \sqrt{\tau(G') \cdot B(\mathcal{L})}.$$

**Proof.**
1. **Exactness:** By induction using Lemma 2, the set of all spanning trees $\mathcal{T}(G)$ of the input graph is partitioned disjointly across all connected leaves $(G', \mathcal{L}, C_1, C_2, F_{\mathrm{fixed}})$ into
   $$\mathcal{T}(G) = \bigsqcup_{\text{connected leaves}} \left\{ F_{\mathrm{fixed}} \cup T' \cup \{e_1, \dots, e_\ell\} : T' \in \mathcal{T}(G'),\; e_j \in E^{(j)} \right\},$$
   with exact additive costs $c_r(T) = C_r + c_r(T') + \sum_{j=1}^\ell c_r(e_j)$ ($r \in \{1, 2\}$).
2. **Balancing:** First compute $A = \tau(G')$ in $O(m^4)$ time via Bareiss fraction-free Gaussian elimination on the reduced Laplacian $L'(G')$ (since entries are bounded by $m$, intermediate determinants have bit-length $O(n \log m)$). Also compute $B = \prod_{j=1}^\ell |E^{(j)}|$. Every deferred list $E^{(j)} \in \mathcal{L}$ satisfies $2 \le |E^{(j)}| \le D_{\mathrm{stop}} = 6$, and the lists are pairwise disjoint subsets of $E(G)$, so $\ell \le m / 2$. Partition $\mathcal{L} = \mathcal{L}_1 \sqcup \mathcal{L}_2$ greedily: start with $\mathcal{L}_1 = \emptyset$, $\mathcal{L}_2 = \mathcal{L}$; while $\mathcal{L}_2 \neq \emptyset$ and $A \prod_{E \in \mathcal{L}_1} |E| < \prod_{E \in \mathcal{L}_2} |E|$, move the first list from $\mathcal{L}_2$ into $\mathcal{L}_1$.
   - If $\mathcal{L}_1 = \emptyset$ at termination, then $A \ge B$, so $|\mathcal{A}| = A$ and $|\mathcal{B}| = B \le A$.
   - Otherwise, let $E^*$ be the final list moved into $\mathcal{L}_1$ (with $|E^*| \le 6$). Immediately before moving $E^*$, $|\mathcal{A}| / |E^*| < |\mathcal{B}| \cdot |E^*|$, and immediately after, $|\mathcal{A}| \ge |\mathcal{B}|$. Since $|\mathcal{A}| \cdot |\mathcal{B}| = A \cdot B$, we obtain
     $$|\mathcal{B}| \le |\mathcal{A}| < |E^*| \sqrt{A \cdot B} \le 6 \sqrt{A \cdot B}.$$
   In both cases, $|\mathcal{A}| + |\mathcal{B}| \le 12 \max(A, \sqrt{A \cdot B})$.
3. **Enumeration and 2D Dominance Sweep:** Enumerate $\mathcal{T}(G')$ in $O(m^2 \cdot A)$ time using bridge-checked deletion-contraction: at each node, pick a non-loop edge $e$, always branch on $G' / e$, and branch on $G' - e$ only if $G' - e$ remains connected (checked in $O(m)$ time). Every leaf of this inner recursion is a valid spanning tree of $G'$, there are $A$ leaves, and the recursion depth is at most $m$, so there are at most $m \cdot A$ recursive calls (each taking $O(m)$ time for the bridge connectivity check), giving $O(m^2 A)$ total time. Forming the Cartesian products $\mathcal{A} = \mathcal{T}(G') \times \prod_{E \in \mathcal{L}_1} E$ and $\mathcal{B} = \prod_{E \in \mathcal{L}_2} E$ takes $O(m (|\mathcal{A}| + |\mathcal{B}|))$ time. Sort $\mathcal{A}$ by $c_1$ ascending and $\mathcal{B}$ by $c_1$ descending in $O((|\mathcal{A}| + |\mathcal{B}|) \log(|\mathcal{A}| + |\mathcal{B}|)) = O(m (|\mathcal{A}| + |\mathcal{B}|))$ time (as $|\mathcal{A}| + |\mathcal{B}| \le 12 \cdot 2^m$). A single two-pointer linear scan maintains the running minimum $c_2$-cost among all $a \in \mathcal{A}$ with $c_1(a) \le b_1 - C_1 - c_1(b)$ as $b$ scans $\mathcal{B}$, detecting in $O(|\mathcal{A}| + |\mathcal{B}|)$ time whether any pair $(a, b) \in \mathcal{A} \times \mathcal{B}$ satisfies $C_1 + c_1(a) + c_1(b) \le b_1$ and $C_2 + c_2(a) + c_2(b) \le b_2$ (and recording the witness).
4. **Internal and Pruned Nodes:** Every connected internal node $H$ of the outer branching tree satisfies $\tau(H) \ge 1$, so by Lemma 2 its subtree contains at least one connected leaf. Since every branching/reduction step removes at least $1$ edge, the recursion depth is at most $m$. Hence the number of connected internal nodes is at most $m \cdot (\text{number of connected leaves}) \le m \cdot T_1(G)$ (as $\tau(G') \ge 1$ at every connected leaf). Each connected internal node spawns at most $2^{D_{\mathrm{stop}}} = 64$ children (hence at most $63$ pruned disconnected calls), so the total number of recursive calls is $O(m \cdot T_1(G))$. Each call performs $O(\mathrm{poly}(m))$ work. $\square$

---

### 5.3 Split-Potential Kirchhoff–Hadamard Measure-and-Conquer Analysis

By Lemma 3, the total running time of our algorithm is
$$O^*\!\left(T_1(G) + T_2(G)\right).$$
We bound $T_1(G)$ and $T_2(G)$ independently using two degree-based potential functions $\mu_r(G) = \sum_{v \in V(G)} W_r(\deg_G(v))$ ($r \in \{1, 2\}$):

- **Potential $W_1$ (for $T_1$, with $c_{\mathrm{tail},1} = 1$, $C_{0,1} = 0$):**
  $$W_1(0) = W_1(1) = 0,$$
  $$W_1(2) = 0.6230,\quad W_1(3) = 1.1435,\quad W_1(4) = 1.6043,\quad W_1(5) = 2.0043,\quad W_1(6) = 2.2976,$$
  $$W_1(d) = \log_2(d) \qquad \text{for all } d \ge 7.$$

- **Potential $W_2$ (for $T_2$, with $c_{\mathrm{tail},2} = \frac{1}{2}$, $C_{0,2} = 1.4870$):**
  $$W_2(0) = W_2(1) = 0,$$
  $$W_2(2) = 0.6540,\quad W_2(3) = 1.2010,\quad W_2(4) = 1.6580,\quad W_2(5) = 2.0725,\quad W_2(6) = 2.4200,$$
  $$W_2(d) = \tfrac{1}{2}\log_2(d) + 1.4870 \qquad \text{for all } d \ge 7.$$

Both $W_1$ and $W_2$ are immediately verified to be non-decreasing on $\mathbb{Z}_{\ge 0}$:
- $W_1(6) = 2.2976 < \log_2(7) \approx 2.807355$, and $\log_2(d)$ is strictly increasing for $d \ge 7$.
- $W_2(6) = 2.4200 < \frac{1}{2}\log_2(7) + 1.4870 \approx 2.890677$, and $\frac{1}{2}\log_2(d) + 1.4870$ is strictly increasing for $d \ge 7$.

#### Lemma 4 (Analytic Monotonicity Reduction for Arbitrary Neighbor Degrees)
Fix $r \in \{1, 2\}$, $W = W_r$, $c_{\mathrm{tail}} = c_{\mathrm{tail},r} > 0$, $C_0 = C_{0,r}$, and $M_S = 10$. Let $v$ be a minimum-degree vertex of a connected loop-free multigraph $G$ with $d = \deg_G(v) \in \{2, \dots, 6\}$, distinct neighbors $u_1, \dots, u_t$ ($t \ge 2$) of multiplicities $m_1, \dots, m_t \ge 1$ ($\sum_{i=1}^t m_i = d$), and degrees $a_1, \dots, a_t \ge d$. Let
$$\Phi_r(d; m_1, \dots, m_t; a_1, \dots, a_t) := \lambda_r(d) \, 2^{-\Delta_{\mathrm{leaf}}} + \sum_{\substack{I \subseteq \{1,\dots,t\} \\ |I| \ge 2}} \left(\prod_{i \in I} \lambda_r(m_i)\right) 2^{-\Delta_I},$$
where $\lambda_1(k) = 1$, $\lambda_2(k) = \sqrt{k}$, and
$$\Delta_{\mathrm{leaf}} = W(d) + \sum_{i=1}^t \bigl(W(a_i) - W(a_i - m_i)\bigr),$$
$$\Delta_I = W(d) + \sum_{j \notin I} \bigl(W(a_j) - W(a_j - m_j)\bigr) + \sum_{i \in I} W(a_i) - W\!\left(\sum_{i \in I} (a_i - m_i)\right).$$
Define the **truncated surrogate** $\widehat{\Phi}_r$ obtained by replacing every coordinate $a_i \ge M_S$ as follows:
- in every delete-drop term $W(a_i) - W(a_i - m_i)$ (for $\Delta_{\mathrm{leaf}}$ and for $i \notin I$ in $\Delta_I$), replace $W(a_i) - W(a_i - m_i)$ by $0$;
- in every contracted set $I$ containing $i$, replace $a_i$ by $M_S$ inside $\sum_{i \in I} W(a_i) - W(\sum_{i \in I} (a_i - m_i))$.

Then for **all** integer tuples $(a_1, \dots, a_t) \in \mathbb{Z}_{\ge d}^t$,
$$\Phi_r(d; m_1, \dots, m_t; a_1, \dots, a_t) \;\le\; \widehat{\Phi}_r(d; m_1, \dots, m_t; \tilde{a}_1, \dots, \tilde{a}_t),$$
where $\tilde{a}_i = a_i$ if $a_i < M_S$ and $\tilde{a}_i = \mathrm{BIG}$ if $a_i \ge M_S$.

**Proof.**
1. **Delete drops:** Because $v$ has minimum degree $d$, every $i$ satisfies $a_i \ge d = \sum_{\ell=1}^t m_\ell \ge m_i + 1$ (as $t \ge 2$), so $a_i - m_i \ge 1$. Since $W$ is non-decreasing, $W(a_i) - W(a_i - m_i) \ge 0$. Thus replacing $W(a_i) - W(a_i - m_i)$ by $0$ for any $a_i \ge M_S$ can only decrease $\Delta_{\mathrm{leaf}}$ and $\Delta_I$ (for $i \notin I$), hence can only increase $2^{-\Delta_{\mathrm{leaf}}}$ and $2^{-\Delta_I}$.
2. **Contracted subsets $I$ ($|I| \ge 2$):** Suppose $i \in I$ has $a_i \ge M_S = 10$. Let $R = \sum_{j \in I \setminus \{i\}} (a_j - m_j)$ and $S = (a_i - m_i) + R$. Because $|I| \ge 2$, choose any $j_0 \in I \setminus \{i\}$. Since $a_{j_0} \ge d \ge m_i + m_{j_0}$, we have $a_{j_0} - m_{j_0} \ge m_i$, and therefore
   $$R \ge a_{j_0} - m_{j_0} \ge m_i \implies R - m_i \ge 0.$$
   Hence $S = a_i + (R - m_i) \ge a_i \ge M_S = 10 > 6 = D_{\mathrm{stop}}$. Thus both $a_i$ and $S$ lie in the logarithmic regime $W(x) = c_{\mathrm{tail}} \log_2(x) + C_0$, giving
   $$W(a_i) - W(S) = c_{\mathrm{tail}} \log_2\!\left(\frac{a_i}{a_i + (R - m_i)}\right).$$
   Since $R - m_i \ge 0$ and $c_{\mathrm{tail}} > 0$, the function $x \mapsto c_{\mathrm{tail}} \log_2\bigl(x / (x + R - m_i)\bigr)$ is non-decreasing for $x \in [M_S, \infty)$. Lowering every coordinate $a_i \ge M_S$ in $I$ one by one down to $M_S$ maintains $a_j \ge d$ for all $j \in I$ at every step (since $M_S = 10 > 6 \ge d$), so $R - m_i \ge 0$ continues to hold throughout, and each step can only decrease $\sum_{j \in I} W(a_j) - W(\sum_{j \in I} (a_j - m_j))$, hence can only increase $2^{-\Delta_I}$. $\square$

---

### 5.4 Proof of Theorem 1

We prove by induction on $|E(G)|$ that for every connected loop-free multigraph $G$,
$$T_1(G) \le 2^{\mu_1(G)} \qquad \text{and} \qquad T_2(G) \le 2^{\mu_2(G)}.$$

- **Base cases ($|V(G)| = 1$ or $\delta(G) \ge 7$):**
  - If $|V(G)| = 1$, then $T_1(G) = T_2(G) = 1 = 2^0 = 2^{\mu_1(G)} = 2^{\mu_2(G)}$.
  - If $|V(G)| \ge 2$ and $\delta(G) \ge 7$, the algorithm immediately calls $\mathrm{SolveLeaf}$, so $T_1(G) = \tau(G)$ and $T_2(G) = \sqrt{\tau(G)}$. By Lemma 1 and the definition of $W_1, W_2$ for $d \ge 7$,
    $$T_1(G) = \tau(G) \le \prod_{v \in V} \deg_G(v) = 2^{\sum_{v \in V} \log_2(\deg_G(v))} = 2^{\mu_1(G)},$$
    $$T_2(G) = \sqrt{\tau(G)} \le \prod_{v \in V} \sqrt{\deg_G(v)} = 2^{\sum_{v \in V} \frac{1}{2}\log_2(\deg_G(v))} \le 2^{\sum_{v \in V} (\frac{1}{2}\log_2(\deg_G(v)) + 1.4870)} = 2^{\mu_2(G)}.$$

- **Inductive step — Reduction Rule 1 ($\delta(G) = 1$):**
  Contracting the bridge $e = vu$ removes vertex $v$ (degree $1$) and decreases $\deg(u)$ by $1$. Since $W_r(1) = 0$ and $W_r$ is non-decreasing, $\mu_r(G / e) \le \mu_r(G)$. Since $T_r(G) = T_r(G / e)$ and $|E(G / e)| = |E(G)| - 1$, the induction hypothesis gives $T_r(G) \le 2^{\mu_r(G / e)} \le 2^{\mu_r(G)}$.

- **Inductive step — Unified Branching ($2 \le \delta(G) \le 6$):**
  Pick a minimum-degree vertex $v$ of degree $d = \delta(G)$ with distinct neighbors $u_1, \dots, u_t$ and bundle sizes $m_1, \dots, m_t$ ($\sum m_i = d$).
  - **Subcase $t = 1$:** $v$ is deleted and $E_G(v)$ (size $d$) is pushed onto $\mathcal{L}$, so $T_r(G) = \lambda_r(d) \, T_r(G - v)$. Vertex $v$ is removed and $u_1$ drops from degree $a_1 \ge d$ to $a_1 - d \ge 0$, so $\mu_r(G) - \mu_r(G - v) = W_r(d) + W_r(a_1) - W_r(a_1 - d) \ge W_r(d)$. Thus
    $$T_r(G) \le \lambda_r(d) \, 2^{\mu_r(G) - W_r(d)} = \left(\lambda_r(d) \, 2^{-W_r(d)}\right) 2^{\mu_r(G)}.$$
    For $r = 1$: $2^{-W_1(d)} \le 2^{-0.6230} < 0.65 < 1$. For $r = 2$: $\max_{2 \le d \le 6} \sqrt{d}\, 2^{-W_2(d)} = \sqrt{2}\, 2^{-0.6540} < 0.899 < 1$.
  - **Subcase $t \ge 2$:** By Lemma 2,
    $$T_r(G) = \lambda_r(d) \, T_r(G - v) + \sum_{\substack{I \subseteq \{1,\dots,t\} \\ |I| \ge 2}} \left(\prod_{i \in I} \lambda_r(m_i)\right) T_r(G_I).$$
    In the leaf branch, $G - v$ loses vertex $v$ and each $u_i$ drops from degree $a_i$ to $a_i - m_i$, so $\mu_r(G) - \mu_r(G - v) = \Delta_{\mathrm{leaf}}$.
    In each non-leaf branch $I$ ($|I| \ge 2$), vertex $v$ and $\{u_i : i \in I\}$ are contracted into a single vertex $w_I$ whose degree is $\deg_{G_I}(w_I) = \sum_{i \in I} (a_i - m_i) - 2 s_I \le \sum_{i \in I} (a_i - m_i)$ (where $s_I \ge 0$ is the number of edges in $G$ with both endpoints in $\{u_i : i \in I\}$, which become self-loops and are deleted), while each $u_j$ ($j \notin I$) drops from $a_j$ to $a_j - m_j$. Since $W_r$ is non-decreasing, $\mu_r(G) - \mu_r(G_I) \ge \Delta_I$.
    Applying the induction hypothesis to every connected child (and noting disconnected children contribute $0$) yields
    $$T_r(G) \le \Phi_r(d; m_1, \dots, m_t; a_1, \dots, a_t) \cdot 2^{\mu_r(G)} \le \widehat{\Phi}_r(d; m_1, \dots, m_t; \tilde{a}_1, \dots, \tilde{a}_t) \cdot 2^{\mu_r(G)}$$
    by Lemma 4. Exhaustive 50-digit `Decimal` verification over all **2,889** symmetry-reduced truncated configurations $(d, (m_1, \dots, m_t), (\tilde{a}_1, \dots, \tilde{a}_t))$ (executed by `verify.py`) establishes:
    - For $W_1$: $\max \widehat{\Phi}_1 = 0.99795404\ldots < 1$ (attained at $d = 4$, $m = (1,1,1,1)$, $a = (4,4,4,4)$).
    - For $W_2$: $\max \widehat{\Phi}_2 = 0.99881308\ldots < 1$ (attained at $d = 4$, $m = (1,1,1,1)$, $a = (4,4,4,4)$).
    Hence $T_r(G) \le 2^{\mu_r(G)}$ completes the induction for both $r = 1$ and $r = 2$.

- **Converting $\mu_r(G)$ to $|E(G)|$:**
  By the handshaking lemma, $\sum_{v \in V} \deg_G(v) = 2 |E(G)|$. For any $r \in \{1, 2\}$, define $\gamma_r := \sup_{d \ge 1} 2^{2 W_r(d) / d}$.
  - For $d = 1$: $2^{2 W_r(1)/1} = 1$.
  - For $d \ge 7$: $f_r(d) = (c_{\mathrm{tail},r} \log_2(d) + C_{0,r}) / d$ has derivative
    $$f_r'(d) = \frac{c_{\mathrm{tail},r}/\ln(2) - \bigl(c_{\mathrm{tail},r}\log_2(d) + C_{0,r}\bigr)}{d^2} < 0 \qquad \forall\, d \ge 7,$$
    since $1/\ln(2) \approx 1.4427 < \log_2(7) \approx 2.8074$ (for $r = 1$) and $0.5/\ln(2) \approx 0.7213 < 0.5\log_2(7) + 1.4870 \approx 2.8907$ (for $r = 2$). Thus $2^{2 W_r(d)/d}$ is strictly decreasing for all $d \ge 7$, attaining its tail maximum at $d = 7$.
  - Direct evaluation for $d \in \{2, 3, 4, 5, 6, 7\}$ gives:

| Degree $d$ | $W_1(d)$ | $2^{2 W_1(d)/d}$ | $W_2(d)$ | $2^{2 W_2(d)/d}$ |
| :---: | :---: | :---: | :---: | :---: |
| $2$ | $0.6230$ | $1.540074$ | $0.6540$ | $1.573525$ |
| $3$ | $1.1435$ | $1.696272$ | $1.2010$ | $1.741908$ |
| $4$ | $1.6043$ | $\mathbf{1.743698}$ | $1.6580$ | $\mathbf{1.776454}$ |
| $5$ | $2.0043$ | $1.743177$ | $2.0725$ | $1.776454$ |
| $6$ | $2.2976$ | $1.700391$ | $2.4200$ | $1.749165$ |
| $7$ | $\log_2 7 \approx 2.8074$ | $1.743639$ | $\frac{1}{2}\log_2 7 + 1.4870 \approx 2.8907$ | $1.772665$ |

  Therefore, for every connected loop-free multigraph $G = (V, E)$,
  $$2^{\mu_1(G)} = \prod_{v \in V} 2^{W_1(\deg_G(v))} \le \prod_{v \in V} \gamma_1^{\deg_G(v)/2} = \gamma_1^{|E(G)|} < 1.7437^{|E(G)|},$$
  $$2^{\mu_2(G)} = \prod_{v \in V} 2^{W_2(\deg_G(v))} \le \prod_{v \in V} \gamma_2^{\deg_G(v)/2} = \gamma_2^{|E(G)|} < 1.7765^{|E(G)|}.$$
  By Lemma 3, the total deterministic running time is
  $$O^*\!\left(T_1(G) + T_2(G)\right) = O^*\!\left(1.7437^{|E|} + 1.7765^{|E|}\right) = O^*\!\left(1.7765^{|E|}\right). \qquad \square$$

---

## 6. Proof of Proposition 6.1 (Elementary Alternative Bound $\tau(G) \le 1.9178^{|E|}$)

*(Note: This elementary bound is strictly weaker than Majchrzak's sharp bound $\tau(G) < (27/8)^{|E|/2} \approx 1.83712^{|E|}$ [Zenodo `10.5281/zenodo.24504455` / `24523144`, 2026], which yields $O^*(1.8372^{|E|})$ in polynomial space via standard enumeration. We include Proposition 6.1 solely as a self-contained elementary derivation via the same unified branching recursion.)*

To derive an elementary bound on $\tau(G)$, we apply the same unified minimum-degree vertex recursion with cutoff $D_{\mathrm{stop}} = 5$ and pure spanning-tree multipliers $\lambda_{\mathrm{tree}}(k) = k$, using a **linear-tail** degree potential $\mu_{\mathrm{tree}}(G) = \sum_{v \in V(G)} W_{\mathrm{tree}}(\deg_G(v))$:
$$W_{\mathrm{tree}}(0) = W_{\mathrm{tree}}(1) = 0, \qquad W_{\mathrm{tree}}(d) = \alpha d + g(d) \quad (d \ge 2),$$
where $\alpha = 0.3515$, $K = 6$, and
$$g(2) = 0.2355,\quad g(3) = 0.3535,\quad g(4) = 0.4725,\quad g(5) = 0.5910,\quad g(d) = \beta := 0.6760 \quad \forall\, d \ge 6.$$

### Proof of $\tau(G) \le 2^{\mu_{\mathrm{tree}}(G)} \le 1.9178^{|E(G)|}$

We proceed by induction on $|E(G)|$:

1. **Monotonicity and Kirchhoff–Hadamard leaf dominance:**
   Since $0 \le g(2) \le g(3) \le g(4) \le g(5) \le g(6) = \beta$, $W_{\mathrm{tree}}$ is non-decreasing and satisfies $W_{\mathrm{tree}}(a) - W_{\mathrm{tree}}(a - 1) \ge \alpha$ for all $a \ge 2$ (and $W_{\mathrm{tree}}(a) - W_{\mathrm{tree}}(a - k) \ge \alpha k$ for all $a \ge k \ge 1$ — indeed, if $a - k \ge 2$ this equals $\alpha k + g(a) - g(a - k) \ge \alpha k$, while if $a - k \in \{0, 1\}$ it equals $\alpha a + g(a) \ge \alpha k$).
   For $d \ge 6$, consider $h(d) = \alpha d + \beta - \log_2(d)$. We have $h'(d) = \alpha - 1/(d \ln 2) \ge 0.3515 - 1/(6 \ln 2) \approx 0.1110 > 0$ for all $d \ge 6$, and $h(6) = 6(0.3515) + 0.6760 - \log_2(6) = 2.7850 - 2.58496\ldots > 0.2000 > 0$. Hence $W_{\mathrm{tree}}(d) > \log_2(d)$ for all $d \ge 6$.
   Therefore, at any base case $|V(G)| = 1$ or $\delta(G) \ge 6$, Lemma 1 immediately yields
   $$\tau(G) \le \prod_{v \in V} \max(1, \deg_G(v)) \le 2^{\mu_{\mathrm{tree}}(G)}.$$

2. **Reduction ($\delta(G) = 1$) and Unified Branching ($2 \le \delta(G) \le 5$):**
   - If $d = 1$: contracting the bridge gives $\tau(G) = \tau(G / e) \le 2^{\mu_{\mathrm{tree}}(G / e)} \le 2^{\mu_{\mathrm{tree}}(G)}$.
   - If $2 \le d \le 5$ and $t = 1$: $\tau(G) = d \cdot \tau(G - v)$, and $\mu_{\mathrm{tree}}(G) - \mu_{\mathrm{tree}}(G - v) = W_{\mathrm{tree}}(d) + W_{\mathrm{tree}}(a_1) - W_{\mathrm{tree}}(a_1 - d) \ge W_{\mathrm{tree}}(d) + \alpha d$. For all $d \in \{2, 3, 4, 5\}$, $d \cdot 2^{-(W_{\mathrm{tree}}(d) + \alpha d)} \le 2 \cdot 2^{-(0.9385 + 0.7030)} < 0.641 < 1$.
   - If $2 \le d \le 5$ and $t \ge 2$: by Lemma 2 and the induction hypothesis, $\tau(G) \le \Phi_{\mathrm{tree}}(d; m_1, \dots, m_t; a_1, \dots, a_t) \cdot 2^{\mu_{\mathrm{tree}}(G)}$, where $\Phi_{\mathrm{tree}}$ uses $\lambda_{\mathrm{tree}}(k) = k$.
   - **Exactness of the cutoff $M_S = K + D_{\mathrm{stop}} = 11$:** Suppose some neighbor $u_i$ has $a_i \ge 11$. Since $t \ge 2$, $m_i \le d - 1 \le 4$, so $a_i - m_i \ge 7 > K = 6$. Thus:
     - $W_{\mathrm{tree}}(a_i) - W_{\mathrm{tree}}(a_i - m_i) = (\alpha a_i + \beta) - (\alpha(a_i - m_i) + \beta) = \alpha m_i$, completely independent of $a_i$;
     - for any $I \ni i$ with $|I| \ge 2$, as shown in Lemma 4, $S = \sum_{j \in I} (a_j - m_j) \ge a_i \ge 11 > K = 6$, so
       $$W_{\mathrm{tree}}(a_i) - W_{\mathrm{tree}}(S) = (\alpha a_i + \beta) - \left(\alpha(a_i - m_i + R) + \beta\right) = \alpha m_i - \alpha R,$$
       also completely independent of $a_i$!
     Therefore, $\Phi_{\mathrm{tree}}(d; m_1, \dots, m_t; a_1, \dots, a_t)$ is **identically equal** to its value with every $a_i \ge 11$ clamped to $11$.
   - Exhaustive 50-digit `Decimal` verification over all **2,563** symmetry-reduced configurations with $a_i \in \{d, \dots, 11\}$ (executed by `verify.py`) confirms
     $$\max \Phi_{\mathrm{tree}} = 0.99878817\ldots < 1$$
     (attained at $d = 4$, $m = (1,1,1,1)$, $a = (4,4,4,4)$). This completes the induction $\tau(G) \le 2^{\mu_{\mathrm{tree}}(G)}$.

3. **Global edge-count bound and polynomial-space corollary:**
   For $d \ge 6$, $2 W_{\mathrm{tree}}(d) / d = 2\alpha + 2\beta / d$ is strictly decreasing in $d$. Evaluating $2^{2 W_{\mathrm{tree}}(d)/d}$ for $d \in \{2, 3, 4, 5, 6\}$ gives $1.91653$, $1.91676$, $1.91753$, $\mathbf{1.91773}$, $1.90308$, all strictly below $1.9178$. Hence
   $$\tau(G) \le 2^{\mu_{\mathrm{tree}}(G)} \le 1.9178^{|E(G)|}.$$
   Running bridge-checked recursive deletion-contraction (Lemma 3, step 3) in depth-first order enumerates all $\tau(G)$ spanning trees in $O(m^2 \cdot \tau(G)) = O^*(1.9178^{|E|})$ time and $O(|V| + |E|)$ space, testing all $k$ cost thresholds on the fly at each leaf. $\square$

---

## 7. Computational Verification Summary

The self-contained Python standard-library verifier [`verify.py`](verify.py) passes cleanly under `python -O -W error` (zero `assert` statements, zero warnings) and verifies:
1. **Theorem 1 ($W_1$ & $W_2$) in 50-digit `Decimal` arithmetic:** All 2,889 analytic configurations for $W_1$ ($\max \widehat{\Phi}_1 = 0.99795404 < 1$, $\gamma_1 = 1.74369777 < 1.7437$) and all 2,889 analytic configurations for $W_2$ ($\max \widehat{\Phi}_2 = 0.99881308 < 1$, $\gamma_2 = 1.77645359 < 1.7765$), plus monotonicity and Kirchhoff–Hadamard leaf dominance.
2. **Proposition 6.1 ($W_{\mathrm{tree}}$) in 50-digit `Decimal` arithmetic:** All 2,563 exact configurations ($\max \Phi_{\mathrm{tree}} = 0.99878817 < 1$, $\gamma_{\mathrm{tree}} = 1.91773051 < 1.9178$), plus McKay asymptotic constants confirming $1.7765 < c_{\mathrm{McKay}}(5) \approx 1.809844 < c_{\mathrm{McKay}}(4) \approx 1.837117$.
3. **Full End-to-End Algorithm & Bijection Tests:** 113 Bicriteria MST instances across named graphs ($K_1, K_2, K_3, K_4, K_5, K_{3,3}$, octahedron $K_{2,2,2}$, cube $Q_3$, Petersen graph, dense $\delta = 9$ multigraph, mixed multigraph with loops/bridges/cut-vertices, non-supported Pareto-optimal instances, and 25 random simple/multigraph instances with negative and fractional weights) achieve 100% agreement with brute-force enumeration, exact spanning-tree bijection $\sum_{\text{leaves}} \tau(G') B(\mathcal{L}) = \tau(G)$ against exact Kirchhoff Bareiss determinants, and empirical confirmation of $T_1(G) \le 2^{\mu_1(G)}$, $T_2(G) \le 2^{\mu_2(G)}$, and $\tau(G) \le 2^{\mu_{\mathrm{tree}}(G)}$.

# Parameterized and Classical Complexity of Making Graphs Distance-Balanced (FORM-20504)

**Catalog ID:** `FORM-20504` (umbrella catalog entry for the Dagstuhl Seminar 09511 open-problem collection; this submission specifically addresses **Sergio Cabello's "Making Graphs Distance-Balanced" sub-problem** on p. 6)  
**Primary Source:** Erik D. Demaine, MohammadTaghi Hajiaghayi, and Dániel Marx, *"09511 Open Problems – Parameterized complexity and approximation algorithms"*, Dagstuhl Seminar Proceedings 09511 (2010), DOI: `10.4230/dagsemproc.09511.3`, p. 6 (**Sergio Cabello**, *"Making Graphs Distance-Balanced"*).  
**Companion Journal Reference:** Sergio Cabello and Primož Lukšič, *"The Complexity of Obtaining a Distance-Balanced Graph"*, *The Electronic Journal of Combinatorics* **18**(1) (2011), #P49, `Zbl 1218.05043` (Section 4, Open Problems 3 and 4).  
**Verification Script:** [verify.py](verify.py) (100% Python standard library, passes `python -O -W error verify.py`).

---

## 1. Verbatim Primary-Source Problem Statement

From Dagstuhl Seminar Proceedings 09511 (2010), p. 6 (*Making Graphs Distance-Balanced*, posed by Sergio Cabello, University of Ljubljana):

> What is the parameterized complexity of finding the minimum number of edges to add to a graph to make it "distance-balanced"? Informally, a graph is distance-balanced if every vertex has the same average distance to all other vertices. Formally, for each vertex $v$ of an unweighted undirected graph $G$, let $\sigma(v) = \sum_{u \neq v} d_G(u, v)$; then the graph $G$ is distance-balanced if $\sigma(u) = \sigma(v)$ for all vertices $u, v$.
>
> Together with Primož Lukšič, we can prove that this problem is NP-hard. Is it W[1]-hard when parameterized by the number of edges you add? Similar problems could also be considered for edge removal.

In the follow-up journal paper (Cabello & Lukšič 2011, Section 4), the authors additionally highlight two open questions:
1. *"Is DBEA fixed-parameter tractable with respect to the number of edges that are added? That is, is there an algorithm that solves DBEA in time $f(k)n^c$ for some function $f$ and constant $c$?"*
2. *"In the problem DBEA we add edges. One could consider the version where edges are removed or where edges are removed and added to obtain a distance-balanced graph, while minimizing the number of edges in the symmetric difference between the input graph and the distance-balanced graph. Are these problems NP-hard?"*

*(Scope note: Theorems 1–3 resolve the parameterized complexity of DBEA, Strong-DBEA, and Strong-DBED, and the classical NP-completeness of DBED and Strong-DBED on diameter-2 graphs; the simultaneous edge-editing variant minimizing symmetric difference—both classically and parameterized—remains open.)*

---

## 2. Seven-Layer Prior-Art Clearance

1. **Local repository & branches:** Neither `D:\conjectures_tmp\unsolved-science-fork` (`git branch -a` and `submissions/solutions/FORM-20504`) nor `C:\Users\s6lem\.t3\projects\conjectures` contains any branch or solution for `FORM-20504` or Cabello's distance-balanced problems.
2. **GitHub PR search:** `FORM-20504` is the umbrella entry for Dagstuhl Seminar 09511 (catalog `statement_status: missing`). Two open PRs touch `FORM-20504`—PR `#1809` (solving the $k$-clique sub-problem) and PR `#3500` (spec audit)—and zero PRs address Sergio Cabello's *"Making Graphs Distance-Balanced"* sub-problem.
3. **Primary-source verification:** Both the Dagstuhl Seminar Proceedings 09511 PDF (`drops.dagstuhl.de`, DOI `10.4230/dagsemproc.09511.3`) and Cabello & Lukšič (*Electr. J. Combin.* 18(1), 2011, #P49) were retrieved directly and verified verbatim.
4. **Literature & zbMATH Open API check:** zbMATH (`Zbl 1218.05043`) and web/arXiv searches confirm that Cabello & Lukšič (2011) proved classical NP-completeness of DBEA and Strong-DBEA for diameter-3 graphs (using an edge budget of $n + k$) and polynomial-time solvability for diameter-2 graphs, while leaving both the parameterized complexity of DBEA (with respect to the number of added edges $k$) and the classical/parameterized complexity of distance-balanced edge deletion (DBED / Strong-DBED) open. No subsequent resolution appears in the literature.
5. **DataCite Zenodo check:** Queries against `api.datacite.org` (`prefix=10.5281`) for `"Cabello" "distance-balanced"`, `"distance-balanced"`, `"transmission-regular"`, and `"Dagstuhl 09511 Cabello"` returned zero Zenodo preprints addressing parameterized distance-balanced edge addition or edge deletion.
6. **Separation of prior vs. new results:** Section 3 explicitly separates prior theorems (Balakrishnan et al. 2009; Kutnar et al. 2006; Cabello–Lukšič 2011; Downey–Fellows 1995; Chen–Huang–Kanj–Xia 2006; Garey–Johnson 1979; Reed 1996) from our new results (Theorems 1, 2, and 3).
7. **Adversarial self-audit & verification:** Every parity condition, degree deficit bound, pigeonhole common-neighbor count, and soundness case was audited symbolically and verified computationally across concrete YES- and NO-instances in [verify.py](verify.py).

---

## 3. Definitions, Prior Results, and Summary of New Theorems

Throughout, all graphs $G = (V, E)$ are finite, simple, undirected, and connected unless stated otherwise. For $u, v \in V$, $d_G(u, v)$ denotes shortest-path distance in $G$, $\mathrm{diam}(G) = \max_{u, v \in V} d_G(u, v)$, and $\sigma_G(v) = \sum_{u \in V} d_G(u, v)$ is the **transmission** (distance sum) of $v$.

- A connected graph $G$ is **distance-balanced** (equivalently **self-median** or **transmission-regular**) if $\sigma_G(u) = \sigma_G(v)$ for all $u, v \in V$. (Equivalence with the edge-balance condition $|\{x : d_G(x, u) < d_G(x, v)\}| = |\{x : d_G(x, v) < d_G(x, u)\}|$ for all $uv \in E$ is due to Balakrishnan et al. 2009.)
- A connected graph $G$ is **strongly distance-balanced** (equivalently **distance-degree regular (DDR)**) if for every integer $r \ge 0$, the cardinality $d_r(v) = |\{x \in V : d_G(v, x) = r\}|$ depends only on $r$ and not on $v$. (Equivalence with Kutnar et al.'s edge-level strong balance condition is due to Kutnar et al. 2006.)

We study four decision problems:
- **DBEA** (*Distance-Balanced Edge Addition*): Given a connected graph $G = (V, E)$ and an integer $k \ge 0$, does there exist $F \subseteq \binom{V}{2} \setminus E$ with $|F| \le k$ such that $G + F = (V, E \cup F)$ is distance-balanced?
- **Strong-DBEA** (*Strongly Distance-Balanced Edge Addition*): Same, requiring $G + F$ to be strongly distance-balanced.
- **DBED** (*Distance-Balanced Edge Deletion*): Given a connected graph $G = (V, E)$ and an integer $k \ge 0$, does there exist $F \subseteq E$ with $|F| \le k$ such that $G - F = (V, E \setminus F)$ is connected and distance-balanced?
- **Strong-DBED** (*Strongly Distance-Balanced Edge Deletion*): Same, requiring $G - F$ to be connected and strongly distance-balanced.

### Prior Classical Results (Cabello & Lukšič 2011)
- **Lemma A (Cabello–Lukšič 2011, Lemma 2.1):** For a connected graph $G$ with $\mathrm{diam}(G) \le 2$, $G$ is distance-balanced $\iff$ $G$ is strongly distance-balanced $\iff$ $G$ is regular.
- **Theorem A (Cabello–Lukšič 2011, Theorem 2.2):** DBEA and Strong-DBEA are solvable in polynomial time on graphs of diameter $2$ (via reduction to $b$-matching in $\overline{G}$).
- **Theorem B (Cabello–Lukšič 2011, Theorem 3.2 & Corollary 3.3):** DBEA and Strong-DBEA are NP-complete on graphs of diameter $3$ (via reduction from $\mathrm{Dom}_3$ with edge budget $n + k$).

### New Results Proved Here

- **Theorem 1 (W[2]-Hardness and Tight ETH Lower Bound for DBEA):** Parameterized by the number $k$ of added edges, **DBEA is W[2]-hard** (and therefore **W[1]-hard**), even when restricted to **$D$-regular graphs of diameter $3$**. Moreover, unless the Exponential Time Hypothesis (ETH) fails, there is no algorithm solving DBEA in time $f(k) \cdot |V(G)|^{o(k)}$ for any computable function $f$, matching the trivial $O(|V(G)|^{2k + 3})$ XP algorithm up to constants in the exponent.
- **Theorem 2 (Fixed-Parameter Tractability of Strong-DBEA and Strong-DBED):** Parameterized by $k$, both **Strong-DBEA** and **Strong-DBED** are **fixed-parameter tractable (FPT)**, solvable in $O\big((2k^2 + 1)^k \cdot |V(G)|(|V(G)| + |E(G)|)\big)$ time.
- **Theorem 3 (NP-Completeness of DBED and Strong-DBED on Diameter-2 Graphs):** Both **DBED** and **Strong-DBED** are **NP-complete**, even when restricted to graphs of **diameter $2$**.

Together, Theorems 1–3 uncover two sharp complexity dichotomies that overturn the classical symmetry observed by Cabello and Lukšič (2011):

| Variant | Diameter $2$ (Classical) | General Graphs (Classical) | Parameterized by $k$ |
| :--- | :--- | :--- | :--- |
| **DBEA** | **P** (Cabello–Lukšič 2011) | **NP-complete** (even diam-$3$, Cabello–Lukšič 2011) | **W[2]-hard; no $f(k) n^{o(k)}$ under ETH** (**Theorem 1**, regular diam-$3$) |
| **Strong-DBEA** | **P** (Cabello–Lukšič 2011) | **NP-complete** (even diam-$3$, Cabello–Lukšič 2011) | **FPT** in $O((2k^2+1)^k n(n+m))$ (**Theorem 2**) |
| **DBED** | **NP-complete** (**Theorem 3**) | **NP-complete** (follows from diam-$2$, **Theorem 3**) | Open (XP in $n^{O(k)}$) |
| **Strong-DBED** | **NP-complete** (**Theorem 3**) | **NP-complete** (follows from diam-$2$, **Theorem 3**) | **FPT** in $O((2k^2+1)^k n(n+m))$ (**Theorem 2**) |
| **DBEE / Strong-DBEE** (edge editing) | Open | Open | Open |

---

## 4. Technical Preliminaries: Padding to Exact Regularity

Both Theorem 1 and Theorem 3 require embedding a structured gadget into a regular auxiliary frame without disturbing designated distances. We isolate the elementary graph-realization lemma used in both constructions.

### Lemma 1 (Almost-Regular Circulant Completion)
Let $P = \{p_0, \dots, p_{L-1}\}$ be a set of $L$ vertices with $4 \mid L$, and let $\mathrm{need}: P \to \mathbb{Z}_{\ge 0}$ satisfy:
1. $\mathrm{need}(p) \in \{r_{\min}, r_{\min} + 1\}$ for all $p \in P$, where $2 \le r_{\min}$ and $r_{\min} + 1 \le L/2 - 2$;
2. $\sum_{p \in P} \mathrm{need}(p)$ is even.

Then there exists a simple graph on $P$ in which every $p \in P$ has degree exactly $\mathrm{need}(p)$, constructible in $O(L^2)$ time.

**Proof.** Let $P_{\mathrm{high}} = \{p \in P : \mathrm{need}(p) = r_{\min} + 1\}$ and $P_{\mathrm{low}} = P \setminus P_{\mathrm{high}}$. Since $L$ is even, $\sum_{p \in P} \mathrm{need}(p) = L r_{\min} + |P_{\mathrm{high}}|$ has the same parity as $|P_{\mathrm{high}}|$, so $|P_{\mathrm{high}}| = 2t$ is even with $0 \le t \le L/2$. Reindex $P$ as $(q_0, \dots, q_{L-1})$ so that $P_{\mathrm{high}} = \{q_0, \dots, q_{t-1}\} \cup \{q_{L/2}, \dots, q_{L/2 + t - 1}\}$.

Add three edge sets on $(q_0, \dots, q_{L-1})$ (indices modulo $L$):
1. For each step $s \in \{1, 2, \dots, \lfloor r_{\min}/2 \rfloor\}$, add all edges $\{q_i q_{i+s} : 0 \le i < L\}$. Since $\lfloor r_{\min}/2 \rfloor \le (L/2 - 3)/2 < L/2$, these form $\lfloor r_{\min}/2 \rfloor$ pairwise edge-disjoint $2$-factors, giving every vertex degree $2 \lfloor r_{\min}/2 \rfloor$.
2. If $r_{\min}$ is odd, set $s_{\mathrm{odd}} = L/2 - 1$. Because $4 \mid L$, $L/2$ is even, so $s_{\mathrm{odd}}$ is odd. Thus the map $2j \mapsto (2j + s_{\mathrm{odd}}) \bmod L$ bijects the even indices onto the odd indices, and $\{q_{2j} q_{2j + s_{\mathrm{odd}}} : 0 \le j < L/2\}$ is a perfect matching whose cyclic step $s_{\mathrm{odd}} = L/2 - 1 > \lfloor r_{\min}/2 \rfloor$ is disjoint from step 1. Every vertex now has degree $r_{\min}$.
3. Add the antipodal matching $\{q_j q_{L/2 + j} : 0 \le j < t\}$. Its cyclic step is $L/2$, which exceeds both $\lfloor r_{\min}/2 \rfloor$ and $s_{\mathrm{odd}} = L/2 - 1$, so it introduces no parallel edges or loops.

The resulting graph is simple and realizes degree $\mathrm{need}(p)$ for every $p \in P$. $\square$

### Lemma 2 (Round-Robin Bipartite Realization)
Let $V_0$ and $P = \{p_0, \dots, p_{L-1}\}$ be disjoint finite sets, and let $\mathrm{def}: V_0 \to \{0, 1, \dots, L\}$. Ordering $V_0 = (v_1, \dots, v_r)$ and assigning each $v_j$ the next $\mathrm{def}(v_j)$ vertices of $P$ cyclically (with a running pointer modulo $L$) produces a simple bipartite graph between $V_0$ and $P$ such that:
1. Every $v \in V_0$ has degree $\mathrm{def}(v)$ into $P$.
2. Every $p \in P$ has degree $\deg_{V_0}(p) \in \{\lfloor \Sigma / L \rfloor, \lceil \Sigma / L \rceil\}$, where $\Sigma = \sum_{v \in V_0} \mathrm{def}(v)$.
3. For any contiguous block $W \subseteq V_0$ in the ordering with $\Sigma_W = \sum_{v \in W} \mathrm{def}(v)$, every $p \in P$ has $\deg_W(p) \in \{\lfloor \Sigma_W / L \rfloor, \lceil \Sigma_W / L \rceil\}$.

**Proof.** Because $\mathrm{def}(v) \le L$, each $v \in V_0$ receives $\mathrm{def}(v)$ distinct vertices of $P$. For any contiguous block $W$ of total step length $\Sigma_W$, the cyclic pointer traverses $\lfloor \Sigma_W / L \rfloor$ full laps of $P$ plus a remainder interval of length $\Sigma_W \bmod L$, hitting every $p \in P$ either $\lfloor \Sigma_W / L \rfloor$ or $\lceil \Sigma_W / L \rceil$ times. Taking $W = V_0$ gives (2). $\square$

---

## 5. Proof of Theorem 1: W[2]-Hardness and ETH Lower Bound for DBEA

### 5.1 Reduction Setup and Key Idea (The Co-Matching Choice Gadget)

We give a parameterized reduction from **Dominating Set**:
- **Input:** An undirected graph $G_0 = (V(G_0), E(G_0))$ on $m = |V(G_0)| \ge 1$ vertices and an integer $k \ge 2$. (Instances with $k \le 1$ are solvable in $O(m^2)$ time.)
- **Question:** Does $G_0$ have a dominating set $U_0 \subseteq V(G_0)$ of size at most $k$ (i.e., every $v \in V(G_0)$ lies in the closed neighborhood $N_{G_0}[u]$ for some $u \in U_0$)?

Dominating Set is W[2]-complete (Downey & Fellows 1995), and unless ETH fails, it cannot be solved in $f(k) \cdot m^{o(k)}$ time for any computable function $f$ (Chen, Huang, Kanj, and Xia 2006).

In Cabello and Lukšič's (2011) NP-hardness proof, unselected vertices in $V(G)$ still required one extra degree reduction, forcing an edge budget of $n + k$. To obtain a budget of **$2k$** (depending solely on $k$), we construct a **$D$-regular** graph $H$ of **diameter $3$** where every candidate choice $s_i^* \in S_i$ is paired with a shadow vertex $(s_i^*)' \in S_i'$ across a **co-matching** (complete bipartite graph minus a perfect matching):
- Adding $z s_i^*$ reduces $d(s_i^*, z)$ from $2$ to $1$ (drop $1$) while leaving $d(s_i^*, z_i') = 3$ unchanged because $s_i^* (s_i^*)' \notin E(H)$.
- Adding $z_i' (s_i^*)'$ leaves $d(s, z) = 2$ unchanged for every unpicked $s \in S_i \setminus \{s_i^*\}$ while reducing $d(s, z_i')$ from $3$ to $2$ via $s - (s_i^*)' - z_i'$ (drop $1$).

Thus **every** vertex in $S_i \cup S_i'$ drops in transmission by **exactly $1$**, eliminating the need for any matching edges on unpicked vertices.

### 5.2 Explicit Construction of $H = H(G_0, k)$

Given $(G_0, k)$ with $V(G_0) = \{v_0, \dots, v_{m-1}\}$, $m \ge 1$, and $k \ge 2$, define:
- $n := m + 8k + 2$ (note $n \ge 19$ and $n > 8k$).
- $b := 6$.
- $M_0 := \min\{M \ge 6kn + 3m + 18k + 32 : 4 \mid M\}$. Note that since $k \ge 2$, $m \ge 1$, $n \ge 19$:
  $$M_0 \ge 6(2)(19) + 3 + 36 + 32 = 299 \implies M_0 \ge 300, \qquad 3k \le \frac{3k}{48 k^2} M_0 = \frac{M_0}{16k} \le \frac{M_0}{32}.$$
- $c := 4 M_0$, $D := c + b = 4 M_0 + 6$ (even), and $L := 5 M_0$ (divisible by $4$, and $L > D$ since $M_0 \ge 300$).

Partition the vertex set $V(H) = W \cup \mathrm{Aux}$ into the **active set** $W$ and the **auxiliary set** $\mathrm{Aux}$ as follows:
- Active vertices $W$:
  - One master hub $z$;
  - $k$ shadow hubs $z_0', \dots, z_{k-1}'$;
  - For each $i \in \{0, \dots, k-1\}$, a color class $S_i = \{s_{i, 0}, \dots, s_{i, n-1}\}$ of size $n$ and a shadow copy $S_i' = \{s'_{i, 0}, \dots, s'_{i, n-1}\}$ of size $n$. Write $S = \bigcup_{i=0}^{k-1} S_i$ and $S' = \bigcup_{i=0}^{k-1} S_i'$;
  - The universe $U = \{t_0, \dots, t_{m-1}\}$ of size $m$.
- Auxiliary vertices $\mathrm{Aux}$:
  - One master bridge $B^* = \{b^*_0, \dots, b^*_5\}$ of size $6$;
  - For each $i \in \{0, \dots, k-1\}$, a shadow bridge $B_i = \{b_{i, 0}, \dots, b_{i, 5}\}$ of size $6$;
  - $C_0 = C_{0, 0} \cup C_{0, 1}$ of size $c = 4 M_0$, partitioned into two halves $C_{0, 0}$ and $C_{0, 1}$ of size $2 M_0$ each;
  - A padding set $P = \{p_0, \dots, p_{L-1}\}$ of size $L = 5 M_0$.

Total vertex count: $N = |V(H)| = 1 + k + 2kn + m + 6(k + 1) + 4 M_0 + 5 M_0 = O(k(m + k))$.

Add edges in nine stages:
1. **Co-matchings:** For each $i \in \{0, \dots, k-1\}$ and all $a, a' \in \{0, \dots, n-1\}$ with $a \neq a'$, add $s_{i, a} s'_{i, a'}$.
2. **Domination incidences:** For each $i \in \{0, \dots, k-1\}$, each $a \in \{0, \dots, m-1\}$, and each $t_b \in U$ such that $v_b \in N_{G_0}[v_a]$, add $s_{i, a} t_b$. (The remaining $n - m = 8k + 2 \ge 18$ vertices $s_{i, m}, \dots, s_{i, n-1} \in S_i$ have no edges to $U$.)
3. **Master hub $z$:** Join $z$ completely to $B^* \cup C_0$. Thus $\deg_H(z) = b + c = D$.
4. **Shadow hubs $z_i'$:** For each $i \in \{0, \dots, k-1\}$, join $z_i'$ completely to $B_i \cup C_0$. Thus $\deg_H(z_i') = b + c = D$.
5. **Master bridge $B^*$:** Join $B^*$ completely to $S$.
6. **Shadow bridges $B_i$:** For each $i \in \{0, \dots, k-1\}$, join $B_i$ completely to $S' \cup U \cup \bigcup_{j \neq i} S_j$.
7. **Coupling $C_0$ to $B^*, B_0, \dots, B_{k-1}$:** Join every $y \in C_{0, 0}$ to $\{b^*_r : r \in \{0, 1, 2\}\} \cup \bigcup_{i=0}^{k-1} \{b_{i, r} : r \in \{0, 1, 2\}\}$, and join every $y \in C_{0, 1}$ to $\{b^*_r : r \in \{3, 4, 5\}\} \cup \bigcup_{i=0}^{k-1} \{b_{i, r} : r \in \{3, 4, 5\}\}$.
8. **Round-robin padding into $P$:** Let $V_0 := C_0 \cup B^* \cup \bigcup_{i=0}^{k-1} B_i \cup S \cup S' \cup U$, ordered contiguously as:
   $$C_{0, 0},\; C_{0, 1},\; (b^*_0, b^*_1, b^*_2),\; (b^*_3, b^*_4, b^*_5),\; (b_{0,0}, b_{0,1}, b_{0,2}),\; (b_{0,3}, b_{0,4}, b_{0,5}),\; B_1, \dots, B_{k-1}, S, S', U.$$
   For each $v \in V_0$, let $\mathrm{def}(v) := D - \deg_{\mathrm{base}}(v)$, where $\deg_{\mathrm{base}}(v)$ is the degree after stages 1–7, and apply Lemma 2 to connect $V_0$ to $P$.
9. **Internal edges on $P$:** Apply Lemma 1 to complete each $p \in P$ from $\deg_{V_0}(p)$ to degree $D$.

### 5.3 Verification of Structural Properties of $H$

#### Lemma 3 (Well-Definedness and Exact $D$-Regularity of $H$)
For every $m \ge 1$ and $k \ge 2$, Stages 8 and 9 succeed and yield a simple, $D$-regular graph $H$.

**Proof.** We check the base degrees after Stages 1–7:
- $y \in C_0$: $\deg_{\mathrm{base}}(y) = (k + 1) + 3(k + 1) = 4k + 4$, so $\mathrm{def}(y) = 4 M_0 + 2 - 4k$. Since $4k \le M_0 / 12$, $\mathrm{def}(y) \in (3.9 M_0, 4 M_0 + 2] \subseteq [0, L]$.
- $x \in B^*$: $\deg_{\mathrm{base}}(x) = 1 + kn + 2 M_0$. Since $kn \le M_0 / 6$, $\mathrm{def}(x) = 2 M_0 + 5 - kn > \frac{11}{6} M_0$, and $3 \cdot \mathrm{def}(x) > \frac{11}{2} M_0 > 5 M_0 = L$.
- $x \in B_i$ ($0 \le i < k$): $\deg_{\mathrm{base}}(x) = 1 + (2k - 1)n + m + 2 M_0$. Since $(2k - 1)n + m + 1 < \frac{1}{3} M_0$, $\mathrm{def}(x) > \frac{5}{3} M_0 + 5$, and $3 \cdot \mathrm{def}(x) > 5 M_0 + 15 > L$.
- $s \in S_i$: $\deg_{\mathrm{base}}(s) = (n - 1) + |N_{G_0}[v_a]| + 6k \le n + m + 6k < M_0$, so $\mathrm{def}(s) \in (3 M_0, D] \subseteq [0, L]$.
- $s' \in S_i'$: $\deg_{\mathrm{base}}(s') = (n - 1) + 6k < M_0$, so $\mathrm{def}(s') \in (3 M_0, D] \subseteq [0, L]$.
- $t \in U$: $\deg_{\mathrm{base}}(t) \le kn + 6k < M_0$, so $\mathrm{def}(t) \in (3 M_0, D] \subseteq [0, L]$.

Now check Lemma 1's hypotheses on $P$:
- $\Sigma_{C_0} = 4 M_0 (4 M_0 + 2 - 4k)$, so by Lemma 2 every $p \in P$ has
  $$\deg_{C_0}(p) \ge \left\lfloor \frac{4 M_0 (4 M_0 + 2 - 4k)}{5 M_0} \right\rfloor = \left\lfloor \frac{16}{5} M_0 + \frac{8 - 16k}{5} \right\rfloor > 3 M_0,$$
  and $\deg_{C_0}(p) \le \lceil \frac{16}{5} M_0 + \frac{8}{5} \rceil \le \frac{16}{5} M_0 + 2$.
- $|V_0 \setminus C_0| = 2kn + m + 6(k + 1) < \frac{1}{3} M_0$, and each $v \in V_0 \setminus C_0$ has $\mathrm{def}(v) \le D = 4 M_0 + 6$, so $\Sigma_{V_0 \setminus C_0} < \frac{1}{3} M_0 (4 M_0 + 6) = \frac{4}{3} M_0^2 + 2 M_0$. Hence
  $$\frac{\Sigma_{V_0}}{L} = \frac{\Sigma_{C_0} + \Sigma_{V_0 \setminus C_0}}{5 M_0} < \frac{16}{5} M_0 + 2 + \frac{4}{15} M_0 + \frac{2}{5} = \frac{52}{15} M_0 + \frac{12}{5}.$$
  Therefore, for every $p \in P$, $\mathrm{need}(p) = D - \deg_{V_0}(p)$ satisfies
  $$\mathrm{need}(p) \ge (4 M_0 + 6) - \left(\frac{52}{15} M_0 + 3\right) = \frac{8}{15} M_0 + 3 \ge 163 \ge 2,$$
  and since $\deg_{V_0}(p) \ge \deg_{C_0}(p) > 3 M_0$,
  $$\mathrm{need}(p) < (4 M_0 + 6) - 3 M_0 = M_0 + 6 < \frac{5}{2} M_0 - 2 = \frac{L}{2} - 2.$$
- By Lemma 2(2), $\mathrm{need}(p) \in \{r_{\min}, r_{\min} + 1\}$ for all $p \in P$. Since $D$ is even, $N D$ is even, so $\sum_{p \in P} \mathrm{need}(p) = N D - 2|E_{\text{stages 1--8}}|$ is even. By Lemma 1, Stage 9 succeeds and $H$ is simple and $D$-regular. $\square$

#### Lemma 4 (Exact Distance Structure of $H$)
The graph $H$ has $\mathrm{diam}(H) = 3$, and the exact set of unordered pairs at distance $3$ in $H$ is
$$\mathcal{D}_3(H) = \big\{ \{z, u\} : u \in S' \cup U \big\} \;\cup\; \bigcup_{i=0}^{k-1} \big\{ \{z_i', s\} : s \in S_i \big\}.$$
In particular, every $x \in \mathrm{Aux}$ has $d_H(x, v) \le 2$ for all $v \in V(H)$.

**Proof.** We verify all pairwise distances directly:
1. **Pairs in $\mathcal{D}_3(H)$ have distance $3$:**
   - $N_H(z) = B^* \cup C_0$, while for any $u \in S' \cup U$, $N_H(u) \subseteq S \cup \bigcup_{i=0}^{k-1} B_i \cup P$. These neighborhoods are disjoint and $z u \notin E(H)$, so $d_H(z, u) \ge 3$. For $u = s'_{i, a} \in S_i'$, choosing any $a' \neq a$ gives the length-$3$ path $z - b^*_0 - s_{i, a'} - s'_{i, a}$. For $u = t_b \in U$, $v_b \in N_{G_0}[v_b]$ gives the length-$3$ path $z - b^*_0 - s_{0, b} - t_b$. Thus $d_H(z, u) = 3$.
   - $N_H(z_i') = B_i \cup C_0$, while for $s = s_{i, a} \in S_i$, $N_H(s) \subseteq S_i' \cup U \cup B^* \cup \bigcup_{j \neq i} B_j \cup P$. These are disjoint and $z_i' s \notin E(H)$, so $d_H(z_i', s) \ge 3$. Picking $a' \neq a$ yields $z_i' - b_{i, 0} - s'_{i, a'} - s_{i, a}$ of length $3$, so $d_H(z_i', s) = 3$.
2. **All other pairs involving $z$ or $z_i'$ have distance $\le 2$:**
   - $z$ is adjacent to $B^* \cup C_0$; reaches $S$ via $B^*$; reaches $z_i'$, $B_i$, and every $p \in P$ via $C_0$ (since $\deg_{C_0}(p) > 3 M_0 \ge 1$).
   - $z_i'$ is adjacent to $B_i \cup C_0$; reaches $z$, $z_j'$ ($j \neq i$), $B^*$, $B_j$ ($j \neq i$), and every $p \in P$ via $C_0$; reaches $S'$, $U$, and $S_j$ ($j \neq i$) via $B_i$.
3. **All pairs inside $S \cup S' \cup U$ have distance $\le 2$:**
   - Any two vertices of $S$ share $B^*$; any two vertices of $S' \cup U$ share $B_0$. For $s \in S_i$ and $u \in S' \cup U$, since $k \ge 2$ there exists $j \neq i$, and both $s$ and $u$ are adjacent to $B_j$.
4. **All pairs involving $B^*, B_i, C_0$ have distance $\le 2$:**
   - $B^*$–$S$ and $B_i$–$(S' \cup U \cup \bigcup_{j \neq i} S_j)$: distance $1$.
   - $B^*$–$S'$ and $B^*$–$U$: distance $2$ via $S$ (every $s' \in S_i'$ has $n - 1 \ge 1$ neighbors in $S_i$, and every $t_b \in U$ has neighbor $s_{0, b} \in S_0$).
   - $B_i$–$S_i$: distance $2$ via $S_i'$ (every $s \in S_i$ has $n - 1 \ge 1$ neighbors in $S_i'$).
   - $B^*$–$B^*$, $C_0$–$C_0$, $B^*$–$C_0$: distance $\le 2$ via $z$; $B_i$–$B_i$ and $B_i$–$C_0$: distance $\le 2$ via $z_i'$.
   - $B^*$–$B_i$: pick $j \neq i$ ($k \ge 2$); both are joined to $S_j$, so distance $2$.
   - $B_i$–$B_j$ ($i \neq j$): both are joined to $U$, so distance $2$.
   - $C_0$–$S$: every $y \in C_0$ has a neighbor in $B^*$, which is joined to $S$, so distance $2$.
   - $C_0$–$(S' \cup U)$: every $y \in C_0$ has a neighbor in $B_0$, which is joined to $S' \cup U$, so distance $2$.
5. **All pairs involving $P$ have distance $\le 2$:**
   - By Lemma 2(3) and the contiguous ordering in Stage 8:
     - $C_{0, 0}$ and $C_{0, 1}$ each have deficit $2 M_0(4 M_0 + 2 - 4k) > 7 M_0^2 > L$, so every $p \in P$ has a neighbor in $C_{0, 0}$ (joined to $b^*_{0..2}$ and $b_{i,0..2}$) and a neighbor in $C_{0, 1}$ (joined to $b^*_{3..5}$ and $b_{i,3..5}$). Thus $d_H(p, x) \le 2$ for all $x \in B^* \cup \bigcup_{i=0}^{k-1} B_i$.
     - The contiguous triples $(b^*_0, b^*_1, b^*_2)$ and $(b^*_3, b^*_4, b^*_5)$ each have total deficit $3 \cdot \mathrm{def}(b^*_r) > \frac{11}{2} M_0 > L$, so every $p \in P$ has a neighbor in $\{b^*_0, b^*_1, b^*_2\}$ (joined to $C_{0, 0}$ and $S$) and a neighbor in $\{b^*_3, b^*_4, b^*_5\}$ (joined to $C_{0, 1}$). Thus $d_H(p, y) \le 2$ for all $y \in C_0$ and $d_H(p, s) \le 2$ for all $s \in S$.
     - The contiguous triple $(b_{0, 0}, b_{0, 1}, b_{0, 2})$ of $B_0$ has total deficit $> 5 M_0 + 15 > L$, so every $p \in P$ has a neighbor in $B_0$, which is joined to $S' \cup U$. Thus $d_H(p, u) \le 2$ for all $u \in S' \cup U$.
     - For any $p_1, p_2 \in P$, $\deg_{C_0}(p_1) + \deg_{C_0}(p_2) > 3 M_0 + 3 M_0 = 6 M_0 > 4 M_0 = |C_0|$, so by the pigeonhole principle $p_1$ and $p_2$ share a common neighbor in $C_0$, giving $d_H(p_1, p_2) \le 2$.

This exhausts all pairs of vertices in $H$. $\square$

Since $H$ is $D$-regular of diameter $3$, setting $\tau := 2(N - 1) - D$ gives, for every $v \in V(H)$,
$$\sigma_H(v) = D + 2(N - 1 - D - n_3(v)) + 3 n_3(v) = \tau + n_3(v),$$
where $n_3(v) = |\{u \in V(H) : d_H(v, u) = 3\}|$ equals:
$$n_3(v) = \begin{cases}
0 & \text{if } v \in \mathrm{Aux}, \\
1 & \text{if } v \in S \cup S' \cup U, \\
n & \text{if } v \in \{z_0', \dots, z_{k-1}'\}, \\
kn + m & \text{if } v = z.
\end{cases}$$

### 5.4 Equivalence Proof (Completeness and Soundness)

#### Lemma 5 (Equivalence)
$G_0$ has a dominating set of size at most $k$ if and only if $H$ can be made distance-balanced by adding at most $2k$ edges.

**Proof.**
**($\Rightarrow$) Completeness.** Suppose $U_0 \subseteq V(G_0)$ is a dominating set of $G_0$ with $1 \le |U_0| \le k$. Choose indices $a_0, \dots, a_{k-1} \in \{0, \dots, m-1\}$ so that $\{v_{a_0}, \dots, v_{a_{k-1}}\} = U_0$ (repeating elements of $U_0$ if $|U_0| < k$). Add the $2k$ edges
$$F := \{ z s_{i, a_i},\; z_i' s'_{i, a_i} : 0 \le i < k \}.$$
For any vertex $v \in V(H)$, let $\Delta \sigma(v) := \sigma_H(v) - \sigma_{H+F}(v)$. Since $H$ has diameter $3$, a distance $d_H(u, v) \le 2$ decreases in $H + F$ only if $uv \in F$ (drop $1$), and a distance $d_H(u, v) = 3$ decreases by $2$ if $uv \in F$ or by $1$ if $u$ and $v$ acquire a common neighbor in $H + F$. We compute $\Delta \sigma(v)$ for every $v \in V(H)$:
1. $v \in \mathrm{Aux}$: $n_3(v) = 0$ and $v \notin V(F)$, so $\Delta \sigma(v) = 0 = n_3(v)$.
2. $t_b \in U$: $t_b \notin V(F)$ and $z$ is its unique vertex at distance $3$ in $H$. Since $U_0$ dominates $v_b$, there exists $i$ with $v_b \in N_{G_0}[v_{a_i}]$, so $s_{i, a_i} t_b \in E(H)$ and $z - s_{i, a_i} - t_b$ has length $2$ in $H + F$. Hence $\Delta \sigma(t_b) = 1 = n_3(t_b)$.
3. $s = s_{i, a} \in S_i$: $z_i'$ is its unique vertex at distance $3$ in $H$.
   - If $a = a_i$: $z s_{i, a_i} \in F$ lowers $d(s, z)$ from $2$ to $1$ (drop $1$). Can $d_{H+F}(s, z_i') \le 2$? Since $N_H(z_i') = B_i \cup C_0$ is disjoint from $N_H(s) \cup \{z\}$ and the unique edge of $F$ incident to $z_i'$ is $z_i' s'_{i, a_i}$ while $s_{i, a_i} s'_{i, a_i} \notin E(H)$ (by the co-matching), no length-$2$ path from $s_{i, a_i}$ to $z_i'$ exists in $H + F$. Thus $\Delta \sigma(s_{i, a_i}) = 1 = n_3(s_{i, a_i})$.
   - If $a \neq a_i$: $s \notin V(F)$, and by the co-matching $s_{i, a} s'_{i, a_i} \in E(H)$, so $s_{i, a} - s'_{i, a_i} - z_i'$ has length $2$ in $H + F$. Thus $\Delta \sigma(s_{i, a}) = 1 = n_3(s_{i, a})$.
4. $s' = s'_{i, a} \in S_i'$: $z$ is its unique vertex at distance $3$ in $H$.
   - If $a = a_i$: $z_i' s'_{i, a_i} \in F$ lowers $d(s', z_i')$ from $2$ to $1$ (drop $1$). Since $N_H(z) = B^* \cup C_0$ is disjoint from $N_H(s') \cup \{z_i'\}$, and the edges of $F$ incident to $z$ are $z s_{j, a_j}$ ($0 \le j < k$), none of which is adjacent to $s'_{i, a_i}$ in $H$ (for $j = i$ by the co-matching; for $j \neq i$ because no edges exist between $S_j$ and $S_i'$), $d_{H+F}(s'_{i, a_i}, z) = 3$. Thus $\Delta \sigma(s'_{i, a_i}) = 1 = n_3(s'_{i, a_i})$.
   - If $a \neq a_i$: $s' \notin V(F)$, and $s'_{i, a} - s_{i, a_i} - z$ has length $2$ in $H + F$. Thus $\Delta \sigma(s'_{i, a}) = 1 = n_3(s'_{i, a})$.
5. $z_i'$: By cases 3 and 4, $d_{H+F}(z_i', s'_{i, a_i}) = 1$ (drop $1$), $d_{H+F}(z_i', s_{i, a}) = 2$ for the $n - 1$ indices $a \neq a_i$ (drop $n - 1$), $d_{H+F}(z_i', s_{i, a_i}) = 3$ (drop $0$), and no other distance from $z_i'$ changes. Thus $\Delta \sigma(z_i') = 1 + (n - 1) = n = n_3(z_i')$.
6. $z$: By cases 2, 3, 4, $d_{H+F}(z, s_{i, a_i}) = 1$ for all $i$ (drop $k$), $d_{H+F}(z, s'_{i, a}) = 2$ for all $i$ and $a \neq a_i$ (drop $k(n - 1)$), $d_{H+F}(z, s'_{i, a_i}) = 3$ (drop $0$), $d_{H+F}(z, t_b) = 2$ for all $t_b \in U$ (drop $m$), and no other distance from $z$ changes. Thus $\Delta \sigma(z) = k + k(n - 1) + m = kn + m = n_3(z)$.

Hence $\sigma_{H+F}(v) = \sigma_H(v) - \Delta \sigma(v) = \tau$ for **every** $v \in V(H)$, so $H + F$ is distance-balanced.

**($\Leftarrow$) Soundness.** Suppose $F \subseteq \binom{V(H)}{2} \setminus E(H)$ satisfies $|F| \le 2k$ and $H + F$ is distance-balanced.

*Step 1 ($F$ is disjoint from $\mathrm{Aux}$).* Since $|\mathrm{Aux}| > 9 M_0 > 4k \ge 2|F|$, there exists $x_0 \in \mathrm{Aux}$ with $\deg_F(x_0) = 0$. Because $n_3(x_0) = 0$ (Lemma 4), every vertex of $H$ is at distance at most $2$ from $x_0$, and $x_0$ acquires no new neighbors in $H + F$; hence $\sigma_{H+F}(x_0) = \sigma_H(x_0) = \tau$. Since $H + F$ is distance-balanced, $\sigma_{H+F}(v) = \tau$, i.e.,
$$\Delta \sigma(v) = n_3(v) \qquad \text{for all } v \in V(H).$$
For every $x \in \mathrm{Aux}$, $n_3(x) = 0$ implies $\Delta \sigma(x) \ge \deg_F(x)$ must be $0$, so $\deg_F(x) = 0$. Thus every edge of $F$ has both endpoints in $W$.

*Step 2 (Every shortcut of length $\le 2$ from $z$ or $z_i'$ starts with an edge of $F$).* Let $h \in \{z, z_0', \dots, z_{k-1}'\}$ and $u \in W$ with $d_H(h, u) = 3$. Any path $h - w - u$ of length $2$ in $H + F$ must have $h w \in F$: otherwise $h w \in E(H)$, so $w \in N_H(h) \subseteq \mathrm{Aux}$, which by Step 1 implies $w u \notin F$ and hence $w u \in E(H)$, contradicting $d_H(h, u) = 3$.

*Step 3 ($z$ has at least one $F$-neighbor in every $S_i$).* Let $F_z = \{y \in W : z y \in F\}$, and let $q = |\{i \in \{0, \dots, k-1\} : F_z \cap S_i \neq \emptyset\}|$. We upper-bound $\Delta \sigma(z)$:
- Each $y \in F_z$ contributes at most $2$ directly (at most $2|F_z| \le 4k$).
- Every $u \in S' \cup U$ with $d_{H+F}(z, u) = 2$ has a path $z - y - u$ with $y \in F_z$ (by Step 2) and either $y u \in E(H)$ or $y u \in F$.
  - Pairs with $y u \in F$ are bounded by $2|F| \le 4k$ (each edge of $F$ has $2$ endpoints).
  - Pairs with $y u \in E(H)$ and $u \in U$ contribute at most $|U| = m$.
  - Pairs with $y u \in E(H)$ and $u \in S_i'$ require $y \in N_H(u) \cap W = S_i$, so they can occur only for the $q$ indices $i$ with $F_z \cap S_i \neq \emptyset$, contributing at most $q n$.

Summing all contributions gives $\Delta \sigma(z) \le q n + m + 8k$. Since $\Delta \sigma(z) = kn + m$ and $n = m + 8k + 2 > 8k$, we cannot have $q \le k - 1$ (which would yield $(k-1)n + m + 8k < kn + m$). Therefore $q = k$: **$z$ has at least one edge of $F$ to every $S_i$ ($0 \le i < k$)**.

*Step 4 (Exact edge decomposition of $F$).* Let $F_0 := F \cap (\{z\} \times S)$. By Step 3, $|F_0| \ge k$, so $F_1 := F \setminus F_0$ satisfies $|F_1| \le 2k - k = k$. Fix any $i \in \{0, \dots, k-1\}$, and let $F_{z_i'} = \{y \in W : z_i' y \in F\}$. Note $F_{z_i'}$ is disjoint from $F_0$ (no edge of $F_0$ is incident to $z_i'$). By Step 2, every vertex $s \in S_i$ with $d_{H+F}(z_i', s) \le 2$ either lies in $F_{z_i'}$ or has a neighbor $y \in F_{z_i'}$ via $E(H) \cup F$. If $F_{z_i'} \subseteq \{z, z_0', \dots, z_{k-1}'\}$, then since $N_H(y) \subseteq \mathrm{Aux}$ for all $y \in \{z, z_0', \dots, z_{k-1}'\}$, no vertex of $F_{z_i'}$ has any $E(H)$-neighbor in $S_i$; hence $\Delta \sigma(z_i') \le |F_{z_i'}| + 2|F| \le 6k < n$, contradicting $\Delta \sigma(z_i') = n$.

Therefore, each $z_i'$ ($0 \le i < k$) is incident to at least one edge of $F_1$ whose other endpoint lies in $S \cup S' \cup U$. These $k$ edges are pairwise distinct and disjoint from $F_0$. Since $|F_0| \ge k$ and $|F_0| + |F_1| = |F| \le 2k$, we conclude:
- $|F| = 2k$, $|F_0| = k$, $|F_1| = k$;
- $F_0 = \{z s_{i, a_i} : 0 \le i < k\}$ for unique indices $a_0, \dots, a_{k-1} \in \{0, \dots, n-1\}$;
- $F_1 = \{z_i' w_i : 0 \le i < k\}$ for unique vertices $w_0, \dots, w_{k-1} \in S \cup S' \cup U$.

*Step 5 (Forcing $w_i = s'_{i, a_i}$).* Fix $i \in \{0, \dots, k-1\}$. Every edge of $F$ has one endpoint in $\{z, z_0', \dots, z_{k-1}'\}$, so no edge of $F$ connects $w_i$ to $S_i$. By Step 2, the only distances from $z_i'$ that drop are $d(z_i', w_i)$ (by $2$ if $w_i \in S_i$, else by $1$) and $d(z_i', s)$ for $s \in N_H(w_i) \cap S_i$ (by $1$ each):
- If $w_i \in S_i$: $S_i$ is an independent set, so $\Delta \sigma(z_i') = 2 < n$, impossible.
- If $w_i \in S_j \cup S_j'$ ($j \neq i$): $N_H(w_i) \cap S_i = \emptyset$, so $\Delta \sigma(z_i') = 1 < n$, impossible.
- If $w_i \in U$: $S_i$ contains $n - m = 8k + 2 \ge 2$ vertices with no edges to $U$, so $|N_H(w_i) \cap S_i| \le n - 2$ and $\Delta \sigma(z_i') \le 1 + (n - 2) = n - 1 < n$, impossible.

Hence $w_i \in S_i'$, say $w_i = s'_{i, b_i}$. Suppose for contradiction that $b_i \neq a_i$. Then $s_{i, a_i} s'_{i, b_i} \in E(H)$ by the co-matching, so in $H + F$ we have both $d_{H+F}(s_{i, a_i}, z) = 1 < 2 = d_H(s_{i, a_i}, z)$ and $d_{H+F}(s_{i, a_i}, z_i') = 2 < 3 = d_H(s_{i, a_i}, z_i')$ via $s_{i, a_i} - s'_{i, b_i} - z_i'$. Thus $\Delta \sigma(s_{i, a_i}) \ge 2 > 1 = n_3(s_{i, a_i})$, contradicting $\Delta \sigma(s_{i, a_i}) = n_3(s_{i, a_i})$. Therefore $b_i = a_i$ and $w_i = s'_{i, a_i}$ for all $i$.

*Step 6 (Domination of $G_0$).* For every $t_b \in U$, $t_b \notin V(F)$ and $\Delta \sigma(t_b) = n_3(t_b) = 1$ implies $d_{H+F}(z, t_b) = 2$. By Step 2 and Step 4, there exists $i \in \{0, \dots, k-1\}$ with $s_{i, a_i} t_b \in E(H)$. By Stage 2, this implies $a_i < m$ and $v_b \in N_{G_0}[v_{a_i}]$. Thus $U_0 := \{v_{a_i} : 0 \le i < k,\; a_i < m\}$ is a dominating set of $G_0$ of size at most $k$. $\square$

### 5.5 Completion of Proof of Theorem 1
The map $(G_0, k) \mapsto (H(G_0, k), 2k)$ runs in polynomial time, outputs a $D$-regular graph $H$ of diameter $3$ with $|V(H)| = O(k(m + k))$, and preserves YES/NO instances by Lemma 5 while mapping the parameter linearly ($k \mapsto 2k$). Since Dominating Set is W[2]-complete, DBEA parameterized by $k$ is W[2]-hard on regular diameter-$3$ graphs. Furthermore, if DBEA admitted an $f(k') |V(H)|^{o(k')}$-time algorithm, applying it to $(H(G_0, k), 2k)$ would solve Dominating Set in time
$$f(2k) \cdot \big(O(k(m + k))\big)^{o(2k)} = f'(k) \cdot m^{o(k)},$$
refuting ETH (Chen–Huang–Kanj–Xia 2006). $\square$

---

## 6. Proof of Theorem 2: FPT Algorithms for Strong-DBEA and Strong-DBED

**Proof of Theorem 2.** We present the algorithm for **Strong-DBEA**; the algorithm for **Strong-DBED** is completely dual.

Let $(G, k)$ be an instance of Strong-DBEA with $n = |V(G)|$ and $m = |E(G)|$. First check whether $G$ is already strongly distance-balanced (DDR) in $O(n(n + m))$ time via all-pairs BFS; if so, return YES; if not and $k = 0$, return NO. Assume $k \ge 1$.

- **Case 1 ($n \le 2k$).** There are at most $\binom{n}{2} \le \binom{2k}{2} < 2k^2$ non-edges in $G$. Enumerate all subsets $F \subseteq \binom{V(G)}{2} \setminus E(G)$ of size $1 \le |F| \le k$. The number of such subsets is at most
  $$\sum_{j=1}^{k} \binom{\binom{2k}{2}}{j} \le (2k^2 + 1)^k.$$
  For each $F$, test whether $G + F$ is DDR via all-pairs BFS in $O(n(n + m + k))$ time. Return YES if any $F$ succeeds, else NO.

- **Case 2 ($n > 2k$).** Suppose $F \subseteq \binom{V(G)}{2} \setminus E(G)$ has $|F| \le k$ and $G + F$ is DDR. Since $d_1(v) = \deg_{G+F}(v)$ is constant over all $v \in V(G)$, $G + F$ must be $D^*$-regular for some integer $D^*$. Adding edges cannot decrease degrees, so $D^* \ge \Delta(G) := \max_{v \in V(G)} \deg_G(v)$. On the other hand, $\sum_{v \in V(G)} \deg_F(v) = 2|F| \le 2k < n$, so there exists at least one vertex $v_0 \in V(G)$ with $\deg_F(v_0) = 0$. Hence
  $$D^* = \deg_{G+F}(v_0) = \deg_G(v_0) \le \Delta(G),$$
  forcing $D^* = \Delta(G)$ uniquely. Consequently, for every $v \in V(G)$, we must have $\deg_F(v) = \Delta(G) - \deg_G(v)$. Let $U := \{v \in V(G) : \deg_G(v) < \Delta(G)\}$ and $s := \sum_{v \in U} (\Delta(G) - \deg_G(v))$.
  - If $s$ is odd or $s > 2k$, no valid $F$ exists; return NO.
  - Otherwise, $|U| \le s \le 2k$, every edge of $F$ must have both endpoints inside $U$ (because every $v \notin U$ has $\deg_F(v) = 0$), and $|F| = s/2 \le k$. The number of candidate subsets $F \subseteq \binom{U}{2} \setminus E(G)$ of size $s/2$ is at most $\binom{\binom{2k}{2}}{k} \le (2k^2)^k$. Enumerate all such $F$ realizing the exact degree sequence $(\Delta(G) - \deg_G(v))_{v \in U}$ and check via all-pairs BFS in $O(n(n + m))$ time whether $G + F$ is DDR. Return YES iff one succeeds.

**Dual Case for Strong-DBED.** For $n \le 2k$, enumerate all $F \subseteq E(G)$ of size $1 \le |F| \le k$ (at most $(2k^2 + 1)^k$ subsets) and check whether $G - F$ is connected and DDR. For $n > 2k$, any DDR graph $G - F$ with $|F| \le k$ is $D^*$-regular with $D^* \le \delta(G) := \min_{v \in V(G)} \deg_G(v)$ and at least one untouched vertex $v_0$, forcing $D^* = \delta(G)$ uniquely. Setting $U := \{v \in V(G) : \deg_G(v) > \delta(G)\}$ and $s := \sum_{v \in U} (\deg_G(v) - \delta(G))$, if $s$ is odd or $s > 2k$ return NO; otherwise $|U| \le 2k$ and every edge of $F$ lies in $E(G[U])$, leaving at most $\binom{\binom{2k}{2}}{k} \le (2k^2)^k$ candidate sets $F$ to test for connectivity and DDR in $O(n(n + m))$ time each.

In both problems, total running time is $O\big((2k^2 + 1)^k \cdot n(n + m)\big)$. $\square$

*(Remark: Notice why Theorem 2 does not contradict Theorem 1. In the Theorem 1 graph $H$, $H$ is already $D$-regular, so $U = \emptyset$, $s = 0$, and $H$ is not DDR — thus Strong-DBEA immediately returns NO on $(H, 2k)$, whereas DBEA returns YES whenever $G_0$ has a $k$-dominating set by producing a non-regular, diameter-$3$ distance-balanced graph $H + F$.)*

---

## 7. Proof of Theorem 3: NP-Completeness of DBED and Strong-DBED on Diameter-2 Graphs

Membership of DBED and Strong-DBED in NP is immediate (all-pairs BFS verifies connectivity and distance-balance / DDR in polynomial time). We prove NP-hardness of both problems simultaneously by a polynomial-time reduction from **$\mathrm{Dom}_3$** (Dominating Set on cubic graphs):
- **Input:** A cubic graph $G = (V, E)$ on $n$ vertices and an integer $k$.
- **Question:** Does $G$ have a dominating set of size at most $k$?

$\mathrm{Dom}_3$ is NP-complete (Garey & Johnson 1979). Since every cubic graph has even order, finitely many graphs have $n < 6$, and Reed's theorem (1996) guarantees a dominating set of size at most $\frac{3}{8} n$, we may assume without loss of generality that $n \ge 6$ is even and $2 \le k \le \lfloor 3n/8 \rfloor$.

### 7.1 Explicit Construction of the Diameter-2 Graph $H_{\mathrm{del}} = H_{\mathrm{del}}(G, k)$

Set:
$$a := 8n, \qquad b := 9n - 2k, \qquad c := \begin{cases} 12n & \text{if } 21n - k \text{ is even}, \\ 12n + 1 & \text{if } 21n - k \text{ is odd}, \end{cases} \qquad D := b + c + k, \qquad L := 14n.$$
Note that $D \in \{21n - k, 21n - k + 1\}$ is **even**, $L = 14n$ is divisible by $4$ (since $n$ is even), and $b = 9n - 2k \ge \frac{33}{4} n$.

Partition $V(H_{\mathrm{del}}) = W \cup \mathrm{Aux}$ where $W = \{z, w_0\} \cup V$ and $\mathrm{Aux} = A \cup B \cup C \cup P$ with $|A| = a$, $|B| = b$, $|C| = c$, $|P| = L$. Total vertex count $N = |V(H_{\mathrm{del}})| = 2 + n + a + b + c + L \le 44n - 2k + 3$.

Add edges in seven stages:
1. Place the edges of $G$ on $V$ (every $v \in V$ has degree $3$ inside $V$).
2. Join $z$ completely to $V \cup B \cup C$. Thus $\deg(z) = n + b + c = D + (n - k)$.
3. Join $w_0$ completely to $V \cup A \cup C$ (note $z w_0 \notin E(H_{\mathrm{del}})$). Thus $\deg(w_0) = n + a + c = D + k$ (since $b = n + a - 2k$).
4. Join $A$ completely to $V \cup C$.
5. Using Lemma 2 (round-robin), give every $x \in A$ exactly $2n$ neighbors in $B$, and give every $y \in B$ exactly $9n$ neighbors in $C$.
6. Let $V_0 := C \cup A \cup B \cup V$ (ordered contiguously as $C$, $A$, $B$, $V$). Assign target degree $\mathrm{target}(v) = D + 1$ for $v \in V$ and $\mathrm{target}(v) = D$ for $v \in C \cup A \cup B$, let $\mathrm{def}(v) := \mathrm{target}(v) - \deg_{\mathrm{base}}(v)$, and apply Lemma 2 to connect $V_0$ to $P$.
7. Apply Lemma 1 to complete each $p \in P$ from $\deg_{V_0}(p)$ to degree $D$.

### 7.2 Verification of Degrees, Diameter 2, and Common-Neighbor Redundancy

#### Lemma 6 (Structure of $H_{\mathrm{del}}$)
For every cubic graph $G$ on even $n \ge 6$ vertices and $2 \le k \le \lfloor 3n/8 \rfloor$, Stages 6 and 7 succeed and produce a simple graph $H_{\mathrm{del}}$ such that:
1. $\deg(z) = D + (n - k)$, $\deg(w_0) = D + k$, $\deg(v) = D + 1$ for all $v \in V$, and $\deg(x) = D$ for all $x \in \mathrm{Aux}$.
2. No vertex in $\mathrm{Aux} \cup \{w_0\}$ is adjacent to both $z$ and any vertex of $V$.
3. $\mathrm{diam}(H_{\mathrm{del}}) = 2$; moreover, every non-adjacent pair $\{u, v\}$ in $H_{\mathrm{del}}$ and every pair $\{w_0, v\}$ ($v \in V$) has at least $n + 1$ common neighbors in $H_{\mathrm{del}}$.

**Proof.** Using $2 \le k \le \frac{3}{8} n$, we have $20.625 n \le D \le 21n - 1$, $8.25 n \le b \le 9n - 4$, and $12n \le c \le 12n + 1$.

*Base degrees after Stages 1–5:*
- $v \in V$: $\deg_{\mathrm{base}}(v) = 3 + 1 + 1 + 8n = 8n + 5$, so $\mathrm{def}(v) = D + 1 - (8n + 5) \in [12.625 n - 4, \, 13n - 5] \subseteq [0, L]$.
- $x \in A$: $\deg_{\mathrm{base}}(x) = n + 1 + c + 2n = 3n + c + 1 \le 15n + 2$, so $\mathrm{def}(x) \ge 5.625 n - 2$ and $\mathrm{def}(x) \le 6n - 2 < L$.
- $y \in B$: by Lemma 2, $\deg_A(y) \in \{\lfloor 16n^2 / b \rfloor, \lceil 16n^2 / b \rceil\} \subseteq [\lfloor 16n/9 \rfloor, \lceil 64n/33 \rceil]$. Thus $\deg_{\mathrm{base}}(y) = 1 + \deg_A(y) + 9n \le 10.94 n + 2$, so $\mathrm{def}(y) \ge 9.68 n - 2$ and $\mathrm{def}(y) \le 10.23 n < L$.
- $y \in C$: by Lemma 2, $\deg_B(y) \in \{\lfloor 9nb / c \rfloor, \lceil 9nb / c \rceil\} \subseteq [6.18 n - 1, 6.75 n + 1]$. Thus $\deg_{\mathrm{base}}(y) = 2 + 8n + \deg_B(y) \le 14.75 n + 3$, so $\mathrm{def}(y) \ge 5.875 n - 3$ and $\mathrm{def}(y) \le 6.82 n < L$.

*Checking Lemma 1 on $P$ ($L = 14n$):*
- By Lemma 2(3), for every $p \in P$:
  - $\deg_C(p) \ge \lfloor c(5.875 n - 3) / (14n) \rfloor \ge \lfloor 5.035 n - 3 \rfloor \ge 5n - 3$;
  - $\deg_A(p) \ge \lfloor 8n(5.625 n - 2) / (14n) \rfloor \ge \lfloor 3.214 n - 2 \rfloor \ge 3n - 1$;
  - $\deg_B(p) \ge \lfloor 8.25n(9.68 n - 2) / (14n) \rfloor \ge \lfloor 5.70 n - 2 \rfloor \ge 5.5 n - 2$.
- Upper bound on $\deg_{V_0}(p)$:
  $$\Sigma_{V_0} \le n(13n) + 8n(6n) + 9n(10.23 n) + (12n + 1)(6.82 n) \le 235 n^2,$$
  so $\deg_{V_0}(p) \le \lceil 235 n / 14 \rceil \le 16.8 n + 1$. Therefore, for $n \ge 6$:
  $$\mathrm{need}(p) = D - \deg_{V_0}(p) \ge 20.625 n - 16.8 n - 1 = 3.825 n - 1 \ge 21 \ge 2.$$
- Lower bound on $\deg_{V_0}(p)$: summing the individual deficit lower bounds gives
  $$\Sigma_{V_0} = \Sigma_V + \Sigma_A + \Sigma_B + \Sigma_C \ge n(12.625 n - 4) + 8n(5.625 n - 2) + 8.25n(9.68 n - 2) + 12n(5.875 n - 3) = 207.98 n^2 - 72.5 n,$$
  so $\deg_{V_0}(p) \ge \lfloor (207.98 n - 72.5) / 14 \rfloor \ge 14.85 n - 6$. Hence
  $$\mathrm{need}(p) \le (21n - 1) - (14.85 n - 6) = 6.15 n + 5 \le 7n - 2 = \frac{L}{2} - 2$$
  for all $n \ge 9$, while for $n \in \{6, 8\}$ exact evaluation gives $\mathrm{need}(p) \le 36 \le 40$ ($n = 6$) and $\mathrm{need}(p) \le 49 \le 54$ ($n = 8$) (verified in [verify.py](verify.py)).
- Parity: $\sum_{v \in V(H_{\mathrm{del}})} \mathrm{target}(v) = (D + n - k) + (D + k) + n(D + 1) + (N - n - 2)D = N D + 2n$, which is **even** because $D$ is even. Thus $\sum_{p \in P} \mathrm{need}(p)$ is even, and Lemma 1 completes Stage 7 cleanly.

*Property (2):* $N(z) \cap (\mathrm{Aux} \cup \{w_0\}) = B \cup C$, while $N(V) \cap (\mathrm{Aux} \cup \{w_0\}) = \{w_0\} \cup A \cup P$, which are disjoint.

*Property (3) (All common-neighbor lower bounds $\ge n + 1$ for $n \ge 6$):*
- $\{z, w_0\}$: share $C$ ($c \ge 12n \ge n + 1$).
- $\{w_0, v\}$ ($v \in V$) and $\{v_1, v_2\}$ ($v_1, v_2 \in V$): share $A$ ($8n \ge n + 1$).
- $\{z, x\}$ ($x \in A$): share $C$ ($c \ge 12n \ge n + 1$).
- $\{z, p\}$ and $\{w_0, p\}$ ($p \in P$): share $N_C(p)$ ($\ge 5n - 3 \ge n + 1$).
- $\{p_1, p_2\}$ ($p_1, p_2 \in P$): by pigeonhole in $B$, $\deg_B(p_1) + \deg_B(p_2) - b \ge 2(5.5 n - 2) - (9n - 4) = 2n \ge n + 1$.
- $\{x, y\}$ ($x \in A, y \in B$): share $N_C(y)$ ($9n \ge n + 1$, since $A$ is joined to $C$).
- $\{x_1, x_2\}$ ($x_1, x_2 \in A$): share $C$ ($c \ge 12n \ge n + 1$).
- $\{y_1, y_2\}$ ($y_1, y_2 \in B$): by pigeonhole in $C$, $9n + 9n - (12n + 1) = 6n - 1 \ge n + 1$.
- $\{y_1, y_2\}$ ($y_1, y_2 \in C$): share $A$ ($8n \ge n + 1$).
- $\{x, y\}$ ($x \in A, y \in C$): all adjacent!
- $\{y, y'\}$ ($y \in B, y' \in C$, non-adjacent): share $N_A(y)$ ($\ge \lfloor 16n/9 \rfloor \ge n + 1$ for $n \ge 6$, since $\lfloor 96/9 \rfloor = 10 \ge 7$).
- $\{y, v\}$ ($y \in B, v \in V$) and $\{y, w_0\}$ ($y \in B$): share $N_A(y)$ ($\ge \lfloor 16n/9 \rfloor \ge n + 1$).
- $\{y, v\}$ ($y \in C, v \in V$): share $A$ ($8n \ge n + 1$).
- $\{p, v\}$ ($p \in P, v \in V$) and $\{p, y\}$ ($p \in P, y \in C$): share $N_A(p)$ ($\ge 3n - 1 \ge n + 1$).
- $\{p, x\}$ ($p \in P, x \in A$): share $N_C(p)$ ($\ge 5n - 3 \ge n + 1$).
- $\{p, y\}$ ($p \in P, y \in B$): by pigeonhole in $C$, $\deg_C(p) + 9n - (12n + 1) \ge (5n - 3) + 9n - 12n - 1 = 2n - 4 \ge n + 1$ (for $n \ge 6$, $2(6) - 4 = 8 \ge 7$).

Every non-adjacent pair has at least $n + 1 \ge 7$ common neighbors, so $\mathrm{diam}(H_{\mathrm{del}}) = 2$. $\square$

### 7.3 Equivalence Proof for Both DBED and Strong-DBED

#### Lemma 7 (Equivalence)
The following three statements are equivalent:
1. $G$ has a dominating set of size at most $k$;
2. $H_{\mathrm{del}}$ can be made strongly distance-balanced by deleting at most $n$ edges;
3. $H_{\mathrm{del}}$ can be made distance-balanced by deleting at most $n$ edges.

**Proof.**
**(1) $\Rightarrow$ (2):** Let $U \subseteq V$ be a dominating set of $G$ of size exactly $k$ (pad with arbitrary vertices if smaller), and let $X = V \setminus U$ (size $n - k$). Delete the $n$ edges
$$F := \{w_0 u : u \in U\} \cup \{z x : x \in X\}.$$
In $H_{\mathrm{del}} - F$, $\deg(z) = (D + n - k) - (n - k) = D$, $\deg(w_0) = (D + k) - k = D$, every $v \in V$ loses exactly $1$ edge so $\deg(v) = D$, and every $x \in \mathrm{Aux}$ keeps degree $D$. Thus $H_{\mathrm{del}} - F$ is $D$-regular.

We check $\mathrm{diam}(H_{\mathrm{del}} - F) = 2$:
- Every pair already non-adjacent in $H_{\mathrm{del}}$, as well as every pair $\{w_0, u\}$ ($u \in U$), had at least $n + 1$ common neighbors in $H_{\mathrm{del}}$ (Lemma 6(3)). Deleting $|F| = n$ edges can destroy at most $n$ edge-disjoint length-$2$ paths between any pair, leaving at least $1$ length-$2$ path.
- For each $x \in X$, since $U$ dominates $G$, there exists $u \in U$ with $ux \in E(G)$. Neither $zu$ nor $ux$ lies in $F$, so $z - u - x$ has length $2$ in $H_{\mathrm{del}} - F$.

Thus $H_{\mathrm{del}} - F$ is connected, $D$-regular, and has diameter $2$. By Lemma A, $H_{\mathrm{del}} - F$ is strongly distance-balanced.

**(2) $\Rightarrow$ (3):** Immediate, as every strongly distance-balanced graph is distance-balanced.

**(3) $\Rightarrow$ (1):** Suppose $F \subseteq E(H_{\mathrm{del}})$ has $|F| \le n$ and $H_{\mathrm{del}} - F$ is connected and distance-balanced. Set $\tau := 2(N - 1) - D$. Because $\mathrm{diam}(H_{\mathrm{del}}) = 2$, every vertex $v \in V(H_{\mathrm{del}})$ has initial transmission $\sigma_{H_{\mathrm{del}}}(v) = 2(N - 1) - \deg_{H_{\mathrm{del}}}(v) = \tau - (\deg_{H_{\mathrm{del}}}(v) - D)$.

- *Step 1 ($F$ avoids $\mathrm{Aux}$):* Since $|\mathrm{Aux}| > 42n > 2n \ge 2|F|$, some $x_0 \in \mathrm{Aux}$ has $\deg_F(x_0) = 0$. Every non-neighbor of $x_0$ has at least $n + 1$ common neighbors with $x_0$ in $H_{\mathrm{del}}$ (Lemma 6(3)), so deleting $|F| \le n$ edges preserves $d(x_0, y) = d_{H_{\mathrm{del}}}(x_0, y)$ for all $y \in V(H_{\mathrm{del}})$. Thus $\sigma_{H_{\mathrm{del}} - F}(x_0) = \sigma_{H_{\mathrm{del}}}(x_0) = \tau$. Since $H_{\mathrm{del}} - F$ is distance-balanced, every vertex $v$ satisfies $\sigma_{H_{\mathrm{del}} - F}(v) = \tau$, i.e., its transmission increase is
  $$\Delta^+ \sigma(v) := \sigma_{H_{\mathrm{del}} - F}(v) - \sigma_{H_{\mathrm{del}}}(v) = \deg_{H_{\mathrm{del}}}(v) - D.$$
  For every $x \in \mathrm{Aux}$, $\Delta^+ \sigma(x) \ge \deg_F(x)$ must equal $0$, so $\deg_F(x) = 0$. Hence $F \subseteq E(H_{\mathrm{del}}[W])$.

- *Step 2 (Exact edge counts):* Since $z w_0 \notin E(H_{\mathrm{del}})$, $F$ partitions into $F_z := F \cap (\{z\} \times V)$, $F_w := F \cap (\{w_0\} \times V)$, and $F_G := F \cap E(G)$.
  - For $w_0$: every non-neighbor of $w_0$ and every $v \in V$ has at least $n + 1$ common neighbors with $w_0$ in $H_{\mathrm{del}}$ (Lemma 6(3)). Hence deleting $F$ increases $d(w_0, y)$ by $1$ iff $w_0 y \in F_w$, and by $0$ otherwise. Thus $|F_w| = \Delta^+ \sigma(w_0) = k$.
  - For $z$: let $X_F := \{x \in V : z x \in F_z\}$. Every $y \notin V$ has at least $n + 1$ common neighbors with $z$ (or is adjacent to $z$ via an edge outside $F$), so $d_{H_{\mathrm{del}} - F}(z, y) = d_{H_{\mathrm{del}}}(z, y)$. For each $x \in X_F$, $d_{H_{\mathrm{del}} - F}(z, x) \ge 2$. Could $d_{H_{\mathrm{del}} - F}(z, x) \ge 3$ for some $x \in X_F$? If so, $\Delta^+ \sigma(x) \ge d_{H_{\mathrm{del}} - F}(z, x) - 1 \ge 2 > 1 = \deg_{H_{\mathrm{del}}}(x) - D$, a contradiction! Therefore $d_{H_{\mathrm{del}} - F}(z, x) = 2$ for every $x \in X_F$, and thus $|F_z| = |X_F| = \Delta^+ \sigma(z) = n - k$.
  - Since $|F_z| + |F_w| + |F_G| = |F| \le n$, we obtain $(n - k) + k + |F_G| \le n$, hence $F_G = \emptyset$ and $|F| = n$.

- *Step 3 (Partition and domination):* Every $v \in V$ has $\Delta^+ \sigma(v) = 1$, and because all pairs $\{v, y\}$ with $y \neq z$ have at least $n + 1$ common neighbors in $H_{\mathrm{del}}$ (or stay adjacent), $v$ must be incident to at least one edge of $F = F_z \cup F_w$. Since $|F_z| + |F_w| = n = |V|$, the sets $U_F := \{u \in V : w_0 u \in F_w\}$ (size $k$) and $X_F := \{x \in V : z x \in F_z\}$ (size $n - k$) must partition $V$. Finally, for every $x \in X_F$, we showed $d_{H_{\mathrm{del}} - F}(z, x) = 2$. By Lemma 6(2), no vertex of $\mathrm{Aux} \cup \{w_0\}$ is adjacent to both $z$ and $x$, so the length-$2$ path from $z$ to $x$ in $H_{\mathrm{del}} - F$ must be $z - u - x$ for some $u \in V \setminus X_F = U_F$ with $ux \in E(G)$. Hence $U_F$ is a dominating set of $G$ of size $k$. $\square$

Lemma 6 and Lemma 7 complete the proof of Theorem 3. $\square$

---

## 8. Computational Verification Summary

The self-contained standard-library script [verify.py](verify.py) executes cleanly under `python -O -W error verify.py` and prints `ALL CHECKS PASSED`:
- **Theorem 1:** Constructs $H(G_0, k)$ on multiple Dominating Set instances ($K_2 \cup K_1$, $P_4$, $C_5$), verifies exact $D$-regularity, exact diameter $3$, the exact set $\mathcal{D}_3(H)$ of distance-$3$ pairs, exact transmission uniformity $\sigma_{H+F}(v) = \tau$ after adding the $2k$ solution edges, failure of mismatched and non-dominating $2k$-edge sets, and verifies that Strong-DBEA returns NO on the exact same regular graph $H$.
- **Theorem 2:** Cross-checks both FPT algorithms (`solve_strong_dbea` and `solve_strong_dbed`) against exhaustive brute-force enumeration over $240+$ `(graph, k)` pairs covering both regimes $n \le 2k$ and $n > 2k$, with 100% agreement.
- **Theorem 3:** Constructs $H_{\mathrm{del}}(G, k)$ on four cubic graphs ($K_{3,3}$, triangular prism $K_3 \mathbin{\square} K_2$, cube $Q_3$, Petersen graph), verifies exact degrees, diameter $2$, absence of $\mathrm{Aux}$ common neighbors between $z$ and $V$, all common-neighbor counts $\ge n + 1$, exact $D$-regular diameter-$2$ DDR output after deleting the $n$ solution edges, and rejection of non-dominating sets.

---

## 9. Honest Difficulty Rating

**Difficulty Rating: 4.0 / 10** (on the `10 = GRH` scale).

- **Why not higher:** The proof uses purely combinatorial/graph-theoretic methods (a novel co-matching choice gadget for Theorem 1, degree-locking for Theorem 2, and a diameter-2 common-neighbor redundancy frame for Theorem 3) rather than deep algebraic, analytic, or structural-graph-minor machinery.
- **Why not lower:** Cabello posed the parameterized complexity of DBEA at Dagstuhl Seminar 09511 (2009/2010), and Cabello & Lukšič (2011) highlighted both the parameterized complexity of DBEA and the NP-hardness of DBED as main open problems; both remained unresolved for 15+ years. Overcoming the $n + k$ matching bottleneck of Cabello–Lukšič (2011) to achieve a pure $2k$-edge budget required identifying the exact structural obstruction (a single added edge cannot balance symmetric vertices alone) and inventing the co-matching choice gadget, yielding W[2]-hardness + tight ETH bounds + two sharp dichotomies (DBEA vs. Strong-DBEA under parameterization; diameter-2 addition vs. deletion classically).

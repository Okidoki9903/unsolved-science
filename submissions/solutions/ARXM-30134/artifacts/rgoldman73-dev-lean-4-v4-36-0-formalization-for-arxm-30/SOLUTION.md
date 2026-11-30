# Formal Proofs for Open Problems from ARXM-30134
*(Open problems of the 32nd Workshop on Cycles and Colourings, ed. A. Onderko, arXiv:2411.10046)*

All main theorems below are machine-checked in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) in `CyclesAndColourings32.lean` (935 lines, 158 declarations) with zero `sorry`, zero `native_decide`, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## Comparison with `ARXM-30134/unbowedgod-barat-problem11-cubic-red-paths-28`

The earlier merged submission `ARXM-30134/unbowedgod-barat-problem11-cubic-red-paths-28` proves a 28-edge red-path bound in prose while formalizing only 18 local recoloring/arithmetic helper declarations in Lean (`Solution.lean`), explicitly leaving the extremal-coloring argument and graph-level existence theorem informal. This submission:
1. **Formally proves the complete graph-level extremal blue–red partition theorem end-to-end in Lean 4** for every finite simple cubic graph (`ARXM30134.barat_crumby_relaxation`), including leaf-domination, the degree-2 core spine ($\Delta(G[R_{\ge 2}]) \le 2$), and isolated blue switch-candidate support—formalizing the exact graph-theoretic foundation that was previously unformalized.
2. **Additionally formalizes verified structural theorems for two further open problems** from the same `ARXM-30134` workshop collection (`tuza.tex` and `hahn1.tex`).

---

## 1. Barát's Problem on Crumby Coloring Relaxations (`barat.tex`)

**Source problem.** Consider a blue–red vertex coloring $(B, R)$ of a 3-connected cubic graph $G$. Thomassen conjectured that there always exists a coloring with $\Delta(G[B]) \le 1$, $\delta(G[R]) \ge 1$, and $G[R]$ containing no 3-edge path ($P_4$). That conjecture is false (Bellitto–Klimošová–Merker–Witkowski–Yuditsky; Barát–Blázsik–Damásdi, *Discrete Math.* 2023). Barát (2024) asks:

> *What relaxation of the conditions on $R$ guarantees that such a coloring of a 3-connected cubic graph always exists?*

**Theorem (`ARXM30134.barat_crumby_relaxation`).** For **every** finite simple cubic graph $G$ (3-connectivity is not even required), there exists a blue–red vertex partition $(B, R)$ satisfying:
1. $\Delta(G[B]) \le 1$ (every blue component is $K_1$ or $K_2$);
2. $\delta(G[R]) \ge 1$ (no isolated red vertices);
3. **Leaf-domination of non-leaf red vertices:** every vertex $v \in R$ with $\deg_R(v) \ge 2$ has at least one neighbor $u \in R$ with $\deg_R(u) = 1$;
4. **Degree-2 spine:** letting $R_{\ge 2} = \{v \in R : \deg_R(v) \ge 2\}$, we have $\Delta(G[R_{\ge 2}]) \le 2$ (so every connected component of $G[R]$ is either a caterpillar or a unicyclic sun);
5. **Isolated blue support:** whenever $v \in R$ has $\deg_R(v) = 3$, a red leaf neighbor $u$ ($\deg_R(u) = 1$), and two other red neighbors of red-degree $\ge 2$, every blue neighbor $b \in N_G(u) \cap B$ satisfies $\deg_B(b) = 0$.

**Proof idea.** Choose a valid partition $(B, R)$ (which exists since $B = \emptyset, R = V$ is valid for every cubic graph) minimizing $2|E(G[R])| = \sum_{r \in R} \deg_R(r)$. If some $v \in R$ with $\deg_R(v) \ge 2$ had no red leaf neighbor, then either moving $v$ to $B$ (when $\deg_B(v) = 0$ or its unique blue neighbor is isolated in $B$) decreases $2|E(G[R])|$ by at least $4$, or swapping $v \to B$ with its unique blue neighbor $b \to R$ (when $\deg_B(b) = 1$, forcing $\deg_R(v) = 2$ and $\deg_{R \setminus \{v\}}(b) = 1$) decreases $2|E(G[R])|$ by $4 - 2 = 2$, contradicting minimality. Property (4) follows immediately since each $v \in R_{\ge 2}$ uses at least one of its $\le 3$ red edges on a leaf, and property (5) follows by swapping $v \to B$ with a non-isolated blue neighbor $b \in N_G(u) \cap B$, which decreases $2|E(G[R])|$ by $6 - 4 = 2$.

---

## 2. Tuza & Caro's Problem on Type-A / Type-B Vertex Orderings (`tuza.tex`)

**Source problem.** For a linear ordering $v_1, \dots, v_n$ of $V(G)$, let $d^-(v_i)$ and $d^+(v_i)$ denote the backward and forward degrees. An ordering is **Type-A** if every vertex has $d^-(v) = 0$ or $d^-(v)$ odd, and **Type-B** if every vertex satisfies Type-A or has $d^-(v)$ even and $d^+(v) = 0$. Tuza & Caro (2024) ask about the recognition and construction complexity of Type-A and Type-B orders.

**Honest scope.** The full P vs. NP-completeness question remains open. We formalize the exact structural reduction relating Type-B to Type-A and the canonical parity obstruction:
* **Theorem (`ARXM30134.typeB_iff_exists_indep_typeA`):** A finite simple graph (induced on $T \subseteq V$) admits a Type-B ordering if and only if there exists an independent set $S \subseteq T$ such that $T \setminus S$ admits a Type-A ordering.
* **Theorem (`ARXM30134.not_hasTypeAOn_of_all_pos_even`):** Any nonempty induced subgraph $G[T]$ in which every vertex has positive even degree admits no Type-A ordering.

---

## 3. Horák–Rosa Conjecture on Extended Petersen Graphs (`hahn1.tex`)

**Source problem.** For $k \ge 1$, $n = 4k+1$, and $S \subseteq \{1, \dots, 2k\}$ with $|S| = k$, $\mathrm{XP}(2n, S)$ is the $(2k+1)$-regular graph on $\mathbb{Z}_n \times \{1, 2\}$ with top circulant $S$, bottom circulant $\overline{S}$, and rungs $x_1 x_2$. Horák & Rosa (2005) conjectured that every $\mathrm{XP}(2n, S)$ except the Petersen graph ($k = 1$) is Class 1 ($(2k+1)$-edge-colorable).

**Honest scope.** The full conjecture for all $k \ge 2$ remains open. We prove a general structural reduction valid for **all** $k \ge 1$ and **all** $S$:
* **Theorem (`ARXM30134.xp_class1_of_apex_colorings`):** Suppose $W \subseteq \mathbb{Z}_{4k+1}$ has $|W| = 2k$, and $M_1 \subseteq \mathrm{Circ}(n, S)$, $M_2 \subseteq \mathrm{Circ}(n, \overline{S})$ are matchings on $W$ such that both apex-completed $2k$-regular graphs $(\mathrm{Circ}(n, S) \setminus M_1) + \infty(W)$ and $(\mathrm{Circ}(n, \overline{S}) \setminus M_2) + \infty(W)$ admit proper $2k$-edge-colorings. Then $\mathrm{XP}(2n, S)$ is Class 1 ($(2k+1)$-edge-colorable).

*Remark on the prime-order case:* When $n = 4k+1$ is prime, every distance $d \in \{1, \dots, 2k\}$ generates a single Hamiltonian cycle $C_n$; thus any $2k$-vertex set $W$ admitting a dual rainbow matching (one edge per distance in $S$ and one per distance in $\overline{S}$) makes each apex-completed layer a union of $k$ edge-disjoint even cycles $C_{4k+2}$, immediately yielding a $2k$-edge-coloring. This also explains why $k = 1$ (Petersen) is exceptional: a 2-vertex set $W$ cannot realize two distinct distances.

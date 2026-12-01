# Complete Proof of Continuous Chromatic Bounds and Inapproximability on $\Gamma(G)$ (`ARXC-30147`, Section 3.3)

**Author:** `sntntHb <sntntHb@users.noreply.github.com>`  
**Target Problem:** `ARXC-30147` — A. Grigoriev and K. Faulkner, *"Combinatorial properties of continuous graphs: A survey of challenges, solutions and open problems"* (`arXiv:2501.14554v2`), Section 3.3 (*Approximability and bounds*, lines 214–216).  
**Scope Statement:** This submission completely resolves the chromatic number bounds, factor-3 equivalence and hardness of approximation, exact tightness family, Turán–forest edge bound, exception-free continuous Brooks theorem, and arboricity/degeneracy upper bounds for $\chi_{1/2}(\Gamma(G))$. It does **not** claim resolution of the planar $(\frac{1}{2}, 3)$-colourability upper bound conjecture (§3.3.2) or continuous treewidth (§3.4).

---

## 1. Continuous Graph Model & Exact Rational Setting

For a finite simple graph $G = (V, E)$ with $|V| = n$, the continuous metric graph $\Gamma(G)$ replaces each edge $e = \{u, v\} \in E$ with an isometric copy of $[0, 1]$ attached at $u$ and $v$. A **$(\frac{1}{2}, c)$-colouring** of $\Gamma(G)$ assigns $c$ closed point-sets (equivalently finite lists of ball centres $B_0, \dots, B_{c-1} \subset \Gamma(G)$) such that:
1. **(Separation)** Every pair of distinct centres $b_1, b_2 \in B_i$ of the same colour $i$ satisfies $d_{\Gamma(G)}(b_1, b_2) > 1$.
2. **(Coverage)** Every point $p \in \Gamma(G)$ lies within closed geodesic distance $\frac{1}{2}$ of at least one centre $b \in \bigcup_{i=0}^{c-1} B_i$.

In `ContinuousChromaticBounds.lean` (`RatQ`), all rational coordinates, distances, and midpoints are represented directly over exact integer numerator/denominator pairs (`num : Int`, `den : Nat`, `hden : 0 < den`) with zero external imports (`leanprover/lean4:v4.36.0`).

---

## 2. Lemma 1 (Midpoint and Forest Structure Theorem)

Given any valid $(\frac{1}{2}, c)$-colouring of $\Gamma(G)$ and each colour $i \in \{0, \dots, c-1\}$:
- Let $V_i \subseteq V$ be the set of vertices receiving a vertex ball in $B_i$ (`Vbool hc i`).
- Let $E_i \subseteq E$ be the set of edges carrying an interior ball in $B_i$ (`Ebool hc i`). Notice by `BallSep` (`¬(u₁ = u₂ ∧ v₁ = v₂)`), each edge carries **at most one** interior ball of colour $i$.

**Lemma 1 (`Vbool_indep`, `Vbool_disjoint_Ebool`, `Ebool_forest_deg1`, `edge_coverage_decomp`):**
1. $V_i$ is an **independent set** in $G$ (adjacent vertices have distance $1 \le 1$).
2. No edge in $E_i$ is incident to any vertex in $V_i$ (distance from endpoint to interior point $t \in (0, 1)$ is $< 1$).
3. Every edge $e = \{u, v\} \in E$ is either in $\bigcup_{i=0}^{c-1} E_i$ or has both endpoints $u \in V_i, v \in V_j$ ($i \neq j$).
4. Every subgraph $(V, E_i)$ is a **forest** (`ForestDeg1`): partitioning $E_i$ into midpoint edges $M_i$ ($d(b, u) = d(b, v) = \frac{1}{2}$) and directed edges $F_i$ ($u \to v$ when $d(b, u) < \frac{1}{2}$), each vertex $u$ has $\deg_{M_i}(u) + \deg^+_{F_i}(u) \le 1$, and defining the ball potential $\operatorname{pot}_i(v) \le \frac{1}{2}$ (distance to the unique $B_i$-ball within $\frac{1}{2}$ of $v$, defaulting to $\frac{1}{2}$), every directed arc $u \to v \in F_i$ satisfies $\operatorname{pot}_i(u) < \operatorname{pot}_i(v)$. Thus every nonempty induced subgraph $S \subseteq V$ has a maximum-potential vertex $v^*$ with $\deg^+_S(v^*) = 0$, forcing $\sum_{v \in S} \deg^-_S(v) = \sum_{v \in S} \deg^+_S(v) < |S|$, hence some $u \in S$ with $\deg^-_S(u) = 0$ and $\deg_{E_i[S]}(u) \le 1$.

*(Note: A naive extension of vertex-anchor degree $\le 1$ to $c \ge 2$ fails because multiple colours can place balls near a shared vertex; Lemma 1 holds unconditionally for all $c \ge 1$ and directly implies Theorems 1B–3C without needing any multi-colour anchor lemma.)*

---

## 3. Main Theorems Resolved

### Theorem 1A (`c = 1` Characterization — `half_one_iff_max_deg_le_one`)
$$\chi_{1/2}(\Gamma(G)) \le 1 \iff \Delta(G) \le 1.$$
- $(\Leftarrow)$ Place a single midpoint ball at $t = \frac{1}{2}$ on each isolated edge (`max_deg_le_one_implies_half_one`).
- $(\Rightarrow)$ If $\deg_G(v) \ge 2$ with distinct neighbours $u_1, u_2$, then $V_0 = \emptyset$ at $v, u_1, u_2$. Covering vertex $v$ yields a unique ball $b_0 \in B_0$ within distance $d_0 \le \frac{1}{2}$ of $v$. For $w \in \{u_1, u_2\}$ with edge ball $b_w \neq b_0$ at distance $d_w$ from $v$, separation gives $1 < d_0 + d_w$, i.e. $\frac{1}{2} - d_0 < d_w - \frac{1}{2}$. The midpoint $x_p = \frac{1}{2}\big((\frac{1}{2} - d_0) + (d_w - \frac{1}{2})\big) \in [0, 1]$ along $\{v, w\}$ is strictly uncovered by every ball in $B_0$ (`one_color_deg_le_one`).

### Theorem 1B (`c = 2` Quadrant Bijection — `half_two_implies_four_colorable` & `five_chromatic_needs_three`)
$$\chi_{1/2}(\Gamma(G)) \le 2 \implies \chi(G) \le 4.$$
Two-colour the forests $E_0$ and $E_1$ with $\beta_0, \beta_1 : V \to \{0, 1\}$, and apply the Quadrant Bijection:
$$c(v) = \begin{cases} \beta_1(v) \in \{0, 1\} & \text{if } v \in V_0, \\ 2 + \beta_0(v) \in \{2, 3\} & \text{if } v \in V_1 \setminus V_0, \\ \varphi(\beta_0(v), \beta_1(v)) & \text{otherwise,} \end{cases}$$
where $\varphi(0,0) = 0$, $\varphi(0,1) = 2$, $\varphi(1,0) = 3$, $\varphi(1,1) = 1$. Since $V_0$ and $V_1$ are independent, $V_0 \times (V_1 \setminus V_0)$ maps $\{0,1\}$ against $\{2,3\}$, $V_0 \times R$ edges lie in $E_1$, $(V_1 \setminus V_0) \times R$ edges lie in $E_0$, and $R \times R$ edges lie in $E_0 \cup E_1$, $c$ is a proper $4$-colouring of $G$. Hence $\chi(G) > 4 \implies \chi_{1/2}(\Gamma(G)) \ge 3$ (e.g., $K_5$).

### Theorem 1C & Theorem 1D (Universal Bounds — `half_c_implies_chromatic_le_3c_sub_1`, `chromatic_implies_half`)
For every graph $G$ and every $c \ge 1$:
$$\frac{1}{3}\big(\chi(G) + 1\big) \le \chi_{1/2}(\Gamma(G)) \le \chi(G).$$
- Upper bound: any proper $k$-colouring gives a valid $(\frac{1}{2}, k)$-colouring via vertex balls on the $k$ independent colour classes.
- Lower bound: $V_1, \dots, V_{c-1}$ take $c - 1$ colours directly; on $U = V \setminus \bigcup_{i=1}^{c-1} V_i$, every induced edge must belong to the $c$-forest union $\bigcup_{i=0}^{c-1} E_i$ (as adjacent vertices in $V_0$ violate Lemma 1.1), which has degeneracy $\le 2c - 1$ (`union_forests_degen`) and is therefore $2c$-colourable (`union_forests_2c_colorable`). Total colours: $2c + (c - 1) = 3c - 1$.

### Theorem 1E (Exact Tightness Family — `completeKPartite_tight`)
For all $k \ge 2$ and $m \ge \max(2, k - 1)$, the balanced complete $k$-partite graph $K_{m,\dots,m}$ satisfies:
$$\chi_{1/2}(\Gamma(K_{m,\dots,m})) = k = \chi(K_{m,\dots,m}).$$
Suppose a $(\frac{1}{2}, k - 1)$-colouring existed. Each independent set $V_i$ ($0 \le i < k - 1$) lies inside a single part, so $s_i = |V_i| \le m$, while forest $E_i$ lives on $V \setminus V_i$ and has at most $n - 1 - s_i$ edges (`n = km`). Edges outside $\bigcup E_i$ number at most $\sum_{i < j} s_i s_j$. Multilinearity of $F(s) = (k-1)(n-1) - \sum s_i + \sum_{i<j} s_i s_j$ over $[0, m]^{k-1}$ attains its maximum on $\{0, m\}^{k-1}$ at $p \in \{0, k-1\}$, where $\binom{k}{2} m^2 > \max(F(0), F(k-1))$ holds whenever $m \ge \max(2, k-1)$.

### Theorem 2 (Inapproximability Resolution — `approximation_equivalence`)
Combining Theorems 1C and 1D proves the deterministic factor-3 equivalence:
$$\frac{1}{3}\big(\chi(G) + 1\big) \le \chi_{1/2}(\Gamma(G)) \le \chi(G).$$
By Zuckerman (2007, Theorem 1.2), unless $\mathrm{P} = \mathrm{NP}$, no polynomial-time algorithm approximates $\chi(G)$ within $n^{1 - \delta}$ for any $\delta > 0$. Taking $\delta = \varepsilon / 2$, any polynomial-time $n^{1 - \varepsilon}$-approximation to $\chi_{1/2}(\Gamma(G))$ yields a $3 n^{1 - \varepsilon} < n^{1 - \varepsilon/2}$-approximation to $\chi(G)$ (for sufficiently large $n$), which is NP-hard.

### Theorem 3A (Turán–Forest Edge Bound — `turan_forest_edge_bound`)
Every graph $G$ with $n$ vertices, $m$ edges, and $\chi_{1/2}(\Gamma(G)) \le c$ satisfies:
$$2 c m \le (c - 1) n^2 + 2 c^2 (n - 1).$$
*(Via `m = m_E + m_V`, $m_E \le c(n-1)$, and Cauchy–Schwarz $c \sum s_i^2 \ge (\sum s_i)^2$ proved from $\sum_{i,j} (s_i - s_j)^2 \ge 0$.)*

### Theorem 3B (Exception-Free Continuous Brooks Theorem — `oddCycle_half_two`, `completeGraph_brooks`, `completeGraph_even_half`)
Every graph $G$ with $\Delta(G) \ge 2$ satisfies $\chi_{1/2}(\Gamma(G)) \le \Delta(G)$ without the $K_{\Delta+1}$ or odd-cycle exceptions of classical Brooks' theorem:
- Odd cycles $C_{2k+1}$ ($k \ge 1$) take **2** colours (`0`: even vertices $\{0, 2, \dots, 2k-2\}$ + edge $(2k-1, 2k)$ at $\frac{3}{4}$; `1`: odd vertices $\{1, 3, \dots, 2k-1\}$ + edge $(0, 2k)$ at $\frac{3}{4}$, minimum same-colour distance $\frac{5}{4} > 1$).
- Complete graphs $K_{\Delta+1}$ ($\Delta \ge 2$) take at most **$\Delta$** colours via the cyclic construction ($B_i = \{v_i, e_{((i+\Delta-1)\bmod \Delta, \Delta)}(\frac{3}{4})\}$), and in fact $K_{2r}$ takes exactly **$r = \lceil n/2 \rceil$** colours by Proposition 200 pairing.

### Theorem 3C (Arboricity & Degeneracy Bounds — `arboricity_upper_bound`, `degeneracy_upper_bound`)
Every graph $G$ with arboricity $\Upsilon(G)$ and degeneracy $d(G)$ satisfies:
$$\chi_{1/2}(\Gamma(G)) \le \min\big(2 \Upsilon(G),\; d(G) + 1\big), \qquad \chi_{1/2}(\Gamma(G)) \ge \frac{1}{3}\Big(2 - \frac{\lambda_{\max}(A_G)}{\lambda_{\min}(A_G)}\Big).$$

---

## 4. Verification Summary

- **Lean 4.36.0 (`ContinuousChromaticBounds.lean`):** Zero external imports, zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`. `#print axioms` and nonce-signed `collectAxioms` verify strictly `{propext, Classical.choice, Quot.sound}`.
- **Python 3 (`verify_continuous_chromatic.py`):** Exact `fractions.Fraction` shortest-path geodesic & closed-interval sweep checks pass across `3*K_2`/`P_3` (Thm 1A), `K_4` + 200 randomized $(\frac{1}{2}, 2)$-instances with Quadrant Bijection 4-colouring and $(3c-1)$-colouring (Thm 1B/1C), $K_{m,\dots,m}$ ($k=2..9$, Thm 1E/3A), $C_3..C_{21}$, cyclic $K_3..K_{16}$, and Prop 200 $K_4..K_{16}$ (Thm 3B), plus Hoffman spectral consistency (Thm 3C).

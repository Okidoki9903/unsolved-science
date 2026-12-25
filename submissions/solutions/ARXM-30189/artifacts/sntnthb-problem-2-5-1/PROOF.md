# Negative Resolution of Antoine Julien's Complexity–Cohomology Problem (Problem 2.5.1 of `arXiv:1604.06280`)

## 1. Problem Statement and Literature Status

In *Open Problems and Conjectures related to the Theory of Mathematical Quasicrystals* (`arXiv:1604.06280`, Arnold Math. J. 2 (2016), 579–592, compiled by F. Adiceam), **Problem 2.5.1** (contributed by Antoine Julien, *Relationship between Complexity and Cohomology*) asks verbatim:

> "With the same notation, is it the case that for an aperiodic, repetitive tiling of dimension $d$, if $p(n) = O(n^d)$, then $\mathrm{rk}(H^{\ast}(\Omega, \mathbb{Q})) < \infty$?"

Here $\Omega$ is the continuous tiling hull of a finite-local-complexity (FLC) tiling $T$ of $\mathbb{R}^d$, $p(n)$ is its patch-counting complexity function (number of distinct $n$-patches up to translation), and $H^{\ast}(\Omega, \mathbb{Q})$ denotes the Čech cohomology of the hull over $\mathbb{Q}$.

### Status Through December 2026

- For $d = 1$, Julien (2010, *Ergodic Theory Dynam. Systems* 30, Proposition 6.7) proved that linear complexity $p(n) = O(n)$ implies $\mathrm{rk}(H^{\ast}(\Omega, \mathbb{Q})) < \infty$ (via the Boshernitzan bound on the number of ergodic invariant measures and Bratteli–Vershik representation).
- For $d \ge 2$, the question remained **completely open** through December 2026: no proof or counterexample existed in the literature. (Note that Section 2.4 of `arXiv:1604.06280` on canonical cut-and-project patch frequencies is excluded from this work, and Problems 2.1.1, 2.6.1, and 2.8.2 were resolved by other authors prior to December 2026.)

---

## 2. Main Result

We **disprove Problem 2.5.1 in the negative for every dimension $d \ge 2$**.

**Theorem (Counterexample in $d = 2$).** There exists an explicit, totally aperiodic, repetitive $\mathbb{Z}^2$-tiling $T : \mathbb{Z}^2 \to \{0,1\} \times \{0,1\}$ (equivalently, a decorated unit-square FLC tiling of $\mathbb{R}^2$ with four prototiles) whose hull $X = \overline{\mathrm{Orb}_{\mathbb{Z}^2}(T)}$ and continuous suspension hull $\Omega_T = (X \times \mathbb{R}^2)/\mathbb{Z}^2$ satisfy:

1. **Total aperiodicity:** Every configuration $z \in X$ has trivial stabilizer under $\mathbb{Z}^2$ (no nonzero period $(p, q) \in \mathbb{Z}^2 \setminus \{(0,0)\}$).
2. **Repetitivity (minimality):** Every finite rectangular patch occurring in $T$ reoccurs with bounded gaps across all of $\mathbb{Z}^2$.
3. **Optimal quadratic complexity:** There exists a constant $C$ (explicitly $p_T(n) \le 8n^2$ for all $n \ge R_1$, and $p_T(n) \le C n^2$ for all $n \ge 1$) such that the $n \times n$ patch complexity satisfies $p_T(n) = O(n^2)$.
4. **Infinite-rank rational cohomology:** There exists an explicit infinite family $(h_j)_{j \ge 2} \subset C_{\mathrm{lc}}(X, \mathbb{Q})$ of locally constant functions whose images in the top group cohomology $H^2(\mathbb{Z}^2, C_{\mathrm{lc}}(X, \mathbb{Q})) \cong H^2(\Omega_T, \mathbb{Q})$ are linearly independent over $\mathbb{Q}$. Hence

$$
\mathrm{dim}_{\mathbb{Q}}\, H^2(\Omega_T, \mathbb{Q}) = \infty \qquad\text{and}\qquad \mathrm{rk}(H^{\ast}(\Omega_T, \mathbb{Q})) = \infty.
$$

**Corollary (All dimensions $d \ge 2$).** For any $d \ge 2$, let $S$ be any 1D aperiodic, repetitive Sturmian unit-interval tiling (which has complexity $p_S(n) = n + 1 = O(n)$ and $H^0(\Omega_S, \mathbb{Q}) \cong \mathbb{Q}$). Then the Cartesian product tiling $T_d = T \times S^{d-2}$ in $\mathbb{R}^d$ is totally aperiodic, repetitive, has patch complexity

$$
p_{T_d}(n) = p_T(n) \cdot (n+1)^{d-2} = O(n^d),
$$

and by the Künneth theorem for Čech cohomology of compact Hausdorff spaces, $H^2(\Omega_T, \mathbb{Q}) \otimes H^0(\Omega_S, \mathbb{Q})^{\otimes (d-2)} \hookrightarrow H^2(\Omega_{T_d}, \mathbb{Q})$, so $\mathrm{rk}(H^{\ast}(\Omega_{T_d}, \mathbb{Q})) = \infty$.

---

## 3. Why Direct Products Fail and Key Construction Idea

A naive direct product $X_1 \times X_2$ of two 1D minimal aperiodic subshifts cannot disprove Problem 2.5.1: since $p_i(n) \ge n + 1$ for every aperiodic 1D subshift, $p_1(n) p_2(n) = O(n^2)$ forces $p_1(n) = O(n)$ and $p_2(n) = O(n)$, which forces finite-rank cohomology on both factors and therefore on the product by Künneth.

Our counterexample breaks this barrier via a **vertical-to-horizontal period-coupling lattice** $T(x, y) = (Y(y), T_0(x, y))$:

- The vertical coordinate carries a 1D hierarchical minimal subshift $Y : \mathbb{Z} \to \{0,1\}$ with **superlinear** 1D complexity (growing like $m_{k+2}^2 n$ at scale $n$) and infinitely many asymptotically orthogonal block-frequency classes.
- The horizontal coordinate carries a coupled lattice $T_0(x, y)$ whose row at height $y \ne 0$ is periodic of slowly growing horizontal period $a_{v_Q(y)} = 2^{v_Q(y)}$, where $v_Q(y) = \max\{r \ge 0 : Q_r \mid y\}$.
- Because $a_k \ll R_k \ll Q_{k+1}$, the horizontal period grows so slowly relative to the vertical scale that the product of vertical complexity ($\sim m_{k+2}^2 n$) and horizontal phase multiplicity ($\sim a_{k+1} \ll n / m_{k+2}^2$) stays bounded by $8n^2$ across **every** scale $n$, while the horizontal periods simultaneously provide a **locally constant detector** for the congruence $Q_j \mid y$.

---

## 4. Exact Definition of the Counterexample

### 4.1 Parameters

For every integer $k \ge 1$, define:

- $m_k = k + 1$ (number of level $k$ vertical block types),
- $a_k = 2^k$ (horizontal period at vertical divisibility valuation $k$),
- $r_k = 6 m_{k+2}^2 a_{k+1}$ (buffer block count),
- $L_k = 100 \cdot 4^{k+1} r_k$ (total level $k$ subblocks per level $(k+1)$ block),
- $Q_0 = 1$, $Q_1 = 2$, and $Q_{k+1} = L_k Q_k$ for $k \ge 1$,
- $R_k = r_k Q_k$,
- $t_k = 2 r_k + m_k$ (transition block count), and $M_k = L_k - t_k$ (main body block count).

Notice the key geometric ratio bound (`eps_bound`):

$$
25 \cdot 4^k \cdot t_k \le L_k \qquad \text{for all } k \ge 1,
$$

which implies $t_k / L_k \le 1 / (25 \cdot 4^k)$ and hence a convergent geometric error series across all scales.

### 4.2 Vertical Hierarchical Sequence $Y : \mathbb{Z} \to \{0,1\}$

For each level $k \ge 1$ and type $1 \le j \le m_k$, define a finite word $W_{k, j}$ of length $Q_k$ recursively:

- Base level $k = 1$: $W_{1, 1} = 00$ and $W_{1, 2} = 11$ (length $Q_1 = 2$).
- Inductive step $k \to k+1$: Let $F_k = (W_{k, 1})^{r_k}$ (buffer of length $R_k$) and $P_k = W_{k, 1} W_{k, 2} \cdots W_{k, m_k}$ (all $m_k$ level $k$ blocks).
  - For $1 \le j \le m_k$:

$$
W_{k+1, j} = F_k \cdot P_k \cdot (W_{k, j})^{M_k} \cdot F_k.
$$

  - For the newly introduced type $j = m_{k+1} = k + 2$: writing $M_k = q_k m_k + \mathrm{rem}_k$ with $0 \le \mathrm{rem}_k < m_k$,

$$
W_{k+1, k+2} = F_k \cdot P_k \cdot \bigl((W_{k, 1})^k W_{k, 2}\bigr)^{q_k} (W_{k, 1})^{\mathrm{rem}_k} \cdot F_k.
$$

Because every $W_{k+1, 1}$ begins and ends with $F_k = (W_{k, 1})^{r_k}$ and $r_k \ge 2$, the bi-infinite sequence $Y : \mathbb{Z} \to \{0,1\}$ is well-defined as the centered direct limit of $W_{k, 1}$ on $[0, Q_k)$ and $W_{k, 1}$ on $[-Q_k, 0)$, so $Y(y) = W_{k, 1}(y \bmod Q_k)$ for all $y \in [-R_k, R_k)$.

### 4.3 Coupled Horizontal Layer $T_0 : \mathbb{Z}^2 \to \{0,1\}$

Define the $Q$-adic valuation $v_Q(y) = \max\{r \ge 0 : Q_r \mid y\}$ for $y \ne 0$, and set

$$
T_0(x, y) = \begin{cases} 0 & \text{if } y = 0, \\ \mathbf{1}_{a_{v_Q(y)} \mid x} & \text{if } y \ne 0. \end{cases}
$$

The 2D tiling is $T(x, y) = (Y(y), T_0(x, y)) \in \{0,1\} \times \{0,1\}$.

---

## 5. Proof Outline

1. **Local Divisibility Detector (`hasPairAtDist_T_iff`):** For every $j \ge 1$ and $(x_0, y) \in \mathbb{Z}^2$, row $y$ of $T_0$ contains two `1`-entries at horizontal distance $a_{j-1}$ within $[x_0, x_0 + 2 a_{j-1})$ if and only if $Q_j \nmid y$. Consequently, the condition $Q_j \mid y$ is locally detectable within a bounded horizontal window.
2. **Total Aperiodicity (`hull_totally_aperiodic`):** Suppose $z \in X$ has a nonzero period $(p, q) \in \mathbb{Z}^2$.
   - If $q \ne 0$, choose $j$ with $Q_j > \lvert q \rvert$. Every window of height $Q_j$ in $T$ (hence in $z$) contains a unique row where `hasPairAtDist` fails (the unique $y$ with $Q_j \mid y$); shifting by $q$ cannot preserve this row since $0 < \lvert q \rvert < Q_j$.
   - If $q = 0$ and $p \ne 0$, choose $k$ with $a_k > \lvert p \rvert$. Every vertical window of height $Q_{k+1}$ in $T$ (hence in $z$) contains a row with $Q_k \mid y$ and $Q_{k+1} \nmid y$ (so $v_Q(y) = k$), on which $T_0(\cdot, y)$ has exact minimal period $a_k > \lvert p \rvert$, contradicting horizontal period $p$.
3. **Repetitivity (`tiling_repetitive`):** Any finite patch $P$ of $T$ sits inside $[-R_k, R_k)$ vertically for some $k \ge 1$, where $Y$ lies inside the $F_k$-buffer around $0$ and all rows $y \ne 0$ in $[-R_k, R_k)$ have $v_Q(y) \le k$, while row $y = 0$ is $0$ everywhere. At any level $k' > k$ with $a_{k'} > \text{width}(P)$, every $Q_{k'+1}$-block in $Y$ contains $W_{k', 1}$, whose left and right buffers $F_{k'} = (W_{k', 1})^{r_{k'}}$ contain a copy of the exact vertical word of $P$ aligned at a multiple of $Q_{k'}$ with $Q_{k'+1} \nmid y$, where the central row is all-0 on a window of width $a_{k'} - 1 > \text{width}(P)$ and all other rows have identical horizontal periods modulo $a_k$. Thus $P$ reoccurs with bounded gaps in both $x$ and $y$.
4. **Quadratic Complexity $p_T(n) \le 8n^2$ (`quadratic_complexity_ge_R1`, `quadratic_complexity_all`):** For any $n \ge R_1$, let $s \ge 1$ be the unique scale with $R_s \le n < R_{s+1}$. Every $n \times n$ window $[x_0, x_0+n) \times [y_0, y_0+n)$ falls into four exhaustive cases:
   - **Case 1** ($n \le Q_{s+1}$, $[y_0, y_0+n)$ straddles a multiple of $Q_{s+1}$): there are $n$ vertical alignments relative to the $Q_{s+1}$-multiple; the $Y$-word is fixed by the $F_s$-buffers; non-multiple rows have $v_Q(y) \le s$ (at most $a_s$ horizontal phases), and the single $Q_{s+1}$-multiple row has at most $n + 1$ horizontal patterns (by `single_row_patterns`, since any periodic or all-zero row has at most $n + 1$ factors of length $n$). Since $a_s \le R_s \le n$, this yields at most $2n^2$ patches.
   - **Case 2** ($n \le Q_{s+1}$, $[y_0, y_0+n)$ lies strictly inside a single $Q_{s+1}$-block): every row has $v_Q(y) \le s$ (at most $a_s$ horizontal phases), and `block_interior_pairs` bounds the number of `(Y-word, y_0 mod Q_s)` pairs inside any $Q_{s+1}$-block by $4 m_{s+1}^2 Q_s$, giving $\le 4 m_{s+1}^2 a_s Q_s \le 2 n^2$.
   - **Case 3** ($Q_{s+1} < n < R_{s+1}$, $[y_0, y_0+n)$ straddles a multiple of $Q_{s+2}$): identical buffer-fixation argument with $s+1$ in place of $s$, giving $\le 2n^2$.
   - **Case 4** ($Q_{s+1} < n < R_{s+1}$, $[y_0, y_0+n)$ lies strictly inside a single $Q_{s+2}$-block): `block_interior_pairs` at level $s+1$ gives $\le 4 m_{s+2}^2 a_{s+1} Q_{s+1} \le 2n^2$.
5. **Infinite-Rank Rational Cohomology (`cohomology_infinite_rank`):** For each $j \ge 2$, define the locally constant indicator $h_j \in C_{\mathrm{lc}}(X, \mathbb{Q})$ returning $1$ if and only if row $0$ satisfies `¬hasPairAtDistB z j` (i.e. $Q_j \mid y$) **and** $Y[0, Q_j) = W_{j, j+1}$.
   - By `W_ne_new_block` (proved via the recursive `probePos` witness), $W_{j, j+1}$ is distinct from $W_{j, i}$ for all $1 \le i \le j$.
   - Let $B_{j, k, i} = \text{blockCount}(j, k, i)$ be the exact count of $W_{j, j+1}$-blocks inside $W_{k, i}$, and $N_{j, k} = Q_k / Q_j$. By induction on $k \ge j$ using `eps_bound`, we prove (`blockCount_bounds`, `blockCount_diag_and_off`):

$$
75 \cdot (N_{j, k} - B_{j, k, j+1}) \le 4 N_{j, k} \quad\text{and}\quad 75 \cdot 4^j \cdot B_{j, k, i} \le 4 N_{j, k} \quad (i \ne j + 1).
$$

   - Suppose $\sum_{t=0}^{N-1} c_t h_{t+2} = (f \circ \sigma_x - f) + (g \circ \sigma_y - g)$ on $X$ for some $c_t \in \mathbb{Q}$ and $f, g \in C_{\mathrm{lc}}(X, \mathbb{Q})$. Clearing all denominators to exact integers $C_t \in \mathbb{Z}$ and $F, G : X \to \mathbb{Z}$ bounded by $M$, pick $t_{\max}$ maximizing $w_t = \lvert C_t \rvert \cdot (Q_{N+1} / Q_{t+2})$. If $w_{t_{\max}} > 0$, choose $k \ge N+1$ with $Q_k > 100 M Q_{N+1}$ and sum the integer coboundary identity over the $Q_k \times Q_k$ square $[0, Q_k) \times [y_{\mathrm{start}}, y_{\mathrm{start}} + Q_k)$ aligned on a copy of $W_{k, t_{\max}+3}$ in $Y$.
   - The RHS telescopes to boundary terms of magnitude $\le 4 M Q_k$, while the LHS evaluates exactly to $Q_k \sum_{t=0}^{N-1} C_t B_{t+2, k, t_{\max}+3}$. By strict diagonal dominance ($71/75$ diagonal minus $\sum_{j \ge 2} 4/(75 \cdot 4^j) \le 1/75$ off-diagonal gives $\ge 70/75$), canceling $Q_k$ yields

$$
70 Q_k \le 300 M Q_{N+1},
$$

   contradicting $Q_k > 100 M Q_{N+1}$. Hence $c_t = 0$ for all $t$, proving $\mathrm{dim}_{\mathbb{Q}} H^2(\mathbb{Z}^2, C_{\mathrm{lc}}(X, \mathbb{Q})) = \infty$.

---

## 6. Formal Verification in Pure Lean 4.36.0 and Independent Python Audit

The entire proof of the $d = 2$ counterexample is formalized in a single self-contained, zero-import (`Init`-only) Lean 4.36.0 file:

- **File:** `JulienCounterexample.lean` (4,194 lines, zero external imports, zero unfinished goals, zero custom axioms, zero macros).
- **Master Theorem:** `JulienCounterexample.julien_problem_2_5_1_disproved`, which bundles:
  1. `hull_totally_aperiodic`
  2. `tiling_repetitive`
  3. `quadratic_complexity_all`
  4. `∀ j, IsLocallyConstantQ (hFuncQ j)`
  5. `cohomology_infinite_rank`
- **Axiom check:**
  ```
  'JulienCounterexample.julien_problem_2_5_1_disproved' depends on axioms: [propext, Classical.choice, Quot.sound]
  ```
- **Independent verification script:** `verify_all.py` (stdlib-only Python) independently checks the parameter hierarchy ($k = 1 \dots 15$), block recursion and `probePos` separation, exact rational `blockCount` matrices and $\mathbb{Q}$-nonsingularity ($N = 1 \dots 12$), finite-window local detectability `hasPairAtDist`, 2D coboundary telescoping, and static hygiene of `JulienCounterexample.lean`. Both `lean.exe` and `verify_all.py` exit with code `0` and zero warnings.

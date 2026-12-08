# ARXM-30084: Infinite-Family Resolution of Isaev's Open Problem 3.16 on Iterated Associated Forms

**Status:** `SOLVED_PART` (Complete resolution of Open Problem 3.16 for an infinite family of non-involution binary degrees: all $n = 2$ with $d \ge 6$, $d \equiv 0 \pmod 3$, and all $d \ge 8$, $d \equiv 2 \pmod 6$, for all $k \in \mathbb{N}$.)

**Target Reference:** A. V. Isaev, *Associated forms: current progress and open problems*, `arXiv:1803.04005v1` (*J. Geom. Anal.* **29** (2019), 1706–1743).

---

## 1. Literature Audit (Through December 2026)

Excluding Open Problems 5.1 and 5.5 (open PR `#2883`), the survey lists the following open problems and conjectures:

1. **Open Problem 3.4 & Condition (C1) of Open Problem 3.2** (normality of the closure of the image of $\mathbb{P}\nabla$ on $\mathbb{P} X_n^d$): **Already resolved** by M. Fedorchuk and A. Isaev, *Associated form morphism*, `arXiv:1807.02082` (*Int. Math. Res. Not. IMRN* **2021**, no. 1, 695–753), Theorem 2.1.
2. **Conjecture 1.1, Condition (C2) of Open Problem 3.2, and Open Problem 3.10** (existence of a homogeneous $\mathrm{SL}(n)$-invariant $J$ on $\mathbb{C}[e_1, \dots, e_n]_{n(d-2)}$ cutting out a complement in which $U_n^{n(d-2)}$ is closed): Still open for $n \ge 3$ with $(n, d) \neq (3, 3)$.
3. **Open Problem 3.16** (`\label{probiterations}`):

> Is the iteration $\Phi^k$ a well-defined rational map for all $k \in \mathbb{N}$?

Excluding the trivial degree-dropping case $(n, d) = (2, 3)$ where $n(d-2) = 2 < 3$: prior to this work, $\Phi^k$ was known to be well-defined for all $k \in \mathbb{N}$ **only** in the two involutive cases $(n, d) = (2, 4)$ and $(n, d) = (3, 3)$, where $n(d-2) = d$ and $(\mathbb{P}\Phi)^2 = \mathrm{id}$. For every non-involution pair $(n, d)$ — where the degree $d_k$ grows exponentially and $\mathrm{im}(\Phi^k)$ has rapidly growing codimension — only $k = 1$ (generic smoothness of $\Phi(f)$, giving $\Phi^2$) was previously known (Alper–Isaev 2014; Fedorchuk–Isaev 2018/2021). No prior resolution of Open Problem 3.16 exists in the literature through December 2026.

---

## 2. Main Theorem

Let $n = 2$ and let $\Phi : X_2^d \to \mathbb{C}[e_1, e_2]_{2(d-2)}$ be the binary associated form morphism (identifying $e_1, e_2$ with $z_1, z_2$). The degree sequence under iteration is

$$
d_0 = d, \qquad d_{k+1} = 2 d_k - 4.
$$

**Theorem 2.1 (Infinite-Family Resolution of Open Problem 3.16).**
For every integer $d \ge 6$ with $d \equiv 0 \pmod 3$ and every integer $d \ge 8$ with $d \equiv 2 \pmod 6$, the $k$-th iterate $\Phi^k$ is a well-defined rational map on $\mathbb{C}[z_1, z_2]_d$ for all $k \in \mathbb{N}$.

Explicitly, for $d = 3K + 3$ ($K \ge 2$), the explicit 1-parameter polynomial family

$$
F_t(x, y) = x^d + y^d + t\bigl(x^{d-3} y^3 + x^{d-6} y^6 + x^6 y^{d-6} + x^3 y^{d-3}\bigr)
$$

(with $x^{d-3} y^3 + x^3 y^{d-3}$ for $K = 2$, $d = 9$, and $x^9 y^3 + x^6 y^6 + x^3 y^9$ for $K = 3$, $d = 12$) has $\Delta(\Phi^k(F_t)) \neq 0$ in $\mathbb{Q}(t)$ for **every** $k \in \mathbb{N}$. For $d = 6$ ($K = 1$), the family $F_t(x, y) = x^6 + y^6 + t x^3 y^3$ has $\Delta(\Phi^k(F_t)) \neq 0$ in $\mathbb{Q}(t)$ for every $k \in \mathbb{N}$. For $d = 6K + 2$ ($K \ge 1$), the family $G_t(u, v) = u^{3K+1} v^{3K+1} + t(u^{6K+1} v + u v^{6K+1})$ for $K = 1$, $d = 8$, or $G_t(u, v) = u^{3K+1} v^{3K+1} + t(u^{6K+1} v + B_1 u^{6K-2} v^4 + B_1 u^4 v^{6K-2} + u v^{6K+1})$ with $B_1 = 20 K^4 / (K - 1)$ for $K \ge 2$, maps under $\Phi^1$ directly into the $d_1 = 12K \equiv 0 \pmod 3$ invariant cone, giving $\Delta(\Phi^k(G_t)) \neq 0$ for all $k \in \mathbb{N}$.

---

## 3. Proof Architecture: The $\mu_3$-Symmetric Two-Step Fermat Return

### 3.1. Sylvester–Macaulay Matrix Characterization

For a binary form $f(x, y) = \sum_{j=0}^d a_j x^{d-j} y^j$ over a field $L$ of characteristic $0$, the $(2d - 4) \times (2d - 3)$ Sylvester–Macaulay matrix $S(f)$ encodes the conditions $f_x \diamond F = 0$ and $f_y \diamond F = 0$ on $F(u, v) = \sum_{k=0}^{2d-4} \binom{2d-4}{k} b_k u^{2d-4-k} v^k$. We have $\Delta(f) \neq 0$ if and only if $\mathrm{rank}\, S(f) = 2d - 4$, in which case the unique (up to scalar) kernel vector $b$ determines $\Phi(f)$.

### 3.2. $\mu_3$-Symmetry Preservation & Boundary Exclusion

Let $R = \mathbb{Q}[t]_{(t)} \subset \mathbb{Q}(t)$ be the local ring of rational functions regular at $t = 0$. Under the diagonal action $(x, y) \mapsto (x, \omega y)$ ($\omega^3 = 1$), $\mathrm{GL}_2$-equivariance of $\Phi$ maps the $y$-exponent residue class $r \pmod 3$ via $r \mapsto (2r - 2) \equiv 2r + 1 \pmod 3$, which swaps $0 \leftrightarrow 1$. Simultaneously, for $d = 3K + 3$ ($M = 3K + 1$):

$$
d_0 = 3K + 3 \equiv 0 \pmod 3 \;\longmapsto\; d_1 = 6K + 2 = 2M \equiv 2 \pmod 3 \;\longmapsto\; d_2 = 12K = 3(4K - 1) + 3 \equiv 0 \pmod 3.
$$

Crucially, at every odd step ($d_1 = 2M \equiv 2 \pmod 3$, residue $r_1 = 1 \pmod 3$), both boundary exponents $k = 0$ and $k = 2M$ are **strictly forbidden** ($0 \not\equiv 1 \pmod 3$ and $2M \equiv 2 \not\equiv 1 \pmod 3$), forcing $g_0(t) = g_{2M}(t) \equiv 0$ identically in $\mathbb{Q}[t]_{(t)}$.

### 3.3. Two-Step Fermat Return ($\mathcal{E}_K \to \mathcal{O}_K \to \mathcal{E}_{4K-1}$)

Define the even state $\mathcal{E}_K$ as symmetric $\mu_3$-invariant deformations with $D = 3K + 3$:

$$
F_t(x, y) = x^D + y^D + t \sum_{s=1}^K A_s x^{D-3s} y^{3s} + O(t^2) \qquad (A_{K+1-s} = A_s, \; A_1 \neq 0),
$$

and the odd state $\mathcal{O}_K$ as symmetric $\mu_3$-invariant deformations ($M = 3K + 1$, $B_0 \neq 0$):

$$
G_t(u, v) = u^M v^M + t \sum_{u=0}^{K-1} B_u \bigl(u^{2M-(3u+1)} v^{3u+1} + u^{3u+1} v^{2M-(3u+1)}\bigr) + O(t^2).
$$

**Step 1 ($\mathcal{E}_K \to \mathcal{O}_K$):** At $t = 0$, $F_0 = x^D + y^D$ has diagonal $(2D - 4) \times (2D - 4)$ minor $D^{2D-4} \neq 0$ (deleting column $M$). Thus $\Phi(F_t) \in \mathcal{O}_K$ with exact $O(t)$ coefficients

$$
B_u = -\frac{3(u + 1)}{D \binom{2M}{M}} \binom{2M}{3u + 1} A_{u + 1} \qquad (0 \le u \le K - 1),
$$

so $B_0 \neq 0 \iff A_1 \neq 0$.

**Step 2 ($\mathcal{O}_K \to \mathcal{E}_{4K-1}$):** For $G_t \in \mathcal{O}_K$, subtracting row $(G_v, k+1)$ from row $(G_u, k)$ cancels the leading $O(1)$ diagonal term identically and yields

$$
\sum_{j=1}^{2M-1} (2M - 2j) \beta_j c_{k + j} = O(t^2) \qquad (0 \le k \le 2M - 4).
$$

Since $g_0(t) = g_{2M}(t) \equiv 0$, the resulting $(4M - 4) \times (4M - 4)$ minor (deleting column $0$) has leading term $\pm M^{2M-3} ((2M - 2) B_0)^{2M - 3} B_0 \cdot t^{2M - 2} \neq 0$. Hence $\Delta(G_t) \neq 0$ in $\mathbb{Q}(t)$, and $\Phi(G_t)$ returns to the **Fermat form** $x^{12K} + y^{12K} + O(t)$, with exact $O(t)$ coefficients

$$
A'_s = \binom{12K}{3s} C_K X_{K-s} \;\; (1 \le s \le K), \qquad A'_s = 0 \;\; (K < s < 3K), \qquad A'_{4K-s} = A'_s \;\; (3K \le s \le 4K - 1),
$$

where $C_K = -B_0 / M \neq 0$ and $X_m$ satisfies the reciprocal power-series recurrence

$$
X_0 = 1, \qquad X_m = -\sum_{u=1}^{m} w_u X_{m - u}, \qquad w_u = \frac{K - u}{K} (u + 1) \frac{\binom{2M}{3u + 1}}{2M} \frac{A_{u + 1}}{A_1}.
$$

### 3.4. Invariant Cone Closure ($\mathcal{C}_K \to \mathcal{C}_{4K-1}$)

For $K \ge 2$, define the cone $\mathcal{C}_K$ by:

1. $10 K^2 \le \lvert w_1 \rvert \le 30 K^4$,
2. $\sum_{u=2}^{K-1} \lvert w_u \rvert \left(\frac{4}{3 \lvert w_1 \rvert}\right)^{u - 1} \le \frac{1}{4} \lvert w_1 \rvert$.

By pure triangle-inequality induction (`dominance_step1`), condition (2) implies $\frac{3}{4} \lvert w_1 \rvert \lvert X_{m-1} \rvert \le \lvert X_m \rvert \le \frac{5}{4} \lvert w_1 \rvert \lvert X_{m-1} \rvert$ and $X_m \neq 0$ for all $1 \le m \le K - 1$ (in particular $A'_1 \neq 0$). At $K' = 4K - 1$, $M' = 12K - 2$:

- **Two-sided $\lvert w'_1 \rvert$ bounds** (`F_K_lower_nat`, `F_K_upper_nat`): $10 (K')^2 \le \lvert w'_1 \rvert \le 30 (K')^4$ holds for all $K \ge 2$.
- **Part 1 ($2 \le u \le K - 1$):** Exact three-step binomial identities (`binom_ratio_Mp_nat`, `binom_ratio_12K_nat`) give $\lvert w'_{u+1}/w'_u \rvert / (\frac{3}{4} \lvert w'_1 \rvert) \le \frac{20}{441}$, so by geometric summation (`geom_sum_le_20_421`) Part 1 is at most $\frac{20}{421} \lvert w'_1 \rvert \approx 0.0475 \lvert w'_1 \rvert$.
- **Part 2 ($3K - 1 \le u \le 4K - 2$):** For $K \in \{2, 3, 4, 5, 6\}$, exact rational verification gives Part 2 $\le 10^{-4} \lvert w'_1 \rvert \le \frac{1}{10} \lvert w'_1 \rvert$. For all $K \ge 7$, $\frac{3}{4} \cdot 10 (4K - 1)^2 \ge 5467 > 2^{12}$ and $\binom{24K-4}{4}\binom{12K}{6} \ge 10^{16}$ (`binom_denom_ge7`, `part2_crude_exp_ge7`), so the elementary bound $\binom{N}{k} \le 2^N$ bounds Part 2 by $\le \frac{1}{10} \lvert w'_1 \rvert$.
- **Combined:** $\frac{20}{421} + \frac{1}{10} = \frac{621}{4210} < \frac{1}{4}$ (`part1_plus_part2_le_quarter`).

For $d = 6$ ($K = 1$, $F_t = x^6 + y^6 + t x^3 y^3$) and identically for $d = 8$ with $G_t = u^4 v^4 + t(u^7 v + u v^7)$, the extra $(x, y) \mapsto (x, -y)$ parity forces $w_{2v+1} = 0$ for all $v$, so the even subsequence $X_{2q}$ satisfies the compressed recurrence (`recX_even_subseq`, `dominance_even_step`). Three exact steps reach $K = 43$ ($D = 132$), after which the even-step cone $K^4 \le \lvert w_2 \rvert \le 1000 K^8$ closes for all odd $K \ge 43$ (`part2_even_exp_ge43`, since $\frac{3}{4} \cdot 171^4 > 2^{29}$).

---

## 4. Formal Verification & Independent Computational Audit

### 4.1. Lean 4 Formalization (`AssociatedFormsIter.lean`)

- **Compiler:** Lean 4 `v4.36.0`, `Init`-only (zero external imports, zero custom axioms, zero macros, 1273 lines).
- **Verified Theorems & Axiom Audit (`#print axioms`):**

| Theorem | Role | Axioms |
| :--- | :--- | :--- |
| `degIter_two_steps` | Exact mod 3 degree periodicity $3K+3 \to 6K+2 \to 3(4K-1)+3$ | `[propext, Quot.sound]` |
| `mu3_period2` | $\mu_3$ residue alternation $0 \leftrightarrow 1$ & boundary exclusion | `[]` |
| `sylvester_row_diff_cancel` | Exact Step 2 row-cancellation identity $(G_u, k) - (G_v, k+1)$ | `[propext, Classical.choice, Quot.sound]` |
| `dominance_step1` | General reciprocal-series triangle-inequality dominance ($\delta = 1/4$) | `[propext, Classical.choice, Quot.sound]` |
| `F_K_lower_nat`, `F_K_upper_nat` | Exact two-sided $\lvert w'_1 \rvert$ closure for all $K \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| `binom_ratio_Mp_nat`, `binom_ratio_12K_nat` | Exact Part 1 binomial ratio bounds $\frac{4}{35}$ and $\frac{5}{21}$ | `[propext, Classical.choice, Quot.sound]` |
| `geom_sum_le_20_421` | Geometric series bound $\sum (20/441)^{i+1} \le 20/421$ | `[propext, Classical.choice, Quot.sound]` |
| `part2_crude_exp_ge7`, `binom_denom_ge7` | Exact Part 2 closure for all $K \ge 7$ | `[propext, Classical.choice, Quot.sound]` |
| `init_w1_bounds` | Explicit initial-point $w_1$ bounds for all $K \ge 2$ | `[propext, Classical.choice, Quot.sound]` |
| `recX_even_subseq`, `dominance_even_step` | Compressed even-step dominance for $d = 6$ and $d = 8$ | `[propext, Classical.choice, Quot.sound]` |
| `part2_even_exp_ge43` | Even-step Part 2 closure for all odd $K \ge 43$ | `[propext, Classical.choice, Quot.sound]` |

### 4.2. Independent Python Verification (`verify_all.py`)

Portable stdlib-only script verifying all 5 suites (exit code 0):
1. Full Laurent-series $\Phi^k$ over $\mathbb{F}_p((t))$ for $d = 6$ ($\Phi^1 \dots \Phi^6$, deg $132$), $d = 8$ ($\Phi^1 \dots \Phi^5$, deg $132$), and $d = 9$ ($\Phi^1 \dots \Phi^4$, deg $84$).
2. Exact mod $p$ agreement between the closed-form $O(t)$ recurrence and full Laurent-series $\Phi^2(F_t)$ for $d = 6, 9, 12$.
3. Exact rational verification of `initA(K)` $\in \mathcal{C}_K$ for $K = 2 \dots 15$ and Part 2 $\le 1/10$ for $K \in \{2, 3, 4, 5, 6\}$.
4. Exact rational verification of the $d = 6$ / $d = 8$ even-step cone trajectory $K = 1 \to 3 \to 11 \to 43 \to 171$ ($D = 6 \to 12 \to 36 \to 132 \to 516$).
5. Static hygiene audit of `AssociatedFormsIter.lean`.

---

## 5. Remaining Open Parts

The following parts of Isaev's survey remain open:
- **Open Problem 3.16 (remaining degrees/dimensions):** Binary degrees $d \equiv 1 \pmod 3$ ($d = 7, 10, 13, \dots$) and $d \equiv 5 \pmod 6$ ($d = 5, 11, 17, \dots$), where $\mu_3$-symmetry does not simultaneously preserve Fermat forms and forbid odd-step boundary monomials; and higher dimensions $n \ge 3$ with $(n, d) \neq (3, 3)$ (note that our experiments also observed Fermat return for $n = 3, d = 4$ with $f_t = x^4 + y^4 + z^4 + t(x^2 y^2 + y^2 z^2 + z^2 x^2)$, suggesting a higher-dimensional analogue may exist).
- **Conjecture 1.1 & Open Problem 3.10:** Still open for $n \ge 3$ with $(n, d) \neq (3, 3)$.

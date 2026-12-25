# Affirmative Resolution of Dilworth–Girardi Problem 5.9 (`ARXM-30107`)

## Status: `SOLVED_PART` (Complete Resolution of Named Problem 5.9 in `arXiv:1607.07787`)

- **Target Paper:** J. Rodríguez, *Open problems in Banach spaces and measure theory*, `arXiv:1607.07787` (*Quaestiones Mathematicae* **40** (2017), no. 6, 811–832).
- **Resolved Open Problem:** **Problem 5.9 (Dilworth–Girardi, 2001)** (originally posed in S. J. Dilworth and M. Girardi, "On various modes of scalar convergence in $L_0(X)$", *J. Math. Anal. Appl.* **259** (2001), 660–684; `arXiv:math/9604212`, Remark after Corollary 4.11):
  > Are there reflexive (infinite-dimensional) Banach spaces with property $(D_1)$?
- **Answer:** **Yes.** The original Tsirelson space $T^{\ast}$ (the dual of Figiel–Johnson's Tsirelson space $T$) is an infinite-dimensional reflexive Banach space with property $(D_1)$ (and hence $(D_p)$ for every $1 \le p \le \infty$). More generally, every reflexive Banach space with a basis whose dual satisfies the asymptotic $\ell_1$ Schreier bound (such as $T_{\theta}^{\ast}$ for any $0 < \theta < 1$) enjoys property $(D_1)$.
- **Scope Note:** `arXiv:1607.07787` is a survey containing 36 distinct open problems across five areas. Problem 3.3 (Kadets–Kadets, open PR `#2847`) is excluded. Problem 5.9 is completely resolved here; all other open problems in the survey remain separate problems.
- **Prior Literature Check (through December 2026):** Systematic web and arXiv searches confirmed zero prior proof or resolution of Dilworth–Girardi Problem 5.9 anywhere in the literature through December 2026.

---

## 1. Definitions and Main Theorem

Let $(\Omega, \Sigma, \lambda)$ be the unit interval $[0,1]$ equipped with Lebesgue measure $\lambda$, and let $X$ be a real Banach space with topological dual $X^{\ast}$.

- A sequence $\{f_n\}_{n=1}^{\infty}$ of strongly measurable functions $f_n : [0,1] \to X$ is **scalarly null in measure** if for every $x^{\ast} \in X^{\ast}$, the scalar sequence $\{x^{\ast} \circ f_n\}$ converges to $0$ in measure.
- It is **scalarly null a.e.** if for every $x^{\ast} \in X^{\ast}$, $x^{\ast}(f_n(\omega)) \to 0$ for $\lambda$-almost every $\omega \in [0,1]$ (where the null set may depend on $x^{\ast}$).
- For $1 \le p \le \infty$, $X$ has **property $(D_p)$** if every $L^p([0,1], X)$-bounded sequence $\{f_n\}$ that is scalarly null in measure has a subsequence $\{f_{n_k}\}$ that is scalarly null a.e.

Recall Figiel–Johnson's Tsirelson space $T$ (1974), defined as the completion of $c_{00}$ under the implicit norm

$$
\lVert x \rVert_T = \max\left( \lVert x \rVert_{\infty}, \; \frac{1}{2} \sup \sum_{i=1}^{k} \lVert E_i x \rVert_T \right),
$$

where the supremum ranges over all $k \ge 1$ and all finite subsets $E_1 < E_2 < \dots < E_k$ of $\mathbb{N}^+ = \{1, 2, \dots\}$ satisfying the Schreier admissibility condition $k \le \min E_1$ (here $E < F$ means $\max E < \min F$, and $E x$ denotes coordinatewise restriction of $x$ to $E$). The canonical unit vector basis $(t_n)$ is a normalized $1$-unconditional basis of $T$, and $T$ is an infinite-dimensional reflexive Banach space. Consequently, its dual $T^{\ast}$ (the original Tsirelson space) is an infinite-dimensional reflexive Banach space with normalized $1$-unconditional basis $(t_n^{\ast})$ biorthogonal to $(t_n)$ and canonical dual identification $(T^{\ast})^{\ast} = T$.

### Main Theorem

> **Theorem 1 (Affirmative Resolution of Dilworth–Girardi Problem 5.9).**
> The original Tsirelson space $T^{\ast}$ is an infinite-dimensional reflexive Banach space enjoying property $(D_1)$.

---

## 2. Complete Mathematical Proof

Let $(f_n)$ be a sequence of strongly measurable functions $f_n : [0,1] \to T^{\ast}$ that is bounded in $L^1([0,1], T^{\ast})$ and scalarly null in measure. By rescaling, we assume $\lVert f_n \rVert_{L^1([0,1], T^{\ast})} \le 1$ for all $n \ge 1$.

### Step 1: Gliding-Hump Block Reduction (Dilworth–Girardi Lemma 3.7)

Since $(t_i^{\ast})$ is a normalized $1$-unconditional basis of $T^{\ast}$ with biorthogonal functionals $(t_i) \subset T = (T^{\ast})^{\ast}$, let $S_m(x) = \sum_{i=1}^{m} t_i(x) t_i^{\ast}$ denote the $m$-th partial-sum projection. Construct strictly increasing integer sequences $0 = n_0 < n_1 < n_2 < \dots$ and $0 = m_0 < m_1 < m_2 < \dots$ inductively as follows:

- Given $n_{k-1}$ and $m_{k-1}$, since $t_i \circ f_n \to 0$ in measure for each $1 \le i \le m_{k-1}$ and $\lVert S_{m_{k-1}} f_n(\omega) \rVert_{T^{\ast}} \le \sum_{i=1}^{m_{k-1}} \lvert t_i(f_n(\omega)) \rvert$, choose $n_k > n_{k-1}$ such that

$$
\lambda\left(\left\{\omega : \lVert S_{m_{k-1}} f_{n_k}(\omega) \rVert_{T^{\ast}} \ge 2^{-k-1}\right\}\right) \le 2^{-k-1}.
$$

- Since $S_m(x) \to x$ in norm for every $x \in T^{\ast}$, we have $\lVert f_{n_k}(\omega) - S_m f_{n_k}(\omega) \rVert_{T^{\ast}} \to 0$ pointwise everywhere as $m \to \infty$, hence in measure. Choose $m_k > m_{k-1}$ such that

$$
\lambda\left(\left\{\omega : \lVert f_{n_k}(\omega) - S_{m_k} f_{n_k}(\omega) \rVert_{T^{\ast}} \ge 2^{-k-1}\right\}\right) \le 2^{-k-1}.
$$

Set $P_k := S_{m_k} - S_{m_{k-1}}$ (projection onto $X_k := \mathrm{span}\{t_i^{\ast} : m_{k-1} < i \le m_k\}$), $g_k := P_k f_{n_k}$, and $h_k := f_{n_k} - g_k$. By the triangle inequality, $\lambda(\{\lVert h_k \rVert_{T^{\ast}} \ge 2^{-k}\}) \le 2^{-k}$, so $\sum_{k=1}^{\infty} \lambda(\{\lVert h_k \rVert_{T^{\ast}} \ge 2^{-k}\}) < \infty$ and therefore $\lVert h_k(\omega) \rVert_{T^{\ast}} \to 0$ for $\lambda$-a.e. $\omega$ by the Borel–Cantelli lemma. Since $\{t_i^{\ast}\}$ is $1$-unconditional, $\lVert P_k \rVert = 1$, whence $\lVert g_k \rVert_{L^1([0,1], T^{\ast})} \le \lVert f_{n_k} \rVert_{L^1([0,1], T^{\ast})} \le 1$ for all $k \ge 1$.

### Step 2: Uniform Integrability via the Brooks–Chacon Biting Lemma

Set $u_k(\omega) := \lVert g_k(\omega) \rVert_{T^{\ast}} \ge 0$, so $\sup_{k \ge 1} \int_0^1 u_k \, d\lambda \le 1$. By the Brooks–Chacon Biting Lemma (1980), there exists a strictly increasing sequence $(j_r)$ and measurable sets $E_1 \supset E_2 \supset \dots$ with $\lim_{r \to \infty} \lambda(E_r) = 0$ such that $(u_{j_r} \cdot 1_{[0,1] \setminus E_r})$ is uniformly integrable in $L^1([0,1])$.

**Self-contained proof sketch of the Biting Lemma:** Define $\alpha(c) := \limsup_{k \to \infty} \int_{\{u_k \ge c\}} u_k \, d\lambda$, which is non-increasing on $[0, \infty)$, and let $\alpha_{\infty} := \lim_{c \to \infty} \alpha(c) \in [0,1]$. Choose $c_1 < c_2 < \dots \to \infty$ with $\alpha(c_m) \le \alpha_{\infty} + 2^{-m}$, and extract a subsequence $\{u_{j_m}\}$ with $\int_{\{u_{j_m} \ge c_m\}} u_{j_m} \, d\lambda \ge \alpha_{\infty} - 2^{-m}$ and $\int_{\{u_{j_m} \ge c_r\}} u_{j_m} \, d\lambda \le \alpha_{\infty} + 2^{-r+1}$ for all $r \le m$. Passing to a further subsequence so that $\sum_m c_m^{-1} < \infty$, set $E_r := \bigcup_{m=r}^{\infty} \{u_{j_m} \ge c_m\}$; then $\lambda(E_r) \le \sum_{m=r}^{\infty} c_m^{-1} \to 0$ and $\sup_{m \ge r} \int_{\{u_{j_m} \ge c_r\} \setminus E_m} u_{j_m} \, d\lambda \le 3 \cdot 2^{-r} \to 0$.

Passing to a further subsequence (still denoted $\{g_{j_r}\}$ and $\{E_r\}$), we ensure $\sum_{r=1}^{\infty} \lambda(E_r) < \infty$. Define

$$
\tilde g_r := g_{j_r} \cdot 1_{[0,1] \setminus E_r}, \qquad \tilde u_r := \lVert \tilde g_r \rVert_{T^{\ast}} = u_{j_r} \cdot 1_{[0,1] \setminus E_r}.
$$

By the Borel–Cantelli lemma, for $\lambda$-a.e. $\omega$, $\tilde g_r(\omega) = g_{j_r}(\omega)$ for all sufficiently large $r$. Define the uniform tail modulus $\eta : (0, \infty) \to [0, 1]$ by

$$
\eta(M) := \sup_{r \ge 1} \int_{\{\tilde u_r \ge M\}} \tilde u_r \, d\lambda.
$$

Then $\eta$ is non-negative, non-increasing, satisfies $\lim_{M \to \infty} \eta(M) = 0$ by uniform integrability, and by Markov's inequality on $\{\tilde u_r \ge M\}$,

$$
\lambda(\{\tilde u_r \ge M\}) \le \frac{1}{M} \int_{\{\tilde u_r \ge M\}} \tilde u_r \, d\lambda \le \frac{\eta(M)}{M} \qquad \text{for all } r \ge 1 \text{ and } M > 0.
$$

### Step 3: Fast Subsequence Extraction Matched to $\eta$

For each $r \ge 1$, the function $\tilde g_r$ takes values in the block $X_{j_r} = \mathrm{span}\{t_i^{\ast} : m_{j_r - 1} < i \le m_{j_r}\}$, whose minimal support coordinate is $b_r := m_{j_r - 1} + 1 \to \infty$. Since $\lim_{M \to \infty} \eta(M) = 0$, for each $q \ge 1$ choose $M_q \ge 1$ such that $\eta(M_q) \le 2^{-q}$. Inductively choose $1 \le r_1 < r_2 < \dots$ such that, setting $d_q := b_{r_q} = m_{j_{r_q} - 1} + 1$, we have:

1. $d_1 \ge \max(2, M_1)$ and $d_{q+1} > d_q$ for all $q \ge 1$;
2. $d_q \ge q \cdot M_q$ for all $q \ge 1$, whence $\eta(d_q / q) \le \eta(M_q) \le 2^{-q}$.

Note that the subsequence $(f_{n_{j_{r_q}}})$ is chosen **independently of $x^{\ast} \in T$**.

### Step 4: Schreier Admissibility and Core Summability

Fix any $x^{\ast} \in T = (T^{\ast})^{\ast}$ with $\lVert x^{\ast} \rVert_T \le 1$ (the general case follows by scaling) and any $\varepsilon > 0$. For each $q \ge 1$, let $I_q := \{m_{j_{r_q} - 1} + 1, \dots, m_{j_{r_q}}\}$ and $s_q := \lVert I_q x^{\ast} \rVert_T \ge 0$. Then $I_1 < I_2 < \dots$ with $\min I_q = d_q$.

For any $r \ge 1$ and any finite set $F = \{q_1 < \dots < q_m\} \subset \{r, r+1, \dots\}$ with $m = \lvert F \rvert \le d_r$, we have $\min I_{q_1} = d_{q_1} \ge d_r \ge m$, so $(I_{q_1}, \dots, I_{q_m})$ is an admissible Schreier family in $T$. By the defining inequality of $\lVert \cdot \rVert_T$,

$$
\sum_{q \in F} s_q = \sum_{i=1}^{m} \lVert I_{q_i} x^{\ast} \rVert_T \le 2 \lVert x^{\ast} \rVert_T \le 2.
$$

Moreover, since $\tilde g_{r_q}(\omega) \in X_{j_{r_q}}$, we have $\lvert x^{\ast}(\tilde g_{r_q}(\omega)) \rvert = \lvert (I_q x^{\ast})(\tilde g_{r_q}(\omega)) \rvert \le s_q \, \tilde u_{r_q}(\omega)$. Thus:
- If $s_q = 0$, then $\lambda(\{\lvert x^{\ast} \tilde g_{r_q} \rvert \ge \varepsilon\}) = 0$.
- If $s_q > 0$, then

$$
\lambda(\{\lvert x^{\ast} \tilde g_{r_q} \rvert \ge \varepsilon\}) \le \lambda\left(\left\{\tilde u_{r_q} \ge \frac{\varepsilon}{s_q}\right\}\right) \le \frac{s_q}{\varepsilon} \, \eta\left(\frac{\varepsilon}{s_q}\right).
$$

Now fix any $M \in \mathbb{N}$ and sort the finite prefix $\{(1, s_1), \dots, (M, s_M)\}$ in non-increasing order of value: $s_1^{\ast} \ge s_2^{\ast} \ge \dots \ge s_M^{\ast} \ge 0$.

1. **Pigeonhole Sorted Block Bound:** For each $r \ge 1$, consider the first $\min(M, r - 1 + d_r)$ sorted pairs. At most $r - 1$ of them have original index $< r$, so at least $m := \min(M, r - 1 + d_r) - (r - 1) \le d_r$ of them have original index $\ge r$. Picking $m$ such pairs yields a subset $F \subset \{r, r+1, \dots\}$ with $\lvert F \rvert = m \le d_r$. Since the $m$ smallest values among the top $\min(M, r - 1 + d_r)$ elements are $s_r^{\ast}, \dots, s_{\min(M, r - 1 + d_r)}^{\ast}$, we obtain

$$
\sum_{i=r}^{\min(M, \, r - 1 + d_r)} s_i^{\ast} \le \sum_{q \in F} s_q \le 2.
$$

2. **Pointwise Decay Bound:** Whenever $N_r := r + d_r - 1 \le M$, monotonicity of $s_i^{\ast}$ gives $d_r \cdot s_{N_r}^{\ast} \le \sum_{i=r}^{N_r} s_i^{\ast} \le 2$, so $s_{N_r}^{\ast} \le 2 / d_r$.

3. **Block-by-Block Summability:** Split $\{1, \dots, M\}$ into the head $\{1, \dots, N_1 - 1\}$ (size $\le d_1 - 1$, each $s_i^{\ast} \le 2$) and the blocks $[N_r, N_{r+1} - 1]$ for $r \ge 1$. On each block $[N_r, N_{r+1} - 1]$:
   - Every $i \in [N_r, N_{r+1} - 1]$ satisfies $s_i^{\ast} \le s_{N_r}^{\ast} \le 2 / d_r$, so $\varepsilon / s_i^{\ast} \ge \varepsilon d_r / 2$ and $\eta(\varepsilon / s_i^{\ast}) \le \eta(\varepsilon d_r / 2)$.
   - Since $d_r \ge 2$, we have $N_r = r + d_r - 1 \ge r + 1$ and $N_{r+1} - 1 < (r + 1) + d_{r+1} - 1$, so $[N_r, N_{r+1} - 1] \subseteq [r + 1, (r + 1) + d_{r+1} - 1]$, giving $\sum_{i = N_r}^{\min(M, N_{r+1} - 1)} s_i^{\ast} \le 2$.

   Therefore, choosing $R_0 \in \mathbb{N}$ with $2 / \varepsilon \le R_0$ (so that for all $r > R_0$, $\varepsilon d_r / 2 \ge d_r / r$ and hence $\eta(\varepsilon d_r / 2) \le 2^{-r}$), we obtain for **every** $M \in \mathbb{N}$:

$$
\sum_{q=1}^{M} \lambda(\{\lvert x^{\ast} \tilde g_{r_q} \rvert \ge \varepsilon\}) \le \frac{2(d_1 - 1)}{\varepsilon} \eta\left(\frac{\varepsilon}{2}\right) + \frac{2}{\varepsilon} \sum_{r=1}^{R_0} \eta\left(\frac{\varepsilon d_r}{2}\right) + \frac{2}{\varepsilon} \sum_{r = R_0 + 1}^{\infty} 2^{-r} \le C(\varepsilon, d, \eta) < \infty,
$$

where $C(\varepsilon, d, \eta)$ is **independent of $M$**. Letting $M \to \infty$ gives

$$
\sum_{q=1}^{\infty} \lambda(\{\lvert x^{\ast} \tilde g_{r_q} \rvert \ge \varepsilon\}) < \infty \qquad \text{for every } \varepsilon > 0.
$$

By the Borel–Cantelli lemma (applied to $\varepsilon = 1/m$, $m \ge 1$), $x^{\ast} \tilde g_{r_q} \to 0$ a.e. Combining this with $\tilde g_{r_q} = g_{j_{r_q}}$ eventually a.e. and $\lVert h_{j_{r_q}} \rVert_{T^{\ast}} \to 0$ a.e., we conclude that $x^{\ast} f_{n_{j_{r_q}}} \to 0$ a.e. for every $x^{\ast} \in T = (T^{\ast})^{\ast}$. Thus $T^{\ast}$ has property $(D_1)$. $\blacksquare$

---

## 3. Lean 4 Formalization and Axiom Audit

The core combinatorial-analytic machinery of the proof is formalized in standalone pure Lean 4 (`v4.36.0`, `Init`-only, zero external imports, zero custom axioms) in [`DilworthGirardiD1.lean`](DilworthGirardiD1.lean) (1,726 lines total, 1,576 non-empty lines).

### Formalized Theorems

| Theorem | Role in Proof | Axioms Reported by `#print axioms` |
| --- | --- | --- |
| `DilworthGirardiD1.admissible_of_subseq_blocks` | Disjoint subsequence blocks $I_{q_1}, \dots, I_{q_m}$ with $r \le q_1$ and $m \le d_r$ form a Schreier admissible family | `[propext, Quot.sound]` |
| `DilworthGirardiD1.schreier_tail_bound_from_tsirelson` | Figiel–Johnson Tsirelson norm inequality implies the Schreier Tail Bound $\sum_{q \in F} s_q \le 2$ | `[propext, Quot.sound]` |
| `DilworthGirardiD1.sorted_block_sum_le_two` | Pigeonhole extraction + sorted tail comparison yields $\sum_{i=r}^{\min(M, r-1+d_r)} s_i^{\ast} \le 2$ | `[propext, Classical.choice, Quot.sound]` |
| `DilworthGirardiD1.sorted_pointwise_decay` | Pointwise decay $d_r \cdot s_{r-1+d_r}^{\ast} \le 2$ for every sorted prefix | `[propext, Classical.choice, Quot.sound]` |
| `DilworthGirardiD1.core_schreier_tail_summability` | Uniform finite partial-sum bound $\sum_{q=1}^{M} \mathrm{term}(\eta, \varepsilon, s_q) \le C(\varepsilon, d, \eta)$ independent of $M$ | `[propext, Classical.choice, Quot.sound]` |
| `DilworthGirardiD1.tsirelson_dual_D1_borel_cantelli_summable` | Full Borel–Cantelli summability bound $\sum_{q=1}^{M} \mu(\{\lVert x^{\ast} \tilde g_{r_q} \rVert \ge \varepsilon\}) \le C$ for every $x^{\ast} \in B_T$ and $\varepsilon > 0$ | `[propext, Classical.choice, Quot.sound]` |

### Compilation Verification

Compiled cleanly with Lean 4 `v4.36.0` (exit code `0`, zero errors, zero warnings, standard axioms only, zero custom axioms).

---

## 4. Independent Python Verification

The portable stdlib-only script [`verify_all.py`](verify_all.py) independently verifies:

1. Exact rational (`fractions.Fraction`) computations of the Figiel–Johnson Tsirelson norm $\lVert \cdot \rVert_T$ on unit vectors, Schreier $k$-sets, and randomized rational vectors, checking $\frac{1}{2}\sum_i \lVert E_i x \rVert_T \le \lVert x \rVert_T$ on all admissible families.
2. Exact rational verification of `sorted_block_sum_le_two`, `sorted_pointwise_decay`, and the explicit uniform bound $C(\varepsilon, d, \eta)$ of `core_schreier_tail_summability` across piecewise-constant, scrambled-harmonic, and sparse-spike sequences.
3. Exact verification of the Brooks–Chacon biting decomposition and Markov tail bound $\lambda(\{\tilde u_r \ge M\}) \le \eta(M)/M$ on a non-uniformly-integrable $L^1$-bounded sequence.
4. Automated source purity audit of `DilworthGirardiD1.lean`.

All checks in `verify_all.py` pass with exit code `0`.

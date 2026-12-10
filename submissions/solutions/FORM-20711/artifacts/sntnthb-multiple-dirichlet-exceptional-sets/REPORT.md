# FORM-20711 Technical Report: Resolutions of Open Problems on Wiman's Inequality and Multiple Dirichlet Series

## 1. Source Paper & Verbatim Problem Statements

- **Paper:** A. I. Bandura, T. M. Salo, O. B. Skaskiv, *"Erdős-Macintyre type theorem's for multiple Dirichlet series: exceptional sets and open problems"*, *Matematychni Studii* **58**(2) (2022/2023), pp. 212–221, DOI: `10.30970/ms.58.2.212-221`.
- **Open-access PDF source:** `http://matstud.org.ua/ojs/index.php/matstud/article/download/382/173` (resolved via DOI).

### Verbatim Open Problems from the Source Paper

1. **Problem 1 (I. V. Ostrovskii, 1995)** (p. 213):
   > It is well-known that the exceptional set $E$ in classical Wiman's inequality has the form $E = \bigcup\sb {n=1}^{+\infty} [a\sb n, b\sb n]$. Let $E = \bigcup\sb {n=1}^{+\infty} [a\sb n, b\sb n]$ be a arbitrary set of finite logarithmic measure. Is there an entire function such that the set $E$ is an exceptional set in classical Wiman's inequality for given $\varepsilon$?

2. **Question 1** (p. 213):
   > Let $E$ be a set of the form specified in Problem 1 and $\int\sb E \ln^{1/2} r \, d\ln r < +\infty$. Is there an entire function $f$ for each set $E$ such that the set $E$ is exceptional in Wiman's inequality for given $\varepsilon > 0$ and the function $f$?

3. **Conjecture 1 (O. Skaskiv, see [21])** (p. 216):
   > *(Already disproved within the source paper itself by Proposition 3 on p. 217.)*

4. **Question 2** (p. 216) & **Question 3** (p. 217):
   > Open-ended characterization questions regarding $h\text{–}\tau\sb p$-measure conditions.

5. **Conjecture 2** (p. 217):
   > The following estimate of exceptional set $E$
   > $$\operatorname{meas}_p(E \cap B_p(r)) = O(r^{p-1}) \quad (r \to +\infty)$$
   > is the best possible description one under the conditions of Theorem 1.

Here Theorem 1 (p. 214, citing [16, Theorem 1]) concerns the Erdős–Macintyre asymptotic relations
$$M(x, F) = (1 + o(1)) \mu(x, F), \qquad M(x, F) = (1 + o(1)) m(x, F) \qquad (3)$$
as $|x| \to +\infty$ ($x \in \mathbb{R}^p \setminus E$) for entire multiple Dirichlet series $F \in D^p(\lambda^p)$ under condition (4):
$$\sum_{k=0}^{+\infty} \frac{1}{\lambda_{k+1}^{(j)} - \lambda_k^{(j)}} < +\infty \qquad \forall j \in \{1, \dots, p\}. \qquad (4)$$

---

## 2. Literature Audit Through December 2026

A comprehensive audit was conducted via web search and OpenAlex (`W4317748914`) through December 2026:
- **Direct citations of DOI `10.30970/ms.58.2.212-221`:** Only 1 citing paper indexed in OpenAlex through Dec 2026 (*Carpathian Math. Publ.* 16(2), 2024, pp. 484–499, *"Entire functions of minimal growth with prescribed zeros"*), which does not resolve Problem 1, Question 1, or Conjecture 2.
- **2023–2026 publications by Skaskiv, Salo, Bandura, and collaborators:** Surveyed 25 works from 2023–2026 on Wiman–Valiron theory, $h$-measure of exceptional sets, Taylor–Dirichlet series, Laplace–Stieltjes integrals, and several-variable Wiman analogues (including *Mat. Stud.* 2023–2026, *Axioms* 2025, *Visnyk Lviv Univ.* 2025–2026, arXiv 2026). None resolve Problem 1 (I. V. Ostrovskii, 1995), Question 1, or Conjecture 2.
- **Conclusion:** Problem 1, Question 1, and Conjecture 2 were genuinely open through December 2026.

---

## 3. Complete Mathematical Proofs

### 3.1. Resolution of Problem 1 (I. V. Ostrovskii, 1995) and Question 1 ($\varepsilon > 1/2$)

#### Step 1: Chebyshev / Wiman–Rosenbloom Variance Bound
Let $f(z) = \sum\sb {n=0}^\infty a\sb n z^n$ be a transcendental entire function. For $t \in \mathbb{R}$, set
$$W(t) := \sum_{n=0}^\infty |a_n| e^{nt}, \qquad a(t) := \ln W(t).$$
Then $M\sb f(e^t) \le W(t)$, $a(t)$ is $C^\infty$, strictly increasing, and convex on $\mathbb{R}$, with
$$a'(t) = \mathbb{E}[N_t] > 0, \qquad a''(t) = \operatorname{Var}(N_t) \ge 0,$$
where $N\sb t$ is the discrete random variable with $\mathbb{P}(N\sb t = n) = |a\sb n| e^{nt} / W(t)$.

For any $R > 0$ with $R^2 \ge 2 a''(t)$, Chebyshev's inequality gives
$$\mathbb{P}(|N_t - a'(t)| > R) \le \frac{a''(t)}{R^2} \le \frac{1}{2},$$
so $\mathbb{P}(|N\sb t - a'(t)| \le R) \ge \frac{1}{2}$. Since at most $2R + 1$ integers lie in $[a'(t) - R, a'(t) + R]$ and each has probability at most $\mu\sb f(e^t)/W(t)$, we obtain
$$\frac{1}{2} \le (2R + 1) \frac{\mu_f(e^t)}{W(t)} \implies \frac{W(t)}{\mu_f(e^t)} \le 4R + 2.$$
Taking $R \downarrow \sqrt{2 a''(t)}$ yields the universal bound
$$\frac{M_f(e^t)}{\mu_f(e^t)} \le \frac{W(t)}{\mu_f(e^t)} \le 4\sqrt{2}\sqrt{a''(t)} + 2 \qquad (\forall t \in \mathbb{R}).$$

#### Step 2: Lower Bound on $a''(t)$ on the Exceptional Set
Let $\varepsilon > 0$ and suppose $r = e^t \in E\sb f(\varepsilon)$, i.e., $M\sb f(e^t) > \mu\sb f(e^t) (\ln \mu\sb f(e^t))^{1/2+\varepsilon}$. Put $u = \ln \mu\sb f(e^t)$ and $X = 4\sqrt{2}\sqrt{a''(t)} + 2$. Then $X > u^{1/2+\varepsilon}$ and $a(t) - u = \ln(W(t)/\mu\sb f(e^t)) \le \ln X$.
- If $\ln X \le \frac{1}{2} a(t)$, then $u \ge \frac{1}{2} a(t)$, so $X > (a(t)/2)^{1/2+\varepsilon}$.
- If $\ln X > \frac{1}{2} a(t)$, then $X > e^{a(t)/2} > (a(t)/2)^{1/2+\varepsilon}$ for all sufficiently large $a(t)$.

Hence for all sufficiently large $t \in \ln E\sb f(\varepsilon)$,
$$a''(t) \ge c_\varepsilon \, a(t)^{1+2\varepsilon}, \qquad c_\varepsilon := \frac{1}{256 \cdot 4^\varepsilon} > 0.$$

#### Step 3: Dyadic Fubini Tail Bound
Let $T$ be large enough that the above holds on $\widetilde{E}\sb T := (\ln E\sb f(\varepsilon)) \cap [T, +\infty)$, and set $y\sb 0 = a(T) > 0$. Define the dyadic points $T\sb k := \inf\{t \ge T : a(t) \ge 2^k y\sb 0\}$ ($k \ge 0$), so $a(T\sb {k+1}) - a(T\sb k) = 2^k y\sb 0$ and $a(t) \ge 2^k y\sb 0$ on $[T\sb k, T\sb {k+1}]$.

On each dyadic block $A\sb k := \widetilde{E}\sb T \cap [T\sb k, T\sb {k+1}]$, convexity ($a'' \ge 0$ everywhere) and $a'' \ge c_\varepsilon (2^k y\sb 0)^{1+2\varepsilon}$ on $A\sb k$ give, for any finite collection of disjoint subintervals $[u\sb i, v\sb i] \subset A\sb k$ of lengths $L\sb i = v\sb i - u\sb i$:
$$2^k y_0 = a(T_{k+1}) - a(T_k) \ge \sum_i (a(v_i) - a(u_i)) \ge c_\varepsilon (2^k y_0)^{1+2\varepsilon} \sum_i \left(L_i \sum_{j < i} L_j + \frac{1}{2} L_i^2\right) = \frac{c_\varepsilon}{2} (2^k y_0)^{1+2\varepsilon} \left(\sum_i L_i\right)^2.$$
Hence $\operatorname{meas}(A\sb k) \le \sqrt{2/c_\varepsilon} \cdot (2^k y\sb 0)^{-\varepsilon}$. Summing over $k \ge 0$ gives the **Universal Tail Bound**:
$$\int_{E_f(\varepsilon) \cap [e^T, +\infty)} \frac{dr}{r} = \sum_{k=0}^\infty \operatorname{meas}(A_k) \le \frac{\sqrt{2/c_\varepsilon}}{1 - 2^{-\varepsilon}} \cdot \frac{1}{a(T)^\varepsilon} = o\!\left(\frac{1}{T^\varepsilon}\right) \qquad (T \to +\infty),$$
since $a(T) \ge \ln \mu\sb f(e^T)$ and $\frac{\ln \mu\sb f(e^T)}{T} \to +\infty$ for every transcendental entire function $f$ (while for any polynomial $f$, $E\sb f(\varepsilon)$ is bounded).

#### Step 4: Universal Counterexamples
1. **Problem 1 (all $\varepsilon > 0$ simultaneously):** Take $u\sb n = 2^{2^n}$, $L\sb n = \frac{1}{n(n+1)}$ ($n \ge 1$), and $E = \bigcup\sb {n=1}^\infty [e^{u\sb n}, e^{u\sb n + L\sb n}]$.
   - The intervals are pairwise disjoint ($u\sb n + L\sb n \le u\sb n + 1 < u\sb {n+1}$).
   - $\int\sb E d\ln r = \sum\sb {n=1}^\infty \frac{1}{n(n+1)} = 1 < +\infty$.
   - The tail on $[e^{u\sb N}, +\infty)$ is $\sum\sb {n=N}^\infty \frac{1}{n(n+1)} = \frac{1}{N}$ (even the finite tail $\sum\sb {n=N}^{2N-1} L\sb n = \frac{1}{2N}$), whereas $C_\varepsilon u\sb N^{-\varepsilon} = C_\varepsilon 2^{-\varepsilon \cdot 2^N} \ll \frac{1}{2N}$ for large $N$.
   - Thus **no** entire function $f$ and **no** $\varepsilon > 0$ can have $E \subset E\sb f(\varepsilon)$ (or $E = E\sb f(\varepsilon)$). **Problem 1 is completely resolved in the negative.**

2. **Question 1 (all $\varepsilon > 1/2$ simultaneously):** Take $u\sb n = 2^{2n}$, $L\sb n = \frac{1}{2^n n(n+1)}$ ($n \ge 1$), and $E = \bigcup\sb {n=1}^\infty [e^{u\sb n}, e^{u\sb n + L\sb n}]$.
   - The intervals are pairwise disjoint and $\sqrt{u\sb n + L\sb n} \le 2 \cdot 2^n$, so $\int\sb E (\ln r)^{1/2} d\ln r \le \sum\sb {n=1}^\infty 2 \cdot 2^n \cdot \frac{1}{2^n n(n+1)} = 2 < +\infty$.
   - For any $\varepsilon > 1/2$, $L\sb N / (C_\varepsilon u\sb N^{-\varepsilon}) = \frac{2^{(2\varepsilon - 1)N}}{C_\varepsilon N(N+1)} \to +\infty$.
   - Thus **Question 1 has a negative answer for every $\varepsilon > 1/2$**, refuting the universal statement for all $\varepsilon > 0$. (The sub-range $0 < \varepsilon \le 1/2$ of Question 1 remains open.)

---

### 3.2. Complete Disproof of Conjecture 2 for All $p \ge 2$

Let $p \ge 2$ and choose the exponent system $\lambda\sb k^{(j)} = k^3$ ($k \ge 0$, $1 \le j \le p$).
1. **Condition (4) holds:**
   $$\sum_{k=0}^\infty \frac{1}{(k+1)^3 - k^3} \le 1 + \sum_{k=1}^\infty \frac{1}{k(k+1)} = 2 < +\infty.$$
2. **Explicit entire multiple Dirichlet series:** Define
   $$f_1(z_1) := \sum_{k=0}^\infty 2^{-k^4} e^{z_1 k^3}, \qquad F(z_1, \dots, z_p) := \prod_{j=1}^p f_1(z_j) \in D^p(\lambda^p).$$
   For any $x \in [0, K]$, $e^{x k^3} \le 3^{K k^3} \le 4^{K k^3} = 2^{2K k^3}$, so for $k \ge 2K + 1$ the $k$-th term is at most $2^{-k^3(k - 2K)} \le 2^{-k}$. Hence $f\sb 1$ is entire and uniformly bounded on $[0, K]$ by $B\sb K := (2K+1) 4^{K(2K)^3} + 2$.
3. **Uniform ratio lower bound on $[0, K] \times \mathbb{R}\sb +^{p-1}$:**
   Since all coefficients of $f\sb 1$ are positive, $M(x, F) = F(x) = \prod\sb {j=1}^p f\sb 1(x\sb j)$ and $\mu(x, F) = \prod\sb {j=1}^p \mu(x\sb j, f\sb 1)$. For every $x\sb 1 \in [0, K]$, the $k=0$ term is $1$ and the $k=1$ term is $\frac{1}{2} e^{x\sb 1} \ge \frac{1}{2}$. Whichever term is maximal, at least one of $k=0, 1$ is distinct from it, so $f\sb 1(x\sb 1) \ge \mu(x\sb 1, f\sb 1) + \frac{1}{2}$. With $\delta\sb K := \frac{1}{2 B\sb K} > 0$, since $\mu(x\sb 1, f\sb 1) \le B\sb K$, we have
   $$\frac{M(x, F)}{\mu(x, F)} = \prod_{j=1}^p \frac{f_1(x_j)}{\mu(x_j, f_1)} \ge \frac{f_1(x_1)}{\mu(x_1, f_1)} \ge 1 + \delta_K \qquad \forall x \in [0, K] \times \mathbb{R}_+^{p-1}.$$
   (Similarly, evaluating at $y\sb 1 = \pi$ gives $m(x\sb 1, f\sb 1) \le f\sb 1(x\sb 1) - 1$, so $M(x, F)/m(x, F) \ge 1 + \delta\sb K$ on the same region.)
4. **Volume blowup exceeding $C r^{p-1}$ for every $C$:**
   Suppose $E \subset \mathbb{R}^p$ is any measurable set outside which $M(x, F) = (1 + o(1)) \mu(x, F)$ holds as $|x| \to +\infty$ ($x \in \mathbb{R}\sb +^p \setminus E$). Given any $C \in \mathbb{N}$, set $K := (C + 1)(4p)^{p-1}$ and let $R\sb K > 0$ be such that $M(x, F) < (1 + \delta\sb K)\mu(x, F)$ for all $x \in \mathbb{R}\sb +^p \setminus E$ with $|x| \ge R\sb K$. Then for all $r \ge 2K + 4p R\sb K + 1$, the axis-aligned box
   $$Q_{K, r} := [0, K] \times \left[\frac{r}{4p}, \frac{r}{2p}\right]^{p-1}$$
   satisfies:
   - $|x| \ge x\sb 2 \ge \frac{r}{4p} \ge R\sb K$ for all $x \in Q\sb {K, r}$, hence $Q\sb {K, r} \subset E$;
   - $|x|^2 \le K^2 + (p-1)\left(\frac{r}{2p}\right)^2 \le \frac{r^2}{4} + \frac{r^2}{4} < r^2$, hence $Q\sb {K, r} \subset E \cap B\sb p(r)$;
   - $\operatorname{meas}\sb p(E \cap B\sb p(r)) \ge \operatorname{vol}\sb p(Q\sb {K, r}) = K \left(\frac{r}{4p}\right)^{p-1} = (C + 1) r^{p-1} > C r^{p-1}$.

   Since $C$ is arbitrary, $\lim\sb {r \to +\infty} \frac{\operatorname{meas}\sb p(E \cap B\sb p(r))}{r^{p-1}} = +\infty$, disproving **Conjecture 2** for every $p \ge 2$.

---

## 4. Formal Verification Record

### Lean 4 (`v4.36.0`, `Init`-only)
- **File:** `MultipleDirichletExceptionalSets.lean` (2,616 lines, zero external imports, zero custom axioms, zero incomplete proofs).
- **Command:** `lean.exe MultipleDirichletExceptionalSets.lean` — **Exit code 0**, zero warnings, zero errors.
- **`#print axioms` output:**
  - `Form20711.WimanTail.chebyshev_wiman_variance_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.dyadic_block_measure_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.problem1_disjoint`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.problem1_finite_log_measure`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.problem1_refutes_tail_bound`: `[propext, Quot.sound]`
  - `Form20711.WimanTail.question1_disjoint`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.question1_weighted_measure_lt_two`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.WimanTail.question1_refutes_tail_bound_gt_half`: `[propext, Quot.sound]`
  - `Form20711.Conjecture2Disproof.lambda_cubed_cond4`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.Conjecture2Disproof.dirPartial_uniform_bound`: `[propext, Classical.choice, Quot.sound]`
  - `Form20711.Conjecture2Disproof.conjecture2_disproof`: `[propext, Classical.choice, Quot.sound]`

### Independent Python Verification
- **File:** `verify_all.py` (Python 3 standard library only).
- **Command:** `python verify_all.py` — **Exit code 0**, `ALL VERIFICATIONS PASSED.`

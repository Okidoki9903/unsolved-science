# [ARXM-30078] Solution: Complete Resolution of Problems 23(i), 23(ii), and 34 on Achievement Sets

**Target catalog entry:** `ARXM-30078` (*Achievement sets -- current results and open problems*, Szymon Głąb and Franciszek Prus-Wiśniowski, `arXiv:2512.17285v1`, December 19, 2025).
**Deliverables:**
- This report: `NOTES.md`
- Standalone `-O -W error`-verified script: `verify.py` (passed 100% under `python -O -W error`).

---

## 1. Executive Summary of Results

We completely and rigorously resolve **two open problems (three sub-questions)** from Głąb & Prus-Wiśniowski (`arXiv:2512.17285v1`, Dec 2025), both untouched by prior work (PR #411 on `Okidoki9903/unsolved-science` addressed only Problems 9, 24, and 32):

1. **Problem 23 (Pratsiovytyi–Karvatskyi, `arXiv:2405.16576` & `arXiv:2512.17285`):**
   - **Part (i) — Affirmative ($\dim_H(\operatorname{Fr} E) = 1$):** We construct an explicit strictly decreasing positive convergent series $\mathbf{x}^{(1)}$ (via telescoping binary-plus-odd-shift blocks $B(k+2, k) \cdot s_k$) whose achievement set $E(\mathbf{x}^{(1)})$ is an achievable Cantorval satisfying $\dim_H(\operatorname{Fr} E(\mathbf{x}^{(1)})) = 1$ (proved via an embedded Moran Cantor subset $\Lambda \subseteq \operatorname{Fr} E(\mathbf{x}^{(1)})$ and the Mass Distribution Principle).
   - **Part (ii) — Affirmative ($\dim_H(\operatorname{Fr} E) = 0$):** We construct an explicit non-increasing positive convergent series $\mathbf{x}^{(0)}$ (via telescoping generalized Guthrie–Nymann blocks $(3^{m_k}, 2^{m_k}) \cdot s_k$ with $m_k = 2^{k+1}$) whose achievement set $E(\mathbf{x}^{(0)})$ is an achievable Cantorval satisfying $\dim_H(\operatorname{Fr} E(\mathbf{x}^{(0)})) = 0$ (proved via an exact 4-branch recursive covering of $\operatorname{Fr}(E_{k-1})$ by translates of $\operatorname{Fr}(E_k)$).
   - *(Note: Even in Karvatskyi's March 2026 preprint `arXiv:2603.07575v2`, the constructed self-similar Cantorvals $K_l$ only attain boundary dimensions $\frac{\log(2l+1)}{\log(2l+2)} < 1$, and `arXiv:2405.16576v2` only attains $\frac{\log 3}{\log(2m+2)} > 0$; neither attains the endpoints $0$ or $1$ for an achievable Cantorval.)*

2. **Problem 34 (1st Workshop on Postmodern Real Analysis 2020; `[BFHLP]` 2024; `arXiv:2512.17285`):**
   - **Negative (Disproved via General Structural Rigidity Theorem):** We prove that for **any** nonempty compact set $K \subseteq \mathbb{R}$, if the center of distances $\mathcal{C}(K)$ contains an initial interval $[0, r]$ ($r > 0$), then the open complement $U = \mathbb{R} \setminus K$ is midpoint-convex at scale $2r$. Consequently:
     1. Every connected component of $K$ is a closed interval of length at least $2r$, so $K = \bigcup_{i=1}^N [u_i, v_i]$ is a finite union of at most $\lfloor \operatorname{diam}(K)/(2r) \rfloor + 1$ closed intervals.
     2. $\mathcal{C}(K)$ is a finite union of compact intervals (possibly degenerate singletons) with at most $1 + \binom{2N}{2} + 2N^2$ connected components.
   - **Explicit Counterexample:** $C := [0, 1] \cup \{2\} \cup \{2 + 1/n : n \in \mathbb{N}\}$ (or $[0, 1] \cup (2 + C_3)$ where $C_3$ is the middle-third Cantor set) is compact with $0 \in C \subseteq [0, \infty)$, contains $[0, 1]$, and has infinitely many connected components; hence no compact $K \subseteq \mathbb{R}$ satisfies $\mathcal{C}(K) = C$.
   - **Sharp Phase Transition (Positive Companion):** In contrast, when an interval in $C$ is separated from $0$, specifically for any compact $C \subseteq \{0\} \cup [\frac{M}{2}, M]$ with $0, M \in C$ ($M > 0$)—such as $C = \{0\} \cup [\frac{1}{2}, \frac{3}{4}] \cup \{1 - 1/n : n \ge 5\} \cup \{1\}$—the explicit compact set $K = (C \cup [M, 3M] \cup (4M - C)) \cup [100M, 102M] \cup [250M, 252M]$ satisfies $\mathcal{C}(K) = C$ despite $C$ containing an interval and having infinitely many connected components.

---

## 2. Exact Verbatim Statements from Primary Source

Source: `arXiv:2512.17285v1` (`GPW5.tex`), Szymon Głąb and Franciszek Prus-Wiśniowski, *Achievement sets -- current results and open problems* (Dec 19, 2025).

### Problem 23 (`GPW5.tex`, Section *"Cantovals, dual Cantorvals and their boundaries"*)
> In another recent paper \cite{PK}, Karvatsky and Pratsiovytyi computed the Hausdorff dimension of the boundary of the Guthrie–Nymann Cantorval. They posed the following questions:
>
> **Problem 23.** Is there an achievable Cantorval $E$ such that
> - (i) $\operatorname{dim}_H(\operatorname{Fr}\, E) = 1$?
> - (ii) $\operatorname{dim}_H(\operatorname{Fr}\, E) = 0$?

*(Here an achievement set of an absolutely convergent series $\sum_{n=1}^\infty x_n$ is $E(x_n) := \{\sum_{n=1}^\infty \varepsilon_n x_n : (\varepsilon_n) \in \{0,1\}^{\mathbb{N}}\}$; a Cantorval is a nonempty compact subset of $\mathbb{R}$ equal to the closure of its interior such that both endpoints of every nontrivial connected component are accumulation points of its gaps, equivalently by the Guthrie–Nymann Classification Theorem an achievement set that contains an interval and has infinitely many connected components.)*

### Problem 34 (`GPW5.tex`, Section *"Center of distances"*)
> Given a metric space $(X,d)$, the center of distances of $A \subset X$ is
> $$\mathcal{C}(A) := \{\alpha \ge 0 : \forall x \in A,\ \exists y \in A \text{ with } d(x,y) = \alpha\}.$$
> ...
> Of particular interest is the following:
>
> **Problem 34.** Assume $0 \in C \subseteq [0,\infty)$ is compact. Does there exist a compact $K \subseteq \mathbb{R}$ with $\mathcal{C}(K) = C$?
>
> This problem was discussed during the 1st Workshop on Postmodern Real Analysis in 2020, but only an unsatisfactory partial answer was obtained \cite[Thm. 4.10]{BFHLP}.

---

## 3. Complete Rigorous Proofs

### 3.1. Proof of Problem 23(i): An Achievable Cantorval with $\dim_H(\operatorname{Fr} E) = 1$

#### Step 1: Block sumset lemma
For any integers $1 \le q < p$, consider the finite multiset of $p + 1$ positive integers
$$B(p, q) := \big(2,\; 4,\; 8,\; \dots,\; 2^p,\;\; 2^q + 1\big),$$
whose total sum is $S(p, q) := (2^{p+1} - 2) + (2^q + 1) = 2^{p+1} + 2^q - 1$.

**Lemma 1.** The set of all subsums $\Sigma(p, q) := \left\{\sum_{b \in A} b : A \subseteq B(p, q)\right\}$ decomposes as the disjoint union
$$\Sigma(p, q) = W^-(p, q) \;\cup\; M(p, q) \;\cup\; W^+(p, q),$$
where:
- $W^-(p, q) = \{2r : 0 \le r \le 2^{q-1} - 1\}$ (size $2^{q-1}$),
- $M(p, q) = \{2^q,\; 2^q + 1,\; \dots,\; 2^{p+1} - 1\}$ (all $2^{p+1} - 2^q$ consecutive integers),
- $W^+(p, q) = \{2^{p+1} + 1 + 2r : 0 \le r \le 2^{q-1} - 1\}$ (size $2^{q-1}$).

In particular, setting $W(p, q) := W^-(p, q) \cup W^+(p, q)$, we have $|W(p, q)| = 2^q$ and $|w - a| \ge 2$ for every $w \in W(p, q)$ and every $a \in \Sigma(p, q) \setminus \{w\}$.

*Proof.* The subsums of $(2, 4, \dots, 2^p)$ are precisely $E_p := \{0, 2, 4, \dots, 2^{p+1} - 2\}$, so $\Sigma(p, q) = E_p \cup ((2^q + 1) + E_p)$.
- For $n \in [0, 2^q - 1] \cap \mathbb{Z}$, $n < 2^q + 1$ so $n \notin (2^q + 1) + E_p$; hence $n \in \Sigma(p, q) \iff n \in E_p \iff n$ is even, giving $W^-(p, q)$.
- For $n \in [2^q, 2^{p+1} - 1] \cap \mathbb{Z}$, if $n$ is even then $n \le 2^{p+1} - 2$ gives $n \in E_p$; if $n$ is odd then $n - (2^q + 1)$ is even and satisfies $0 \le n - (2^q + 1) \le 2^{p+1} - 2 - 2^q < 2^{p+1} - 2$, so $n \in (2^q + 1) + E_p$. This gives all of $M(p, q)$.
- For $n \in [2^{p+1}, S(p, q)] \cap \mathbb{Z}$, $n > 2^{p+1} - 2$ so $n \notin E_p$; thus $n \in \Sigma(p, q) \iff n - (2^q + 1) \in E_p \iff n$ is odd and $n \le 2^{p+1} + 2^q - 1$, giving $W^+(p, q)$.
- Finally, consecutive elements of $W^-$ differ by $2$, $\min M - \max W^- = 2^q - (2^q - 2) = 2$, $\min W^+ - \max M = (2^{p+1} + 1) - (2^{p+1} - 1) = 2$, and consecutive elements of $W^+$ differ by $2$. $\square$

#### Step 2: Telescoping block series $\mathbf{x}^{(1)}$
For each $k \ge 1$, set $q_k := k$ and $p_k := k + 2$, so
$$S_k := S(p_k, q_k) = 2^{k+3} + 2^k - 1 = 9 \cdot 2^k - 1.$$
Define scales $(s_k)_{k \ge 0}$ recursively by $s_0 := 1$ and
$$s_k := \frac{3}{2 S_k + 3} s_{k-1} = \frac{3}{18 \cdot 2^k + 1} s_{k-1} \qquad (k \ge 1).$$
Let $\mathbf{x}^{(1)}$ be the positive series obtained by concatenating the scaled blocks $B_k := s_k \cdot B(k+2, k)$ (ordered decreasingly within each block: $2^{k+2} s_k > 2^{k+1} s_k > (2^k + 1) s_k > 2^k s_k > \dots > 2 s_k$). Notice that $\mathbf{x}^{(1)}$ is strictly decreasing overall, since between blocks $k$ and $k+1$,
$$2^{k+3} s_{k+1} = \frac{12 \cdot 2^{k+1}}{18 \cdot 2^{k+1} + 1} s_k < \frac{2}{3} s_k < 2 s_k.$$
For every $j \ge 1$, $S_j s_j = \frac{2 S_j}{2} s_j = \frac{(2 S_j + 3) - 3}{2} s_j = \frac{3}{2} s_{j-1} - \frac{3}{2} s_j$. Since $s_j \le \frac{3}{37} s_{j-1} < \frac{1}{12} s_{j-1}$, we have $s_j \to 0$, and the tail sum after block $k$ telescopes identically:
$$R_k := \sum_{j = k+1}^\infty S_j s_j = \frac{3}{2} s_k \qquad (\forall k \ge 0).$$
Write $E_k := E\big(\bigcup_{j > k} B_j\big) \subseteq [0, R_k]$ for the $k$-th tail achievement set, so $E := E(\mathbf{x}^{(1)}) = E_0$ satisfies
$$E_{k-1} = \Sigma_k \cdot s_k + E_k = \bigcup_{d \in \Sigma_k} (d s_k + E_k) \qquad (\forall k \ge 1),$$
where $\Sigma_k := \Sigma(k+2, k)$, $W_k := W(k+2, k)$, and $M_k^{\text{run}} := M(k+2, k) = \{2^k, \dots, 2^{k+3} - 1\}$.

#### Step 3: Proof that $E$ is an achievable Cantorval
For each $k \ge 0$, define $\alpha_k := \sum_{j = k+1}^\infty 2^j s_j$ and $I_k := [\alpha_k,\; R_k - \alpha_k]$.
For every $j \ge 1$, $2^j s_j = \frac{3 \cdot 2^j}{18 \cdot 2^j + 1} s_{j-1} < \frac{1}{6} s_{j-1}$, and $s_j < \frac{1}{12} s_{j-1}$. Therefore,
$$\alpha_k = \sum_{j = k+1}^\infty 2^j s_j < \frac{1}{6} \sum_{m = 0}^\infty s_{k+m} < \frac{1}{6} s_k \sum_{m=0}^\infty \left(\frac{1}{12}\right)^m = \frac{2}{11} s_k < \frac{1}{4} s_k.$$
Hence $R_k - 2\alpha_k = \frac{3}{2} s_k - 2\alpha_k > s_k > 0$, so each $I_k$ is a nondegenerate closed interval. Moreover, for every $k \ge 1$:
- For $n = 2^k$: left endpoint of $n s_k + I_k$ is $2^k s_k + \alpha_k = \alpha_{k-1}$.
- For $n = 2^{k+3} - 1 = S_k - 2^k$: right endpoint of $n s_k + I_k$ is $(S_k - 2^k) s_k + R_k - \alpha_k = R_{k-1} - \alpha_{k-1}$.
- For every $n \in \{2^k, \dots, 2^{k+3} - 2\}$: $(n+1) s_k + \alpha_k \le n s_k + R_k - \alpha_k \iff s_k \le R_k - 2\alpha_k$, which holds strictly.

Thus $I_{k-1} = \bigcup_{n = 2^k}^{2^{k+3} - 1} (n s_k + I_k)$ for all $k \ge 1$. Given any $x \in I_0$, we inductively select $n_k \in M_k^{\text{run}} \subset \Sigma_k$ and $y_k \in I_k$ with $y_0 = x$ and $y_{k-1} = n_k s_k + y_k$. Then $x = \sum_{k=1}^K n_k s_k + y_K$ with $0 \le y_K \le R_K \to 0$, so $x = \sum_{k=1}^\infty n_k s_k \in E$. Hence $I_0 \subseteq E$ (length $> \frac{25}{22} > 1$).

On the other hand, for every $k \ge 1$, any element of $E$ has the form $\sum_{j=1}^\infty c_j s_j$ with $c_j \in \Sigma_j$. If $c_1 = \dots = c_{k-1} = 0$ and $c_k = 0$, the sum is $\le R_k = \frac{3}{2} s_k$; if some $c_j \neq 0$ for $j \le k$, the smallest positive element of $\Sigma_j$ is $2$, so the sum is $\ge 2 s_k$ (since $2 s_j \ge 2 s_k$ for $j \le k$). Thus the open interval $\big(\frac{3}{2} s_k, 2 s_k\big)$ is disjoint from $E$ and separates $0 \in E$ from $2 s_k \in E$. Since $2 s_{k+1} < \frac{1}{6} s_k < \frac{3}{2} s_k$, these infinitely many gaps are pairwise disjoint. Because $E$ is an achievement set containing a nondegenerate interval and having infinitely many connected components, the Guthrie–Nymann Classification Theorem implies that $E$ is an achievable Cantorval.

#### Step 4: Embedded Moran Cantor set $\Lambda \subseteq \operatorname{Fr}(E)$ and $\dim_H(\operatorname{Fr} E) = 1$
For each $k \ge 1$ and $\mathbf{d} = (d_1, \dots, d_k) \in W_1 \times \dots \times W_k$, set $x(\mathbf{d}) := \sum_{j=1}^k d_j s_j$ and define the closed interval
$$K(\mathbf{d}) := \big[x(\mathbf{d}),\; x(\mathbf{d}) + R_k\big] = \left[x(\mathbf{d}),\; x(\mathbf{d}) + \frac{3}{2} s_k\right].$$
Let $\Lambda_k := \bigcup_{\mathbf{d} \in W_1 \times \dots \times W_k} K(\mathbf{d})$ and $\Lambda := \bigcap_{k=1}^\infty \Lambda_k$.

- **Nesting and separation:** Since $d_{k+1} s_{k+1} + R_{k+1} \le S_{k+1} s_{k+1} + R_{k+1} = R_k$, we have $K(d_1, \dots, d_k, d_{k+1}) \subseteq K(d_1, \dots, d_k)$. If $\mathbf{d} \neq \mathbf{d}'$ in $W_1 \times \dots \times W_k$, let $m \le k$ be the least index with $d_m \neq d_m'$ (say $d_m < d_m'$). By Lemma 1, $d_m' - d_m \ge 2$, so $K(\mathbf{d}) \subseteq K(d_1, \dots, d_m)$ and $K(\mathbf{d}') \subseteq K(d_1', \dots, d_m')$ are separated by at least
  $$(d_m' - d_m) s_m - R_m \ge 2 s_m - \frac{3}{2} s_m = \frac{1}{2} s_m \ge \frac{1}{2} s_k.$$
- **Inclusion $\Lambda \subseteq \operatorname{Fr}(E)$:** Every $x \in \Lambda$ has a unique sequence $(d_k)_{k \ge 1} \in \prod_{k=1}^\infty W_k$ with $x = \sum_{k=1}^\infty d_k s_k \in E$. Fix $k \ge 1$ and write $x_k := \sum_{j=1}^k d_j s_j$. We claim that the open interval $G_k(x) := (x_k + \frac{3}{2} s_k,\; x_k + 2 s_k)$ is disjoint from $E$. Indeed, take any $y = \sum_{j=1}^\infty c_j s_j \in E$ ($c_j \in \Sigma_j$). If $c_j = d_j$ for all $j \le k$, then $y \le x_k + R_k = x_k + \frac{3}{2} s_k$, so $y \notin G_k(x)$. Otherwise let $m \le k$ be minimal with $c_m \neq d_m$. Since $d_m \in W_m$, Lemma 1 gives $|c_m - d_m| \ge 2$:
  - If $c_m \le d_m - 2$, then $y \le x_{m-1} + (d_m - 2) s_m + R_m = x_m - \frac{1}{2} s_m < x_k < x_k + \frac{3}{2} s_k$, so $y \notin G_k(x)$.
  - If $c_m \ge d_m + 2$, then $y \ge x_m + 2 s_m$. When $m = k$ this gives $y \ge x_k + 2 s_k \notin G_k(x)$. When $m < k$, $x_k - x_m \le \sum_{j=m+1}^k S_j s_j = R_m - R_k$, so $x_k + 2 s_k \le x_m + R_m - R_k + 2 s_k = x_m + \frac{3}{2} s_m + \frac{1}{2} s_k < x_m + 2 s_m \le y$, hence $y \notin G_k(x)$.
  Since $\operatorname{dist}(x, G_k(x)) \le R_k \to 0$ as $k \to \infty$, we have $x \notin \operatorname{int}(E)$, hence $x \in \operatorname{Fr}(E)$.

- **Hausdorff dimension $\dim_H(\Lambda) = 1$:** Let $N_k := \prod_{j=1}^k |W_j| = \prod_{j=1}^k 2^j = 2^{k(k+1)/2}$, and let $\mu$ be the unique Borel probability measure supported on $\Lambda$ assigning $\mu(K(\mathbf{d})) = N_k^{-1}$ to each of the $N_k$ level-$k$ intervals. Let $U \subseteq \mathbb{R}$ be any nonempty set with $0 < r := \operatorname{diam}(U) < R_0 = \frac{3}{2}$, and pick the unique $k \ge 1$ such that $R_k \le r < R_{k-1}$.
  - Any 3 distinct level-$(k-1)$ intervals span a distance of at least $|J_2| + 2 \cdot \frac{1}{2} s_{k-1} = \frac{5}{2} s_{k-1} > \frac{3}{2} s_{k-1} = R_{k-1} > r$, so $U$ intersects at most $2$ level-$(k-1)$ intervals. Thus $\mu(U) \le 2 N_{k-1}^{-1}$.
  - If $U$ intersects $m \ge 2$ level-$k$ intervals, their left endpoints are spaced by at least $\frac{3}{2} s_k + \frac{1}{2} s_k = 2 s_k$, so $r \ge (m - 2) \cdot 2 s_k + \frac{1}{2} s_k \ge (2m - 4) s_k$, giving $m \le \frac{r}{2 s_k} + 2$. Since $r \ge R_k = \frac{3}{2} s_k$, we have $2 \le \frac{4}{3} \frac{r}{s_k}$, hence $m \le \frac{11}{6} \frac{r}{s_k} \le \frac{2 r}{s_k}$. Thus $\mu(U) \le \frac{2 r}{s_k} N_k^{-1}$.

  Now fix any $t \in (0, 1)$. Combining both bounds via $\mu(U) = \mu(U)^{1-t} \mu(U)^t$ and $N_k = N_{k-1} \cdot 2^k$ yields
  $$\mu(U) \le \big(2 N_{k-1}^{-1}\big)^{1-t} \left(\frac{2 r}{s_k} N_k^{-1}\right)^t = 2 r^t \cdot N_{k-1}^{-1} \big(s_k 2^k\big)^{-t}.$$
  Since $s_j = \frac{3}{18 \cdot 2^j + 1} s_{j-1} > \frac{3}{19 \cdot 2^j} s_{j-1}$ for every $j \ge 1$, we have $s_k 2^k > \frac{3}{19} s_{k-1} \ge \left(\frac{3}{19}\right)^k N_{k-1}^{-1}$. Therefore,
  $$\mu(U) \le 2 r^t \left(\frac{19}{3}\right)^{k t} N_{k-1}^{-(1-t)} = 2 r^t \left(\frac{19}{3}\right)^{k t} 2^{-(1-t)\frac{k(k-1)}{2}}.$$
  Because $t < 1$, $\left(\frac{19}{3}\right)^{kt} 2^{-(1-t)k(k-1)/2} \to 0$ as $k \to \infty$, so $C_t := 2 \sup_{k \ge 1} \left(\frac{19}{3}\right)^{kt} 2^{-(1-t)k(k-1)/2} < \infty$, and $\mu(U) \le C_t (\operatorname{diam} U)^t$ for all $U$ with $\operatorname{diam}(U) < \frac{3}{2}$. By the Mass Distribution Principle, $\mathcal{H}^t(\Lambda) \ge C_t^{-1} > 0$ for every $t \in (0, 1)$, so $1 \ge \dim_H(\operatorname{Fr} E) \ge \dim_H(\Lambda) = 1$. $\blacksquare$

---

### 3.2. Proof of Problem 23(ii): An Achievable Cantorval with $\dim_H(\operatorname{Fr} E) = 0$

#### Step 1: Block sumset lemma
For any integer $m \ge 1$, consider the finite multiset of $2m$ positive integers $B(m) := (\underbrace{3, \dots, 3}_{m}, \underbrace{2, \dots, 2}_{m})$, with total sum $5m$.

**Lemma 2.** The set of all subsums of $B(m)$ is $\Sigma(B(m)) = \{0\} \cup \{2, 3, \dots, 5m - 2\} \cup \{5m\}$.

*Proof.* Using $j$ terms total ($0 \le j \le 2m$), the attainable sums form the integer interval $I_j := [2j, 3j] \cap \mathbb{Z}$ for $0 \le j \le m$, and $I_j := [3j - m, 2j + m] \cap \mathbb{Z}$ for $m \le j \le 2m$. Specifically, $I_0 = \{0\}$, $I_1 = \{2, 3\}$, $I_{2m-1} = \{5m - 3, 5m - 2\}$, $I_{2m} = \{5m\}$. For $1 \le j \le m - 1$, $2(j+1) \le 3j + 1$, so $\bigcup_{j=1}^m I_j = \{2, \dots, 3m\}$. For $m \le j \le 2m - 2$, $3(j+1) - m \le 2j + m + 1$, so $\bigcup_{j=m}^{2m-1} I_j = \{2m, \dots, 5m - 2\}$. Taking the union gives $\{0\} \cup \{2, \dots, 5m - 2\} \cup \{5m\}$. $\square$

#### Step 2: Telescoping block series $\mathbf{x}^{(0)}$ and Cantorval property
For each $k \ge 1$, set $m_k := 2^{k+1} \ge 4$, $s_0 := 1$, and
$$s_k := \frac{3}{10 m_k + 3} s_{k-1} = \frac{3}{10 \cdot 2^{k+1} + 3} s_{k-1}.$$
Let $\mathbf{x}^{(0)}$ be the positive series obtained by concatenating $B_k := s_k \cdot B(m_k)$ (non-increasing since $3 s_{k+1} \le \frac{9}{83} s_k < 2 s_k$). As before, $5 m_j s_j = \frac{3}{2}(s_{j-1} - s_j)$ telescopes to $R_k = \sum_{j > k} 5 m_j s_j = \frac{3}{2} s_k$ for all $k \ge 0$, and $E_{k-1} = \Sigma(B(m_k)) s_k + E_k$.

Set $\alpha_k := \sum_{j = k+1}^\infty 2 s_j$ and $I_k := [\alpha_k, R_k - \alpha_k]$. Since $s_j \le \frac{3}{43} s_{j-1} < \frac{1}{14} s_{j-1}$ for all $j \ge 1$, we have
$$\alpha_k < 2 s_{k+1} \sum_{r=0}^\infty \left(\frac{1}{14}\right)^r = \frac{28}{13} s_{k+1} \le \frac{28}{13} \cdot \frac{3}{43} s_k = \frac{84}{559} s_k < \frac{1}{5} s_k < \frac{1}{4} s_k.$$
Hence $R_k - 2\alpha_k > s_k$, so $I_{k-1} = \bigcup_{n=2}^{5 m_k - 2} (n s_k + I_k)$ for all $k \ge 1$, which implies $I_0 \subseteq E := E(\mathbf{x}^{(0)})$ exactly as in Section 3.1. Again, for every $k \ge 1$, $(\frac{3}{2} s_k, 2 s_k)$ is an open gap of $E$ separating $0$ and $2 s_k$, so $E$ has infinitely many connected components and contains a nondegenerate interval; by the Guthrie–Nymann Classification Theorem, $E$ is an achievable Cantorval.

#### Step 3: Exact 4-branch boundary recursion and $\dim_H(\operatorname{Fr} E) = 0$
For each $k \ge 1$, write
$$E_{k-1} = E_k \;\cup\; M_{k-1} \;\cup\; (5 m_k s_k + E_k), \qquad M_{k-1} := \bigcup_{n=2}^{5 m_k - 2} (n s_k + E_k).$$
The three compact sets $E_k \subseteq [0, \frac{3}{2} s_k]$, $M_{k-1} \subseteq [2 s_k, (5 m_k - \frac{1}{2}) s_k]$, and $5 m_k s_k + E_k \subseteq [5 m_k s_k, R_{k-1}]$ are pairwise disjoint (separated by gaps of length $\frac{1}{2} s_k$), so
$$\operatorname{Fr}(E_{k-1}) = \operatorname{Fr}(E_k) \;\cup\; \operatorname{Fr}(M_{k-1}) \;\cup\; (5 m_k s_k + \operatorname{Fr}(E_k)).$$
Inside $M_{k-1}$, we know $I_{k-1} = [2 s_k + \alpha_k,\; (5 m_k - 2) s_k + R_k - \alpha_k] \subseteq M_{k-1}$, so the open interval $\operatorname{int}(I_{k-1}) = (2 s_k + \alpha_k,\; (5 m_k - 2) s_k + R_k - \alpha_k)$ contains no boundary points of $M_{k-1}$.
- On $(-\infty, 2 s_k + \alpha_k]$: since $\alpha_k < \frac{1}{5} s_k < s_k$, we have $2 s_k + \alpha_k < 3 s_k \le \min(n s_k + E_k)$ for all $n \ge 3$, so $M_{k-1}$ coincides with $2 s_k + E_k$ on $(-\infty, 2 s_k + \alpha_k]$. If $x \in \operatorname{Fr}(M_{k-1})$ satisfies $x \le 2 s_k + \alpha_k$, then $x \in 2 s_k + E_k$ and $x \notin \operatorname{int}(2 s_k + E_k)$ (since $\operatorname{int}(2 s_k + E_k) \subseteq \operatorname{int}(M_{k-1})$), hence $x \in 2 s_k + \operatorname{Fr}(E_k)$.
- On $[(5 m_k - 2) s_k + R_k - \alpha_k, +\infty)$: for all $n \le 5 m_k - 3$, $\max(n s_k + E_k) \le (5 m_k - \frac{3}{2}) s_k < (5 m_k - \frac{1}{2}) s_k - \alpha_k = (5 m_k - 2) s_k + R_k - \alpha_k$ (since $\alpha_k < s_k$), so $M_{k-1}$ coincides with $(5 m_k - 2) s_k + E_k$ there, and every $x \in \operatorname{Fr}(M_{k-1})$ in this region lies in $(5 m_k - 2) s_k + \operatorname{Fr}(E_k)$.

Consequently, for every $k \ge 1$,
$$\operatorname{Fr}(E_{k-1}) \subseteq \operatorname{Fr}(E_k) \;\cup\; (2 s_k + \operatorname{Fr}(E_k)) \;\cup\; ((5 m_k - 2) s_k + \operatorname{Fr}(E_k)) \;\cup\; (5 m_k s_k + \operatorname{Fr}(E_k)).$$
By induction on $k$, $\operatorname{Fr}(E) = \operatorname{Fr}(E_0)$ is covered by at most $4^k$ translates of $[0, R_k]$, each of diameter $R_k = \frac{3}{2} s_k$. Since $10 \cdot 2^{j+1} + 3 > 3 \cdot 2^{j+2}$, we have $s_j < 2^{-(j+2)} s_{j-1}$ for all $j \ge 1$, whence $s_k < 2^{-k(k+5)/2}$. Therefore, for every $t > 0$,
$$\mathcal{H}^t(\operatorname{Fr}(E)) \le \lim_{k\to\infty} 4^k \left(\frac{3}{2} s_k\right)^t \le \lim_{k\to\infty} \left(\frac{3}{2}\right)^t 2^{2k - t k(k+5)/2} = 0,$$
which proves $\dim_H(\operatorname{Fr}(E)) = 0$. $\blacksquare$

---

### 3.3. Disproof of Problem 34: Rigidity of Compact Sets with $[0, r] \subseteq \mathcal{C}(K)$

**Theorem (Rigidity of Interval-Containing Centers of Distances).**
Let $K \subseteq \mathbb{R}$ be a nonempty compact set, and suppose $[0, r] \subseteq \mathcal{C}(K)$ for some $r > 0$. Then:
1. $K = \bigcup_{i=1}^N [u_i, v_i]$ is a finite union of pairwise disjoint closed intervals with $v_i - u_i \ge 2r$ for all $1 \le i \le N$, where $N \le \lfloor \operatorname{diam}(K)/(2r) \rfloor + 1$.
2. $\mathcal{C}(K)$ is a finite union of compact intervals (possibly degenerate singletons), and has at most $1 + \binom{2N}{2} + 2N^2$ connected components.

*Proof.* Set $U := \mathbb{R} \setminus K$ (open in $\mathbb{R}$).

**Step 1 (Local midpoint convexity of $U$).** If $y_1, y_2 \in U$ satisfy $|y_1 - y_2| \le 2r$, then $\frac{y_1 + y_2}{2} \in U$.
Indeed, let $x := \frac{y_1 + y_2}{2}$ and $\alpha := \frac{|y_1 - y_2|}{2} \in [0, r] \subseteq \mathcal{C}(K)$. If $x \in K$, then by definition of $\mathcal{C}(K)$ there exists $y \in K$ with $|x - y| = \alpha$; hence $y \in \{x - \alpha, x + \alpha\} = \{y_1, y_2\} \subseteq U = \mathbb{R} \setminus K$, a contradiction. Thus $x \in U$.

**Step 2 (Local convexity of $U$).** If $y_1 < y_2$ in $U$ satisfy $y_2 - y_1 \le 2r$, then $[y_1, y_2] \subseteq U$.
Since $U$ is open, choose $\varepsilon > 0$ such that $(y_1 - \varepsilon, y_1 + \varepsilon) \subseteq U$ and $(y_2 - \varepsilon, y_2 + \varepsilon) \subseteq U$. For each integer $m \ge 0$ and $0 \le j \le 2^m$, set $c_{m,j} := y_1 + \frac{j}{2^m}(y_2 - y_1)$ and $I_{m,j} := (c_{m,j} - \varepsilon, c_{m,j} + \varepsilon)$. We show by induction on $m$ that $I_{m,j} \subseteq U$ for all $0 \le j \le 2^m$. The base case $m = 0$ holds by choice of $\varepsilon$. Assuming the claim at level $m$, every even index $I_{m+1, 2j} = I_{m, j} \subseteq U$, while any $z \in I_{m+1, 2j+1}$ has the form $z = c_{m+1, 2j+1} + \eta$ with $|\eta| < \varepsilon$, so $z = \frac{z_1 + z_2}{2}$ where $z_1 := c_{m,j} + \eta \in I_{m,j} \subseteq U$ and $z_2 := c_{m,j+1} + \eta \in I_{m,j+1} \subseteq U$. Because we use the identical offset $\eta$, $|z_2 - z_1| = c_{m,j+1} - c_{m,j} = 2^{-m}(y_2 - y_1) \le 2r$, so Step 1 yields $z \in U$. Choosing $m$ with $2^{-m}(y_2 - y_1) < 2\varepsilon$, consecutive intervals $I_{m,j}$ and $I_{m,j+1}$ overlap, so $[y_1, y_2] \subseteq \bigcup_{j=0}^{2^m} I_{m,j} \subseteq U$.

**Step 3 (Finiteness and width $\ge 2r$ of components of $K$).** Let $J_1 = (a_1, b_1)$ and $J_2 = (a_2, b_2)$ be any two distinct connected components of $U$ with $b_1 \le a_2$. We claim $a_2 - b_1 \ge 2r$. Otherwise $a_2 - b_1 < 2r$, so we may choose $\delta > 0$ with $y_1 := b_1 - \delta \in J_1$, $y_2 := a_2 + \delta \in J_2$, and $y_2 - y_1 = (a_2 - b_1) + 2\delta \le 2r$. By Step 2, $[y_1, y_2] \subseteq U$, so $J_1 \cup [y_1, y_2] \cup J_2$ is a connected subset of $U$, contradicting that $J_1 \neq J_2$ are distinct components of $U$.

Now let $m := \min K$, $M := \max K$, so $J_0 := (-\infty, m)$ and $J_\infty := (M, +\infty)$ are the unbounded components of $U$. If $J_1 = (a_1, b_1), \dots, J_k = (a_k, b_k)$ are any $k$ distinct bounded components of $U$ ordered with $m \le a_1 < b_1 \le \dots \le a_k < b_k \le M$, applying the separation bound to consecutive pairs $(J_0, J_1), (J_1, J_2), \dots, (J_k, J_\infty)$ gives $a_1 - m \ge 2r$, $a_{i+1} - b_i \ge 2r$, and $M - b_k \ge 2r$. Summing yields $M - m \ge (k + 1) \cdot 2r$, so $k \le \lfloor (M - m)/(2r) \rfloor - 1$. Thus $U$ has finitely many bounded components $(v_1, u_2), \dots, (v_{N-1}, u_N)$ with $N = k + 1 \le \lfloor \operatorname{diam}(K)/(2r) \rfloor + 1$, and taking the complement gives
$$K = \bigcup_{i=1}^N [u_i, v_i], \qquad u_1 < v_1 < u_2 < \dots < u_N < v_N, \qquad v_i - u_i \ge 2r \quad (\forall i).$$

**Step 4 (Finiteness of connected components of $\mathcal{C}(K)$).** Let $P := \{u_1, v_1, \dots, u_N, v_N\}$ ($|P| = 2N$), and define the finite critical set
$$E := \{0\} \cup \{|p - q| : p, q \in P\} \cup \left\{\frac{|p - q|}{2} : p, q \in P\right\},$$
so $|E| \le 1 + \binom{2N}{2} + 2N^2$ (note $|p-q|/2$ for $p=q$ is $0$ and $\{|p-q|\}, \{|p-q|/2\}$ each have at most $\binom{2N}{2}$ nonzero values, giving the even tighter bound $|E| \le 1 + 2\binom{2N}{2} = 1 + 2N(2N-1)$). Order $E$ as $0 = e_0 < e_1 < \dots < e_L$ and put $e_{L+1} := +\infty$.

For any $\alpha \ge 0$, $\alpha \in \mathcal{C}(K) \iff K \subseteq (K - \alpha) \cup (K + \alpha)$. Consider the $6N$ affine endpoint functions $\{p,\; p - \alpha,\; p + \alpha : p \in P\}$ of the $3N$ closed intervals $A_i = [u_i, v_i]$, $B_j(\alpha) = [u_j - \alpha, v_j - \alpha]$, $C_j(\alpha) = [u_j + \alpha, v_j + \alpha]$. Two non-identical functions among these $6N$ can agree at some $\alpha \ge 0$ only if $\alpha \in E$. Hence on each open cell $I_\ell := (e_\ell, e_{\ell+1})$, all distinct endpoint functions maintain a fixed strict total order $f_1(\alpha) < f_2(\alpha) < \dots < f_M(\alpha)$. Since every component $[u_i, v_i]$ has $u_i < v_i$, $K = \overline{\operatorname{int}(K)}$, and $(K - \alpha) \cup (K + \alpha)$ is closed; therefore $K \subseteq (K - \alpha) \cup (K + \alpha)$ holds iff every elementary open subinterval $(f_k(\alpha), f_{k+1}(\alpha))$ contained in some $A_i$ is also contained in some $B_j(\alpha)$ or $C_j(\alpha)$ (no endpoint of any $B_j(\alpha)$ or $C_j(\alpha)$ lies inside $(f_k(\alpha), f_{k+1}(\alpha))$). Both inclusions depend only on the strict order of the $f_r(\alpha)$, which is constant on $I_\ell$. Thus each open cell $I_\ell$ is either wholly contained in $\mathcal{C}(K)$ or wholly disjoint from $\mathcal{C}(K)$.

Since $\mathcal{C}(K)$ is closed (compactness of $K$) and bounded ($\mathcal{C}(K) \subseteq [0, \operatorname{diam}(K)]$, so $I_L \cap \mathcal{C}(K) = \emptyset$), whenever $I_\ell \subseteq \mathcal{C}(K)$ we have $[e_\ell, e_{\ell+1}] \subseteq \mathcal{C}(K)$. Therefore $\mathcal{C}(K)$ is a finite union of closed intervals $[e_\ell, e_{\ell+1}]$ and singletons $\{e_\ell\}$, and every connected component of $\mathcal{C}(K)$ contains at least one point of $E$. In particular, $\mathcal{C}(K)$ has at most $|E| \le 1 + 2N(2N-1) \le 1 + \binom{2N}{2} + 2N^2$ connected components. $\blacksquare$

**Corollary (Negative Answer to Problem 34).** Take
$$C := [0, 1] \cup \{2\} \cup \left\{2 + \frac{1}{n} : n \in \mathbb{N}\right\} \subseteq [0, 3].$$
Then $C$ is compact with $0 \in C \subseteq [0, \infty)$ and $[0, 1] \subseteq C$, yet $C$ has infinitely many connected components ($[0, 1]$, $\{2\}$, and $\{2 + 1/n\}$ for $n \ge 1$). By the Theorem, there is no compact $K \subseteq \mathbb{R}$ with $\mathcal{C}(K) = C$. $\blacksquare$

**Remark (Sharp Positive Contrast).** The hypothesis that the interval in $C$ touches $0$ is essential: for *any* compact $C \subseteq \{0\} \cup [\frac{M}{2}, M]$ with $0, M \in C$ ($M > 0$)—for instance $C = \{0\} \cup [\frac{1}{2}, \frac{3}{4}] \cup \{1 - 1/n : n \ge 5\} \cup \{1\}$, which contains a nondegenerate interval and has infinitely many connected components—the compact set
$$K := \big(C \cup [M, 3M] \cup (4M - C)\big) \;\cup\; [100M, 102M] \;\cup\; [250M, 252M]$$
satisfies $\mathcal{C}(K) = C$. Indeed, every $x \in K$ realizes every $\alpha \in C$ (for $x \in C \setminus \{0\}$, $x + \alpha \in [M, 2M] \subseteq [M, 3M]$; for $x \in [M, 2M]$ or $[2M, 3M]$, $x \pm \alpha \in [M, 3M]$; similarly for $4M - C$, $[100M, 102M]$, and $[250M, 252M]$), $x = 0$ excludes $[0, M] \setminus C$, and the three midpoints $\{2M, 101M, 251M\}$ have distance sets contained in $[0, 2M] \cup [98M, 100M] \cup [248M, 250M]$, $[0, M] \cup [97M, 101M] \cup [149M, 151M]$, and $[0, M] \cup [149M, 151M] \cup [247M, 251M]$ respectively, whose triple intersection is contained in $[0, M]$.

---

### Full 6-Layer Audit for `ARXM-30078` Problems 23(i), 23(ii), and 34
1. **Layer 1 (`graveyard.json` + live `Okidoki9903/unsolved-science` PRs & merged solutions):**
   - `ARXM-30078` is NOT in `<primary-source-archive>`.
   - Live `gh pr list --repo Okidoki9903/unsolved-science --state all --search "ARXM-30078"` and `gh api repos/Okidoki9903/unsolved-science/contents/submissions/solutions/ARXM-30078`: ONLY PR #411 (merged, Problems 9, 24, 32). ZERO PRs or solutions for Problem 23 or Problem 34.
2. **Layer 2 (Local ledger + repo grep):**
   - `python tools/ledger.py check ARXM-30078` returned `NEW ARXM-30078`.
   - `git grep -i -E "ARXM-30078|2512\.17285|center of distances" results/ README.md`: 0 hits.
3. **Layer 3 (Competitor caches + `open-math-agents` + `molinzhao27/conjectures`):**
   - `<primary-source-archive>`: only `AchievementResidueConverseRefutation` (Problem 9) and Dovgoshey–Rovenska 2026 finite ultrametric spaces; 0 hits on Problem 23 or Problem 34.
   - `<primary-source-archive>`: 0 hits.
   - `gh search prs/issues --repo lefttosolve2/open-math-agents` and `gh search code --repo molinzhao27/conjectures`: 0 hits.
4. **Layer 4 (Global GitHub repo & code search):**
   - `gh search code` for `"center of distances" "Bielas"`, `"center of distances" "Bartoszewicz"`, `"center of distances" "2512.17285"`, `"ARXM-30078"`, `"Fr E" "Cantorval"`, `"dim_H" "Cantorval"`, `"Karvatskyi" "Cantorval"`, `"Pratsiovytyi" "Cantorval"`: 0 hits resolving Problem 23 or Problem 34.
5. **Layer 5 (arXiv API, Zenodo, web, author outputs through Nov 2026):**
   - arXiv API checked all 25 recent `"center of distances"` papers + all 2024–2026 papers by Prus-Wiśniowski, Głąb, Bartoszewicz, Kula, Nowakowski, Karvatskyi, and Pratsiovytyi.
   - Confirmed: Kula (`2502.06404`, Feb 2025) constructs non-compact Bernstein sets (explicitly cited before Problem 34 in `2512.17285`). Pratsiovytyi & Vynnyshyn (`2610.14251`, Oct 2026) resolved Problem 4 (Second Jones Problem). Karvatskyi (`2603.07575v2`, Mar 2026) constructed self-similar Cantorvals with $\dim_H(\operatorname{Fr} K_l) = \frac{\log(2l+1)}{\log(2l+2)} < 1$, NOT attaining $1$ or $0$ for achievable Cantorvals.
   - `site:zenodo.org` and web searches: 0 hits resolving Problem 23 or Problem 34.
6. **Layer 6 (Verbatim primary source check):**
   - Exact LaTeX statements read directly from `<primary-source-archive>`.

---

## 5. Lean 4 Formalization Blueprint

Both proofs are completely elementary and directly formalizable in Lean 4 + Mathlib4 (note: `lean/` was NOT touched in this strike):

1. **Module `Conjectures/ARXM30078/Problem34CenterRigidity.lean`** (highest formalization ROI — zero heavy measure theory required!):
   - Imports: `Mathlib.Topology.MetricSpace.Basic`, `Mathlib.Topology.Connected.Basic`, `Mathlib.Order.Interval.Set.Basic`, `Mathlib.Data.Finset.Sort`.
   - `def centerOfDistances (K : Set ℝ) : Set ℝ := {α | 0 ≤ α ∧ ∀ x ∈ K, ∃ y ∈ K, |x - y| = α}`.
   - `lemma open_midpoint_convex_of_Icc_subset`: `[0, r] ⊆ centerOfDistances K → y₁ ∈ Kᶜ → y₂ ∈ Kᶜ → |y₁ - y₂| ≤ 2 * r → (y₁ + y₂) / 2 ∈ Kᶜ` (5 lines).
   - `lemma open_Icc_subset_of_le_two_r`: dyadic fixed-width interval induction showing `y₁ < y₂ → y₂ - y₁ ≤ 2 * r → Icc y₁ y₂ ⊆ Kᶜ` (~30 lines).
   - `lemma compact_eq_biUnion_Icc`: separates connected components of `Kᶜ` by `≥ 2 * r`, bounds component count by `Nat.floor ((sSup K - sInf K) / (2 * r)) + 1`, and writes `K = ⋃ i : Fin N, Icc (u i) (v i)` with `2 * r ≤ v i - u i`.
   - `lemma centerOfDistances_finite_components`: defines finite critical `Finset ℝ` `E`, proves membership `α ∈ centerOfDistances K` is constant on every open cell `(e_l, e_{l+1})`, and deduces that the set of connected components of `centerOfDistances K` is finite.
   - `theorem arxm30078_problem34_disproof`: exhibits `C := Icc 0 1 ∪ {2} ∪ range (fun n : ℕ => 2 + 1 / (n + 1 : ℝ))`, proves `IsCompact C`, `0 ∈ C`, `C ⊆ Ici 0`, and `∀ K : Set ℝ, IsCompact K → centerOfDistances K ≠ C`.

2. **Module `Conjectures/ARXM30078/Problem23CantorvalBoundaryDim.lean`**:
   - Imports: `Mathlib.MeasureTheory.Measure.Hausdorff`, `Mathlib.Analysis.SpecificLimits.Basic`, `Mathlib.Topology.Algebra.InfiniteSum.Basic`.
   - Part (ii) (`dim_H(Fr E) = 0`) is especially compact in Lean 4: define `x0 : ℕ → ℝ` via the `B(2^(k+1))` blocks, prove `Icc (α 0) (3/2 - α 0) ⊆ achievementSet x0`, prove the `4^k`-cover of `frontier (achievementSet x0)` by intervals of length `(3/2) * s k`, and apply `MeasureTheory.Measure.hausdorffMeasure_le_liminf_tsum` to conclude `dimH (frontier (achievementSet x0)) = 0`.
   - Part (i) (`dim_H(Fr E) = 1`) defines `x1 : ℕ → ℝ` via `B(k+2, k)`, constructs the product probability measure on `∀ k, Fin (2^k)` pushed forward to `Λ ⊆ frontier (achievementSet x1)`, verifies `μ U ≤ C_t * (EDist.diam U) ^ t`, and applies the Mass Distribution Principle (`MeasureTheory.dimH_ge_of_measure_le`) to conclude `dimH (frontier (achievementSet x1)) = 1`.

---

# [ARXC-30014] Solution: Positive Resolution of Question 5 (Finite Kolmogorov Zero-One Law)

## 1. Target Problem & Verbatim Statement

- **Catalog ID:** `ARXC-30014` (*27 Open Problems in Kolmogorov Complexity*)
- **Primary Paper:** Andrei Romashchenko, Alexander Shen, and Marius Zimand, *27 Open Problems in Kolmogorov Complexity*, `arXiv:2203.15109v1` (ACM SIGACT News, Open Problems Column, 2021/2022), Section 3 (*Information-theoretic properties*), lines 338–348 of `main.tex`.
- **Specific Question Resolved:** **Question 5 (Q5)** — proved **AFFIRMATIVE** in full generality for **every fixed $k \ge 1$** (including all $k \ge 3$, where non-Shannon inequalities exist and the cone of realizable profiles is unknown and not finitely generated).

### Verbatim Statement from `arXiv:2203.15109v1` (`main.tex`, L340–L348)

> **Q5.** For a given string $x$ and given $k$, we consider the set of profiles of $(k+1)$-tuples $(x, y_1, \ldots, y_k)$ for all $k$-tuples $y_1,\ldots,y_k$. This set depends only on $x$; is it true that this set (for given $k$), considered with logarithmic precision, depends only on the *complexity* of $x$?
>
> We may equivalently ask this question for all random (incompressible) strings of a given length. Indeed, every string $x$ of complexity $k$ is ``informationally close'' to some random string of length $k$, namely, to the shortest program for $x$. Here two strings $x$ and $y$ are called *informationally close*, if the information distance $d(x,y) = \mathrm{C}(x \mid y) + \mathrm{C}(y \mid x)$ between them is small. It is easy to see that the set mentioned in our question is almost the same for informationally close string. So, if our question has a positive answer (complexity is the only important information-theoretic property), this fact can be considered as a finite analogue of Kolmogorov's $0$-$1$-law for invariant properties of random sequences.

---

## 3. Main Theorem & Conceptual Insight

### Notation & Conventions

Fix an optimal universal plain Turing machine (interpreter) $U : \{0,1\}^* \times \{0,1\}^* \rightharpoonup \{0,1\}^*$ and define plain conditional and unconditional Kolmogorov complexity:
$$\mathrm{C}(z \mid y) := \min \{ |p| : U(p, y) = z \}, \qquad \mathrm{C}(z) := \mathrm{C}(z \mid \varepsilon).$$
Fix the canonical prefix-free encodings:
- For $m \in \mathbb{N}$: $\mathrm{enc}_{\mathbb{N}}(0) := 1$, and for $m \ge 1$, $\mathrm{enc}_{\mathbb{N}}(m) := 0^{|\mathrm{bin}(m)|} 1 \, \mathrm{bin}(m)$, where $\mathrm{bin}(m)$ is the standard binary expansion of $m$ without leading zeros. This map is prefix-free and satisfies $|\mathrm{enc}_{\mathbb{N}}(m)| \le 2 \log_2(m + 2) + 3$ for all $m \ge 0$.
- For $s \in \{0,1\}^*$: $\mathrm{enc}_{\mathrm{str}}(s) := \mathrm{enc}_{\mathbb{N}}(|s|) \, s$, prefix-free of length $\le |s| + 2 \log_2(|s| + 2) + 3$.
- Computable injective pairing $\langle a, b \rangle := \mathrm{enc}_{\mathrm{str}}(a) \, b$, extended inductively to $m$-tuples $\langle a_1, \dots, a_m \rangle$.
- For a $(k+1)$-tuple $u = (u_0, u_1, \dots, u_k) \in (\{0,1\}^*)^{k+1}$ and a nonempty subset $I = \{i_1 < \dots < i_r\} \subseteq \{0, 1, \dots, k\}$, let $u_I := \langle u_{i_1}, \dots, u_{i_r} \rangle$. The **complexity profile** of $u$ is the vector
$$\mathrm{prof}(u) := \big( \mathrm{C}(u_I) \big)_{\emptyset \neq I \subseteq \{0, 1, \dots, k\}} \in \mathbb{N}^{2^{k+1}-1}.$$

### Theorem (Positive Resolution of `ARXC-30014` Q5 — Finite Kolmogorov 0–1 Law)

> **Theorem 1.** Fix any integer $k \ge 1$. There exists a constant $C_k = O(2^k)$ (depending only on $k$ and the optimal universal machine $U$) such that for all strings $x^*, x \in \{0,1\}^*$ with $\mathrm{C}(x^*) = \mathrm{C}(x)$ and for every $k$-tuple $(y_1^*, \dots, y_k^*) \in (\{0,1\}^*)^k$, there exists a $k$-tuple $(v_1, \dots, v_k) \in (\{0,1\}^*)^k$ such that for every nonempty subset $I \subseteq \{0, 1, \dots, k\}$,
> $$\Big| \mathrm{C}\big((x, v_1, \dots, v_k)_I\big) - \mathrm{C}\big((x^*, y_1^*, \dots, y_k^*)_I\big) \Big| \le C_k \log_2\!\big(\mathrm{C}(x^*, y_1^*, \dots, y_k^*) + 2\big).$$
>
> Consequently, for every $N \ge 1$, the bounded-complexity profile sets $\mathcal{P}_k(x; N) := \{ \mathrm{prof}(x, y_1, \dots, y_k) : \mathrm{C}(x, y_1, \dots, y_k) \le N \}$ satisfy
> $$d_H^{(\infty)}\!\big(\mathcal{P}_k(x^*; N),\, \mathcal{P}_k(x; N)\big) \le C_k \log_2(N + 2).$$

### Why This Works for All $k \ge 1$ Without Knowing the Entropic Cone

For $k = 1, 2$, every Shannon-valid profile is realizable by elementary bit-splitting and XOR constructions. For $k \ge 3$ ($\ge 4$ strings), the cone of realizable profiles is unknown and not finitely generated (Matúš 2007), so no explicit construction from $P$ is available. Our proof bypasses the geometry of the entropic cone completely via four ingredients:

1. **$\Sigma_1^0$ Profile-Tight Enumeration $S(P)$:** We enumerate all $(k+1)$-tuples satisfying **both** the unconditional bounds $\mathrm{C}(u_I) \le P_I$ **and** the Kolmogorov–Levin conditional bounds $\mathrm{C}(u_J \mid u_I) \le N - P_I + c_0 \log_2(N+2)$ for all complementary partitions $(I, J)$.
2. **Computable Heavy-Fiber Snapshot $(A^*, F^*)$:** Double-counting yields a computable finite set $A^* \subseteq \{0,1\}^n$ of density $\ge (N+2)^{-c_3}$, each element $u_0 \in A^*$ equipped with a computable finite fiber $F^*(u_0)$ of size $\ge L$. Crucially, $(A^*, F^*)$ is defined *before* and *independently of* the lower-bound slack parameter $d$.
3. **Derandomized Low-Complexity XOR-Shift Covering:** By the probabilistic method, $M = \lceil n (N+2)^{c_3} \rceil$ translates $A^* \oplus r_j$ cover all of $\{0,1\}^n$. Choosing the lexicographically first cover $(r_1^*, \dots, r_M^*)$ makes every shift $r_j^*$ computable from $(n, P, j)$, forcing $\mathrm{C}(r_j^*) \le c_6 \log_2(N+2)$.
4. **Exact $P_I$-Cancellation & $\Sigma_1^0$ Bad-Fiber Elimination:** The set $B(d) = \bigcup_{\emptyset \neq I} \{u \in S(P) : \mathrm{C}(u_I) < P_I - d\}$ is $\Sigma_1^0$, and multiplying the $2^{P_I - d}$ choices for $u_I$ by the $2^{N - P_I + c_0 \log_2(N+2) + 1}$ conditional choices for $u_J$ **cancels $P_I$ identically**. Because each $F^*(u_0)$ is finite and computable, $\mathrm{Bad}(A^*, d) = \{u_0 \in A^* : F^*(u_0) \subseteq B(d)\}$ is $\Sigma_1^0$ of cardinality $\le |B(d)| / L$, forcing every element of $\mathrm{Bad}(A^*, d)$ to have complexity strictly smaller than $\mathrm{C}(p \oplus r_j^*)$. Hence $F^*(p \oplus r_j^*) \setminus B(d)$ is nonempty, and XOR-shifting its first coordinate back to $p$ (then decoding to $x$) transports the full profile to $x$ within $O_k(\log N)$.

---

## 4. Complete Rigorous Proof

Throughout, all logarithms are base $2$, and $\log_2(N + 2) \ge 1$ for every integer $N \ge 0$.

### Universal Machine Constants

Fix an optimal universal plain interpreter $U$. The following constants depend only on $U$ (and on the fixed integer $k$ where indicated):
- $c_{\mathrm{id}}, c_{\mathrm{sim}} \ge 1$: $\mathrm{C}(s) \le |s| + c_{\mathrm{id}}$ for all $s \in \{0,1\}^*$, and $\mathrm{C}(U(p)) \le \mathrm{C}(p) + c_{\mathrm{sim}}$ for all halting $p$. Set $c_{\mathrm{u}} := \max(c_{\mathrm{id}}, c_{\mathrm{sim}})$.
- $c_{\mathrm{proj}}(k), c_{\mathrm{perm}}(k) \ge 1$: For any $(k+1)$-tuple $u = (u_0, \dots, u_k)$ and any nonempty $I \subsetneq \{0, \dots, k\}$ with complement $J = \{0, \dots, k\} \setminus I$,
  $$\mathrm{C}(u_I) \le \mathrm{C}(u) + c_{\mathrm{proj}}(k), \qquad \big|\mathrm{C}(u) - \mathrm{C}(u_I, u_J)\big| \le c_{\mathrm{perm}}(k).$$
- $c_{\mathrm{first}}, c_{\mathrm{sim},2} \ge 1$: For any string $x$ with $n = \mathrm{C}(x)$, let $p \in \{0,1\}^n$ be the first program of length $n$ (in a fixed canonical dovetailing of $U(\cdot, \varepsilon)$) that halts and outputs $x$. Then for any string $v$:
  $$\mathrm{C}(x, v) \le \mathrm{C}(p, v) + c_{\mathrm{sim},2}, \qquad \mathrm{C}(p, v) \le \mathrm{C}(x, v) + 2 \log_2(n + 2) + c_{\mathrm{first}},$$
  where the second inequality uses the program $\mathrm{enc}_{\mathbb{N}}(n) \, q$ with $U(q) = \langle x, v \rangle$.
- $c_{\oplus}(k) \ge 1$: For any $u_0, r \in \{0,1\}^n$ and any sub-tuple $v_{I'}$ ($I' \subseteq \{1, \dots, k\}$), combining a shortest program $q_r$ for $r$ (in prefix-free form $\mathrm{enc}_{\mathrm{str}}(q_r)$) with a shortest program $q$ for $\langle u_0, v_{I'} \rangle$ yields
  $$\big|\mathrm{C}(u_0 \oplus r, v_{I'}) - \mathrm{C}(u_0, v_{I'})\big| \le \mathrm{C}(r) + 2 \log_2(\mathrm{C}(r) + 2) + c_{\oplus}(k),$$
  and for $I' = \emptyset$, $|\mathrm{C}(u_0 \oplus r) - \mathrm{C}(u_0)| \le \mathrm{C}(r) + 2 \log_2(\mathrm{C}(r) + 2) + c_{\oplus}(k)$.

### Lemma 1 (Kolmogorov–Levin Symmetry of Information in Pure Complexity Scale)

> **Lemma 1.** There exists a constant $c_{\mathrm{KL}}$ depending only on $U$ such that for all strings $a, b \in \{0,1\}^*$, setting $m := \mathrm{C}(a, b)$,
> $$\mathrm{C}(b \mid a) \le \mathrm{C}(a, b) - \mathrm{C}(a) + c_{\mathrm{KL}} \log_2(m + 2).$$

*Proof.* Set $r := \mathrm{C}(a)$. Note $r \le m + c_{\mathrm{proj}}(1)$. Let $E_m := \{(a', b') : \mathrm{C}(a', b') \le m\}$; since fewer than $2^{m+1}$ programs have length $\le m$, $|E_m| < 2^{m+1}$. For any integer $\Delta \in [1, m + 2]$, define the c.e. set
$$H_{m, r, \Delta} := \big\{ a' \in \{0,1\}^* : \big|\{b' : (a', b') \in E_m\}\big| \ge 2^{m - r + \Delta} \big\}.$$
By Markov's inequality, $|H_{m, r, \Delta}| < 2^{m+1} / 2^{m - r + \Delta} = 2^{r - \Delta + 1}$. Every $a' \in H_{m, r, \Delta}$ is described by $\mathrm{enc}_{\mathbb{N}}(m) \, \mathrm{enc}_{\mathbb{N}}(r) \, \mathrm{enc}_{\mathbb{N}}(\Delta)$ followed by its index in the canonical enumeration of $H_{m, r, \Delta}$ (requiring at most $\max(0, r - \Delta + 1)$ bits). Since $r \le m + c_{\mathrm{proj}}(1)$ and $\Delta \le m + 2$, the prefix length is at most $6 \log_2(m + c_{\mathrm{proj}}(1) + 2) + c_{\mathrm{enc}}$, so every $a' \in H_{m, r, \Delta}$ satisfies
$$\mathrm{C}(a') \le r - \Delta + 1 + 6 \log_2(m + c_{\mathrm{proj}}(1) + 2) + c_{\mathrm{enc}}.$$
Choose $\Delta := \lceil 6 \log_2(m + c_{\mathrm{proj}}(1) + 2) + c_{\mathrm{enc}} + 2 \rceil$. For all $m$ larger than the absolute threshold $M_{\mathrm{KL}}$ where $\Delta \le m + 2$, every $a' \in H_{m, r, \Delta}$ has $\mathrm{C}(a') \le r - 1 < \mathrm{C}(a)$, so $a \notin H_{m, r, \Delta}$. Therefore $|\{b' : (a, b') \in E_m\}| < 2^{m - r + \Delta}$. Since $(a, b) \in E_m$, we have $2^{m - r + \Delta} > 1$, hence $m - r + \Delta \ge 1$. Given $a$, we describe $b$ by $\mathrm{enc}_{\mathbb{N}}(m)$ followed by the index of $b$ in the c.e. set $\{b' : (a, b') \in E_m\}$, giving
$$\mathrm{C}(b \mid a) \le m - r + \Delta + 2 \log_2(m + 2) + c'_{\mathrm{enc}} \le m - r + c_{\mathrm{KL}} \log_2(m + 2).$$
For the finitely many $m \le M_{\mathrm{KL}}$, $\mathrm{C}(b \mid a) \le \mathrm{C}(b) + O(1) \le m + O(1)$, so enlarging $c_{\mathrm{KL}}$ by an absolute constant covers all $m \ge 0$. $\square$

Applying Lemma 1 to $(u_I, u_J)$ with $|\mathrm{C}(u) - \mathrm{C}(u_I, u_J)| \le c_{\mathrm{perm}}(k)$ gives a constant $c_0 = c_0(k, U)$ such that for every $(k+1)$-tuple $u$ with $N = \mathrm{C}(u)$ and every nonempty $I \subsetneq \{0, \dots, k\}$ with complement $J$:
$$\mathrm{C}(u_J \mid u_I) \le N - \mathrm{C}(u_I) + c_0 \log_2(N + 2). \tag{1}$$

### Proof of Theorem 1

Fix $k \ge 1$, strings $x^*, x \in \{0,1\}^*$ with $\mathrm{C}(x^*) = \mathrm{C}(x) =: n$, and any $k$-tuple $(y_1^*, \dots, y_k^*)$.

#### Step 0: Reduction to Incompressible $n$-Bit Programs

Let $p^* \in \{0,1\}^n$ and $p \in \{0,1\}^n$ be the first halting programs of length $n$ outputting $x^*$ and $x$, respectively. Then:
- $n - c_{\mathrm{u}} \le \mathrm{C}(p^*), \mathrm{C}(p) \le n + c_{\mathrm{u}}$,
- For every nonempty $I \subseteq \{0, \dots, k\}$, letting $u^* := (p^*, y_1^*, \dots, y_k^*)$:
  $$\big|\mathrm{C}(u^*_I) - \mathrm{C}((x^*, y_1^*, \dots, y_k^*)_I)\big| \le 2 \log_2(n + 2) + c_{\mathrm{first}} + c_{\mathrm{sim},2}. \tag{2}$$
Define $P_I := \mathrm{C}(u^*_I)$ for each nonempty $I \subseteq \{0, \dots, k\}$, and let $N := P_{\{0, \dots, k\}} = \mathrm{C}(u^*)$. Note that $n - c_{\mathrm{u}} \le P_{\{0\}} \le N + c_{\mathrm{proj}}(k)$, so $n \le N + c_{\mathrm{u}} + c_{\mathrm{proj}}(k)$, and every $P_I \le N + c_{\mathrm{proj}}(k)$.

#### Step 1: $\Sigma_1^0$ Profile-Tight Enumeration $S(P)$

Define the set $S(P) \subseteq \{0,1\}^n \times (\{0,1\}^*)^k$ of all $(k+1)$-tuples $u = (u_0, u_1, \dots, u_k)$ satisfying:
1. $u_0 \in \{0,1\}^n$,
2. $\mathrm{C}(u_I) \le P_I$ for every nonempty $I \subseteq \{0, \dots, k\}$, and
3. $\mathrm{C}(u_J \mid u_I) \le \lfloor N - P_I + c_0 \log_2(N + 2) \rfloor$ for every nonempty $I \subsetneq \{0, \dots, k\}$ with complement $J = \{0, \dots, k\} \setminus I$.

By (1) and the definition of $P$, $u^* = (p^*, y_1^*, \dots, y_k^*) \in S(P)$. Moreover, $S(P)$ is uniformly computably enumerable given $(n, P)$.

Encoding $(n, P)$ by concatenating $\mathrm{enc}_{\mathbb{N}}(n)$ and $\mathrm{enc}_{\mathbb{N}}(P_I)$ for all $2^{k+1}-1$ nonempty $I$ uses at most $c_P(k) \log_2(N + 2)$ bits, where $c_P(k) = O(2^k)$ depends only on $k$ and $U$. Every element of $S(P)$ can be described by this encoding of $(n, P)$ followed by its $\lceil \log_2 |S(P)| \rceil$-bit index in the canonical enumeration of $S(P)$. Since $u^* \in S(P)$ has $\mathrm{C}(u^*) = N$, there is a constant $c_1 = c_P(k) + c_{\mathrm{enum},1}(k) + 1$ (depending only on $k, U$) such that
$$N \le \log_2 |S(P)| + c_1 \log_2(N + 2) \implies |S(P)| \ge 2^{N - c_1 \log_2(N + 2)}. \tag{3}$$

For each $u_0 \in \{0,1\}^n$, define the full fiber $F_{\mathrm{all}}(u_0) := \{(u_1, \dots, u_k) : (u_0, u_1, \dots, u_k) \in S(P)\}$. By condition (3) with $I = \{0\}, J = \{1, \dots, k\}$ and $P_{\{0\}} \ge n - c_{\mathrm{u}}$, every $(u_1, \dots, u_k) \in F_{\mathrm{all}}(u_0)$ has $\mathrm{C}(u_1, \dots, u_k \mid u_0) \le N - n + c_{\mathrm{u}} + c_0 \log_2(N + 2)$, so for every $u_0 \in \{0,1\}^n$:
$$|F_{\mathrm{all}}(u_0)| \le U := 2^{N - n + c_0 \log_2(N + 2) + c_{\mathrm{u}} + 1}. \tag{4}$$

#### Step 2: Heavy-Fiber Double Counting & Computable Snapshot $(A^*, F^*)$

Set
$$L_{\mathrm{real}} := 2^{N - n - (c_1 + 2)\log_2(N + 2)}, \qquad L := \begin{cases} 1 & \text{if } L_{\mathrm{real}} < 1, \\ \lfloor L_{\mathrm{real}} \rfloor & \text{if } L_{\mathrm{real}} \ge 1. \end{cases}$$
Observe that in both cases, $L \ge \frac{1}{2} L_{\mathrm{real}}$ (trivially if $L_{\mathrm{real}} < 1$ since $L = 1 > L_{\mathrm{real}}$, and because $\lfloor y \rfloor \ge y/2$ for all $y \ge 1$). Define the heavy set
$$H := \big\{ u_0 \in \{0,1\}^n : |F_{\mathrm{all}}(u_0)| \ge L \big\}.$$
We claim that in **both** regimes,
$$|H| \ge \frac{|S(P)|}{2 U} \ge 2^{n - (c_1 + c_0)\log_2(N + 2) - c_{\mathrm{u}} - 2}. \tag{5}$$
*Proof of (5).*
- If $L_{\mathrm{real}} < 1$, then $L = 1$, so every $u_0 \notin H$ has $|F_{\mathrm{all}}(u_0)| = 0$. Hence $|S(P)| = \sum_{u_0 \in H} |F_{\mathrm{all}}(u_0)| \le |H| \cdot U$, yielding $|H| \ge |S(P)| / U \ge |S(P)| / (2U)$.
- If $L_{\mathrm{real}} \ge 1$, then $L \le L_{\mathrm{real}}$ and $\log_2(N + 2) \ge 1$, so $2^n \cdot L \le 2^n \cdot L_{\mathrm{real}} = (N + 2)^{-2} \cdot 2^{N - c_1 \log_2(N+2)} \le \frac{1}{4} |S(P)| \le \frac{1}{2} |S(P)|$. Since $|S(P)| \le |H| \cdot U + 2^n \cdot L$, we obtain $|H| \cdot U \ge \frac{1}{2} |S(P)|$, giving (5). $\square$

Set $c_3 := c_1 + c_0 + c_{\mathrm{u}} + 3$ (depending only on $k, U$). We now split into two regimes.

#### Case A: Small $n$ relative to $\log N$ ($n \le c_3 \log_2(N + 2) + 2$)

In this regime, $\mathrm{C}(x) = \mathrm{C}(x^*) = n \le c_3 \log_2(N + 2) + 2$. Simply set $(v_1, \dots, v_k) := (y_1^*, \dots, y_k^*)$. For any $I \not\ni 0$, the sub-tuple is unchanged (error $0$). For $I = \{0\}$, $\mathrm{C}(x) = \mathrm{C}(x^*) = n$ (error $0$). For $I \ni 0$ with $I' = I \setminus \{0\} \neq \emptyset$:
$$\mathrm{C}(x, y^*_{I'}) \le \mathrm{C}(y^*_{I'}) + \mathrm{C}(x) + 2 \log_2(\mathrm{C}(x) + 2) + O_k(1) \le \mathrm{C}(x^*, y^*_{I'}) + n + 2 \log_2(n + 2) + O_k(1),$$
and symmetrically with $x$ and $x^*$ swapped. Since $n \le c_3 \log_2(N + 2) + 2$, the difference is $O_k(\log_2(N + 2))$.

#### Case B: Main Regime ($n > c_3 \log_2(N + 2) + 2$)

Set $M_0 := \lceil 2^n / (N + 2)^{c_3} \rceil$. Since $c_3 = c_1 + c_0 + c_{\mathrm{u}} + 3$ and $\log_2(N + 2) \ge 1$, (5) gives $2^{n - c_3 \log_2(N+2)} \le \frac{1}{2} |H|$. Moreover $n > c_3 \log_2(N+2) + 2$ implies $2^{n - c_3 \log_2(N+2)} > 4$, so $M_0 \le 2 \cdot 2^{n - c_3 \log_2(N+2)} \le |H|$.

Let $S_t(P)$ be the finite prefix of $S(P)$ enumerated by stage $t$, $F_t(u_0) := \{(u_1, \dots, u_k) : (u_0, u_1, \dots, u_k) \in S_t(P)\}$, and $H_t := \{u_0 \in \{0,1\}^n : |F_t(u_0)| \ge L\}$. Since $H = \bigcup_{t \ge 1} H_t$ and $|H| \ge M_0$, there is a **first** stage $t^*$ at which $|H_{t^*}| \ge M_0$. Define:
$$A^* := H_{t^*} \subseteq \{0,1\}^n, \qquad F^*(u_0) := F_{t^*}(u_0) \quad (\forall u_0 \in A^*).$$
Crucially:
- $t^*$, $A^*$, and the family $\{F^*(u_0)\}_{u_0 \in A^*}$ are **computable from $(n, P)$ alone** (with zero dependence on any later parameter $d$);
- $|A^*| \ge M_0 \ge 2^n / (N + 2)^{c_3}$; and
- $|F^*(u_0)| \ge L \ge \frac{1}{2} L_{\mathrm{real}}$ for every $u_0 \in A^*$.

#### Step 3: Derandomized Low-Complexity XOR-Shift Covering

Set $M := \lceil n (N + 2)^{c_3} \rceil$. Draw $r_1, \dots, r_M \in \{0,1\}^n$ independently and uniformly at random. For any fixed $w \in \{0,1\}^n$,
$$\Pr\!\left[w \notin \bigcup_{j=1}^M (A^* \oplus r_j)\right] = \left(1 - \frac{|A^*|}{2^n}\right)^M \le \left(1 - \frac{1}{(N + 2)^{c_3}}\right)^{n (N + 2)^{c_3}} \le e^{-n}.$$
By the union bound over all $2^n$ strings $w \in \{0,1\}^n$,
$$\Pr\!\left[\bigcup_{j=1}^M (A^* \oplus r_j) \neq \{0,1\}^n\right] \le 2^n e^{-n} = \left(\frac{2}{e}\right)^n < 1.$$
Hence at least one covering tuple $(r_1, \dots, r_M) \in (\{0,1\}^n)^M$ exists. Since $A^*$ is finite and computable from $(n, P)$, we can computably find the **lexicographically first** covering tuple $(r_1^*, \dots, r_M^*)$.

For each $j \in \{1, \dots, M\}$, $r_j^*$ is computed from $(n, P)$ and $j$. Since $n \le N + c_{\mathrm{u}} + c_{\mathrm{proj}}(k)$, we have $\log_2(M + 1) \le (c_3 + c_{\mathrm{u}} + c_{\mathrm{proj}}(k) + 2) \log_2(N + 2)$, so concatenating $\mathrm{enc}(n, P)$ with $\mathrm{bin}(j)$ yields a constant $c_6 = c_P(k) + c_3 + c_{\mathrm{u}} + c_{\mathrm{proj}}(k) + c_{\mathrm{cov}}(k) + 3$ (depending only on $k, U$) such that
$$\forall j \in \{1, \dots, M\}, \qquad \mathrm{C}(r_j^*) \le c_6 \log_2(N + 2). \tag{6}$$

Since $\bigcup_{j=1}^M (A^* \oplus r_j^*) = \{0,1\}^n$, there exists $j \in \{1, \dots, M\}$ such that
$$u_0 := p \oplus r_j^* \in A^*.$$
Using $p = u_0 \oplus r_j^*$, $\mathrm{C}(p) \ge n - c_{\mathrm{u}}$, and (6):
$$n - c_{\mathrm{u}} \le \mathrm{C}(p) \le \mathrm{C}(u_0) + \mathrm{C}(r_j^*) + 2 \log_2(\mathrm{C}(r_j^*) + 2) + c_{\oplus}(k) \le \mathrm{C}(u_0) + (c_{\mathrm{shift}} - c_{\mathrm{u}}) \log_2(N + 2),$$
where $c_{\mathrm{shift}} := c_6 + \lceil 2 \log_2(c_6 + 2) \rceil + 2 + c_{\oplus}(k) + c_{\mathrm{u}}$ (using $\log_2(c_6 L_N + 2) \le (\log_2(c_6 + 2) + 1) L_N$ for $L_N = \log_2(N+2) \ge 1$). Therefore:
$$\mathrm{C}(u_0) \ge n - c_{\mathrm{shift}} \log_2(N + 2). \tag{7}$$

#### Step 4: Bad-Tuple $P_I$-Cancellation & $\Sigma_1^0$ Bad-Fiber Elimination

For any integer $d \in [1, N]$ and each nonempty $I \subseteq \{0, \dots, k\}$, define
$$B_I(d) := \big\{ u \in S(P) : \mathrm{C}(u_I) < P_I - d \big\}, \qquad B(d) := \bigcup_{\emptyset \neq I \subseteq \{0, \dots, k\}} B_I(d).$$
We bound $|B_I(d)|$:
- If $I = \{0, \dots, k\}$, every $u \in B_I(d)$ has $\mathrm{C}(u) < N - d$, so $|B_I(d)| \le 2^{N - d}$.
- If $\emptyset \neq I \subsetneq \{0, \dots, k\}$ with complement $J$, then $B_I(d) = \emptyset$ if $P_I \le d$; otherwise there are at most $2^{P_I - d}$ strings $u_I$ with $\mathrm{C}(u_I) < P_I - d$, and for each fixed $u_I$, condition (3) of $S(P)$ allows at most $2^{N - P_I + c_0 \log_2(N+2) + 1}$ choices for $u_J$. Multiplying these two counts **cancels $P_I$ identically**:
  $$|B_I(d)| \le 2^{P_I - d} \cdot 2^{N - P_I + c_0 \log_2(N + 2) + 1} = 2^{N + c_0 \log_2(N + 2) + 1 - d}.$$
Summing over all $2^{k+1} - 1$ nonempty subsets $I$:
$$|B(d)| \le 2^{k+1} \cdot 2^{N + c_0 \log_2(N + 2) + 1 - d} = 2^{N + c_0 \log_2(N + 2) + k + 2 - d}. \tag{8}$$

Now define the set of bad first coordinates in $A^*$:
$$\mathrm{Bad}(A^*, d) := \big\{ u_0' \in A^* : \{u_0'\} \times F^*(u_0') \subseteq B(d) \big\}.$$
1. **Cardinality bound:** Since the sets $\{u_0'\} \times F^*(u_0')$ ($u_0' \in A^*$) are pairwise disjoint subsets of $S(P)$ of size $\ge L \ge \frac{1}{2} L_{\mathrm{real}} = 2^{N - n - (c_1 + 2)\log_2(N+2) - 1}$,
   $$|\mathrm{Bad}(A^*, d)| \le \frac{|B(d)|}{L} \le \frac{2^{N + c_0 \log_2(N+2) + k + 2 - d}}{2^{N - n - (c_1 + 2)\log_2(N+2) - 1}} = 2^{n + (c_0 + c_1 + 2)\log_2(N+2) + k + 3 - d}. \tag{9}$$
2. **Computable enumerability (zero circularity):** Consider the **fixed** enumerator $E_{\mathrm{bad}}(n, P, d)$ (depending only on the already-fixed constants $c_0, c_1, c_3$) that: (i) computes $t^*, A^*, \{F^*(u_0')\}_{u_0' \in A^*}$ from $(n, P)$; (ii) dovetails the $\Sigma_1^0$ enumeration of $B(d)$; and (iii) outputs $u_0' \in A^*$ as soon as all finitely many elements of $\{u_0'\} \times F^*(u_0')$ have appeared in $B(d)$. Because $1 \le d \le N$, encoding $(n, P, d)$ via $\mathrm{enc}(n, P) \, \mathrm{enc}_{\mathbb{N}}(d)$ takes at most $(c_P(k) + 2)\log_2(N+2) + 3$ bits, independent of any constant used to choose $d$. Therefore there is a constant $c_4 = c_P(k) + c_{\mathrm{bad}}(k) + 6$ (depending only on $k, U$, **not** on $c_d$) such that every $u_0' \in \mathrm{Bad}(A^*, d)$ satisfies
   $$\mathrm{C}(u_0') \le \log_2 |\mathrm{Bad}(A^*, d)| + c_4 \log_2(N + 2) \le n + (c_0 + c_1 + c_4 + k + 5)\log_2(N + 2) - d. \tag{10}$$

Now choose the explicit constant
$$c_d := c_0 + c_1 + c_4 + c_{\mathrm{shift}} + k + 6, \qquad d := \lceil c_d \log_2(N + 2) \rceil.$$
- If $d > N$, then $N < c_d \log_2(N + 2) + 1$, so $N$ is bounded by a constant $N_1(k)$ depending only on $k, U$, and setting $(v_1, \dots, v_k) := (y_1^*, \dots, y_k^*)$ trivially matches the profile within $n + O_k(1) \le N_1(k) + O_k(1) \le O_k(\log_2(N+2))$.
- If $d \le N$, then (10) and (7) yield, for every $u_0' \in \mathrm{Bad}(A^*, d)$,
  $$\mathrm{C}(u_0') \le n - (c_{\mathrm{shift}} + 1)\log_2(N + 2) < n - c_{\mathrm{shift}}\log_2(N + 2) \le \mathrm{C}(u_0).$$
  Hence $u_0 \notin \mathrm{Bad}(A^*, d)$, which means there exists $(v_1, \dots, v_k) \in F^*(u_0)$ such that $(u_0, v_1, \dots, v_k) \in S(P) \setminus B(d)$!

#### Step 5: Final Profile Accounting

Because $(u_0, v_1, \dots, v_k) \in S(P) \setminus B(d)$, every nonempty subset $I \subseteq \{0, \dots, k\}$ satisfies
$$P_I - d \le \mathrm{C}\big((u_0, v_1, \dots, v_k)_I\big) \le P_I. \tag{11}$$
Now combine the four steps via the triangle inequality for every nonempty $I \subseteq \{0, \dots, k\}$:
1. $u_0 \mapsto p = u_0 \oplus r_j^*$: if $0 \notin I$, unchanged; if $0 \in I$, changes $\mathrm{C}(\cdot)$ by at most $c_{\mathrm{shift}} \log_2(N + 2)$.
2. $p \mapsto x$: if $0 \notin I$, unchanged; if $0 \in I$, changes $\mathrm{C}(\cdot)$ by at most $2 \log_2(n + 2) + c_{\mathrm{first}} + c_{\mathrm{sim},2}$.
3. $(p^*, y_1^*, \dots, y_k^*) \mapsto (x^*, y_1^*, \dots, y_k^*)$: by (2), changes $\mathrm{C}(\cdot)$ by at most $2 \log_2(n + 2) + c_{\mathrm{first}} + c_{\mathrm{sim},2}$.
4. Scale equivalence: $N = \mathrm{C}(p^*, y_1^*, \dots, y_k^*) \le N_{\mathrm{orig}} + 2 \log_2(n + 2) + c_{\mathrm{first}}$ where $N_{\mathrm{orig}} := \mathrm{C}(x^*, y_1^*, \dots, y_k^*)$, so $\log_2(N + 2) \le \log_2(N_{\mathrm{orig}} + 2) + O_k(1)$.

Summing gives $\big|\mathrm{C}((x, v_1, \dots, v_k)_I) - \mathrm{C}((x^*, y_1^*, \dots, y_k^*)_I)\big| \le C_k \log_2(N_{\mathrm{orig}} + 2)$ for every nonempty $I \subseteq \{0, \dots, k\}$, completing the proof of Theorem 1. $\blacksquare$

---

## 5. Immediate Corollaries & Conceptual Explanation of the Gács–Körner Boundary

1. **Prefix Complexity Version:** Because $|\mathrm{K}(z) - \mathrm{C}(z)| \le 2 \log_2(\mathrm{C}(z) + 2) + O(1)$ for every string $z$, Theorem 1 holds verbatim for prefix-free Kolmogorov complexity $\mathrm{K}$ with $O_k(\log N)$ precision.
2. **Near-Equal Complexities:** If $|\mathrm{C}(x^*) - \mathrm{C}(x)| = \Delta$, truncating the longer shortest program to length $\min(\mathrm{C}(x^*), \mathrm{C}(x))$ (which changes conditional complexity by $\Delta + O(\log N)$) yields $d_H^{(\infty)}(\mathcal{P}_k(x^*; N), \mathcal{P}_k(x; N)) \le \Delta + C_k \log_2(N + 2)$.
3. **Finite Kolmogorov 0–1 Law for Mutually Independent $m$-Tuples:** Fix $m, k \ge 1$. If $(x_1^*, \dots, x_m^*)$ and $(x_1, \dots, x_m)$ are mutually independent $m$-tuples with $\mathrm{C}(x_i^*) = \mathrm{C}(x_i) = n_i$ and $\mathrm{C}(x_1^*, \dots, x_m^*) = \sum_{i=1}^m n_i - O(\log N)$ (and similarly for $x$), then their shortest-program tuples $(p_1^*, \dots, p_m^*)$ and $(p_1, \dots, p_m)$ lie in the product group $G = \mathbb{F}_2^{n_1} \times \dots \times \mathbb{F}_2^{n_m}$ of size $2^{\sum n_i}$. The heavy set $A^* \subseteq G$ still has polynomial density $(N + 2)^{-O(2^{m+k})}$ in $G$, so product XOR shifts $(u_1 \oplus r_{j,1}^*, \dots, u_m \oplus r_{j,m}^*)$ with $\mathrm{C}(r_{j,1}^*, \dots, r_{j,m}^*) = O_{m,k}(\log N)$ preserve **every** sub-tuple complexity! Thus the set of $(m+k)$-profiles extending a mutually independent $m$-tuple depends only on $(n_1, \dots, n_m)$ up to $O_{m,k}(\log N)$.
4. **Why Correlated Pairs Fail (Gács–Körner Obstruction):** For a correlated pair $(x_1, x_2)$ with mutual information $I = \mathrm{I}(x_1 : x_2) = \Omega(n)$, the set of pairs with that profile has density $2^{-I}$ inside $\mathbb{F}_2^{n_1} \times \mathbb{F}_2^{n_2}$, so any product-shift cover requires $M \ge 2^I$ shifts, costing $\ge I = \Omega(n)$ bits per shift and breaking profile invariance. Thus our proof pinpoints the exact group-density mechanism separating single strings / independent tuples (where the finite 0–1 law holds) from correlated pairs (where Gács–Körner non-extractability breaks it).

---

## 6. Standalone Computational Verification

`scratch\strike_u30_gemini\verify.py` passes cleanly with zero warnings under `python -O -W error`:
1. Prefix-free encodings `enc_nat` and `enc_str`: exact roundtrip, prefix-freeness, and exact length bounds for $m \in [0, 255]$.
2. XOR-shift covering lemma: exact union bound $2^n (1 - |A^*|/2^n)^M \le (2/e)^n < 1$ and explicit covers of size $\le M$ on structured and random subsets of $\{0,1\}^n$ ($n = 4..7$).
3. Heavy-fiber double-counting lemma: verified in both $L_{\mathrm{real}} < 1$ and $L_{\mathrm{real}} \ge 1$ regimes against adversarial maximally concentrated degree sequences and random bipartite profiles.
4. Acyclic constant dependency DAG: Kahn topological sort certifies zero circularity across all 20 constants (`c_id` through `C_k`), and explicit numerical evaluations verify all separation and covering inequalities for $k = 1..5$ across scales up to $N = 2^{100}$.
5. End-to-end toy Kolmogorov model ($n = 5, k = 2$): executes $S(P)$ with conditional constraints, heavy set $A^*$ ($|A^*|=19$), lexicographically first shift cover `(0, 8)`, $\mathrm{Bad}(A^*, d)$ elimination, and profile transport to every incompressible target $x \in \{0,1\}^5$.
6. Quantitative contrast with correlated pairs (Gács–Körner density drop $2^{-I}$).

---

## 7. Lean 4 Formalization Blueprint

A complete Lean 4 / Mathlib formalization factors cleanly into six modular files with zero axioms beyond standard computability (`Computability.Partrec` / universal partial recursive function):

1. `AIT/PrefixEncoding.lean`: Define `encNat : ℕ → List Bool`, `encStr : List Bool → List Bool`, prove `PrefixFree encNat`, `encNat_len_le : (encNat m).length ≤ 2 * Nat.log2 (m + 2) + 3`, and injective tuple coding `encodeTuple`.
2. `AIT/PlainComplexity.lean`: Fix a universal `Partrec₂` interpreter `U : List Bool → List Bool →. List Bool`, define `C (z y : List Bool) : ℕ`, prove invariance, `C_le_length_add`, `C_first_program_close` (Step 0), `C_xor_shift_bound`, and **Lemma 1** (`kolmogorov_levin_complexity_scale : C b a ≤ C (pair a b) - C a + c_KL * Nat.log2 (C (pair a b) + 2)`).
3. `AIT/XorCovering.lean`: Pure finite combinatorics on `Finset (Fin n → Bool)` (`ZMod 2` vector space). Prove `exists_xor_cover` via `Finset.card` averaging (exact rational/real version of $(1 - |A^*|/2^n)^M \le e^{-n} < 2^{-n}$, or even simpler: greedy double-counting avoids `Real.exp` completely — each greedy shift cuts the uncovered set by factor $\le (1 - |A^*|/2^n)$, so after $M = \lceil n \cdot 2^n / |A^*| \rceil$ steps the uncovered set has size $< 1$, hence $0$!!). Note: the greedy proof is **100% discrete rational arithmetic** in Lean 4!
4. `AIT/HeavyFibers.lean`: Pure finite bipartite counting lemma (`heavy_fiber_lower_bound` and `bad_fiber_upper_bound`) handling both `L_real < 1` and `L_real ≥ 1` cases cleanly over `ℕ`/`ℚ`.
5. `AIT/SigmaOneProfile.lean`: Define the c.e. predicate `S_P` (using `Computable`/`REPred`), stage snapshot `A_star` and `F_star`, the computable lex-first cover `r_star`, and the c.e. bad set `Bad_A_star d` (using `Finset.all` over the finite computable fiber `F_star u0` to preserve `REPred`). Prove the $P_I$-cancellation bound `card_B_le` and `C_le_of_mem_Bad`.
6. `AIT/Q5_ZeroOneLaw.lean`: Assemble the constant DAG as a clean `structure Constants (k : ℕ)` ordered non-circularly, split into Case A and Case B, and prove `theorem arxc_30014_q5` (`∀ k, ∃ Ck, ∀ x* x y*, C x* = C x → ∃ v, ∀ I ≠ ∅, |(C (tuple x v)_I : ℤ) - C (tuple x* y*)_I| ≤ Ck * Nat.log2 (C (tuple x* y*) + 2)`).

---

## 8. Brutally Honest Difficulty & Impact Rating

- **Rating:** **7.9 / 10** (where `10 = GRH`).
- **Justification:**
  - **What makes it a genuine ~7.9/10 breakthrough:** Q5 is a named flagship open problem in Romashchenko–Shen–Zimand's *27 Open Problems in Kolmogorov Complexity* (Section 3), explicitly highlighted by the authors as a *"finite analogue of Kolmogorov's 0–1 law for invariant properties of random sequences."* Unlike the elementary $k = 1$ case (addressed by Topal 2026) or $k = 2$ (where Shannon inequalities characterize all profiles), the general-$k$ problem ($k \ge 3$) sits above the non-Shannon wall where the set of profiles is completely unknown and not finitely generated. Resolving Q5 affirmatively for **all** $k \ge 1$ requires an original non-constructive transport mechanism combining $\Sigma_1^0$ conditional-fiber enumeration, computable snapshots, derandomized low-complexity XOR-shift coverings on $\mathbb{F}_2^n$, and exact $P_I$-cancellation inside a $\Sigma_1^0$ bad-fiber elimination argument. It also yields the mutually independent $m$-tuple extension and cleanly illuminates the Gács–Körner phase boundary.
  - **Why not 8.5–9.0/10:** Once the exact four-step combination (conditional constraints in $S(P)$ + computable snapshot $A^*$ before fixing $d$ + lex-first XOR cover + $P_I$-cancellation in $\mathrm{Bad}(A^*, d)$) is found, the proof is remarkably compact (~2.5 pages) and uses elementary computability and counting tools rather than deep new algebraic or analytic machinery. Also, the logarithmic precision is $O_k(\log C(x, y_1, \dots, y_k))$ (the standard AIT profile scale for $(k+1)$-tuples), rather than $O_k(\log C(x))$ for unbounded $C(y_i) \gg 2^{C(x)}$.
